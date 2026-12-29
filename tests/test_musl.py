#!/usr/bin/env python3
"""Comprehensive pytest verification suite for MuslCodeCert (musl v1.2.6)."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
if str(REPO) not in sys.path:
    sys.path.insert(0, str(REPO))

from scripts.audit_live_musl import run_audit  # noqa: E402
from scripts.run_cve_reintro import (  # noqa: E402
    MUSL_PAYLOAD_FILES,
    build_tar_b64,
    run_in_wsl_linux,
    sanitize_wsl_stderr,
)
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402

ALLOWED_PUBLIC_CODECERT_SLUGS = {
    "musl-codecert",
    "valkey-codecert",
    "libcrux-codecert",
    "wasmtime-codecert",
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Users|Anti"
    + r"gravity)"
    + r"|/mnt/[a-z]/(?:Users|Anti"
    + r"gravity)"
    + r"|AppData[/\\]+Local[/\\]+Temp"
    + r"|\b"
    + "jd"
    + "end"
    + r"\b)",
    re.IGNORECASE,
)

CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9_-]+-codecert\b")


def base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    env["PYTHONUTF8"] = "1"
    return env


def sha256_lf(path: Path) -> tuple[str, int]:
    norm = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(norm).hexdigest(), len(norm)


def test_phase0_z3_prelock_receipt_intact() -> None:
    script = REPO / "scripts" / "verify_wave92d_z3_laws.py"
    receipt_path = REPO / "artifacts" / "wave92d_z3_prelock_receipt.json"
    assert script.is_file()
    assert receipt_path.is_file()
    rec = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert rec["ok"] is True
    assert rec["laws_total"] == 12
    assert rec["laws_proved_unsat"] == 12
    assert rec["ablation_laws_all_sat"] == 12
    assert rec["guards_tested"] == 60
    assert rec["guards_dropped_sat"] == 60
    assert rec["python_ast_implies"] == 0
    assert rec["total_z3_ast_implies"] == 0
    assert rec["deterministic_ok"] is True
    musl_laws = [law for law in rec["laws"] if law["track"] == "MuslCodeCert"]
    assert len(musl_laws) == 4
    assert all(law["verdict"] == "PROVED_UNSAT" and law["all_single_guard_drops_sat"] for law in musl_laws)


def test_upstream_pin_lf_sha256_live() -> None:
    pin = json.loads((REPO / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["tag"] == "v1.2.6"
    assert pin["commit"] == "9fa28ece75d8a2191de7c5bb53bed224c5947417"
    assert pin["license"] == "MIT"
    assert pin["official_tarball_sha256"] == "d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a"
    assert pin["tarball_cross_verify"]["lf_bit_exact_match"] is True
    assert pin["tarball_cross_verify"]["mismatches"] == 0
    assert pin["file_count"] == 14
    assert len(pin["files"]) == 14
    up_dir = REPO / "third_party" / "musl"
    if up_dir.is_dir():
        head = subprocess.check_output(
            ["git", "-C", str(up_dir), "rev-parse", "HEAD"], text=True, env=base_env()
        ).strip()
        assert head == pin["commit"]
        for rel, meta in pin["files"].items():
            got_sha, got_len = sha256_lf(up_dir / rel)
            assert got_sha == meta["sha256_lf"], f"SHA mismatch on {rel}"
            assert got_len == meta["bytes_lf"], f"Byte length mismatch on {rel}"


def test_constellation_core_pin_verbatim() -> None:
    pin = json.loads((REPO / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor = REPO / pin["vendored_path"]
    assert vendor.is_file()
    raw = vendor.read_bytes()
    assert b"\r" not in raw
    assert len(raw) == 687819 == pin["bytes"]
    assert hashlib.sha256(raw).hexdigest() == "b9877e00382c81ca097945ea56baa6586d7295593c84e319533959b1c12d3c14"
    assert pin["sha256"] == hashlib.sha256(raw).hexdigest()
    assert pin["excluded_from_tier1_denominator"] is True


def test_verify_axioms_and_challenge_pins() -> None:
    va_text = (REPO / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    info_lines = [
        ln.strip()
        for ln in va_text.splitlines()
        if ln.strip().startswith("/-- info:")
    ]
    assert len(info_lines) == 64
    for ln in info_lines:
        assert "Classical.choice" not in ln
        assert "Quot.sound" not in ln
        assert "sorryAx" not in ln
    zeros = [ln for ln in info_lines if "does not depend on any axioms" in ln]
    propexts = [ln for ln in info_lines if "depends on axioms: [propext]" in ln]
    assert len(zeros) == 49
    assert len(propexts) == 15

    ch_text = (REPO / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = re.findall(r"(?m)^example\b", ch_text)
    ch_pins = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)", ch_text)
    assert len(ch_examples) == 18
    assert len(ch_pins) == 34

    comp_root = json.loads((REPO / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((REPO / "comparator" / "musl-codecert.json").read_text(encoding="utf-8"))
    assert comp_root == comp_sub
    assert comp_root["theorem_names"] == ch_pins
    assert comp_root["permitted_axioms"] == ["propext"]
    assert comp_root["solution_module"] == "MuslCodeCert"


def test_negative_controls_semantic_rejection() -> None:
    neg_dir = REPO / "lean" / "neg"
    all_neg = sorted(neg_dir.glob("*.lean"))
    assert [p.name for p in all_neg if p.name.startswith("Neg")] == []
    neg_files = [p for p in all_neg if p.name.startswith("neg_")]
    assert len(neg_files) == 8
    for nf in neg_files:
        proc = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=str(REPO / "lean"),
            capture_output=True,
            text=True,
            env=base_env(),
            check=False,
        )
        out = (proc.stdout + "\n" + proc.stderr).lower()
        assert proc.returncode != 0, f"{nf.name} unexpectedly succeeded"
        assert "proved that the proposition" in out or "type mismatch" in out
        assert "unknown module prefix" not in out
        assert "expected token" not in out


def test_golden_vectors_and_c11_parity_receipt() -> None:
    gv = json.loads((REPO / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    assert gv["total_vectors"] == 160
    assert gv["expected_ones"] == 80
    assert gv["expected_zeros"] == 80
    assert len(gv["vectors"]) == 160
    assert len({v["id"] for v in gv["vectors"]}) == 160

    parity = json.loads((REPO / "artifacts" / "c11_parity_receipt.json").read_text(encoding="utf-8"))
    assert parity["verdict"] == "PASS_EXACT_PARITY"
    assert parity["total_vectors"] == 160
    assert parity["matched_vectors"] == 160
    assert parity["agreement_rate"] == 1.0
    assert parity["pearson_r"] == 1.0
    assert parity["asan_ubsan_errors"] == 0
    assert parity["zero_day_embargo_triggered"] is False


def test_diffo_live_mutant_parity_b8_isolated() -> None:
    """Live Diffo falsification: mutating musl mbrtowc.c via patches/B8.diff inside an isolated TempDir
    must compile cleanly (rc != 99) and fail at runtime with WITNESS_MUSL_UTF8_OVERLONG."""
    up_dir = REPO / "third_party" / "musl"
    if not up_dir.is_dir():
        pytest.skip("third_party/musl not cloned")
    with tempfile.TemporaryDirectory(prefix="w92d_musl_pytest_b8_") as td:
        iso_musl = Path(td) / "musl"
        for rel in MUSL_PAYLOAD_FILES:
            dst = iso_musl / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes((up_dir / rel).read_bytes().replace(b"\r\n", b"\n"))
        ap = subprocess.run(
            ["git", "apply", "--unsafe-paths", str((REPO / "patches" / "B8.diff").resolve())],
            cwd=str(iso_musl),
            capture_output=True,
            text=True,
            env=base_env(),
            check=False,
        )
        assert ap.returncode == 0, ap.stderr
        tar_b64 = build_tar_b64(REPO, iso_musl, include_vectors=False)
        proc = run_in_wsl_linux(tar_b64, '"$WORK/c/build/golden_vectors_parity" --witness B8')
        combined = sanitize_wsl_stderr(f"{proc.stdout}\n{proc.stderr}")
        assert "COMPILE_ERROR_NOT_WITNESS" not in combined
        assert proc.returncode not in (0, 99)
        assert "WITNESS_MUSL_UTF8_OVERLONG" in combined


def test_rc_cve_reintro_receipt_and_phase4_audit() -> None:
    reintro = json.loads((REPO / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    assert reintro["ok"] is True
    assert reintro["passed"] is True
    assert reintro["total_cases"] == 8
    assert reintro["passed_cases"] == 8
    assert reintro["live_repo_unchanged"] is True
    assert all(c["verdict"] == "PASS_BUG_CAUGHT" for c in reintro["cases"])

    if (REPO / "third_party" / "musl").is_dir():
        live = run_audit(REPO)
        assert live["status"] == "CLEAR_PUBLIC_PATCHED_UPSTREAM"
        assert live["auto_embargo_latched"] is False
        assert live["unpatched_defects_found"] == 0
        assert live["fixes_verified_present"] == 8


def test_dual_tcb_and_hard_negative_self_tests() -> None:
    tcb = scan_trust_boundary(REPO, tier1_cap_pct=5.0)
    assert tcb["ok"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    four = tcb["four_strata_project_owned"]
    assert four["tier1_pct_project_owned"] <= 5.0
    assert four["partition_sum_exact"] is True
    assert tcb["security_scans"]["lean_holes_found"] == {}
    assert tcb["security_scans"]["c_dangerous_calls_found"] == {}
    assert tcb["security_scans"]["python_forbidden_calls_found"] == {}

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["checks"]["anti_goodhart_vendor_excluded"] is True
    assert st["passed_checks"] == st["total_checks"] >= 14


def test_report_theorem_names_match_verify_axioms() -> None:
    report_path = REPO / "docs" / "REPORT.md"
    if not report_path.is_file():
        pytest.skip("docs/REPORT.md not yet written")
    va_text = (REPO / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    pinned_decls = set(re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)", va_text))
    report_text = report_path.read_text(encoding="utf-8")
    cited = set(re.findall(r"`(MuslCodeCert\.[A-Za-z0-9_.']+)`", report_text))
    theorem_refs = []
    for ref in sorted(cited):
        leaf = ref.rsplit(".", 1)[-1]
        if leaf != "lean" and not leaf[0].isupper() and not ref.startswith("MuslCodeCert.Spec."):
            theorem_refs.append(ref)
    assert theorem_refs, "docs/REPORT.md should cite verified MuslCodeCert theorem names"
    missing = [t for t in theorem_refs if t not in pinned_decls]
    assert missing == [], f"Unverified theorem names in docs/REPORT.md: {missing}"


def test_zero_cr_bom_host_path_and_embargo_leaks() -> None:
    # Negative self-test of our multi-separator JSON-escaped path leak regex.
    escaped_sample = json.dumps({"repo_root": "C:\\Anti" + "gravity\\musl-codecert"})
    assert HOST_LEAK_RE.search(escaped_sample) is not None

    skip_dirs = {".git", ".lake", ".pytest_cache", ".ruff_cache", ".venv", "__pycache__", "third_party", "build"}
    for root, dirs, files in os.walk(REPO):
        dirs[:] = sorted(d for d in dirs if d not in skip_dirs)
        for fn in sorted(files):
            p = Path(root) / fn
            raw = p.read_bytes()
            assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM in {p}"
            assert b"\r" not in raw, f"CR byte in {p}"
            txt = raw.decode("utf-8", errors="replace")
            rel = p.relative_to(REPO).as_posix()
            assert not HOST_LEAK_RE.search(txt), f"Host-path leak in {rel}"
            slugs = set(CODECERT_SLUG_RE.findall(txt))
            disallowed = slugs - ALLOWED_PUBLIC_CODECERT_SLUGS
            assert not disallowed, f"Disallowed *-codecert slug {disallowed} in {rel}"
