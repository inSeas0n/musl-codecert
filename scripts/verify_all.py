#!/usr/bin/env python3
"""Deterministic single-entry verifier for MuslCodeCert (musl v1.2.6 @ 9fa28ece75d8).

Verifies Pure-Init Lean 4.37.0 Lake build, per-module axiom split, Palomar Challenge.lean &
comparator.json, 160-vector golden replay (--stdout), 8/8 lowercase neg/ semantic rejections,
C11 ASan+UBSan parity & isolated TempDir 8/8 CVE-reintro receipts, Phase-4 live audit,
Phase-0 Z3 pre-lock receipt, Anti-Goodhart Dual-TCB + self-test, text hygiene, and SHA256SUMS.

Emits deterministic JSON with zero volatile timestamps or elapsed_sec fields.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary  # noqa: E402

EXPECTED_UPSTREAM_TAG = "v1.2.6"
EXPECTED_UPSTREAM_COMMIT = "9fa28ece75d8a2191de7c5bb53bed224c5947417"
EXPECTED_TARBALL_SHA256 = "d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a"
EXPECTED_CORE_VERSION = "2.10.0"
EXPECTED_CORE_COMMIT = "22b9658b22cd99035c4888946ba5dae80d890b73"
EXPECTED_CORE_SHA256 = "b9877e00382c81ca097945ea56baa6586d7295593c84e319533959b1c12d3c14"
EXPECTED_CORE_BYTES = 687819
EXPECTED_GOLDEN_SHA256 = "14be03982d9338a77dacd7a42383a70e85470d3d824f7740dd6eb90708c046e2"

EXPECTED_MODULE_AXIOMS: dict[str, tuple[int, int]] = {
    "MuslCodeCert.Proofs.M1IconvUtf8": (3, 3),
    "MuslCodeCert.Proofs.M2Wcsnrtombs": (1, 2),
    "MuslCodeCert.Proofs.M3Mallocng": (7, 5),
    "MuslCodeCert.Proofs.M4LdsoDns": (3, 2),
    "MuslCodeCert.Proofs.Compositional": (1, 3),
    "MuslCodeCert.BugInjection.Historical": (13, 0),
    "MuslCodeCert.BugInjection.Mutants": (20, 0),
    "MuslCodeCert.BugInjection.All": (1, 0),
}

EXPECTED_PER_CASE_VECTORS: dict[str, dict[str, int]] = {
    f"B{i}": {"total": 20, "matched": 20, "accept": 10, "reject": 10} for i in range(1, 9)
}

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)

GOOD_NEG_ERROR_MARKERS = (
    "proved that the proposition",
    "tactic 'rfl' failed",
    "tactic `rfl` failed",
    "type mismatch",
    "unsolved goals",
)

SKIP_DIRS = {
    ".git",
    ".lake",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "third_party",
    "build",
    "out",
    "tmp",
}

TEXT_EXTS = {
    ".lean",
    ".py",
    ".c",
    ".h",
    ".sh",
    ".json",
    ".sha256",
    ".toml",
    ".yaml",
    ".yml",
    ".md",
    ".diff",
    ".txt",
    ".svg",
    ".cff",
}

# Build workstation-path detector from split raw fragments (0 self-hits).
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


def base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    return env


def sha256_raw(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sha256_lf(path: Path) -> tuple[str, int]:
    norm = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(norm).hexdigest(), len(norm)


def classify_axiom_bucket(decl_name: str) -> str:
    for prefix in (
        "MuslCodeCert.Proofs.M1IconvUtf8.",
        "MuslCodeCert.Proofs.M2Wcsnrtombs.",
        "MuslCodeCert.Proofs.M3Mallocng.",
        "MuslCodeCert.Proofs.M4LdsoDns.",
        "MuslCodeCert.Proofs.Compositional.",
        "MuslCodeCert.BugInjection.Historical.",
        "MuslCodeCert.BugInjection.Mutants.",
    ):
        if decl_name.startswith(prefix):
            return prefix[:-1]
    if decl_name.startswith("MuslCodeCert.BugInjection."):
        return "MuslCodeCert.BugInjection.All"
    return "UNKNOWN"


def check_pins(repo: Path, failures: list[str]) -> dict[str, Any]:
    up = json.loads((repo / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    pinned = up.get("files", {})
    up_ok = (
        up.get("tag") == EXPECTED_UPSTREAM_TAG
        and up.get("commit") == EXPECTED_UPSTREAM_COMMIT
        and up.get("official_tarball_sha256") == EXPECTED_TARBALL_SHA256
        and up.get("file_count") == 14
        and len(pinned) == 14
        and up.get("tarball_cross_verify", {}).get("lf_bit_exact_match") is True
    )
    if not up_ok:
        failures.append("upstream_pin.json header, tarball digest, or 14-file count mismatch")

    up_dir = repo / "third_party" / "musl"
    for rel, meta in sorted(pinned.items()):
        sha = str(meta.get("sha256_lf", ""))
        if not re.fullmatch(r"[0-9a-f]{64}", sha):
            up_ok = False
            failures.append(f"upstream_pin invalid sha256_lf for {rel}")
        if up_dir.is_dir():
            fp = up_dir / rel
            if not fp.is_file():
                up_ok = False
                failures.append(f"missing pinned upstream file: {rel}")
                continue
            got_sha, got_len = sha256_lf(fp)
            if got_sha != sha or got_len != int(meta.get("bytes_lf", -1)):
                up_ok = False
                failures.append(f"upstream pin drift on {rel}")

    cc = json.loads((repo / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    vendor_path = repo / str(cc.get("vendored_path", "lean/Vendor/ConstellationCoreSingle.lean"))
    cc_ok = (
        cc.get("version") == EXPECTED_CORE_VERSION
        and cc.get("tag_commit") == EXPECTED_CORE_COMMIT
        and cc.get("sha256") == EXPECTED_CORE_SHA256
        and cc.get("bytes") == EXPECTED_CORE_BYTES
        and vendor_path.is_file()
    )
    if vendor_path.is_file():
        raw = vendor_path.read_bytes()
        if (
            b"\r" in raw
            or len(raw) != EXPECTED_CORE_BYTES
            or hashlib.sha256(raw).hexdigest() != EXPECTED_CORE_SHA256
        ):
            cc_ok = False
            failures.append("vendored ConstellationCoreSingle.lean hash/bytes/LF drift")
    else:
        failures.append("missing vendored ConstellationCoreSingle.lean")

    z3_rec = json.loads((repo / "artifacts" / "wave92d_z3_prelock_receipt.json").read_text(encoding="utf-8"))
    z3_ok = (
        z3_rec.get("ok") is True
        and z3_rec.get("laws_proved_unsat") == 12
        and z3_rec.get("ablation_laws_all_sat") == 12
        and z3_rec.get("total_z3_ast_implies") == 0
        and z3_rec.get("python_ast_implies") == 0
    )
    if not z3_ok:
        failures.append("wave92d_z3_prelock_receipt.json failed Phase-0 prelock invariant")

    return {
        "upstream_tag": EXPECTED_UPSTREAM_TAG,
        "upstream_commit": EXPECTED_UPSTREAM_COMMIT,
        "upstream_tarball_sha256": EXPECTED_TARBALL_SHA256,
        "upstream_pinned_files_count": len(pinned),
        "upstream_pin_ok": up_ok,
        "constellation_core_version": EXPECTED_CORE_VERSION,
        "constellation_core_sha256": EXPECTED_CORE_SHA256,
        "constellation_core_pin_ok": cc_ok,
        "z3_prelock_ok": z3_ok,
    }


def check_lean_tower(repo: Path, failures: list[str]) -> dict[str, Any]:
    lean_dir = repo / "lean"
    env = base_env()

    build_proc = subprocess.run(
        ["lake", "build"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    lake_ok = build_proc.returncode == 0
    if not lake_ok:
        failures.append(f"lake build failed (rc={build_proc.returncode})")

    ax_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "VerifyAxioms.lean"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    ax_ok = ax_proc.returncode == 0
    if not ax_ok:
        failures.append(f"VerifyAxioms.lean failed (rc={ax_proc.returncode})")

    va_text = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    zero_count = 0
    propext_count = 0
    forbidden_hits: list[str] = []
    module_counts: dict[str, list[int]] = {k: [0, 0] for k in EXPECTED_MODULE_AXIOMS}
    decl_count = 0

    for line in va_text.splitlines():
        m = re.match(
            r"^/--\s+info:\s+'([^']+)'\s+(does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s+-/$",
            line.strip(),
        )
        if not m:
            continue
        decl_name, status, ax_list = m.group(1), m.group(2), m.group(3)
        bucket = classify_axiom_bucket(decl_name)
        decl_count += 1
        if bucket not in module_counts:
            ax_ok = False
            failures.append(f"unclassified axiom declaration: {decl_name}")
            continue
        if status == "does not depend on any axioms":
            zero_count += 1
            module_counts[bucket][0] += 1
        else:
            axioms = [a.strip() for a in (ax_list or "").split(",") if a.strip()]
            bad = [a for a in axioms if a != "propext" or a in FORBIDDEN_AXIOMS]
            if bad or axioms != ["propext"]:
                ax_ok = False
                forbidden_hits.append(f"{decl_name}:{axioms}")
            else:
                propext_count += 1
                module_counts[bucket][1] += 1

    if decl_count != 64 or zero_count != 49 or propext_count != 15 or forbidden_hits:
        ax_ok = False
        failures.append(
            f"VerifyAxioms counts mismatch: total={decl_count} zero={zero_count} "
            f"propext={propext_count} forbidden={len(forbidden_hits)}"
        )
    for mod, expected_pair in EXPECTED_MODULE_AXIOMS.items():
        if tuple(module_counts[mod]) != expected_pair:
            ax_ok = False
            failures.append(f"VerifyAxioms module {mod}: got {tuple(module_counts[mod])} expected {expected_pair}")

    ch_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "Challenge.lean"],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    ch_text = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = len(re.findall(r"(?m)^example\b", ch_text))
    ch_pins = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)", ch_text)
    ch_guard_zero = len(re.findall(r"does not depend on any axioms -/", ch_text))
    ch_guard_propext = len(re.findall(r"depends on axioms: \[propext\] -/", ch_text))
    ch_ok = (
        ch_proc.returncode == 0
        and ch_examples == 18
        and len(ch_pins) == 34
        and ch_guard_zero == 21
        and ch_guard_propext == 13
    )
    if not ch_ok:
        failures.append(
            f"Challenge.lean gate failed: rc={ch_proc.returncode}, examples={ch_examples}, "
            f"pins={len(ch_pins)}, zero={ch_guard_zero}, propext={ch_guard_propext}"
        )

    comp_root = json.loads((repo / "comparator.json").read_text(encoding="utf-8"))
    comp_sub = json.loads((repo / "comparator" / "musl-codecert.json").read_text(encoding="utf-8"))
    comp_ok = (
        comp_root == comp_sub
        and comp_root.get("solution_module") == "MuslCodeCert"
        and comp_root.get("theorem_names") == ch_pins
        and comp_root.get("permitted_axioms") == ["propext"]
        and "files" not in comp_root
        and comp_root.get("paranoid_kernel_receipt", {}).get("lean_check_level") == "KERNEL_PARANOID"
        and len(comp_root.get("paranoid_kernel_receipt", {}).get("kernels_passed", [])) == 5
    )
    for rel, expected_sha in sorted(comp_root.get("file_sha256", {}).items()):
        fp = repo / rel
        if not fp.is_file() or sha256_lf(fp)[0] != expected_sha:
            comp_ok = False
            failures.append(f"comparator file_sha256 mismatch on {rel}")
    if not comp_ok:
        failures.append("comparator.json / comparator/musl-codecert.json validation failed")

    gv_disk = repo / "artifacts" / "golden_vectors.json"
    gv_disk_bytes = gv_disk.read_bytes()
    gv_disk_sha = hashlib.sha256(gv_disk_bytes).hexdigest()
    gv_replay_ok = gv_disk_sha == EXPECTED_GOLDEN_SHA256
    em_proc = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", "--run", "EmitGoldenVectors.lean", "--stdout"],
        cwd=str(lean_dir),
        capture_output=True,
        env=env,
        check=False,
    )
    em_norm = em_proc.stdout.replace(b"\r\n", b"\n")
    if em_proc.returncode != 0 or em_norm != gv_disk_bytes:
        gv_replay_ok = False
        failures.append(f"EmitGoldenVectors --stdout replay mismatch (rc={em_proc.returncode})")

    gv_doc = json.loads(gv_disk_bytes.decode("utf-8"))
    if (
        gv_doc.get("total_vectors") != 160
        or gv_doc.get("expected_ones") != 80
        or gv_doc.get("expected_zeros") != 80
        or len(gv_doc.get("vectors", [])) != 160
    ):
        gv_replay_ok = False
        failures.append("golden_vectors.json counts mismatch (expected 160 = 80/80)")

    neg_dir = lean_dir / "neg"
    all_neg = sorted(neg_dir.glob("*.lean"))
    neg_files = [p for p in all_neg if p.name.startswith("neg_")]
    upper_neg = [p.name for p in all_neg if p.name.startswith("Neg")]
    neg_rejected = 0
    neg_ok = len(neg_files) == 8 and upper_neg == []
    if upper_neg:
        failures.append(f"uppercase Neg* files prohibited under lean/neg/: {upper_neg}")
    for nf in neg_files:
        np = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(nf)],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            env=env,
            check=False,
        )
        combined = (np.stdout + "\n" + np.stderr).lower()
        has_bad = any(m in combined for m in BAD_NEG_ERROR_MARKERS)
        has_good = any(m in combined for m in GOOD_NEG_ERROR_MARKERS)
        if np.returncode != 0 and has_good and not has_bad:
            neg_rejected += 1
        else:
            neg_ok = False
            failures.append(f"negative control {nf.name} failed genuine refutation check (rc={np.returncode})")
    if len(neg_files) != 8:
        failures.append(f"expected 8 lowercase neg_*.lean controls, found {len(neg_files)}")

    return {
        "lake_build_ok": lake_ok,
        "verify_axioms_ok": ax_ok,
        "audited_public_theorems": decl_count,
        "zero_axiom_theorems": zero_count,
        "propext_only_theorems": propext_count,
        "forbidden_axiom_count": len(forbidden_hits),
        "per_module_axioms": {
            mod: {"zero_axiom": pair[0], "propext": pair[1], "total": pair[0] + pair[1]}
            for mod, pair in module_counts.items()
        },
        "challenge_ok": ch_ok,
        "challenge_examples": ch_examples,
        "challenge_pins": len(ch_pins),
        "challenge_pins_zero_axiom": ch_guard_zero,
        "challenge_pins_propext": ch_guard_propext,
        "comparator_ok": comp_ok,
        "palomar_kernels_passed": len(comp_root.get("paranoid_kernel_receipt", {}).get("kernels_passed", [])),
        "golden_vectors_replay_ok": gv_replay_ok,
        "golden_vectors_sha256": gv_disk_sha,
        "golden_vectors_total": int(gv_doc.get("total_vectors", 0)),
        "neg_controls_ok": neg_ok,
        "neg_controls_total": len(neg_files),
        "neg_controls_rejected": neg_rejected,
    }


def check_c11_and_audits(repo: Path, failures: list[str]) -> dict[str, Any]:
    parity = json.loads((repo / "artifacts" / "c11_parity_receipt.json").read_text(encoding="utf-8"))
    parity_ok = (
        parity.get("total_vectors") == 160
        and parity.get("matched_vectors") == 160
        and float(parity.get("agreement_rate", 0.0)) == 1.0
        and float(parity.get("pearson_r", 0.0)) == 1.0
        and parity.get("asan_ubsan_errors") == 0
        and parity.get("zero_day_embargo_triggered") is False
        and parity.get("verdict") == "PASS_EXACT_PARITY"
        and parity.get("golden_vectors_sha256") == EXPECTED_GOLDEN_SHA256
        and parity.get("mismatches") == []
        and parity.get("per_case") == EXPECTED_PER_CASE_VECTORS
    )
    if not parity_ok:
        failures.append("c11_parity_receipt.json failed exact 160/160 parity checks")

    reintro = json.loads((repo / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    reintro_cases = reintro.get("cases", [])
    reintro_ok = (
        reintro.get("ok") is True
        and reintro.get("passed") is True
        and reintro.get("total_cases") == 8
        and reintro.get("passed_cases") == 8
        and reintro.get("live_repo_unchanged") is True
        and len(reintro_cases) == 8
    )
    up_dir = repo / "third_party" / "musl"
    spec = json.loads((repo / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    spec_by_id = {str(c["case_id"]): c for c in spec.get("cases", [])}
    for idx, c in enumerate(reintro_cases, start=1):
        cid = f"B{idx}"
        s_item = spec_by_id.get(cid, {})
        patch_path = repo / str(s_item.get("patch", f"patches/{cid}.diff"))
        got_id = c.get("case_id") or c.get("id")
        if (
            got_id != cid
            or c.get("verdict") != "PASS_BUG_CAUGHT"
            or not patch_path.is_file()
            or sha256_lf(patch_path)[0] != s_item.get("patch_sha256")
        ):
            reintro_ok = False
            failures.append(f"rc_cve_reintro_receipt case failure on {cid}")
        if up_dir.is_dir() and patch_path.is_file():
            chk = subprocess.run(
                ["git", "apply", "--check", str(patch_path.resolve())],
                cwd=str(up_dir),
                capture_output=True,
                text=True,
                env=base_env(),
                check=False,
            )
            if chk.returncode != 0:
                reintro_ok = False
                failures.append(f"git apply --check failed for {cid}: {chk.stderr.strip()}")
    if not reintro_ok:
        failures.append("rc_cve_reintro_receipt.json failed 8/8 PASS_BUG_CAUGHT checks")

    live_audit = json.loads((repo / "artifacts" / "live_audit_report.json").read_text(encoding="utf-8"))
    live_ok = (
        live_audit.get("status") == "CLEAR_PUBLIC_PATCHED_UPSTREAM"
        and live_audit.get("auto_embargo_latched") is False
        and live_audit.get("unpatched_defects_found") == 0
        and live_audit.get("fixes_verified_present") == 8
    )
    if not live_ok:
        failures.append("live_audit_report.json failed Phase-4 CLEAR_PUBLIC_PATCHED_UPSTREAM check")

    return {
        "c11_parity_ok": parity_ok,
        "c11_total_vectors": int(parity.get("total_vectors", 0)),
        "c11_matched_vectors": int(parity.get("matched_vectors", 0)),
        "c11_pearson_r": float(parity.get("pearson_r", 0.0)),
        "c11_asan_ubsan_errors": int(parity.get("asan_ubsan_errors", -1)),
        "zero_day_embargo_triggered": bool(parity.get("zero_day_embargo_triggered", True)),
        "cve_reintro_ok": reintro_ok,
        "cve_reintro_passed_cases": int(reintro.get("passed_cases", 0)),
        "cve_reintro_live_repo_unchanged": bool(reintro.get("live_repo_unchanged", False)),
        "live_audit_ok": live_ok,
    }


def check_dual_tcb(repo: Path, failures: list[str]) -> dict[str, Any]:
    tcb = scan_trust_boundary(repo, tier1_cap_pct=5.0)
    st = run_hard_negative_self_tests()
    four = tcb["four_strata_project_owned"]
    five = tcb["five_strata_repo_sum"]

    tcb_ok = (
        bool(tcb["ok"])
        and bool(tcb["anti_goodhart_vendor_excluded"])
        and float(four["tier1_pct_project_owned"]) <= 5.0
        and bool(four["partition_sum_exact"])
        and not tcb["security_scans"]["lean_holes_found"]
        and not tcb["security_scans"]["c_dangerous_calls_found"]
        and not tcb["security_scans"]["python_forbidden_calls_found"]
    )
    disk_tcb_path = repo / "artifacts" / "trust_boundary_report.json"
    if disk_tcb_path.is_file():
        disk_tcb = json.loads(disk_tcb_path.read_text(encoding="utf-8"))
        if (
            disk_tcb.get("four_strata_project_owned") != four
            or disk_tcb.get("five_strata_repo_sum") != five
        ):
            tcb_ok = False
            failures.append("artifacts/trust_boundary_report.json is stale relative to live repo LOC")

    st_ok = bool(st["ok"]) and st["passed_checks"] == st["total_checks"] and st["total_checks"] >= 14
    if not tcb_ok:
        failures.append("Dual-TCB boundary check failed")
    if not st_ok:
        failures.append(f"trust_audit hard-negative self-test failed: {st['checks']}")

    return {
        "ok": tcb_ok and st_ok,
        "anti_goodhart_vendor_excluded": bool(tcb["anti_goodhart_vendor_excluded"]),
        "tier1_loc": int(four["stratum1_tier1_security_spec_loc"]),
        "tier2_loc": int(four["stratum2_tier2_models_loc"]),
        "proofs_loc": int(four["stratum3_disjoint_proofs_loc"]),
        "safe_host_loc": int(four["stratum4_safe_host_code_loc"]),
        "project_owned_total_loc": int(four["project_owned_total_loc"]),
        "tier1_pct_project_owned": float(four["tier1_pct_project_owned"]),
        "vendored_canon_loc": int(five["stratum5_vendored_canon_loc"]),
        "five_strata_total_loc": int(five["five_strata_total_loc"]),
        "tier1_pct_five_strata": float(five["tier1_pct_five_strata"]),
        "self_test_ok": st_ok,
        "self_test_passed": int(st["passed_checks"]),
        "self_test_total": int(st["total_checks"]),
    }


def check_text_hygiene(repo: Path, failures: list[str]) -> dict[str, Any]:
    bom_files: list[str] = []
    cr_files: list[str] = []
    leak_files: list[str] = []

    for root, dirs, filenames in os.walk(repo):
        dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            p = Path(root) / fn
            if p.suffix.lower() not in TEXT_EXTS and fn not in {
                ".gitignore",
                ".gitattributes",
                "lean-toolchain",
                "Makefile",
                "LICENSE",
            }:
                continue
            rel = p.relative_to(repo).as_posix()
            raw = p.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                bom_files.append(rel)
            if b"\r" in raw:
                cr_files.append(rel)
            txt = raw.decode("utf-8", errors="replace")
            if HOST_LEAK_RE.search(txt):
                leak_files.append(rel)

    hygiene_ok = not (bom_files or cr_files or leak_files)
    if bom_files:
        failures.append(f"UTF-8 BOM detected: {bom_files}")
    if cr_files:
        failures.append(f"CR byte detected: {cr_files}")
    if leak_files:
        failures.append(f"host-path or username leak detected: {leak_files}")

    return {
        "ok": hygiene_ok,
        "bom_count": len(bom_files),
        "cr_count": len(cr_files),
        "host_path_leak_count": len(leak_files),
    }


def verify_sha256sums_if_present(
    repo: Path,
    report_rel: str,
    pending_report_bytes: bytes | None,
    failures: list[str],
) -> bool:
    sums_path = repo / "SHA256SUMS.txt"
    if not sums_path.is_file():
        return True
    ok = True
    for lineno, raw_line in enumerate(sums_path.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        m = re.match(r"^([0-9a-f]{64})\s{2}(.+)$", line)
        if not m:
            ok = False
            failures.append(f"SHA256SUMS.txt malformed line {lineno}")
            continue
        expected, rel = m.group(1), m.group(2)
        if rel == report_rel and pending_report_bytes is not None:
            actual = hashlib.sha256(pending_report_bytes).hexdigest()
        else:
            fp = repo / rel
            if not fp.is_file():
                ok = False
                failures.append(f"SHA256SUMS.txt missing file: {rel}")
                continue
            actual = sha256_raw(fp)
        if actual != expected:
            ok = False
            failures.append(f"SHA256SUMS.txt hash mismatch: {rel}")
    return ok


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="MuslCodeCert deterministic single-entry verifier")
    ap.add_argument("--repo", default="", help="Repository root path")
    ap.add_argument("--strict", action="store_true", help="Fail closed on all gates")
    ap.add_argument("--require-no-remotes", action="store_true", help="Require 0 git remotes")
    ap.add_argument("--write", default="", help="Optional path to write JSON report (default: stdout only)")
    args = ap.parse_args(argv)

    repo = Path(args.repo).resolve() if args.repo else REPO_ROOT
    failures: list[str] = []

    if args.require_no_remotes and (repo / ".git").exists():
        rp = subprocess.run(
            ["git", "-C", str(repo), "remote"],
            capture_output=True,
            text=True,
            env=base_env(),
            check=False,
        )
        if rp.stdout.strip():
            failures.append(f"git remotes present: {rp.stdout.strip()}")

    pins = check_pins(repo, failures)
    lean = check_lean_tower(repo, failures)
    c11 = check_c11_and_audits(repo, failures)
    tcb = check_dual_tcb(repo, failures)
    hygiene = check_text_hygiene(repo, failures)

    out_path = None
    report_rel = ""
    if args.write:
        out_path = Path(args.write) if Path(args.write).is_absolute() else (repo / args.write)
        try:
            report_rel = out_path.resolve().relative_to(repo.resolve()).as_posix()
        except ValueError:
            report_rel = out_path.name

    pre_ok = not failures
    report: dict[str, Any] = {
        "schema_version": "musl-codecert-verify-all-v1",
        "project": "MuslCodeCert",
        "version": "1.0.0",
        "target": "musl v1.2.6",
        "ok": pre_ok,
        "verdict": "PASS_ALL_VERIFIED" if pre_ok else "FAIL_VERIFICATION",
        "pins": pins,
        "lean": lean,
        "c11_and_audits": c11,
        "dual_tcb": tcb,
        "text_hygiene": hygiene,
        "sha256sums_verified_when_present": True,
        "failures": list(failures),
    }

    encoded = (json.dumps(report, indent=2) + "\n").encode("utf-8")
    sums_ok = verify_sha256sums_if_present(
        repo,
        report_rel=report_rel,
        pending_report_bytes=encoded if out_path is not None else None,
        failures=failures,
    )
    if not sums_ok:
        report["sha256sums_verified_when_present"] = False
        report["ok"] = False
        report["verdict"] = "FAIL_VERIFICATION"
        report["failures"] = list(failures)
        encoded = (json.dumps(report, indent=2) + "\n").encode("utf-8")

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(encoded)

    sys.stdout.write(encoded.decode("utf-8"))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
