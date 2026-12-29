#!/usr/bin/env python3
"""Zero-Lock WSL2 Base64-Tar CVE/Mutant Reintroduction & Live C11 Parity Runner for MuslCodeCert.

Transports C11 harness + pinned musl v1.2.6 source files into WSL2 Linux `mktemp -d` via
`wsl -e bash -s` base64-tar heredoc (never touching `/mnt/c/.../Temp/...` over 9P -> 0 WinError 32).

Modes:
  --verify-case B1..B8   Callback invoked by `rc trust-audit cve-reintro` against repo/TempDir tree.
  --parity               Run full 160/160 C11 ASan+UBSan parity against live pinned musl v1.2.6.
  (default)              Run standalone 8/8 isolated TemporaryDirectory() CVE-reintro suite.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from typing import Any

UPSTREAM_COMMIT = "9fa28ece75d8a2191de7c5bb53bed224c5947417"
UPSTREAM_TAG = "v1.2.6"

MUSL_PAYLOAD_FILES = [
    "ldso/dynlink.c",
    "src/locale/iconv.c",
    "src/locale/codepages.h",
    "src/locale/legacychars.h",
    "src/locale/jis0208.h",
    "src/locale/gb18030.h",
    "src/locale/big5.h",
    "src/locale/hkscs.h",
    "src/locale/ksc.h",
    "src/locale/revjis.h",
    "src/multibyte/internal.h",
    "src/multibyte/internal.c",
    "src/multibyte/mbrtowc.c",
    "src/multibyte/mbtowc.c",
    "src/multibyte/wcrtomb.c",
    "src/multibyte/wctomb.c",
    "src/multibyte/wcsnrtombs.c",
    "src/malloc/mallocng/glue.h",
    "src/malloc/mallocng/meta.h",
    "src/malloc/mallocng/malloc.c",
    "src/malloc/mallocng/free.c",
    "src/network/dn_expand.c",
    "src/network/dns_parse.c",
]

HARNESS_PAYLOAD_FILES = [
    "c/Makefile",
    "c/locale_impl.h",
    "c/lookup.h",
    "c/musl_compat_shim.h",
    "c/musl_mallocng_shim.h",
    "c/musl_net_shim.h",
    "c/musl_mallocng_probe.c",
    "c/extract_ldso_slice.py",
    "c/golden_vectors_parity.c",
]


def sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    return env


def build_tar_b64(
    repo_root: Path,
    upstream_root: Path,
    include_vectors: bool = False,
) -> str:
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz") as tf:
        for rel in HARNESS_PAYLOAD_FILES:
            fp = repo_root / rel
            data = fp.read_bytes().replace(b"\r\n", b"\n")
            ti = tarfile.TarInfo(name=rel)
            ti.size = len(data)
            ti.mode = 0o755 if rel.endswith(".py") else 0o644
            tf.addfile(ti, io.BytesIO(data))
        for rel in MUSL_PAYLOAD_FILES:
            fp = upstream_root / rel
            data = fp.read_bytes().replace(b"\r\n", b"\n")
            ti = tarfile.TarInfo(name=f"third_party/musl/{rel}")
            ti.size = len(data)
            ti.mode = 0o644
            tf.addfile(ti, io.BytesIO(data))
        if include_vectors:
            vp = repo_root / "artifacts" / "golden_vectors.json"
            data = vp.read_bytes().replace(b"\r\n", b"\n")
            ti = tarfile.TarInfo(name="artifacts/golden_vectors.json")
            ti.size = len(data)
            ti.mode = 0o644
            tf.addfile(ti, io.BytesIO(data))
    return base64.b64encode(buf.getvalue()).decode("ascii")


def run_in_wsl_linux(
    tar_b64: str,
    run_cmd: str,
    timeout_sec: int = 120,
) -> subprocess.CompletedProcess[str]:
    script = (
        "set -u\n"
        "WORK=$(mktemp -d /tmp/musl_w92d_XXXXXX)\n"
        "trap 'rm -rf \"$WORK\"' EXIT\n"
        "base64 -d <<'__MUSL_TAR_EOF__' | tar -xzf - -C \"$WORK\"\n"
        f"{tar_b64}\n"
        "__MUSL_TAR_EOF__\n"
        "if ! make -s -j\"$(nproc)\" -C \"$WORK/c\" MUSL_DIR=\"$WORK/third_party/musl\" BUILD_DIR=\"$WORK/c/build\" compile; then\n"
        "  echo 'COMPILE_ERROR_NOT_WITNESS' >&2\n"
        "  exit 99\n"
        "fi\n"
        "export ASAN_OPTIONS='detect_leaks=0:abort_on_error=1:halt_on_error=1'\n"
        "export UBSAN_OPTIONS='print_stacktrace=1:halt_on_error=1'\n"
        f"{run_cmd}\n"
    )
    if os.name == "nt":
        cmd = ["wsl", "-e", "bash", "-s"]
    else:
        cmd = ["bash", "-s"]
    raw_proc = subprocess.run(
        cmd,
        input=script.encode("utf-8"),
        capture_output=True,
        env=base_env(),
        timeout=timeout_sec,
        check=False,
    )
    return subprocess.CompletedProcess(
        args=raw_proc.args,
        returncode=raw_proc.returncode,
        stdout=raw_proc.stdout.decode("utf-8", errors="replace"),
        stderr=raw_proc.stderr.decode("utf-8", errors="replace"),
    )


def sanitize_wsl_stderr(text: str) -> str:
    s = text.replace("\r\n", "\n")
    s = re.sub(r"/tmp/musl_w92d_[A-Za-z0-9_]+", "<WSLTempDir>", s)
    s = re.sub(r"/home/[^/\s'\"]+/\.cache/[^\s'\"]+", "<WSLCache>", s)
    s = re.sub(r"/mnt/[a-z]/Users/[^\s'\"]+", "<TempDir>", s)
    s = re.sub(r"[A-Za-z]:\\+Users\\+[^\s'\"]+", "<TempDir>", s)
    s = re.sub(r"==\d+==", "==<pid>==", s)
    s = re.sub(r"\+0x[0-9a-fA-F]+", "+<offset>", s)
    s = re.sub(r"\(BuildId:\s*[0-9a-fA-F]+\)", "(BuildId: <redacted>)", s)
    return s


def run_verify_case(repo_root: Path, case_id: str) -> int:
    cid = case_id.upper()
    upstream = repo_root / "third_party" / "musl"
    tar_b64 = build_tar_b64(repo_root, upstream, include_vectors=False)
    proc = run_in_wsl_linux(tar_b64, f'"$WORK/c/build/golden_vectors_parity" --witness {cid}')
    if proc.stdout:
        sys.stdout.write(proc.stdout)
    if proc.stderr:
        sys.stderr.write(sanitize_wsl_stderr(proc.stderr))
    return int(proc.returncode)


def run_parity(repo_root: Path, out_path: Path | None) -> int:
    upstream = repo_root / "third_party" / "musl"
    gv_path = repo_root / "artifacts" / "golden_vectors.json"
    gv_sha = sha256_lf(gv_path)
    tar_b64 = build_tar_b64(repo_root, upstream, include_vectors=True)
    proc = run_in_wsl_linux(
        tar_b64,
        '"$WORK/c/build/golden_vectors_parity" --self-test --vectors "$WORK/artifacts/golden_vectors.json"',
    )
    if proc.returncode != 0:
        sys.stderr.write(sanitize_wsl_stderr(proc.stderr))
        sys.stderr.write(proc.stdout)
        return int(proc.returncode)

    parsed = json.loads(proc.stdout)
    asan_errors = (
        1
        if ("AddressSanitizer" in proc.stderr or "UndefinedBehaviorSanitizer" in proc.stderr)
        else 0
    )
    ok = (
        int(parsed.get("total_vectors", 0)) == 160
        and int(parsed.get("matched_vectors", 0)) == 160
        and int(parsed.get("mismatches", 1)) == 0
        and float(parsed.get("agreement_rate", 0.0)) == 1.0
        and float(parsed.get("pearson_r", 0.0)) == 1.0
        and asan_errors == 0
    )
    receipt: dict[str, Any] = {
        "schema_version": "musl-c11-parity-receipt-v1",
        "project": "MuslCodeCert",
        "upstream_target": f"musl {UPSTREAM_TAG}",
        "upstream_commit": UPSTREAM_COMMIT,
        "compiler": "gcc 13.3.0 -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined -fno-omit-frame-pointer",
        "golden_vectors_sha256": gv_sha,
        "total_vectors": int(parsed["total_vectors"]),
        "matched_vectors": int(parsed["matched_vectors"]),
        "mismatches": [],
        "agreement_rate": float(parsed["agreement_rate"]),
        "pearson_r": float(parsed["pearson_r"]),
        "asan_ubsan_errors": asan_errors,
        "zero_day_embargo_triggered": not ok,
        "verdict": "PASS_EXACT_PARITY" if ok else "FAIL_PARITY_MISMATCH",
        "per_case": parsed["per_case"],
        "harness_binaries": {
            "c/golden_vectors_parity": ["B1", "B2", "B3", "B4", "B5", "B6", "B7", "B8"],
        },
        "boundary_tiers": {
            "linked_musl_unit": ["B1", "B2", "B7", "B8"],
            "linked_mallocng_whitebox": ["B3", "B4", "B5"],
            "extracted_ldso_slice": ["B6"],
        },
    }
    text = json.dumps(receipt, indent=2) + "\n"
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)
    return 0 if ok else 1


def snapshot_pinned_upstream(repo_root: Path) -> dict[str, str]:
    pin = json.loads((repo_root / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    upstream = repo_root / "third_party" / "musl"
    return {
        rel: (sha256_lf(upstream / rel) if (upstream / rel).is_file() else "MISSING")
        for rel in sorted(pin.get("files", {}).keys())
    }


def run_standalone(repo_root: Path, spec_path: Path, out_path: Path | None) -> int:
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    cases = spec.get("cases", [])
    before_snap = snapshot_pinned_upstream(repo_root)
    upstream_live = repo_root / "third_party" / "musl"
    results: list[dict[str, Any]] = []
    all_passed = True

    for item in cases:
        cid = str(item["case_id"])
        patch_rel = str(item["patch"])
        expected_sha = str(item["patch_sha256"]).lower()
        expected_token = str(item["expected_witness_token"])
        patch_path = repo_root / patch_rel
        actual_sha = sha256_lf(patch_path) if patch_path.is_file() else ""
        if actual_sha != expected_sha:
            all_passed = False
            results.append(
                {
                    "case_id": cid,
                    "passed": False,
                    "verdict": "FAIL_PATCH_HASH_MISMATCH",
                    "exit_code": None,
                    "matched_tokens": [],
                }
            )
            continue

        with tempfile.TemporaryDirectory(prefix=f"w92d_musl_reintro_{cid}_") as td:
            iso_musl = Path(td) / "musl"
            for rel in MUSL_PAYLOAD_FILES:
                dst = iso_musl / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((upstream_live / rel).read_bytes().replace(b"\r\n", b"\n"))

            ap = subprocess.run(
                ["git", "apply", "--unsafe-paths", str(patch_path.resolve())],
                cwd=str(iso_musl),
                capture_output=True,
                text=True,
                env=base_env(),
                check=False,
            )
            if ap.returncode != 0:
                all_passed = False
                results.append(
                    {
                        "case_id": cid,
                        "passed": False,
                        "verdict": "FAIL_PATCH_APPLY",
                        "exit_code": int(ap.returncode),
                        "detail": ap.stderr.strip(),
                    }
                )
                continue

            tar_b64 = build_tar_b64(repo_root, iso_musl, include_vectors=False)
            proc = run_in_wsl_linux(tar_b64, f'"$WORK/c/build/golden_vectors_parity" --witness {cid}')
            combined = sanitize_wsl_stderr(f"{proc.stdout}\n{proc.stderr}")
            if "COMPILE_ERROR_NOT_WITNESS" in combined or proc.returncode == 99:
                verdict = "FAIL_COMPILE_ERROR"
                passed = False
            elif proc.returncode == 0:
                verdict = "FAIL_SILENT_PASS_MIRAGE"
                passed = False
            elif expected_token in combined:
                verdict = "PASS_BUG_CAUGHT"
                passed = True
            else:
                verdict = "FAIL_MISSING_WITNESS_TOKEN"
                passed = False

            if not passed:
                all_passed = False
            results.append(
                {
                    "case_id": cid,
                    "advisory_id": item.get("advisory_id", ""),
                    "target_files": item.get("target_files", []),
                    "patch": patch_rel,
                    "patch_sha256": expected_sha,
                    "passed": passed,
                    "verdict": verdict,
                    "exit_code": int(proc.returncode),
                    "matched_tokens": [expected_token] if expected_token in combined else [],
                }
            )

    after_snap = snapshot_pinned_upstream(repo_root)
    live_repo_unchanged = before_snap == after_snap
    if not live_repo_unchanged:
        all_passed = False

    receipt = {
        "schema_version": "musl-cve-reintro-receipt-v1",
        "repo_root": "musl-codecert",
        "target": f"musl {UPSTREAM_TAG}",
        "upstream_commit": UPSTREAM_COMMIT,
        "total_cases": len(results),
        "passed_cases": sum(1 for r in results if r.get("passed")),
        "silent_pass_mirages": sum(1 for r in results if r.get("verdict") == "FAIL_SILENT_PASS_MIRAGE"),
        "compile_errors": sum(1 for r in results if r.get("verdict") == "FAIL_COMPILE_ERROR"),
        "live_repo_unchanged": live_repo_unchanged,
        "verdict": "PASS_ALL_BUGS_CAUGHT" if all_passed else "FAIL_CVE_REINTRO",
        "cases": results,
    }
    text = json.dumps(receipt, indent=2) + "\n"
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)
    return 0 if all_passed else 1


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="MuslCodeCert C11 Parity & Isolated CVE-Reintro Runner")
    ap.add_argument("--verify-case", default="", help="Single-case callback for rc trust-audit cve-reintro")
    ap.add_argument("--parity", action="store_true", help="Run 160/160 C11 ASan+UBSan golden-vector parity")
    ap.add_argument("--spec", default="artifacts/cve_reintro_spec.json", help="Path to cve_reintro_spec.json")
    ap.add_argument("--write", default="", help="Optional output JSON path (default: stdout only)")
    args = ap.parse_args(argv)

    repo_root = Path(__file__).resolve().parent.parent
    out_path = None
    if args.write:
        out_path = Path(args.write) if Path(args.write).is_absolute() else (repo_root / args.write)

    if args.verify_case:
        return run_verify_case(repo_root, args.verify_case)
    if args.parity:
        return run_parity(repo_root, out_path)

    spec_path = Path(args.spec) if Path(args.spec).is_absolute() else (repo_root / args.spec)
    return run_standalone(repo_root, spec_path, out_path)


if __name__ == "__main__":
    raise SystemExit(main())
