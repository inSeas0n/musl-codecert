#!/usr/bin/env python3
"""Read-only Phase-4 defensive live audit of pinned musl v1.2.6 (`9fa28ece75d8`).

Computes the defensive auto-embargo latch dynamically from pinned upstream commit,
LF-canonical file digests, live guard anchors, revert diff applicability, and C11 parity receipt.
Default `--write ""` prints JSON to stdout without modifying tracked files.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

EXPECTED_COMMIT = "9fa28ece75d8a2191de7c5bb53bed224c5947417"
EXPECTED_TAG = "v1.2.6"

GUARD_ANCHORS: list[tuple[str, str, str, str]] = [
    ("B1", "CVE-2025-26519", "src/locale/iconv.c", "if (k>4) goto ilseq;"),
    ("B2", "CVE-2020-28928", "src/multibyte/wcsnrtombs.c", "if (l>n) break;"),
    ("B3", "MUTANT-MALLOCNG-DOUBLE-FREE", "src/malloc/mallocng/meta.h", "assert(!(meta->freed_mask & (1u<<index)));"),
    ("B4", "MUTANT-MALLOCNG-SLOT-OOB", "src/malloc/mallocng/meta.h", "assert(index <= meta->last_idx);"),
    ("B5", "MUTANT-MALLOCNG-UNDERALLOC", "src/malloc/mallocng/meta.h", "if (n>size_classes[i]) i++;"),
    ("B6", "MUTANT-LDSO-ATSECURE-BYPASS", "ldso/dynlink.c", "if (!libc.secure) {"),
    ("B7", "CVE-2017-15650", "src/network/dn_expand.c", "for (i=0; i < end-base; i+=2)"),
    ("B8", "MUTANT-UTF8-OVERLONG", "src/multibyte/mbrtowc.c", "if (OOB(c,*s)) goto ilseq;"),
]


def base_env() -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["HIPPO_TELEMETRY"] = "0"
    env["CONNECTOME_DISABLE_LEDGER"] = "1"
    env["PYTHONUTF8"] = "1"
    env["ELAN_NO_UPDATE"] = "1"
    return env


def sha256_lf(path: Path) -> tuple[str, int]:
    norm = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(norm).hexdigest(), len(norm)


def run_audit(repo_root: Path) -> dict[str, Any]:
    up_dir = repo_root / "third_party" / "musl"
    pin = json.loads((repo_root / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    defects: list[str] = []
    checks: list[dict[str, Any]] = []

    head_sha = ""
    if up_dir.is_dir():
        p = subprocess.run(
            ["git", "-C", str(up_dir), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            env=base_env(),
            check=False,
        )
        head_sha = p.stdout.strip()
        if p.returncode != 0 or head_sha != EXPECTED_COMMIT:
            defects.append(f"upstream HEAD mismatch: got {head_sha!r}, expected {EXPECTED_COMMIT}")
    else:
        defects.append("third_party/musl directory missing")

    pinned_verified = 0
    for rel, meta in sorted(pin.get("files", {}).items()):
        fp = up_dir / rel
        if not fp.is_file():
            defects.append(f"missing pinned upstream file: {rel}")
            continue
        got_sha, got_len = sha256_lf(fp)
        if got_sha != meta.get("sha256_lf") or got_len != int(meta.get("bytes_lf", -1)):
            defects.append(f"pinned upstream digest drift: {rel}")
        else:
            pinned_verified += 1

    fixes_present = 0
    for case_id, adv, rel_file, anchor in GUARD_ANCHORS:
        patch_p = repo_root / "patches" / f"{case_id}.diff"
        src_p = up_dir / rel_file
        anchor_ok = src_p.is_file() and anchor in src_p.read_text(encoding="utf-8", errors="replace")
        apply_ok = False
        if up_dir.is_dir() and patch_p.is_file():
            chk = subprocess.run(
                ["git", "-C", str(up_dir), "apply", "--check", str(patch_p.resolve())],
                capture_output=True,
                text=True,
                env=base_env(),
                check=False,
            )
            apply_ok = chk.returncode == 0
        ok = anchor_ok and apply_ok
        if ok:
            fixes_present += 1
        else:
            defects.append(f"{case_id} ({adv}) fix check failed: anchor_ok={anchor_ok}, apply_ok={apply_ok}")
        checks.append(
            {
                "case_id": case_id,
                "advisory_id": adv,
                "target_file": rel_file,
                "guard_anchor_present": anchor_ok,
                "revert_diff_applies_cleanly": apply_ok,
                "status": "PATCHED_UPSTREAM" if ok else "UNPATCHED_OR_DRIFT",
            }
        )

    parity_path = repo_root / "artifacts" / "c11_parity_receipt.json"
    parity_clean = False
    if parity_path.is_file():
        parity = json.loads(parity_path.read_text(encoding="utf-8"))
        parity_clean = (
            parity.get("verdict") == "PASS_EXACT_PARITY"
            and parity.get("zero_day_embargo_triggered") is False
            and int(parity.get("asan_ubsan_errors", 1)) == 0
            and int(parity.get("matched_vectors", 0)) == 160
            and not parity.get("mismatches")
        )
        if not parity_clean:
            defects.append("c11_parity_receipt reports mismatch or sanitizer error (Phase-4 latch)")
    else:
        defects.append("artifacts/c11_parity_receipt.json missing")

    embargo = bool(defects) or not parity_clean
    return {
        "schema_version": "musl-live-audit-v1",
        "project": "MuslCodeCert",
        "upstream_repo": "https://github.com/kraj/musl",
        "upstream_official": "https://musl.libc.org/",
        "upstream_tag": EXPECTED_TAG,
        "upstream_commit": EXPECTED_COMMIT,
        "head_verified": head_sha == EXPECTED_COMMIT,
        "pinned_files_verified": pinned_verified,
        "pinned_files_total": len(pin.get("files", {})),
        "fixes_verified_present": fixes_present,
        "fixes_total": len(GUARD_ANCHORS),
        "parity_receipt_clean": parity_clean,
        "unpatched_defects_found": len(defects),
        "auto_embargo_latched": embargo,
        "status": "CLEAR_PUBLIC_PATCHED_UPSTREAM" if not embargo else "EMBARGO_AUTO_LATCHED",
        "disclosure_contact": "security@musl.libc.org",
        "disclosure_list": "https://www.openwall.com/lists/musl/",
        "defects": defects,
        "cases": checks,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Live Phase-4 defensive audit of pinned musl v1.2.6")
    ap.add_argument("--repo", default=".", help="Repository root")
    ap.add_argument("--write", default="", help="Optional output path (default: stdout only)")
    ap.add_argument("--pretty", action="store_true", help="Pretty-print JSON")
    args = ap.parse_args(argv)

    repo_root = Path(args.repo).resolve()
    report = run_audit(repo_root)
    text = json.dumps(report, indent=2 if args.pretty or args.write else None) + "\n"
    if args.write:
        out_p = Path(args.write) if Path(args.write).is_absolute() else (repo_root / args.write)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)
    return 0 if not report["auto_embargo_latched"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
