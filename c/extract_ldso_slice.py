#!/usr/bin/env python3
"""Deterministically extract verbatim AT_SECURE guard lines from pinned third_party/musl/ldso/dynlink.c.

Anchors strictly on immutable comments/statements outside all patches/*.diff hunks and fails
closed unless each anchor matches exactly once.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

START_ANCHOR = "libc.page_size = aux[AT_PAGESZ];"
END_ANCHOR = "/* Activate error handler function */"


def extract_slice(dynlink_path: Path, out_path: Path) -> int:
    text = dynlink_path.read_text(encoding="utf-8").replace("\r\n", "\n")
    starts = [i for i, ln in enumerate(text.splitlines()) if START_ANCHOR in ln]
    ends = [i for i, ln in enumerate(text.splitlines()) if END_ANCHOR in ln]
    if len(starts) != 1 or len(ends) != 1 or starts[0] >= ends[0]:
        sys.stderr.write(
            f"ERROR: ldso anchor match failed (starts={starts}, ends={ends}) in {dynlink_path}\n"
        )
        return 1
    lines = text.splitlines()[starts[0] + 1 : ends[0]]
    out_path.parent.mkdir(parents=True, exist_ok=True)
    header = "/* Auto-extracted verbatim from third_party/musl/ldso/dynlink.c (AT_SECURE guard) */\n"
    out_path.write_text(header + "\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Extract verbatim AT_SECURE slice from musl ldso/dynlink.c")
    ap.add_argument("dynlink", help="Path to ldso/dynlink.c")
    ap.add_argument("out", help="Output .inc path")
    args = ap.parse_args(argv)
    return extract_slice(Path(args.dynlink), Path(args.out))


if __name__ == "__main__":
    raise SystemExit(main())
