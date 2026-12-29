#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB boundary auditor and hard-negative self-test for MuslCodeCert.

Enforces:
- 4-strata project-owned partition:
    Stratum 1 (Tier-1 SecuritySpec): lean/MuslCodeCert/Spec/SecuritySpec.lean (<= 5.0% project LOC)
    Stratum 2 (Tier-2 Models):       lean/MuslCodeCert/Spec/{M1IconvUtf8,M2Wcsnrtombs,M3Mallocng,M4LdsoDns,VectorSchema}.lean
    Stratum 3 (Disjoint Proofs):     remaining lean/**/*.lean (excluding lean/Vendor/ and lean/neg/)
    Stratum 4 (Safe Host Code):      c/*.{c,h,py}, scripts/*.py, tests/*.py (excluding c/build/)
- Stratum 5 (Vendored Shared Proof Canon): lean/Vendor/ConstellationCoreSingle.lean (`v2.10.0`)
  STRICTLY EXCLUDED from both Tier-1 numerator and denominator.
- String/char-literal-aware C11 lexer, nested interpolation & primed-ident-aware Lean scanner,
  and zero-exemption Python stdlib `ast.parse`/`ast.walk` scanner (ESC-02).
"""

from __future__ import annotations

import argparse
import ast
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

TIER1_FILES = {"lean/MuslCodeCert/Spec/SecuritySpec.lean"}
TIER2_FILES = {
    "lean/MuslCodeCert/Spec/M1IconvUtf8.lean",
    "lean/MuslCodeCert/Spec/M2Wcsnrtombs.lean",
    "lean/MuslCodeCert/Spec/M3Mallocng.lean",
    "lean/MuslCodeCert/Spec/M4LdsoDns.lean",
    "lean/MuslCodeCert/Spec/VectorSchema.lean",
}
VENDOR_PREFIX = "lean/Vendor/"
EXCLUDED_DIRS = {
    "third_party",
    ".git",
    ".lake",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "out",
    "tmp",
    "bin",
    "build",
}
LEAN_HOLE_RE = re.compile(r"\b(sorry|sorryAx|admit|native_decide)\b")
LEAN_CHAR_LIT_RE = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|[^\n])|[^'\\\n])'")
LEAN_NAME_LIT_RE = re.compile(r"`{1,2}[A-Za-z_][A-Za-z0-9_.']*")
C_DANGEROUS_RE = re.compile(r"\b(system|popen|execve|execl|execlp|execvp)\s*\(")
PY_FORBIDDEN_CALLS = {"eval", "exec", "__import__"}
PY_FORBIDDEN_ATTRS = {("os", "system"), ("os", "popen"), ("pickle", "loads")}
PY_FORBIDDEN_DYNAMIC_ATTRS = {"eval", "exec", "__import__", "system", "popen", "loads"}


def _is_lean_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def strip_lean_comments(src: str) -> str:
    """Strip Lean line (--) and nested block (/- ... -/) comments preserving strings & char literals."""
    out: list[str] = []
    i, n, depth, in_str = 0, len(src), 0, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'" and (i == 0 or not _is_lean_ident_char(src[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(src, i)
            if m:
                out.append(m.group(0))
                i = m.end()
            else:
                out.append(ch)
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def _match_lean_interp_opener(code: str, i: int) -> int:
    """Return opener length if `code[i:]` starts an `<ident>!\"` interpolated string (e.g. s!\", m!\", f!\")."""
    n = len(code)
    if i > 0 and _is_lean_ident_char(code[i - 1]):
        return 0
    if not (code[i].isalpha() or code[i] == "_"):
        return 0
    j = i
    while j < n and _is_lean_ident_char(code[j]):
        j += 1
    if j + 1 < n and code[j] == "!" and code[j + 1] == '"':
        return (j + 2) - i
    return 0


def strip_lean_literals_for_scan(code: str) -> str:
    """Mask Lean plain/raw strings, char & Name literals while keeping nested `<ident>!\"{...}\"` live."""
    out: list[str] = []
    i, n = 0, len(code)
    in_interp_str = False
    interp_brace_depth = 0
    interp_brace_stack: list[int] = []
    while i < n:
        ch = code[i]
        if in_interp_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == "{":
                in_interp_str = False
                interp_brace_stack.append(interp_brace_depth)
                interp_brace_depth = 1
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                in_interp_str = False
                out.append(" ")
            elif ch == "\n":
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if interp_brace_depth > 0:
            if ch == "{":
                interp_brace_depth += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_brace_depth -= 1
                if interp_brace_depth == 0:
                    interp_brace_depth = interp_brace_stack.pop() if interp_brace_stack else 0
                    in_interp_str = True
                    out.append(" ")
                else:
                    out.append(ch)
                i += 1
                continue
        # Raw strings r#"..."#
        if ch == "r" and (i == 0 or not _is_lean_ident_char(code[i - 1])):
            j = i + 1
            while j < n and code[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and code[j] == '"':
                closer = '"' + ("#" * hashes)
                end_pos = code.find(closer, j + 1)
                if end_pos != -1:
                    seg = code[i : end_pos + len(closer)]
                    out.append("".join("\n" if c == "\n" else " " for c in seg))
                    i = end_pos + len(closer)
                    continue
        # Any <ident>!"..." interpolated string (s!", m!", f!", panic!", ...)
        op_len = _match_lean_interp_opener(code, i)
        if op_len > 0:
            in_interp_str = True
            out.append(" " * op_len)
            i += op_len
            continue
        if ch == '"':
            out.append('"')
            i += 1
            while i < n:
                if code[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if code[i] == '"':
                    out.append('"')
                    i += 1
                    break
                out.append("\n" if code[i] == "\n" else " ")
                i += 1
            continue
        if ch == "'" and (i == 0 or not _is_lean_ident_char(code[i - 1])):
            m = LEAN_CHAR_LIT_RE.match(code, i)
            if m:
                out.append("'" + (" " * (m.end() - i - 2)) + "'")
                i = m.end()
                continue
        if ch == "`":
            m_name = LEAN_NAME_LIT_RE.match(code, i)
            if m_name:
                out.append(" " * (m_name.end() - i))
                i = m_name.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_c_comments(src: str) -> str:
    """String- and char-literal-aware C11 comment stripper."""
    out: list[str] = []
    i, n = 0, len(src)
    in_block = in_str = in_char = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_block:
            if ch == "*" and nxt == "/":
                in_block = False
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if in_char:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == "'":
                in_char = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        elif ch == "'":
            in_char = True
            out.append(ch)
            i += 1
        elif ch == "/" and nxt == "*":
            in_block = True
            i += 2
        elif ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def strip_c_literals_for_scan(code: str) -> str:
    out: list[str] = []
    i, n = 0, len(code)
    while i < n:
        ch = code[i]
        if ch in ('"', "'"):
            q = ch
            out.append(q)
            i += 1
            while i < n:
                if code[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if code[i] == q:
                    out.append(q)
                    i += 1
                    break
                out.append("\n" if code[i] == "\n" else " ")
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean_holes(src: str) -> list[str]:
    stripped = strip_lean_literals_for_scan(strip_lean_comments(src))
    return sorted(set(LEAN_HOLE_RE.findall(stripped)))


def scan_c_dangerous_calls(src: str) -> list[str]:
    stripped = strip_c_literals_for_scan(strip_c_comments(src))
    return sorted(set(C_DANGEROUS_RE.findall(stripped)))


def scan_python_forbidden_calls(src: str) -> list[str]:
    """Zero-exemption stdlib `ast.parse`/`ast.walk` scanner (direct, aliased, star-import, assign, getattr, shell)."""
    found: set[str] = set()
    tree = ast.parse(src)
    mod_aliases: dict[str, str] = {}
    sym_aliases: dict[str, tuple[str, str]] = {}
    star_mods: set[str] = set()
    var_aliases: dict[str, str] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                mod_aliases[alias.asname or alias.name] = alias.name
        elif isinstance(node, ast.ImportFrom) and node.module:
            for alias in node.names:
                if alias.name == "*":
                    star_mods.add(node.module)
                else:
                    sym_aliases[alias.asname or alias.name] = (node.module, alias.name)
        elif isinstance(node, ast.Assign):
            rhs = node.value
            tag = ""
            if isinstance(rhs, ast.Name):
                if rhs.id in PY_FORBIDDEN_CALLS:
                    tag = rhs.id
                elif rhs.id in sym_aliases:
                    m, a = sym_aliases[rhs.id]
                    if (m, a) in PY_FORBIDDEN_ATTRS or (m == "builtins" and a in PY_FORBIDDEN_CALLS):
                        tag = f"{m}.{a}"
            elif isinstance(rhs, ast.Attribute) and isinstance(rhs.value, ast.Name):
                m = mod_aliases.get(rhs.value.id, rhs.value.id)
                if (m, rhs.attr) in PY_FORBIDDEN_ATTRS or (m == "builtins" and rhs.attr in PY_FORBIDDEN_CALLS):
                    tag = f"{m}.{rhs.attr}"
            if tag:
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name):
                        var_aliases[tgt.id] = tag

    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        fn = node.func
        if isinstance(fn, ast.Name):
            if fn.id in PY_FORBIDDEN_CALLS:
                found.add(fn.id)
            elif fn.id in var_aliases:
                found.add(var_aliases[fn.id])
            elif fn.id in sym_aliases:
                mod, attr = sym_aliases[fn.id]
                if (mod, attr) in PY_FORBIDDEN_ATTRS or (mod == "builtins" and attr in PY_FORBIDDEN_CALLS):
                    found.add(f"{mod}.{attr}")
            elif fn.id == "getattr" and len(node.args) >= 2:
                arg1 = node.args[1]
                if isinstance(arg1, ast.Constant) and isinstance(arg1.value, str) and arg1.value in PY_FORBIDDEN_DYNAMIC_ATTRS:
                    found.add(f"getattr:{arg1.value}")
            else:
                for sm in star_mods:
                    if (sm, fn.id) in PY_FORBIDDEN_ATTRS or (sm == "builtins" and fn.id in PY_FORBIDDEN_CALLS):
                        found.add(f"{sm}.{fn.id}")
        elif isinstance(fn, ast.Attribute) and isinstance(fn.value, ast.Name):
            mod = mod_aliases.get(fn.value.id, fn.value.id)
            if (mod, fn.attr) in PY_FORBIDDEN_ATTRS or (mod == "builtins" and fn.attr in PY_FORBIDDEN_CALLS):
                found.add(f"{mod}.{fn.attr}")
        for kw in node.keywords:
            if kw.arg == "shell":
                if not (isinstance(kw.value, ast.Constant) and kw.value.value is False):
                    found.add("subprocess.shell!=False")
            elif kw.arg is None and isinstance(kw.value, ast.Dict):
                for k_node, v_node in zip(kw.value.keys, kw.value.values, strict=False):
                    if isinstance(k_node, ast.Constant) and k_node.value == "shell":
                        if not (isinstance(v_node, ast.Constant) and v_node.value is False):
                            found.add("subprocess.shell!=False")
    return sorted(found)


def strip_py_comments(src: str) -> str:
    return "\n".join(ln for ln in src.splitlines() if ln.strip() and not ln.strip().startswith("#"))


def count_nonempty_lines(text: str) -> int:
    return sum(1 for ln in text.splitlines() if ln.strip())


def evaluate_reintro_verdict(return_code: int, output_text: str, expected_token: str) -> str:
    if "COMPILE_ERROR_NOT_WITNESS" in output_text or return_code == 99:
        return "FAIL_COMPILE_ERROR"
    if return_code == 0:
        return "FAIL_SILENT_PASS_MIRAGE"
    if expected_token and expected_token in output_text:
        return "PASS_BUG_CAUGHT"
    return "FAIL_MISSING_WITNESS_TOKEN"


def scan_trust_boundary(repo_root: Path, tier1_cap_pct: float = 5.0) -> dict[str, Any]:
    strata: dict[str, list[dict[str, Any]]] = {
        "stratum1_tier1_security_spec": [],
        "stratum2_tier2_models": [],
        "stratum3_disjoint_proofs": [],
        "stratum4_safe_host_code": [],
        "stratum5_vendored_canon": [],
    }
    lean_holes: dict[str, list[str]] = {}
    c_dangerous: dict[str, list[str]] = {}
    py_forbidden: dict[str, list[str]] = {}

    for p in sorted(repo_root.rglob("*")):
        if not p.is_file():
            continue
        rel_parts = p.relative_to(repo_root).parts
        if any(part in EXCLUDED_DIRS for part in rel_parts):
            continue
        rel = p.relative_to(repo_root).as_posix()
        if rel.startswith("lean/neg/"):
            continue
        if p.suffix == ".lean":
            raw = p.read_text(encoding="utf-8")
            loc = count_nonempty_lines(strip_lean_comments(raw))
            holes = scan_lean_holes(raw)
            if holes:
                lean_holes[rel] = holes
            entry = {"path": rel, "loc": loc}
            if rel.startswith(VENDOR_PREFIX):
                strata["stratum5_vendored_canon"].append(entry)
            elif rel in TIER1_FILES:
                strata["stratum1_tier1_security_spec"].append(entry)
            elif rel in TIER2_FILES:
                strata["stratum2_tier2_models"].append(entry)
            else:
                strata["stratum3_disjoint_proofs"].append(entry)
        elif p.suffix in (".c", ".h") and rel_parts[0] in ("c", "patches", "scripts"):
            raw = p.read_text(encoding="utf-8")
            loc = count_nonempty_lines(strip_c_comments(raw))
            bad = scan_c_dangerous_calls(raw)
            if bad:
                c_dangerous[rel] = bad
            strata["stratum4_safe_host_code"].append({"path": rel, "loc": loc})
        elif p.suffix == ".py" and rel_parts[0] in ("c", "scripts", "comparator", "tests"):
            raw = p.read_text(encoding="utf-8")
            loc = count_nonempty_lines(strip_py_comments(raw))
            bad_py = scan_python_forbidden_calls(raw)
            if bad_py:
                py_forbidden[rel] = bad_py
            strata["stratum4_safe_host_code"].append({"path": rel, "loc": loc})

    s1 = sum(x["loc"] for x in strata["stratum1_tier1_security_spec"])
    s2 = sum(x["loc"] for x in strata["stratum2_tier2_models"])
    s3 = sum(x["loc"] for x in strata["stratum3_disjoint_proofs"])
    s4 = sum(x["loc"] for x in strata["stratum4_safe_host_code"])
    s5 = sum(x["loc"] for x in strata["stratum5_vendored_canon"])
    project_owned = s1 + s2 + s3 + s4
    five_total = project_owned + s5
    t1_owned = round(100.0 * s1 / project_owned, 4) if project_owned else 0.0
    t1_five = round(100.0 * s1 / five_total, 4) if five_total else 0.0
    ok = (
        project_owned > 0
        and s1 > 0
        and t1_owned <= tier1_cap_pct
        and not lean_holes
        and not c_dangerous
        and not py_forbidden
    )
    return {
        "schema_version": "anti-goodhart-dual-tcb-v1",
        "anti_goodhart_vendor_excluded": True,
        "tier1_cap_pct": tier1_cap_pct,
        "ok": ok,
        "four_strata_project_owned": {
            "stratum1_tier1_security_spec_loc": s1,
            "stratum2_tier2_models_loc": s2,
            "stratum3_disjoint_proofs_loc": s3,
            "stratum4_safe_host_code_loc": s4,
            "project_owned_total_loc": project_owned,
            "tier1_pct_project_owned": t1_owned,
            "partition_sum_exact": (s1 + s2 + s3 + s4) == project_owned,
        },
        "five_strata_repo_sum": {
            "stratum5_vendored_canon_loc": s5,
            "five_strata_total_loc": five_total,
            "tier1_pct_five_strata": t1_five,
        },
        "security_scans": {
            "lean_holes_found": lean_holes,
            "c_dangerous_calls_found": c_dangerous,
            "python_forbidden_calls_found": py_forbidden,
        },
        "files_by_stratum": {k: len(v) for k, v in strata.items()},
        "strata": strata,
    }


def run_hard_negative_self_tests() -> dict[str, Any]:
    results: dict[str, bool] = {}

    # 1. anti_goodhart_vendor_excluded
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        (tmp / "lean/MuslCodeCert/Spec").mkdir(parents=True)
        (tmp / "lean/Vendor").mkdir(parents=True)
        (tmp / "lean/MuslCodeCert/Spec/SecuritySpec.lean").write_text(
            "\n".join(f"def spec{i} : Prop := True" for i in range(10)) + "\n", encoding="utf-8"
        )
        (tmp / "lean/MuslCodeCert/Spec/M1IconvUtf8.lean").write_text(
            "\n".join(f"def mod{i} : Nat := {i}" for i in range(90)) + "\n", encoding="utf-8"
        )
        r_before = scan_trust_boundary(tmp, tier1_cap_pct=5.0)
        (tmp / "lean/Vendor/ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def canon{i} : Nat := {i}" for i in range(500)) + "\n", encoding="utf-8"
        )
        r_after = scan_trust_boundary(tmp, tier1_cap_pct=5.0)
        results["anti_goodhart_vendor_excluded"] = (
            r_before["four_strata_project_owned"]["tier1_pct_project_owned"] == 10.0
            and r_after["four_strata_project_owned"]["tier1_pct_project_owned"] == 10.0
            and not r_after["ok"]
            and r_after["five_strata_repo_sum"]["stratum5_vendored_canon_loc"] == 500
        )

    # 2. reject_c_comment_string_literal_mask
    tricky_c = 'const char *p = "/*";\nint f(void) { return system("id"); }\n'
    results["reject_c_comment_string_literal_mask"] = "system" in scan_c_dangerous_calls(tricky_c)

    # 3. reject_lean_sorry_after_quote_char_literal
    quote_char_lean = 'def c : Char := \'"\'\ndef bad : Prop := sorry\n'
    results["reject_lean_sorry_after_quote_char_literal"] = "sorry" in scan_lean_holes(quote_char_lean)

    # 4. reject_lean_hole_after_primed_ident
    primed_lean = "theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n"
    results["reject_lean_hole_after_primed_ident"] = "sorry" in scan_lean_holes(primed_lean)

    # 5. reject_lean_hole_after_string_literal
    str_lean = 'def s : String := "https://example.com -- not a comment" ++ sorry\n'
    results["reject_lean_hole_after_string_literal"] = "sorry" in scan_lean_holes(str_lean)

    # 6. Lean interpolation evasions (ESC-02)
    results["reject_lean_s_interpolation_sorry"] = "sorry" in scan_lean_holes('def bad : String := s!"val = {sorry}"\n')
    results["reject_lean_nested_interpolation_sorry"] = "sorry" in scan_lean_holes('def bad : String := s!"a {s!"b {sorry}"}"\n')
    results["reject_lean_f_interpolation_sorry"] = "sorry" in scan_lean_holes('def bad := f!"hi {(sorry : Nat)}"\n')
    results["allow_lean_escaped_brace_and_plain_string"] = (
        scan_lean_holes('def ok1 : String := s!"a \\{sorry}"\ndef ok2 : String := "val = {sorry}"\n') == []
    )

    # 7. Python AST evasions (ESC-02)
    results["reject_python_eval_after_string_literal"] = "eval" in scan_python_forbidden_calls(
        'msg = "# not a comment"\nx = eval("1 + 1")\n'
    )
    results["reject_python_aliased_forbidden_call"] = "os.system" in scan_python_forbidden_calls(
        'from os import system as run_cmd\nrun_cmd("id")\n'
    )
    results["reject_python_assign_and_getattr"] = (
        "eval" in scan_python_forbidden_calls('f = eval\nf("1")\n')
        and "getattr:system" in scan_python_forbidden_calls('import os\ngetattr(os, "system")("id")\n')
    )
    results["reject_python_shell_true_kwarg"] = (
        "subprocess.shell!=False"
        in scan_python_forbidden_calls('import subprocess\nsubprocess.run("id", **{"shell": True})\n')
    )

    # 8. reject_silent_pass_mirage & reject_compile_error
    results["reject_silent_pass_mirage"] = (
        evaluate_reintro_verdict(0, "WITNESS_MUSL_ICONV_EUCKR_OOB", "WITNESS_MUSL_ICONV_EUCKR_OOB")
        == "FAIL_SILENT_PASS_MIRAGE"
    )
    results["reject_compile_error_not_witness"] = (
        evaluate_reintro_verdict(99, "COMPILE_ERROR_NOT_WITNESS", "WITNESS_MUSL_ICONV_EUCKR_OOB")
        == "FAIL_COMPILE_ERROR"
    )

    # 9. reject_corrupt_patch_apply
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        (tmp / "target.c").write_text("int ok = 1;\n", encoding="utf-8")
        bad_patch = tmp / "bad.diff"
        bad_patch.write_text(
            "--- a/target.c\n+++ b/target.c\n@@ -1,1 +1,1 @@\n-int nonexistent = 999;\n+int ok = 0;\n",
            encoding="utf-8",
        )
        proc = subprocess.run(
            ["git", "apply", "--check", str(bad_patch)], cwd=str(tmp), capture_output=True, text=True
        )
        results["reject_corrupt_patch_apply"] = proc.returncode != 0

    return {
        "ok": all(results.values()),
        "total_checks": len(results),
        "passed_checks": sum(1 for v in results.values() if v),
        "checks": results,
    }


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    subcmd = ""
    if raw_argv and raw_argv[0] in ("boundary", "self-test"):
        subcmd = raw_argv.pop(0)
    ap = argparse.ArgumentParser(description="MuslCodeCert Anti-Goodhart Dual-TCB Auditor")
    ap.add_argument("--repo", default=".")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--write", type=str, default="")
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(raw_argv)

    repo = Path(args.repo).resolve()
    if subcmd == "self-test":
        st = run_hard_negative_self_tests()
        b = scan_trust_boundary(repo)
        payload: dict[str, Any] = {
            "ok": bool(
                st["ok"]
                and not b["security_scans"]["lean_holes_found"]
                and not b["security_scans"]["c_dangerous_calls_found"]
                and not b["security_scans"]["python_forbidden_calls_found"]
            ),
            "self_test": st,
            "security_scans": b["security_scans"],
            "four_strata_project_owned": b["four_strata_project_owned"],
            "five_strata_repo_sum": b["five_strata_repo_sum"],
        }
    else:
        payload = scan_trust_boundary(repo)
        if args.self_test:
            st = run_hard_negative_self_tests()
            payload["self_test"] = st
            payload["ok"] = bool(payload["ok"] and st["ok"])

    out_str = json.dumps(payload, indent=2 if args.pretty else None) + "\n"
    if args.write:
        Path(args.write).write_text(out_str, encoding="utf-8", newline="\n")
    sys.stdout.write(out_str)
    return 0 if payload["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
