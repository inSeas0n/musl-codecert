<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="MuslCodeCert v1.0.0: Pure-Init Lean 4.37.0 and C11 ASan/UBSan Real-Code Formal Verification Suite for musl libc v1.2.6" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`valkey-codecert`](https://doi.org/10.5281/zenodo.25482274) · [Agent Index](llms.txt) · [Security Policy](SECURITY.md)
<!-- fleet:constellation:end -->

# MuslCodeCert: Pure-Init Lean 4.37.0 & C11 ASan/UBSan Real-Code Formal Verification Suite for `musl` (`v1.2.6`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![C11 Parity](https://img.shields.io/badge/C11%20ASan%2BUBSan-160%2F160%20(r%3D1.0)-7C3AED)](artifacts/c11_parity_receipt.json)
[![CVE Reintro](https://img.shields.io/badge/TempDir%20CVE--Reintro-8%2F8%20Caught-0D7A44)](artifacts/rc_cve_reintro_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.3752%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`)
real-code formal verification and non-vacuity `BugInjection/` disproof suite targeting **`musl` `v1.2.6`**
pinned read-only at commit **`9fa28ece75d8a2191de7c5bb53bed224c5947417`** (`MIT`, cross-verified
bit-for-bit across all `2,660` files against the official `musl-1.2.6.tar.gz` release tarball).

Consumes verbatim vendored **`ConstellationCore v2.10.0`** (`MemLayout`, `ByteSec`, `CertComb`,
`WireJson`) to bridge Lean `4.37.0` specifications directly to live `musl v1.2.6` C11 units compiled
under `gcc 13.3.0 -fsanitize=address,undefined` (`CLEAR_PUBLIC_PATCHED_UPSTREAM`,
`auto_embargo_latched = false`).

## Key Verified Results

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Proof Tower (`lean/`)** | **100 / 100** Lake jobs (`41` positive modules: `40` project + `1` vendored `ConstellationCore v2.10.0`), **64** audited project public theorems (`49 []`, `15 [propext]`, `0` choice/`Quot.sound`/`sorryAx`) | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` & Kernels #1–#7** | **5 / 5** paranoid replay kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **18** `example`s, **34** `#guard_msgs` pins (`21 []`, `13 [propext]`), **Kernel #6** `PASS_TRUSTED_CLOSURE` (`0` smuggled), **Kernel #7** `QED_LEAF` (`0` violations) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Live C11 ASan+UBSan Parity** | **160 / 160** Lean-emitted vectors (`80` accept / `80` reject, `agreement_rate = 1.0`, `pearson_r = 1.0`, `0` ASan/UBSan errors) against live compiled `musl v1.2.6` units | [`artifacts/c11_parity_receipt.json`](artifacts/c11_parity_receipt.json) · [`c/golden_vectors_parity.c`](c/golden_vectors_parity.c) |
| **`BugInjection/` & Isolated CVE-Reintro** | **8 / 8** constructive disproofs (`0 sorry`, `0` axioms) + **8 / 8 `PASS_BUG_CAUGHT`** in isolated `TemporaryDirectory()` (`live_repo_unchanged = true`, `0` compile errors, `0` mirages) | [`artifacts/rc_cve_reintro_receipt.json`](artifacts/rc_cve_reintro_receipt.json) · [`patches/`](patches/) |
| **Anti-Goodhart Dual TCB (`56` Code Files)** | **Tier-1:** `84` LOC (**`1.3752%`** `<= 5.00%` of `6,108` project LOC) · **Tier-2:** `577` LOC · **Proofs:** `1,538` LOC · **Safe Host:** `3,909` LOC · **Vendor (`12,749` LOC):** excluded (`18,857` full-repo, `0.4455%`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negative Controls & Phase-0 Z3 Pre-Lock** | **8 / 8** lowercase `lean/neg/neg_*.lean` kernel refutations (`rc = 1`); **16 / 16** `trust_audit` self-tests; **12 / 12** Z3 UNSAT laws (`60 / 60` guard-drop SAT, `0` `Implies`) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`docs/REPORT.md`](docs/REPORT.md) |

## `8 / 8` Certified Security Invariant Matrix (`musl v1.2.6`)

| ID | Advisory / Class | Upstream C11 Target | Boundary Tier | Canonical `WITNESS_*` Token (`8/8` Caught) |
| :---: | :--- | :--- | :---: | :--- |
| `B1` | `CVE-2025-26519` | `src/locale/iconv.c` | `linked_musl_unit` | `WITNESS_MUSL_ICONV_EUCKR_OOB` |
| `B2` | `CVE-2020-28928` | `src/multibyte/wcsnrtombs.c` | `linked_musl_unit` | `WITNESS_MUSL_WCSNRTOMBS_OOB` |
| `B3` | `mallocng` Double-Free | `src/malloc/mallocng/{meta.h,free.c}` | `linked_mallocng_whitebox` | `WITNESS_MUSL_MALLOCNG_DOUBLE_FREE` |
| `B4` | `mallocng` Slot OOB | `src/malloc/mallocng/meta.h` | `linked_mallocng_whitebox` | `WITNESS_MUSL_MALLOCNG_SLOT_OOB` |
| `B5` | `mallocng` Underalloc | `src/malloc/mallocng/meta.h` | `linked_mallocng_whitebox` | `WITNESS_MUSL_MALLOCNG_UNDERALLOC` |
| `B6` | `ldso` `AT_SECURE` | `ldso/dynlink.c` | `extracted_ldso_slice` | `WITNESS_MUSL_ATSECURE_BYPASS` |
| `B7` | `CVE-2017-15650` | `src/network/dn_expand.c` | `linked_musl_unit` | `WITNESS_MUSL_DNS_PTR_CYCLE` |
| `B8` | UTF-8 Overlong (`OOB`) | `src/multibyte/mbrtowc.c` | `linked_musl_unit` | `WITNESS_MUSL_UTF8_OVERLONG` |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (musl-codecert/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'
Push-Location lean; lake build; Pop-Location
python scripts/trust_audit.py self-test --pretty
python scripts/verify_all.py --strict
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)** (Antigravity); all Lean `4.37.0` proofs, disproofs, negative controls, C11 ASan+UBSan parity checks, isolated TempDir CVE-reintroduction runs, and multi-kernel replays were independently machine-verified.
- **License:** [`MIT`](LICENSE). Upstream `musl` is licensed under the MIT License.
- **Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by the musl libc project, Rich Felker, Google LLC, Google DeepMind, or Alphabet Inc.
