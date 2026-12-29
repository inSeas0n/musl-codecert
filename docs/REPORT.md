# Technical Report: Formal Verification & Live C11 Parity for `musl` `v1.2.6`

## 1. Executive Summary

`MuslCodeCert` is a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`,
`0 Classical.choice`, `0 Quot.sound`) real-code formal verification and non-vacuity `BugInjection/`
disproof campaign targeting **`musl` `v1.2.6`** (`kraj/musl` commit
`9fa28ece75d8a2191de7c5bb53bed224c5947417`, MIT License), cross-verified bit-for-bit across all
`2,660` files against the official `musl-1.2.6.tar.gz` release archive
(SHA-256 `d585fd3b613c66151fc3249e8ed44f77020cb5e6c1e635a616d3f9f82460512a`).

Across `41` positive Pure-`Init` Lean modules (`40` project-owned + `1` verbatim vendored
`ConstellationCoreSingle.lean` `v2.10.0`, `100 / 100` Lake jobs), `MuslCodeCert` establishes:

1. **Phase-0 Z3 Pre-Lock (`12 / 12` UNSAT):** All four `MuslCodeCert` SMT laws (`L1`–`L4`, within
   the 12-law Wave 92D pre-lock suite) are proved `UNSAT` with `0` `Implies` AST nodes and `100%`
   single-guard ablation sensitivity (`60 / 60` dropped guards yield `SAT` counterexamples).
2. **Pure-`Init` Lean Proof Tower (`64` Audited Project Public Theorems):** `49` zero-axiom `[]`
   and `15` `[propext]` theorems spanning four subsystems (`M1` `iconv`/UTF-8, `M2` `wcsnrtombs`,
   `M3` `mallocng`, `M4` `ldso` `AT_SECURE` & DNS), replayed across `5 / 5` Palomar kernels
   (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`),
   Kernel #6 (`PASS_TRUSTED_CLOSURE`, `0` smuggled constants), and Kernel #7 (`QED_LEAF`, `0`
   execution boundary violations).
3. **Executable Live C11 ASan+UBSan Parity (`160 / 160`, `r = 1.0`):** Every Lean-emitted golden
   vector (`80` accept / `80` reject across `B1`–`B8`) agrees bit-for-bit with live compiled
   `musl v1.2.6` C11 code under `gcc 13.3.0 -fsanitize=address,undefined` (`0` sanitizer errors).
4. **Non-Vacuity Disproofs & Isolated TempDir CVE-Reintroduction (`8 / 8`):** All `8` historical
   CVE and security-mutant reversions (`patches/B1.diff`–`patches/B8.diff`) are constructively
   disproved in Lean (`0 sorry`, `0` axioms) and deterministically caught at runtime
   (`8 / 8 PASS_BUG_CAUGHT`, `live_repo_unchanged = true`) in disposable `TemporaryDirectory()`
   copies via zero-lock WSL2 tar transport.

## 2. Verified Subsystems & Formal Theorems (`M1`–`M4`)

### 2.1 M1: `iconv` EUC-KR -> UTF-8 (`CVE-2025-26519`) & RFC 3629 UTF-8 Canonicality (`B1`, `B8`)

In `musl < 1.2.6` (`src/locale/iconv.c`), malformed EUC-KR / CP949 byte pairs above `0xC6 0x52`
(such as `0xC8 0x41`) computed codepoints inside the UTF-16 surrogate range (`0xD800..0xDFFF`),
causing `wctomb_utf8` to return `-1` (`(size_t)-1`). Without the `if (k > 4) goto ilseq;` guard in
`case UTF_8:`, advancing `*out += k` moved the output pointer backward before the start of the
output buffer, creating a heap buffer underflow (`CVE-2025-26519`).

- `MuslCodeCert.Proofs.M1IconvUtf8.isUnicodeScalarBool_sound` (`[]`) and
  `MuslCodeCert.Proofs.M1IconvUtf8.utf8EncodedLen_bounds` (`[propext]`): prove Unicode Scalar Value
  validity and `1 <= len <= 4`.
- `MuslCodeCert.Proofs.M1IconvUtf8.iconvUtf8WriteCheck_sound` (`[propext]`),
  `MuslCodeCert.Proofs.M1IconvUtf8.eucKrPairValid_sound` (`[]`), and
  `MuslCodeCert.Proofs.M1IconvUtf8.iconvEucKrToUtf8Check_sound` (`[propext]`): certify EUC-KR/CP949
  bounds and output-buffer write containment.
- `MuslCodeCert.Proofs.M1IconvUtf8.utf8DecodeValid_sound` (`[]`): proves RFC 3629 minimal-length
  non-surrogate canonicality for `src/multibyte/mbrtowc.c` (`SA..SB` and `OOB(c, *s)`).

### 2.2 M2: `wcsnrtombs` Remaining Output Capacity (`CVE-2020-28928`, `B2`)

In `src/multibyte/wcsnrtombs.c`, when remaining destination capacity satisfies `n < MB_LEN_MAX`,
musl stages UTF-8 bytes in `char tmp[MB_LEN_MAX]` and enforces `if (l > n) break;` before calling
`memcpy(dst, tmp, l)` and decrementing `n -= l` (`CVE-2020-28928`).

- `MuslCodeCert.Proofs.M2Wcsnrtombs.wcsStepCheck_sound` (`[propext]`): proves single-character
  capacity conservation `posAfter + remAfter <= dstLim` and `written <= rem`.
- `MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombsLoop_sound` (`[propext]`): proves full multi-character
  loop conservation `totalWritten + remAfter = initRem` and `totalWritten <= dstLim`.
- `MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombs_small_rem_halts` (`[]`): proves immediate halt
  whenever `rem < Utf8EncodedLen wc`.

### 2.3 M3: `mallocng` Allocator Invariants (`B3`, `B4`, `B5`)

In `src/malloc/mallocng/{meta.h,malloc.c,free.c}`, `mallocng` tracks per-group slot state via
32-bit `avail_mask`/`freed_mask` bitfields, 48 strictly increasing `size_classes[]` entries,
header-encoded slot indices and unit offsets, and cyclic `enframe` slot offsets.

- `MuslCodeCert.Proofs.M3Mallocng.masksDisjoint_set_bit` (`[propext]`) and
  `MuslCodeCert.Proofs.M3Mallocng.mallocngFreeCheck_sound` (`[propext]`): prove zero-carry bitwise
  disjointness preservation when setting bit `idx` in `freed_mask` (`B3`).
- `MuslCodeCert.Proofs.M3Mallocng.mallocngSlotBoundsCheck_sound` (`[]`): certifies `idx <= lastIdx < 32`
  and unit offset bounds `scUnits * idx <= off < scUnits * (idx + 1)` within `mapUnits` (`B4`).
- `MuslCodeCert.Proofs.M3Mallocng.sizeClasses_length` (`[]`),
  `MuslCodeCert.Proofs.M3Mallocng.sizeClasses_strictly_increasing` (`[]`),
  `MuslCodeCert.Proofs.M3Mallocng.sizeClassFitCheck_sound` (`[]`), and
  `MuslCodeCert.Proofs.M3Mallocng.sizeToClass_zero_nonzero_cap` (`[]`): certify the verbatim
  48-entry table and `size_to_class` slot capacity (`B5`).
- `MuslCodeCert.Proofs.M3Mallocng.cyclicOffsetFold_le_slack` (`[propext]`),
  `MuslCodeCert.Proofs.M3Mallocng.cyclicOffsetCheck_sound` (`[propext]`),
  `MuslCodeCert.Proofs.M3Mallocng.zeroSize_non_aliasing` (`[]`),
  `MuslCodeCert.Proofs.M3Mallocng.mmapGroupAlignCheck_sound` (`[propext]`), and
  `MuslCodeCert.Proofs.M3Mallocng.slotRegionInGroup_sound` (`[]`): certify cyclic offset bounds,
  zero-size slot disjointness, 4096-byte page alignment via `ConstellationCore.MemLayout`, and
  in-group containment via `ConstellationCore.ByteSec`.

### 2.4 M4: `ldso` `AT_SECURE` Env Scrubbing & DNS Compression / Parsing (`B6`, `B7`)

- `MuslCodeCert.Proofs.M4LdsoDns.ldsoAtSecure_sound` (`[propext]`): proves that whenever
  `aux[0] & 0x7800 != 0x7800`, `AT_UID != AT_EUID`, `AT_GID != AT_EGID`, or `AT_SECURE != 0`,
  `ldso/dynlink.c` forces both `LD_PRELOAD` and `LD_LIBRARY_PATH` to `false` (`NULL`) (`B6`).
- `MuslCodeCert.Proofs.M4LdsoDns.dnsCompressionStepCheck_sound` (`[]`) and
  `MuslCodeCert.Proofs.M4LdsoDns.dnExpandRun_bounded` (`[propext]`): prove both strict-backward
  RFC 1035 compression termination and musl's `for (i = 0; i < end - base; i += 2)` bounded-step
  loop termination `<= pktLen <= 255` (`B7`, `CVE-2017-15650`).
- `MuslCodeCert.Proofs.M4LdsoDns.dnsParseRdataCheck_sound` (`[]`) and
  `MuslCodeCert.Proofs.M4LdsoDns.dnsParseAllAnswersCheck_sound` (`[]`): certify `src/network/dns_parse.c`
  answer RDATA framing bounds using `ConstellationCore.ByteSec` and `ConstellationCore.CertComb`.

### 2.5 Compositional Crown & `BugInjection/` Non-Vacuity (`34` Disproof/Witness Theorems)

- `MuslCodeCert.Proofs.Compositional.allFourModules_musl_sound` (`[propext]`) conjoins all twelve
  M1–M4 soundness guarantees in a single universal theorem, complemented by
  `MuslCodeCert.Proofs.Compositional.adjacentAlignedGroups_disjoint` (`[propext]`),
  `MuslCodeCert.Proofs.Compositional.groupSlots_mulFitsBound_sound` (`[propext]`), and
  `MuslCodeCert.Proofs.Compositional.batchSlotBounds_zip_sound` (`[]`).
- `MuslCodeCert.BugInjection.allEightMuslBugsDisproved` (`[]`) conjoins all eight constructive
  disproofs (`B1`–`B8`, each `[]` zero-axiom), proving that dropping any modeled security guard
  strictly falsifies its Tier-1 specification on a concrete witness.

## 3. Per-Module Axiom Audit Table (`64` Project Public Theorems)

| Lean Module / Bucket | Zero-Axiom `[]` | `[propext]` | Total | Disallowed Axioms |
|---|---:|---:|---:|---:|
| `MuslCodeCert.Proofs.M1IconvUtf8` | `3` | `3` | `6` | `0` |
| `MuslCodeCert.Proofs.M2Wcsnrtombs` | `1` | `2` | `3` | `0` |
| `MuslCodeCert.Proofs.M3Mallocng` | `7` | `5` | `12` | `0` |
| `MuslCodeCert.Proofs.M4LdsoDns` | `3` | `2` | `5` | `0` |
| `MuslCodeCert.Proofs.Compositional` | `1` | `3` | `4` | `0` |
| `MuslCodeCert.BugInjection.Historical` (`B1`, `B2`, `B7`) | `13` | `0` | `13` | `0` |
| `MuslCodeCert.BugInjection.Mutants` (`B3`–`B6`, `B8`) | `20` | `0` | `20` | `0` |
| `MuslCodeCert.BugInjection.All` | `1` | `0` | `1` | `0` |
| **Total Project-Owned Audited Theorems** | **`49`** | **`15`** | **`64`** | **`0`** |

## 4. Empirical Parity & Isolated CVE-Reintroduction Results

- **Golden Vector Differential Parity:** `lean/EmitGoldenVectors.lean --stdout` emits `160` unique
  vectors (`20` per bug `B1`–`B8`: `10` accept + `10` reject = `80` accept / `80` reject; SHA-256
  `14be03982d9338a77dacd7a42383a70e85470d3d824f7740dd6eb90708c046e2`). Live execution against
  unmodified `musl v1.2.6` compiled with `gcc 13.3.0 -fsanitize=address,undefined` yields
  `160 / 160` exact agreement (`agreement_rate = 1.0`, `pearson_r = 1.0`, `0` sanitizer errors).
- **Isolated `TemporaryDirectory()` CVE-Reintroduction (`8 / 8`):** Both standalone
  `scripts/run_cve_reintro.py` and `rc trust-audit cve-reintro` apply each unified diff
  `patches/B1.diff`–`patches/B8.diff` inside an ephemeral copy, transport the mutated musl files to
  WSL2 via zero-lock base64-tar over `bash -s`, recompile cleanly (`0` compile errors), and catch
  `8 / 8 PASS_BUG_CAUGHT` (`live_repo_unchanged = true`, `0` silent-pass mirages).
- **Negative Controls (`8 / 8`):** All eight lowercase files `lean/neg/neg_01..08_*.lean` invoke
  actual Tier-2 predicates on adversarial inputs and are refuted by Lean's kernel (`rc = 1`).
- **Dual-TCB Boundary:** Tier-1 `SecuritySpec.lean` is `84` stripped code LOC = `1.3752%` of
  `6,108` project-owned code LOC (`<= 5.00%`), excluding `12,749` LOC of verbatim vendored
  `ConstellationCoreSingle.lean` (`v2.10.0`; full-repo sum `18,857` LOC, ratio `0.4455%`).

## 5. References

1. Rich Felker and musl contributors, *musl libc v1.2.6*, MIT License, <https://musl.libc.org/>
   (official release tarball <https://musl.libc.org/releases/musl-1.2.6.tar.gz>; mirror pinned at
   <https://github.com/kraj/musl/tree/v1.2.6>, commit `9fa28ece75d8a2191de7c5bb53bed224c5947417`).
2. Rich Felker / musl mailing list (discovery by Nick Wellnhofer), *CVE-2025-26519: musl libc:
   input-controlled out-of-bounds write primitive in iconv()*, February 2025,
   <https://www.openwall.com/lists/musl/2025/02/13/1>.
3. Rich Felker / oss-security mailing list, *CVE-2020-28928: musl libc: wcsnrtombs destination
   buffer overflow*, November 2020, <https://www.openwall.com/lists/oss-security/2020/11/20/4>.
4. Rich Felker / musl mailing list, *musl 1.1.17 released (CVE-2017-15650 DNS response parsing
   fix)*, October 2017, <https://www.openwall.com/lists/musl/2017/10/19/1>.
5. F. Yergeau, *UTF-8, a transformation format of ISO 10646*, IETF RFC 3629, November 2003,
   <https://datatracker.ietf.org/doc/html/rfc3629>.
6. P. Mockapetris, *Domain Names - Implementation and Specification*, IETF RFC 1035, November 1987,
   <https://datatracker.ietf.org/doc/html/rfc1035>.
7. Leonardo de Moura and Sebastian Ullrich, *The Lean 4 Theorem Prover and Programming Language*,
   in *Automated Deduction – CADE 28*, LNCS vol. 12699, Springer, pp. 625–635, 2021,
   <https://doi.org/10.1007/978-3-030-79876-5_37>.
8. Jordan D. Endres, *ConstellationCore: Shared Pure-Init Lean 4 Verification Canon*, Zenodo,
   <https://doi.org/10.5281/zenodo.25448872>.
9. Jordan D. Endres, *ValkeyCodeCert: Pure-Init Lean 4 & C11 ASan/UBSan Formal Verification Suite*,
   Zenodo, <https://doi.org/10.5281/zenodo.25482274>.
