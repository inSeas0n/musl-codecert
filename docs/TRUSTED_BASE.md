# Trusted Computing Base & Boundary Audit (`MuslCodeCert`)

## 1. Anti-Goodhart Dual-TCB Partition (`56` Code Files)

`MuslCodeCert` enforces a strict 4-strata project-owned partition (`scripts/trust_audit.py`),
excluding verbatim vendored `ConstellationCoreSingle.lean` (`v2.10.0`, `12,749` stripped code LOC)
from both numerator and denominator of the `<= 5.00%` Tier-1 specification ratio
(`anti_goodhart_vendor_excluded = true`, locked by negative unit test in `self-test`).

| Stratum | Scope | Files | Stripped Code LOC | Share of Project-Owned (`6,108` LOC) | Share of Full Repo (`18,857` LOC) |
|---|---|---:|---:|---:|---:|
| **Stratum 1 (Tier-1 SecuritySpec)** | `lean/MuslCodeCert/Spec/SecuritySpec.lean` | `1` | **`84`** | **`1.3752%`** (`<= 5.00%`) | `0.4455%` |
| **Stratum 2 (Tier-2 Models)** | `lean/MuslCodeCert/Spec/{M1..M4,VectorSchema}.lean` | `5` | `577` | `9.4466%` | `3.0599%` |
| **Stratum 3 (Disjoint Lean Proofs)** | `lean/MuslCodeCert/{Proofs,BugInjection}/**`, roots | `34` | `1,538` | `25.1801%` | `8.1561%` |
| **Stratum 4 (Safe Host Code)** | `c/*.{c,h,py}`, `scripts/*.py`, `tests/*.py` | `15` | `3,909` | `63.9980%` | `20.7297%` |
| **4-Strata Project-Owned Total** | Project-owned Lean + C11 + Python | **`55`** | **`6,108`** | **`100.0000%`** | `32.3912%` |
| **Stratum 5 (Vendored Canon)** | `lean/Vendor/ConstellationCoreSingle.lean` (`v2.10.0`) | `1` | `12,749` | *Excluded (Anti-Goodhart)* | `67.6088%` |
| **5-Strata Full-Repo Sum** | All scanned positive code files | **`56`** | **`18,857`** | — | **`100.0000%`** |

### Per-Module Tier-2 Model Breakdown (`577` LOC)

| File | Stripped Code LOC | Target Subsystem |
|---|---:|---|
| `lean/MuslCodeCert/Spec/M1IconvUtf8.lean` | `77` | `src/locale/iconv.c` (`CVE-2025-26519`) & `src/multibyte/mbrtowc.c` (`B8`) |
| `lean/MuslCodeCert/Spec/M2Wcsnrtombs.lean` | `59` | `src/multibyte/wcsnrtombs.c` (`CVE-2020-28928`) |
| `lean/MuslCodeCert/Spec/M3Mallocng.lean` | `92` | `src/malloc/mallocng/{meta.h,malloc.c,free.c}` (`B3`–`B5`) |
| `lean/MuslCodeCert/Spec/M4LdsoDns.lean` | `82` | `ldso/dynlink.c` (`B6`) & `src/network/{dn_expand,dns_parse}.c` (`B7`) |
| `lean/MuslCodeCert/Spec/VectorSchema.lean` | `267` | `160` golden vectors (`80` accept / `80` reject) & `WireJson` emitter |

## 2. Exact Reconciliation with `rc trust-audit boundary`

Running `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg --pretty`
reports `PASS_BOUNDARY_WITHIN_BUDGET` (`beta_audit = 0.0000%`, `sorry_count = 0`, `boundary_loc = 0`,
`files_scanned = 56`, `lean_files_scanned = 41`):

- **Machine-verified Lean LOC:** `14,948` (`84 + 577 + 1,538 + 12,749 = 14,948`, **`0` LOC delta**).
- **Safe-host LOC:** `3,855` in `rc` vs. `3,909` in `scripts/trust_audit.py` (`54` LOC delta solely
  from multi-line Python module/function docstrings stripped by `rc` and counted conservatively as
  safe-host lines by `scripts/trust_audit.py`).

## 3. Palomar Kernels #1–#7 Trust Gates

- **Kernels #1–#5 (Multi-Kernel Replay):** `con-leche`, `con-ron`, `lean-kernel-challenge`,
  `leanchecker-paranoid`, and `nanoda_bin` replay all `34` `Challenge.lean` theorem exports under
  `permitted_axioms = ["propext"]` (`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`).
- **Kernel #6 (`#trusted_closure`, `strict_spec_only=True`):** `PASS_TRUSTED_CLOSURE` across
  `34 / 34` target theorems with `smuggled_outside_tier1_count = 0`. Every definition in every
  theorem statement resides strictly in `MuslCodeCert.Spec.*`, `ConstellationCore.*`, or `Init`
  (with `BugInjection.*` definitions restricted strictly to `BugInjection.*` disproofs); all
  `MuslCodeCert.Proofs.*` modules contain strictly `0` definitions and `0` `BugInjection` imports.
- **Kernel #7 (`QED_LEAF` Execution Boundary):** `0` `initialize`/`builtin_initialize`, `0`
  `@[implemented_by]`, `0` `@[extern]`, `0` `unsafe`, and `0` `partial` declarations across all
  compiled project `.olean` modules.

## 4. C11 Execution Boundary Tiers & Explicit Modeling Assumptions

Every C11 differential parity check (`160 / 160` vectors, `pearson_r = 1.0`, `0` ASan/UBSan errors)
and isolated TempDir `cve-reintro` witness (`8 / 8 PASS_BUG_CAUGHT`) compiles unmodified pinned
`musl v1.2.6` C11 source files under WSL2 `gcc 13.3.0 -std=c11 -O1 -g -Wall -Wextra -Werror
-fsanitize=address,undefined -fno-omit-frame-pointer`:

1. **`linked_musl_unit` (`B1`, `B2`, `B7`, `B8`):** Unmodified `src/locale/iconv.c`,
   `src/multibyte/{internal,mbrtowc,mbtowc,wcrtomb,wctomb,wcsnrtombs}.c`, and
   `src/network/{dn_expand,dns_parse}.c` compiled as standalone `.o` units with symbol-namespacing
   shims (`c/musl_compat_shim.h`, `c/musl_net_shim.h`) to prevent glibc/ASan symbol clashes.
2. **`linked_mallocng_whitebox` (`B3`, `B4`, `B5`):** Unmodified `src/malloc/mallocng/{malloc,free}.c`
   and `meta.h` compiled with `c/musl_mallocng_shim.h` (forcing real Linux `mmap` rather than host
   `brk` and redirecting `a_crash()` to a testable `longjmp` trap), driven via `c/musl_mallocng_probe.c`
   for both white-box `get_meta`/`size_to_class` probes and end-to-end `musl_ng_malloc`/`musl_ng_free`
   double-free and zero-size non-aliasing checks.
3. **`extracted_ldso_slice` (`B6`):** Because `ldso/dynlink.c` is an ELF dynamic linker entrypoint
   (`__dls3`) coupled to raw `_start` assembly, `c/extract_ldso_slice.py` extracts the verbatim
   `AT_SECURE` guard block (`libc.secure = ...; if (!libc.secure) { ... }`) anchored on unique
   immutable lines outside all `patches/*.diff` hunks into `c/build/ldso_atsecure_slice.inc`.

### Modeling Boundaries & Explicit Assumptions

- **Single-threaded allocator scope:** `M3` (`mallocng`) models single-slot and group-level mask
  disjointness, slot bounds, size-class capacities, cyclic offset reduction, and zero-size
  non-aliasing (`MT = 0` in the shim); concurrent lock-free CAS interleavings across OS threads
  are out of scope.
- **Locale assumption:** `M1` and `M2` assume musl's UTF-8 locale (`MB_CUR_MAX = 4`, matching
  `iconv.c`'s forced `UTF8_LOCALE` override) and abstract the 93x94 `ksc` lookup table to its
  proven BMP range while testing concrete KSC5601 and CP949/UHC Hangul pairs directly against live
  `src/locale/iconv.c` in C11 parity.
- **DNS compression scope:** `M4` proves both RFC 1035 strict-backward compression monotonicity
  (`L4`) and musl's `for (i = 0; i < end - base; i += 2)` bounded-step termination (`<= 255` steps)
  on packets `<= 255` bytes, plus `dns_parse.c` RDATA framing bounds.
