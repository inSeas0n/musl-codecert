# Security Policy & Coordinated Disclosure (`MuslCodeCert`)

## Scope of Verification

`MuslCodeCert` formally verifies **already-patched historical advisories and core invariants** in
pinned upstream **`musl` `v1.2.6`** (commit `9fa28ece75d8a2191de7c5bb53bed224c5947417`, MIT
License, cross-verified bit-for-bit against `https://musl.libc.org/releases/musl-1.2.6.tar.gz`)
across `8` security invariants (`B1`–`B8`).

- Zero unpatched zero-day exploits or weaponized denial-of-service payloads are shipped in this
  repository.
- All bug-reintroduction diffs under `patches/B1.diff`–`patches/B8.diff` revert already-patched
  guards exclusively inside ephemeral `TemporaryDirectory()` copies during local audit runs
  (`live_repo_unchanged == true`).

## Upstream musl Vulnerability Disclosure Policy

If any verification run or downstream user encounters a previously undisclosed security defect in
`musl`:

1. **Report privately to the musl security contact:**
   - Official security contact: `security@musl.libc.org`
   - Public musl mailing list (for coordinated/public discussion): <https://www.openwall.com/lists/musl/>
   - Official musl homepage: <https://musl.libc.org/>
2. **Submit only human-verified, minimal root-cause reports:** Never submit unverified fuzzer or
   scanner dumps.
3. **Defensive Auto-Embargo Latch (Phase 4):** If `scripts/audit_live_musl.py` or
   `scripts/run_cve_reintro.py --parity` detects any unexpected sanitizer failure or invariant
   breach against clean `musl v1.2.6` (`auto_embargo_latched == true` or
   `zero_day_embargo_triggered == true`), this project halts public export (`remotes == 0`, zero
   `git push`) until coordinated upstream disclosure concludes.

## Reporting Issues in `MuslCodeCert` Itself

For bugs, proof soundness questions, or TCB audit discrepancies in `MuslCodeCert`, contact
**Jordan D. Endres** (`jdendres93@gmail.com`).

---

*Independent personal research by Jordan D. Endres (`Independent Researcher`, Madison, WI; ORCID
`0009-0007-1081-324X`). Not affiliated with, endorsed by, or sponsored by the musl libc project,
Rich Felker, Google LLC, Google DeepMind, or Alphabet Inc.*
