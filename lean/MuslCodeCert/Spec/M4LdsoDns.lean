import MuslCodeCert.Spec.SecuritySpec

namespace MuslCodeCert.Spec.M4LdsoDns

open ConstellationCore.ByteSec
open ConstellationCore.CertComb
open MuslCodeCert.Spec

/-! # Tier-2 Executable Model: M4 (`ldso/dynlink.c` `AT_SECURE` & `src/network/{dn_expand,dns_parse}.c`)

Models:
1. `B6`: `ldso/dynlink.c:1817-1824` `libc.secure` derivation from `aux[0]&0x7800`, `AT_UID != AT_EUID`,
   `AT_GID != AT_EGID`, and `AT_SECURE != 0`, scrubbing `LD_PRELOAD` and `LD_LIBRARY_PATH`.
2. `B7`: `CVE-2017-15650` DNS compression pointer jump step monotonicity (`L4`), full fuel-bounded
   byte-level `__dn_expand` loop (`for (i=0; i < end-base; i+=2)` rejecting cycles in `≤ 255` steps),
   and `__dns_parse` answer RDATA bounds (`len + 10 ≤ rlen - p`).
-/

def ldsoIsSecure (aux0Mask uid euid gid egid atSecure : Nat) : Bool :=
  !decide (aux0Mask = 0x7800) ||
  !decide (uid = euid) ||
  !decide (gid = egid) ||
  !decide (atSecure = 0)

def ldsoEffPreload (aux0Mask uid euid gid egid atSecure : Nat) (reqPreload : Bool) : Bool :=
  !ldsoIsSecure aux0Mask uid euid gid egid atSecure && reqPreload

def ldsoEffLibpath (aux0Mask uid euid gid egid atSecure : Nat) (reqLibpath : Bool) : Bool :=
  !ldsoIsSecure aux0Mask uid euid gid egid atSecure && reqLibpath

/-- Single boolean predicate for `B6` parity vectors: returns `true` iff either `LD_PRELOAD`/`LD_LIBRARY_PATH`
    is allowed under the live auxv security context (accept = allowed to load, reject = scrubbed). -/
def ldsoEnvAllowed (aux0Mask uid euid gid egid atSecure : Nat) (reqPreload reqLibpath : Bool) : Bool :=
  ldsoEffPreload aux0Mask uid euid gid egid atSecure reqPreload ||
  ldsoEffLibpath aux0Mask uid euid gid egid atSecure reqLibpath

/-- Reverted buggy `ldso` guard for `B6`: drops `if (!libc.secure)`, honoring `LD_PRELOAD`/`LD_LIBRARY_PATH`
    even when `AT_SECURE != 0` or `UID != EUID`. -/
def ldsoEffPreloadBuggy (_aux0Mask _uid _euid _gid _egid _atSecure : Nat) (reqPreload : Bool) : Bool :=
  reqPreload

def ldsoEffLibpathBuggy (_aux0Mask _uid _euid _gid _egid _atSecure : Nat) (reqLibpath : Bool) : Bool :=
  reqLibpath

/-- Strict backward compression jump step guard matching Phase 0 Z3 Law `L4`. -/
def dnsCompressionStepCheck (pktLen ptr nextPtr steps : Nat) : Bool :=
  decide (pktLen ≤ 255) &&
  decide (steps + ptr < pktLen) &&
  decide (nextPtr < ptr)

def listGetNat : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetNat xs k

/-- Executable byte-level model of `src/network/dn_expand.c` (`__dn_expand`).
    Each fuel unit corresponds to one iteration of `for (i = 0; i < end - base; i += 2)`,
    strictly bounding total steps to `(pkt.length + 1) / 2 ≤ pkt.length`.
    Returns `(ok, stepsUsed)`. -/
def dnExpandFuel : Nat → List Nat → Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, _, _, steps => (false, steps)
  | fuel + 1, pkt, pos, destLen, dend, steps =>
    match listGetNat pkt pos with
    | none => (false, steps)
    | some b0 =>
      if decide (192 ≤ b0) then
        -- Pointer (`*p & 0xc0` with `0xc0` mask; note musl checks `(*p & 0xc0) != 0`, i.e., `b0 ≥ 64`)
        match listGetNat pkt (pos + 1) with
        | none => (false, steps + 1)
        | some b1 =>
          let j := (b0 % 64) * 256 + b1
          if decide (j < pkt.length) then
            dnExpandFuel fuel pkt j destLen dend (steps + 1)
          else
            (false, steps + 1)
      else if decide (64 ≤ b0) then
        -- musl checks `if (*p & 0xc0)` which also matches `0x40..0xbf`
        match listGetNat pkt (pos + 1) with
        | none => (false, steps + 1)
        | some b1 =>
          let j := (b0 % 64) * 256 + b1
          if decide (j < pkt.length) then
            dnExpandFuel fuel pkt j destLen dend (steps + 1)
          else
            (false, steps + 1)
      else if decide (0 < b0) then
        let sep := if decide (destLen = 0) then 0 else 1
        let nextPos := pos + 1 + b0
        let nextDest := destLen + sep + b0
        if decide (nextPos < pkt.length) && decide (nextDest < dend) then
          dnExpandFuel fuel pkt nextPos nextDest dend (steps + 1)
        else
          (false, steps + 1)
      else
        (true, steps + 1)

def dnExpandBudget (pktLen : Nat) : Nat :=
  (pktLen + 1) / 2

def dnExpandRun (pkt : List Nat) (src space : Nat) : Bool × Nat :=
  if decide (pkt.length = 0) || decide (pkt.length ≤ src) || decide (space = 0) then
    (false, 0)
  else
    let dend := if decide (254 < space) then 254 else space
    dnExpandFuel (dnExpandBudget pkt.length) pkt src 0 dend 0

def dnExpandOk (pkt : List Nat) (src space : Nat) : Bool :=
  (dnExpandRun pkt src space).1

def dnExpandSteps (pkt : List Nat) (src space : Nat) : Nat :=
  (dnExpandRun pkt src space).2

/-- Reverted buggy unbounded compression-step acceptance model for `B7`:
    omits loop bound `i < end - base`, allowing cyclic pointer jumps (`nextPtr ≥ ptr` or `steps > 255`). -/
def dnsCompressionBuggyAccept (pktLen ptr nextPtr : Nat) : Bool :=
  decide (pktLen ≤ 255) && decide (ptr < pktLen) && decide (nextPtr < pktLen)

/-- Exact model of `src/network/dns_parse.c:26` answer RDATA bounds (`if (len+10 > r+rlen-p) return -1`). -/
def dnsParseRdataCheck (rlen pos rdataLen : Nat) : Bool :=
  sliceInBounds pos (10 + rdataLen) rlen

/-- Batch check of DNS RDATA answer bounds consuming `ConstellationCore.CertComb.checkAllZip`. -/
def dnsParseAllAnswersCheck (rlen : Nat) (positions lens : List Nat) : Bool :=
  checkAllZip (fun pos len => dnsParseRdataCheck rlen pos len) positions lens

end MuslCodeCert.Spec.M4LdsoDns
