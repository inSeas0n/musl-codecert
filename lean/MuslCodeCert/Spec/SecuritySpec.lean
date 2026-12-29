import Vendor.ConstellationCoreSingle

namespace MuslCodeCert.Spec

open ConstellationCore.MemLayout
open ConstellationCore.ByteSec

/-! # Tier-1 Security Specifications (`MuslCodeCert`, musl v1.2.6)

Normative, non-tautological security predicates across M1-M4 (`B1`-`B8`).
Strictly separated from Tier-2 executable models (`Spec/M*.lean`) and proofs (`Proofs/*.lean`).
-/

/-! ## M1: `CVE-2025-26519` (`iconv` EUC-KR -> UTF-8 USV & Output Bounds) + UTF-8 Canonicality (`B8`) -/

def IsUnicodeScalar (cp : Nat) : Prop :=
  cp ≤ 0x10FFFF ∧ (cp < 0xD800 ∨ 0xDFFF < cp)

def Utf8EncodedLen (cp : Nat) : Nat :=
  if cp ≤ 0x7F then 1
  else if cp ≤ 0x7FF then 2
  else if cp ≤ 0xFFFF then 3
  else 4

def IconvUtf8WriteSafe (cp outPos outCap : Nat) (ok : Bool) : Prop :=
  ok = true →
    IsUnicodeScalar cp ∧
    1 ≤ Utf8EncodedLen cp ∧
    Utf8EncodedLen cp ≤ 4 ∧
    outPos + Utf8EncodedLen cp ≤ outCap

def IconvEucKrBoundsSafe (c d : Nat) (ok : Bool) : Prop :=
  ok = true →
    c < 0x80 ∨
    (0xA1 ≤ c ∧ c ≤ 0xFD ∧ 0xA1 ≤ d ∧ d ≤ 0xFE) ∨
    (0x81 ≤ c ∧ c ≤ 0xC6 ∧ (c < 0xC6 ∨ d ≤ 0x52))

def Utf8CanonicalSafe (len cp : Nat) (ok : Bool) : Prop :=
  ok = true →
    IsUnicodeScalar cp ∧
    ((len = 1 ∧ cp ≤ 0x7F) ∨
     (len = 2 ∧ 0x80 ≤ cp ∧ cp ≤ 0x7FF) ∨
     (len = 3 ∧ 0x800 ≤ cp ∧ cp ≤ 0xFFFF) ∨
     (len = 4 ∧ 0x10000 ≤ cp ∧ cp ≤ 0x10FFFF))

/-! ## M2: `CVE-2020-28928` (`wcsnrtombs` Remaining Capacity Monotonicity) -/

def WcsnrtombsStepSafe (dstPos dstLim rem written remAfter posAfter : Nat) (ok : Bool) : Prop :=
  dstPos + rem ≤ dstLim →
  ok = true →
    written ≤ rem ∧
    remAfter = rem - written ∧
    posAfter = dstPos + written ∧
    posAfter + remAfter ≤ dstLim ∧
    posAfter ≤ dstLim

def WcsnrtombsLoopSafe (dstLim initRem totalWritten remAfter : Nat) (ok : Bool) : Prop :=
  initRem ≤ dstLim →
  ok = true →
    totalWritten ≤ initRem ∧
    totalWritten + remAfter = initRem ∧
    totalWritten ≤ dstLim

/-! ## M3: `mallocng` Disjoint Masks, Slot Bounds, Size Classes, Cyclic Offset & Zero-Size Non-Aliasing -/

def BitSet (mask idx : Nat) : Prop :=
  (mask / 2 ^ idx) % 2 = 1

def MasksDisjoint (avail freed : Nat) : Prop :=
  ∀ i, i < 32 → ¬(BitSet avail i ∧ BitSet freed i)

def MallocngFreeSafe (avail freed idx lastIdx : Nat) (ok : Bool) : Prop :=
  ok = true →
    idx ≤ lastIdx ∧
    lastIdx < 32 ∧
    ¬BitSet avail idx ∧
    ¬BitSet freed idx ∧
    (MasksDisjoint avail freed → MasksDisjoint avail (freed + 2 ^ idx))

def MallocngSlotBoundsSafe (idx lastIdx off scUnits mapUnits : Nat) (ok : Bool) : Prop :=
  ok = true →
    idx ≤ lastIdx ∧
    lastIdx < 32 ∧
    scUnits * idx ≤ off ∧
    off < scUnits * (idx + 1) ∧
    off < mapUnits

def MallocngSizeClassSafe (req scCap : Nat) (ok : Bool) : Prop :=
  ok = true → req ≤ scCap

def MallocngCyclicOffsetSafe (off slack stride req : Nat) (ok : Bool) : Prop :=
  ok = true → off ≤ slack ∧ off * 16 + req + 4 ≤ stride

def MallocngZeroSizeNonAliasing (base stride idx1 idx2 : Nat) : Prop :=
  idx1 < idx2 → 16 ≤ stride → spansDisjoint (base + stride * idx1) stride (base + stride * idx2)

/-! ## M4: `ldso` `AT_SECURE` Env Scrubbing & `CVE-2017-15650` DNS Compression Jump / RDATA Bounds -/

def LdsoAtSecureSafe (aux0Mask uid euid gid egid atSecure : Nat)
    (effPreload effLibpath : Bool) : Prop :=
  (aux0Mask ≠ 0x7800 ∨ uid ≠ euid ∨ gid ≠ egid ∨ atSecure ≠ 0) →
    effPreload = false ∧ effLibpath = false

def DnsCompressionStepSafe (pktLen ptr nextPtr steps stepsNext : Nat) (ok : Bool) : Prop :=
  pktLen ≤ 255 →
  steps + ptr < pktLen →
  ok = true →
    nextPtr < ptr ∧
    stepsNext = steps + 1 ∧
    stepsNext ≤ 255 ∧
    stepsNext + nextPtr < pktLen

def DnsExpandBoundedSafe (pktLen steps : Nat) (ok : Bool) : Prop :=
  pktLen ≤ 255 → ok = true → steps ≤ pktLen ∧ steps ≤ 255

def DnsParseRdataSafe (rlen pos rdataLen : Nat) (ok : Bool) : Prop :=
  ok = true → noOverflowWindow pos (10 + rdataLen) rlen

end MuslCodeCert.Spec
