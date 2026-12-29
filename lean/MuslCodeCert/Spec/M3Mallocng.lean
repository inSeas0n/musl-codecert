import MuslCodeCert.Spec.SecuritySpec

namespace MuslCodeCert.Spec.M3Mallocng

open ConstellationCore.MemLayout
open ConstellationCore.ByteSec
open MuslCodeCert.Spec

/-! # Tier-2 Executable Model: M3 (`src/malloc/mallocng/{meta.h,malloc.c,free.c}`)

Models:
1. Exact 48-entry `size_classes[]` table from `src/malloc/mallocng/malloc.c`, strict monotonicity,
   and `size_to_class(n)` capacity guarantee (`16 * size_classes[sc] - 4 ≥ n` for `n < MMAP_THRESHOLD`).
2. `B3`: Disjoint 32-bit `avail_mask` / `freed_mask` bitset operations (`get_meta` + `free`).
3. `B4`: Slot index (`index ≤ last_idx < 32`) & offset range `[sc * index, sc * (index + 1))`
   inside `maplen * 256` units (`get_meta`).
4. `B5`: `size_to_class` underallocation bug when `if (n > size_classes[i]) i++;` is omitted.
5. Cyclic `enframe` offset reduction (`off ≤ slack`) and zero-size non-aliasing via
   `ConstellationCore.MemLayout.spansDisjoint`.
-/

def unitBytes : Nat := 16
def ibBytes : Nat := 4
def mmapThreshold : Nat := 131052

/-- Exact verbatim 48-entry `size_classes[]` table from musl v1.2.6 `src/malloc/mallocng/malloc.c`. -/
def sizeClasses : List Nat := [
  1, 2, 3, 4, 5, 6, 7, 8,
  9, 10, 12, 15,
  18, 20, 25, 31,
  36, 42, 50, 63,
  72, 84, 102, 127,
  146, 170, 204, 255,
  292, 340, 409, 511,
  584, 682, 818, 1023,
  1169, 1364, 1637, 2047,
  2340, 2730, 3276, 4095,
  4680, 5460, 6552, 8191
]

def getSizeClass : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: xs => getSizeClass k xs

def sizeClassAt (sc : Nat) : Nat :=
  getSizeClass sc sizeClasses

/-- Usable byte capacity of a slot in size class `sc`: `UNIT * size_classes[sc] - IB`. -/
def sizeClassCap (sc : Nat) : Nat :=
  unitBytes * sizeClassAt sc - ibBytes

def isStrictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyIncreasing (y :: rest)

/-- Pure-`Nat` fuel-bounded `bitLen` (`32 - a_clz_32(n)`) with `0` `UInt32` choice axioms. -/
def bitLenFuel : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if decide (n = 0) then 0 else 1 + bitLenFuel fuel (n / 2)

def aClz32Nat (n : Nat) : Nat :=
  32 - bitLenFuel 32 n

/-- Exact model of `size_to_class(size_t n)` from musl v1.2.6 `src/malloc/mallocng/meta.h:224-233`. -/
def sizeToClass (n : Nat) : Nat :=
  let u := (n + ibBytes - 1) / 16
  if decide (u < 10) then u
  else
    let u1 := u + 1
    let i0 := (28 - aClz32Nat u1) * 4 + 8
    let i1 := if decide (sizeClassAt (i0 + 1) < u1) then i0 + 2 else i0
    if decide (sizeClassAt i1 < u1) then i1 + 1 else i1

/-- Reverted buggy `size_to_class` for `B5`: drops `if (n > size_classes[i]) i++;`. -/
def sizeToClassBuggy (n : Nat) : Nat :=
  let u := (n + ibBytes - 1) / 16
  if decide (u < 10) then u
  else
    let u1 := u + 1
    let i0 := (28 - aClz32Nat u1) * 4 + 8
    if decide (sizeClassAt (i0 + 1) < u1) then i0 + 2 else i0

def sizeClassFitCheck (req sc : Nat) : Bool :=
  decide (sc < 48) && decide (req ≤ sizeClassCap sc)

def sizeClassUnderallocCheck (req : Nat) : Bool :=
  decide (req < mmapThreshold) && sizeClassFitCheck req (sizeToClass req)

def sizeClassUnderallocBuggyCheck (req : Nat) : Bool :=
  decide (req < mmapThreshold) && sizeClassFitCheck req (sizeToClassBuggy req)

def bitAt (mask idx : Nat) : Bool :=
  decide ((mask / 2 ^ idx) % 2 = 1)

/-- Guard for `B3` (`meta.h:139-141` & `free.c:133`): slot in bounds and absent from both masks. -/
def mallocngFreeCheck (avail freed idx lastIdx : Nat) : Bool :=
  decide (idx ≤ lastIdx) &&
  decide (lastIdx < 32) &&
  !bitAt avail idx &&
  !bitAt freed idx

/-- Reverted buggy guard for `B3`: omits `!bitAt freed idx`, permitting double-free mask collision. -/
def mallocngFreeBuggyCheck (avail _freed idx lastIdx : Nat) : Bool :=
  decide (idx ≤ lastIdx) &&
  decide (lastIdx < 32) &&
  !bitAt avail idx

/-- Guard for `B4` (`meta.h:139,145-146,151`): slot index and unit offset bounds. -/
def mallocngSlotBoundsCheck (idx lastIdx off scUnits mapUnits : Nat) : Bool :=
  decide (idx ≤ lastIdx) &&
  decide (lastIdx < 32) &&
  decide (scUnits * idx ≤ off) &&
  decide (off < scUnits * (idx + 1)) &&
  decide (off < mapUnits)

/-- Reverted buggy guard for `B4`: drops `idx ≤ lastIdx` and upper offset check `off < scUnits * (idx + 1)`. -/
def mallocngSlotBoundsBuggyCheck (idx _lastIdx off scUnits mapUnits : Nat) : Bool :=
  decide (idx < 32) &&
  decide (scUnits * idx ≤ off) &&
  decide (off < mapUnits)

/-- Pure-`Nat` model of `enframe` cyclic offset fold (`meta.h:198-206`): reduces `rawOff` into `[0, slack]`. -/
def cyclicOffsetFold (rawOff slack : Nat) : Nat :=
  let o0 := rawOff % 256
  if decide (o0 ≤ slack) then o0
  else o0 % (slack + 1)

def cyclicOffsetCheck (rawOff stride req : Nat) : Bool :=
  decide (req + ibBytes ≤ stride) &&
  decide (cyclicOffsetFold rawOff ((stride - ibBytes - req) / unitBytes) * unitBytes + req + ibBytes ≤ stride)

/-- Page-aligned `mmap` group size check consuming `ConstellationCore.MemLayout.alignPadFits`. -/
def mmapGroupAlignCheck (needed cap : Nat) : Bool :=
  alignPadFits needed 4096 cap

/-- Zero-size / multi-slot stride region containment consuming `ConstellationCore.ByteSec.sliceInBounds`. -/
def slotRegionInGroup (idx stride groupCap : Nat) : Bool :=
  sliceInBounds (stride * idx) stride groupCap

end MuslCodeCert.Spec.M3Mallocng
