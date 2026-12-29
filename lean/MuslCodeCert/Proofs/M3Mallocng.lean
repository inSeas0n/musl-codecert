import MuslCodeCert.Spec.M3Mallocng

namespace MuslCodeCert.Proofs.M3Mallocng

open ConstellationCore.CertComb
open ConstellationCore.MemLayout
open ConstellationCore.ByteSec
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M3Mallocng

/-! # Proofs for M3 (`mallocng` Disjoint Masks, Slot Bounds, Size Classes, Cyclic Offset & Non-Aliasing)

Strictly theorem-only module (`0` definitions, `0` `BugInjection` imports) for Palomar Kernel #6.
Consumes `ConstellationCore.MemLayout` (`alignPadFits_sound`, `spansDisjoint`) and
`ConstellationCore.ByteSec` (`sliceInBounds_sound`).
Axiom ceiling: strictly `<= {propext}`.
-/

private theorem pow2_pos : ∀ k : Nat, 0 < 2 ^ k
  | 0 => Nat.zero_lt_one
  | k + 1 => by
    rw [Nat.pow_succ]
    exact Nat.mul_pos (pow2_pos k) (Nat.zero_lt_succ 1)

private theorem bitAt_false_not_bitSet (mask idx : Nat) (h : bitAt mask idx = false) :
    ¬BitSet mask idx := by
  unfold bitAt at h
  unfold BitSet
  exact of_decide_eq_false h

private theorem add_pow2_div_mod_same_of_lt (freed idx i : Nat) (hlt : i < idx) :
    ((freed + 2 ^ idx) / 2 ^ i) % 2 = (freed / 2 ^ i) % 2 := by
  have hSubPos : 1 ≤ idx - i := Nat.sub_pos_of_lt hlt
  have hIdxEq : idx = i + (idx - i) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
  have hDiffEq : idx - i = (idx - i - 1) + 1 := (Nat.sub_add_cancel hSubPos).symm
  have hPowEq : 2 ^ idx = 2 ^ i * (2 * 2 ^ (idx - i - 1)) := by
    conv => lhs; rw [hIdxEq, Nat.pow_add, hDiffEq, Nat.pow_succ, Nat.mul_comm (2 ^ (idx - i - 1)) 2]
  rw [hPowEq, Nat.add_mul_div_left freed (2 * 2 ^ (idx - i - 1)) (pow2_pos i)]
  exact Nat.add_mul_mod_self_left (freed / 2 ^ i) 2 (2 ^ (idx - i - 1))

private theorem add_pow2_div_same_of_gt (freed idx i : Nat)
    (hZero : (freed / 2 ^ idx) % 2 = 0) (hlt : idx < i) :
    (freed + 2 ^ idx) / 2 ^ i = freed / 2 ^ i := by
  have hPowPos : 0 < 2 ^ idx := pow2_pos idx
  have hDivMod : 2 ^ idx * (freed / 2 ^ idx) + freed % 2 ^ idx = freed :=
    Nat.div_add_mod freed (2 ^ idx)
  have hQEven : 2 * ((freed / 2 ^ idx) / 2) = freed / 2 ^ idx := by
    have hdm := Nat.div_add_mod (freed / 2 ^ idx) 2
    rw [hZero, Nat.add_zero] at hdm
    exact hdm
  have hPowSucc : 2 ^ (idx + 1) = 2 ^ idx * 2 := Nat.pow_succ 2 idx
  have hFreedDecomp : freed = 2 ^ (idx + 1) * ((freed / 2 ^ idx) / 2) + freed % 2 ^ idx := by
    calc
      freed = 2 ^ idx * (freed / 2 ^ idx) + freed % 2 ^ idx := hDivMod.symm
      _ = 2 ^ idx * (2 * ((freed / 2 ^ idx) / 2)) + freed % 2 ^ idx :=
        congrArg (fun x => 2 ^ idx * x + freed % 2 ^ idx) hQEven.symm
      _ = (2 ^ idx * 2) * ((freed / 2 ^ idx) / 2) + freed % 2 ^ idx :=
        congrArg (· + freed % 2 ^ idx) (Nat.mul_assoc (2 ^ idx) 2 _).symm
      _ = 2 ^ (idx + 1) * ((freed / 2 ^ idx) / 2) + freed % 2 ^ idx :=
        congrArg (fun x => x * ((freed / 2 ^ idx) / 2) + freed % 2 ^ idx) hPowSucc.symm
  have hRemLt : freed % 2 ^ idx < 2 ^ idx := Nat.mod_lt freed hPowPos
  have hRemPlusLt : freed % 2 ^ idx + 2 ^ idx < 2 ^ (idx + 1) := by
    rw [hPowSucc, Nat.mul_two]
    exact Nat.add_lt_add_right hRemLt (2 ^ idx)
  have hDivSuccFreed : freed / 2 ^ (idx + 1) = (freed / 2 ^ idx) / 2 := by
    conv => lhs; rw [hFreedDecomp]
    rw [Nat.mul_comm (2 ^ (idx + 1)), Nat.add_comm,
        Nat.add_mul_div_right _ _ (pow2_pos (idx + 1)),
        Nat.div_eq_of_lt (Nat.lt_trans hRemLt (by rw [hPowSucc, Nat.mul_two]; exact Nat.lt_add_of_pos_right hPowPos)),
        Nat.zero_add]
  have hDivSuccPlus : (freed + 2 ^ idx) / 2 ^ (idx + 1) = (freed / 2 ^ idx) / 2 := by
    have hPlusDecomp : freed + 2 ^ idx =
        (freed % 2 ^ idx + 2 ^ idx) + ((freed / 2 ^ idx) / 2) * 2 ^ (idx + 1) := by
      conv => lhs; rw [hFreedDecomp]
      rw [Nat.add_assoc, Nat.add_comm (2 ^ (idx + 1) * _), Nat.mul_comm (2 ^ (idx + 1))]
    rw [hPlusDecomp, Nat.add_mul_div_right _ _ (pow2_pos (idx + 1)),
        Nat.div_eq_of_lt hRemPlusLt, Nat.zero_add]
  have hSuccLe : idx + 1 ≤ i := hlt
  have hIEq : i = (idx + 1) + (i - (idx + 1)) := (Nat.add_sub_of_le hSuccLe).symm
  have hPowI : 2 ^ i = 2 ^ (idx + 1) * 2 ^ (i - (idx + 1)) := by
    conv => lhs; rw [hIEq, Nat.pow_add]
  rw [hPowI, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hDivSuccPlus, hDivSuccFreed]

theorem masksDisjoint_set_bit (avail freed idx : Nat)
    (hDisj : MasksDisjoint avail freed)
    (hNAvail : ¬BitSet avail idx)
    (hNFreed : ¬BitSet freed idx) :
    MasksDisjoint avail (freed + 2 ^ idx) := by
  intro i hi hBoth
  cases Nat.decEq i idx with
  | isTrue hEq =>
    rw [hEq] at hBoth
    exact hNAvail hBoth.1
  | isFalse hNe =>
    cases Nat.decLt i idx with
    | isTrue hlt =>
      have hSame := add_pow2_div_mod_same_of_lt freed idx i hlt
      have hOldFreed : BitSet freed i := by
        unfold BitSet at hBoth ⊢
        rw [← hSame]; exact hBoth.2
      exact hDisj i hi ⟨hBoth.1, hOldFreed⟩
    | isFalse hnlt =>
      have hGt : idx < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hnlt) (fun h => hNe h.symm)
      have hModLt2 : (freed / 2 ^ idx) % 2 < 2 := Nat.mod_lt _ (Nat.zero_lt_succ 1)
      have hZero : (freed / 2 ^ idx) % 2 = 0 := by
        cases hVal : (freed / 2 ^ idx) % 2 with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => exact False.elim (hNFreed hVal)
          | succ m2 =>
            rw [hVal] at hModLt2
            exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m2) hModLt2)
      have hSame := add_pow2_div_same_of_gt freed idx i hZero hGt
      have hOldFreed : BitSet freed i := by
        unfold BitSet at hBoth ⊢
        rw [← hSame]; exact hBoth.2
      exact hDisj i hi ⟨hBoth.1, hOldFreed⟩

theorem mallocngFreeCheck_sound (avail freed idx lastIdx : Nat) :
    MallocngFreeSafe avail freed idx lastIdx (mallocngFreeCheck avail freed idx lastIdx) := by
  intro h
  unfold mallocngFreeCheck at h
  have hNFreedBool : !bitAt freed idx = true := bool_and_right h
  have hP3 := bool_and_left h
  have hNAvailBool : !bitAt avail idx = true := bool_and_right hP3
  have hP2 := bool_and_left hP3
  have hLast : lastIdx < 32 := of_decide_eq_true (bool_and_right hP2)
  have hIdx : idx ≤ lastIdx := of_decide_eq_true (bool_and_left hP2)
  have hNAvail : ¬BitSet avail idx := by
    cases hb : bitAt avail idx
    · exact bitAt_false_not_bitSet avail idx hb
    · rw [hb] at hNAvailBool; exact Bool.noConfusion hNAvailBool
  have hNFreed : ¬BitSet freed idx := by
    cases hb : bitAt freed idx
    · exact bitAt_false_not_bitSet freed idx hb
    · rw [hb] at hNFreedBool; exact Bool.noConfusion hNFreedBool
  exact ⟨hIdx, hLast, hNAvail, hNFreed,
         fun hDisj => masksDisjoint_set_bit avail freed idx hDisj hNAvail hNFreed⟩

theorem mallocngSlotBoundsCheck_sound (idx lastIdx off scUnits mapUnits : Nat) :
    MallocngSlotBoundsSafe idx lastIdx off scUnits mapUnits
      (mallocngSlotBoundsCheck idx lastIdx off scUnits mapUnits) := by
  intro h
  unfold mallocngSlotBoundsCheck at h
  have hMap : off < mapUnits := of_decide_eq_true (bool_and_right h)
  have hP4 := bool_and_left h
  have hHi : off < scUnits * (idx + 1) := of_decide_eq_true (bool_and_right hP4)
  have hP3 := bool_and_left hP4
  have hLo : scUnits * idx ≤ off := of_decide_eq_true (bool_and_right hP3)
  have hP2 := bool_and_left hP3
  have hLast : lastIdx < 32 := of_decide_eq_true (bool_and_right hP2)
  have hIdx : idx ≤ lastIdx := of_decide_eq_true (bool_and_left hP2)
  exact ⟨hIdx, hLast, hLo, hHi, hMap⟩

theorem sizeClasses_length : sizeClasses.length = 48 := rfl

theorem sizeClasses_strictly_increasing : isStrictlyIncreasing sizeClasses = true := rfl

theorem sizeClassFitCheck_sound (req sc : Nat) :
    MallocngSizeClassSafe req (sizeClassCap sc) (sizeClassFitCheck req sc) := by
  intro h
  unfold sizeClassFitCheck at h
  exact of_decide_eq_true (bool_and_right h)

theorem sizeToClass_zero_nonzero_cap :
    sizeClassCap (sizeToClass 0) = 12 ∧ 0 ≤ sizeClassCap (sizeToClass 0) :=
  ⟨rfl, Nat.zero_le 12⟩

theorem cyclicOffsetFold_le_slack (rawOff slack : Nat) :
    cyclicOffsetFold rawOff slack ≤ slack := by
  unfold cyclicOffsetFold
  dsimp only
  cases hLe : decide (rawOff % 256 ≤ slack)
  · simp only [Bool.false_eq_true, ite_false]
    have hLt : (rawOff % 256) % (slack + 1) < slack + 1 :=
      Nat.mod_lt (rawOff % 256) (Nat.zero_lt_succ slack)
    exact Nat.le_of_lt_succ hLt
  · simp only [ite_true]
    exact of_decide_eq_true hLe

theorem cyclicOffsetCheck_sound (rawOff stride req : Nat) :
    MallocngCyclicOffsetSafe
      (cyclicOffsetFold rawOff ((stride - ibBytes - req) / unitBytes))
      ((stride - ibBytes - req) / unitBytes)
      stride req
      (cyclicOffsetCheck rawOff stride req) := by
  intro h
  unfold cyclicOffsetCheck at h
  have hBound : cyclicOffsetFold rawOff ((stride - ibBytes - req) / unitBytes) * unitBytes + req + ibBytes ≤ stride :=
    of_decide_eq_true (bool_and_right h)
  exact ⟨cyclicOffsetFold_le_slack rawOff ((stride - ibBytes - req) / unitBytes), hBound⟩

theorem zeroSize_non_aliasing (base stride idx1 idx2 : Nat) :
    MallocngZeroSizeNonAliasing base stride idx1 idx2 := by
  intro hlt _
  unfold spansDisjoint
  have hSucc : idx1 + 1 ≤ idx2 := hlt
  have hMul : stride * (idx1 + 1) ≤ stride * idx2 := Nat.mul_le_mul_left stride hSucc
  rw [Nat.mul_succ] at hMul
  have hAdd := Nat.add_le_add_left hMul base
  rw [← Nat.add_assoc] at hAdd
  exact hAdd

theorem mmapGroupAlignCheck_sound (needed cap : Nat)
    (h : mmapGroupAlignCheck needed cap = true) :
    alignPad needed 4096 ≤ cap ∧ alignPad needed 4096 % 4096 = 0 :=
  ⟨(alignPadFits_sound needed 4096 cap h).2.2,
   alignPad_mod_zero needed 4096 (by decide)⟩

theorem slotRegionInGroup_sound (idx stride groupCap : Nat)
    (h : slotRegionInGroup idx stride groupCap = true) :
    noOverflowWindow (stride * idx) stride groupCap :=
  sliceInBounds_sound (stride * idx) stride groupCap h

end MuslCodeCert.Proofs.M3Mallocng
