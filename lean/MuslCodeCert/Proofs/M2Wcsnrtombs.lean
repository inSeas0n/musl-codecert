import MuslCodeCert.Spec.M2Wcsnrtombs

namespace MuslCodeCert.Proofs.M2Wcsnrtombs

open ConstellationCore.CertComb
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8
open MuslCodeCert.Spec.M2Wcsnrtombs

/-! # Proofs for M2 (`CVE-2020-28928` `wcsnrtombs` Remaining Capacity Monotonicity)

Strictly theorem-only module (`0` definitions, `0` `BugInjection` imports) for Palomar Kernel #6.
Axiom ceiling: strictly `<= {propext}`.
-/

theorem wcsStepCheck_sound (dstPos dstLim rem wc : Nat) :
    WcsnrtombsStepSafe dstPos dstLim rem (wcsStepWritten wc)
      (wcsStepRemAfter wc rem) (wcsStepPosAfter dstPos wc)
      (wcsStepCheck wc rem) := by
  intro hBound hOk
  unfold wcsStepCheck at hOk
  have hLe : wcsStepWritten wc ≤ rem := of_decide_eq_true (bool_and_right hOk)
  have hSum : wcsStepPosAfter dstPos wc + wcsStepRemAfter wc rem = dstPos + rem := by
    unfold wcsStepPosAfter wcsStepRemAfter
    rw [Nat.add_assoc, Nat.add_sub_of_le hLe]
  have hSumLe : wcsStepPosAfter dstPos wc + wcsStepRemAfter wc rem ≤ dstLim := by
    rw [hSum]; exact hBound
  have hPosLe : wcsStepPosAfter dstPos wc ≤ dstLim :=
    Nat.le_trans (Nat.le_add_right _ _) hSumLe
  exact ⟨hLe, rfl, rfl, hSumLe, hPosLe⟩

private theorem wcsnrtombsLoop_inv :
    ∀ (ws : List Nat) (written rem : Nat),
      (wcsnrtombsLoop ws written rem).1 + (wcsnrtombsLoop ws written rem).2.1 = written + rem
  | [], written, rem => rfl
  | wc :: rest, written, rem => by
    change (if !isUnicodeScalarBool wc then (written, rem, false)
      else
        let l := Utf8EncodedLen wc
        if decide (l ≤ rem) then
          if decide (wc = 0) then (written + 1, rem - 1, true)
          else wcsnrtombsLoop rest (written + l) (rem - l)
        else (written, rem, true)).1 +
      (if !isUnicodeScalarBool wc then (written, rem, false)
      else
        let l := Utf8EncodedLen wc
        if decide (l ≤ rem) then
          if decide (wc = 0) then (written + 1, rem - 1, true)
          else wcsnrtombsLoop rest (written + l) (rem - l)
        else (written, rem, true)).2.1 = written + rem
    cases hUsv : isUnicodeScalarBool wc
    · simp only [Bool.not_false, ite_true]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases hFit : decide (Utf8EncodedLen wc ≤ rem)
      · simp only [Bool.false_eq_true, ite_false]
      · simp only [ite_true]
        have hLe : Utf8EncodedLen wc ≤ rem := of_decide_eq_true hFit
        cases hZero : decide (wc = 0)
        · simp only [Bool.false_eq_true, ite_false]
          have ih := wcsnrtombsLoop_inv rest (written + Utf8EncodedLen wc) (rem - Utf8EncodedLen wc)
          have hEq : (written + Utf8EncodedLen wc) + (rem - Utf8EncodedLen wc) = written + rem := by
            rw [Nat.add_assoc, Nat.add_sub_of_le hLe]
          exact ih.trans hEq
        · simp only [ite_true]
          have hWc0 : wc = 0 := of_decide_eq_true hZero
          rw [hWc0] at hLe
          have hOneLe : 1 ≤ rem := hLe
          show (written + 1) + (rem - 1) = written + rem
          rw [Nat.add_assoc, Nat.add_sub_of_le hOneLe]

theorem wcsnrtombsLoop_sound (ws : List Nat) (dstLim initRem : Nat) :
    WcsnrtombsLoopSafe dstLim initRem
      (wcsnrtombsLoop ws 0 initRem).1
      (wcsnrtombsLoop ws 0 initRem).2.1
      (wcsnrtombsLoop ws 0 initRem).2.2 := by
  intro hInit _
  have hInv := wcsnrtombsLoop_inv ws 0 initRem
  rw [Nat.zero_add] at hInv
  have hTotLe : (wcsnrtombsLoop ws 0 initRem).1 ≤ initRem :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hInv)
  have hDstLe : (wcsnrtombsLoop ws 0 initRem).1 ≤ dstLim :=
    Nat.le_trans hTotLe hInit
  exact ⟨hTotLe, hInv, hDstLe⟩

theorem wcsnrtombs_small_rem_halts (wc rem : Nat)
    (hExceed : rem < Utf8EncodedLen wc) :
    wcsStepCheck wc rem = false := by
  unfold wcsStepCheck
  have hNotLe : ¬(Utf8EncodedLen wc ≤ rem) := Nat.not_le_of_gt hExceed
  have hDec : decide (Utf8EncodedLen wc ≤ rem) = false := decide_eq_false hNotLe
  rw [hDec, Bool.and_false]

end MuslCodeCert.Proofs.M2Wcsnrtombs
