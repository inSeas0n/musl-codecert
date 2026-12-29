import MuslCodeCert.Spec.M4LdsoDns

namespace MuslCodeCert.Proofs.M4LdsoDns

open ConstellationCore.ByteSec
open ConstellationCore.CertComb
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M4LdsoDns

/-! # Proofs for M4 (`ldso` `AT_SECURE` Env Scrubbing & `CVE-2017-15650` DNS Compression / RDATA Bounds)

Strictly theorem-only module (`0` definitions, `0` `BugInjection` imports) for Palomar Kernel #6.
Consumes `ConstellationCore.ByteSec.sliceInBounds_sound` and `ConstellationCore.CertComb.checkAllZip_sound`.
Axiom ceiling: strictly `<= {propext}`.
-/

private theorem ldsoIsSecure_of_trigger (aux0Mask uid euid gid egid atSecure : Nat)
    (hTrig : aux0Mask ≠ 0x7800 ∨ uid ≠ euid ∨ gid ≠ egid ∨ atSecure ≠ 0) :
    ldsoIsSecure aux0Mask uid euid gid egid atSecure = true := by
  unfold ldsoIsSecure
  cases hTrig with
  | inl hAux =>
    have hF : decide (aux0Mask = 0x7800) = false := decide_eq_false hAux
    rw [hF]; rfl
  | inr hRest =>
    cases hRest with
    | inl hUid =>
      have hF : decide (uid = euid) = false := decide_eq_false hUid
      rw [hF]; simp only [Bool.not_false, Bool.or_true, Bool.true_or]
    | inr hRest2 =>
      cases hRest2 with
      | inl hGid =>
        have hF : decide (gid = egid) = false := decide_eq_false hGid
        rw [hF]; simp only [Bool.not_false, Bool.or_true, Bool.true_or]
      | inr hSec =>
        have hF : decide (atSecure = 0) = false := decide_eq_false hSec
        rw [hF]; simp only [Bool.not_false, Bool.or_true]

theorem ldsoAtSecure_sound (aux0Mask uid euid gid egid atSecure : Nat)
    (reqPreload reqLibpath : Bool) :
    LdsoAtSecureSafe aux0Mask uid euid gid egid atSecure
      (ldsoEffPreload aux0Mask uid euid gid egid atSecure reqPreload)
      (ldsoEffLibpath aux0Mask uid euid gid egid atSecure reqLibpath) := by
  intro hTrig
  have hSec := ldsoIsSecure_of_trigger aux0Mask uid euid gid egid atSecure hTrig
  unfold ldsoEffPreload ldsoEffLibpath
  rw [hSec]
  exact ⟨rfl, rfl⟩

theorem dnsCompressionStepCheck_sound (pktLen ptr nextPtr steps : Nat) :
    DnsCompressionStepSafe pktLen ptr nextPtr steps (steps + 1)
      (dnsCompressionStepCheck pktLen ptr nextPtr steps) := by
  intro hPkt hInv hOk
  unfold dnsCompressionStepCheck at hOk
  have hBack : nextPtr < ptr := of_decide_eq_true (bool_and_right hOk)
  have hNextInv : steps + 1 + nextPtr < pktLen := by
    have hLe : nextPtr + 1 ≤ ptr := hBack
    have hAdd : steps + (nextPtr + 1) ≤ steps + ptr := Nat.add_le_add_left hLe steps
    have hRearr : steps + 1 + nextPtr = steps + (nextPtr + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 nextPtr]
    rw [hRearr]
    exact Nat.lt_of_le_of_lt hAdd hInv
  have hStepsNextLePkt : steps + 1 ≤ pktLen :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right (steps + 1) nextPtr) hNextInv)
  have hStepsNext255 : steps + 1 ≤ 255 := Nat.le_trans hStepsNextLePkt hPkt
  exact ⟨hBack, rfl, hStepsNext255, hNextInv⟩

private theorem dnExpandFuel_steps_le :
    ∀ (fuel : Nat) (pkt : List Nat) (pos destLen dend steps : Nat),
      (dnExpandFuel fuel pkt pos destLen dend steps).2 ≤ steps + fuel
  | 0, _, _, _, _, steps => Nat.le_refl steps
  | fuel + 1, pkt, pos, destLen, dend, steps => by
    change (match listGetNat pkt pos with
      | none => (false, steps)
      | some b0 =>
        if decide (192 ≤ b0) then
          match listGetNat pkt (pos + 1) with
          | none => (false, steps + 1)
          | some b1 =>
            let j := (b0 % 64) * 256 + b1
            if decide (j < pkt.length) then
              dnExpandFuel fuel pkt j destLen dend (steps + 1)
            else (false, steps + 1)
        else if decide (64 ≤ b0) then
          match listGetNat pkt (pos + 1) with
          | none => (false, steps + 1)
          | some b1 =>
            let j := (b0 % 64) * 256 + b1
            if decide (j < pkt.length) then
              dnExpandFuel fuel pkt j destLen dend (steps + 1)
            else (false, steps + 1)
        else if decide (0 < b0) then
          let sep := if decide (destLen = 0) then 0 else 1
          let nextPos := pos + 1 + b0
          let nextDest := destLen + sep + b0
          if decide (nextPos < pkt.length) && decide (nextDest < dend) then
            dnExpandFuel fuel pkt nextPos nextDest dend (steps + 1)
          else (false, steps + 1)
        else (true, steps + 1)).2 ≤ steps + (fuel + 1)
    cases listGetNat pkt pos with
    | none => exact Nat.le_add_right steps (fuel + 1)
    | some b0 =>
      dsimp only
      cases h192 : decide (192 ≤ b0)
      · simp only [Bool.false_eq_true, ite_false]
        cases h64 : decide (64 ≤ b0)
        · simp only [Bool.false_eq_true, ite_false]
          cases hPos : decide (0 < b0)
          · simp only [Bool.false_eq_true, ite_false]
            exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
          · simp only [ite_true]
            cases hFits : (decide (pos + 1 + b0 < pkt.length) &&
                decide (destLen + (if decide (destLen = 0) then 0 else 1) + b0 < dend))
            · simp only [Bool.false_eq_true, ite_false]
              exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
            · simp only [ite_true]
              have ih := dnExpandFuel_steps_le fuel pkt (pos + 1 + b0)
                (destLen + (if decide (destLen = 0) then 0 else 1) + b0) dend (steps + 1)
              rw [Nat.add_assoc steps 1 fuel, Nat.add_comm 1 fuel] at ih
              exact ih
        · simp only [ite_true]
          cases listGetNat pkt (pos + 1) with
          | none => exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
          | some b1 =>
            dsimp only
            cases hJ : decide ((b0 % 64) * 256 + b1 < pkt.length)
            · simp only [Bool.false_eq_true, ite_false]
              exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
            · simp only [ite_true]
              have ih := dnExpandFuel_steps_le fuel pkt ((b0 % 64) * 256 + b1) destLen dend (steps + 1)
              rw [Nat.add_assoc, Nat.add_comm 1 fuel] at ih
              exact ih
      · simp only [ite_true]
        cases listGetNat pkt (pos + 1) with
        | none => exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
        | some b1 =>
          dsimp only
          cases hJ : decide ((b0 % 64) * 256 + b1 < pkt.length)
          · simp only [Bool.false_eq_true, ite_false]
            exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le fuel)) steps
          · simp only [ite_true]
            have ih := dnExpandFuel_steps_le fuel pkt ((b0 % 64) * 256 + b1) destLen dend (steps + 1)
            rw [Nat.add_assoc, Nat.add_comm 1 fuel] at ih
            exact ih

private theorem dnExpandBudget_le (n : Nat) : dnExpandBudget n ≤ n := by
  unfold dnExpandBudget
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    have h2 : k + 1 + 1 ≤ 2 * (k + 1) := by
      rw [Nat.two_mul]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) (k + 1)
    have hDiv := Nat.div_le_div_right (c := 2) h2
    rw [Nat.mul_div_right (k + 1) (Nat.zero_lt_succ 1)] at hDiv
    exact hDiv

theorem dnExpandRun_bounded (pkt : List Nat) (src space : Nat) :
    DnsExpandBoundedSafe pkt.length (dnExpandSteps pkt src space) (dnExpandOk pkt src space) := by
  intro hPkt _
  unfold dnExpandSteps dnExpandRun
  cases hGuard : (decide (pkt.length = 0) || decide (pkt.length ≤ src) || decide (space = 0))
  · simp only [Bool.false_eq_true, ite_false]
    have hLe := dnExpandFuel_steps_le (dnExpandBudget pkt.length) pkt src 0
      (if decide (254 < space) then 254 else space) 0
    rw [Nat.zero_add] at hLe
    have hPktLe : (dnExpandFuel (dnExpandBudget pkt.length) pkt src 0
        (if decide (254 < space) then 254 else space) 0).2 ≤ pkt.length :=
      Nat.le_trans hLe (dnExpandBudget_le pkt.length)
    exact ⟨hPktLe, Nat.le_trans hPktLe hPkt⟩
  · simp only [ite_true]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem dnsParseRdataCheck_sound (rlen pos rdataLen : Nat) :
    DnsParseRdataSafe rlen pos rdataLen (dnsParseRdataCheck rlen pos rdataLen) := by
  intro h
  exact sliceInBounds_sound pos (10 + rdataLen) rlen h

theorem dnsParseAllAnswersCheck_sound (rlen : Nat) (positions lens : List Nat)
    (h : dnsParseAllAnswersCheck rlen positions lens = true) :
    positions.length = lens.length ∧
    ∀ i (h1 : i < positions.length) (h2 : i < lens.length),
      noOverflowWindow (positions[i]'h1) (10 + (lens[i]'h2)) rlen := by
  have hZip := checkAllZip_sound (fun pos len => dnsParseRdataCheck rlen pos len) positions lens h
  refine ⟨hZip.1, ?_⟩
  intro i h1 h2
  exact dnsParseRdataCheck_sound rlen (positions[i]'h1) (lens[i]'h2) (hZip.2 i h1 h2)

end MuslCodeCert.Proofs.M4LdsoDns
