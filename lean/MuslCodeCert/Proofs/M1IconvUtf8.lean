import MuslCodeCert.Spec.M1IconvUtf8

namespace MuslCodeCert.Proofs.M1IconvUtf8

open ConstellationCore.CertComb
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8

/-! # Proofs for M1 (`CVE-2025-26519` iconv EUC-KR -> UTF-8 & `B8` UTF-8 Canonicality)

Strictly theorem-only module (`0` definitions, `0` `BugInjection` imports) for Palomar Kernel #6.
Axiom ceiling: strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`).
-/

theorem isUnicodeScalarBool_sound (cp : Nat) (h : isUnicodeScalarBool cp = true) :
    IsUnicodeScalar cp := by
  unfold isUnicodeScalarBool at h
  have hMax : cp ≤ 0x10FFFF := of_decide_eq_true (bool_and_left h)
  have hOr := bool_or_cases (bool_and_right h)
  cases hOr with
  | inl hlt => exact ⟨hMax, Or.inl (of_decide_eq_true hlt)⟩
  | inr hgt => exact ⟨hMax, Or.inr (of_decide_eq_true hgt)⟩

theorem utf8EncodedLen_bounds (cp : Nat) :
    1 ≤ Utf8EncodedLen cp ∧ Utf8EncodedLen cp ≤ 4 := by
  unfold Utf8EncodedLen
  cases h1 : decide (cp ≤ 0x7F)
  · have h1' : ¬(cp ≤ 0x7F) := of_decide_eq_false h1
    simp only [h1', ite_false]
    cases h2 : decide (cp ≤ 0x7FF)
    · have h2' : ¬(cp ≤ 0x7FF) := of_decide_eq_false h2
      simp only [h2', ite_false]
      cases h3 : decide (cp ≤ 0xFFFF)
      · have h3' : ¬(cp ≤ 0xFFFF) := of_decide_eq_false h3
        simp only [h3', ite_false]
        exact ⟨by decide, by decide⟩
      · have h3' : cp ≤ 0xFFFF := of_decide_eq_true h3
        simp only [h3', ite_true]
        exact ⟨by decide, by decide⟩
    · have h2' : cp ≤ 0x7FF := of_decide_eq_true h2
      simp only [h2', ite_true]
      exact ⟨by decide, by decide⟩
  · have h1' : cp ≤ 0x7F := of_decide_eq_true h1
    simp only [h1', ite_true]
    exact ⟨by decide, by decide⟩

theorem iconvUtf8WriteCheck_sound (cp outPos outCap : Nat) :
    IconvUtf8WriteSafe cp outPos outCap (iconvUtf8WriteCheck cp outPos outCap) := by
  intro h
  unfold iconvUtf8WriteCheck at h
  have hUsv := isUnicodeScalarBool_sound cp (bool_and_left h)
  have hFit : outPos + Utf8EncodedLen cp ≤ outCap := of_decide_eq_true (bool_and_right h)
  have hLen := utf8EncodedLen_bounds cp
  exact ⟨hUsv, hLen.1, hLen.2, hFit⟩

theorem eucKrPairValid_sound (c d : Nat) :
    IconvEucKrBoundsSafe c d (eucKrPairValid c d) := by
  intro h
  unfold eucKrPairValid at h
  cases bool_or_cases h with
  | inl h1 =>
    cases bool_or_cases h1 with
    | inl hAsc => exact Or.inl (of_decide_eq_true hAsc)
    | inr hKsc =>
      unfold isKscRange at hKsc
      have hLeft := bool_and_left hKsc
      have hDHi : d ≤ 0xFE := of_decide_eq_true (bool_and_right hKsc)
      have hDLo : 0xA1 ≤ d := of_decide_eq_true (bool_and_right hLeft)
      have hC := bool_and_left hLeft
      have hCHi : c ≤ 0xFD := of_decide_eq_true (bool_and_right hC)
      have hCLo : 0xA1 ≤ c := of_decide_eq_true (bool_and_left hC)
      exact Or.inr (Or.inl ⟨hCLo, hCHi, hDLo, hDHi⟩)
  | inr hCp =>
    unfold isCp949HangulRange at hCp
    have hPre := bool_and_left hCp
    have hCond := bool_and_right hPre
    have hCRange := bool_and_left hPre
    have hCLo : 0x81 ≤ c := of_decide_eq_true (bool_and_left hCRange)
    have hCHi : c ≤ 0xC6 := of_decide_eq_true (bool_and_right hCRange)
    cases bool_or_cases hCond with
    | inl hLt => exact Or.inr (Or.inr ⟨hCLo, hCHi, Or.inl (of_decide_eq_true hLt)⟩)
    | inr hLe => exact Or.inr (Or.inr ⟨hCLo, hCHi, Or.inr (of_decide_eq_true hLe)⟩)

theorem iconvEucKrToUtf8Check_sound (c d outPos outCap : Nat)
    (h : iconvEucKrToUtf8Check c d outPos outCap = true) :
    IconvEucKrBoundsSafe c d true ∧
    IconvUtf8WriteSafe (eucKrRepresentativeCp c d) outPos outCap true := by
  unfold iconvEucKrToUtf8Check at h
  have hPair : eucKrPairValid c d = true := bool_and_left h
  have hWrite : iconvUtf8WriteCheck (eucKrRepresentativeCp c d) outPos outCap = true :=
    bool_and_right h
  exact ⟨fun _ => eucKrPairValid_sound c d hPair,
         fun _ => iconvUtf8WriteCheck_sound (eucKrRepresentativeCp c d) outPos outCap hWrite⟩

private theorem add_le_add_of_le_of_le {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem utf8_len1_sound (b0 : Nat) (h : b0 ≤ 0x7F) :
    IsUnicodeScalar b0 ∧ b0 ≤ 0x7F :=
  ⟨⟨Nat.le_trans h (by decide), Or.inl (Nat.lt_of_le_of_lt h (by decide))⟩, h⟩

private theorem utf8_len2_sound (b0 b1 : Nat)
    (h0Lo : 0xC2 ≤ b0) (h0Hi : b0 ≤ 0xDF) (h1Hi : b1 ≤ 0xBF) :
    let cp := (b0 - 0xC0) * 64 + (b1 - 0x80)
    IsUnicodeScalar cp ∧ 0x80 ≤ cp ∧ cp ≤ 0x7FF := by
  have hb0Lo : 2 ≤ b0 - 0xC0 := Nat.sub_le_sub_right h0Lo 0xC0
  have hb0Hi : b0 - 0xC0 ≤ 31 := Nat.sub_le_sub_right h0Hi 0xC0
  have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
  have hCpLo : 0x80 ≤ (b0 - 0xC0) * 64 + (b1 - 0x80) :=
    Nat.le_trans (Nat.mul_le_mul_right 64 hb0Lo) (Nat.le_add_right _ _)
  have hCpHi : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x7FF :=
    add_le_add_of_le_of_le (Nat.mul_le_mul_right 64 hb0Hi) hb1Hi
  have hMax : (b0 - 0xC0) * 64 + (b1 - 0x80) ≤ 0x10FFFF :=
    Nat.le_trans hCpHi (by decide)
  have hLtSurr : (b0 - 0xC0) * 64 + (b1 - 0x80) < 0xD800 :=
    Nat.lt_of_le_of_lt hCpHi (by decide)
  exact ⟨⟨hMax, Or.inl hLtSurr⟩, hCpLo, hCpHi⟩

private theorem utf8_len3_bounds (b0 b1 b2 : Nat)
    (h0Hi : b0 ≤ 0xEF)
    (h1Hi : b1 ≤ 0xBF) (h2Hi : b2 ≤ 0xBF) :
    (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF := by
  have hb0Hi : b0 - 0xE0 ≤ 15 := Nat.sub_le_sub_right h0Hi 0xE0
  have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
  have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
  have h12 : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 ≤ 15 * 4096 + 63 * 64 :=
    add_le_add_of_le_of_le (Nat.mul_le_mul_right 4096 hb0Hi) (Nat.mul_le_mul_right 64 hb1Hi)
  exact add_le_add_of_le_of_le h12 hb2Hi

private theorem utf8_len4_bounds (b0 b1 b2 b3 : Nat)
    (h0Hi : b0 ≤ 0xF3) (h1Hi : b1 ≤ 0xBF) (h2Hi : b2 ≤ 0xBF) (h3Hi : b3 ≤ 0xBF) :
    (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0xFFFFF := by
  have hb0Hi : b0 - 0xF0 ≤ 3 := Nat.sub_le_sub_right h0Hi 0xF0
  have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
  have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
  have hb3Hi : b3 - 0x80 ≤ 63 := Nat.sub_le_sub_right h3Hi 0x80
  have h12 := add_le_add_of_le_of_le (Nat.mul_le_mul_right 262144 hb0Hi) (Nat.mul_le_mul_right 4096 hb1Hi)
  have h123 := add_le_add_of_le_of_le h12 (Nat.mul_le_mul_right 64 hb2Hi)
  exact add_le_add_of_le_of_le h123 hb3Hi

theorem utf8DecodeValid_sound (len b0 b1 b2 b3 : Nat) :
    Utf8CanonicalSafe len (utf8DecodeCp len b0 b1 b2 b3) (utf8DecodeValid len b0 b1 b2 b3) := by
  intro h
  unfold utf8DecodeValid at h
  unfold utf8DecodeCp
  cases hL1 : decide (len = 1)
  · rw [hL1] at h
    cases hL2 : decide (len = 2)
    · rw [hL2] at h
      cases hL3 : decide (len = 3)
      · rw [hL3] at h
        cases hL4 : decide (len = 4)
        · rw [hL4] at h
          exact Bool.noConfusion h
        · rw [hL4] at h
          have hlen : len = 4 := of_decide_eq_true hL4
          cases hF0 : decide (b0 = 0xF0)
          · rw [hF0] at h
            cases hF4 : decide (b0 = 0xF4)
            · rw [hF4] at h
              have hB3 := bool_and_right h
              have hP3 := bool_and_left h
              have hB2 := bool_and_right hP3
              have hP2 := bool_and_left hP3
              have hB1 := bool_and_right hP2
              have hP1 := bool_and_left hP2
              have h0Lo : 0xF1 ≤ b0 := of_decide_eq_true (bool_and_left hP1)
              have h0Hi : b0 ≤ 0xF3 := of_decide_eq_true (bool_and_right hP1)
              have h1Hi : b1 ≤ 0xBF := of_decide_eq_true (bool_and_right hB1)
              have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
              have h3Hi : b3 ≤ 0xBF := of_decide_eq_true (bool_and_right hB3)
              have hCpHi0 := utf8_len4_bounds b0 b1 b2 b3 h0Hi h1Hi h2Hi h3Hi
              have hCpHi : (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x10FFFF :=
                Nat.le_trans hCpHi0 (by decide)
              have hb0Lo : 1 ≤ b0 - 0xF0 := Nat.sub_le_sub_right h0Lo 0xF0
              have hCpLo : 0x10000 ≤ (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) := by
                have hA : 262144 ≤ (b0 - 0xF0) * 262144 := Nat.mul_le_mul_right 262144 hb0Lo
                have hB : 0x10000 ≤ (b0 - 0xF0) * 262144 := Nat.le_trans (by decide) hA
                exact Nat.le_trans hB (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              have hGt : 0xDFFF < (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) :=
                Nat.lt_of_lt_of_le (by decide) hCpLo
              exact ⟨⟨hCpHi, Or.inr hGt⟩, Or.inr (Or.inr (Or.inr ⟨hlen, hCpLo, hCpHi⟩))⟩
            · rw [hF4] at h
              have hb0 : b0 = 0xF4 := of_decide_eq_true hF4
              have hB3 := bool_and_right h
              have hP3 := bool_and_left h
              have hB2 := bool_and_right hP3
              have hP2 := bool_and_left hP3
              have h1Hi : b1 ≤ 0x8F := of_decide_eq_true (bool_and_right hP2)
              have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
              have h3Hi : b3 ≤ 0xBF := of_decide_eq_true (bool_and_right hB3)
              rw [hb0]
              have hb1Hi : b1 - 0x80 ≤ 15 := Nat.sub_le_sub_right h1Hi 0x80
              have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
              have hb3Hi : b3 - 0x80 ≤ 63 := Nat.sub_le_sub_right h3Hi 0x80
              have hCpHi : (0xF4 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x10FFFF := by
                have h12 := add_le_add_of_le_of_le (Nat.le_refl ((0xF4 - 0xF0) * 262144)) (Nat.mul_le_mul_right 4096 hb1Hi)
                have h123 := add_le_add_of_le_of_le h12 (Nat.mul_le_mul_right 64 hb2Hi)
                exact add_le_add_of_le_of_le h123 hb3Hi
              have hCpLo : 0x10000 ≤ (0xF4 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) :=
                Nat.le_trans (by decide : 0x10000 ≤ (0xF4 - 0xF0) * 262144)
                  (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              have hGt : 0xDFFF < (0xF4 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) :=
                Nat.lt_of_lt_of_le (by decide) hCpLo
              exact ⟨⟨hCpHi, Or.inr hGt⟩, Or.inr (Or.inr (Or.inr ⟨hlen, hCpLo, hCpHi⟩))⟩
          · rw [hF0] at h
            have hb0 : b0 = 0xF0 := of_decide_eq_true hF0
            have hB3 := bool_and_right h
            have hP3 := bool_and_left h
            have hB2 := bool_and_right hP3
            have hP2 := bool_and_left hP3
            have h1Lo : 0x90 ≤ b1 := of_decide_eq_true (bool_and_left hP2)
            have h1Hi : b1 ≤ 0xBF := of_decide_eq_true (bool_and_right hP2)
            have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
            have h3Hi : b3 ≤ 0xBF := of_decide_eq_true (bool_and_right hB3)
            rw [hb0]
            have hb1Lo : 16 ≤ b1 - 0x80 := Nat.sub_le_sub_right h1Lo 0x80
            have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
            have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
            have hb3Hi : b3 - 0x80 ≤ 63 := Nat.sub_le_sub_right h3Hi 0x80
            have hCpLo : 0x10000 ≤ (0xF0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) := by
              have hA : 0x10000 ≤ (b1 - 0x80) * 4096 := Nat.mul_le_mul_right 4096 hb1Lo
              have hB : 0x10000 ≤ (0xF0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 := by
                rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add]; exact hA
              exact Nat.le_trans hB (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            have hCpHi : (0xF0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) ≤ 0x10FFFF := by
              have h12 := add_le_add_of_le_of_le (Nat.le_refl ((0xF0 - 0xF0) * 262144)) (Nat.mul_le_mul_right 4096 hb1Hi)
              have h123 := add_le_add_of_le_of_le h12 (Nat.mul_le_mul_right 64 hb2Hi)
              exact Nat.le_trans (add_le_add_of_le_of_le h123 hb3Hi) (by decide)
            have hGt : 0xDFFF < (0xF0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) :=
              Nat.lt_of_lt_of_le (by decide) hCpLo
            exact ⟨⟨hCpHi, Or.inr hGt⟩, Or.inr (Or.inr (Or.inr ⟨hlen, hCpLo, hCpHi⟩))⟩
      · rw [hL3] at h
        have hlen : len = 3 := of_decide_eq_true hL3
        cases hE0 : decide (b0 = 0xE0)
        · rw [hE0] at h
          cases hED : decide (b0 = 0xED)
          · rw [hED] at h
            have hB2 := bool_and_right h
            have hP2 := bool_and_left h
            have hB1 := bool_and_right hP2
            have hRange := bool_and_left hP2
            have h1Hi : b1 ≤ 0xBF := of_decide_eq_true (bool_and_right hB1)
            have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
            cases bool_or_cases hRange with
            | inl hLow =>
              have h0Lo : 0xE1 ≤ b0 := of_decide_eq_true (bool_and_left hLow)
              have h0Hi : b0 ≤ 0xEC := of_decide_eq_true (bool_and_right hLow)
              have hb0Lo : 1 ≤ b0 - 0xE0 := Nat.sub_le_sub_right h0Lo 0xE0
              have hb0Hi : b0 - 0xE0 ≤ 12 := Nat.sub_le_sub_right h0Hi 0xE0
              have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
              have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
              have hCpLo : 0x800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) :=
                Nat.le_trans (by decide : 0x800 ≤ 4096)
                  (Nat.le_trans (Nat.mul_le_mul_right 4096 hb0Lo)
                    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              have hCpHi0 : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xCFFF := by
                have h12 := add_le_add_of_le_of_le (Nat.mul_le_mul_right 4096 hb0Hi) (Nat.mul_le_mul_right 64 hb1Hi)
                exact add_le_add_of_le_of_le h12 hb2Hi
              have hCpHi : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF :=
                Nat.le_trans hCpHi0 (by decide)
              have hLt : (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0xD800 :=
                Nat.lt_of_le_of_lt hCpHi0 (by decide)
              exact ⟨⟨Nat.le_trans hCpHi (by decide), Or.inl hLt⟩,
                     Or.inr (Or.inr (Or.inl ⟨hlen, hCpLo, hCpHi⟩))⟩
            | inr hHigh =>
              have h0Lo : 0xEE ≤ b0 := of_decide_eq_true (bool_and_left hHigh)
              have h0Hi : b0 ≤ 0xEF := of_decide_eq_true (bool_and_right hHigh)
              have hb0Lo : 14 ≤ b0 - 0xE0 := Nat.sub_le_sub_right h0Lo 0xE0
              have hCpLo0 : 0xE000 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) :=
                Nat.le_trans (Nat.mul_le_mul_right 4096 hb0Lo)
                  (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
              have hCpLo : 0x800 ≤ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) :=
                Nat.le_trans (by decide) hCpLo0
              have hCpHi := utf8_len3_bounds b0 b1 b2 h0Hi h1Hi h2Hi
              have hGt : 0xDFFF < (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) :=
                Nat.lt_of_lt_of_le (by decide) hCpLo0
              exact ⟨⟨Nat.le_trans hCpHi (by decide), Or.inr hGt⟩,
                     Or.inr (Or.inr (Or.inl ⟨hlen, hCpLo, hCpHi⟩))⟩
          · rw [hED] at h
            have hb0 : b0 = 0xED := of_decide_eq_true hED
            have hB2 := bool_and_right h
            have hP2 := bool_and_left h
            have h1Hi : b1 ≤ 0x9F := of_decide_eq_true (bool_and_right hP2)
            have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
            rw [hb0]
            have hb1Hi : b1 - 0x80 ≤ 31 := Nat.sub_le_sub_right h1Hi 0x80
            have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
            have hCpHi0 : (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xD7FF := by
              have h12 := add_le_add_of_le_of_le (Nat.le_refl ((0xED - 0xE0) * 4096)) (Nat.mul_le_mul_right 64 hb1Hi)
              exact add_le_add_of_le_of_le h12 hb2Hi
            have hCpLo : 0x800 ≤ (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) :=
              Nat.le_trans (by decide : 0x800 ≤ (0xED - 0xE0) * 4096)
                (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
            have hCpHi : (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF :=
              Nat.le_trans hCpHi0 (by decide)
            have hLt : (0xED - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0xD800 :=
              Nat.lt_of_le_of_lt hCpHi0 (by decide)
            exact ⟨⟨Nat.le_trans hCpHi (by decide), Or.inl hLt⟩,
                   Or.inr (Or.inr (Or.inl ⟨hlen, hCpLo, hCpHi⟩))⟩
        · rw [hE0] at h
          have hb0 : b0 = 0xE0 := of_decide_eq_true hE0
          have hB2 := bool_and_right h
          have hP2 := bool_and_left h
          have h1Lo : 0xA0 ≤ b1 := of_decide_eq_true (bool_and_left hP2)
          have h1Hi : b1 ≤ 0xBF := of_decide_eq_true (bool_and_right hP2)
          have h2Hi : b2 ≤ 0xBF := of_decide_eq_true (bool_and_right hB2)
          rw [hb0]
          have hb1Lo : 32 ≤ b1 - 0x80 := Nat.sub_le_sub_right h1Lo 0x80
          have hb1Hi : b1 - 0x80 ≤ 63 := Nat.sub_le_sub_right h1Hi 0x80
          have hb2Hi : b2 - 0x80 ≤ 63 := Nat.sub_le_sub_right h2Hi 0x80
          have hCpLo : 0x800 ≤ (0xE0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) := by
            have hA : 0x800 ≤ (b1 - 0x80) * 64 := Nat.mul_le_mul_right 64 hb1Lo
            have hB : 0x800 ≤ (0xE0 - 0xE0) * 4096 + (b1 - 0x80) * 64 := by
              rw [Nat.sub_self, Nat.zero_mul, Nat.zero_add]; exact hA
            exact Nat.le_trans hB (Nat.le_add_right _ _)
          have hCpHi0 : (0xE0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFF := by
            have h12 := add_le_add_of_le_of_le (Nat.le_refl ((0xE0 - 0xE0) * 4096)) (Nat.mul_le_mul_right 64 hb1Hi)
            exact add_le_add_of_le_of_le h12 hb2Hi
          have hCpHi : (0xE0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) ≤ 0xFFFF :=
            Nat.le_trans hCpHi0 (by decide)
          have hLt : (0xE0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0xD800 :=
            Nat.lt_of_le_of_lt hCpHi0 (by decide)
          exact ⟨⟨Nat.le_trans hCpHi (by decide), Or.inl hLt⟩,
                 Or.inr (Or.inr (Or.inl ⟨hlen, hCpLo, hCpHi⟩))⟩
    · rw [hL2] at h
      have hlen : len = 2 := of_decide_eq_true hL2
      have hB1 := bool_and_right h
      have hB0 := bool_and_left h
      have h0Lo : 0xC2 ≤ b0 := of_decide_eq_true (bool_and_left hB0)
      have h0Hi : b0 ≤ 0xDF := of_decide_eq_true (bool_and_right hB0)
      have h1Hi : b1 ≤ 0xBF := of_decide_eq_true (bool_and_right hB1)
      have h2 := utf8_len2_sound b0 b1 h0Lo h0Hi h1Hi
      exact ⟨h2.1, Or.inr (Or.inl ⟨hlen, h2.2.1, h2.2.2⟩)⟩
  · rw [hL1] at h
    have hlen : len = 1 := of_decide_eq_true hL1
    have h1 := utf8_len1_sound b0 (of_decide_eq_true h)
    exact ⟨h1.1, Or.inl ⟨hlen, h1.2⟩⟩

end MuslCodeCert.Proofs.M1IconvUtf8
