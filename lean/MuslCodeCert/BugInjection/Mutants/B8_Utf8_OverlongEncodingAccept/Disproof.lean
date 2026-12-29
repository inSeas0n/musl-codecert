import MuslCodeCert.Spec.M1IconvUtf8
import MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.Witness
import MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.NonVacuity

namespace MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8

theorem buggy_not_safe :
    ¬Utf8CanonicalSafe witnessLen (utf8DecodeCp witnessLen witnessB0 witnessB1 witnessB2 witnessB3)
      (utf8DecodeBuggy witnessLen witnessB0 witnessB1 witnessB2 witnessB3) := by
  intro hSafe
  have hRes := hSafe buggy_accepts_overlong_utf8
  cases hRes.2 with
  | inl h1 => exact (by decide : witnessLen ≠ 1) h1.1
  | inr h234 =>
    cases h234 with
    | inl h2 => exact (by decide : witnessLen ≠ 2) h2.1
    | inr h34 =>
      cases h34 with
      | inl h3 =>
        exact Nat.not_le_of_gt
          (by decide : utf8DecodeCp witnessLen witnessB0 witnessB1 witnessB2 witnessB3 < 0x800)
          h3.2.1
      | inr h4 => exact (by decide : witnessLen ≠ 4) h4.1

end MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept
