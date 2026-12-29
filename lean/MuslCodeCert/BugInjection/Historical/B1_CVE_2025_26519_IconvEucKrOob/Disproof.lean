import MuslCodeCert.Spec.M1IconvUtf8
import MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.Witness
import MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.NonVacuity

namespace MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8

theorem buggy_not_safe :
    ¬IconvEucKrBoundsSafe witnessC witnessD
      (iconvEucKrBuggyCheck witnessC witnessD witnessOutPos witnessOutCap) := by
  intro hSafe
  have hRes := hSafe buggy_accepts_witness_euckr
  cases hRes with
  | inl hAsc => exact Nat.not_lt_of_ge (by decide : 0x80 ≤ witnessC) hAsc
  | inr hRest =>
    cases hRest with
    | inl hKsc => exact Nat.not_le_of_gt (by decide : witnessD < 0xA1) hKsc.2.2.1
    | inr hCp => exact Nat.not_le_of_gt (by decide : 0xC6 < witnessC) hCp.2.1

end MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob
