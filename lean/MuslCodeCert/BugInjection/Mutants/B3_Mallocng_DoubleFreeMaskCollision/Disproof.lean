import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.Witness
import MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.NonVacuity

namespace MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M3Mallocng

theorem buggy_not_safe :
    ¬MallocngFreeSafe witnessAvail witnessFreed witnessIdx witnessLastIdx
      (mallocngFreeBuggyCheck witnessAvail witnessFreed witnessIdx witnessLastIdx) := by
  intro hSafe
  have hRes := hSafe buggy_accepts_double_free
  exact hRes.2.2.2.1 rfl

end MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision
