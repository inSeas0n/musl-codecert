import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.Witness
import MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.NonVacuity

namespace MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M3Mallocng

theorem buggy_not_safe :
    ¬MallocngSizeClassSafe witnessReq (sizeClassCap (sizeToClassBuggy witnessReq)) true := by
  intro hSafe
  have hLe := hSafe rfl
  exact Nat.not_le_of_gt (by decide : sizeClassCap (sizeToClassBuggy witnessReq) < witnessReq) hLe

end MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc
