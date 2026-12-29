import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.Witness
import MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.NonVacuity

namespace MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M3Mallocng

theorem buggy_not_safe :
    ¬MallocngSlotBoundsSafe witnessIdx witnessLastIdx witnessOff witnessScUnits witnessMapUnits
      (mallocngSlotBoundsBuggyCheck witnessIdx witnessLastIdx witnessOff witnessScUnits witnessMapUnits) := by
  intro hSafe
  have hRes := hSafe buggy_accepts_oob_slot
  exact Nat.not_le_of_gt (by decide : witnessLastIdx < witnessIdx) hRes.1

end MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds
