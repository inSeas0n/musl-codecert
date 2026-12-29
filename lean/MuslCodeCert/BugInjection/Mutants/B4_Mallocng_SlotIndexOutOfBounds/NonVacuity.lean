import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.Witness

namespace MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds

open MuslCodeCert.Spec.M3Mallocng

theorem clean_accepts_valid_slot :
    mallocngSlotBoundsCheck validIdx witnessLastIdx validOff witnessScUnits witnessMapUnits = true := rfl

theorem clean_rejects_oob_slot :
    mallocngSlotBoundsCheck witnessIdx witnessLastIdx witnessOff witnessScUnits witnessMapUnits = false := rfl

theorem buggy_accepts_oob_slot :
    mallocngSlotBoundsBuggyCheck witnessIdx witnessLastIdx witnessOff witnessScUnits witnessMapUnits = true := rfl

end MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds
