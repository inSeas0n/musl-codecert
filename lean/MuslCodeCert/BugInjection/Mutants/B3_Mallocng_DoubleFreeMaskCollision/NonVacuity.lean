import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.Witness

namespace MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision

open MuslCodeCert.Spec.M3Mallocng

theorem clean_accepts_valid_free :
    mallocngFreeCheck witnessAvail validFreed witnessIdx witnessLastIdx = true := rfl

theorem clean_rejects_double_free :
    mallocngFreeCheck witnessAvail witnessFreed witnessIdx witnessLastIdx = false := rfl

theorem buggy_accepts_double_free :
    mallocngFreeBuggyCheck witnessAvail witnessFreed witnessIdx witnessLastIdx = true := rfl

end MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision
