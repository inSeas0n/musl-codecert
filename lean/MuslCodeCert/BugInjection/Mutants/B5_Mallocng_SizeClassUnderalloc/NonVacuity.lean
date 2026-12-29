import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.Witness

namespace MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc

open MuslCodeCert.Spec.M3Mallocng

theorem clean_accepts_valid_req :
    sizeClassUnderallocCheck validReq = true := rfl

theorem clean_accepts_witness_req :
    sizeClassUnderallocCheck witnessReq = true := rfl

theorem buggy_underallocates_witness_req :
    sizeClassUnderallocBuggyCheck witnessReq = false := rfl

end MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc
