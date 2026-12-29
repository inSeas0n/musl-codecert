import MuslCodeCert.Spec.M1IconvUtf8
import MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.Witness

namespace MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob

open MuslCodeCert.Spec.M1IconvUtf8

theorem clean_accepts_valid_euckr :
    iconvEucKrToUtf8Check validC validD witnessOutPos witnessOutCap = true := rfl

theorem clean_rejects_witness_euckr :
    iconvEucKrToUtf8Check witnessC witnessD witnessOutPos witnessOutCap = false := rfl

theorem buggy_accepts_witness_euckr :
    iconvEucKrBuggyCheck witnessC witnessD witnessOutPos witnessOutCap = true := rfl

end MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob
