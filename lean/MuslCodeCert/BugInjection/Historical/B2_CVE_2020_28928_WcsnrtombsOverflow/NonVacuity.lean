import MuslCodeCert.Spec.M2Wcsnrtombs
import MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.Witness

namespace MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow

open MuslCodeCert.Spec.M2Wcsnrtombs

theorem clean_accepts_valid_wc :
    wcsStepCheck validWc witnessRem = true := rfl

theorem clean_rejects_witness_wc :
    wcsStepCheck witnessWc witnessRem = false := rfl

theorem buggy_accepts_witness_wc :
    wcsStepBuggyCheck witnessWc witnessRem = true := rfl

end MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow
