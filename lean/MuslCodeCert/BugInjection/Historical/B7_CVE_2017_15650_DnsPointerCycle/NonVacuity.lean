import MuslCodeCert.Spec.M4LdsoDns
import MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.Witness

namespace MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle

open MuslCodeCert.Spec.M4LdsoDns

theorem clean_accepts_valid_dns_step :
    dnsCompressionStepCheck witnessPktLen validPtr validNextPtr witnessSteps = true := rfl

theorem clean_accepts_valid_dns_packet :
    dnExpandOk validDnsPkt 0 64 = true := rfl

theorem clean_rejects_cycle_packet :
    dnExpandOk witnessCyclePkt 0 64 = false := rfl

theorem buggy_accepts_cycle_step :
    dnsCompressionBuggyAccept witnessPktLen witnessPtr witnessNextPtr = true := rfl

end MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle
