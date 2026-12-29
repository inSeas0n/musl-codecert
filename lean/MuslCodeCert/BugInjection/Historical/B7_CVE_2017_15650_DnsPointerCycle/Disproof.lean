import MuslCodeCert.Spec.M4LdsoDns
import MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.Witness
import MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.NonVacuity

namespace MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M4LdsoDns

theorem buggy_not_safe :
    ¬DnsCompressionStepSafe witnessPktLen witnessPtr witnessNextPtr witnessSteps (witnessSteps + 1)
      (dnsCompressionBuggyAccept witnessPktLen witnessPtr witnessNextPtr) := by
  intro hSafe
  have hRes := hSafe (by decide) (by decide) buggy_accepts_cycle_step
  exact Nat.not_lt_of_ge (Nat.zero_le witnessNextPtr) hRes.1

end MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle
