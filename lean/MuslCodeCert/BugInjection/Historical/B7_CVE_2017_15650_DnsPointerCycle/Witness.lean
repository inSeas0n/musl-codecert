import MuslCodeCert.Spec.M4LdsoDns

namespace MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle

def witnessToken : String := "WITNESS_MUSL_DNS_PTR_CYCLE"
def witnessPktLen : Nat := 16
def witnessPtr : Nat := 0
def witnessNextPtr : Nat := 2
def witnessSteps : Nat := 0
def witnessCyclePkt : List Nat := [0xC0, 0x02, 0xC0, 0x00]

def validPtr : Nat := 8
def validNextPtr : Nat := 2
def validDnsPkt : List Nat := [3, 119, 119, 119, 0]

end MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle
