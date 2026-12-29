import MuslCodeCert.Spec.M2Wcsnrtombs

namespace MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow

def witnessToken : String := "WITNESS_MUSL_WCSNRTOMBS_OOB"
def witnessWc : Nat := 0x20AC
def witnessDstPos : Nat := 0
def witnessDstLim : Nat := 2
def witnessRem : Nat := 2

def validWc : Nat := 0x41

end MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow
