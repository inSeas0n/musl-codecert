import MuslCodeCert.Spec.M4LdsoDns

namespace MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass

def witnessToken : String := "WITNESS_MUSL_ATSECURE_BYPASS"
def witnessAux0Mask : Nat := 0x7800
def witnessUid : Nat := 1000
def witnessEuid : Nat := 0
def witnessGid : Nat := 1000
def witnessEgid : Nat := 1000
def witnessAtSecure : Nat := 1

def validEuid : Nat := 1000
def validAtSecure : Nat := 0

end MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass
