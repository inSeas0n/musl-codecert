import MuslCodeCert.Spec.M1IconvUtf8

namespace MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob

def witnessToken : String := "WITNESS_MUSL_ICONV_EUCKR_OOB"
def witnessC : Nat := 0xC8
def witnessD : Nat := 0x41
def witnessOutPos : Nat := 0
def witnessOutCap : Nat := 4

def validC : Nat := 0x81
def validD : Nat := 0x41

end MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob
