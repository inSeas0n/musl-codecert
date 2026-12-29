import MuslCodeCert.Spec.M1IconvUtf8

namespace MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept

def witnessToken : String := "WITNESS_MUSL_UTF8_OVERLONG"
def witnessLen : Nat := 3
def witnessB0 : Nat := 0xE0
def witnessB1 : Nat := 0x80
def witnessB2 : Nat := 0xAF
def witnessB3 : Nat := 0

def validB0 : Nat := 0xE2
def validB1 : Nat := 0x82
def validB2 : Nat := 0xAC

end MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept
