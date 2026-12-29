import MuslCodeCert.Spec.M3Mallocng

namespace MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds

def witnessToken : String := "WITNESS_MUSL_MALLOCNG_SLOT_OOB"
def witnessIdx : Nat := 8
def witnessLastIdx : Nat := 7
def witnessOff : Nat := 16
def witnessScUnits : Nat := 2
def witnessMapUnits : Nat := 256

def validIdx : Nat := 3
def validOff : Nat := 6

end MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds
