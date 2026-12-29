import MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.Disproof
import MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.Disproof
import MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.Disproof
import MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.Disproof
import MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.Disproof
import MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.Disproof
import MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.Disproof
import MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.Disproof

namespace MuslCodeCert.BugInjection

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8
open MuslCodeCert.Spec.M2Wcsnrtombs
open MuslCodeCert.Spec.M3Mallocng
open MuslCodeCert.Spec.M4LdsoDns

theorem allEightMuslBugsDisproved :
    (¬IconvEucKrBoundsSafe
      Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessC
      Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessD
      (iconvEucKrBuggyCheck
        Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessC
        Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessD
        Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessOutPos
        Historical.B1_CVE_2025_26519_IconvEucKrOob.witnessOutCap)) ∧
    (¬WcsnrtombsStepSafe
      Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessDstPos
      Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessDstLim
      Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessRem
      (wcsStepWritten Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessWc)
      (wcsStepRemAfter Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessWc
        Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessRem)
      (wcsStepPosAfter Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessDstPos
        Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessWc)
      (wcsStepBuggyCheck Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessWc
        Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.witnessRem)) ∧
    (¬MallocngFreeSafe
      Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessAvail
      Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessFreed
      Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessIdx
      Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessLastIdx
      (mallocngFreeBuggyCheck
        Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessAvail
        Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessFreed
        Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessIdx
        Mutants.B3_Mallocng_DoubleFreeMaskCollision.witnessLastIdx)) ∧
    (¬MallocngSlotBoundsSafe
      Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessIdx
      Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessLastIdx
      Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessOff
      Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessScUnits
      Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessMapUnits
      (mallocngSlotBoundsBuggyCheck
        Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessIdx
        Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessLastIdx
        Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessOff
        Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessScUnits
        Mutants.B4_Mallocng_SlotIndexOutOfBounds.witnessMapUnits)) ∧
    (¬MallocngSizeClassSafe
      Mutants.B5_Mallocng_SizeClassUnderalloc.witnessReq
      (sizeClassCap (sizeToClassBuggy Mutants.B5_Mallocng_SizeClassUnderalloc.witnessReq)) true) ∧
    (¬LdsoAtSecureSafe
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAux0Mask
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessUid
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEuid
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessGid
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEgid
      Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAtSecure
      (ldsoEffPreloadBuggy
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAux0Mask
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessUid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEuid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessGid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEgid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAtSecure true)
      (ldsoEffLibpathBuggy
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAux0Mask
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessUid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEuid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessGid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessEgid
        Mutants.B6_Ldso_AtSecureLdPreloadBypass.witnessAtSecure true)) ∧
    (¬DnsCompressionStepSafe
      Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessPktLen
      Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessPtr
      Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessNextPtr
      Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessSteps
      (Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessSteps + 1)
      (dnsCompressionBuggyAccept
        Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessPktLen
        Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessPtr
        Historical.B7_CVE_2017_15650_DnsPointerCycle.witnessNextPtr)) ∧
    (¬Utf8CanonicalSafe
      Mutants.B8_Utf8_OverlongEncodingAccept.witnessLen
      (utf8DecodeCp
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessLen
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB0
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB1
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB2
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB3)
      (utf8DecodeBuggy
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessLen
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB0
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB1
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB2
        Mutants.B8_Utf8_OverlongEncodingAccept.witnessB3)) :=
  ⟨Historical.B1_CVE_2025_26519_IconvEucKrOob.buggy_not_safe,
   Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.buggy_not_safe,
   Mutants.B3_Mallocng_DoubleFreeMaskCollision.buggy_not_safe,
   Mutants.B4_Mallocng_SlotIndexOutOfBounds.buggy_not_safe,
   Mutants.B5_Mallocng_SizeClassUnderalloc.buggy_not_safe,
   Mutants.B6_Ldso_AtSecureLdPreloadBypass.buggy_not_safe,
   Historical.B7_CVE_2017_15650_DnsPointerCycle.buggy_not_safe,
   Mutants.B8_Utf8_OverlongEncodingAccept.buggy_not_safe⟩

end MuslCodeCert.BugInjection
