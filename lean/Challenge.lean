import MuslCodeCert

open ConstellationCore.CertComb
open ConstellationCore.MemLayout
open ConstellationCore.ByteSec
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8
open MuslCodeCert.Spec.M2Wcsnrtombs
open MuslCodeCert.Spec.M3Mallocng
open MuslCodeCert.Spec.M4LdsoDns

/-! # Palomar `Challenge.lean` (`MuslCodeCert`, musl v1.2.6)

Restates 18 headline security theorems as anonymous `example`s and pins exact axiom sets
across 34 headline theorems (`21` zero-axiom `[]`, `13` `[propext]`, `0 Classical.choice`,
`0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
-/

example (cp outPos outCap : Nat) :
    IconvUtf8WriteSafe cp outPos outCap (iconvUtf8WriteCheck cp outPos outCap) :=
  MuslCodeCert.Proofs.M1IconvUtf8.iconvUtf8WriteCheck_sound cp outPos outCap

example (c d : Nat) :
    IconvEucKrBoundsSafe c d (eucKrPairValid c d) :=
  MuslCodeCert.Proofs.M1IconvUtf8.eucKrPairValid_sound c d

example (len b0 b1 b2 b3 : Nat) :
    Utf8CanonicalSafe len (utf8DecodeCp len b0 b1 b2 b3) (utf8DecodeValid len b0 b1 b2 b3) :=
  MuslCodeCert.Proofs.M1IconvUtf8.utf8DecodeValid_sound len b0 b1 b2 b3

example (dstPos dstLim rem wc : Nat) :
    WcsnrtombsStepSafe dstPos dstLim rem (wcsStepWritten wc)
      (wcsStepRemAfter wc rem) (wcsStepPosAfter dstPos wc) (wcsStepCheck wc rem) :=
  MuslCodeCert.Proofs.M2Wcsnrtombs.wcsStepCheck_sound dstPos dstLim rem wc

example (ws : List Nat) (dstLim initRem : Nat) :
    WcsnrtombsLoopSafe dstLim initRem
      (wcsnrtombsLoop ws 0 initRem).1
      (wcsnrtombsLoop ws 0 initRem).2.1
      (wcsnrtombsLoop ws 0 initRem).2.2 :=
  MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombsLoop_sound ws dstLim initRem

example (avail freed idx lastIdx : Nat) :
    MallocngFreeSafe avail freed idx lastIdx (mallocngFreeCheck avail freed idx lastIdx) :=
  MuslCodeCert.Proofs.M3Mallocng.mallocngFreeCheck_sound avail freed idx lastIdx

example (idx lastIdx off scUnits mapUnits : Nat) :
    MallocngSlotBoundsSafe idx lastIdx off scUnits mapUnits
      (mallocngSlotBoundsCheck idx lastIdx off scUnits mapUnits) :=
  MuslCodeCert.Proofs.M3Mallocng.mallocngSlotBoundsCheck_sound idx lastIdx off scUnits mapUnits

example : isStrictlyIncreasing sizeClasses = true :=
  MuslCodeCert.Proofs.M3Mallocng.sizeClasses_strictly_increasing

example (req sc : Nat) :
    MallocngSizeClassSafe req (sizeClassCap sc) (sizeClassFitCheck req sc) :=
  MuslCodeCert.Proofs.M3Mallocng.sizeClassFitCheck_sound req sc

example (rawOff stride req : Nat) :
    MallocngCyclicOffsetSafe
      (cyclicOffsetFold rawOff ((stride - ibBytes - req) / unitBytes))
      ((stride - ibBytes - req) / unitBytes) stride req
      (cyclicOffsetCheck rawOff stride req) :=
  MuslCodeCert.Proofs.M3Mallocng.cyclicOffsetCheck_sound rawOff stride req

example (base stride idx1 idx2 : Nat) :
    MallocngZeroSizeNonAliasing base stride idx1 idx2 :=
  MuslCodeCert.Proofs.M3Mallocng.zeroSize_non_aliasing base stride idx1 idx2

example (needed cap : Nat) (h : mmapGroupAlignCheck needed cap = true) :
    alignPad needed 4096 ≤ cap ∧ alignPad needed 4096 % 4096 = 0 :=
  MuslCodeCert.Proofs.M3Mallocng.mmapGroupAlignCheck_sound needed cap h

example (aux0Mask uid euid gid egid atSecure : Nat) (reqPreload reqLibpath : Bool) :
    LdsoAtSecureSafe aux0Mask uid euid gid egid atSecure
      (ldsoEffPreload aux0Mask uid euid gid egid atSecure reqPreload)
      (ldsoEffLibpath aux0Mask uid euid gid egid atSecure reqLibpath) :=
  MuslCodeCert.Proofs.M4LdsoDns.ldsoAtSecure_sound aux0Mask uid euid gid egid atSecure reqPreload reqLibpath

example (pktLen ptr nextPtr steps : Nat) :
    DnsCompressionStepSafe pktLen ptr nextPtr steps (steps + 1)
      (dnsCompressionStepCheck pktLen ptr nextPtr steps) :=
  MuslCodeCert.Proofs.M4LdsoDns.dnsCompressionStepCheck_sound pktLen ptr nextPtr steps

example (pkt : List Nat) (src space : Nat) :
    DnsExpandBoundedSafe pkt.length (dnExpandSteps pkt src space) (dnExpandOk pkt src space) :=
  MuslCodeCert.Proofs.M4LdsoDns.dnExpandRun_bounded pkt src space

example (rlen pos rdataLen : Nat) :
    DnsParseRdataSafe rlen pos rdataLen (dnsParseRdataCheck rlen pos rdataLen) :=
  MuslCodeCert.Proofs.M4LdsoDns.dnsParseRdataCheck_sound rlen pos rdataLen

example (base len1 : Nat) :
    spansDisjoint base len1 (base + alignPad len1 4096) :=
  MuslCodeCert.Proofs.Compositional.adjacentAlignedGroups_disjoint base len1

example (cnt stride cap : Nat) (hcur : cnt ≤ cap) (h : mulFitsBound cnt stride cap = true) :
    cnt * stride ≤ cap :=
  MuslCodeCert.Proofs.Compositional.groupSlots_mulFitsBound_sound cnt stride cap hcur h

/-- info: 'MuslCodeCert.Proofs.M1IconvUtf8.iconvUtf8WriteCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M1IconvUtf8.iconvUtf8WriteCheck_sound

/-- info: 'MuslCodeCert.Proofs.M1IconvUtf8.eucKrPairValid_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M1IconvUtf8.eucKrPairValid_sound

/-- info: 'MuslCodeCert.Proofs.M1IconvUtf8.iconvEucKrToUtf8Check_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M1IconvUtf8.iconvEucKrToUtf8Check_sound

/-- info: 'MuslCodeCert.Proofs.M1IconvUtf8.utf8DecodeValid_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M1IconvUtf8.utf8DecodeValid_sound

/-- info: 'MuslCodeCert.Proofs.M2Wcsnrtombs.wcsStepCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M2Wcsnrtombs.wcsStepCheck_sound

/-- info: 'MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombsLoop_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombsLoop_sound

/-- info: 'MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombs_small_rem_halts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M2Wcsnrtombs.wcsnrtombs_small_rem_halts

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.masksDisjoint_set_bit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.masksDisjoint_set_bit

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.mallocngFreeCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.mallocngFreeCheck_sound

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.mallocngSlotBoundsCheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.mallocngSlotBoundsCheck_sound

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.sizeClasses_strictly_increasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.sizeClasses_strictly_increasing

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.sizeClassFitCheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.sizeClassFitCheck_sound

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.cyclicOffsetCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.cyclicOffsetCheck_sound

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.zeroSize_non_aliasing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.zeroSize_non_aliasing

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.mmapGroupAlignCheck_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.mmapGroupAlignCheck_sound

/-- info: 'MuslCodeCert.Proofs.M3Mallocng.slotRegionInGroup_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M3Mallocng.slotRegionInGroup_sound

/-- info: 'MuslCodeCert.Proofs.M4LdsoDns.ldsoAtSecure_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M4LdsoDns.ldsoAtSecure_sound

/-- info: 'MuslCodeCert.Proofs.M4LdsoDns.dnsCompressionStepCheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M4LdsoDns.dnsCompressionStepCheck_sound

/-- info: 'MuslCodeCert.Proofs.M4LdsoDns.dnExpandRun_bounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M4LdsoDns.dnExpandRun_bounded

/-- info: 'MuslCodeCert.Proofs.M4LdsoDns.dnsParseRdataCheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M4LdsoDns.dnsParseRdataCheck_sound

/-- info: 'MuslCodeCert.Proofs.M4LdsoDns.dnsParseAllAnswersCheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.M4LdsoDns.dnsParseAllAnswersCheck_sound

/-- info: 'MuslCodeCert.Proofs.Compositional.allFourModules_musl_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.Compositional.allFourModules_musl_sound

/-- info: 'MuslCodeCert.Proofs.Compositional.adjacentAlignedGroups_disjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.Compositional.adjacentAlignedGroups_disjoint

/-- info: 'MuslCodeCert.Proofs.Compositional.groupSlots_mulFitsBound_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.Compositional.groupSlots_mulFitsBound_sound

/-- info: 'MuslCodeCert.Proofs.Compositional.batchSlotBounds_zip_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.Proofs.Compositional.batchSlotBounds_zip_sound

/-- info: 'MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Historical.B1_CVE_2025_26519_IconvEucKrOob.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Mutants.B3_Mallocng_DoubleFreeMaskCollision.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Mutants.B4_Mallocng_SlotIndexOutOfBounds.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Mutants.B5_Mallocng_SizeClassUnderalloc.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Mutants.B6_Ldso_AtSecureLdPreloadBypass.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Historical.B7_CVE_2017_15650_DnsPointerCycle.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.Mutants.B8_Utf8_OverlongEncodingAccept.buggy_not_safe

/-- info: 'MuslCodeCert.BugInjection.allEightMuslBugsDisproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms MuslCodeCert.BugInjection.allEightMuslBugsDisproved
