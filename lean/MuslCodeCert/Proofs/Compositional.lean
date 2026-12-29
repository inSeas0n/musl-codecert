import MuslCodeCert.Proofs.M1IconvUtf8
import MuslCodeCert.Proofs.M2Wcsnrtombs
import MuslCodeCert.Proofs.M3Mallocng
import MuslCodeCert.Proofs.M4LdsoDns

namespace MuslCodeCert.Proofs.Compositional

open ConstellationCore.CertComb
open ConstellationCore.MemLayout
open ConstellationCore.ByteSec
open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8
open MuslCodeCert.Spec.M2Wcsnrtombs
open MuslCodeCert.Spec.M3Mallocng
open MuslCodeCert.Spec.M4LdsoDns
open MuslCodeCert.Proofs.M1IconvUtf8
open MuslCodeCert.Proofs.M2Wcsnrtombs
open MuslCodeCert.Proofs.M3Mallocng
open MuslCodeCert.Proofs.M4LdsoDns

/-! # Compositional Crown Theorems (`MuslCodeCert`)

Strictly theorem-only module (`0` definitions, `0` `BugInjection` imports) for Palomar Kernel #6.
Composes M1-M4 universal soundness theorems alongside `ConstellationCore.MemLayout` and
`ConstellationCore.CertComb.checkAllZip`.
-/

theorem allFourModules_musl_sound
    (cp outPos outCap c d len b0 b1 b2 b3 : Nat)
    (dstPos dstLim rem wc : Nat)
    (avail freed idx lastIdx off scUnits mapUnits req sc rawOff stride : Nat)
    (aux0Mask uid euid gid egid atSecure : Nat) (reqPreload reqLibpath : Bool)
    (pktLen ptr nextPtr steps : Nat) (pkt : List Nat) (src space rlen pos rdataLen : Nat) :
    IconvUtf8WriteSafe cp outPos outCap (iconvUtf8WriteCheck cp outPos outCap) ∧
    IconvEucKrBoundsSafe c d (eucKrPairValid c d) ∧
    Utf8CanonicalSafe len (utf8DecodeCp len b0 b1 b2 b3) (utf8DecodeValid len b0 b1 b2 b3) ∧
    WcsnrtombsStepSafe dstPos dstLim rem (wcsStepWritten wc)
      (wcsStepRemAfter wc rem) (wcsStepPosAfter dstPos wc) (wcsStepCheck wc rem) ∧
    MallocngFreeSafe avail freed idx lastIdx (mallocngFreeCheck avail freed idx lastIdx) ∧
    MallocngSlotBoundsSafe idx lastIdx off scUnits mapUnits
      (mallocngSlotBoundsCheck idx lastIdx off scUnits mapUnits) ∧
    MallocngSizeClassSafe req (sizeClassCap sc) (sizeClassFitCheck req sc) ∧
    MallocngCyclicOffsetSafe
      (cyclicOffsetFold rawOff ((stride - ibBytes - req) / unitBytes))
      ((stride - ibBytes - req) / unitBytes) stride req
      (cyclicOffsetCheck rawOff stride req) ∧
    LdsoAtSecureSafe aux0Mask uid euid gid egid atSecure
      (ldsoEffPreload aux0Mask uid euid gid egid atSecure reqPreload)
      (ldsoEffLibpath aux0Mask uid euid gid egid atSecure reqLibpath) ∧
    DnsCompressionStepSafe pktLen ptr nextPtr steps (steps + 1)
      (dnsCompressionStepCheck pktLen ptr nextPtr steps) ∧
    DnsExpandBoundedSafe pkt.length (dnExpandSteps pkt src space) (dnExpandOk pkt src space) ∧
    DnsParseRdataSafe rlen pos rdataLen (dnsParseRdataCheck rlen pos rdataLen) :=
  ⟨iconvUtf8WriteCheck_sound cp outPos outCap,
   eucKrPairValid_sound c d,
   utf8DecodeValid_sound len b0 b1 b2 b3,
   wcsStepCheck_sound dstPos dstLim rem wc,
   mallocngFreeCheck_sound avail freed idx lastIdx,
   mallocngSlotBoundsCheck_sound idx lastIdx off scUnits mapUnits,
   sizeClassFitCheck_sound req sc,
   cyclicOffsetCheck_sound rawOff stride req,
   ldsoAtSecure_sound aux0Mask uid euid gid egid atSecure reqPreload reqLibpath,
   dnsCompressionStepCheck_sound pktLen ptr nextPtr steps,
   dnExpandRun_bounded pkt src space,
   dnsParseRdataCheck_sound rlen pos rdataLen⟩

theorem adjacentAlignedGroups_disjoint (base len1 : Nat) :
    spansDisjoint base len1 (base + alignPad len1 4096) :=
  adjacent_aligned_spans_disjoint base len1 4096 (by decide)

theorem groupSlots_mulFitsBound_sound (cnt stride cap : Nat)
    (hcur : cnt ≤ cap) (h : mulFitsBound cnt stride cap = true) :
    cnt * stride ≤ cap :=
  mulFitsBound_sound hcur h

theorem batchSlotBounds_zip_sound (groupCap : Nat) (offs lens : List Nat)
    (h : checkAllZip (fun o l => sliceInBounds o l groupCap) offs lens = true) :
    offs.length = lens.length ∧
    ∀ i (h1 : i < offs.length) (h2 : i < lens.length),
      noOverflowWindow (offs[i]'h1) (lens[i]'h2) groupCap := by
  have hZip := checkAllZip_sound (fun o l => sliceInBounds o l groupCap) offs lens h
  refine ⟨hZip.1, ?_⟩
  intro i h1 h2
  exact sliceInBounds_sound _ _ _ (hZip.2 i h1 h2)

end MuslCodeCert.Proofs.Compositional
