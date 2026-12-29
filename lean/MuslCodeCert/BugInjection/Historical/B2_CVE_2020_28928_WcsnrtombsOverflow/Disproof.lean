import MuslCodeCert.Spec.M2Wcsnrtombs
import MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.Witness
import MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow.NonVacuity

namespace MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M2Wcsnrtombs

theorem buggy_not_safe :
    ¬WcsnrtombsStepSafe witnessDstPos witnessDstLim witnessRem
      (wcsStepWritten witnessWc) (wcsStepRemAfter witnessWc witnessRem)
      (wcsStepPosAfter witnessDstPos witnessWc)
      (wcsStepBuggyCheck witnessWc witnessRem) := by
  intro hSafe
  have hRes := hSafe (by decide) buggy_accepts_witness_wc
  exact Nat.not_le_of_gt (by decide : witnessRem < wcsStepWritten witnessWc) hRes.1

end MuslCodeCert.BugInjection.Historical.B2_CVE_2020_28928_WcsnrtombsOverflow
