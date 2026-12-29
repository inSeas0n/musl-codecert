import MuslCodeCert.Spec.M4LdsoDns

open MuslCodeCert.Spec.M4LdsoDns

-- Negative control 06: ldso AT_SECURE=1 MUST NOT allow LD_PRELOAD.
theorem neg_06_ldso_atsecure_bypass :
    ldsoEffPreload 0x7800 1000 0 1000 1000 1 true = true := by
  decide
