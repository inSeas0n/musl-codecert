import MuslCodeCert.Spec.M3Mallocng

open MuslCodeCert.Spec.M3Mallocng

-- Negative control 03: mallocng double-free (bit 2 already in freed_mask = 4) MUST NOT be accepted.
theorem neg_03_mallocng_double_free :
    mallocngFreeCheck 0 4 2 7 = true := by
  decide
