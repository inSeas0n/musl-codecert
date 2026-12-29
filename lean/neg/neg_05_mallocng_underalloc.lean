import MuslCodeCert.Spec.M3Mallocng

open MuslCodeCert.Spec.M3Mallocng

-- Negative control 05: mallocng size class 10 (cap = 188) MUST NOT satisfy request 189.
theorem neg_05_mallocng_underalloc :
    sizeClassFitCheck 189 10 = true := by
  decide
