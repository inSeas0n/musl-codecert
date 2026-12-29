import MuslCodeCert.Spec.M2Wcsnrtombs

open MuslCodeCert.Spec.M2Wcsnrtombs

-- Negative control 02: CVE-2020-28928 3-byte wide char 0x20AC MUST NOT fit in rem = 2.
theorem neg_02_wcsnrtombs_overflow :
    wcsStepCheck 0x20AC 2 = true := by
  decide
