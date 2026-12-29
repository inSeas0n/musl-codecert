import MuslCodeCert.Spec.M1IconvUtf8

open MuslCodeCert.Spec.M1IconvUtf8

-- Negative control 01: CVE-2025-26519 EUC-KR out-of-range lead (0xC8, 0x41) MUST NOT be accepted.
theorem neg_01_iconv_euckr_surrogate :
    iconvEucKrToUtf8Check 0xC8 0x41 0 4 = true := by
  decide
