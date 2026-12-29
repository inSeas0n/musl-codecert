import MuslCodeCert.Spec.M1IconvUtf8

open MuslCodeCert.Spec.M1IconvUtf8

-- Negative control 08: 3-byte UTF-8 overlong '/' (E0 80 AF) MUST NOT be accepted.
theorem neg_08_utf8_overlong_accept :
    utf8DecodeValid 3 0xE0 0x80 0xAF 0 = true := by
  decide
