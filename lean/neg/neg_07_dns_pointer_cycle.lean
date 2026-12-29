import MuslCodeCert.Spec.M4LdsoDns

open MuslCodeCert.Spec.M4LdsoDns

-- Negative control 07: CVE-2017-15650 2-node DNS compression pointer cycle MUST NOT be accepted.
theorem neg_07_dns_pointer_cycle :
    dnExpandOk [0xC0, 0x02, 0xC0, 0x00] 0 64 = true := by
  decide
