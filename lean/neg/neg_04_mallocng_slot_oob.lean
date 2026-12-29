import MuslCodeCert.Spec.M3Mallocng

open MuslCodeCert.Spec.M3Mallocng

-- Negative control 04: mallocng out-of-bounds slot index (idx = 8 > lastIdx = 7) MUST NOT be accepted.
theorem neg_04_mallocng_slot_oob :
    mallocngSlotBoundsCheck 8 7 16 2 256 = true := by
  decide
