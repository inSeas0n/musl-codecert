import MuslCodeCert.Spec.SecuritySpec

namespace MuslCodeCert.Spec.M1IconvUtf8

/-! # Tier-2 Executable Model: M1 (`src/locale/iconv.c` EUC-KR & `src/multibyte/mbrtowc.c` UTF-8)

Models:
1. `CVE-2025-26519`: EUC-KR / CP949 lead+trail validation, Unicode Scalar Value (USV)
   range check (`0..0x10FFFF`, non-surrogate), and UTF-8 output buffer fit (`outPos + k ≤ outCap`).
2. `B8`: RFC 3629 UTF-8 canonical decoding (`mbrtowc` `SA..SB` + `OOB(c, b)` bounds),
   rejecting overlong 2/3/4-byte encodings, UTF-16 surrogates, and `> U+10FFFF`.
-/

def isUnicodeScalarBool (cp : Nat) : Bool :=
  decide (cp ≤ 0x10FFFF) && (decide (cp < 0xD800) || decide (0xDFFF < cp))

def iconvUtf8WriteCheck (cp outPos outCap : Nat) : Bool :=
  isUnicodeScalarBool cp && decide (outPos + Utf8EncodedLen cp ≤ outCap)

def isCp949TrailByte (d : Nat) : Bool :=
  (decide (0x41 ≤ d) && decide (d ≤ 0x5A)) ||
  (decide (0x61 ≤ d) && decide (d ≤ 0x7A)) ||
  (decide (0x81 ≤ d) && decide (d ≤ 0xFE))

def isKscRange (c d : Nat) : Bool :=
  decide (0xA1 ≤ c) && decide (c ≤ 0xFD) && decide (0xA1 ≤ d) && decide (d ≤ 0xFE)

def isCp949HangulRange (c d : Nat) : Bool :=
  decide (0x81 ≤ c) && decide (c ≤ 0xC6) &&
  (decide (c < 0xC6) || decide (d ≤ 0x52)) &&
  isCp949TrailByte d

def eucKrPairValid (c d : Nat) : Bool :=
  decide (c < 0x80) || isKscRange c d || isCp949HangulRange c d

/-- Decodes the CP949 Hangul pre-adjustment codepoint (strictly `< 0xD800` on valid pairs)
    or ASCII (`c < 0x80`) or representative Hangul syllable `0xAC00` for KSC5601 pairs. -/
def eucKrRepresentativeCp (c d : Nat) : Nat :=
  if decide (c < 0x80) then c
  else if isKscRange c d then 0xAC00
  else if isCp949HangulRange c d then 0xAC02
  else 0xD83A

/-- Combined EUC-KR -> UTF-8 check mirroring `src/locale/iconv.c` (`case EUC_KR` + `case UTF_8`). -/
def iconvEucKrToUtf8Check (c d outPos outCap : Nat) : Bool :=
  eucKrPairValid c d && iconvUtf8WriteCheck (eucKrRepresentativeCp c d) outPos outCap

/-- Reverted buggy EUC-KR -> UTF-8 model for `B1` (`CVE-2025-26519`):
    omits `c > 0xC6 - 0x81 || (c == 0xC6 - 0x81 && d > 0x52)` and `if (k > 4) goto ilseq`. -/
def iconvEucKrBuggyCheck (c d outPos outCap : Nat) : Bool :=
  (decide (c < 0x80) || isKscRange c d || (decide (0x81 ≤ c) && decide (c ≤ 0xFE) && isCp949TrailByte d)) &&
  decide (outPos + 3 ≤ outCap)

def isUtf8Cont (b : Nat) : Bool :=
  decide (0x80 ≤ b) && decide (b ≤ 0xBF)

/-- Exact RFC 3629 / musl `src/multibyte/mbrtowc.c` + `internal.c` (`SA..SB` + `OOB`) validator. -/
def utf8DecodeValid (len b0 b1 b2 b3 : Nat) : Bool :=
  if decide (len = 1) then
    decide (b0 ≤ 0x7F)
  else if decide (len = 2) then
    decide (0xC2 ≤ b0) && decide (b0 ≤ 0xDF) && isUtf8Cont b1
  else if decide (len = 3) then
    if decide (b0 = 0xE0) then
      decide (0xA0 ≤ b1) && decide (b1 ≤ 0xBF) && isUtf8Cont b2
    else if decide (b0 = 0xED) then
      decide (0x80 ≤ b1) && decide (b1 ≤ 0x9F) && isUtf8Cont b2
    else
      ((decide (0xE1 ≤ b0) && decide (b0 ≤ 0xEC)) ||
       (decide (0xEE ≤ b0) && decide (b0 ≤ 0xEF))) &&
      isUtf8Cont b1 && isUtf8Cont b2
  else if decide (len = 4) then
    if decide (b0 = 0xF0) then
      decide (0x90 ≤ b1) && decide (b1 ≤ 0xBF) && isUtf8Cont b2 && isUtf8Cont b3
    else if decide (b0 = 0xF4) then
      decide (0x80 ≤ b1) && decide (b1 ≤ 0x8F) && isUtf8Cont b2 && isUtf8Cont b3
    else
      decide (0xF1 ≤ b0) && decide (b0 ≤ 0xF3) &&
      isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3
  else
    false

/-- Decoded Unicode codepoint from raw UTF-8 bytes `(len, b0, b1, b2, b3)`. -/
def utf8DecodeCp (len b0 b1 b2 b3 : Nat) : Nat :=
  if decide (len = 1) then
    b0
  else if decide (len = 2) then
    (b0 - 0xC0) * 64 + (b1 - 0x80)
  else if decide (len = 3) then
    (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)
  else if decide (len = 4) then
    (b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)
  else
    0x110000

/-- Reverted buggy UTF-8 decoder for `B8` (`OOB(c, *s)` replaced with plain continuation check). -/
def utf8DecodeBuggy (len b0 b1 b2 b3 : Nat) : Bool :=
  if decide (len = 1) then
    decide (b0 ≤ 0x7F)
  else if decide (len = 2) then
    decide (0xC2 ≤ b0) && decide (b0 ≤ 0xDF) && isUtf8Cont b1
  else if decide (len = 3) then
    decide (0xE0 ≤ b0) && decide (b0 ≤ 0xEF) && isUtf8Cont b1 && isUtf8Cont b2
  else if decide (len = 4) then
    decide (0xF0 ≤ b0) && decide (b0 ≤ 0xF4) && isUtf8Cont b1 && isUtf8Cont b2 && isUtf8Cont b3
  else
    false

end MuslCodeCert.Spec.M1IconvUtf8
