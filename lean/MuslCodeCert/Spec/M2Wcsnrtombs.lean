import MuslCodeCert.Spec.SecuritySpec
import MuslCodeCert.Spec.M1IconvUtf8

namespace MuslCodeCert.Spec.M2Wcsnrtombs

open MuslCodeCert.Spec
open MuslCodeCert.Spec.M1IconvUtf8

/-! # Tier-2 Executable Model: M2 (`src/multibyte/wcsnrtombs.c`, `CVE-2020-28928`)

Models the exact `wcsnrtombs` per-character remaining capacity guard (`if (n < MB_LEN_MAX) { if (l > n) break; }`)
and multi-character loop over a `List Nat` wide-character stream.
-/

def mbLenMax : Nat := 4

/-- Per-character `wcsnrtombs` capacity check: valid USV and encoded length `l ≤ rem`. -/
def wcsStepCheck (wc rem : Nat) : Bool :=
  isUnicodeScalarBool wc && decide (Utf8EncodedLen wc ≤ rem)

def wcsStepWritten (wc : Nat) : Nat :=
  Utf8EncodedLen wc

def wcsStepRemAfter (wc rem : Nat) : Nat :=
  rem - wcsStepWritten wc

def wcsStepPosAfter (dstPos wc : Nat) : Nat :=
  dstPos + wcsStepWritten wc

/-- Executable `wcsnrtombs` loop returning `(totalWritten, remAfter, ok)` over `ws` with
    remaining destination buffer capacity `rem`. Stops cleanly on `wc = 0` (NUL) or `l > rem`,
    and rejects invalid wide characters (`!isUnicodeScalarBool wc`) with `ok = false`. -/
def wcsnrtombsLoop : List Nat → Nat → Nat → Nat × Nat × Bool
  | [], written, rem => (written, rem, true)
  | wc :: rest, written, rem =>
    if !isUnicodeScalarBool wc then
      (written, rem, false)
    else
      let l := Utf8EncodedLen wc
      if decide (l ≤ rem) then
        if decide (wc = 0) then
          -- NUL terminator is written to dst (consuming 1 byte), not counted in return value `cnt`,
          -- but total bytes written to dst is `written + 1` and `rem` drops by 1.
          (written + 1, rem - 1, true)
        else
          wcsnrtombsLoop rest (written + l) (rem - l)
      else
        (written, rem, true)

/-- Exact `wcsnrtombs` POSIX return count (`cnt`, excluding NUL terminator) for differential parity
    with live musl `wcsnrtombs`, returning `none` on `EILSEQ` (`(size_t)-1`). -/
def wcsnrtombsCountAux : List Nat → Nat → Nat → Option Nat
  | [], cnt, _ => some cnt
  | wc :: rest, cnt, rem =>
    if !isUnicodeScalarBool wc then
      none
    else
      let l := Utf8EncodedLen wc
      if decide (l ≤ rem) then
        if decide (wc = 0) then
          some cnt
        else
          wcsnrtombsCountAux rest (cnt + l) (rem - l)
      else
        some cnt

def wcsnrtombsCount (ws : List Nat) (rem : Nat) : Option Nat :=
  wcsnrtombsCountAux ws 0 rem

/-- True iff every wide character in `ws` up to `rem` (including NUL) fits without `EILSEQ`
    and writes strictly within `rem` bytes (accept predicate for `B2` parity vectors). -/
def wcsnrtombsFitsAll : List Nat → Nat → Bool
  | [], _ => true
  | wc :: rest, rem =>
    if !isUnicodeScalarBool wc then
      false
    else
      let l := Utf8EncodedLen wc
      if decide (l ≤ rem) then
        if decide (wc = 0) then true
        else wcsnrtombsFitsAll rest (rem - l)
      else
        false

/-- Reverted buggy step for `B2` (`CVE-2020-28928`): omits `if (l > n) break;` when `n < MB_LEN_MAX`,
    allowing `l > rem` to proceed into `memcpy(dst, tmp, l)` and underflowing `n -= l`. -/
def wcsStepBuggyCheck (wc rem : Nat) : Bool :=
  isUnicodeScalarBool wc && (decide (rem < mbLenMax) || decide (Utf8EncodedLen wc ≤ rem))

end MuslCodeCert.Spec.M2Wcsnrtombs
