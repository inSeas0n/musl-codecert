import MuslCodeCert.Spec.M1IconvUtf8
import MuslCodeCert.Spec.M2Wcsnrtombs
import MuslCodeCert.Spec.M3Mallocng
import MuslCodeCert.Spec.M4LdsoDns

namespace MuslCodeCert.Spec.VectorSchema

open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden
open MuslCodeCert.Spec.M1IconvUtf8
open MuslCodeCert.Spec.M2Wcsnrtombs
open MuslCodeCert.Spec.M3Mallocng
open MuslCodeCert.Spec.M4LdsoDns

/-! # Tier-2 Golden Vector Schema (`160` Unique Vectors Across `B1`-`B8`)

8 bugs × 20 vectors (`10` accept + `10` reject each) = `160` total (`80` accept, `80` reject).
Every `expected` bit is computed directly by the Tier-2 Lean model (zero hardcoded booleans).
Uses `ConstellationCore.WireJson` (`jStr`, `jNat`, `jBool`, `GoldenVector`).
-/

private def jNatListInner : List Nat → String
  | [] => ""
  | [x] => toString x
  | x :: y :: rest => toString x ++ ", " ++ jNatListInner (y :: rest)

private def jNatList (xs : List Nat) : String :=
  "[" ++ jNatListInner xs ++ "]"

private def mkB1 (vid : String) (c d outCap : Nat) : GoldenVector :=
  let exp := iconvEucKrToUtf8Check c d 0 outCap
  let params :=
    "{\"c\": " ++ toString c ++ ", \"d\": " ++ toString d ++ ", \"out_cap\": " ++ toString outCap ++ "}"
  { id := vid, label := "B1_CVE_2025_26519", expected := exp, payload := params }

private def mkB2 (vid : String) (wc rem : Nat) : GoldenVector :=
  let exp := wcsStepCheck wc rem
  let params := "{\"wc\": " ++ toString wc ++ ", \"rem\": " ++ toString rem ++ "}"
  { id := vid, label := "B2_CVE_2020_28928", expected := exp, payload := params }

private def mkB3 (vid : String) (avail freed idx lastIdx : Nat) : GoldenVector :=
  let exp := mallocngFreeCheck avail freed idx lastIdx
  let params :=
    "{\"avail\": " ++ toString avail ++ ", \"freed\": " ++ toString freed ++
    ", \"idx\": " ++ toString idx ++ ", \"last_idx\": " ++ toString lastIdx ++ "}"
  { id := vid, label := "B3_Mallocng_DoubleFree", expected := exp, payload := params }

private def mkB4 (vid : String) (idx lastIdx off scUnits mapUnits : Nat) : GoldenVector :=
  let exp := mallocngSlotBoundsCheck idx lastIdx off scUnits mapUnits
  let params :=
    "{\"idx\": " ++ toString idx ++ ", \"last_idx\": " ++ toString lastIdx ++
    ", \"off\": " ++ toString off ++ ", \"sc_units\": " ++ toString scUnits ++
    ", \"map_units\": " ++ toString mapUnits ++ "}"
  { id := vid, label := "B4_Mallocng_SlotBounds", expected := exp, payload := params }

private def mkB5 (vid : String) (req sc : Nat) : GoldenVector :=
  let exp := sizeClassFitCheck req sc
  let params := "{\"req\": " ++ toString req ++ ", \"sc\": " ++ toString sc ++ "}"
  { id := vid, label := "B5_Mallocng_SizeClass", expected := exp, payload := params }

private def mkB6 (vid : String) (aux0Mask uid euid gid egid atSecure : Nat)
    (reqPreload reqLibpath : Bool) : GoldenVector :=
  let exp := ldsoEnvAllowed aux0Mask uid euid gid egid atSecure reqPreload reqLibpath
  let params :=
    "{\"aux0_mask\": " ++ toString aux0Mask ++
    ", \"uid\": " ++ toString uid ++ ", \"euid\": " ++ toString euid ++
    ", \"gid\": " ++ toString gid ++ ", \"egid\": " ++ toString egid ++
    ", \"at_secure\": " ++ toString atSecure ++
    ", \"req_preload\": " ++ (if reqPreload then "true" else "false") ++
    ", \"req_libpath\": " ++ (if reqLibpath then "true" else "false") ++ "}"
  { id := vid, label := "B6_Ldso_AtSecure", expected := exp, payload := params }

private def mkB7 (vid : String) (pkt : List Nat) (src space : Nat) : GoldenVector :=
  let exp := dnExpandOk pkt src space
  let params :=
    "{\"pkt\": " ++ jNatList pkt ++ ", \"src\": " ++ toString src ++
    ", \"space\": " ++ toString space ++ "}"
  { id := vid, label := "B7_CVE_2017_15650_Dns", expected := exp, payload := params }

private def mkB8 (vid : String) (len b0 b1 b2 b3 : Nat) : GoldenVector :=
  let exp := utf8DecodeValid len b0 b1 b2 b3
  let params :=
    "{\"len\": " ++ toString len ++ ", \"b0\": " ++ toString b0 ++
    ", \"b1\": " ++ toString b1 ++ ", \"b2\": " ++ toString b2 ++
    ", \"b3\": " ++ toString b3 ++ "}"
  { id := vid, label := "B8_Utf8_Canonical", expected := exp, payload := params }

def b1Vectors : List GoldenVector := [
  mkB1 "B1-01" 0x41 0x00 1,
  mkB1 "B1-02" 0x7F 0x00 4,
  mkB1 "B1-03" 0x30 0x00 2,
  mkB1 "B1-04" 0x81 0x41 3,
  mkB1 "B1-05" 0x81 0x61 4,
  mkB1 "B1-06" 0x81 0x81 4,
  mkB1 "B1-07" 0xA0 0x41 4,
  mkB1 "B1-08" 0xC6 0x52 3,
  mkB1 "B1-09" 0xB0 0xA1 3,
  mkB1 "B1-10" 0xC8 0xA1 4,
  mkB1 "B1-11" 0xC8 0x41 4,
  mkB1 "B1-12" 0xC6 0x53 4,
  mkB1 "B1-13" 0xC7 0x41 4,
  mkB1 "B1-14" 0xC9 0x41 4,
  mkB1 "B1-15" 0xFE 0x41 4,
  mkB1 "B1-16" 0x80 0x41 4,
  mkB1 "B1-17" 0x81 0x40 4,
  mkB1 "B1-18" 0x81 0x7B 4,
  mkB1 "B1-19" 0xFF 0xA1 4,
  mkB1 "B1-20" 0x81 0x41 2
]

def b2Vectors : List GoldenVector := [
  mkB2 "B2-01" 0x0000 1,
  mkB2 "B2-02" 0x0041 1,
  mkB2 "B2-03" 0x007F 2,
  mkB2 "B2-04" 0x0080 2,
  mkB2 "B2-05" 0x00E9 3,
  mkB2 "B2-06" 0x07FF 2,
  mkB2 "B2-07" 0x0800 3,
  mkB2 "B2-08" 0x20AC 3,
  mkB2 "B2-09" 0x10000 4,
  mkB2 "B2-10" 0x10FFFF 8,
  mkB2 "B2-11" 0x20AC 2,
  mkB2 "B2-12" 0x1F600 3,
  mkB2 "B2-13" 0x1F600 2,
  mkB2 "B2-14" 0x1F600 1,
  mkB2 "B2-15" 0x00E9 1,
  mkB2 "B2-16" 0x0041 0,
  mkB2 "B2-17" 0xD800 4,
  mkB2 "B2-18" 0xDFFF 4,
  mkB2 "B2-19" 0x110000 4,
  mkB2 "B2-20" 0xFFFF 2
]

def b3Vectors : List GoldenVector := [
  mkB3 "B3-01" 0 0 0 0,
  mkB3 "B3-02" 0 0 2 7,
  mkB3 "B3-03" 1 2 2 7,
  mkB3 "B3-04" 1 2 3 15,
  mkB3 "B3-05" 5 10 4 15,
  mkB3 "B3-06" 16 32 0 31,
  mkB3 "B3-07" 0 0x7FFFFFFF 31 31,
  mkB3 "B3-08" 0xF0 0x0F 8 14,
  mkB3 "B3-09" 0xAA00 0x5500 1 20,
  mkB3 "B3-10" 0x10000 0x20000 18 29,
  mkB3 "B3-11" 0 4 2 7,
  mkB3 "B3-12" 0 1 0 0,
  mkB3 "B3-13" 1 0 0 7,
  mkB3 "B3-14" 4 0 2 7,
  mkB3 "B3-15" 0 8 3 7,
  mkB3 "B3-16" 0 0x80000000 31 31,
  mkB3 "B3-17" 0x10 0x20 4 15,
  mkB3 "B3-18" 0x10 0x20 5 15,
  mkB3 "B3-19" 0 0 8 7,
  mkB3 "B3-20" 0xFF 0xFF00 12 15
]

def b4Vectors : List GoldenVector := [
  mkB4 "B4-01" 0 7 0 2 256,
  mkB4 "B4-02" 0 7 1 2 256,
  mkB4 "B4-03" 3 7 6 2 256,
  mkB4 "B4-04" 3 7 7 2 256,
  mkB4 "B4-05" 7 7 14 2 256,
  mkB4 "B4-06" 0 15 0 1 256,
  mkB4 "B4-07" 15 15 15 1 256,
  mkB4 "B4-08" 4 9 18 4 256,
  mkB4 "B4-09" 5 9 25 5 256,
  mkB4 "B4-10" 10 19 105 10 256,
  mkB4 "B4-11" 8 7 16 2 256,
  mkB4 "B4-12" 16 15 16 1 256,
  mkB4 "B4-13" 31 7 62 2 256,
  mkB4 "B4-14" 3 7 5 2 256,
  mkB4 "B4-15" 3 7 8 2 256,
  mkB4 "B4-16" 0 7 2 2 256,
  mkB4 "B4-17" 4 9 15 4 256,
  mkB4 "B4-18" 4 9 20 4 256,
  mkB4 "B4-19" 25 29 256 10 256,
  mkB4 "B4-20" 10 9 100 10 256
]

def b5Vectors : List GoldenVector := [
  mkB5 "B5-01" 0 0,
  mkB5 "B5-02" 12 0,
  mkB5 "B5-03" 13 1,
  mkB5 "B5-04" 140 8,
  mkB5 "B5-05" 156 9,
  mkB5 "B5-06" 157 10,
  mkB5 "B5-07" 189 11,
  mkB5 "B5-08" 237 12,
  mkB5 "B5-09" 1000 19,
  mkB5 "B5-10" 131051 47,
  mkB5 "B5-11" 189 10,
  mkB5 "B5-12" 13 0,
  mkB5 "B5-13" 29 1,
  mkB5 "B5-14" 157 9,
  mkB5 "B5-15" 237 11,
  mkB5 "B5-16" 317 13,
  mkB5 "B5-17" 493 15,
  mkB5 "B5-18" 1005 19,
  mkB5 "B5-19" 8189 31,
  mkB5 "B5-20" 131053 47
]

def b6Vectors : List GoldenVector := [
  mkB6 "B6-01" 0x7800 1000 1000 1000 1000 0 true true,
  mkB6 "B6-02" 0x7800 1000 1000 1000 1000 0 true false,
  mkB6 "B6-03" 0x7800 1000 1000 1000 1000 0 false true,
  mkB6 "B6-04" 0x7800 0 0 0 0 0 true true,
  mkB6 "B6-05" 0x7800 500 500 500 500 0 true false,
  mkB6 "B6-06" 0x7800 500 500 500 500 0 false true,
  mkB6 "B6-07" 0x7800 65534 65534 65534 65534 0 true true,
  mkB6 "B6-08" 0x7800 1001 1001 100 100 0 true false,
  mkB6 "B6-09" 0x7800 2000 2000 2000 2000 0 false true,
  mkB6 "B6-10" 0x7800 42 42 42 42 0 true true,
  mkB6 "B6-11" 0x7800 1000 0 1000 1000 1 true true,
  mkB6 "B6-12" 0x7800 1000 1000 1000 1000 1 true false,
  mkB6 "B6-13" 0x7800 1000 1000 1000 1000 1 false true,
  mkB6 "B6-14" 0x7800 1000 0 1000 1000 0 true true,
  mkB6 "B6-15" 0x7800 1000 1000 1000 0 0 true true,
  mkB6 "B6-16" 0x7000 1000 1000 1000 1000 0 true true,
  mkB6 "B6-17" 0x0000 1000 1000 1000 1000 0 true false,
  mkB6 "B6-18" 0x7800 0 1000 0 0 0 true true,
  mkB6 "B6-19" 0x7800 1000 1000 100 200 0 false true,
  mkB6 "B6-20" 0x7800 1000 1000 1000 1000 0 false false
]

def b7Vectors : List GoldenVector := [
  mkB7 "B7-01" [0] 0 16,
  mkB7 "B7-02" [3, 119, 119, 119, 0] 0 16,
  mkB7 "B7-03" [3, 119, 119, 119, 3, 99, 111, 109, 0] 0 16,
  mkB7 "B7-04" [3, 99, 111, 109, 0, 3, 119, 119, 119, 0xC0, 0x00] 5 32,
  mkB7 "B7-05" [1, 97, 0, 0xC0, 0x00] 3 16,
  mkB7 "B7-06" [2, 100, 101, 0, 1, 98, 0xC0, 0x00, 1, 97, 0xC0, 0x04] 8 32,
  mkB7 "B7-07" [4, 109, 117, 115, 108, 3, 111, 114, 103, 0] 0 9,
  mkB7 "B7-08" [1, 120, 0, 0xC0, 0x00, 0xC0, 0x03] 5 16,
  mkB7 "B7-09" [1, 97, 1, 98, 1, 99, 0] 0 6,
  mkB7 "B7-10" [2, 105, 111, 0, 4, 109, 117, 115, 108, 0xC0, 0x00] 4 254,
  mkB7 "B7-11" [0xC0, 0x02, 0xC0, 0x00] 0 64,
  mkB7 "B7-12" [0xC0, 0x00] 0 64,
  mkB7 "B7-13" [0xC0, 0x02, 0xC0, 0x04, 0xC0, 0x00] 0 64,
  mkB7 "B7-14" [1, 97, 0xC0, 0x00] 0 64,
  mkB7 "B7-15" [0xC0, 0x10] 0 64,
  mkB7 "B7-16" [0xC0] 0 64,
  mkB7 "B7-17" [5, 97, 98, 0] 0 64,
  mkB7 "B7-18" [3, 119, 119, 119, 0] 0 3,
  mkB7 "B7-19" [3, 119, 119, 119, 0] 0 0,
  mkB7 "B7-20" [0xC0, 0x04, 0, 0, 0xC0, 0x00] 0 64
]

def b8Vectors : List GoldenVector := [
  mkB8 "B8-01" 1 0x00 0 0 0,
  mkB8 "B8-02" 1 0x2F 0 0 0,
  mkB8 "B8-03" 1 0x7F 0 0 0,
  mkB8 "B8-04" 2 0xC2 0x80 0 0,
  mkB8 "B8-05" 2 0xDF 0xBF 0 0,
  mkB8 "B8-06" 3 0xE0 0xA0 0x80 0,
  mkB8 "B8-07" 3 0xE2 0x82 0xAC 0,
  mkB8 "B8-08" 3 0xED 0x9F 0xBF 0,
  mkB8 "B8-09" 3 0xEE 0x80 0x80 0,
  mkB8 "B8-10" 4 0xF4 0x8F 0xBF 0xBF,
  mkB8 "B8-11" 3 0xE0 0x80 0xAF 0,
  mkB8 "B8-12" 2 0xC0 0xAF 0 0,
  mkB8 "B8-13" 2 0xC1 0xBF 0 0,
  mkB8 "B8-14" 3 0xE0 0x9F 0xBF 0,
  mkB8 "B8-15" 3 0xED 0xA0 0x80 0,
  mkB8 "B8-16" 3 0xED 0xBF 0xBF 0,
  mkB8 "B8-17" 4 0xF0 0x80 0x80 0xAF,
  mkB8 "B8-18" 4 0xF0 0x8F 0xBF 0xBF,
  mkB8 "B8-19" 4 0xF4 0x90 0x80 0x80,
  mkB8 "B8-20" 4 0xF5 0x80 0x80 0x80
]

def allGoldenVectors : List GoldenVector :=
  b1Vectors ++ b2Vectors ++ b3Vectors ++ b4Vectors ++
  b5Vectors ++ b6Vectors ++ b7Vectors ++ b8Vectors

def countExpectedTrue : List GoldenVector → Nat
  | [] => 0
  | v :: rest => (if v.expected then 1 else 0) + countExpectedTrue rest

def countExpectedFalse : List GoldenVector → Nat
  | [] => 0
  | v :: rest => (if v.expected then 0 else 1) + countExpectedFalse rest

def renderMuslGoldenDocument : String :=
  let rowsJson := renderGoldenArray allGoldenVectors
  let total := allGoldenVectorsCount allGoldenVectors
  let ones := countExpectedTrue allGoldenVectors
  let zeros := countExpectedFalse allGoldenVectors
  "{\n" ++
  "  \"schema_version\": " ++ jStr "musl-codecert-golden-vectors-v1" ++ ",\n" ++
  "  \"upstream_target\": " ++ jStr "musl v1.2.6" ++ ",\n" ++
  "  \"upstream_commit\": " ++ jStr "9fa28ece75d8a2191de7c5bb53bed224c5947417" ++ ",\n" ++
  "  \"total_vectors\": " ++ toString total ++ ",\n" ++
  "  \"expected_ones\": " ++ toString ones ++ ",\n" ++
  "  \"expected_zeros\": " ++ toString zeros ++ ",\n" ++
  "  \"vectors\": " ++ rowsJson ++ "\n" ++
  "}\n"

end MuslCodeCert.Spec.VectorSchema
