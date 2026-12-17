module

public import Millipede.Lib.Sys
public import Millipede.Lib.Crypto.Sha256
public import Millipede.Lib.Crypto.Sha512
meta import Millipede.Lib.Crypto.Sha256
meta import Millipede.Lib.Crypto.Sha512

/-!
# Tests of constant-time SHA-256, HMAC-SHA256, and SHA-512

This module tests `Millipede.Lib.Crypto.Sha256` and `Millipede.Lib.Crypto.Sha512`:
- NIST FIPS 180-4 SHA-256 test vectors (`""`, `"abc"`, 56-byte, 112-byte, and 1,000,000 `'a'`);
- NIST FIPS 180-4 SHA-512 test vectors (`""`, `"abc"`, 56-byte, 112-byte, and 1,000,000 `'a'`);
- RFC 4231 HMAC-SHA256 test cases 1–7 (including >64-byte keys and 128-bit truncation in TC5);
- Native compiled `#guard` checks on `sha256Spec`, `hmacSha256Spec`, and `sha512Spec`
  (precompiled via `MillipedeTests` + `libMillipedeLib.so`), including 1,000,000 `'a'` inputs;
- Separate-module Millipede functions under `set_option mp.constantTime true`, proved against
  their contracts, compiled by `mp unit`, and packaged into `mp program cryptoSha2SelfTest`;
- Constant-time leak refusals via `#guard_msgs` and axiom cleanliness via `#print axioms`.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.CryptoSha2

open Millipede Millipede.Lib.Crypto

@[expose] public def hexVal (c : Char) : Nat :=
  if '0' ≤ c ∧ c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c ∧ c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

@[expose] public def hexBytesAux : List Char → List Nat
  | c1 :: c2 :: rest => (16 * hexVal c1 + hexVal c2) :: hexBytesAux rest
  | _ => []

@[expose] public def hexBytes (s : String) : List Nat :=
  hexBytesAux s.toList

@[expose] public def asciiBytes (s : String) : List Nat :=
  s.toList.map Char.toNat

/-! ## NIST FIPS 180-4 SHA-256 test vectors -/

@[expose] public def msg56 : String :=
  "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"

@[expose] public def msg112 : String :=
  "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"

@[expose] public def sha256DigEmpty : String :=
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

@[expose] public def sha256DigAbc : String :=
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

@[expose] public def sha256Dig56 : String :=
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

@[expose] public def sha256Dig112 : String :=
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"

@[expose] public def sha256DigMillionA : String :=
  "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"

example : Sha256.sha256Spec [] = hexBytes sha256DigEmpty := by decide +kernel
example : Sha256.sha256Spec (asciiBytes "abc") = hexBytes sha256DigAbc := by decide +kernel
example : Sha256.sha256Spec (asciiBytes msg56) = hexBytes sha256Dig56 := by decide +kernel
example : Sha256.sha256Spec (asciiBytes msg112) = hexBytes sha256Dig112 := by decide +kernel

#guard Sha256.sha256Spec (List.replicate 1000000 0x61) == hexBytes sha256DigMillionA
#guard [0, 1, 55, 56, 57, 63, 64, 65, 119, 120, 128, 129].all fun n =>
  let d := Sha256.sha256Spec (List.range n |>.map (· % 256))
  d.length == 32 && d.all (· < 256)
#guard Sha256.sha256Spec [0] != Sha256.sha256Spec [1]

/-! ## NIST FIPS 180-4 SHA-512 test vectors -/

@[expose] public def sha512DigEmpty : String :=
  "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce" ++
  "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"

@[expose] public def sha512DigAbc : String :=
  "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a" ++
  "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"

@[expose] public def sha512Dig56 : String :=
  "204a8fc6dda82f0a0ced7beb8e08a41657c16ef468b228a8279be331a703c335" ++
  "96fd15c13b1b07f9aa1d3bea57789ca031ad85c7a71dd70354ec631238ca3445"

@[expose] public def sha512Dig112 : String :=
  "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018" ++
  "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"

@[expose] public def sha512DigMillionA : String :=
  "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973eb" ++
  "de0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b"

example : Sha512.sha512Spec [] = hexBytes sha512DigEmpty := by decide +kernel
example : Sha512.sha512Spec (asciiBytes "abc") = hexBytes sha512DigAbc := by decide +kernel
example : Sha512.sha512Spec (asciiBytes msg56) = hexBytes sha512Dig56 := by decide +kernel
example : Sha512.sha512Spec (asciiBytes msg112) = hexBytes sha512Dig112 := by decide +kernel

#guard Sha512.sha512Spec (List.replicate 1000000 0x61) == hexBytes sha512DigMillionA
#guard [0, 1, 111, 112, 113, 127, 128, 129, 239, 240, 256].all fun n =>
  let d := Sha512.sha512Spec (List.range n |>.map (· % 256))
  d.length == 64 && d.all (· < 256)
#guard Sha512.sha512Spec [0] != Sha512.sha512Spec [1]

/-! ## RFC 4231 HMAC-SHA256 test cases 1–7 -/

@[expose] public def hmacKey1 : List Nat := List.replicate 20 0x0b
@[expose] public def hmacMsg1 : List Nat := asciiBytes "Hi There"
@[expose] public def hmacMac1 : String := "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"

@[expose] public def hmacKey2 : List Nat := asciiBytes "Jefe"
@[expose] public def hmacMsg2 : List Nat := asciiBytes "what do ya want for nothing?"
@[expose] public def hmacMac2 : String := "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"

@[expose] public def hmacKey3 : List Nat := List.replicate 20 0xaa
@[expose] public def hmacMsg3 : List Nat := List.replicate 50 0xdd
@[expose] public def hmacMac3 : String := "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"

@[expose] public def hmacKey4 : List Nat := List.range' 1 25
@[expose] public def hmacMsg4 : List Nat := List.replicate 50 0xcd
@[expose] public def hmacMac4 : String := "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"

@[expose] public def hmacKey5 : List Nat := List.replicate 20 0x0c
@[expose] public def hmacMsg5 : List Nat := asciiBytes "Test With Truncation"
@[expose] public def hmacMac5 : String := "a3b6167473100ee06e0c796c2955552bfa6f7c0a6a8aef8b93f860aab0cd20c5"

@[expose] public def hmacKey6 : List Nat := List.replicate 131 0xaa
@[expose] public def hmacMsg6 : List Nat :=
  asciiBytes "Test Using Larger Than Block-Size Key - Hash Key First"
@[expose] public def hmacMac6 : String := "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"

@[expose] public def hmacKey7 : List Nat := List.replicate 131 0xaa
@[expose] public def hmacMsg7 : List Nat :=
  asciiBytes ("This is a test using a larger than block-size key and a larger than block-size " ++
    "data. The key needs to be hashed before being used by the HMAC algorithm.")
@[expose] public def hmacMac7 : String := "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"

example : Sha256.hmacSha256Spec hmacKey1 hmacMsg1 = hexBytes hmacMac1 := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey2 hmacMsg2 = hexBytes hmacMac2 := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey3 hmacMsg3 = hexBytes hmacMac3 := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey4 hmacMsg4 = hexBytes hmacMac4 := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey5 hmacMsg5 = hexBytes hmacMac5 := by decide +kernel
example : (Sha256.hmacSha256Spec hmacKey5 hmacMsg5).take 16 =
    hexBytes "a3b6167473100ee06e0c796c2955552b" := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey6 hmacMsg6 = hexBytes hmacMac6 := by decide +kernel
example : Sha256.hmacSha256Spec hmacKey7 hmacMsg7 = hexBytes hmacMac7 := by decide +kernel

#guard Sha256.hmacSha256Spec [0] [0] != Sha256.hmacSha256Spec [1] [0]

/-! ## Separate-module Millipede compilation & native self-test program -/

set_option mp.constantTime true

public mp def ctDigestEq32 (a b : &Arr (Secret UInt8) Sha256.hashLen) : Bool := do
  let mut acc : Secret UInt8 := 0
  for i in 0...<Sha256.hashLen do
    acc := acc ||| (a[i] ^^^ b[i])
  declassify (acc == 0)

public mp def ctDigestEq64 (a b : &Arr (Secret UInt8) Sha512.hashLen) : Bool := do
  let mut acc : Secret UInt8 := 0
  for i in 0...<Sha512.hashLen do
    acc := acc ||| (a[i] ^^^ b[i])
  declassify (acc == 0)

set_option mp.autoProve false in
public mp def ctSha256Split (head tail : &[Secret UInt8])
    (out : &mut Arr (Secret UInt8) Sha256.hashLen)
    requires head.len ≤ Sha256.headCap ∧ tail.len ≤ Sha256.maxLen
    ensures Sha256.bytes8Arr out' = Sha256.sha256Spec (Sha256.bytes8 head ++ Sha256.bytes8 tail) :
    Unit :=
  Sha256.sha256Into head tail (&mut out)

mp prove ctSha256Split by
  mp_vcgen
  all_goals simp only [ctSha256Split.Pre, ctSha256Split.Post, Sha256.sha256Into.Pre,
    Sha256.sha256Into.Post, Sha256.bytes8, Slice.len, Slice.toList_toVector, sizeMax] at *
  all_goals first | omega | simp_all

public mp def ctHmacVerify32 (key msg : &[Secret UInt8])
    (expected : &Arr (Secret UInt8) Sha256.hashLen)
    requires key.len ≤ Sha256.maxLen ∧ msg.len ≤ Sha256.maxLen : Bool := do
  let mut tag : Arr (Secret UInt8) Sha256.hashLen := .replicate _ 0
  Sha256.hmacSha256 key msg (&mut tag)
  ctDigestEq32 (&tag) (&expected)

set_option mp.autoProve false in
public mp def ctSha512Secret (msg : &[Secret UInt8])
    (out : &mut Arr (Secret UInt8) Sha512.hashLen)
    requires msg.len ≤ Sha512.maxLen
    ensures Sha512.bytes8Arr out' = Sha512.sha512Spec (Sha512.bytes8 msg) : Unit :=
  Sha512.sha512 msg (&mut out)

mp prove ctSha512Secret by
  mp_vcgen
  all_goals simp only [ctSha512Secret.Pre, ctSha512Secret.Post, Sha512.sha512.Pre,
    Sha512.sha512.Post, Sha512.bytes8, Sha512.maxLen, sizeMax, Slice.len,
    Slice.toList_toVector] at *
  all_goals first | omega | simp_all

private mp def ctDigestEq32Pub (a : &Arr (Secret UInt8) Sha256.hashLen)
    (b : &Arr UInt8 Sha256.hashLen) : Bool := do
  let mut acc : Secret UInt8 := 0
  for i in 0...<Sha256.hashLen do
    acc := acc ||| (a[i] ^^^ b[i])
  declassify (acc == 0)

private mp def ctDigestEq64Pub (a : &Arr (Secret UInt8) Sha512.hashLen)
    (b : &Arr UInt8 Sha512.hashLen) : Bool := do
  let mut acc : Secret UInt8 := 0
  for i in 0...<Sha512.hashLen do
    acc := acc ||| (a[i] ^^^ b[i])
  declassify (acc == 0)

private mp def ctCheckSha256 (msg : &[Secret UInt8])
    (expected : &Arr UInt8 Sha256.hashLen)
    requires msg.len ≤ Sha256.maxLen : Bool := do
  let mut out : Arr (Secret UInt8) Sha256.hashLen := .replicate _ 0
  Sha256.sha256 msg (&mut out)
  ctDigestEq32Pub (&out) (&expected)

private mp def ctCheckSha256Pub (msg : &[UInt8])
    (expected : &Arr UInt8 Sha256.hashLen)
    requires msg.len ≤ Sha256.maxLen : Bool := do
  let mut out : Arr UInt8 Sha256.hashLen := .replicate _ 0
  Sha256.sha256 msg (&mut out)
  let mut acc : UInt8 := 0
  for i in 0...<Sha256.hashLen do
    acc := acc ||| (out[i] ^^^ expected[i])
  acc == 0

private mp def ctCheckHmacPub (key msg : &[Secret UInt8])
    (expected : &Arr UInt8 Sha256.hashLen)
    requires key.len ≤ Sha256.maxLen ∧ msg.len ≤ Sha256.maxLen : Bool := do
  let mut tag : Arr (Secret UInt8) Sha256.hashLen := .replicate _ 0
  Sha256.hmacSha256 key msg (&mut tag)
  ctDigestEq32Pub (&tag) (&expected)

set_option mp.autoProve false in
private mp def ctCheckSha512 (msg : &[Secret UInt8])
    (expected : &Arr UInt8 Sha512.hashLen)
    requires msg.len ≤ 1048576 : Bool := do
  let mut out : Arr (Secret UInt8) Sha512.hashLen := .replicate _ 0
  Sha512.sha512 msg (&mut out)
  ctDigestEq64Pub (&out) (&expected)

mp prove ctCheckSha512 by
  mp_vcgen
  all_goals simp only [ctCheckSha512.Pre, ctCheckSha512.Post, Sha512.sha512.Pre, Sha512.maxLen,
    ctDigestEq64Pub.Pre, sizeMax, Slice.len, Slice.toList_toVector] at *
  all_goals first | omega | simp_all | trivial

/-- Root state of the native compiled SHA-2 / HMAC self-test reactor. -/
public structure SelfTestRoot where
  /-- 0 when all checks pass, nonzero otherwise. -/
  status : UInt64
  deriving Data

public mp def selfTestInit (r : &mut SelfTestRoot) : Unit := do
  r.status := 1

private mp def checkSha256Self (_u : UInt64) : Bool := do
  let abc : Arr (Secret UInt8) 3 := #v[0x61, 0x62, 0x63]
  let expEmpty : Arr UInt8 32 :=
    #v[0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
       0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55]
  let expAbc : Arr UInt8 32 :=
    #v[0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
  let exp56 : Arr UInt8 32 :=
    #v[0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
       0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1]
  let exp112 : Arr UInt8 32 :=
    #v[0xcf, 0x5b, 0x16, 0xa7, 0x78, 0xaf, 0x83, 0x80, 0x03, 0x6c, 0xe5, 0x9e, 0x7b, 0x04, 0x92, 0x37,
       0x0b, 0x24, 0x9b, 0x11, 0xe8, 0xf0, 0x7a, 0x51, 0xaf, 0xac, 0x45, 0x03, 0x7a, 0xfe, 0xe9, 0xd1]
  let mut m56 : Arr (Secret UInt8) 56 := .replicate _ 0
  let mut m56Pub : Arr UInt8 56 := .replicate _ 0
  for k in 0...<56 do
    m56[k] := (0x61 + k / 4 + k % 4).toUInt8
    m56Pub[k] := (0x61 + k / 4 + k % 4).toUInt8
  let mut m112 : Arr (Secret UInt8) 112 := .replicate _ 0
  for k in 0...<112 do
    m112[k] := (0x61 + k / 8 + k % 8).toUInt8
  let mut splitOut : Arr (Secret UInt8) 32 := .replicate _ 0
  ctSha256Split (&m112[0...<64]) (&m112[64...<112]) (&mut splitOut)
  let ok0 := ctCheckSha256 (&abc[0...<0]) (&expEmpty)
  let ok1 := ctCheckSha256 (&abc[0...<3]) (&expAbc)
  let ok2 := ctCheckSha256 (&m56[0...<56]) (&exp56)
  let ok3 := ctCheckSha256 (&m112[0...<112]) (&exp112)
  let ok4 := ctDigestEq32Pub (&splitOut) (&exp112)
  let ok5 := ctCheckSha256Pub (&m56Pub[0...<56]) (&exp56)
  ok0 && ok1 && ok2 && ok3 && ok4 && ok5

private mp def checkHmacSelfA (_u : UInt64) : Bool := do
  let mut k1 : Arr (Secret UInt8) 20 := .replicate _ 0x0b
  let m1 : Arr (Secret UInt8) 8 := #v[0x48, 0x69, 0x20, 0x54, 0x68, 0x65, 0x72, 0x65]
  let exp1 : Arr UInt8 32 :=
    #v[0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53, 0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b, 0xf1, 0x2b,
       0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7, 0x26, 0xe9, 0x37, 0x6c, 0x2e, 0x32, 0xcf, 0xf7]
  let k2 : Arr (Secret UInt8) 4 := #v[0x4a, 0x65, 0x66, 0x65]
  let m2 : Arr (Secret UInt8) 28 :=
    #v[0x77, 0x68, 0x61, 0x74, 0x20, 0x64, 0x6f, 0x20, 0x79, 0x61, 0x20, 0x77, 0x61, 0x6e,
       0x74, 0x20, 0x66, 0x6f, 0x72, 0x20, 0x6e, 0x6f, 0x74, 0x68, 0x69, 0x6e, 0x67, 0x3f]
  let exp2 : Arr UInt8 32 :=
    #v[0x5b, 0xdc, 0xc1, 0x46, 0xbf, 0x60, 0x75, 0x4e, 0x6a, 0x04, 0x24, 0x26, 0x08, 0x95, 0x75, 0xc7,
       0x5a, 0x00, 0x3f, 0x08, 0x9d, 0x27, 0x39, 0x83, 0x9d, 0xec, 0x58, 0xb9, 0x64, 0xec, 0x38, 0x43]
  let mut k3 : Arr (Secret UInt8) 20 := .replicate _ 0xaa
  let mut m3 : Arr (Secret UInt8) 50 := .replicate _ 0xdd
  let exp3 : Arr UInt8 32 :=
    #v[0x77, 0x3e, 0xa9, 0x1e, 0x36, 0x80, 0x0e, 0x46, 0x85, 0x4d, 0xb8, 0xeb, 0xd0, 0x91, 0x81, 0xa7,
       0x29, 0x59, 0x09, 0x8b, 0x3e, 0xf8, 0xc1, 0x22, 0xd9, 0x63, 0x55, 0x14, 0xce, 0xd5, 0x65, 0xfe]
  let mut k4 : Arr (Secret UInt8) 25 := .replicate _ 0
  for i in 0...<25 do
    k4[i] := (i + 1).toUInt8
  let mut m4 : Arr (Secret UInt8) 50 := .replicate _ 0xcd
  let exp4 : Arr UInt8 32 :=
    #v[0x82, 0x55, 0x8a, 0x38, 0x9a, 0x44, 0x3c, 0x0e, 0xa4, 0xcc, 0x81, 0x98, 0x99, 0xf2, 0x08, 0x3a,
       0x85, 0xf0, 0xfa, 0xa3, 0xe5, 0x78, 0xf8, 0x07, 0x7a, 0x2e, 0x3f, 0xf4, 0x67, 0x29, 0x66, 0x5b]
  let ok1 := ctCheckHmacPub (&k1[0...<20]) (&m1[0...<8]) (&exp1)
  let ok2 := ctCheckHmacPub (&k2[0...<4]) (&m2[0...<28]) (&exp2)
  let ok3 := ctCheckHmacPub (&k3[0...<20]) (&m3[0...<50]) (&exp3)
  let ok4 := ctCheckHmacPub (&k4[0...<25]) (&m4[0...<50]) (&exp4)
  ok1 && ok2 && ok3 && ok4

private mp def checkHmacSelfB (_u : UInt64) : Bool := do
  let mut k5 : Arr (Secret UInt8) 20 := .replicate _ 0x0c
  let m5 : Arr (Secret UInt8) 20 :=
    #v[0x54, 0x65, 0x73, 0x74, 0x20, 0x57, 0x69, 0x74, 0x68, 0x20, 0x54, 0x72, 0x75, 0x6e, 0x63, 0x61,
       0x74, 0x69, 0x6f, 0x6e]
  let exp5 : Arr UInt8 32 :=
    #v[0xa3, 0xb6, 0x16, 0x74, 0x73, 0x10, 0x0e, 0xe0, 0x6e, 0x0c, 0x79, 0x6c, 0x29, 0x55, 0x55, 0x2b,
       0xfa, 0x6f, 0x7c, 0x0a, 0x6a, 0x8a, 0xef, 0x8b, 0x93, 0xf8, 0x60, 0xaa, 0xb0, 0xcd, 0x20, 0xc5]
  let mut k6 : Arr (Secret UInt8) 131 := .replicate _ 0xaa
  let m6 : Arr (Secret UInt8) 54 :=
    #v[0x54, 0x65, 0x73, 0x74, 0x20, 0x55, 0x73, 0x69, 0x6e, 0x67, 0x20, 0x4c, 0x61, 0x72, 0x67, 0x65,
       0x72, 0x20, 0x54, 0x68, 0x61, 0x6e, 0x20, 0x42, 0x6c, 0x6f, 0x63, 0x6b, 0x2d, 0x53, 0x69, 0x7a,
       0x65, 0x20, 0x4b, 0x65, 0x79, 0x20, 0x2d, 0x20, 0x48, 0x61, 0x73, 0x68, 0x20, 0x4b, 0x65, 0x79,
       0x20, 0x46, 0x69, 0x72, 0x73, 0x74]
  let exp6 : Arr UInt8 32 :=
    #v[0x60, 0xe4, 0x31, 0x59, 0x1e, 0xe0, 0xb6, 0x7f, 0x0d, 0x8a, 0x26, 0xaa, 0xcb, 0xf5, 0xb7, 0x7f,
       0x8e, 0x0b, 0xc6, 0x21, 0x37, 0x28, 0xc5, 0x14, 0x05, 0x46, 0x04, 0x0f, 0x0e, 0xe3, 0x7f, 0x54]
  let m7 : Arr (Secret UInt8) 152 :=
    #v[0x54, 0x68, 0x69, 0x73, 0x20, 0x69, 0x73, 0x20, 0x61, 0x20, 0x74, 0x65, 0x73, 0x74, 0x20, 0x75,
       0x73, 0x69, 0x6e, 0x67, 0x20, 0x61, 0x20, 0x6c, 0x61, 0x72, 0x67, 0x65, 0x72, 0x20, 0x74, 0x68,
       0x61, 0x6e, 0x20, 0x62, 0x6c, 0x6f, 0x63, 0x6b, 0x2d, 0x73, 0x69, 0x7a, 0x65, 0x20, 0x6b, 0x65,
       0x79, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x61, 0x20, 0x6c, 0x61, 0x72, 0x67, 0x65, 0x72, 0x20, 0x74,
       0x68, 0x61, 0x6e, 0x20, 0x62, 0x6c, 0x6f, 0x63, 0x6b, 0x2d, 0x73, 0x69, 0x7a, 0x65, 0x20, 0x64,
       0x61, 0x74, 0x61, 0x2e, 0x20, 0x54, 0x68, 0x65, 0x20, 0x6b, 0x65, 0x79, 0x20, 0x6e, 0x65, 0x65,
       0x64, 0x73, 0x20, 0x74, 0x6f, 0x20, 0x62, 0x65, 0x20, 0x68, 0x61, 0x73, 0x68, 0x65, 0x64, 0x20,
       0x62, 0x65, 0x66, 0x6f, 0x72, 0x65, 0x20, 0x62, 0x65, 0x69, 0x6e, 0x67, 0x20, 0x75, 0x73, 0x65,
       0x64, 0x20, 0x62, 0x79, 0x20, 0x74, 0x68, 0x65, 0x20, 0x48, 0x4d, 0x41, 0x43, 0x20, 0x61, 0x6c,
       0x67, 0x6f, 0x72, 0x69, 0x74, 0x68, 0x6d, 0x2e]
  let exp7 : Arr UInt8 32 :=
    #v[0x9b, 0x09, 0xff, 0xa7, 0x1b, 0x94, 0x2f, 0xcb, 0x27, 0x63, 0x5f, 0xbc, 0xd5, 0xb0, 0xe9, 0x44,
       0xbf, 0xdc, 0x63, 0x64, 0x4f, 0x07, 0x13, 0x93, 0x8a, 0x7f, 0x51, 0x53, 0x5c, 0x3a, 0x35, 0xe2]
  let ok5 := ctCheckHmacPub (&k5[0...<20]) (&m5[0...<20]) (&exp5)
  let ok6 := ctCheckHmacPub (&k6[0...<131]) (&m6[0...<54]) (&exp6)
  let ok7 := ctCheckHmacPub (&k6[0...<131]) (&m7[0...<152]) (&exp7)
  ok5 && ok6 && ok7

private mp def checkSha512Self (_u : UInt64) : Bool := do
  let abc : Arr (Secret UInt8) 3 := #v[0x61, 0x62, 0x63]
  let expEmpty : Arr UInt8 64 :=
    #v[0xcf, 0x83, 0xe1, 0x35, 0x7e, 0xef, 0xb8, 0xbd, 0xf1, 0x54, 0x28, 0x50, 0xd6, 0x6d, 0x80, 0x07,
       0xd6, 0x20, 0xe4, 0x05, 0x0b, 0x57, 0x15, 0xdc, 0x83, 0xf4, 0xa9, 0x21, 0xd3, 0x6c, 0xe9, 0xce,
       0x47, 0xd0, 0xd1, 0x3c, 0x5d, 0x85, 0xf2, 0xb0, 0xff, 0x83, 0x18, 0xd2, 0x87, 0x7e, 0xec, 0x2f,
       0x63, 0xb9, 0x31, 0xbd, 0x47, 0x41, 0x7a, 0x81, 0xa5, 0x38, 0x32, 0x7a, 0xf9, 0x27, 0xda, 0x3e]
  let expAbc : Arr UInt8 64 :=
    #v[0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
       0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2, 0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
       0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
       0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f]
  let exp56 : Arr UInt8 64 :=
    #v[0x20, 0x4a, 0x8f, 0xc6, 0xdd, 0xa8, 0x2f, 0x0a, 0x0c, 0xed, 0x7b, 0xeb, 0x8e, 0x08, 0xa4, 0x16,
       0x57, 0xc1, 0x6e, 0xf4, 0x68, 0xb2, 0x28, 0xa8, 0x27, 0x9b, 0xe3, 0x31, 0xa7, 0x03, 0xc3, 0x35,
       0x96, 0xfd, 0x15, 0xc1, 0x3b, 0x1b, 0x07, 0xf9, 0xaa, 0x1d, 0x3b, 0xea, 0x57, 0x78, 0x9c, 0xa0,
       0x31, 0xad, 0x85, 0xc7, 0xa7, 0x1d, 0xd7, 0x03, 0x54, 0xec, 0x63, 0x12, 0x38, 0xca, 0x34, 0x45]
  let exp112 : Arr UInt8 64 :=
    #v[0x8e, 0x95, 0x9b, 0x75, 0xda, 0xe3, 0x13, 0xda, 0x8c, 0xf4, 0xf7, 0x28, 0x14, 0xfc, 0x14, 0x3f,
       0x8f, 0x77, 0x79, 0xc6, 0xeb, 0x9f, 0x7f, 0xa1, 0x72, 0x99, 0xae, 0xad, 0xb6, 0x88, 0x90, 0x18,
       0x50, 0x1d, 0x28, 0x9e, 0x49, 0x00, 0xf7, 0xe4, 0x33, 0x1b, 0x99, 0xde, 0xc4, 0xb5, 0x43, 0x3a,
       0xc7, 0xd3, 0x29, 0xee, 0xb6, 0xdd, 0x26, 0x54, 0x5e, 0x96, 0xe5, 0x5b, 0x87, 0x4b, 0xe9, 0x09]
  let mut m56 : Arr (Secret UInt8) 56 := .replicate _ 0
  for k in 0...<56 do
    m56[k] := (0x61 + k / 4 + k % 4).toUInt8
  let mut m112 : Arr (Secret UInt8) 112 := .replicate _ 0
  for k in 0...<112 do
    m112[k] := (0x61 + k / 8 + k % 8).toUInt8
  let ok0 := ctCheckSha512 (&abc[0...<0]) (&expEmpty)
  let ok1 := ctCheckSha512 (&abc[0...<3]) (&expAbc)
  let ok2 := ctCheckSha512 (&m56[0...<56]) (&exp56)
  let ok3 := ctCheckSha512 (&m112[0...<112]) (&exp112)
  ok0 && ok1 && ok2 && ok3

public mp def selfTestStep (r : &mut SelfTestRoot) : Unit := do
  let a := checkSha256Self 0
  let b1 := checkHmacSelfA 0
  let b2 := checkHmacSelfB 0
  let c := checkSha512Self 0
  if a && b1 && b2 && c then
    r.status := 0
  else
    r.status := 1
  let _ := Lib.Sys.sysExit r.status

mp program cryptoSha2SelfTest
  units [Millipede.Lib.Sys, Millipede.Lib.Crypto.Sha256, Millipede.Lib.Crypto.Sha512]
  (r : SelfTestRoot) init selfTestInit step selfTestStep invariant fun _ => True

/-! ## Constant-time refusals -/

/-- error: `Millipede.Tests.CryptoSha2.badBranchOnDigest` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def badBranchOnDigest (msg : &[Secret UInt8]) : Bool := do
  let mut out : Arr (Secret UInt8) Sha256.hashLen := .replicate _ 0
  Sha256.sha256 msg (&mut out)
  if out[0] == 0 then return true
  false

/-- error: `Millipede.Tests.CryptoSha2.badIndexByDigest` is checked in constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def badIndexByDigest (msg : &[Secret UInt8]) (pubTab : &Arr UInt8 256) : UInt8 := do
  let mut out : Arr (Secret UInt8) Sha512.hashLen := .replicate _ 0
  Sha512.sha512 msg (&mut out)
  pubTab[out[0].toUsize]

/-- error: in `Millipede.Tests.CryptoSha2.badLeakMac`, the value assigned to `pubOut` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def badLeakMac (key msg : &[Secret UInt8]) (pubOut : &mut Arr UInt8 Sha256.hashLen) :
    Unit := do
  let mut tag : Arr (Secret UInt8) Sha256.hashLen := .replicate _ 0
  Sha256.hmacSha256 key msg (&mut tag)
  pubOut[0] := tag[0]

/-! ## Contract and axiom checks -/

#check (Sha256.sha256.contract : Sha256.sha256.Contract)
#check (Sha256.sha256Into.contract : Sha256.sha256Into.Contract)
#check (Sha256.hmacSha256.contract : Sha256.hmacSha256.Contract)
#check (Sha512.sha512.contract : Sha512.sha512.Contract)
#check (Sha512.compress.contract : Sha512.compress.Contract)
#check (ctSha256Split.contract : ctSha256Split.Contract)
#check (ctSha512Secret.contract : ctSha512Secret.Contract)

/-- info: 'Millipede.Lib.Crypto.Sha256.sha256.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sha256.sha256.spec

/-- info: 'Millipede.Lib.Crypto.Sha256.sha256Into.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sha256.sha256Into.spec

/-- info: 'Millipede.Lib.Crypto.Sha256.hmacSha256.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sha256.hmacSha256.spec

/-- info: 'Millipede.Lib.Crypto.Sha512.sha512.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sha512.sha512.spec

/-- info: 'Millipede.Lib.Crypto.Sha512.compress.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sha512.compress.spec

end Millipede.Tests.CryptoSha2

mp unit

#guard (Millipede.Tests.CryptoSha2.interface.exports.map (·.name)) ==
  ["Millipede.Tests.CryptoSha2.ctDigestEq32",
   "Millipede.Tests.CryptoSha2.ctDigestEq64",
   "Millipede.Tests.CryptoSha2.ctSha256Split",
   "Millipede.Tests.CryptoSha2.ctHmacVerify32",
   "Millipede.Tests.CryptoSha2.ctSha512Secret",
   "Millipede.Tests.CryptoSha2.selfTestInit",
   "Millipede.Tests.CryptoSha2.selfTestStep"]
