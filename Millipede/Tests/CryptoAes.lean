module

public import Millipede.Lib.Crypto.Aes

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Tests.CryptoAes

open Millipede Millipede.Lib.Crypto.Aes

/-! ## Fast table-backed evaluator proved equal to the FIPS 197 / SP 800-38A specs -/

private def sboxFast (a : UInt8) : UInt8 :=
  sboxTableList.getD a.toNat 0

private def expandWordFast (rk : List UInt8) (i : Nat) : List UInt8 :=
  let prev := 4 * (i - 1)
  let back := 4 * (i - 8)
  let t0 := byteAt rk prev
  let t1 := byteAt rk (prev + 1)
  let t2 := byteAt rk (prev + 2)
  let t3 := byteAt rk (prev + 3)
  let (u0, u1, u2, u3) :=
    if i % 8 == 0 then
      (sboxFast t1 ^^^ rconList.getD (i / 8 - 1) 0, sboxFast t2, sboxFast t3, sboxFast t0)
    else if i % 8 == 4 then
      (sboxFast t0, sboxFast t1, sboxFast t2, sboxFast t3)
    else
      (t0, t1, t2, t3)
  rk ++ [byteAt rk back ^^^ u0, byteAt rk (back + 1) ^^^ u1,
         byteAt rk (back + 2) ^^^ u2, byteAt rk (back + 3) ^^^ u3]

private def aes256ExpandWordsFast (key : List UInt8) : Nat → List UInt8
  | 0 => (List.range keyLen).map (byteAt key)
  | n + 1 => expandWordFast (aes256ExpandWordsFast key n) (8 + n)

private def aes256ExpandFast (key : List UInt8) : List UInt8 :=
  aes256ExpandWordsFast key (expandedWords - keyWords)

private def subBytesFast (st : List UInt8) : List UInt8 :=
  (List.range blockLen).map fun i => sboxFast (byteAt st i)

private def aesRoundFast (rk : List UInt8) (round : Nat) (st : List UInt8) : List UInt8 :=
  addRoundKeySpec (mixColumnsSpec (shiftRowsSpec (subBytesFast st))) rk round

private def aesRoundsFast (rk : List UInt8) : Nat → List UInt8 → List UInt8
  | 0, st => addRoundKeySpec st rk 0
  | r + 1, st => aesRoundFast rk (r + 1) (aesRoundsFast rk r st)

private def aes256EncryptRkFast (rk inp : List UInt8) : List UInt8 :=
  let st13 := aesRoundsFast rk 13 inp
  addRoundKeySpec (shiftRowsSpec (subBytesFast st13)) rk roundCount

private def aes256CtrBlocksFast (rk iv : List UInt8) : Nat → List UInt8
  | 0 => []
  | n + 1 => aes256CtrBlocksFast rk iv n ++ aes256EncryptRkFast rk (ctrBlockSpec iv n)

private def aes256CtrFast (key iv msg : List UInt8) : List UInt8 :=
  let rk := aes256ExpandFast key
  let blocks := (msg.length + blockLen - 1) / blockLen
  List.zipWith (· ^^^ ·) msg (aes256CtrBlocksFast rk iv blocks)

private theorem expandWordFast_eq (rk : List UInt8) (i : Nat) :
    expandWordSpec rk i = expandWordFast rk i := by
  simp [expandWordSpec, expandWordFast, sboxFast, sboxSpec_eq_table]

private theorem aes256ExpandWordsFast_eq (key : List UInt8) (n : Nat) :
    aes256ExpandWordsSpec key n = aes256ExpandWordsFast key n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [aes256ExpandWordsSpec, aes256ExpandWordsFast, ih, expandWordFast_eq]

private theorem aes256ExpandFast_eq (key : List UInt8) :
    aes256ExpandSpec key = aes256ExpandFast key :=
  aes256ExpandWordsFast_eq key (expandedWords - keyWords)

private theorem subBytesFast_eq (st : List UInt8) :
    subBytesSpec st = subBytesFast st := by
  simp [subBytesSpec, subBytesFast, sboxFast, sboxSpec_eq_table]

private theorem aesRoundFast_eq (rk : List UInt8) (round : Nat) (st : List UInt8) :
    aesRoundSpec rk round st = aesRoundFast rk round st := by
  simp [aesRoundSpec, aesRoundFast, subBytesFast_eq]

private theorem aesRoundsFast_eq (rk : List UInt8) (r : Nat) (st : List UInt8) :
    aesRoundsSpec rk r st = aesRoundsFast rk r st := by
  induction r with
  | zero => rfl
  | succ r ih => simp [aesRoundsSpec, aesRoundsFast, ih, aesRoundFast_eq]

private theorem aes256EncryptRkFast_eq (rk inp : List UInt8) :
    aes256EncryptRkSpec rk inp = aes256EncryptRkFast rk inp := by
  simp [aes256EncryptRkSpec, aes256EncryptRkFast, aesRoundsFast_eq, subBytesFast_eq]

private theorem aes256CtrBlocksFast_eq (rk iv : List UInt8) (n : Nat) :
    aes256CtrBlocks rk iv n = aes256CtrBlocksFast rk iv n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [aes256CtrBlocks, aes256CtrBlocksFast, ih, aes256EncryptRkFast_eq]

private theorem aes256CtrFast_eq (key iv msg : List UInt8) :
    aes256CtrSpec key iv msg = aes256CtrFast key iv msg := by
  simp [aes256CtrSpec, aes256CtrFast, aes256ExpandFast_eq, aes256CtrBlocksFast_eq]

/-! ## NIST FIPS 197 Appendix C.3 (AES-256) and SP 800-38A F.5.5 (AES-256-CTR) -/

private def nistC3Key : List UInt8 :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
   0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]

private def nistC3Pt : List UInt8 :=
  [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77,
   0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]

private def nistC3Ct : List UInt8 :=
  [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf,
   0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89]

-- Direct kernel evaluation of the exported FIPS 197 mathematical specification.
theorem aes256Spec_fips197_c3 :
    aes256Spec nistC3Key nistC3Pt = nistC3Ct := by
  decide +kernel

private def nistF55Key : List UInt8 :=
  [0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe,
   0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
   0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7,
   0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4]

private def nistF55Iv : List UInt8 :=
  [0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7,
   0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff]

private def nistF55Pt : List UInt8 :=
  [0x6b, 0xc1, 0xbe, 0xe2, 0x2e, 0x40, 0x9f, 0x96,
   0xe9, 0x3d, 0x7e, 0x11, 0x73, 0x93, 0x17, 0x2a,
   0xae, 0x2d, 0x8a, 0x57, 0x1e, 0x03, 0xac, 0x9c,
   0x9e, 0xb7, 0x6f, 0xac, 0x45, 0xaf, 0x8e, 0x51,
   0x30, 0xc8, 0x1c, 0x46, 0xa3, 0x5c, 0xe4, 0x11,
   0xe5, 0xfb, 0xc1, 0x19, 0x1a, 0x0a, 0x52, 0xef,
   0xf6, 0x9f, 0x24, 0x45, 0xdf, 0x4f, 0x9b, 0x17,
   0xad, 0x2b, 0x41, 0x7b, 0xe6, 0x6c, 0x37, 0x10]

private def nistF55Ct : List UInt8 :=
  [0x60, 0x1e, 0xc3, 0x13, 0x77, 0x57, 0x89, 0xa5,
   0xb7, 0xa7, 0xf5, 0x04, 0xbb, 0xf3, 0xd2, 0x28,
   0xf4, 0x43, 0xe3, 0xca, 0x4d, 0x62, 0xb5, 0x9a,
   0xca, 0x84, 0xe9, 0x90, 0xca, 0xca, 0xf5, 0xc5,
   0x2b, 0x09, 0x30, 0xda, 0xa2, 0x3d, 0xe9, 0x4c,
   0xe8, 0x70, 0x17, 0xba, 0x2d, 0x84, 0x98, 0x8d,
   0xdf, 0xc9, 0xc5, 0x8d, 0xb6, 0x7a, 0xad, 0xa6,
   0x13, 0xc2, 0xdd, 0x08, 0x45, 0x79, 0x41, 0xa6]

theorem aes256CtrSpec_sp800_38a_f55 :
    aes256CtrSpec nistF55Key nistF55Iv nistF55Pt = nistF55Ct := by
  rw [aes256CtrFast_eq]
  decide +kernel

theorem aes256CtrSpec_sp800_38a_f55_decrypt :
    aes256CtrSpec nistF55Key nistF55Iv nistF55Ct = nistF55Pt := by
  rw [aes256CtrFast_eq]
  decide +kernel

private def wrapIv : List UInt8 :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe]

private def wrapPt : List UInt8 :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
   0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f,
   0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27]

private def wrapCt : List UInt8 :=
  [0x4f, 0x9c, 0xb5, 0x41, 0x11, 0x5f, 0xc3, 0x05,
   0xca, 0xa7, 0x22, 0x09, 0x37, 0x3e, 0x38, 0xeb,
   0x2b, 0x2d, 0x3b, 0x32, 0xdc, 0x4f, 0x32, 0xc9,
   0x82, 0xdf, 0x1c, 0xd5, 0x71, 0x00, 0x7e, 0xd3,
   0xc5, 0x49, 0xd4, 0xa2, 0xb0, 0xea, 0x50, 0xf1]

-- Tests 128-bit counter wraparound from 2^128 - 2 through 2^128 - 1 to 0, plus a partial tail.
theorem aes256CtrSpec_wrap_partial :
    aes256CtrSpec nistF55Key wrapIv wrapPt = wrapCt := by
  rw [aes256CtrFast_eq]
  decide +kernel

theorem aes256CtrSpec_empty :
    aes256CtrSpec nistF55Key nistF55Iv [] = [] := by
  simp [aes256CtrSpec]

theorem aes256CtrSpec_short_partial :
    aes256CtrSpec nistF55Key nistF55Iv (nistF55Pt.take 5) = nistF55Ct.take 5 := by
  rw [aes256CtrFast_eq]
  decide +kernel

private theorem length_aes256EncryptRkSpec_test (rk inp : List UInt8) :
    (aes256EncryptRkSpec rk inp).length = blockLen := by
  simp [aes256EncryptRkSpec, addRoundKeySpec]

private theorem length_aes256CtrBlocks_test (rk iv : List UInt8) (n : Nat) :
    (aes256CtrBlocks rk iv n).length = n * blockLen := by
  induction n with
  | zero => simp [aes256CtrBlocks]
  | succ n ih => simp [aes256CtrBlocks, ih, length_aes256EncryptRkSpec_test, Nat.succ_mul]

private theorem length_aes256CtrSpec_test (key iv msg : List UInt8) :
    (aes256CtrSpec key iv msg).length = msg.length := by
  simp only [aes256CtrSpec, List.length_zipWith]
  rw [length_aes256CtrBlocks_test, show blockLen = 16 from rfl]
  have _ := Nat.div_add_mod msg.length 16
  have _ := Nat.mod_lt msg.length (by decide : 0 < 16)
  omega

theorem aes256CtrSpec_involutive (key iv msg : List UInt8) :
    aes256CtrSpec key iv (aes256CtrSpec key iv msg) = msg := by
  have hks : ∀ m : List UInt8,
      (aes256CtrBlocks (aes256ExpandSpec key) iv
        ((m.length + blockLen - 1) / blockLen)).length ≥ m.length := by
    intro m
    rw [length_aes256CtrBlocks_test, show blockLen = 16 from rfl]
    have _ := Nat.div_add_mod m.length 16
    have _ := Nat.mod_lt m.length (by decide : 0 < 16)
    omega
  have hlen_ct : (aes256CtrSpec key iv msg).length = msg.length :=
    length_aes256CtrSpec_test key iv msg
  have hks_msg := hks msg
  have hks_ct := hks (aes256CtrSpec key iv msg)
  rw [hlen_ct] at hks_ct
  simp only [aes256CtrSpec] at hks_msg hks_ct ⊢
  have hlen_zip : (List.zipWith (· ^^^ ·) msg
      (aes256CtrBlocks (aes256ExpandSpec key) iv
        ((msg.length + blockLen - 1) / blockLen))).length = msg.length := by
    simp only [List.length_zipWith]
    omega
  rw [hlen_zip]
  apply List.ext_getElem
  · simp only [List.length_zipWith]
    omega
  · intro i hi _
    simp only [List.length_zipWith] at hi
    simp only [List.getElem_zipWith]
    rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-! ## Exported Millipede theorem checks and label-polymorphic callers -/

#check @sboxSpec_eq_table
#check @aes256Expand.spec
#check @aes256Expand.safe
#check @aes256Expand.contract
#check @aes256EncryptBlock.spec
#check @aes256EncryptBlock.safe
#check @aes256EncryptBlock.contract
#check @aes256Encrypt.spec
#check @aes256Encrypt.safe
#check @aes256Encrypt.contract
#check @aes256CtrXor.spec
#check @aes256CtrXor.safe
#check @aes256CtrXor.contract

set_option mp.autoProve false in
mp def callExpandSecret (key : &Arr (Labeled Secrecy.secret UInt8) keyLen)
    (rk : &mut Arr (Labeled Secrecy.secret UInt8) expandedKeyLen)
    ensures rk'.toList = aes256ExpandSpec key.toList : Unit := do
  aes256Expand (&key) (&mut rk)

mp prove callExpandSecret by
  mp_vcgen
  mp_case pre =>
    unfold aes256Expand.Pre
    trivial
  mp_case post => simp_all [callExpandSecret.Post, aes256Expand.Post]

set_option mp.autoProve false in
set_option maxRecDepth 100000 in
mp def callEncryptSecret (key : &Arr (Labeled Secrecy.secret UInt8) keyLen)
    (inp : &Arr (Labeled Secrecy.secret UInt8) blockLen)
    (out : &mut Arr (Labeled Secrecy.secret UInt8) blockLen)
    ensures out'.toList = aes256Spec key.toList inp.toList : Unit := do
  aes256Encrypt (&key) (&inp) (&mut out)

mp prove callEncryptSecret by
  mp_vcgen
  mp_case pre =>
    unfold aes256Encrypt.Pre
    trivial
  mp_case post => simp_all [callEncryptSecret.Post, aes256Encrypt.Post]

set_option mp.autoProve false in
set_option maxRecDepth 100000 in
mp def callEncryptPublic (key : &Arr (Labeled Secrecy.public UInt8) keyLen)
    (inp : &Arr (Labeled Secrecy.public UInt8) blockLen)
    (out : &mut Arr (Labeled Secrecy.public UInt8) blockLen)
    ensures out'.toList = aes256Spec key.toList inp.toList : Unit := do
  aes256Encrypt (&key) (&inp) (&mut out)

mp prove callEncryptPublic by
  mp_vcgen
  mp_case pre =>
    unfold aes256Encrypt.Pre
    trivial
  mp_case post => simp_all [callEncryptPublic.Post, aes256Encrypt.Post]

set_option mp.autoProve false in
set_option maxRecDepth 100000 in
mp def callCtrSecret (key : &Arr (Labeled Secrecy.secret UInt8) keyLen)
    (iv : &Arr (Labeled Secrecy.secret UInt8) blockLen)
    (src : &[Labeled Secrecy.secret UInt8])
    (dst : &mut [Labeled Secrecy.secret UInt8])
    requires src.len ≤ maxMsgLen ∧ src.len = dst.len
    ensures dst'.toList = aes256CtrSpec key.toList iv.toList src.toList : Unit := do
  aes256CtrXor (&key) (&iv) src (&mut dst)

mp prove callCtrSecret by
  mp_vcgen
  all_goals
    try exact ⟨by omega, Slice.bounded _⟩
  mp_case obligation =>
    all_goals omega
  mp_case pre =>
    have hpre : callCtrSecret.Pre key iv src dst := by assumption
    simp only [callCtrSecret.Pre, Slice.len] at hpre
    unfold aes256CtrXor.Pre
    simp only [Nat.sub_zero, Nat.add_zero, eq_self, and_self, ↓reduceIte, Slice.len] at *
    simp_all
    try omega
  mp_case post =>
    first
    | (simp only [aes256CtrXor.Post, Nat.sub_zero, Nat.add_zero,
         eq_self, and_self, ↓reduceIte, Slice.toList_ofVector] at *
       apply Eq.trans
       · assumption
       · rw [h_aes256CtrXor]
         apply congrArg (aes256CtrSpec key.toList iv.toList)
         assumption)
    | (constructor
       · omega
       · simp_all [Nat.sub_zero, Nat.add_zero, Vector.length_toList, Slice.len])

set_option mp.autoProve false in
set_option maxRecDepth 100000 in
mp def callCtrPublic (key : &Arr (Labeled Secrecy.public UInt8) keyLen)
    (iv : &Arr (Labeled Secrecy.public UInt8) blockLen)
    (src : &[Labeled Secrecy.public UInt8])
    (dst : &mut [Labeled Secrecy.public UInt8])
    requires src.len ≤ maxMsgLen ∧ src.len = dst.len
    ensures dst'.toList = aes256CtrSpec key.toList iv.toList src.toList : Unit := do
  aes256CtrXor (&key) (&iv) src (&mut dst)

mp prove callCtrPublic by
  mp_vcgen
  all_goals
    try exact ⟨by omega, Slice.bounded _⟩
  mp_case obligation =>
    all_goals omega
  mp_case pre =>
    have hpre : callCtrPublic.Pre key iv src dst := by assumption
    simp only [callCtrPublic.Pre, Slice.len] at hpre
    unfold aes256CtrXor.Pre
    simp only [Nat.sub_zero, Nat.add_zero, eq_self, and_self, ↓reduceIte, Slice.len] at *
    simp_all
    try omega
  mp_case post =>
    first
    | (simp only [aes256CtrXor.Post, Nat.sub_zero, Nat.add_zero,
         eq_self, and_self, ↓reduceIte, Slice.toList_ofVector] at *
       apply Eq.trans
       · assumption
       · rw [h_aes256CtrXor]
         apply congrArg (aes256CtrSpec key.toList iv.toList)
         assumption)
    | (constructor
       · omega
       · simp_all [Nat.sub_zero, Nat.add_zero, Vector.length_toList, Slice.len])

section
variable {ℓ : Secrecy}

set_option mp.autoProve false in
set_option maxRecDepth 100000 in
mp def callCtrRoundTrip
    (key : &Arr (Labeled ℓ UInt8) keyLen)
    (iv : &Arr (Labeled ℓ UInt8) blockLen)
    (src : &[Labeled ℓ UInt8])
    (mid : &mut [Labeled ℓ UInt8])
    (dst : &mut [Labeled ℓ UInt8])
    requires src.len ≤ maxMsgLen ∧ src.len = mid.len ∧ src.len = dst.len
    ensures dst'.toList = src.toList : Unit := do
  aes256CtrXor (&key) (&iv) src (&mut mid)
  aes256CtrXor (&key) (&iv) mid (&mut dst)

mp prove callCtrRoundTrip by
  mp_vcgen
  all_goals
    try exact ⟨by omega, Slice.bounded _⟩
  mp_case obligation =>
    all_goals omega
  mp_case pre =>
    have hpre : callCtrRoundTrip.Pre key iv src mid dst := by assumption
    simp only [callCtrRoundTrip.Pre, Slice.len] at hpre
    unfold aes256CtrXor.Pre
    simp only [aes256CtrXor.Post, Nat.sub_zero, Nat.add_zero,
      eq_self, and_self, ↓reduceIte, Slice.len] at *
    simp_all [Slice.len, length_aes256CtrSpec_test]
    try omega
  mp_case post =>
    first
    | (constructor
       · omega
       · simp_all [Nat.sub_zero, Nat.add_zero, Vector.length_toList, Slice.len])
    | (simp only [callCtrRoundTrip.Post, aes256CtrXor.Post, Nat.sub_zero, Nat.add_zero,
         eq_self, and_self, ↓reduceIte, Slice.toList_ofVector] at *
       simp_all only [aes256CtrSpec_involutive]
       try rfl)

end

/-! ## Constant-time refusal tests -/

/--
error: in `_private.Millipede.Tests.CryptoAes.0.Millipede.Tests.CryptoAes.badLeak`, the value
assigned to `out` has the label `Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
mp def badLeak (k : &Arr (Labeled Secrecy.secret UInt8) 32)
    (out : &mut Arr (Labeled Secrecy.public UInt8) 16) : Unit := do
  out[0] := k[0]

/--
error: `_private.Millipede.Tests.CryptoAes.0.Millipede.Tests.CryptoAes.badBranch` is checked in
constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time
would depend on a secret
-/
#guard_msgs (whitespace := lax) in
mp def badBranch (k : &Arr (Labeled Secrecy.secret UInt8) 32)
    (out : &mut Arr (Labeled Secrecy.secret UInt8) 16) : Unit := do
  if k[0] == 0 then
    out[0] := 1
  else
    out[0] := 2

/--
error: `_private.Millipede.Tests.CryptoAes.0.Millipede.Tests.CryptoAes.badIndex` is checked in
constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend
on a secret
-/
#guard_msgs (whitespace := lax) in
mp def badIndex (k : &Arr (Labeled Secrecy.secret UInt8) 32)
    (tbl : &Arr (Labeled Secrecy.public UInt8) 256)
    (out : &mut Arr (Labeled Secrecy.secret UInt8) 16) : Unit := do
  let idx := k[0].toUsize
  out[0] := tbl[idx]

/--
error: `_private.Millipede.Tests.CryptoAes.0.Millipede.Tests.CryptoAes.badLoopBound` is checked
in constant-time mode, but the operand of `min`, which is compared and branched on, has the
label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs (whitespace := lax) in
mp def badLoopBound (k : &Arr (Labeled Secrecy.secret UInt8) 32)
    (out : &mut Arr (Labeled Secrecy.secret UInt8) 300) : Unit := do
  let n := k[0].toUsize
  for i in 0...<min n 256 do
    out[i] := 0

/--
error: in `_private.Millipede.Tests.CryptoAes.0.Millipede.Tests.CryptoAes.badCtrMixed`, what
`Millipede.Lib.Crypto.Aes.aes256CtrXor` writes into `dst` has the label `Secrecy.secret`, which
does not flow to `Secrecy.public`
-/
#guard_msgs (whitespace := lax) in
set_option maxRecDepth 100000 in
mp def badCtrMixed (key : &Arr (Labeled Secrecy.secret UInt8) keyLen)
    (iv : &Arr (Labeled Secrecy.public UInt8) blockLen)
    (src : &[Labeled Secrecy.public UInt8])
    (dst : &mut [Labeled Secrecy.public UInt8])
    requires src.len ≤ maxMsgLen ∧ src.len = dst.len : Unit := do
  aes256CtrXor (&key) (&iv) src (&mut dst)

#mp_open

end Millipede.Tests.CryptoAes

mp unit
