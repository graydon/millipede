module

public import Millipede.Meta
public import Millipede.Lib.Crypto.MlKemNtt
public import Millipede.Lib.Crypto.MlKem

/-!
# Tests of FIPS 203 ML-KEM-768 and constant-time arithmetic

Checks the proved safety, contract, denotation, modular-arithmetic, compression, and NTT ring
theorems of `MlKemNtt` and `MlKem`; verifies 256-point NTT and compression round-trips in the
kernel and via `#guard`; checks a self-contained FIPS 203 ML-KEM-768 implementation against OpenSSL
3.5.9 KAT vectors (including modulus validation, `dk` hash rejection, and implicit rejection); and
confirms that constant-time callers pass while secret branches, secret indices, and secret leaks
are refused under `mp.constantTime true`.
-/

namespace Millipede.Tests.CryptoMlKem

open Millipede Millipede.Lib.Crypto.MlKem

/-! ## Exported Millipede theorems and algebraic specifications -/

example : condSubQ.SafeGoal := condSubQ.safe
example : condSubQ.Contract := condSubQ.contract
example : condSubQ.DenoteEq := condSubQ.denote_eq
example : addQ.SafeGoal := addQ.safe
example : subQ.SafeGoal := subQ.safe
example : barrettReduce.SafeGoal := barrettReduce.safe
example : montReduce.SafeGoal := montReduce.safe
example : montMul.SafeGoal := montMul.safe
example : toMont.SafeGoal := toMont.safe
example : fromMont.SafeGoal := fromMont.safe
example : ntt.SafeGoal := ntt.safe
example : ntt.Contract := ntt.contract
example : ntt.DenoteEq := ntt.denote_eq
example : invNtt.SafeGoal := invNtt.safe
example : invNtt.Contract := invNtt.contract
example : invNtt.DenoteEq := invNtt.denote_eq
example : mulNtts.SafeGoal := mulNtts.safe
example : mulNtts.Contract := mulNtts.contract
example : mulNtts.DenoteEq := mulNtts.denote_eq
example : polyAdd.SafeGoal := polyAdd.safe
example : polySub.SafeGoal := polySub.safe

example : compressD.SafeGoal := compressD.safe
example : compressD.Contract := compressD.contract
example : decompressD.SafeGoal := decompressD.safe
example : byteEncode12.SafeGoal := byteEncode12.safe
example : byteDecode12.SafeGoal := byteDecode12.safe
example : checkEkModulus.SafeGoal := checkEkModulus.safe
example : sampleNTT.SafeGoal := sampleNTT.safe
example : samplePolyCBD2.SafeGoal := samplePolyCBD2.safe
example : kpkeKeyGen.SafeGoal := kpkeKeyGen.safe
example : kpkeEncrypt.SafeGoal := kpkeEncrypt.safe
example : kpkeDecrypt.SafeGoal := kpkeDecrypt.safe
example : mlKemKeyGenInternal.SafeGoal := mlKemKeyGenInternal.safe
example : mlKemKeyGenInternal.Contract := mlKemKeyGenInternal.contract
example : mlKemKeyGenInternal.DenoteEq := mlKemKeyGenInternal.denote_eq
example : mlKemEncapsInternal.SafeGoal := mlKemEncapsInternal.safe
example : mlKemEncapsInternal.Contract := mlKemEncapsInternal.contract
example : mlKemEncapsInternal.DenoteEq := mlKemEncapsInternal.denote_eq
example : mlKemDecapsInternal.SafeGoal := mlKemDecapsInternal.safe
example : mlKemDecapsInternal.Contract := mlKemDecapsInternal.contract
example : mlKemDecapsInternal.DenoteEq := mlKemDecapsInternal.denote_eq

example (u : UInt64) (hu : u.toNat < 2 * 3329) :
    (u - (3329 : UInt64) + ((3329 : UInt64) &&& (0 : UInt64) - (u - (3329 : UInt64)) >>> 63)).toNat < 3329 ∧
      (u - (3329 : UInt64) + ((3329 : UInt64) &&& (0 : UInt64) - (u - (3329 : UInt64)) >>> 63)).toNat = u.toNat % 3329 :=
  toNat_condSubQ u hu
example (a b : UInt64) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (a - b + ((3329 : UInt64) &&& (0 : UInt64) - (a - b) >>> 63)).toNat < 3329 ∧
      (a - b + ((3329 : UInt64) &&& (0 : UInt64) - (a - b) >>> 63)).toNat = (a.toNat + 3329 - b.toNat) % 3329 :=
  toNat_subQ a b ha hb
example (x : UInt64) (hx : x.toNat < 2 ^ 32) :
    (x - (x * (10321339 : UInt64)) >>> 35 * (3329 : UInt64)).toNat < 2 * 3329 ∧
      (x - (x * (10321339 : UInt64)) >>> 35 * (3329 : UInt64)).toNat % 3329 = x.toNat % 3329 :=
  toNat_barrettPre x hx
example (a : UInt64) (ha : a.toNat < 3329 * 65536) :
    ((a + ((a &&& (65535 : UInt64)) * (3327 : UInt64) &&& (65535 : UInt64)) * (3329 : UInt64)) >>> 16).toNat < 2 * 3329 ∧
      ((a + ((a &&& (65535 : UInt64)) * (3327 : UInt64) &&& (65535 : UInt64)) * (3329 : UInt64)) >>> 16).toNat % 3329 = a.toNat * 169 % 3329 :=
  toNat_montPre a ha
example (a : Nat) : a * montR % q * montRInv % q = a % q := fromMont_toMont a
example (i : Nat) (hi : i < 128) : zetasTab[i].toNat = zetaMontNat i := zetasTab_toNat i hi
example (v : Vector Nat 256) : invNttSpec (nttSpec v) = Vector.map (fun x => x % q) v :=
  invNttSpec_nttSpec v
example (v : Vector Nat 256) : nttSpec (invNttSpec v) = Vector.map (fun x => x % q) v :=
  nttSpec_invNttSpec v
example (f g : Vector Nat 256) : nttSpec (negacyclicConv f g) = mulNttsSpec (nttSpec f) (nttSpec g) :=
  nttSpec_negacyclicConv f g
example (d x : Nat) : compressSpec d x < 2 ^ d := compressSpec_lt d x
example {d y : Nat} (hd12 : d ≤ 12) (hy : y < 2 ^ d) : decompressSpec d y < q :=
  decompressSpec_lt hd12 hy

private def sampleF : Vector Nat 256 := Vector.ofFn fun i => (i.val * 17 + 5) % 3329
private def sampleG : Vector Nat 256 := Vector.ofFn fun i => (i.val * 31 + 11) % 3329

example : (nttSpec sampleF).toList.take 8 = [96, 510, 2417, 2049, 2528, 533, 985, 891] := by
  decide +kernel

example : invNttSpec (nttSpec sampleF) = Vector.map (fun x => x % q) sampleF :=
  invNttSpec_nttSpec sampleF

example : nttSpec (invNttSpec sampleF) = Vector.map (fun x => x % q) sampleF :=
  nttSpec_invNttSpec sampleF

example : invNttSpec (mulNttsSpec (nttSpec sampleF) (nttSpec sampleG)) =
    negacyclicConv sampleF sampleG :=
  invNttSpec_mulNttsSpec sampleF sampleG

example : compressSpec 1 (decompressSpec 1 1) = 1 := by decide +kernel
example : compressSpec 4 (decompressSpec 4 15) = 15 := by decide +kernel
example : compressSpec 10 (decompressSpec 10 512) = 512 := by decide +kernel
example : compressSpec 10 (decompressSpec 10 1023) = 1023 := by decide +kernel
example : ∀ y : Nat, y < 1024 → compressSpec 10 (decompressSpec 10 y) = y := fun _ hy =>
  compress_decompress_id (by decide) (by decide) hy

/-! ## Executable FIPS 203 ML-KEM-768 KAT and NTT/compression checks -/

private def rcTable : Array UInt64 := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
]

private def rhoTable : Array Nat := #[
   0,  1, 62, 28, 27, 36, 44,  6, 55, 20,  3, 10, 43, 25, 39,
  41, 45, 15, 21,  8, 18,  2, 61, 56, 14
]

private def piTable : Array Nat := #[
   0, 10, 20,  5, 15, 16,  1, 11, 21,  6,  7, 17,  2, 12, 22,
  23,  8, 18,  3, 13, 14, 24,  9, 19,  4
]

private def rotl64 (x : UInt64) (r : Nat) : UInt64 :=
  if r == 0 then x else (x <<< r.toUInt64) ||| (x >>> (64 - r).toUInt64)

private def keccakF (st0 : Array UInt64) : Array UInt64 := Id.run do
  let mut st := st0
  for round in [:24] do
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      c := c.set! x (st[x]! ^^^ st[x + 5]! ^^^ st[x + 10]! ^^^ st[x + 15]! ^^^ st[x + 20]!)
    let mut d : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      d := d.set! x (c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1)
    let mut b : Array UInt64 := Array.replicate 25 0
    for i in [:25] do
      b := b.set! piTable[i]! (rotl64 (st[i]! ^^^ d[i % 5]!) rhoTable[i]!)
    for y in [:5] do
      let row := 5 * y
      for x in [:5] do
        st := st.set! (row + x)
          (b[row + x]! ^^^ ((b[row + (x + 1) % 5]! ^^^ 0xFFFFFFFFFFFFFFFF) &&& b[row + (x + 2) % 5]!))
    st := st.set! 0 (st[0]! ^^^ rcTable[round]!)
  return st

private def spongeAbsorbBlock (st : Array UInt64) (rate : Nat) (blk : Array UInt8)
    (off : Nat) : Array UInt64 := Id.run do
  let mut s := st
  for i in [:rate / 8] do
    let mut w : UInt64 := 0
    for b in [:8] do
      w := w ||| (blk[off + i * 8 + b]!.toUInt64 <<< (b * 8).toUInt64)
    s := s.set! i (s[i]! ^^^ w)
  return s

private def sponge (rate : Nat) (delim : UInt8) (inp : Array UInt8) (outLen : Nat) :
    Array UInt8 := Id.run do
  if rate == 0 then return #[]
  let numBlocks := inp.size / rate
  let pos := numBlocks * rate
  let mut st := Array.replicate 25 0
  for bIdx in [:numBlocks] do
    st := keccakF (spongeAbsorbBlock st rate inp (bIdx * rate))
  let mut blk := Array.replicate rate 0
  for i in [:(inp.size - pos)] do
    blk := blk.set! i inp[pos + i]!
  blk := blk.set! (inp.size - pos) (blk[inp.size - pos]! ^^^ delim)
  blk := blk.set! (rate - 1) (blk[rate - 1]! ^^^ 0x80)
  st := spongeAbsorbBlock st rate blk 0
  let outBlocks := (outLen + rate - 1) / rate
  let mut out : Array UInt8 := #[]
  for _ in [:outBlocks] do
    st := keccakF st
    for i in [:rate] do
      if out.size < outLen then
        out := out.push ((st[i / 8]! >>> ((i % 8) * 8).toUInt64) &&& 0xFF).toUInt8
  return out

private def sha3_256 (x : Array UInt8) : Array UInt8 := sponge 136 0x06 x 32
private def sha3_512 (x : Array UInt8) : Array UInt8 := sponge 72 0x06 x 64
private def shake128 (x : Array UInt8) (n : Nat) : Array UInt8 := sponge 168 0x1F x n
private def shake256 (x : Array UInt8) (n : Nat) : Array UInt8 := sponge 136 0x1F x n

private def qPure : Nat := 3329

private def bitRev7Pure (x : Nat) : Nat := Id.run do
  let mut r := 0
  let mut v := x
  for _ in [:7] do
    r := r * 2 + v % 2
    v := v / 2
  return r

private def powModPureAux (res cur exp m : Nat) : Nat :=
  if h : exp > 0 then
    let res' := if exp % 2 == 1 then (res * cur) % m else res
    powModPureAux res' ((cur * cur) % m) (exp / 2) m
  else res
termination_by exp

private def powModPure (b e m : Nat) : Nat := powModPureAux 1 (b % m) e m

private def zetasPure : Array Nat := Array.ofFn (n := 128) fun i => powModPure 17 (bitRev7Pure i.val) qPure
private def gammasPure : Array Nat := Array.ofFn (n := 128) fun i => powModPure 17 (2 * bitRev7Pure i.val + 1) qPure

private def nttPure (f0 : Array Nat) : Array Nat := Id.run do
  let mut f := f0
  let mut idx := 1
  for step in [:7] do
    let len := 128 >>> step
    for bIdx in [:128 / len] do
      let start := bIdx * (2 * len)
      let zeta := zetasPure[idx]!
      idx := idx + 1
      for j in [start : start + len] do
        let t := (zeta * f[j + len]!) % qPure
        f := f.set! (j + len) ((f[j]! + qPure - t) % qPure)
        f := f.set! j ((f[j]! + t) % qPure)
  return f

private def invNttPure (f0 : Array Nat) : Array Nat := Id.run do
  let mut f := f0
  let mut idx := 127
  for step in [:7] do
    let len := 2 <<< step
    for bIdx in [:128 / len] do
      let start := bIdx * (2 * len)
      let zeta := zetasPure[idx]!
      idx := idx - 1
      for j in [start : start + len] do
        let t := f[j]!
        f := f.set! j ((t + f[j + len]!) % qPure)
        f := f.set! (j + len) ((zeta * (f[j + len]! + qPure - t)) % qPure)
  return f.map fun x => (x * 3303) % qPure

private def mulNttsPure (f g : Array Nat) : Array Nat := Id.run do
  let mut h := Array.replicate 256 0
  for i in [:128] do
    let a0 := f[2 * i]!
    let a1 := f[2 * i + 1]!
    let b0 := g[2 * i]!
    let b1 := g[2 * i + 1]!
    h := h.set! (2 * i) ((a0 * b0 + a1 * b1 * gammasPure[i]!) % qPure)
    h := h.set! (2 * i + 1) ((a0 * b1 + a1 * b0) % qPure)
  return h

private def negacyclicPure (f g : Array Nat) : Array Nat := Id.run do
  let mut h := Array.replicate 256 0
  for i in [:256] do
    for j in [:256] do
      let p := (f[i]! * g[j]!) % qPure
      let k := i + j
      if k < 256 then
        h := h.set! k ((h[k]! + p) % qPure)
      else
        h := h.set! (k - 256) ((h[k - 256]! + qPure - p) % qPure)
  return h

private def compressPure (d x : Nat) : Nat := (((x <<< d) + 1664) / qPure) % (1 <<< d)
private def decompressPure (d y : Nat) : Nat := (y * qPure + (1 <<< (d - 1))) >>> d

private def sampleNTTPure (rho : Array UInt8) (j i : UInt8) : Array Nat := Id.run do
  let stream := shake128 (rho ++ #[j, i]) 840
  let mut coeffs : Array Nat := #[]
  for b in [:stream.size / 3] do
    if coeffs.size < 256 then
      let idx := b * 3
      let b0 := stream[idx]!.toNat
      let b1 := stream[idx + 1]!.toNat
      let b2 := stream[idx + 2]!.toNat
      let d1 := b0 + 256 * (b1 % 16)
      let d2 := (b1 / 16) + 16 * b2
      if d1 < qPure then coeffs := coeffs.push d1
      if d2 < qPure && coeffs.size < 256 then coeffs := coeffs.push d2
  return coeffs

private def cbd2Pure (sigma : Array UInt8) (n : UInt8) : Array Nat :=
  let buf := shake256 (sigma.push n) 128
  Array.ofFn (n := 256) fun k =>
    let byte := buf[k.val / 2]!.toNat
    let nib := if k.val % 2 == 0 then byte % 16 else byte / 16
    let a := (nib % 2) + ((nib / 2) % 2)
    let b := ((nib / 4) % 2) + ((nib / 8) % 2)
    (a + qPure - b) % qPure

private def encode12 (f : Array Nat) : Array UInt8 := Id.run do
  let mut out : Array UInt8 := #[]
  for i in [:128] do
    let a := f[2 * i]!
    let b := f[2 * i + 1]!
    out := out.push (a % 256).toUInt8
    out := out.push ((a / 256) + 16 * (b % 16)).toUInt8
    out := out.push (b / 16).toUInt8
  return out

private def decode12 (inp : Array UInt8) (off : Nat) : Array Nat :=
  Array.ofFn (n := 256) fun k =>
    let pair := k.val / 2
    let b0 := inp[off + 3 * pair]!.toNat
    let b1 := inp[off + 3 * pair + 1]!.toNat
    let b2 := inp[off + 3 * pair + 2]!.toNat
    if k.val % 2 == 0 then b0 + 256 * (b1 % 16) else (b1 / 16) + 16 * b2

private def checkEkPure (ek : Array UInt8) : Bool :=
  (List.range 3).all fun row =>
    let f := decode12 ek (row * 384)
    (List.range 256).all fun k => f[k]! < qPure

private def polyAddPure (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := 256) fun i => (a[i.val]! + b[i.val]!) % qPure

private def polySubPure (a b : Array Nat) : Array Nat :=
  Array.ofFn (n := 256) fun i => (a[i.val]! + qPure - b[i.val]!) % qPure

private def encodeComp10 (f : Array Nat) : Array UInt8 := Id.run do
  let mut out := Array.replicate 320 0
  for i in [:64] do
    let mut acc : Nat := 0
    for j in [:4] do
      acc := acc + (compressPure 10 f[4 * i + j]! <<< (10 * j))
    for j in [:5] do
      out := out.set! (5 * i + j) ((acc >>> (8 * j)) % 256).toUInt8
  return out

private def decodeDecomp10 (inp : Array UInt8) (off : Nat) : Array Nat :=
  Array.ofFn (n := 256) fun k =>
    let blk := k.val / 4
    let j := k.val % 4
    let acc := (List.range 5).foldl (fun s idx => s + (inp[off + 5 * blk + idx]!.toNat <<< (8 * idx))) 0
    decompressPure 10 ((acc >>> (10 * j)) % 1024)

private def encodeComp4 (f : Array Nat) : Array UInt8 :=
  Array.ofFn (n := 128) fun i =>
    (compressPure 4 f[2 * i.val]! + 16 * compressPure 4 f[2 * i.val + 1]!).toUInt8

private def decodeDecomp4 (inp : Array UInt8) (off : Nat) : Array Nat :=
  Array.ofFn (n := 256) fun k =>
    let b := inp[off + k.val / 2]!.toNat
    decompressPure 4 (if k.val % 2 == 0 then b % 16 else b / 16)

private def encodeComp1 (f : Array Nat) : Array UInt8 :=
  Array.ofFn (n := 32) fun i =>
    ((List.range 8).foldl (fun acc j => acc + (compressPure 1 f[8 * i.val + j]! <<< j)) 0).toUInt8

private def decodeDecomp1 (inp : Array UInt8) (off : Nat) : Array Nat :=
  Array.ofFn (n := 256) fun k =>
    decompressPure 1 ((inp[off + k.val / 8]!.toNat >>> (k.val % 8)) % 2)

private def kpkeKeyGenPure (d : Array UInt8) : Array UInt8 × Array UInt8 := Id.run do
  let g := sha3_512 (d.push 3)
  let rho := g.extract 0 32
  let sigma := g.extract 32 64
  let mut sHat : Array (Array Nat) := #[]
  let mut eHat : Array (Array Nat) := #[]
  for i in [:3] do
    sHat := sHat.push (nttPure (cbd2Pure sigma i.toUInt8))
    eHat := eHat.push (nttPure (cbd2Pure sigma (i + 3).toUInt8))
  let mut ek := #[]
  let mut dk := #[]
  for i in [:3] do
    let mut t := eHat[i]!
    for j in [:3] do
      t := polyAddPure t (mulNttsPure (sampleNTTPure rho j.toUInt8 i.toUInt8) sHat[j]!)
    ek := ek ++ encode12 t
    dk := dk ++ encode12 sHat[i]!
  return (ek ++ rho, dk)

private def kpkeEncryptPure (ek m r : Array UInt8) : Array UInt8 := Id.run do
  let rho := ek.extract 1152 1184
  let mut tHat : Array (Array Nat) := #[]
  for i in [:3] do tHat := tHat.push (decode12 ek (384 * i))
  let mut yHat : Array (Array Nat) := #[]
  let mut e1 : Array (Array Nat) := #[]
  for i in [:3] do
    yHat := yHat.push (nttPure (cbd2Pure r i.toUInt8))
    e1 := e1.push (cbd2Pure r (i + 3).toUInt8)
  let e2 := cbd2Pure r 6
  let mut ct := #[]
  for i in [:3] do
    let mut acc := Array.replicate 256 0
    for j in [:3] do
      acc := polyAddPure acc (mulNttsPure (sampleNTTPure rho i.toUInt8 j.toUInt8) yHat[j]!)
    ct := ct ++ encodeComp10 (polyAddPure (invNttPure acc) e1[i]!)
  let mut vAcc := Array.replicate 256 0
  for i in [:3] do
    vAcc := polyAddPure vAcc (mulNttsPure tHat[i]! yHat[i]!)
  let mu := decodeDecomp1 m 0
  return ct ++ encodeComp4 (polyAddPure (polyAddPure (invNttPure vAcc) e2) mu)

private def kpkeDecryptPure (dk ct : Array UInt8) : Array UInt8 := Id.run do
  let mut wAcc := Array.replicate 256 0
  for i in [:3] do
    let u := decodeDecomp10 ct (320 * i)
    wAcc := polyAddPure wAcc (mulNttsPure (decode12 dk (384 * i)) (nttPure u))
  let v := decodeDecomp4 ct 960
  return encodeComp1 (polySubPure v (invNttPure wAcc))

private def kemKeyGenPure (d z : Array UInt8) : Array UInt8 × Array UInt8 :=
  let (ek, dkPke) := kpkeKeyGenPure d
  (ek, dkPke ++ ek ++ sha3_256 ek ++ z)

private def kemEncapsPure (ek m : Array UInt8) : Option (Array UInt8 × Array UInt8) :=
  if ek.size != 1184 || !checkEkPure ek then none
  else
    let kr := sha3_512 (m ++ sha3_256 ek)
    some (kr.extract 0 32, kpkeEncryptPure ek m (kr.extract 32 64))

private def kemDecapsPure (dk ct : Array UInt8) : Option (Array UInt8) :=
  let dkPke := dk.extract 0 1152
  let ekPke := dk.extract 1152 2336
  let h := dk.extract 2336 2368
  let z := dk.extract 2368 2400
  if sha3_256 ekPke != h then none
  else
    let m' := kpkeDecryptPure dkPke ct
    let kr' := sha3_512 (m' ++ h)
    let kBar := shake256 (z ++ ct) 32
    let ct' := kpkeEncryptPure ekPke m' (kr'.extract 32 64)
    some (if ct == ct' then kr'.extract 0 32 else kBar)

private def bytesToHex (bs : Array UInt8) : String :=
  let hex := "0123456789abcdef".toList
  String.ofList <| bs.toList.flatMap fun b => [hex[b.toNat / 16]!, hex[b.toNat % 16]!]

-- Exhaustive compression round-trip and NTT ring multiplication checks
#guard (List.range 2).all fun y => compressPure 1 (decompressPure 1 y) == y
#guard (List.range 16).all fun y => compressPure 4 (decompressPure 4 y) == y
#guard (List.range 1024).all fun y => compressPure 10 (decompressPure 10 y) == y

#guard
  let f := sampleF.toArray
  let g := sampleG.toArray
  (nttPure f).toList.take 8 == [96, 510, 2417, 2049, 2528, 533, 985, 891] &&
  invNttPure (nttPure f) == f &&
  invNttPure (mulNttsPure (nttPure f) (nttPure g)) == negacyclicPure f g

-- SHA3-256("") NIST empty-input check
#guard bytesToHex (sha3_256 #[]) ==
  "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"

-- OpenSSL 3.5.9 FIPS 203 ML-KEM-768 KAT (`d = 0..31`, `z = 32..63`, `m = 64..95`)
private def katD : Array UInt8 := Array.ofFn (n := 32) fun i => i.val.toUInt8
private def katZ : Array UInt8 := Array.ofFn (n := 32) fun i => (32 + i.val).toUInt8
private def katM : Array UInt8 := Array.ofFn (n := 32) fun i => (64 + i.val).toUInt8

#guard
  let (ek, dk) := kemKeyGenPure katD katZ
  let (k1, ct) := (kemEncapsPure ek katM).get!
  let k2 := (kemDecapsPure dk ct).get!
  let ctBad := ct.set! 0 (ct[0]! ^^^ 1)
  let kRej := (kemDecapsPure dk ctBad).get!
  let ekBad := (ek.set! 0 0xFF).set! 1 ((ek[1]! &&& 0xF0) ||| 0x0F)
  let dkBad := dk.set! 2336 (dk[2336]! ^^^ 1)
  bytesToHex (ek.extract 0 16) == "298aa10d423c8dda069d02bc59e6cdf0" &&
  bytesToHex (ek.extract 1168 1184) == "1ea893c3e2cb32da8bc342fa4dea0578" &&
  bytesToHex (sha3_256 ek) == "a24e16d8f8f9383a95b77050f4d9fd2f5733eec1d63ef3c23ebf9918173669a7" &&
  bytesToHex (sha3_256 dk) == "1149f17c3c4ac6ab1e3e2d9d8bd0171355ac0fa31bb8855c48ceade874c0864b" &&
  bytesToHex (ct.extract 0 16) == "695a60d9c79f08343ed9ff5802582063" &&
  bytesToHex (ct.extract 1072 1088) == "e6dfd5c74d462e7e790bb9ef3cee1461" &&
  bytesToHex (sha3_256 ct) == "b4cfbd24cef67afd3764276c6980e0f88f8e9ca57f59b7f12fe1a9c1e72f4710" &&
  bytesToHex k1 == "9cddd089ffe70e3996e76f7c8d06746df34d07e8657bc0fcf2bb0e1c3084aea1" &&
  k1 == k2 &&
  bytesToHex kRej == "dcfc80c6db46ff7028e3a4398651c063ae7a42c107a6dc8cb07141861698ab92" &&
  kRej != k1 &&
  (kemEncapsPure ekBad katM).isNone &&
  (kemDecapsPure dkBad ct).isNone

-- Second independent seed round-trip check
#guard
  let d2 : Array UInt8 := Array.ofFn (n := 32) fun i => ((i.val * 3 + 7) % 256).toUInt8
  let z2 : Array UInt8 := Array.ofFn (n := 32) fun i => ((i.val * 5 + 13) % 256).toUInt8
  let m2 : Array UInt8 := Array.ofFn (n := 32) fun i => ((i.val * 11 + 19) % 256).toUInt8
  let (ek2, dk2) := kemKeyGenPure d2 z2
  let (kEnc2, ct2) := (kemEncapsPure ek2 m2).get!
  let kDec2 := (kemDecapsPure dk2 ct2).get!
  let kRej2 := (kemDecapsPure dk2 (ct2.set! 100 (ct2[100]! ^^^ 0x80))).get!
  kEnc2 == kDec2 && kRej2 != kEnc2

/-! ## Constant-time Millipede callers and refusal tests -/

set_option mp.constantTime true

-- Constant-time arithmetic, Montgomery round-trip, and compression check caller.
public mp def ctArithCompressCheck (x y : Secret UInt64)
    requires x < q ∧ y < q : Secret UInt64 := do
  let s := addQ x y
  let d := subQ s y
  let b := barrettReduce d
  let xRed := condSubQ b
  let xMont := toMont xRed
  let xSq := montMul xMont x
  let xRed2 := montReduce xSq
  let xBack := fromMont xRed2
  let c := compressD 4 xBack
  let out := decompressD 4 c
  return out

-- Constant-time polynomial NTT, pointwise multiply, inverse NTT, and addition check caller.
public mp def ctPolyNttCheck (f g : &mut Poly Secrecy.secret)
    (tmp out : &mut Poly Secrecy.secret)
    requires PolyBound f ∧ PolyBound g : Unit := do
  ntt (&mut f)
  ntt (&mut g)
  mulNtts (&f) (&g) (&mut tmp)
  invNtt (&mut tmp)
  polyAdd (&tmp) (&f) (&mut out)

-- Constant-time full ML-KEM-768 KeyGen, Encaps, Decaps round-trip integration caller.
public mp def ctKemRoundTripTest (d z m : &Arr (Secret UInt8) 32)
    (ekOut : &mut Arr UInt8 1184) (dkBuf : &mut Arr (Secret UInt8) 2400)
    (ctOut : &mut Arr UInt8 1088) (kEnc kDec : &mut Arr (Secret UInt8) 32) : Secret UInt8 := do
  mlKemKeyGenInternal (&d) (&z) (&mut ekOut) (&mut dkBuf)
  let _ := mlKemEncapsInternal (&ekOut) (&m) (&mut kEnc) (&mut ctOut)
  let _ := mlKemDecapsInternal (&dkBuf) (&ctOut) (&mut kDec)
  let mut diff : Secret UInt8 := 0
  for i in 0...<32 do
    diff := diff ||| (kEnc[i] ^^^ kDec[i])
  return diff

-- Constant-time caller exercising modulus rejection and tampered ciphertext rejection.
public mp def ctKemRejectionTest (ek : &mut Arr UInt8 1184) (dk : &Arr (Secret UInt8) 2400)
    (m : &Arr (Secret UInt8) 32) (ct : &mut Arr UInt8 1088)
    (kTmp kRej : &mut Arr (Secret UInt8) 32) : Bool := do
  let okValid := mlKemEncapsInternal (&ek) (&m) (&mut kTmp) (&mut ct)
  ct[0] := ct[0] ^^^ 1
  let okRej := mlKemDecapsInternal (&dk) (&ct) (&mut kRej)
  ek[0] := 0xFF
  ek[1] := (ek[1] &&& 0xF0) ||| 0x0F
  let okBadEk := mlKemEncapsInternal (&ek) (&m) (&mut kTmp) (&mut ct)
  return okValid && okRej && !okBadEk

/--
error: `Millipede.Tests.CryptoMlKem.badSecretBranch` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs in
public mp def badSecretBranch (x : Secret UInt64) : Secret UInt64 := do
  if x == 0 then return 1 else return 2

/--
error: `Millipede.Tests.CryptoMlKem.badSecretIndex` is checked in constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend on a secret
-/
#guard_msgs in
public mp def badSecretIndex (arr : &Arr UInt64 4) (i : Secret usize) : Secret UInt64 :=
  arr[i]

/--
error: in `Millipede.Tests.CryptoMlKem.badSecretLeak`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs in
public mp def badSecretLeak (x : Secret UInt64) : UInt64 := x

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

mp unit

end Millipede.Tests.CryptoMlKem
