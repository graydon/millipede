module

public import Millipede.Meta
public import Millipede.Examples.CtA
public import Millipede.Examples.Rfc7693

/-!
# BLAKE2s

This module computes BLAKE2s, the hash of RFC 7693 with 32-bit words, in constant-time mode. A
word is held in a `UInt64` below `2^32`, as in ChaCha20 of `Examples/CtA.lean`, whose rotation
`rotl32` it calls. The functions are generic over a label of secrecy, so one hash serves public
data, such as a transcript, and secret data, such as a key.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Blake2s

open Millipede Millipede.Examples.Ct

variable {ℓ : Secrecy}

/-- The longest message the hash takes from a slice, the largest datagram of UDP. -/
public abbrev maxLen : Nat := 65536

/-- A byte masked to its low four bits is below 16, the obligation of an index into a block. -/
@[grind .] public theorem toNat_and_15_lt (x : UInt8) : (x &&& 15).toNat < 16 :=
  Nat.lt_of_le_of_lt (UInt8.toNat_and x 15 ▸ Nat.and_le_right) (by decide)

/-- The message schedule of RFC 7693, row after row, computed at elaboration. -/
mp table sigmaTab : Arr UInt8 160 := Arr.ofFn fun i => (Rfc7693.sched (i / 16) (i % 16)).toUInt8

-- The mixing function G on the words `a`, `b`, `c` and `d` of `v` with the message words `x` and
-- `y`, which reads the four words, computes, and writes them back in that order.
mp def mix (v : &mut Arr (Labeled ℓ UInt64) 16) (a b c d : usize) (x y : Labeled ℓ UInt64)
    requires a < 16 ∧ b < 16 ∧ c < 16 ∧ d < 16 : Unit := do
  let mut va := v[a]
  let mut vb := v[b]
  let mut vc := v[c]
  let mut vd := v[d]
  va := (va +% vb +% x) &&& 0xffffffff
  vd := rotl32 (vd ^^^ va) 16
  vc := (vc +% vd) &&& 0xffffffff
  vb := rotl32 (vb ^^^ vc) 20
  va := (va +% vb +% y) &&& 0xffffffff
  vd := rotl32 (vd ^^^ va) 24
  vc := (vc +% vd) &&& 0xffffffff
  vb := rotl32 (vb ^^^ vc) 25
  v[a] := va
  v[b] := vb
  v[c] := vc
  v[d] := vd

-- Round `r` of the compression of the block `m` into the working vector `v`, which reads the
-- message words in the order of row `r` of the schedule `sig`.
set_option mp.autoProve false in
mp def round (v : &mut Arr (Labeled ℓ UInt64) 16) (m : &Arr (Labeled ℓ UInt64) 16)
    (sig : &Arr UInt8 160) (r : usize) requires r < 10 : Unit := do
  let s := r * 16
  mix (&mut v) 0 4 8 12 m[(sig[s] &&& 15).toUsize] m[(sig[s + 1] &&& 15).toUsize]
  mix (&mut v) 1 5 9 13 m[(sig[s + 2] &&& 15).toUsize] m[(sig[s + 3] &&& 15).toUsize]
  mix (&mut v) 2 6 10 14 m[(sig[s + 4] &&& 15).toUsize] m[(sig[s + 5] &&& 15).toUsize]
  mix (&mut v) 3 7 11 15 m[(sig[s + 6] &&& 15).toUsize] m[(sig[s + 7] &&& 15).toUsize]
  mix (&mut v) 0 5 10 15 m[(sig[s + 8] &&& 15).toUsize] m[(sig[s + 9] &&& 15).toUsize]
  mix (&mut v) 1 6 11 12 m[(sig[s + 10] &&& 15).toUsize] m[(sig[s + 11] &&& 15).toUsize]
  mix (&mut v) 2 7 8 13 m[(sig[s + 12] &&& 15).toUsize] m[(sig[s + 13] &&& 15).toUsize]
  mix (&mut v) 3 4 9 14 m[(sig[s + 14] &&& 15).toUsize] m[(sig[s + 15] &&& 15).toUsize]

mp prove round by
  mp_vcgen
  -- each index into the block is masked below 16, and the rest is arithmetic on `r`
  all_goals first
    | exact toNat_and_15_lt _
    | (rename_i h; exact absurd (toNat_and_15_lt _) h)
    | (simp_all [mix.Pre, round.Post, round.Pre, Scalar.toNat, Scalar.bound, sizeMax]; try omega)

-- The compression function F of the state `h` with the block `m`, after `t` bytes in all, the
-- last block when `last` holds.
mp def compress (h : &mut Arr (Labeled ℓ UInt64) 8) (m : &Arr (Labeled ℓ UInt64) 16)
    (sig : &Arr UInt8 160) (t : UInt64) (last : Bool) : Unit := do
  let mut v : Arr (Labeled ℓ UInt64) 16 := #v[h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F ^^^ (t &&& 0xffffffff),
    0x9B05688C ^^^ (t >>> 32), 0x1F83D9AB, 0x5BE0CD19]
  if last then v[14] := 0x1F83D9AB ^^^ 0xffffffff
  for r in 0...<10 do
    round (&mut v) (&m) (&sig) r
  for i in 0...<8 do
    h[i] := h[i] ^^^ v[i] ^^^ v[i + 8]

-- The byte at position `p` of the message that is the first `headLen` bytes of `head` followed by
-- `tail`, or zero past its end.
mp def msgByte (head : &Arr (Labeled ℓ UInt8) 128) (headLen : usize) (tail : &[Labeled ℓ UInt8])
    (p : usize) requires headLen ≤ 128 : Labeled ℓ UInt8 :=
  if p < headLen then head[p] else if p - headLen < tail.len then tail[p - headLen] else 0

-- The sixteen little-endian words of the block of the message from byte `off`.
mp def loadBlock (m : &mut Arr (Labeled ℓ UInt64) 16) (head : &Arr (Labeled ℓ UInt8) 128)
    (headLen : usize) (tail : &[Labeled ℓ UInt8]) (off : usize)
    requires headLen ≤ 128 ∧ off ≤ 2 ^ 20 : Unit := do
  for k in 0...<16 do
    let p := off + k * 4
    let b0 := msgByte (&head) headLen tail p
    let b1 := msgByte (&head) headLen tail (p + 1)
    let b2 := msgByte (&head) headLen tail (p + 2)
    let b3 := msgByte (&head) headLen tail (p + 3)
    m[k] := b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)

-- The state after BLAKE2s of the message that is the first `headLen` bytes of `head` followed by
-- `tail`, from the initialisation vector with the parameter word `param` added into its first
-- word. The output is the state's words, and the caller cuts as many bytes from them as it asks.
set_option mp.autoProve false in
mp def hashInto (param : UInt64) (head : &Arr (Labeled ℓ UInt8) 128) (headLen : usize)
    (tail : &[Labeled ℓ UInt8]) (h : &mut Arr (Labeled ℓ UInt64) 8)
    requires headLen ≤ 128 ∧ tail.len ≤ maxLen : Unit := do
  h[0] := 0x6A09E667 ^^^ param
  h[1] := 0xBB67AE85
  h[2] := 0x3C6EF372
  h[3] := 0xA54FF53A
  h[4] := 0x510E527F
  h[5] := 0x9B05688C
  h[6] := 0x1F83D9AB
  h[7] := 0x5BE0CD19
  let sig := sigmaTab.make ()
  let n := headLen + tail.len
  let count : usize := if n == 0 then 1 else (n + 63) / 64
  let mut m : Arr (Labeled ℓ UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for j in 0...<min count 1027 invariant _ _ => True do
    loadBlock (&mut m) (&head) headLen tail (j * 64)
    let last := j + 1 == count
    let t := if last then n else (j + 1) * 64
    compress (&mut h) (&m) (&sig) t.toUInt64 last

mp prove hashInto by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- each block's offset is below the message's length plus a block, which bounds the counts
  all_goals simp_all [hashInto.Pre, hashInto.Post, sigmaTab.make.Pre, loadBlock.Pre, compress.Pre,
    Range.toList, sizeMax, maxLen, Slice.len]
  all_goals omega

-- The 32 bytes of the words of `h`, each little-endian.
set_option mp.autoProve false in
mp def putHash (h : &Arr (Labeled ℓ UInt64) 8) (out : &mut Arr (Labeled ℓ UInt8) 32) : Unit := do
  for i in 0...<32 invariant _ _ => True do
    out[i] := ((h[i / 4] >>> ((i % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove putHash by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  -- the byte cut from a word is below 256, and the shift below 64
  all_goals simp_all [putHash.Post, UInt64.toNat_and, Lib.and_255_lt, Range.toList, sizeMax]
  all_goals omega

/-- A block of zero bytes and another, the head of a message before it is filled. -/
mp table zeroHead : Arr UInt8 128 := Arr.ofFn fun _ => 0

-- BLAKE2s of `data` with the key `key`, which may be empty, into `out`, whose length from 1 to 32
-- is the length of the hash. A key longer than 32 bytes, an output of another length or more
-- than `maxLen` bytes of data give `err`.
mp def blake2s (key : &[Labeled ℓ UInt8]) (data : &[Labeled ℓ UInt8])
    (out : &mut [Labeled ℓ UInt8]) : Result Unit Unit := do
  if 32 < key.len || out.len == 0 || 32 < out.len || maxLen < data.len then return err ()
  let mut head : Arr (Labeled ℓ UInt8) 128 := zeroHead.make ()
  for i in 0...<min key.len 32 do
    head[i] := key[i]
  let headLen : usize := if key.len == 0 then 0 else 64
  let mut h : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto (0x01010000 ||| (key.len.toUInt64 <<< 8) ||| out.len.toUInt64) (&head) headLen data
    (&mut h)
  let mut full : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  putHash (&h) (&mut full)
  for i in 0...<min out.len 32 do
    out[i] := full[i]
  return ok ()

-- The hash of WireGuard: BLAKE2s of `data` without a key, 32 bytes into `out`.
mp def hash (data : &[Labeled ℓ UInt8]) (out : &mut Arr (Labeled ℓ UInt8) 32)
    requires data.len ≤ maxLen : Unit := do
  let head : Arr (Labeled ℓ UInt8) 128 := zeroHead.make ()
  let mut h : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto 0x01010020 (&head) 0 data (&mut h)
  putHash (&h) (&mut out)

-- The step of a transcript hash: `h` becomes the hash of `h` followed by `data`.
mp def mixHash (h : &mut Arr (Labeled ℓ UInt8) 32) (data : &[Labeled ℓ UInt8])
    requires data.len ≤ maxLen : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) 128 := zeroHead.make ()
  for i in 0...<32 do
    head[i] := h[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto 0x01010020 (&head) 32 data (&mut st)
  putHash (&st) (&mut h)

-- The MAC of WireGuard: BLAKE2s of `data` with the key `key` of 32 bytes, 16 bytes into `out`.
mp def mac (key : &Arr (Labeled ℓ UInt8) 32) (data : &[Labeled ℓ UInt8])
    (out : &mut Arr (Labeled ℓ UInt8) 16) requires data.len ≤ maxLen : Unit := do
  let mut head : Arr (Labeled ℓ UInt8) 128 := zeroHead.make ()
  for i in 0...<32 do
    head[i] := key[i]
  let mut st : Arr (Labeled ℓ UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  hashInto 0x01012010 (&head) 64 data (&mut st)
  let mut full : Arr (Labeled ℓ UInt8) 32 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  putHash (&st) (&mut full)
  for i in 0...<16 do
    out[i] := full[i]

end Millipede.Examples.Blake2s

mp unit
