module

public import Millipede.Examples.Poly1305

/-!
# The ChaCha20-Poly1305 AEAD

This module joins the ChaCha20 block function of `Millipede/Examples/CtA.lean` and the Poly1305 of
`Millipede/Examples/Poly1305.lean` into the AEAD construction of RFC 8439, section 2.8. `aeadSeal`
encrypts a secret plaintext into a caller's buffer through a write cursor and appends the tag, and
`aeadOpen` checks a tag in constant time and decrypts into a caller's slice only when it holds,
so a failed check leaves the slice as it was.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Aead

open Millipede Millipede.Lib Millipede.Examples.Ct

/-- The longest message and the longest additional data, the payload of a TLS record. -/
public abbrev maxLen : Nat := 16384

-- The eight words of a key, each a secret little-endian field of four bytes.
mp def keyWords (key : &Arr (Secret LE4) 8) (kw : &mut Arr (Secret UInt64) 8) : Unit := do
  for i in 0...<8 do
    kw[i] := le32 key[i]

-- The three words of a nonce, each a little-endian field of four bytes.
mp def nonceWords (nonce : &Arr LE4 3) (nw : &mut Arr UInt64 3) : Unit := do
  for i in 0...<3 do
    nw[i] := LE4.get nonce[i]

-- The block of the key stream at the block counter `counter`.
mp def keyBlock (kw : &Arr (Secret UInt64) 8) (counter : UInt64) (nw : &Arr UInt64 3)
    (ks : &mut Arr (Secret UInt64) 16) : Unit := do
  let mut st : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chachaState (&kw) counter (&nw) (&mut st)
  chachaBlock (&st) (&mut ks)

-- The byte `i % 64` of the block of the key stream `ks`.
set_option mp.autoProve false in
mp def inline streamByte (ks : &Arr (Secret UInt64) 16) (i : usize) requires i < 65536 :
    Secret UInt8 :=
  ((ks[i % 64 / 4] >>> ((i % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove streamByte by
  intro ks i
  vcgen [streamByte]
  all_goals simp_all [streamByte.Post, Scalar.toNat, and_255_lt, sizeMax]
  all_goals omega

-- The byte `x` of a ciphertext, released, since encryption is what makes it public, written
-- through `w`.
mp def putCipher (w : &mut Writer UInt8) (x : Secret UInt8) requires w.pos < w.end
    ensures w'.pos = w.pos + 1 : Unit := do
  w.put (declassify x)

-- The ciphertext of `src` from block counter one, written through `w` by `putCipher`.
set_option mp.autoProve false in
mp def encryptTo (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[Secret UInt8])
    (w : &mut Writer UInt8) requires src.len ≤ maxLen ∧ w.pos + src.len ≤ w.end
    ensures w'.pos = w.pos + src.len : Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<min src.len maxLen do
    if i % 64 == 0 then
      keyBlock (&kw) (i / 64 + 1).toUInt64 (&nw) (&mut ks)
    putCipher (&mut w) (src[i] ^^^ streamByte (&ks) i)

mp prove encryptTo by
  intro kw nw src w_data w
  -- the writer's position is the number of bytes of `src` the loop has passed
  vcgen [encryptTo, encryptTo.Pre, encryptTo.Post] invariants
    · fun pref _ (s : Option Empty × Arr UInt8 w_data.len × Window w.lo w.hi × Arr UInt64 16) =>
        s.2.2.1.lo = w.lo + min pref.length src.len ∧ s.2.2.1.hi = w.hi
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [keyBlock.Pre, streamByte.Pre, putCipher.Pre, putCipher.Post,
    Range.toList, sizeMax]
  all_goals grind [encryptTo.Pre, encryptTo.Post]

-- The plaintext of `src` from block counter one, written through `w`, which stays secret.
set_option mp.autoProve false in
mp def decryptTo (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[UInt8])
    (w : &mut Writer (Secret UInt8)) requires src.len ≤ maxLen ∧ w.pos + src.len ≤ w.end
    ensures w'.pos = w.pos + src.len : Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<min src.len maxLen do
    if i % 64 == 0 then
      keyBlock (&kw) (i / 64 + 1).toUInt64 (&nw) (&mut ks)
    w.put (src[i] ^^^ streamByte (&ks) i)

mp prove decryptTo by
  intro kw nw src w_data w
  -- the writer's position is the number of bytes of `src` the loop has passed
  vcgen [decryptTo, decryptTo.Pre, decryptTo.Post] invariants
    · fun pref _ (s : Option Empty × Arr UInt8 w_data.len × Window w.lo w.hi × Arr UInt64 16) =>
        s.2.2.1.lo = w.lo + min pref.length src.len ∧ s.2.2.1.hi = w.hi
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [keyBlock.Pre, streamByte.Pre, Range.toList, sizeMax]
  all_goals grind [decryptTo.Pre, decryptTo.Post]

-- The tag of the ciphertext `ct` with the additional data `aad`, as four words of 32 bits: the
-- Poly1305 of both, each padded to 16 bytes, and of their lengths as little-endian fields of eight
-- bytes, under the one-time key of block counter zero.
mp def macTag (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (aad ct : &[UInt8])
    (tag : &mut Arr (Secret UInt64) 4) requires aad.len ≤ maxLen ∧ ct.len ≤ maxLen : Unit := do
  let mut otk : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  keyBlock (&kw) 0 (&nw) (&mut otk)
  let mut st : Poly := ⟨#v[0, 0, 0, 0, 0], #v[0, 0, 0, 0, 0], #v[0, 0, 0, 0]⟩
  polyInit (&otk) (&mut st)
  polyPadded (&mut st) aad
  polyPadded (&mut st) ct
  let a := LE8.of aad.len.toUInt64
  let c := LE8.of ct.len.toUInt64
  let lens : Arr UInt8 16 := #v[a.bytes[0], a.bytes[1], a.bytes[2], a.bytes[3], a.bytes[4],
    a.bytes[5], a.bytes[6], a.bytes[7], c.bytes[0], c.bytes[1], c.bytes[2], c.bytes[3],
    c.bytes[4], c.bytes[5], c.bytes[6], c.bytes[7]]
  polyPadded (&mut st) (&lens)
  polyFinish (&st) (&mut tag)

-- The low 32 bits of `x` as four little-endian bytes into `w`.
mp def putWord (w : &mut Writer UInt8) (x : UInt64) requires w.pos + 4 ≤ w.end
    ensures w'.pos = w.pos + 4 : Unit := do
  let f := LE4.of (x &&& 0xffffffff)
  w.put f.bytes[0]
  w.put f.bytes[1]
  w.put f.bytes[2]
  w.put f.bytes[3]

-- The 16 bytes of a tag, released, each word a little-endian field of four bytes.
mp def putTag (w : &mut Writer UInt8) (tag : &Arr (Secret UInt64) 4) requires w.pos + 16 ≤ w.end :
    Unit := do
  putWord (&mut w) (declassify tag[0])
  putWord (&mut w) (declassify tag[1])
  putWord (&mut w) (declassify tag[2])
  putWord (&mut w) (declassify tag[3])

-- Seal `pt` with the additional data `aad` under `key` and `nonce`: write the ciphertext and its
-- tag into `out` and give their length, or `err` when `out` has no room or an input is too long.
mp def aeadSeal (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8]) : Result Unit usize := do
  let n := pt.len
  if maxLen < aad.len || maxLen < n then return err ()
  if out.len < 16 then return err ()
  if out.len - 16 < n then return err ()
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nonce) (&mut nw)
  let mut w := out.writer
  encryptTo (&kw) (&nw) pt (&mut w)
  let mut tag : Arr (Secret UInt64) 4 := #v[0, 0, 0, 0]
  macTag (&kw) (&nw) aad (&out[0...<n]) (&mut tag)
  putTag (&mut w) (&tag)
  return ok w.pos

-- All ones when the difference `diff` of two tags is zero, and zero otherwise, released, since
-- whether a tag holds is what opening shows.
mp def tagHolds (diff : Secret UInt64) : UInt64 := declassify (ctIsZero diff)

-- Open the ciphertext `ct` with the additional data `aad` and the 16 bytes of the tag `received`
-- under `key` and `nonce`: when the tag is the ciphertext's, write the plaintext into the first
-- `ct.len` elements of `out` and give its length, and otherwise give `err` and leave `out` as it
-- was. The tags are compared in constant time, and only whether they are equal is released.
mp def atomic aeadOpen (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (ct : &[UInt8]) (received : &[UInt8]) (out : &mut [Secret UInt8]) : Result Unit usize := do
  if maxLen < aad.len || maxLen < ct.len then return err ()
  if out.len < ct.len || received.len != 16 then return err ()
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nonce) (&mut nw)
  let mut tag : Arr (Secret UInt64) 4 := #v[0, 0, 0, 0]
  macTag (&kw) (&nw) aad ct (&mut tag)
  let mut diff := 0
  for k in 0...<4 do
    diff := diff ||| (tag[k] ^^^ wordAt received (k * 4))
  if tagHolds diff == 0 then return err ()
  let mut w := out.writer
  decryptTo (&kw) (&nw) ct (&mut w)
  return ok ct.len

end Millipede.Examples.Aead

mp unit
