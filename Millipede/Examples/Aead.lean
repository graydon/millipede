module

public import Millipede.Examples.Poly1305
public import Millipede.Examples.AeadFacts

/-!
# The ChaCha20-Poly1305 AEAD

This module joins the ChaCha20 block function of `Millipede/Examples/CtA.lean` and the Poly1305 of
`Millipede/Examples/Poly1305.lean` into the AEAD construction of RFC 8439, section 2.8. `aeadSeal`
encrypts a secret plaintext into a caller's buffer through a write cursor and appends the tag, and
`aeadOpen` checks a tag in constant time and decrypts into a caller's slice only when it holds,
so a failed check leaves the slice as it was.

The contracts state the functions of `Millipede/Examples/Rfc8439.lean`. `aeadSeal` writes
`Rfc8439.aeadSeal` of the bytes of the key and the nonce, the additional data and the plaintext.
`aeadOpen` gives `ok` with the plaintext of `Rfc8439.aeadOpen`, and gives `err` only for an input
too long, an output too short, a tag not of 16 bytes, or a tag that `Rfc8439.aeadOpen` rejects.
`Millipede/Examples/AeadProof.lean` proves that a sealed message opens to its plaintext.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Aead

open Millipede Millipede.Lib Millipede.Examples.Ct
open Millipede.Examples.Rfc8439 (serialize blockOf stateOf encryptWords streamBlock Encrypted)

/-- The longest message and the longest additional data, the payload of a TLS record. -/
public abbrev maxLen : Nat := 16384

-- The eight words of a key, each a secret little-endian field of four bytes.
set_option mp.autoProve false in
mp def keyWords (key : &Arr (Secret LE4) 8) (kw : &mut Arr (Secret UInt64) 8)
    ensures ∀ j (h : j < 8), kw'[j].toNat = decodeLE key[j].bytes.toList : Unit := do
  for i in 0...<8 invariant pref _ =>
      ∀ j (h : j < 8), j < pref.length → kw'[j].toNat = decodeLE key[j].bytes.toList do
    kw[i] := le32 key[i]

mp prove keyWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  -- the word at `i` is new, and the words before it are as they were
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; exact ‹le32.Post _ _›.1
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [keyWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [le32.Pre]
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

-- The three words of a nonce, each a little-endian field of four bytes.
set_option mp.autoProve false in
mp def nonceWords (nonce : &Arr LE4 3) (nw : &mut Arr UInt64 3)
    ensures ∀ j (h : j < 3), nw'[j].toNat = decodeLE nonce[j].bytes.toList : Unit := do
  for i in 0...<3 invariant pref _ =>
      ∀ j (h : j < 3), j < pref.length → nw'[j].toNat = decodeLE nonce[j].bytes.toList do
    nw[i] := LE4.get nonce[i]

mp prove nonceWords by
  mp_vcgen
  mp_case loop_entry => simp_all
  -- the word at `i` is new, and the words before it are as they were
  mp_case loop_step =>
    first
      | intro j hj hl
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [List.length_append, List.length_singleton] at hl
        rw [Vector.getElem_set]
        split
        · subst_vars; exact ‹LE4.get.Post _ _›.1
        · exact hinv j hj (by omega)
      | (exfalso; simp_all)
  mp_case loop_exit =>
    simp only [nonceWords.Post, length_range_usize] at *
    exact fun j hj => hinv j hj hj
  all_goals simp_all [LE4.get.Pre]
  all_goals (have := Range.split_usize ‹_ = _ ++ _ :: _›; omega)

-- The block of the key stream at the block counter `counter`.
set_option mp.autoProve false in
mp def keyBlock (kw : &Arr (Secret UInt64) 8) (counter : UInt64) (nw : &Arr UInt64 3)
    (ks : &mut Arr (Secret UInt64) 16)
    ensures Words (nats kw) → Words (nats nw) →
      nats ks' = blockOf (stateOf (nats kw) counter (nats nw)) : Unit := do
  let mut st : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chachaState (&kw) counter (&nw) (&mut st)
  chachaBlock (&st) (&mut ks)

mp prove keyBlock by
  intro kw counter nw ks
  vcgen [keyBlock]
  all_goals simp_all [keyBlock.Post, chachaState.Post, chachaBlock.Post, chachaState.Pre,
    chachaBlock.Pre]
  -- the state of words is a list of words, so the block function's contract applies
  all_goals exact fun hk hn => by apply_assumption; exact Rfc8439.words_stateOf hk hn _

-- The byte `i % 64` of the block of the key stream `ks`.
set_option mp.autoProve false in
mp def inline streamByte (ks : &Arr (Secret UInt64) 16) (i : usize)
    ensures result = (serialize (nats ks)).getD (i % 64) 0 : Secret UInt8 :=
  ((ks[i % 64 / 4] >>> ((i % 4).toUInt64 * 8)) &&& 255).toUInt8

mp prove streamByte by
  intro ks i
  vcgen [streamByte]
  all_goals simp_all [streamByte.Post, Scalar.toNat, and_255_lt, sizeMax]
  case vc1 =>
    -- the byte of the word the index falls in, by shifting and masking
    rw [← List.getD_eq_getElem?_getD, Rfc8439.getD_serialize,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 64)]
    exact Rfc8439.byte_of_shift _ _ (Nat.mod_lt _ (by decide))
  all_goals omega

-- The byte `x` of a ciphertext, released, since encryption is what makes it public, written
-- through `w`.
mp def putCipher (w : &mut Writer UInt8) (x : Secret UInt8) requires w.pos < w.end
    ensures w'.pos = w.pos + 1 ∧ w'.written = w.written ++ [x] : Unit := do
  w.put (declassify x)

-- The ciphertext of `src` from block counter one, written through `w` by `putCipher`.
set_option mp.autoProve false in
mp def encryptTo (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[Secret UInt8])
    (w : &mut Writer UInt8) requires src.len ≤ maxLen ∧ w.pos + src.len ≤ w.end
    ensures w'.pos = w.pos + src.len ∧ (Words (nats kw) → Words (nats nw) →
      w'.written = w.written ++ encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat)) :
    Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  -- the bytes before `i` are encrypted, and `ks` holds the block of the key stream of byte `i - 1`
  for i in 0...<min src.len maxLen invariant pref _ =>
      w'.pos = w.pos + min pref.length src.len ∧ w'.end = w.end ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min pref.length src.len) w.written w'.written (nats ks')) do
    if i % 64 == 0 then
      keyBlock (&kw) (i / 64 + 1).toUInt64 (&nw) (&mut ks)
    putCipher (&mut w) (src[i] ^^^ streamByte (&ks) i)

mp prove encryptTo by
  mp_vcgen
  -- the room for each write, then the byte written and the block of the key stream it used
  mp_case loop_step =>
    have := Range.split_usize hsplit
    first
      | rw [Rfc8439.min_range_of_le hsplit (by grind)]; exact hinv
      | obtain ⟨_, _, -⟩ := hinv; grind [encryptTo.Pre]
      | simp only [putCipher.Post, Slice.toList_ofVector, Nat.add_zero, Nat.sub_zero, and_self,
          ite_true, Nat.zero_add] at *
        refine Rfc8439.stream_step hsplit hinv (by grind) (by grind) (fun _hk _hn => ?_)
          ‹streamByte.Post _ _ _› ?_
        · first
            | have := ‹keyBlock.Post _ _ _ _ _ _› _hk _hn
              simp_all
              rw [Nat.mod_eq_of_lt (by simp only [sizeMax] at *; omega)]
            | simp_all
        · simp_all [Slice.toVector, Window.pos]
          obtain ⟨⟨hb1, hb2⟩, -⟩ := ‹(_ ∧ _) ∧ _›
          rwa [hb1] at hb2
  mp_case loop_entry => simp [Rfc8439.encrypted_zero]
  mp_case loop_exit => exact Rfc8439.stream_exit (by grind [encryptTo.Pre]) hinv
  all_goals simp_all [keyBlock.Pre, streamByte.Pre, Range.toList, sizeMax]
  all_goals grind [encryptTo.Pre, putCipher.Pre]

-- The plaintext of `src` from block counter one, written through `w`, which stays secret.
set_option mp.autoProve false in
mp def decryptTo (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (src : &[UInt8])
    (w : &mut Writer (Secret UInt8)) requires src.len ≤ maxLen ∧ w.pos + src.len ≤ w.end
    ensures w'.pos = w.pos + src.len ∧ (Words (nats kw) → Words (nats nw) →
      w'.written = w.written ++ encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat)) :
    Unit := do
  let mut ks : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  -- the bytes before `i` are decrypted, and `ks` holds the block of the key stream of byte `i - 1`
  for i in 0...<min src.len maxLen invariant pref _ =>
      w'.pos = w.pos + min pref.length src.len ∧ w'.end = w.end ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min pref.length src.len) w.written w'.written (nats ks')) do
    if i % 64 == 0 then
      keyBlock (&kw) (i / 64 + 1).toUInt64 (&nw) (&mut ks)
    w.put (src[i] ^^^ streamByte (&ks) i)

mp prove decryptTo by
  mp_vcgen
  -- the room for each write, then the byte written and the block of the key stream it used
  mp_case loop_step =>
    have := Range.split_usize hsplit
    first
      | rw [Rfc8439.min_range_of_le hsplit (by grind)]; exact hinv
      | obtain ⟨_, _, -⟩ := hinv; grind [decryptTo.Pre]
      | refine Rfc8439.stream_step hsplit hinv (by grind) ‹_› (fun _hk _hn => ?_)
          ‹streamByte.Post _ _ _› ?_
        · first
            | have := ‹keyBlock.Post _ _ _ _ _ _› _hk _hn
              simp_all
              rw [Nat.mod_eq_of_lt (by simp only [sizeMax] at *; omega)]
            | simp_all
        · rw [‹x.lo = _ ∧ _›.1]
          simp only [Nat.zero_add]
          rw [written_put]
          simp [Slice.toVector]
  mp_case loop_entry => simp [Rfc8439.encrypted_zero]
  mp_case loop_exit => exact Rfc8439.stream_exit (by grind [decryptTo.Pre]) hinv
  all_goals simp_all [keyBlock.Pre, streamByte.Pre, Range.toList, sizeMax]
  all_goals grind [decryptTo.Pre]

-- The tag of the ciphertext `ct` with the additional data `aad`, as four words of 32 bits: the
-- Poly1305 of both, each padded to 16 bytes, and of their lengths as little-endian fields of eight
-- bytes, under the one-time key of block counter zero.
set_option mp.autoProve false in
mp def macTag (kw : &Arr (Secret UInt64) 8) (nw : &Arr UInt64 3) (aad ct : &[UInt8])
    (tag : &mut Arr (Secret UInt64) 4) requires aad.len ≤ maxLen ∧ ct.len ≤ maxLen
    ensures Words (nats kw) → Words (nats nw) → Words (nats tag') ∧
      serialize (nats tag') = Rfc8439.mac ((serialize (blockOf (stateOf (nats kw) 0 (nats nw)))).take 32)
        (Rfc8439.macData (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)) : Unit := do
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

mp prove macTag by
  mp_vcgen
  mp_case post =>
    first
      | (constructor <;> simp_all [sizeMax, macTag.Pre, maxLen, Slice.len]) <;> omega
      | rename_i otk _ st1 xa ea _ st2 xc ec _ st3 _ ra _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ el _
          st4 _ tg
        simp only [macTag.Post, keyBlock.Post, polyInit.Post, polyPadded.Post, polyFinish.Post,
          LE8.of.Post, Slice.toList_toVector, and_self, ite_true] at *
        intro hk hn
        have hB := h_keyBlock hk hn
        have hBw : Words (nats otk) := hB ▸ Rfc8439.words_blockOf _
        obtain ⟨hR, hA, h0, hr, hpad⟩ := h_polyInit hBw
        obtain ⟨hA1, hr1, hp1', hm1⟩ := h_polyPadded hA hR
        obtain ⟨hA2, hr2, hp2', hm2⟩ := h_polyPadded_2 hA1 (hr1 ▸ hR)
        obtain ⟨hA3, -, hp3', hm3⟩ := h_polyPadded_3 hA2 (hr2 ▸ hr1 ▸ hR)
        have hpw : Words (nats st4.pad) := by
          rw [hp3', hp2', hp1', hpad]
          exact fun x hx => hBw x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
        obtain ⟨htw, htv⟩ := h_polyFinish hA3 hpw
        -- the block of the lengths is their little-endian bytes
        obtain ⟨hla, hlc⟩ := h_pre
        simp only [Slice.len, maxLen] at hla hlc
        have hl : x.toList.map UInt8.toNat = (ra.bytes.toList ++ r.bytes.toList).map UInt8.toNat := by
          rw [el, toList_eight ra.bytes, toList_eight r.bytes]; rfl
        rw [h_of, h_of_2, List.map_append, Rfc8439.map_encodeLE, Rfc8439.map_encodeLE,
          UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hl
        have hxl : x.len = 16 := by
          have := congrArg List.length hl; simp only [List.length_map, List.length_append,
            Rfc8439.length_leBytes] at this; exact this
        -- the accumulator through the three messages
        simp only [Slice.len, ea, ec] at hm1 hm2
        rw [hxl, hl] at hm3
        rw [h0, Nat.zero_mod] at hm1
        rw [hr1, hm1] at hm2
        rw [hr2, hr1, hm2] at hm3
        have hB' : nats otk = blockOf (stateOf (nats kw) 0 (nats nw)) := by simpa using hB
        refine ⟨htw, ?_⟩
        rw [Rfc8439.serialize_eq_leBytes _ htw, htv, ← hB', Rfc8439.mac_words _ hBw,
          Rfc8439.macBlocks_macData, ← hr, show 4 * (nats tg).length = 16 by simp [nats],
          show (2 : Nat) ^ 128 = 256 ^ 16 from rfl, Rfc8439.leBytes_mod, hp3', hp2', hp1', hpad, hm3]
        simp [Rfc8439.pad16]
  all_goals simp_all [keyBlock.Pre, polyInit.Pre, polyPadded.Pre, polyFinish.Pre, LE8.of.Pre,
    macTag.Pre, Slice.len, maxLen, sizeMax]
  all_goals omega

-- The low 32 bits of `x` as four little-endian bytes into `w`.
set_option mp.autoProve false in
mp def putWord (w : &mut Writer UInt8) (x : UInt64) requires w.pos + 4 ≤ w.end
    ensures w'.pos = w.pos + 4 ∧ w'.written = w.written ++ Rfc8439.leBytes 4 x : Unit := do
  let f := LE4.of (x &&& 0xffffffff)
  w.put f.bytes[0]
  w.put f.bytes[1]
  w.put f.bytes[2]
  w.put f.bytes[3]

mp prove putWord by
  mp_vcgen
  mp_case post =>
    first
      | grind [putWord.Pre]
      | simp only [putWord.Post]
        simp_all only [Window.start_lo, Window.start_hi, Nat.zero_add, LE4.of.Post]
        -- the four bytes of the field are the low four bytes of `x`
        have hb := congrArg (List.map UInt8.toNat) ‹Vector.toList r.bytes = _›
        rw [toList_four, Rfc8439.map_encodeLE, UInt64.toNat_and,
          show UInt64.toNat 4294967295 = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          show (2 : Nat) ^ 32 = 256 ^ 4 from rfl, Rfc8439.leBytes_mod] at hb
        refine ⟨⟨trivial, ?_⟩, trivial⟩
        rw [written_put, written_put, written_put, written_put, Slice.toList_toVector, ← hb]
        simp
  all_goals simp_all [putWord.Pre, LE4.of.Pre]
  all_goals first | exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide) | grind

-- The 16 bytes of a tag, released, each word a little-endian field of four bytes.
set_option mp.autoProve false in
mp def putTag (w : &mut Writer UInt8) (tag : &Arr (Secret UInt64) 4) requires w.pos + 16 ≤ w.end
    ensures w'.pos = w.pos + 16 ∧ w'.written = w.written ++ serialize (nats tag) :
    Unit := do
  putWord (&mut w) (declassify tag[0])
  putWord (&mut w) (declassify tag[1])
  putWord (&mut w) (declassify tag[2])
  putWord (&mut w) (declassify tag[3])

mp prove putTag by
  mp_vcgen
  mp_case post =>
    first
      | show putTag.Post _ _ _ _ _ _
        simp only [Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true,
          Slice.toList_ofVector, Slice.toList_toVector, Window.start_lo, Window.start_hi,
          putWord.Post, putTag.Post] at *
        -- each write follows the last, and the four words' bytes follow each other
        rw [Rfc8439.serialize_four]
        simp only [Window.pos] at *
        rename_i s0 v0 e0 _ d0 b0 u0 f0 c0 _ _ s1 v1 e1 _ d1 b1 u1 f1 c1 _ _ s2 v2 e2 _ d2 b2 u2 f2
          c2 _ _ v3 e3 _ d3 b3 f3 g0 k0 g1 k1 g2 k2 g3 k3
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [k3, f3.1, h_putWord_4.1.2, e3.1, g3, f2.1, k2, h_putWord_3.1.2, e2.1, g2, f1.1, k1,
          h_putWord_2.1.2, e1.1, g1, f0.1, k0, h_putWord.1.2, e0.1, g0]
        simp only [List.append_assoc]
      | grind [putTag.Pre, putWord.Pre]
  all_goals grind [putTag.Pre, putWord.Pre, putWord.Post]

-- Seal `pt` with the additional data `aad` under `key` and `nonce`: write the ciphertext and its
-- tag into `out` and give their length, or `err` when `out` has no room or an input is too long.
set_option mp.autoProve false in
mp def aeadSeal (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (pt : &[Secret UInt8]) (out : &mut [UInt8])
    ensures ∀ n, result = ok n → n = pt.len + 16 ∧ (out'.toList.map UInt8.toNat).take n =
      Rfc8439.aeadSeal (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
        (aad.toList.map UInt8.toNat) (pt.toList.map UInt8.toNat) : Result Unit usize := do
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

mp prove aeadSeal by
  mp_vcgen
  mp_case post =>
    first
      | (simp [aeadSeal.Post]; done)
      | (fail_if_success show aeadSeal.Post _ _ _ _ _ _ _); grind [aeadSeal.Pre]
      | show aeadSeal.Post _ _ _ _ _ _ _
        rename_i kw _ nw w0 hw0 _ sp hsp so hso w1 hw1 _ d1 b1 u1 hu1 d2 hd2 _ sa hsa sc hsc _ tg _
          hx w3 hw3 _ d3 b3 hw hd
        simp only [aeadSeal.Post, keyWords.Post, nonceWords.Post, encryptTo.Post, macTag.Post,
          putTag.Post, Window.pos, Slice.len, Nat.add_zero,
          Nat.sub_zero, Nat.zero_add, and_self, ite_true, true_and, Slice.toList_ofVector,
          Slice.toList_toVector, not_true_eq_false] at *
        all_goals
          obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
          obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
          rw [hsp] at h_encryptTo
          -- the ciphertext is the first `pt.len` bytes of `out` once `encryptTo` has written them
          have hb1 : b1.lo = pt.toList.length := by
            have := h_encryptTo.1.1; have := hw1.1; have := hw0.1; omega
          have hct : (d2.toList.map UInt8.toNat).take pt.toList.length =
              encryptWords (nats kw) 1 (nats nw) (pt.toList.map UInt8.toNat) := by
            show written _ _ = _
            rw [hd2, ← hb1, h_encryptTo.1.2 hWK hWN, hw1.1, hso, hw0.1, written, List.take_zero,
              List.nil_append]
          have hsc' : sc.toList.map UInt8.toNat = encryptWords (nats kw) 1 (nats nw)
              (pt.toList.map UInt8.toNat) := by
            rw [← hct, ← List.map_take]
            split at hsc
            · next h => rw [hsc, List.take_of_length_le (by simp; omega)]
            · rw [hsc, List.drop_zero]
          -- the tag follows it
          have hpos : w.lo = pt.toList.length + 16 := by
            have := hw.1; have := h_putTag.1.1; have := hw3.1; have := hu1.1; omega
          intro n hn
          cases hn
          refine ⟨hpos, ?_⟩
          show written _ _ = _
          rw [hd, hw.1, h_putTag.1.2, hw3.1, hx, hu1.1, hb1]
          rw [written, hct, Rfc8439.aeadSeal_eq _ _ (aad.toList.map UInt8.toNat)
            (pt.toList.map UInt8.toNat) _ _ _ (serialize (nats tg)) hK hN rfl
            (by rw [(h_macTag hWK hWN).2, hsa, hsc'])]
  all_goals first
    | (simp_all [keyWords.Pre, nonceWords.Pre]; done)
    | grind [encryptTo.Pre, macTag.Pre, putTag.Pre, encryptTo.Post]

-- All ones when the difference `diff` of two tags is zero, and zero otherwise, released, since
-- whether a tag holds is what opening shows.
mp def tagHolds (diff : Secret UInt64) ensures result = if diff = 0 then 2 ^ 64 - 1 else 0 :
    UInt64 := declassify (ctIsZero diff)

-- Open the ciphertext `ct` with the additional data `aad` and the 16 bytes of the tag `received`
-- under `key` and `nonce`: when the tag is the ciphertext's, write the plaintext into the first
-- `ct.len` elements of `out` and give its length, and otherwise give `err` and leave `out` as it
-- was. The tags are compared in constant time, and only whether they are equal is released.
set_option mp.autoProve false in
mp def atomic aeadOpen (key : &Arr (Secret LE4) 8) (nonce : &Arr LE4 3) (aad : &[UInt8])
    (ct : &[UInt8]) (received : &[UInt8]) (out : &mut [Secret UInt8])
    ensures (∀ n, result = ok n → n = ct.len ∧
        Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) = some ((out'.toList.map UInt8.toNat).take n)) ∧
      (result = err () → maxLen < aad.len ∨ maxLen < ct.len ∨ out.len < ct.len ∨
        received.len ≠ 16 ∨
        Rfc8439.aeadOpen (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) = none) :
    Result Unit usize := do
  if maxLen < aad.len || maxLen < ct.len then return err ()
  if out.len < ct.len || received.len != 16 then return err ()
  let mut kw : Arr (Secret UInt64) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  keyWords (&key) (&mut kw)
  let mut nw : Arr UInt64 3 := #v[0, 0, 0]
  nonceWords (&nonce) (&mut nw)
  let mut tag : Arr (Secret UInt64) 4 := #v[0, 0, 0, 0]
  macTag (&kw) (&nw) aad ct (&mut tag)
  let mut diff := 0
  -- the difference is zero while each word of the tag is the word of the bytes received
  for k in 0...<4 invariant pref _ => (diff' = 0 ↔ ∀ j (h : j < 4), j < pref.length →
      tag[j].toNat = Rfc8439.padWord (received.toList.map UInt8.toNat) (j * 4)) do
    diff := diff ||| (tag[k] ^^^ wordAt received (k * 4))
  if tagHolds diff == 0 then return err ()
  let mut w := out.writer
  decryptTo (&kw) (&nw) ct (&mut w)
  return ok ct.len

mp prove aeadOpen by
  mp_vcgen
  -- each word compared adds its difference
  mp_case loop_step =>
    first
      | (exfalso; contradiction)
      | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
      | rename_i hx
        obtain ⟨rfl, -⟩ := Range.split_usize hsplit
        simp only [wordAt.Post, and_self, ite_true, Slice.toList_toVector] at hx h_wordAt
        rw [hx] at h_wordAt
        rw [Rfc8439.or_xor_eq_zero64, hinv]
        simp only [List.length_append, List.length_singleton]
        constructor
        · rintro ⟨hall, heq⟩ j hj hl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
          · exact hall j hj hl
          · rw [heq]; exact h_wordAt
        · intro hall
          exact ⟨fun j hj hl => hall j hj (by omega),
            UInt64.toNat_inj.mp ((hall _ ‹_› (by omega)).trans h_wordAt.symm)⟩
  mp_case loop_entry => simp
  mp_case loop_exit =>
    first
      | (exfalso; contradiction)
      | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
      | ((fail_if_success show aeadOpen.Post _ _ _ _ _ _ _ _); grind [decryptTo.Pre])
      | show aeadOpen.Post _ _ _ _ _ _ (ok _) _
        rename_i kw _ nw sa hsa sc hsc _ tg w0 hw0 _ sd hsd hso v1 hv1 _ d1 b1 _ hd
        simp only [keyWords.Post, nonceWords.Post, macTag.Post, decryptTo.Post, tagHolds.Post,
          Window.pos, Slice.len, Nat.add_zero, Nat.sub_zero, Nat.zero_add, and_self, ite_true,
          Slice.toList_ofVector, Slice.toList_toVector, List.drop_zero, length_range_usize] at *
        obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
        obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
        obtain ⟨hWT, hT⟩ := h_macTag hWK hWN
        -- the tag holds, so the opening is the decryption
        have h16 : received.toList.length = 16 := by simpa using ‹¬(_ != 16) = true›
        have hdiff : diff' = 0 := by
          refine Decidable.byContradiction fun h => h_else_5 ?_
          have h' : diff'.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp (by simpa using e))
          rw [ite_eq_right h'] at h_tagHolds
          have : r = 0 := UInt64.toNat_inj.mp (by simpa using h_tagHolds)
          simp [this]
        have hmatch : serialize (nats tg) = received.toList.map UInt8.toNat :=
          (Rfc8439.tags_match tg _ hWT (by simp [h16]) (by simp; exact fun a _ => a.toNat_lt)).2
            fun j hj => hinv.1 hdiff j hj hj
        refine ⟨⟨fun n hn => ?_, fun hn => nomatch hn⟩, fun _ he => nomatch he⟩
        cases hn
        refine ⟨rfl, ?_⟩
        rw [Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) (nats kw) (nats nw) (serialize (nats tg)) hK hN
          (by rw [hT, hsa, hsc]), ite_eq_left hmatch]
        -- the plaintext is what `decryptTo` wrote
        have hb1 : b1.lo = ct.toList.length := by
          have := h_decryptTo.1.1; have := hv1.1; have := hw0.1; rw [hsd] at *; omega
        rw [hd, ← hb1]
        show _ = some (written _ _)
        rw [h_decryptTo.1.2 hWK hWN, hv1.1, hso, hw0.1, written, List.take_zero, List.nil_append,
          hsd]
      | show aeadOpen.Post _ _ _ _ _ _ (err _) _
        rename_i kw _ nw sa hsa hsc _ tg
        simp only [keyWords.Post, nonceWords.Post, macTag.Post, tagHolds.Post, and_self, ite_true,
          Slice.toList_toVector, List.drop_zero, length_range_usize] at *
        obtain ⟨hK, hWK⟩ := Rfc8439.fields_words key kw h_keyWords
        obtain ⟨hN, hWN⟩ := Rfc8439.fields_words nonce nw h_nonceWords
        obtain ⟨hWT, hT⟩ := h_macTag hWK hWN
        -- the tag does not hold, so there is no opening
        have h16 : received.toList.length = 16 := by simpa using ‹¬(_ != 16) = true›
        have hdiff : diff' ≠ 0 := by
          intro h
          have : r = 0 := by simpa using h_then
          simp [h, this] at h_tagHolds
        have hne' : serialize (nats tg) ≠ received.toList.map UInt8.toNat := fun hm =>
          hdiff (hinv.2 fun j hj _ =>
            (Rfc8439.tags_match tg _ hWT (by simp [h16]) (by simp; exact fun a _ => a.toNat_lt)).1 hm j hj)
        refine ⟨⟨fun n hn => (nomatch hn), fun _ => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩,
          fun _ _ => rfl⟩
        exact (Rfc8439.aeadOpen_eq (Rfc8439.fieldBytes key) (Rfc8439.fieldBytes nonce)
          (aad.toList.map UInt8.toNat) (ct.toList.map UInt8.toNat)
          (received.toList.map UInt8.toNat) (nats kw) (nats nw) (serialize (nats tg)) hK hN
          (hT.trans (by simp only [hsa, hsc]))).trans (ite_eq_right hne')
  all_goals first
    | (exfalso; contradiction)
    | (simp only [Nat.zero_add, Nat.le_refl, true_and]; exact Slice.bounded _)
    | (refine ⟨⟨fun n hn => (nomatch hn), fun _ => ?_⟩, fun _ _ => rfl⟩; simp_all [maxLen, Slice.len])
    | (simp; done)
    | grind [keyWords.Pre, nonceWords.Pre, macTag.Pre, wordAt.Pre, tagHolds.Pre, decryptTo.Pre]

end Millipede.Examples.Aead

mp unit
