module

public import Millipede.Examples.CtA

/-!
# Facts about RFC 8439 that the AEAD's contracts use

This module proves facts about the specification of `Millipede/Examples/Rfc8439.lean` in the shape
the loops of `Millipede/Examples/Poly1305.lean` and `Aead.lean` meet them: the byte at an index of
the key stream, the bytes of an encryption one at a time, the Poly1305 accumulator one block at a
time and over a message in parts, and the bytes of a list of words.

The ChaCha20 facts are `getD_keyStream`, which gives the byte of the key stream at an index as a
byte of one block, and `take_encryptWords_succ`, which gives the encryption of one more byte. The
Poly1305 facts are `macBlocks_succ`, one more block at the end of a message, and
`macBlocks_append`, a message in parts.

The AEAD's facts read keys and nonces as fields of four bytes, `fields_words`, and compare a tag
word by word, `tags_match`. `aeadSeal_eq` and `aeadOpen_eq` give the sealed message and the
opening for the words of the key and the nonce, and `encryptWords_encryptWords` says that
decryption undoes encryption.
-/

@[expose] public section

namespace Millipede.Examples.Rfc8439

open Millipede Millipede.Examples.Ct

/-! ## Lengths -/

@[simp] theorem length_leBytes (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v <;> simp_all [leBytes]

@[simp] theorem length_serialize (ws : List Nat) : (serialize ws).length = 4 * ws.length := by
  induction ws <;> simp_all [serialize] <;> omega

@[simp] theorem length_quarter (s : List Nat) (a b c d : Nat) :
    (quarter s a b c d).length = s.length := by
  simp [quarter]

@[simp] theorem length_doubleRound (s : List Nat) : (doubleRound s).length = s.length := by
  simp [doubleRound]

@[simp] theorem length_repeat_doubleRound (n : Nat) (s : List Nat) :
    (Nat.repeat doubleRound n s).length = s.length := by
  induction n <;> simp_all [Nat.repeat]

@[simp] theorem length_blockOf (s : List Nat) : (blockOf s).length = s.length := by
  simp [blockOf]

@[simp] theorem length_stateOf (kw : List Nat) (counter : Nat) (nw : List Nat) :
    (stateOf kw counter nw).length = kw.length + nw.length + 5 := by
  simp [stateOf]; omega

/-! ## Bytes at an index -/

/-- An index of the first part of a list reads that part. -/
theorem getD_append_left {l l' : List Nat} {j : Nat} (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- An index past the first part of a list reads the second. -/
theorem getD_append_right {l l' : List Nat} {j : Nat} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- The byte at an index of the bytes of a number is the number shifted down by as many bytes,
and zero past the end. -/
theorem getD_leBytes (n v j : Nat) :
    (leBytes n v).getD j 0 = if j < n then v / 256 ^ j % 256 else 0 := by
  induction n generalizing v j with
  | zero => simp [leBytes]
  | succ n ih =>
    cases j with
    | zero => simp [leBytes]
    | succ j =>
      simp only [leBytes, List.getD_cons_succ, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]
      split <;> split <;> first | omega | (congr 2; ac_rfl)

/-- The byte at an index of the serialised words is the byte of the word it falls in, and zero
past the end. -/
theorem getD_serialize (ws : List Nat) (j : Nat) :
    (serialize ws).getD j 0 = ws.getD (j / 4) 0 / 256 ^ (j % 4) % 256 := by
  induction ws generalizing j with
  | nil => simp [serialize]
  | cons w ws ih =>
    have hs : serialize (w :: ws) = leBytes 4 w ++ serialize ws := rfl
    rw [hs]
    by_cases hj : j < 4
    · rw [getD_append_left (by simpa using hj), getD_leBytes, ite_eq_left hj]
      simp [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
    · rw [getD_append_right (by simp; omega), length_leBytes, ih]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
      simp [Nat.add_div_right, Nat.add_mod_right]

/-- A word shifted down by `k` bytes and masked to a byte is the byte `k` of its number. -/
theorem byte_of_shift (x k : Nat) (hk : k < 4) : x >>> (k * 8 % 64) % 256 &&& 255 = x / 256 ^ k % 256 := by
  rw [Nat.mod_eq_of_lt (by omega : k * 8 < 64), Nat.shiftRight_eq_div_pow,
    show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod,
    show (256 : Nat) ^ k = 2 ^ (k * 8) by rw [Nat.mul_comm, Nat.pow_mul]]

/-! ## The key stream -/

/-- The 64 bytes of the block of the key stream at the block counter `counter`. -/
def streamBlock (kw : List Nat) (counter : Nat) (nw : List Nat) : List Nat :=
  serialize (blockOf (stateOf kw counter nw))

/-- The byte at index `i` of the key stream is the byte `i % 64` of the block `i / 64` after the
first, when the stream has that many blocks. -/
theorem getD_keyStream (kw : List Nat) (nw : List Nat) (hkw : kw.length = 8) (hnw : nw.length = 3)
    (n counter i : Nat) (hi : i < 64 * n) :
    (keyStream kw counter nw n).getD i 0 =
      (streamBlock kw (counter + i / 64) nw).getD (i % 64) 0 := by
  induction n generalizing counter i with
  | zero => omega
  | succ n ih =>
    have hlen : (streamBlock kw counter nw).length = 64 := by simp [streamBlock, hkw, hnw]
    show (streamBlock kw counter nw ++ keyStream kw (counter + 1) nw n).getD i 0 = _
    by_cases h64 : i < 64
    · rw [getD_append_left (by omega), Nat.div_eq_of_lt h64, Nat.mod_eq_of_lt h64]; rfl
    · rw [getD_append_right (by omega), hlen, ih _ _ (by omega)]
      rw [show counter + 1 + (i - 64) / 64 = counter + i / 64 by omega,
        show (i - 64) % 64 = i % 64 by omega]

/-- A key stream of `n` blocks has 64 bytes for each. -/
theorem length_keyStream (kw : List Nat) (counter : Nat) (nw : List Nat) (n : Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) : (keyStream kw counter nw n).length = 64 * n := by
  induction n generalizing counter with
  | zero => simp [keyStream]
  | succ n ih => simp [keyStream, ih, hkw, hnw]; omega

/-- An encryption has the length of its message. -/
@[simp] theorem length_encryptWords (kw : List Nat) (counter : Nat) (nw msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) :
    (encryptWords kw counter nw msg).length = msg.length := by
  simp [encryptWords, length_keyStream _ _ _ _ hkw hnw]; omega

/-- The encryption of the first `k + 1` bytes is that of the first `k` followed by byte `k` added
to the byte of the key stream at `k`. -/
theorem take_encryptWords_succ (kw : List Nat) (counter : Nat) (nw msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) (k : Nat) (hk : k < msg.length) :
    (encryptWords kw counter nw msg).take (k + 1) = (encryptWords kw counter nw msg).take k ++
      [msg.getD k 0 ^^^ (streamBlock kw (counter + k / 64) nw).getD (k % 64) 0] := by
  rw [List.take_add_one]
  congr 1
  have hks := getD_keyStream kw nw hkw hnw ((msg.length + 63) / 64) counter k (by omega)
  have hlen : k < (keyStream kw counter nw ((msg.length + 63) / 64)).length := by
    have := length_encryptWords kw counter nw msg hkw hnw
    simp only [encryptWords, List.length_zipWith] at this
    omega
  rw [← hks]
  simp [encryptWords, List.getElem?_zipWith, List.getD_eq_getElem?_getD, hk, hlen]

/-! ## Words -/

/-- The state of a key and a nonce of words is a list of words. -/
theorem words_stateOf {kw nw : List Nat} (hk : Words kw) (hn : Words nw) (counter : Nat) :
    Words (stateOf kw counter nw) := by
  intro x hx
  simp only [stateOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((((rfl | rfl | rfl | rfl) | hx) | rfl) | hx)
  any_goals decide
  · exact hk x hx
  · exact Nat.mod_lt _ (by decide)
  · exact hn x hx

/-- A block is a list of words, each a sum modulo `2^32`. -/
theorem words_blockOf (s : List Nat) : Words (blockOf s) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  simp only [blockOf, List.getElem_zipWith]
  exact add_lt _ _

/-! ## The encryption loop -/

/-- What a loop that encrypts `msg` one byte at a time has done after `k` bytes, for a key and a
nonce of words: it has written the first `k` bytes of the encryption after `before`, and unless it
is at the start, `ks` holds the block of the key stream that byte `k - 1` used. This is a
proposition. -/
def Encrypted (kw nw msg : List Nat) (k : Nat) (before out ks : List Nat) : Prop :=
  out = before ++ (encryptWords kw 1 nw msg).take k ∧
    (k = 0 ∨ ks = blockOf (stateOf kw ((k - 1) / 64 + 1) nw))

/-- Nothing is encrypted at the start. -/
theorem encrypted_zero (kw nw msg before ks : List Nat) : Encrypted kw nw msg 0 before before ks :=
  ⟨by simp, Or.inl rfl⟩

/-- One more byte: the loop takes a new block of the key stream at every 64th byte, and appends
the byte of the message added to the byte of the block at its index. -/
theorem encrypted_succ {kw nw msg : List Nat} {k : Nat} {before out ks : List Nat}
    (hkw : kw.length = 8) (hnw : nw.length = 3) (hk : k < msg.length)
    (h : Encrypted kw nw msg k before out ks) (ks' : List Nat)
    (hks : ks' = if k % 64 = 0 then blockOf (stateOf kw (k / 64 + 1) nw) else ks) :
    Encrypted kw nw msg (k + 1) before
      (out ++ [msg.getD k 0 ^^^ (serialize ks').getD (k % 64) 0]) ks' := by
  obtain ⟨hout, hblock⟩ := h
  -- the block in `ks'` is the one of byte `k`, whether new or kept
  have hblk : ks' = blockOf (stateOf kw (k / 64 + 1) nw) := by
    by_cases h0 : k % 64 = 0
    · simpa [h0] using hks
    · rcases hblock with rfl | hb
      · omega
      · simp only [h0, ↓reduceIte] at hks
        rw [hks, hb, show (k - 1) / 64 = k / 64 by omega]
  refine ⟨?_, Or.inr (by rw [Nat.add_sub_cancel]; exact hblk)⟩
  rw [take_encryptWords_succ kw 1 nw msg hkw hnw k hk, hout, hblk, streamBlock, Nat.add_comm 1]
  simp


/-- One more byte appended to what a loop has written: the byte of the message added to the byte
`r` the code reads from the key stream `ks'`. -/
theorem encrypted_put {kw nw : List Nat} {src : List UInt8} {k : Nat}
    {before out out' ks : List Nat} (hkw : kw.length = 8) (hnw : nw.length = 3)
    (hk : k < src.length) (h : Encrypted kw nw (src.map UInt8.toNat) k before out ks)
    (ks' : List Nat) (hks : ks' = if k % 64 = 0 then blockOf (stateOf kw (k / 64 + 1) nw) else ks)
    (r : UInt8) (hr : r.toNat = (serialize ks').getD (k % 64) 0)
    (hout : out' = out ++ [(src[k] ^^^ r).toNat]) :
    Encrypted kw nw (src.map UInt8.toNat) (k + 1) before out' ks' := by
  have := encrypted_succ hkw hnw (by simpa using hk) h ks' hks
  subst hout
  simpa [List.getD_eq_getElem?_getD, hk, hr, UInt8.toNat_xor] using this

/-- What one iteration of a loop that adds the key stream to a slice `src` through a writer keeps,
in the shape `mp_vcgen` gives it: the position after the write and the bytes written. The
iteration writes `src[i]` plus the byte `r` of the block `b` of the key stream, where `b` is a new
block at every 64th byte and the block `ks` of the last byte otherwise, so that the writer's data
goes from `d` to `d'`. -/
theorem stream_step {kw : Vector UInt64 8} {nw : Vector UInt64 3} {src : Slice UInt8} {n n' : Nat}
    {before : List Nat} {d : Vector UInt8 n} {d' : Vector UInt8 n'} {ks b : Vector UInt64 16}
    {pref suff : List Nat} {i lo p q hi hi' qhi : Nat} {r : UInt8}
    (hsplit : ({ lo := 0, hi := 16384 } : Range usize).toList = pref ++ i :: suff)
    (hinv : p = lo + min pref.length src.toList.length ∧ hi' = hi ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min pref.length src.toList.length) before
        (written (d.toList.map UInt8.toNat) p) (nats ks)))
    (hlt : i < src.toList.length) (hx : q = p + 1 ∧ qhi = hi')
    (hks : Words (nats kw) → Words (nats nw) →
      nats b = if i % 64 = 0 then blockOf (stateOf (nats kw) (i / 64 + 1) (nats nw)) else nats ks)
    (hr : r.toNat = (serialize (nats b)).getD (i % 64) 0)
    (hw : written (d'.toList.map UInt8.toNat) q =
      written (d.toList.map UInt8.toNat) p ++ [(src.toList[i] ^^^ r).toNat]) :
    q = lo + min (pref ++ [i]).length src.toList.length ∧ qhi = hi ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min (pref ++ [i]).length src.toList.length) before
        (written (d'.toList.map UInt8.toNat) q) (nats b)) := by
  obtain ⟨rfl, -⟩ := Range.split_usize hsplit
  obtain ⟨hp', hhi, hE⟩ := hinv
  obtain ⟨rfl, rfl⟩ := hx
  simp only [List.length_append, List.length_singleton, Nat.min_eq_left hlt,
    Nat.min_eq_left (Nat.le_of_lt hlt)] at hE hp' ⊢
  refine ⟨by omega, hhi, fun hk hn => ?_⟩
  exact encrypted_put (src := src.toList) (by simp [nats]) (by simp [nats]) hlt (hE hk hn)
    (nats b) (hks hk hn) r hr hw

/-- A loop over `0...<n` that stops at a bound `len` that the counter `i` has reached has run
`len` times, as if it had run to the end. -/
theorem min_range_of_le {n : Nat} {pref suff : List Nat} {i len : Nat}
    (hsplit : ({ lo := 0, hi := n } : Range usize).toList = pref ++ i :: suff) (hlen : len ≤ i) :
    min ({ lo := 0, hi := n } : Range usize).toList.length len = min pref.length len := by
  have := Range.split_usize hsplit
  rw [length_range_usize]; omega

/-- After a loop that adds the key stream to all of `src`, at most `16384` bytes, the writer has
written the encryption of `src`. -/
theorem stream_exit {kw : Vector UInt64 8} {nw : Vector UInt64 3} {src : Slice UInt8} {n : Nat}
    {before : List Nat} {d : Vector UInt8 n} {ks : Vector UInt64 16} {lo p hi hi' : Nat}
    (hlen : src.toList.length ≤ 16384)
    (hinv : p = lo + min ({ lo := 0, hi := 16384 } : Range usize).toList.length src.toList.length ∧
      hi' = hi ∧ (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat)
        (min ({ lo := 0, hi := 16384 } : Range usize).toList.length src.toList.length) before
        (written (d.toList.map UInt8.toNat) p) (nats ks))) :
    (p = lo + src.toList.length ∧ (Words (nats kw) → Words (nats nw) →
      written (d.toList.map UInt8.toNat) p =
        before ++ encryptWords (nats kw) 1 (nats nw) (src.toList.map UInt8.toNat))) ∧ hi' = hi := by
  obtain ⟨hlo, hhi, hE⟩ := hinv
  simp only [length_range_usize, Nat.min_eq_right hlen] at hlo hE
  refine ⟨⟨hlo, fun hk hn => ?_⟩, hhi⟩
  rw [(hE hk hn).1, List.take_of_length_le (by simp [nats])]


/-! ## Poly1305 -/

/-- The number of a list of words of 32 bits, least significant first. -/
def wordsNum (ws : List Nat) : Nat := ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0

/-- The little-endian word of the four bytes of `d` from `i`, a byte past the end of `d` read as
zero. -/
def padWord (d : List Nat) (i : Nat) : Nat :=
  leNum [d.getD i 0, d.getD (i + 1) 0, d.getD (i + 2) 0, d.getD (i + 3) 0]

/-- A little-endian number of bytes read as its stored bytes is the specification's number. -/
theorem decodeLE_eq_leNum (l : List UInt8) : Millipede.Lib.decodeLE l = leNum (l.map UInt8.toNat) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [Millipede.Lib.decodeLE, List.reverse_cons, Millipede.Lib.decodeBE_append] at ih ⊢
    rw [ih]; simp [leNum]; omega


/-- An element of an array of bytes after a write, as a contract reads the bytes. -/
theorem getD_map_set {n : Nat} (b : Vector UInt8 n) (k j : Nat) (v : UInt8) (h : k < n) :
    ((b.set k v h).toList.map UInt8.toNat).getD j 0 =
      if j = k then v.toNat else (b.toList.map UInt8.toNat).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, Vector.toList_set, List.map_set, List.getElem?_set]
  by_cases hjk : j = k
  · subst hjk; simp [h]
  · simp [Ne.symm hjk, hjk]


/-- The number of two lists of bytes one after the other. -/
theorem leNum_append (a b : List Nat) : leNum (a ++ b) = leNum a + 256 ^ a.length * leNum b := by
  induction a with
  | nil => simp [leNum]
  | cons x a ih =>
    simp only [List.cons_append, leNum, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ, Nat.mul_add]; ac_rfl

/-- Four bytes from `i` of a list that holds them. -/
theorem take_four_drop (l : List Nat) (i : Nat) (h : i + 4 ≤ l.length) :
    (l.drop i).take 4 = [l.getD i 0, l.getD (i + 1) 0, l.getD (i + 2) 0, l.getD (i + 3) 0] := by
  have hd : ∀ k, l.getD (i + k) 0 = (l.drop i).getD k 0 := fun k => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hl : 4 ≤ (l.drop i).length := by simp; omega
  rw [show l.getD i 0 = l.getD (i + 0) 0 from rfl, hd 0, hd 1, hd 2, hd 3]
  generalize l.drop i = m at hl ⊢
  match m, hl with
  | _ :: _ :: _ :: _ :: _, _ => rfl

/-- A message padded with zeros reads as the message, and as zero past its end. -/
theorem getD_pad16 (d : List Nat) (k : Nat) : (d ++ pad16 d).getD k 0 = d.getD k 0 := by
  by_cases hk : k < d.length
  · exact getD_append_left hk
  · rw [getD_append_right (by omega)]
    simp [pad16, List.getD_eq_getElem?_getD, List.getElem?_replicate,
      List.getElem?_eq_none (show d.length ≤ k by omega)]
    split <;> rfl

/-- A message padded to 16 bytes has `16` bytes for each of its blocks. -/
theorem length_pad16 (d : List Nat) : (d ++ pad16 d).length = 16 * ((d.length + 15) / 16) := by
  simp [pad16]; omega

/-- Four bytes of a padded message from `i`, read as a number, are the word of the message there. -/
theorem leNum_four_pad (d : List Nat) (i : Nat) :
    leNum [(d ++ pad16 d).getD i 0, (d ++ pad16 d).getD (i + 1) 0, (d ++ pad16 d).getD (i + 2) 0,
      (d ++ pad16 d).getD (i + 3) 0] = padWord d i := by
  simp only [getD_pad16, padWord]

/-- Block `j` of a message padded to 16 bytes, read as a number, is its four words, each read with
zeros past the end. -/
theorem leNum_block (d : List Nat) (j : Nat) (hj : j < (d.length + 15) / 16) :
    leNum (((d ++ pad16 d).drop (16 * j)).take 16) = padWord d (16 * j) +
      2 ^ 32 * padWord d (16 * j + 4) + 2 ^ 64 * padWord d (16 * j + 8) +
      2 ^ 96 * padWord d (16 * j + 12) ∧
    (((d ++ pad16 d).drop (16 * j)).take 16).length = 16 := by
  have hlen := length_pad16 d
  refine ⟨?_, by rw [List.length_take, List.length_drop, hlen]; omega⟩
  -- the block is four runs of four bytes
  rw [show 16 = 4 + (4 + (4 + 4)) from rfl, List.take_add, List.take_add, List.take_add]
  simp only [List.drop_drop]
  rw [take_four_drop _ _ (by rw [hlen]; omega), take_four_drop _ _ (by rw [hlen]; omega),
    take_four_drop _ _ (by rw [hlen]; omega), take_four_drop _ _ (by rw [hlen]; omega)]
  rw [leNum_append, leNum_append, leNum_append, leNum_four_pad, leNum_four_pad, leNum_four_pad,
    leNum_four_pad]
  simp only [List.length_cons, List.length_nil, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- A word read with zeros past the end of a list of bytes is a word. -/
theorem padWord_lt (d : List Nat) (hd : ∀ x ∈ d, x < 256) (i : Nat) : padWord d i < 2 ^ 32 := by
  have hb : ∀ k, d.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    cases h : d[k]? with
    | none => simp
    | some x => exact hd x (List.mem_of_getElem? h)
  have := hb i; have := hb (i + 1); have := hb (i + 2); have := hb (i + 3)
  simp only [padWord, leNum, List.foldr_cons, List.foldr_nil]
  omega

/-- The accumulator after one more block at the end of a message. -/
theorem macBlocks_succ (r : Nat) (n : Nat) (msg : List Nat) (acc : Nat) :
    macBlocks r (n + 1) msg acc = (macBlocks r n msg acc + leNum ((msg.drop (16 * n)).take 16) +
      2 ^ (8 * ((msg.drop (16 * n)).take 16).length)) * r % prime := by
  induction n generalizing msg acc with
  | zero => simp [macBlocks]
  | succ n ih =>
    rw [macBlocks, ih, macBlocks, List.drop_drop, show 16 + 16 * n = 16 * (n + 1) by omega]

/-- The accumulator over a message in two parts, the first a whole number of blocks. -/
theorem macBlocks_append (r : Nat) (n m : Nat) (a b : List Nat) (ha : a.length = 16 * n)
    (acc : Nat) : macBlocks r (n + m) (a ++ b) acc = macBlocks r m b (macBlocks r n a acc) := by
  induction n generalizing a acc with
  | zero => simp_all [macBlocks]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, macBlocks, macBlocks,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact ih _ (by simp; omega) _

/-- One more block of a padded message: the accumulator plus the block's four words and the bit
`2^128`, times `r`, modulo the prime. -/
theorem macBlocks_padded_succ (r : Nat) (d : List Nat) (j : Nat) (hj : j < (d.length + 15) / 16)
    (acc : Nat) : macBlocks r (j + 1) (d ++ pad16 d) acc =
      (macBlocks r j (d ++ pad16 d) acc + padWord d (16 * j) + 2 ^ 32 * padWord d (16 * j + 4) +
        2 ^ 64 * padWord d (16 * j + 8) + 2 ^ 96 * padWord d (16 * j + 12) + 2 ^ 128) * r % prime := by
  obtain ⟨hnum, hlen⟩ := leNum_block d j hj
  rw [macBlocks_succ, hnum, hlen]
  simp only [Nat.add_assoc, Nat.reduceMul]

/-- A sum times `r` modulo the prime depends on the first term only modulo the prime. -/
theorem mod_add_mul (a x r : Nat) : (a + x) * r % prime = (a % prime + x) * r % prime := by
  rw [Nat.mul_mod, Nat.mul_mod (a % prime + x), Nat.mod_add_mod]

/-- One block of a padded message, in the shape the loop of `polyPadded` meets it: when the
accumulator stands for the first `j` blocks, and the next is the accumulator plus the block's four
words and the bit `2^128`, times `r`, the next stands for the first `j + 1`. -/
theorem padded_step {r a0 acc acc' : Nat} {d : List Nat} {j : Nat}
    (hj : j < (d.length + 15) / 16) (hacc : acc % prime = macBlocks r j (d ++ pad16 d) a0)
    {t0 t1 t2 t3 : Nat}
    (ht : t0 = padWord d (j * 16) ∧ t1 = padWord d (j * 16 + 4) ∧ t2 = padWord d (j * 16 + 8) ∧
      t3 = padWord d (j * 16 + 12))
    (hstep : acc' % prime =
      (acc + t0 + 2 ^ 32 * t1 + 2 ^ 64 * t2 + 2 ^ 96 * t3 + 2 ^ 128) * r % prime) :
    acc' % prime = macBlocks r (j + 1) (d ++ pad16 d) a0 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
  rw [hstep, macBlocks_padded_succ r d j hj, ← hacc, Nat.mul_comm j 16]
  simp only [Nat.add_assoc]
  exact mod_add_mul _ _ _

/-- A mask on a number of two parts, cut at bit `k`, is the mask on each part. -/
theorem and_split {a b m0 m1 k : Nat} (ha : a < 2 ^ k) (hm : m0 < 2 ^ k) :
    (a + 2 ^ k * b) &&& (m0 + 2 ^ k * m1) = (a &&& m0) + 2 ^ k * (b &&& m1) := by
  have ham : a &&& m0 < 2 ^ k := Nat.and_lt_two_pow _ hm
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.add_comm a, Nat.add_comm m0, Nat.add_comm (a &&& m0), Nat.testBit_and,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hm,
    Nat.testBit_two_pow_mul_add _ ham]
  split <;> simp

/-- The clamp of a number of four words of 32 bits is the clamp of each word. -/
theorem clamp_words {w0 w1 w2 w3 : Nat} (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    clamp (wordsNum [w0, w1, w2, w3]) = (w0 &&& 0x0fffffff) + 2 ^ 32 * (w1 &&& 0x0ffffffc) +
      2 ^ 64 * (w2 &&& 0x0ffffffc) + 2 ^ 96 * (w3 &&& 0x0ffffffc) := by
  have hm : (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) =
      0x0fffffff + 2 ^ 32 * (0x0ffffffc + 2 ^ 32 * (0x0ffffffc + 2 ^ 32 * (0x0ffffffc + 2 ^ 32 * 0))) :=
    rfl
  simp only [clamp, wordsNum, List.foldr_cons, List.foldr_nil, hm]
  rw [and_split h0 (by decide), and_split h1 (by decide), and_split h2 (by decide),
    and_split h3 (by decide)]
  simp only [Nat.and_zero, Nat.mul_zero, Nat.add_zero]
  omega

/-! ## Tags as bytes -/

/-- The bytes of `encodeLE`, as numbers, are `leBytes`. -/
theorem map_encodeLE (n v : Nat) : (Millipede.Lib.encodeLE n v).map UInt8.toNat = leBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [Millipede.Lib.encodeLE, Millipede.Lib.encodeBE, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons,
      leBytes, UInt8.toNat_ofNat']
    rw [← ih]; rfl

/-- The bytes of a number depend on it only modulo `256` to their count. -/
theorem leBytes_mod (n v : Nat) : leBytes n (v % 256 ^ n) = leBytes n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [leBytes]
    rw [Nat.pow_succ', Nat.mod_mul_right_div_self, ih, Nat.mod_mul_right_mod]

/-- The bytes of a number, the first `m` and then the rest. -/
theorem leBytes_add (m n v : Nat) : leBytes (m + n) v = leBytes m v ++ leBytes n (v / 256 ^ m) := by
  induction m generalizing v with
  | zero => simp [leBytes]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [leBytes, ih, List.cons_append, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- The number of the bytes of a number is the number modulo `256` to their count. -/
theorem leNum_leBytes (n v : Nat) : leNum (leBytes n v) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [leNum, leBytes, Nat.mod_one]
  | succ n ih =>
    simp only [leBytes, leNum, List.foldr_cons] at ih ⊢
    rw [ih, Nat.pow_succ', Nat.mod_mul]

/-- The bytes of words are the bytes of the number of the words. -/
theorem serialize_eq_leBytes (ws : List Nat) (h : Words ws) :
    serialize ws = leBytes (4 * ws.length) (wordsNum ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < 2 ^ 32 := h w (by simp)
    have hs : Words ws := fun x hx => h x (by simp [hx])
    rw [show 4 * (w :: ws).length = 4 + 4 * ws.length by simp; omega, leBytes_add, ← leBytes_mod 4]
    simp only [serialize, List.flatMap_cons, wordsNum, List.foldr_cons] at ih ⊢
    rw [ih hs]
    congr 2 <;> omega

/-- The number of the bytes of words is the number of the words. -/
theorem leNum_serialize (ws : List Nat) (h : Words ws) : leNum (serialize ws) = wordsNum ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw : w < 2 ^ 32 := h w (by simp)
    have hs : Words ws := fun x hx => h x (by simp [hx])
    simp only [serialize, List.flatMap_cons, wordsNum, List.foldr_cons] at ih ⊢
    rw [leNum_append, ih hs, leNum_leBytes, length_leBytes]
    omega

/-- The bytes of four words, a word at a time. -/
theorem serialize_four (v : Vector UInt64 4) : serialize (nats v) = leBytes 4 v[0].toNat ++
    (leBytes 4 v[1].toNat ++ (leBytes 4 v[2].toNat ++ leBytes 4 v[3].toNat)) := by
  rw [nats, Millipede.Lib.toList_four]
  rfl

/-- The bytes of the first `k` words. -/
theorem serialize_take (ws : List Nat) (k : Nat) :
    (serialize ws).take (4 * k) = serialize (ws.take k) := by
  induction ws generalizing k with
  | nil => simp [serialize]
  | cons w ws ih =>
    cases k with
    | zero => simp [serialize]
    | succ k =>
      simp only [serialize, List.flatMap_cons, List.take_succ_cons] at ih ⊢
      rw [show 4 * (k + 1) = (leBytes 4 w).length + 4 * k by simp; omega, List.take_length_add_append,
        ih]

/-- The bytes past the first `k` words. -/
theorem serialize_drop (ws : List Nat) (k : Nat) :
    (serialize ws).drop (4 * k) = serialize (ws.drop k) := by
  induction ws generalizing k with
  | nil => simp [serialize]
  | cons w ws ih =>
    cases k with
    | zero => simp [serialize]
    | succ k =>
      simp only [serialize, List.flatMap_cons, List.drop_succ_cons] at ih ⊢
      rw [show 4 * (k + 1) = (leBytes 4 w).length + 4 * k by simp; omega, List.drop_length_add_append,
        ih]

/-- The MAC under the first 32 bytes of a block of words, in the words: `r` is the clamp of the
first four, and `s` the next four. -/
theorem mac_words (b : List Nat) (hb : Words b) (msg : List Nat) :
    mac ((serialize b).take 32) msg = leBytes 16
      (macBlocks (clamp (wordsNum (b.take 4))) ((msg.length + 15) / 16) msg 0 +
        wordsNum ((b.drop 4).take 4)) := by
  have ht : ∀ k, Words (b.take k) := fun k x hx => hb x (List.mem_of_mem_take hx)
  have hd : Words ((b.drop 4).take 4) := fun x hx =>
    hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  simp only [mac, List.take_take, List.drop_take, Nat.min_def]
  simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
  rw [show (16 : Nat) = 4 * 4 from rfl, serialize_take, serialize_drop, serialize_take,
    leNum_serialize _ (ht 4), leNum_serialize _ hd]

/-- The blocks of the message of section 2.8: those of the additional data, padded, then those of
the ciphertext, padded, then the block of the two lengths. -/
theorem macBlocks_macData (r : Nat) (aad ct : List Nat) (acc : Nat) :
    macBlocks r (((macData aad ct).length + 15) / 16) (macData aad ct) acc =
      macBlocks r 1 (leBytes 8 aad.length ++ leBytes 8 ct.length)
        (macBlocks r ((ct.length + 15) / 16) (ct ++ pad16 ct)
          (macBlocks r ((aad.length + 15) / 16) (aad ++ pad16 aad) acc)) := by
  have ha := length_pad16 aad
  have hc := length_pad16 ct
  have hlen : ((macData aad ct).length + 15) / 16 =
      (aad.length + 15) / 16 + ((ct.length + 15) / 16 + 1) := by
    simp only [macData, List.length_append, length_leBytes] at ha hc ⊢
    omega
  rw [hlen, show macData aad ct = (aad ++ pad16 aad) ++ ((ct ++ pad16 ct) ++
      (leBytes 8 aad.length ++ leBytes 8 ct.length)) by simp [macData],
    macBlocks_append _ _ _ _ _ ha, macBlocks_append _ _ _ _ _ hc]

/-! ## Keys, nonces and tags as fields of bytes -/

/-- The words of bytes given as fields of four are the little-endian numbers of the fields. -/
theorem leWords_flatten (l : List (List Nat)) (h : ∀ f ∈ l, f.length = 4) :
    leWords l.flatten = l.map leNum := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have hf := h f (by simp)
    have hl : ∀ f ∈ l, f.length = 4 := fun g hg => h g (by simp [hg])
    match f, hf with
    | [a, b, c, d], _ => simp [leWords, ih hl]

/-- An array of words is the list of the numbers `f` gives the elements of another array, when
it is so at every index. -/
theorem nats_eq_map {α : Type} {n : Nat} (v : Vector UInt64 n) (u : Vector α n) (f : α → Nat)
    (h : ∀ j (hj : j < n), v[j].toNat = f u[j]) : nats v = u.toList.map f := by
  apply List.ext_getElem (by simp [nats])
  intro j h1 _
  simp only [nats, List.getElem_map, Vector.getElem_toList]
  exact h j (by simpa [nats] using h1)

/-- Four words are equal to four others below `2^32` when their numbers are. -/
theorem eq_of_wordsNum {v w : List Nat} (hv : Words v) (hw : Words w) (hlv : v.length = 4)
    (hlw : w.length = 4) (h : wordsNum v = wordsNum w) : v = w := by
  match v, w, hlv, hlw with
  | [v0, v1, v2, v3], [w0, w1, w2, w3], _, _ =>
    have := hv v0 (by simp); have := hv v1 (by simp); have := hv v2 (by simp)
    have := hv v3 (by simp); have := hw w0 (by simp); have := hw w1 (by simp)
    have := hw w2 (by simp); have := hw w3 (by simp)
    simp only [wordsNum, List.foldr_cons, List.foldr_nil] at h
    simp only [List.cons.injEq, and_true]
    omega

/-- Four bytes are the bytes of their little-endian number. -/
theorem leBytes_leNum4 {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256)
    (hd : d < 256) : leBytes 4 (leNum [a, b, c, d]) = [a, b, c, d] := by
  simp only [leBytes, leNum, List.foldr_cons, List.foldr_nil, List.cons.injEq, and_true]
  omega

/-- Sixteen bytes are the bytes of their four little-endian words. -/
theorem serialize_padWords (l : List Nat) (hl : l.length = 16) (hb : ∀ x ∈ l, x < 256) :
    serialize [padWord l 0, padWord l 4, padWord l 8, padWord l 12] = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hb
    simp only [serialize, padWord, List.flatMap_cons, List.flatMap_nil, List.getD_cons_zero,
      List.getD_cons_succ, leBytes_leNum4 h0 h1 h2 h3, leBytes_leNum4 h4 h5 h6 h7,
      leBytes_leNum4 h8 h9 h10 h11, leBytes_leNum4 h12 h13 h14 h15]
    rfl

/-- The bytes of four words are sixteen given bytes exactly when each word is the little-endian
word of its four bytes. -/
theorem serialize_eq_iff (ws l : List Nat) (hw : Words ws) (hn : ws.length = 4)
    (hl : l.length = 16) (hb : ∀ x ∈ l, x < 256) :
    serialize ws = l ↔ ws = [padWord l 0, padWord l 4, padWord l 8, padWord l 12] := by
  have hp : Words [padWord l 0, padWord l 4, padWord l 8, padWord l 12] := by
    simp only [Words, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl) <;> exact padWord_lt l hb _
  constructor
  · intro h
    apply eq_of_wordsNum hw hp hn rfl
    rw [← leNum_serialize _ hw, ← leNum_serialize _ hp, h, serialize_padWords l hl hb]
  · rintro rfl
    exact serialize_padWords l hl hb

/-! ## Decryption undoes encryption -/

/-- The encryption of an encryption under the same key, nonce and counter is the message: each
byte is added to the same byte of the key stream twice. -/
theorem encryptWords_encryptWords (kw : List Nat) (c : Nat) (nw msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) :
    encryptWords kw c nw (encryptWords kw c nw msg) = msg := by
  have hlen := length_encryptWords kw c nw msg hkw hnw
  have hks : msg.length ≤ (keyStream kw c nw ((msg.length + 63) / 64)).length := by
    rw [length_keyStream kw c nw _ hkw hnw]; omega
  apply List.ext_getElem (by rw [length_encryptWords kw c nw _ hkw hnw, hlen])
  intro i h1 h2
  simp only [encryptWords, List.getElem_zipWith, List.length_zipWith, Nat.min_eq_left hks]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]


/-! ## Keys and nonces as fields -/

/-- The bytes of an array of little-endian fields of four bytes, in order, as the specification
reads them. -/
def fieldBytes {n : Nat} (v : Vector Millipede.Lib.LE4 n) : List Nat :=
  (v.toList.map fun f => f.bytes.toList.map UInt8.toNat).flatten

/-- An array of `n` fields has four bytes for each. -/
@[simp] theorem length_fieldBytes {n : Nat} (v : Vector Millipede.Lib.LE4 n) :
    (fieldBytes v).length = 4 * n := by
  have h : ∀ l : List Millipede.Lib.LE4, (l.map fun _ => 4).sum = 4 * l.length := by
    intro l; induction l <;> simp_all; omega
  simpa [fieldBytes, List.length_flatten, Function.comp_def] using h v.toList

/-- The words of a list of bytes are one for each four of them. -/
theorem length_leWords : ∀ l : List Nat, (leWords l).length = l.length / 4
  | _ :: _ :: _ :: _ :: rest => by simp [leWords, length_leWords rest]; omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [leWords]

/-- Words read from an array of fields one field at a time are the specification's words of its
bytes, and each is below `2^32`. -/
theorem fields_words {n : Nat} (v : Vector Millipede.Lib.LE4 n) (w : Vector UInt64 n)
    (h : ∀ j (hj : j < n), w[j].toNat = Millipede.Lib.decodeLE v[j].bytes.toList) :
    nats w = leWords (fieldBytes v) ∧ Words (nats w) := by
  have hw : nats w = v.toList.map fun f => leNum (f.bytes.toList.map UInt8.toNat) :=
    nats_eq_map w v _ fun j hj => by rw [h j hj, decodeLE_eq_leNum]
  refine ⟨?_, ?_⟩
  · rw [hw, fieldBytes, leWords_flatten _ (by simp), List.map_map]
    rfl
  · rw [hw]
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨f, -, rfl⟩ := hx
    rw [Millipede.Lib.toList_four]
    have := f.bytes[0].toNat_lt; have := f.bytes[1].toNat_lt
    have := f.bytes[2].toNat_lt; have := f.bytes[3].toNat_lt
    simp only [List.map_cons, List.map_nil, leNum, List.foldr_cons, List.foldr_nil]
    omega

/-- A sealed message is the ciphertext and then the tag over it, for the words of the key and the
nonce. -/
theorem aeadSeal_eq (K N A P kw nw ct tg : List Nat) (hk : kw = leWords K) (hn : nw = leWords N)
    (hct : ct = encryptWords kw 1 nw P)
    (htg : tg = mac ((serialize (blockOf (stateOf kw 0 nw))).take 32) (macData A ct)) :
    aeadSeal K N A P = ct ++ tg := by
  subst_vars
  simp only [aeadSeal, tag, macKey, block, initState, encrypt]

/-- An opening is the decryption when the tag over the ciphertext is the tag received, for the words
of the key and the nonce. -/
theorem aeadOpen_eq (K N A C R kw nw tg : List Nat) (hk : kw = leWords K) (hn : nw = leWords N)
    (htg : tg = mac ((serialize (blockOf (stateOf kw 0 nw))).take 32) (macData A C)) :
    aeadOpen K N A C R = if tg = R then some (encryptWords kw 1 nw C) else none := by
  subst_vars
  simp only [aeadOpen, tag, macKey, block, initState, encrypt]
  split <;> simp_all

/-- A difference of words gathered with `|||` stays zero exactly while each word equals the word
it is compared with. -/
theorem or_xor_eq_zero (d a b : Nat) : d ||| (a ^^^ b) = 0 ↔ d = 0 ∧ a = b := by
  rw [Nat.or_eq_zero_iff]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => h ▸ Nat.xor_self a⟩
  have := congrArg (· ^^^ b) h
  simpa [Nat.xor_assoc] using this

/-- The same for words of 64 bits. -/
theorem or_xor_eq_zero64 (d a b : UInt64) : d ||| (a ^^^ b) = 0 ↔ d = 0 ∧ a = b := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_or, UInt64.toNat_xor, UInt64.toNat_zero]
  exact or_xor_eq_zero _ _ _

/-- The bytes of a tag of four words are 16 bytes received exactly when each word is the
little-endian word of its four bytes, which is what comparing word by word checks. -/
theorem tags_match (tg : Vector UInt64 4) (R : List Nat) (hw : Words (nats tg))
    (hl : R.length = 16) (hb : ∀ x ∈ R, x < 256) :
    serialize (nats tg) = R ↔ ∀ j (h : j < 4), tg[j].toNat = padWord R (j * 4) := by
  rw [serialize_eq_iff _ _ hw (by simp [nats]) hl hb, nats, Millipede.Lib.toList_four]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ j hj
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

end Millipede.Examples.Rfc8439
