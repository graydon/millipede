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

/-- An encryption has the length of its message. -/
@[simp] theorem length_encryptWords (kw : List Nat) (counter : Nat) (nw msg : List Nat)
    (hkw : kw.length = 8) (hnw : nw.length = 3) :
    (encryptWords kw counter nw msg).length = msg.length := by
  have hks : ∀ n c, (keyStream kw c nw n).length = 64 * n := by
    intro n; induction n with
    | zero => simp [keyStream]
    | succ n ih => intro c; simp [keyStream, ih, hkw, hnw]; omega
  simp [encryptWords, hks]; omega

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


/-- One more byte written through a writer whose data is `d` and whose position is `pos`: the
byte of the message added to the byte the code reads from the key stream `ks'`. -/
theorem encrypted_put {n : Nat} {kw nw : List Nat} {src : List UInt8} {k pos : Nat}
    {before ks : List Nat} {d : Vector UInt8 n} (hkw : kw.length = 8) (hnw : nw.length = 3)
    (hk : k < src.length)
    (h : Encrypted kw nw (src.map UInt8.toNat) k before (written (d.toList.map UInt8.toNat) pos) ks)
    (ks' : List Nat) (hks : ks' = if k % 64 = 0 then blockOf (stateOf kw (k / 64 + 1) nw) else ks)
    (r : UInt8) (hr : r.toNat = (serialize ks').getD (k % 64) 0) (hpos : pos < n) :
    Encrypted kw nw (src.map UInt8.toNat) (k + 1) before
      (written ((d.set pos (src[k] ^^^ r) hpos).toList.map UInt8.toNat) (pos + 1)) ks' := by
  rw [written_put]
  have := encrypted_succ hkw hnw (by simpa using hk) h ks' hks
  simpa [List.getD_eq_getElem?_getD, hk, hr, UInt8.toNat_xor] using this


/-- What one iteration of a loop that adds the key stream to a slice `src` through a writer keeps,
in the shape `mp_vcgen` gives it: the position after the write and the bytes written. The
iteration writes `src[i]` plus the byte `r` of the block `b` of the key stream, where `b` is a new
block at every 64th byte and the block `ks` of the last byte otherwise. -/
theorem stream_step {kw : Vector UInt64 8} {nw : Vector UInt64 3} {src : Slice UInt8} {n : Nat}
    {before : List Nat} {d : Vector UInt8 n} {ks b : Vector UInt64 16} {pref suff : List Nat}
    {i lo p q hi hi' qhi : Nat} {r : UInt8}
    (hsplit : ({ lo := 0, hi := 16384 } : Range usize).toList = pref ++ i :: suff)
    (hinv : p = lo + min pref.length src.toList.length ∧ hi' = hi ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min pref.length src.toList.length) before
        (written (d.toList.map UInt8.toNat) p) (nats ks)))
    (hlt : i < src.toList.length) (hx : q = p + 1 ∧ qhi = hi')
    (hks : Words (nats kw) → Words (nats nw) →
      nats b = if i % 64 = 0 then blockOf (stateOf (nats kw) (i / 64 + 1) (nats nw)) else nats ks)
    (hr : r.toNat = (serialize (nats b)).getD (i % 64) 0) (hp : 0 + p < n)
    (hsrc : 0 + i < src.toVector.size) :
    q = lo + min (pref ++ [i]).length src.toList.length ∧ qhi = hi ∧
      (Words (nats kw) → Words (nats nw) → Encrypted (nats kw) (nats nw)
        (src.toList.map UInt8.toNat) (min (pref ++ [i]).length src.toList.length) before
        (written ((d.set (0 + p) (src.toVector[0 + i] ^^^ r) hp).toList.map UInt8.toNat) q)
        (nats b)) := by
  obtain ⟨rfl, -⟩ := Range.split_usize hsplit
  obtain ⟨hp', hhi, hE⟩ := hinv
  obtain ⟨rfl, rfl⟩ := hx
  simp only [List.length_append, List.length_singleton, Nat.min_eq_left hlt,
    Nat.min_eq_left (Nat.le_of_lt hlt), Nat.zero_add] at hE hp' ⊢
  refine ⟨by omega, hhi, fun hk hn => ?_⟩
  have := encrypted_put (src := src.toList) (by simp [nats]) (by simp [nats]) hlt (hE hk hn)
    (nats b) (hks hk hn) r hr (by simpa using hp)
  simpa [Slice.toVector] using this

/-- A loop over `0...<16384` that stops at a length `len` that the counter `i` has reached has run
`len` times, as if it had run to the end. -/
theorem min_range_of_le {pref suff : List Nat} {i len : Nat}
    (hsplit : ({ lo := 0, hi := 16384 } : Range usize).toList = pref ++ i :: suff) (hlen : len ≤ i) :
    min ({ lo := 0, hi := 16384 } : Range usize).toList.length len = min pref.length len := by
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

end Millipede.Examples.Rfc8439
