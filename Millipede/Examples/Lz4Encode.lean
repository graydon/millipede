module

public import Millipede.Lib.Writer
public import Millipede.Examples.Lz4EncodeProof

/-!
# The LZ4 block encoder

`encodeBlock` compresses a block of at most 65536 bytes greedily: at each position it looks up the
last position with the same four-byte hash in `hashes`, and takes a match there when the bytes
agree and the offset fits in two bytes. Any value in the table is safe, because a candidate is
checked before it is used. It keeps the rules of the format's end of a block, which the reference
decoder relies on: no match starts in the last `matchLimit` bytes, the last `lastLiterals` bytes
are literals, and an input of at most `matchLimit` bytes is a single run of literals.
`matchLength`, `putLiterals`, `putMatch` and `putExt` are its parts.

The compressor writes through a sticky writer, so it tests for room once, at the end. Each part's
contract says which bytes of `Spec.format` it appends while the writer's flag holds, and that a
writer with room for them keeps its flag, which is `Enc.Appends` of `Lz4EncodeProof`. The loop
invariant `Enc.Progress` says that the bytes written so far are whole sequences that decode to
the input before the literals not yet written, and that with the room of `Spec.compressBound` the
flag holds. So `encodeBlock.spec` says two things: an output with the room of
`Spec.compressBound` of the input is enough, and a block it writes is well-formed and decodes to
the input, `Spec.Encodes`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

/-- The entries of the encoder's table of positions, one for each hash of four bytes. -/
public abbrev hashCount : Nat := 4096

/-- The multiplier of the hash of four bytes: Knuth's multiplicative constant, near `2^32` over the
golden ratio, as liblz4 uses. -/
public abbrev hashPrime : UInt64 := 2654435761

/-- The shift that keeps the high bits of the product of the hash. -/
public abbrev hashShift : UInt64 := 20

set_option mp.autoProve false in
mp def putExt (w : &mut Sticky UInt8) (rest : usize) requires rest ≤ blockMax
    ensures (w'.ok → w.ok ∧ w'.written = w.written ++ (Spec.extBytes rest).map UInt8.toNat) ∧
      (w.ok → w.pos + (rest / 255 + 1) ≤ w.end → w'.ok ∧ w'.pos = w.pos + (rest / 255 + 1)) ∧
      w'.end = w.end : Unit := do
  for _ in 0...<min (rest / 255) 258 invariant pref _ =>
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          List.replicate (min pref.length (rest / 255)) 255) ∧
      (w_ok → w.lo + (rest / 255 + 1) ≤ w.hi →
        w_ok' ∧ w'.lo = w.lo + min pref.length (rest / 255)) ∧ w'.hi = w.hi do
    w.put extMore
  w.put (rest % extMore).toUInt8

mp prove putExt by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [Lib.Writer.stickyPut.Post, putExt.Post, putExt.Pre, Nat.zero_add,
    Nat.sub_zero, Millipede.length_range_usize, Slice.toList_ofVector, and_self, ↓reduceIte,
    Nat.le_refl, Enc.map_extBytes, List.length_append, List.length_cons, List.length_nil,
    decide_eq_true_eq, Nat.not_le, Window.start_lo, Window.start_hi, Window.pos, Window.end,
    UInt8.toNat_ofNat, blockMax] at *
  all_goals try (mp_split_hyps; subst_vars)
  all_goals try grind [Enc.replicate_min_succ, List.append_assoc, written, Nat.min_def,
    Lib.Writer.stickyPut.Pre, sizeMax]
  -- the loop ends early only once it has written all the bytes of 255
  case loop_step.then =>
    rw [show min 258 (rest / 255) = min pref.length (rest / 255) by omega]
    exact ⟨‹_›, ‹_›, ‹_›⟩
  case loop_exit =>
    have hb : (UInt8.ofNat (rest % 255)).toNat = rest % 255 := by
      simp only [UInt8.toNat_ofNat']; omega
    rw [show min 258 (rest / 255) = rest / 255 by omega] at *
    simp only [hb] at *
    grind [List.append_assoc]

-- The offset and the extension of the match length of a sequence.
set_option mp.autoProve false in
mp def putMatch (w : &mut Sticky UInt8) (offset : usize) (mlen : usize)
    requires offset < 65536 ∧ 4 ≤ mlen ∧ mlen ≤ 65536
    ensures (w'.ok → w.ok ∧
        w'.written = w.written ++ (Spec.matchBytes offset mlen).map UInt8.toNat) ∧
      (w.ok → w.pos + (Spec.matchBytes offset mlen).length ≤ w.end →
        w'.ok ∧ w'.pos = w.pos + (Spec.matchBytes offset mlen).length) ∧ w'.end = w.end :
    Unit := do
  w.put (offset % 256).toUInt8
  w.put (offset / 256 % 256).toUInt8
  if mlen - minMatch >= nibbleMax then putExt (&mut w) (mlen - minMatch - nibbleMax)

mp prove putMatch by
  mp_vcgen
  all_goals simp only [putMatch.Pre, putMatch.Post, putExt.Pre, putExt.Post,
    Lib.Writer.stickyPut.Pre, Lib.Writer.stickyPut.Post, Spec.matchBytes, Spec.lengthExt,
    Window.pos, Window.end, decide_eq_true_eq, blockMax] at *
  all_goals try grind [List.append_assoc, Enc.map_extBytes, sizeMax]
  -- the extension of the match length, written after the offset
  case post.then =>
    simp only [h_then, ↓reduceIte, List.length_cons, Enc.length_extBytes, List.map_cons,
      Enc.map_extBytes] at *
    grind [List.append_assoc]

-- The four bytes at `i` as a little-endian number, which the compressor hashes and compares.
set_option mp.autoProve false in
public mp def read4 (s : &[UInt8]) (i : usize) requires i + 4 ≤ s.len
    ensures result = Enc.quad s.toList i : UInt64 :=
  s[i].toUInt64 ||| s[i + 1].toUInt64 <<< 8 ||| s[i + 2].toUInt64 <<< 16 ||| s[i + 3].toUInt64 <<< 24

mp prove read4 by
  mp_vcgen
  case post =>
    simp only [read4.Post, Nat.zero_add]
    rw [Enc.toNat_read4 _ _ (by first | omega | simp_all | (simp_all; omega))]
    try simp
  all_goals grind [read4.Pre, Millipede.sizeMax]

-- The length of the match between `a` and `b`, at least the four bytes already compared and at
-- most `limit`, over which the bytes at the two positions agree.
set_option mp.autoProve false in
public mp def matchLength (src : &[UInt8]) (a : usize) (b : usize) (limit : usize)
    requires a < b ∧ b + limit ≤ src.len ∧ 4 ≤ limit ∧ limit ≤ 65536
    ensures 4 ≤ result ∧ result ≤ limit ∧
      ∀ j, 4 ≤ j → j < result → src.toList[a + j]? = src.toList[b + j]? : usize := do
  let mut k : usize := minMatch
  for _ in 0...<blockMax invariant pref _ => 4 ≤ k' ∧ k' ≤ limit ∧
      ∀ j, 4 ≤ j → j < k' → src.toList[a + j]? = src.toList[b + j]? do
    if k >= limit then break
    if src[a + k] != src[b + k] then break
    k := k + 1
  k

mp prove matchLength by
  mp_vcgen
  all_goals try grind [matchLength.Pre, matchLength.Post, Millipede.sizeMax]
  all_goals try (
    obtain ⟨h4, hl, heq⟩ := hinv
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Nat.zero_add, decide_eq_true_eq,
      Nat.not_le] at *
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    by_cases hj : j < k'
    · exact heq j hj1 hj
    · obtain rfl : j = k' := by omega
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simpa [Slice.toVector] using ‹src.toVector[a + j] = src.toVector[b + j]›)

-- The token of a sequence with `litLen` literals and the match nibble `mTok`, then the extension
-- of the literal length.
set_option mp.autoProve false in
mp def putToken (w : &mut Sticky UInt8) (litLen : usize) (mTok : UInt8)
    requires litLen ≤ blockMax ∧ mTok < 16
    ensures (w'.ok → w.ok ∧
        w'.written = w.written ++ (Enc.tokenBytes litLen mTok).map UInt8.toNat) ∧
      (w.ok → w.pos + (Enc.tokenBytes litLen mTok).length ≤ w.end →
        w'.ok ∧ w'.pos = w.pos + (Enc.tokenBytes litLen mTok).length) ∧ w'.end = w.end :
    Unit := do
  let litTok := if litLen < nibbleMax then litLen else nibbleMax
  w.put (litTok * 16 + mTok.toUsize).toUInt8
  if litLen >= nibbleMax then putExt (&mut w) (litLen - nibbleMax)

mp prove putToken by
  mp_vcgen
  all_goals simp only [putToken.Pre, putToken.Post, putExt.Pre, putExt.Post,
    Lib.Writer.stickyPut.Pre, Lib.Writer.stickyPut.Post, Enc.tokenBytes, Spec.lengthExt,
    Window.pos, Window.end, decide_eq_true_eq, UInt8.toNat_ofNat', blockMax] at *
  all_goals try grind [List.append_assoc, Enc.map_extBytes, sizeMax]
  -- the extension of the literal length, written after the token
  case post.else.then =>
    simp only [h_then, ↓reduceIte, List.length_cons, Enc.length_extBytes, List.map_cons,
      Enc.map_extBytes, show min litLen 15 = 15 by omega] at *
    grind [List.append_assoc]

-- The literals of a sequence.
set_option mp.autoProve false in
mp def putRun (w : &mut Sticky UInt8) (lits : &[UInt8]) requires lits.len ≤ blockMax
    ensures (w'.ok → w.ok ∧ w'.written = w.written ++ lits.toList.map UInt8.toNat) ∧
      (w.ok → w.pos + lits.len ≤ w.end → w'.ok ∧ w'.pos = w.pos + lits.len) ∧ w'.end = w.end :
    Unit := do
  for k in 0...<min lits.len blockMax invariant pref _ =>
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          (lits.toList.take (min pref.length lits.toList.length)).map UInt8.toNat) ∧
      (w_ok → w.lo + lits.toList.length ≤ w.hi →
        w_ok' ∧ w'.lo = w.lo + min pref.length lits.toList.length) ∧ w'.hi = w.hi do
    w.put lits[k]

mp prove putRun by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try simp only [Lib.Writer.stickyPut.Post, Lib.Writer.stickyPut.Pre, putRun.Post,
    putRun.Pre, Nat.zero_add, Nat.sub_zero, Millipede.length_range_usize, Slice.toList_ofVector,
    and_self, ↓reduceIte, Nat.le_refl, List.length_append, List.length_cons, List.length_nil,
    decide_eq_true_eq, Nat.not_le, Slice.toVector, Vector.getElem_mk, List.getElem_toArray,
    Slice.len, Window.pos, Window.end, Window.start_lo, Window.start_hi, blockMax] at *
  all_goals try (mp_split_hyps; subst_vars)
  all_goals try grind [List.append_assoc, Enc.take_min_succ, List.take_length, Nat.min_def,
    written, sizeMax]

-- The token of a sequence, with the match nibble `mTok`, then its literals.
set_option mp.autoProve false in
mp def putLiterals (w : &mut Sticky UInt8) (lits : &[UInt8]) (mTok : UInt8)
    requires lits.len ≤ 65536 ∧ mTok < 16
    ensures (w'.ok → w.ok ∧
        w'.written = w.written ++ (Spec.literalBytes lits.toList mTok).map UInt8.toNat) ∧
      (w.ok → w.pos + (Spec.literalBytes lits.toList mTok).length ≤ w.end →
        w'.ok ∧ w'.pos = w.pos + (Spec.literalBytes lits.toList mTok).length) ∧ w'.end = w.end :
    Unit := do
  putToken (&mut w) lits.len mTok
  putRun (&mut w) (&lits)

mp prove putLiterals by
  mp_vcgen
  all_goals simp only [putLiterals.Pre, putLiterals.Post, putToken.Pre, putToken.Post,
    putRun.Pre, putRun.Post, Enc.literalBytes_eq, List.map_append, List.length_append,
    Window.pos, Window.end, Slice.toList_ofVector, Slice.len, blockMax] at *
  all_goals try (mp_split_hyps; simp only [Nat.zero_add, Nat.sub_zero, ↓reduceIte,
    and_self, Window.start_lo, Window.start_hi, Vector.toList, Slice.toVector] at *)
  all_goals grind [List.append_assoc, sizeMax]

-- The literals start at `anchor` and the search is at `pos`. The invariant is `Enc.Progress`.
set_option mp.autoProve false in
public mp def encodeBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 hashCount)) (dst : &mut [UInt8])
    requires src.len ≤ 65536
    ensures (Spec.compressBound src.len ≤ dst.len → ∃ k, result = ok k) ∧
      ∀ k, result = ok k → k ≤ dst.len ∧ Spec.Encodes src.toList (dst'.toList.take k) :
    Result Unit usize := do
  let len := src.len
  let mut w := dst.sticky
  let mut anchor : usize := 0
  let mut pos : usize := 0
  if len > matchLimit then
    for _ in 0...<blockMax invariant pref _ => Enc.Progress src.toList dst.len anchor' pos' w_ok'
        (written (dst'.toList.map UInt8.toNat) w'.lo) w'.lo w'.hi do
      if pos + matchLimit > len then break
      let v := read4 src pos
      let h := ((v *% hashPrime) >>> hashShift) % hashCount
      let cand := hashes[h.toUsize]
      hashes[h.toUsize] := pos.toUInt64
      if cand < pos.toUInt64 && pos.toUInt64 - cand < offsetLimit &&
          read4 src cand.toUsize == v then
        let start := cand.toUsize
        let mlen := matchLength src start pos (len - pos - lastLiterals)
        putLiterals (&mut w) (&src[anchor...<pos])
          (if mlen - minMatch < nibbleMax then (mlen - minMatch).toUInt8 else nibbleMax)
        putMatch (&mut w) (pos - start) mlen
        pos := pos + mlen
        anchor := pos
      else
        pos := pos + 1
  putLiterals (&mut w) (&src[anchor...<len]) 0
  w.finish

mp prove encodeBlock by
  mp_vcgen
  -- the preconditions of the calls and the obligations of the arithmetic, the loop's from the
  -- invariant, leaving the goals of the paths
  all_goals try (
    fail_if_success show Enc.Progress _ _ _ _ _ _ _ _
    fail_if_success show encodeBlock.Post _ _ _ _ _ _
    try (have := hinv.order; have := hinv.inside)
    grind [encodeBlock.Pre, putLiterals.Pre, putMatch.Pre, matchLength.Pre, matchLength.Post,
      read4.Pre, sizeMax, Range.bounds_of_split])
  -- the path out of the loop keeps the invariant, and the paths with contradictory tests
  all_goals try (first | assumption | contradiction)
  all_goals
    mp_split_hyps
    simp only [read4.Post, matchLength.Post, putLiterals.Post, putMatch.Post, encodeBlock.Post,
      Slice.toList_ofVector, Slice.toList_toVector, Enc.ite_slice, and_self, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, true_and, Scalar.toNat_usize,
      Scalar.toNat_u64, beq_iff_eq, decide_eq_true_eq] at *
  -- nothing is written before the loop
  case loop_entry.then => exact Enc.Progress.init (by simp [*, written]) ‹_› ‹_›
  -- a step of the search without a match
  all_goals try (exact hinv.skip (by omega))
  -- a sequence with the match the search found, in each of the two cases of its token's nibble
  case loop_step.then.else.then.then.then.then | loop_step.then.else.then.then.then.else =>
    first
      | rw [show (UInt8.ofNat (r - 4)).toNat = min (r - 4) 15 by
          simp only [UInt8.toNat_ofNat']; omega] at h_putLiterals
      | rw [show UInt8.toNat 15 = min (r - 4) 15 by simp only [UInt8.reduceToNat]; omega]
          at h_putLiterals
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h_then_2),
      UInt64.toNat_ofNat', UInt64.reduceToNat, Window.pos, Window.end, sizeMax] at *
    obtain ⟨hlong, hlimit, hrest⟩ := h_matchLength
    simp only [*] at h_putLiterals h_putMatch hrest ⊢
    have w := Enc.Appends.trans ⟨h_putLiterals.1, h_putLiterals.2.1⟩
      ⟨h_putMatch.1, h_putMatch.2.1⟩
    exact hinv.extend (Enc.Match.ofSearch (by omega) (by omega) (by grind) (by omega) hlong hlimit
      hrest) w (by first | rfl | exact h_putMatch.2.2)
  -- the last literals, after the loop or without it, complete the block when the flag holds,
  -- and the flag holds when the output has the room of `compressBound`
  case loop_exit.then.then | loop_exit.then.else =>
    have hw : Enc.Appends _ _ _ _ _ _ _ _ := ⟨h_putLiterals.1, h_putLiterals.2.1⟩
    clear h_putLiterals
    simp only [Window.pos, Window.end, UInt8.reduceToNat, *] at hw
    have hc := hinv.close hw (List.take_of_length_le (by simp))
    clear hinv
    have := w.inside
    try simp only [Slice.len] at *
    first
      | refine ⟨fun _ => ⟨_, rfl⟩, fun k hk => ?_⟩
        cases hk
        refine ⟨by omega, hc.1 (by simp [*]) _ ?_⟩
        simp only [written, List.map_take, *]
      | refine ⟨fun hroom => ?_, fun k hk => by cases hk⟩
        have := hc.2 hroom
        simp_all
  case post.else.then | post.else.else =>
    have hw : Enc.Appends true _ _ _ _ _ _ _ :=
      ⟨fun hb => ⟨rfl, h_putLiterals.1 hb⟩, fun _ hr => h_putLiterals.2.1 trivial hr⟩
    clear h_putLiterals
    simp only [Window.pos, Window.end, UInt8.reduceToNat, *] at hw
    have hc := (Enc.Progress.init (src := src.toList) (by simp [written]) rfl rfl).close hw
      (by simp)
    have := w.inside
    try simp only [Slice.len] at *
    first
      | refine ⟨fun _ => ⟨_, rfl⟩, fun k hk => ?_⟩
        cases hk
        refine ⟨by omega, hc.1 (by simp [*]) _ ?_⟩
        simp only [written, List.map_take, *]
      | refine ⟨fun hroom => ?_, fun k hk => by cases hk⟩
        have := hc.2 hroom
        simp_all

end Millipede.Examples.Lz4

mp unit
