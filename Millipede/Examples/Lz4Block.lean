module

public import Millipede.Lib.Writer
public import Millipede.Examples.Lz4Proof

/-!
# The LZ4 block format

An LZ4 block is a run of sequences, each a token byte, the bytes that extend the literal length,
the literals, a two-byte little-endian offset and the bytes that extend the match length. The
token's high four bits are the number of literals and its low four bits the match length less
four, and a nibble of 15 is extended by the following bytes, each added to it, up to the first
that is not 255. A match copies `length` bytes from `offset` bytes back in the output, which may
overlap the bytes it writes. The last sequence of a block has literals and no match.

`decodeBlock` decompresses a block of at most `n` bytes into at most `m`, where `n` and `m` are
the capacities of the arrays that hold them, through a read cursor over its input and a write cursor over its output. It is
memory-safe for every input, which its proved specification says, because each read and write is
guarded by a test of the cursor's room and each match is tested against the bytes written. It is
one loop that consumes one input byte per iteration, as a machine over the parts of a sequence,
and copies at most 255 bytes of a match per byte it reads, so its declared cost is linear in `n`.
A match is copied byte by byte from the output array beside the writer, so an overlapping match
repeats the bytes it has just written, as the format requires.

`encodeBlock` compresses a block of at most 65536 bytes greedily: at each position it looks up the
last position with the same four-byte hash in `hashes`, and takes a match there when the bytes
agree and the offset fits in two bytes. Any value in the table is safe, because a candidate is
checked before it is used. The compressor writes through a sticky writer, so it tests for room
once, at the end. It keeps the rules of the format that the reference decoder relies on: the last
five bytes are literals and no match starts in the last twelve. `matchLength`, `putLiterals`,
`putMatch` and `putExt` are its parts, each with a contract that bounds the lengths it handles
and says which bytes it appends. Its proved specification says that the block it writes
decompresses, under `Spec.decompress`, to its input.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

-- the capacity of the array that holds a compressed block
variable {n : Nat}
-- the capacity of the array a block decompresses into
variable {m : Nat}

/-! ## Decompression -/

-- The machine's states are the part of a sequence the next byte belongs to: 0 the token, 1 the
-- literal length's extension, 2 the literals, 3 and 4 the offset, 5 the match length's extension.
-- The block may end only after its literals, in state 3. The loop's invariant says that its
-- variables are the state of `Decoder.step` after the bytes read, or that it has returned an
-- error where that machine fails, and each copy loop's that the bytes written are the match's
-- first bytes. `Lz4Proof` relates the machine to `Spec.decompress`.
set_option mp.autoProve false in
mp def decodeBlock (src : &(Arr UInt8 n)) (srcLen : usize) (dst : &mut (Arr UInt8 m))
    requires srcLen ≤ n ∧ n ≤ sizeMax ∧ m ≤ sizeMax
    ensures (∀ k, result = ok k → k ≤ m) ∧ ∀ out,
      Spec.decompress (src.toList.take srcLen) m = some out ↔
        result = ok out.length ∧ dst'.toList.take out.length = out : Result Unit usize := do
  let mut c := src.cursor
  c.dropBack (c.len - srcLen)
  let mut w := dst.writer
  let mut state : UInt64 := 0
  let mut lit : UInt64 := 0
  let mut nibble : UInt8 := 0
  let mut offLo : UInt8 := 0
  let mut off : usize := 0
  -- each iteration consumes one byte, so `n` iterations read every byte of the block
  for _ in 0...<n invariant pref _ => c'.hi = srcLen ∧ (w'.hi = m ∧ w'.lo ≤ m) ∧ c'.lo ≤ srcLen ∧
      (result = none → c'.lo = min pref.length srcLen) ∧
      Decoder.Tracks m (src.toList.take srcLen) c'.lo result
        ⟨state', lit', nibble', offLo', off', dst'.toList.take w'.lo⟩ do
    if c.len == 0 then break
    let b := c.peek
    c.advance 1
    if state == 0 then
      lit := b.toUInt64 >>> 4
      nibble := b &&& 15
      if lit == 15 then state := 1
      else if lit == 0 then state := 3
      else state := 2
    else if state == 1 then
      -- more literals than bytes left is malformed, and the test keeps the sum below `2^33`
      let rest := c.len
      if lit > rest.toUInt64 then return err ()
      lit := lit + b.toUInt64
      if b != 255 then state := 2
    else if state == 2 then
      if w.len == 0 then return err ()
      w.put b
      lit := lit -% 1
      if lit == 0 then state := 3
    else if state == 3 then
      offLo := b
      state := 4
    else if state == 4 then
      off := offLo.toUsize + b.toUsize * 256
      if off == 0 || off > w.pos then return err ()
      -- the match's first `nibble + 4` bytes, byte by byte, so an overlapping match repeats itself
      for _ in 0...<min (nibble.toUInt64 + 4) 19 invariant pref _ => w'.hi = m ∧
          (result = none → w'.lo = w.lo + min pref.length (nibble.toNat + 4) ∧
            dst'.toList.take w'.lo =
              Spec.copyMatch off (dst.toList.take w.lo) (min pref.length (nibble.toNat + 4))) ∧
          (result ≠ none → result = some (err ()) ∧ m < w.lo + (nibble.toNat + 4)) do
        if w.len == 0 || off > w.pos then return err ()
        w.put dst[w.pos - off]
      if nibble == 15 then state := 5 else state := 0
    else
      -- an extension byte of the match length copies that many more bytes of the match
      if off == 0 then return err ()
      for _ in 0...<min b.toUInt64 255 invariant pref _ => w'.hi = m ∧
          (result = none → w'.lo = w.lo + min pref.length b.toNat ∧
            dst'.toList.take w'.lo =
              Spec.copyMatch off (dst.toList.take w.lo) (min pref.length b.toNat)) ∧
          (result ≠ none → result = some (err ()) ∧ (m < w.lo + b.toNat ∨ w.lo < off)) do
        if w.len == 0 || off > w.pos then return err ()
        w.put dst[w.pos - off]
      if b != 255 then state := 0
  if state == 3 then return ok w.pos
  return err ()

-- The proof's goals are the steps of the loops and the postcondition. `grind` proves most of the
-- steps of the main loop, the second pass the steps through states 0, 1 and 3, and the third the
-- postcondition. The last pass normalizes the rest, which are the paths through the literals and
-- the matches, and closes each with the lemma of `Lz4Proof` for its path. Its goals are many and
-- their contexts large, so it runs with half as much again as the default bound on its work.
set_option mp.proofHeartbeats 600000 in
mp prove decodeBlock by
  mp_vcgen
  all_goals try grind [decodeBlock.Pre, Millipede.Range.bounds_of_split, Millipede.sizeMax]
  all_goals try (
    have hr : result = none := hinv.1 (by simp)
    subst hr
    obtain ⟨-, hhi, hwhi, -, hlo, htr⟩ := hinv
    have hlo := hlo rfl
    refine ⟨by simp, by grind, by grind, by grind, by grind, ?_⟩
    first
      | apply Decoder.tracks_ok htr (by omega) (by simp; omega)
      | apply Decoder.tracks_err htr (by omega) (by simp; omega)
    simp_all [Decoder.step]; done)
  all_goals try (
    show decodeBlock.Post _ _ _ _ _
    mp_split_hyps
    simp only [beq_iff_eq, not_true_eq_false, false_implies, Range.toList, List.length_map,
      List.length_range', Scalar.toNat_usize, Nat.sub_zero, decodeBlock.Pre, Millipede.sizeMax] at *
    subst_vars
    simp only [true_implies, reduceCtorEq] at *
    simp only [decodeBlock.Post]
    first
      | exact Decoder.post_err (by assumption) (by simp; omega) (by simp; omega)
      | exact Decoder.post_end (by assumption) (by simp; omega) (by simp; omega) rfl
          (by have := w'.inside; omega) rfl
      | exact Decoder.post_end_err (by assumption) (by simp; omega) (by simp; omega)
          (by assumption))
  all_goals (
    mp_split_hyps
    try have hsp0 := Range.split_eq hsplit
    try (obtain ⟨hsp, hsp'⟩ := hsp0; rw [Nat.eq_iff_le_and_ge] at hsp')
    simp only [reduceCtorEq, not_false_eq_true, List.cons_ne_nil, ne_eq,
      not_true_eq_false, false_implies, implies_true, forall_const, Scalar.toNat_usize,
      Scalar.toNat_u64, Scalar.bound_usize, Scalar.bound_u64, Nat.sub_zero, decodeBlock.Pre,
      Millipede.sizeMax, Range.toList, List.length_map, List.length_range', List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero, beq_iff_eq,
      decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt8.toNat_toUInt64,
      UInt64.reduceToNat, Nat.reducePow, bne_iff_ne, Decidable.not_not] at *
    mp_split_hyps
    subst_vars
    try simp only [forall_const, reduceCtorEq, not_false_eq_true, Option.some.injEq] at *
    mp_split_hyps
    try (obtain rfl := ‹_ = (err () : Result Unit Nat)›)
    try have hw' := w'.inside
    try have hx := x.inside
    try have hbl := (src[c'.lo]'(by omega)).toNat_lt
    try (obtain rfl := Decoder.tracks_five (by assumption) (by omega) (by omega) (by omega)
          (by assumption) (by assumption) (by assumption) (by assumption) (by assumption))
    try (have hg := Decoder.good_src (by assumption) (by omega) (by omega) (by omega)
         obtain ⟨-, hgn, -, -, -, hgo⟩ := hg)
    try simp only at hgn
    try simp only [List.length_take, Vector.length_toList, UInt64.reduceToNat] at hgo
    repeat' apply And.intro
    all_goals try exact True.intro
    all_goals try omega
    all_goals try (simp only [Nat.zero_min, Spec.copyMatch]; done)
    all_goals first
      | (apply Decoder.tracks_start <;> omega)
      | (apply Decoder.tracks_full (by assumption) <;> omega)
      | (apply Decoder.tracks_write (by assumption) <;>
          first | omega | (exact Decoder.ite_of_pos (by first | assumption | decide)) |
            (exact Decoder.ite_of_neg (by first | assumption | decide)))
      | (apply Decoder.tracks_badOff (by assumption) <;> omega)
      | (apply Decoder.tracks_matchFull (by assumption) <;> omega)
      | (apply Decoder.tracks_match (by assumption) <;>
          first | assumption | omega | (exact Decoder.ite_of_pos (by first | assumption | decide)) |
            (exact Decoder.ite_of_neg (by first | assumption | decide)))
      | (apply Decoder.tracks_extFull (by assumption) <;> omega)
      | (apply Decoder.tracks_ext (by assumption) <;>
          first | assumption | omega | (exact Decoder.ite_of_pos (by first | assumption | decide)) |
            (exact Decoder.ite_of_neg (by first | assumption | decide)))
      | (apply Decoder.copy_congr (by assumption) (by omega))
      | (apply Decoder.take_copy_step (by assumption) <;> omega)
      | skip
    done)

/-! ## Compression -/

-- The extension of a length of at least 15: `rest` is the length less 15, written as bytes of 255
-- and one smaller byte.
set_option mp.autoProve false in
mp def putExt (w : &mut Sticky UInt8) (rest : usize) requires rest ≤ 65536
    ensures w'.ok → w.ok ∧ w'.written = w.written ++ (Enc.extBytes rest).map UInt8.toNat :
    Unit := do
  for _ in 0...<min (rest / 255) 258 invariant pref _ =>
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          List.replicate (min pref.length (rest / 255)) 255) do
    w.put 255
  w.put (rest % 255).toUInt8

mp prove putExt by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try grind (gen := 32) [putExt.Pre, putExt.Post, Lib.Writer.stickyPut.Pre,
    Lib.Writer.stickyPut.Post, Millipede.Range.bounds_of_split, Millipede.sizeMax,
    List.append_assoc, List.append_nil, Enc.map_extBytes, Enc.replicate_min_succ,
    Millipede.length_range_usize, UInt8.toNat_ofNat]
  next =>
    intro hok
    obtain ⟨h1, h2⟩ := hinv hok
    refine ⟨h1, ?_⟩
    rw [h2, Millipede.length_range_usize]
    simp only [putExt.Pre, decide_eq_true_eq] at *
    congr 2; omega
  next =>
    mp_split_hyps
    simp only [Lib.Writer.stickyPut.Post, Nat.zero_add, Nat.sub_zero, List.length_append,
      List.length_cons, List.length_nil, decide_eq_true_eq, Nat.not_le, Slice.toList_ofVector,
      and_self, ↓reduceIte, Nat.le_refl] at *
    grind [Enc.replicate_min_succ, List.append_assoc]
  next =>
    mp_split_hyps
    simp only [Lib.Writer.stickyPut.Post, putExt.Post, Nat.zero_add, Nat.sub_zero,
      Millipede.length_range_usize, Slice.toList_ofVector, and_self, ↓reduceIte, Nat.le_refl,
      Enc.map_extBytes] at *
    grind [List.append_assoc, putExt.Pre]

-- The offset and the extension of the match length of a sequence.
set_option mp.autoProve false in
mp def putMatch (w : &mut Sticky UInt8) (offset : usize) (mlen : usize)
    requires offset < 65536 ∧ 4 ≤ mlen ∧ mlen ≤ 65536
    ensures w'.ok → w.ok ∧
      w'.written = w.written ++ (Enc.matchBytes offset mlen).map UInt8.toNat : Unit := do
  w.put (offset % 256).toUInt8
  w.put (offset / 256 % 256).toUInt8
  if mlen - 4 >= 15 then putExt (&mut w) (mlen - 4 - 15)

mp prove putMatch by
  mp_vcgen
  all_goals try grind (gen := 32) [putMatch.Pre, putMatch.Post, putExt.Pre, putExt.Post,
    Lib.Writer.stickyPut.Pre, Lib.Writer.stickyPut.Post, Millipede.sizeMax,
    List.append_assoc, List.append_nil, Enc.matchBytes]

-- The four bytes at `i` as a little-endian number, which the compressor hashes and compares.
set_option mp.autoProve false in
mp def read4 (s : &[UInt8]) (i : usize) requires i + 4 ≤ s.len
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
mp def matchLength (src : &[UInt8]) (a : usize) (b : usize) (limit : usize)
    requires a < b ∧ b + limit ≤ src.len ∧ 4 ≤ limit ∧ limit ≤ 65536
    ensures 4 ≤ result ∧ result ≤ limit ∧
      ∀ j, 4 ≤ j → j < result → src.toList[a + j]? = src.toList[b + j]? : usize := do
  let mut k : usize := 4
  for _ in 0...<65536 invariant pref _ => 4 ≤ k' ∧ k' ≤ limit ∧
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

-- The token of a sequence, with the match nibble `mTok`, then its literals.
set_option mp.autoProve false in
mp def putLiterals (w : &mut Sticky UInt8) (lits : &[UInt8]) (mTok : UInt8)
    requires lits.len ≤ 65536 ∧ mTok < 16
    ensures w'.ok → w.ok ∧
      w'.written = w.written ++ (Enc.litBytes lits.toList mTok).map UInt8.toNat : Unit := do
  let litLen := lits.len
  let litTok := if litLen < 15 then litLen else 15
  w.put (litTok * 16 + mTok.toUsize).toUInt8
  if litLen >= 15 then putExt (&mut w) (litLen - 15)
  for k in 0...<min litLen 65536 invariant pref _ =>
      (w_ok' → w_ok ∧ written (w_data'.toList.map UInt8.toNat) w'.lo =
        written (w_data.toList.map UInt8.toNat) w.lo ++
          (lits.toList.take (min pref.length lits.toList.length)).map UInt8.toNat) do
    w.put lits[k]

mp prove putLiterals by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals try grind (gen := 32) [putLiterals.Pre, putLiterals.Post, putExt.Pre, putExt.Post,
    Lib.Writer.stickyPut.Pre, Lib.Writer.stickyPut.Post, Millipede.Range.bounds_of_split,
    Millipede.sizeMax, List.append_assoc, List.append_nil, Enc.map_litBytes, Enc.take_min_succ,
    Millipede.length_range_usize, UInt8.toNat_ofNat, Enc.ite_min_15]
  all_goals
    mp_split_hyps
    simp only [Lib.Writer.stickyPut.Post, putExt.Post, putLiterals.Post, putLiterals.Pre,
      Nat.zero_add, Nat.sub_zero, Millipede.length_range_usize, Slice.toList_ofVector, and_self,
      ↓reduceIte, Nat.le_refl, Enc.map_litBytes, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq, Nat.not_le,
      Slice.toVector, Vector.getElem_mk, List.getElem_toArray, Slice.len] at *
    try subst_vars
  all_goals first
    | grind [List.append_assoc, Enc.take_min_succ, putExt.Pre, List.take_length, Nat.min_def]
    | (intro hok; obtain ⟨h1, h2⟩ := hinv hok; refine ⟨h1, ?_⟩; rw [h2]; congr 3; omega)

-- The literals start at `anchor` and the search is at `pos`. The invariant says that the bytes
-- written so far are whole sequences that decompress to the input before `anchor`, and the
-- last sequence's literals then complete it.
set_option mp.autoProve false in
mp def encodeBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 4096)) (dst : &mut [UInt8])
    requires src.len ≤ 65536
    ensures ∀ k, result = ok k → k ≤ dst.len ∧
      ∀ cap, src.len ≤ cap → Spec.decompress (dst'.toList.take k) cap = some src.toList :
    Result Unit usize := do
  let len := src.len
  let mut w := dst.sticky
  let mut anchor : usize := 0
  let mut pos : usize := 0
  if len >= 13 then
    for _ in 0...<65536 invariant pref _ => anchor' ≤ pos' ∧ pos' ≤ src.len ∧
        (w_ok' → Enc.Prefix (written (dst'.toList.map UInt8.toNat) w'.lo)
          (src.toList.take anchor')) do
      if pos + 12 > len then break
      let v := read4 src pos
      let h := ((v *% 2654435761) >>> 20) % 4096
      let cand := hashes[h.toUsize]
      hashes[h.toUsize] := pos.toUInt64
      if cand < pos.toUInt64 && pos.toUInt64 - cand < 65536 && read4 src cand.toUsize == v then
        let start := cand.toUsize
        let mlen := matchLength src start pos (len - pos - 5)
        putLiterals (&mut w) (&src[anchor...<pos]) (if mlen - 4 < 15 then (mlen - 4).toUInt8 else 15)
        putMatch (&mut w) (pos - start) mlen
        pos := pos + mlen
        anchor := pos
      else
        pos := pos + 1
  putLiterals (&mut w) (&src[anchor...<len]) 0
  w.finish

mp prove encodeBlock by
  mp_vcgen
  all_goals try grind [encodeBlock.Pre, encodeBlock.Post, putLiterals.Pre, putMatch.Pre,
    matchLength.Pre, matchLength.Post, read4.Pre, Millipede.sizeMax,
    Millipede.Range.bounds_of_split]
  all_goals
    mp_split_hyps
    simp only [read4.Post, matchLength.Post, putLiterals.Post, putMatch.Post, encodeBlock.Pre,
      Slice.toList_ofVector, Slice.toList_toVector, Enc.ite_slice, and_self, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, List.take_zero, true_and, Scalar.toNat_usize,
      Scalar.toNat_u64, beq_iff_eq, decide_eq_true_eq] at *
  -- Nothing is written before the loop.
  case loop_entry =>
    refine ⟨by omega, by omega, fun _ => ?_⟩
    rw [show x.lo = 0 by omega]
    exact Enc.prefix_nil
  -- A sequence with a match extends the invariant, in each of the two cases of its token.
  all_goals try (
    refine ⟨by omega, by omega, fun hb => ?_⟩
    obtain ⟨-, -, hm⟩ := ‹4 ≤ _ ∧ _ ≤ _ ∧ ∀ j, _›
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.toNat_ofNat] at *
    apply Enc.prefix_step anchor' pos' hm <;> first
      | assumption | omega | (exact Eq.symm ‹_›) | grind | (simp [UInt8.toNat_ofNat]; omega))
  -- The last literals complete the block, after the loop or without it.
  case loop_exit =>
    intro k hk
    obtain rfl : w.lo = k := by cases hk; rfl
    have hlw := w.inside
    simp only [Slice.len] at *
    refine ⟨by omega, fun cap hcap => ?_⟩
    obtain ⟨hok, hw⟩ := ‹_ = true → w_ok' = true ∧ _› ‹_›
    have he : List.take anchor' src.toList ++ x.toList = src.toList := by
      rw [‹x.toList = _›, List.take_of_length_le (l := List.drop anchor' src.toList) (by simp),
        List.take_append_drop]
    rw [← he]
    refine Enc.decompress_of_prefix (‹w_ok' = true → _› hok) ?_ ?_
    · rw [List.map_take]
      simp only [written, UInt8.toNat_zero] at * <;> grind
    · rw [← List.length_append, he] <;> omega
  case post =>
    intro k hk
    obtain rfl : w.lo = k := by cases hk; rfl
    have hlw := w.inside
    simp only [Slice.len] at *
    refine ⟨by omega, fun cap hcap => ?_⟩
    have hw := ‹_ = true → _› ‹_›
    rw [show src.toList = [] ++ x.toList by simp [*]]
    refine Enc.decompress_of_prefix Enc.prefix_nil ?_ ?_
    · rw [List.map_take]
      simp only [written, UInt8.toNat_zero] at * <;> grind
    · simp only [List.length_nil, Nat.zero_add, *] <;> omega

end Millipede.Examples.Lz4

mp unit
