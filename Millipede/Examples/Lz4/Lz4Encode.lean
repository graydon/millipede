module

public import Millipede.Lib.Writer
public import Millipede.Examples.Lz4.Lz4EncodeProof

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

private theorem sticky_chain {ok ok₁ ok₂ : Bool} {out out₁ out₂ : List Nat}
    {lo lo₁ lo₂ hi hi₁ hi₂ : Nat} {b₁ b₂ : List Nat}
    (h₁ : (ok₁ = true → ok = true ∧ out₁ = out ++ b₁) ∧
      (ok = true → lo + b₁.length ≤ hi → ok₁ = true ∧ lo₁ = lo + b₁.length) ∧ hi₁ = hi)
    (h₂ : (ok₂ = true → ok₁ = true ∧ out₂ = out₁ ++ b₂) ∧
      (ok₁ = true → lo₁ + b₂.length ≤ hi₁ → ok₂ = true ∧ lo₂ = lo₁ + b₂.length) ∧ hi₂ = hi₁) :
    (ok₂ = true → ok = true ∧ out₂ = out ++ (b₁ ++ b₂)) ∧
      (ok = true → lo + (b₁.length + b₂.length) ≤ hi →
        ok₂ = true ∧ lo₂ = lo + (b₁.length + b₂.length)) ∧ hi₂ = hi := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.2.2.trans h₁.2.2⟩
  · obtain ⟨h1, rfl⟩ := h₂.1 h
    obtain ⟨h0, rfl⟩ := h₁.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h₁.2.1 h (by omega)
    obtain ⟨h2, hl2⟩ := h₂.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

private theorem sticky_loop_step {ok ok₁ ok₂ : Bool} {out out₁ out₂ : List Nat}
    {lo lo₁ lo₂ hi hi₁ hi₂ need len₁ : Nat} {b₁ b₂ : List Nat} (hle : len₁ + b₂.length ≤ need)
    (h₁ : (ok₁ = true → ok = true ∧ out₁ = out ++ b₁) ∧
      (ok = true → lo + need ≤ hi → ok₁ = true ∧ lo₁ = lo + len₁) ∧ hi₁ = hi)
    (h₂ : (ok₂ = true → ok₁ = true ∧ out₂ = out₁ ++ b₂) ∧
      (ok₁ = true → lo₁ + b₂.length ≤ hi₁ → ok₂ = true ∧ lo₂ = lo₁ + b₂.length) ∧ hi₂ = hi₁) :
    (ok₂ = true → ok = true ∧ out₂ = out ++ (b₁ ++ b₂)) ∧
      (ok = true → lo + need ≤ hi → ok₂ = true ∧ lo₂ = lo + (len₁ + b₂.length)) ∧ hi₂ = hi := by
  refine ⟨fun h => ?_, fun h hroom => ?_, h₂.2.2.trans h₁.2.2⟩
  · obtain ⟨h1, rfl⟩ := h₂.1 h
    obtain ⟨h0, rfl⟩ := h₁.1 h1
    exact ⟨h0, List.append_assoc _ _ _⟩
  · obtain ⟨h1, hl1⟩ := h₁.2.1 h hroom
    obtain ⟨h2, hl2⟩ := h₂.2.1 h1 (by omega)
    exact ⟨h2, by omega⟩

private theorem hash_idx_lt (v : UInt64) : ((v * 2654435761) >>> 20 % 4096).toNat < 4096 := by
  rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)

set_option mp.autoProve false in
mp def putExt (w : &mut StickyWriter UInt8) (rest : usize) requires rest ≤ blockMax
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
  all_goals try simp only [Lib.Writer.stickyPut.Post, Lib.Writer.stickyPut.Pre, putExt.Post,
    putExt.Pre, Nat.zero_add, Nat.sub_zero, Millipede.length_range_usize, Slice.toList_ofVector,
    and_self, ↓reduceIte, Nat.le_refl, Enc.map_extBytes, List.length_append, List.length_cons,
    List.length_nil, decide_eq_true_eq, Nat.not_le, Window.start_lo, Window.start_hi, Window.pos,
    Window.end, UInt8.reduceToNat, sizeMax] at *
  all_goals try
    fail_if_success show (_ = true → _) ∧ _
    first
      | (exfalso; (try simp only [Scalar.toNat_usize] at *); omega)
      | omega
      | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case loop_entry =>
    rw [Nat.zero_min, List.replicate_zero, List.append_nil, Nat.add_zero]
    exact ⟨fun h => ⟨h, rfl⟩, fun h _ => ⟨h, rfl⟩, True.intro⟩
  -- the loop ends early only once it has written all the bytes of 255
  case loop_step.then =>
    rw [show min 258 (rest / 255) = min pref.length (rest / 255) by omega]
    exact hinv
  case loop_step.else =>
    revert hinv; revert h_stickyPut
    try simp only [*]
    intro h_stickyPut hinv
    have hs := sticky_loop_step (by simp only [List.length_cons, List.length_nil]; omega)
      hinv h_stickyPut.1
    rw [Enc.replicate_min_succ (show pref.length < rest / 255 by omega)]
    refine ⟨hs.1, fun h hr => ?_, hs.2.2⟩
    have := hs.2.1 h hr
    simp only [List.length_cons, List.length_nil] at this
    exact ⟨this.1, by omega⟩
  case loop_exit =>
    have hb : (UInt8.ofNat (rest % 255)).toNat = rest % 255 := by
      simp only [UInt8.toNat_ofNat']; omega
    have hmin : min 258 (rest / 255) = rest / 255 := by omega
    rw [hmin] at hinv
    revert hinv; revert h_stickyPut
    try simp only [*]
    intro h_stickyPut hinv
    have hs := sticky_loop_step (by simp only [List.length_cons, List.length_nil]; omega)
      hinv h_stickyPut.1
    simp only [List.length_cons, List.length_nil] at hs
    exact hs

-- The offset and the extension of the match length of a sequence.
set_option mp.autoProve false in
mp def putMatch (w : &mut StickyWriter UInt8) (offset : usize) (mlen : usize)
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
    Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero,
    Slice.toList_ofVector, Slice.toList_toVector, and_self, ↓reduceIte,
    decide_eq_true_eq, sizeMax] at *
  all_goals try
    fail_if_success show (_ = true → _) ∧ _
    first
      | (exfalso; (try simp only [Scalar.toNat_usize] at *); omega)
      | omega
      | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case post.else =>
    revert h_stickyPut; revert h_stickyPut_2
    try simp only [*]
    intro h_stickyPut_2 h_stickyPut
    have hc := sticky_chain h_stickyPut.1 h_stickyPut_2.1
    simp only [↓reduceIte, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append] at hc ⊢
    exact hc
  -- the extension of the match length, written after the offset
  case post.then =>
    revert h_stickyPut; revert h_stickyPut_2; revert h_putExt
    try simp only [*]
    intro h_putExt h_stickyPut_2 h_stickyPut
    have h_len : (List.map UInt8.toNat (Spec.extBytes (mlen - 4 - 15))).length =
        (mlen - 4 - 15) / 255 + 1 := by simp only [List.length_map, Enc.length_extBytes]
    rw [← h_len] at h_putExt
    have h₁₂ := sticky_chain (b₁ := [(UInt8.ofNat (offset % 256)).toNat])
      (b₂ := [(UInt8.ofNat (offset / 256 % 256)).toNat]) h_stickyPut.1 h_stickyPut_2.1
    have hc := sticky_chain h₁₂ h_putExt
    simp only [↓reduceIte, List.length_cons, List.length_nil, Enc.length_extBytes,
      List.map_cons, Enc.map_extBytes, List.cons_append, List.nil_append,
      List.length_append, List.length_replicate, Nat.zero_add,
      show (offset % 256).toUInt8 = UInt8.ofNat (offset % 256) from rfl,
      show (offset / 256 % 256).toUInt8 = UInt8.ofNat (offset / 256 % 256) from rfl] at hc ⊢
    refine ⟨hc.1, fun h hr => ?_, hc.2.2⟩
    have := hc.2.1 h (by omega)
    exact ⟨this.1, by omega⟩

-- The four bytes at `i` as a little-endian number, which the compressor hashes and compares.
set_option mp.autoProve false in
public mp def read4 (s : &[UInt8]) (i : usize) requires i + 4 ≤ s.len
    ensures result = Enc.quad s.toList i : UInt64 :=
  s[i].toUInt64 ||| s[i + 1].toUInt64 <<< 8 ||| s[i + 2].toUInt64 <<< 16 ||| s[i + 3].toUInt64 <<< 24

mp prove read4 by
  mp_vcgen
  case post =>
    simp only [read4.Post, Nat.zero_add]
    rw [Enc.toNat_read4 _ _ (by omega)]
    simp only [Slice.toList_toVector]
  all_goals
    exfalso
    try have := s.bounded
    (try simp only [read4.Pre, Slice.len, Scalar.toNat_usize, Scalar.toNat_u64,
      Scalar.bound, UInt64.reduceToNat, sizeMax] at *)
    omega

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
  case loop_entry =>
    simp only [matchLength.Pre] at *
    refine ⟨by omega, by omega, fun j hj1 hj2 => by omega⟩
  case loop_step.then | loop_step.else.then | loop_exit =>
    try simp only [matchLength.Post] at *
    exact hinv
  case loop_step.else.else =>
    obtain ⟨h4, hl, heq⟩ := hinv
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Nat.zero_add, decide_eq_true_eq,
      Nat.not_le] at *
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    by_cases hj : j < k'
    · exact heq j hj1 hj
    · obtain rfl : j = k' := by omega
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simpa [Slice.toVector] using ‹src.toVector[a + j] = src.toVector[b + j]›
  all_goals
    exfalso
    try have := src.bounded
    (try simp only [matchLength.Pre, Slice.len, Nat.zero_add, decide_eq_true_eq, Nat.not_le,
      sizeMax, Scalar.toNat_usize, Scalar.bound] at *)
    omega

-- The token of a sequence with `litLen` literals and the match nibble `mTok`, then the extension
-- of the literal length.
set_option mp.autoProve false in
mp def putToken (w : &mut StickyWriter UInt8) (litLen : usize) (mTok : UInt8)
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
    Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero,
    Slice.toList_ofVector, Slice.toList_toVector, and_self, ↓reduceIte,
    decide_eq_true_eq, sizeMax] at *
  all_goals try
    fail_if_success show (_ = true → _) ∧ _
    first
      | (exfalso; (try simp only [Scalar.toNat_usize, Scalar.bound, sizeMax] at *); omega)
      | omega
      | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case post.then.then =>
    exfalso; omega
  case post.then.else =>
    revert h_stickyPut
    try simp only [*]
    intro h_stickyPut
    simp only [↓reduceIte, Nat.zero_add, List.length_cons, List.length_nil, List.map_cons,
      List.map_nil, show min litLen 15 = litLen by omega] at h_stickyPut ⊢
    exact h_stickyPut.1
  -- the extension of the literal length, written after the token
  case post.else.then =>
    revert h_stickyPut; revert h_putExt
    try simp only [*]
    intro h_putExt h_stickyPut
    have h_len : (List.map UInt8.toNat (Spec.extBytes (litLen - 15))).length =
        (litLen - 15) / 255 + 1 := by simp only [List.length_map, Enc.length_extBytes]
    rw [← h_len] at h_putExt
    have hc := sticky_chain h_stickyPut.1 h_putExt
    simp only [↓reduceIte, List.length_cons, List.length_nil, Enc.length_extBytes,
      List.map_cons, Enc.map_extBytes, List.cons_append, List.nil_append,
      List.length_append, List.length_replicate, Nat.zero_add,
      show (15 * 16 + mTok.toNat).toUInt8 = UInt8.ofNat (15 * 16 + mTok.toNat) from rfl,
      show min litLen 15 = 15 by omega] at hc ⊢
    refine ⟨hc.1, fun h hr => ?_, hc.2.2⟩
    have := hc.2.1 h (by omega)
    exact ⟨this.1, by omega⟩
  case post.else.else =>
    exfalso; omega

-- The literals of a sequence.
set_option mp.autoProve false in
mp def putRun (w : &mut StickyWriter UInt8) (lits : &[UInt8]) requires lits.len ≤ blockMax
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
    Slice.len, Window.pos, Window.end, Window.start_lo, Window.start_hi, sizeMax] at *
  all_goals try
    fail_if_success show (_ = true → _) ∧ _
    first
      | (exfalso; (try simp only [Scalar.toNat_usize] at *); omega)
      | omega
      | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case loop_entry.k =>
    rw [Nat.zero_min, List.take_zero, List.map_nil, List.append_nil, Nat.add_zero]
    exact ⟨fun h => ⟨h, rfl⟩, fun h _ => ⟨h, rfl⟩, True.intro⟩
  case loop_step.k.then =>
    rw [show min 65536 lits.toList.length = min pref.length lits.toList.length by omega]
    exact hinv
  case loop_step.k.else =>
    revert hinv; revert h_stickyPut
    try simp only [*]
    intro h_stickyPut hinv
    have hs := sticky_loop_step (by simp only [List.length_cons, List.length_nil]; omega)
      hinv h_stickyPut.1
    rw [Enc.take_min_succ (show pref.length < lits.toList.length by omega)]
    refine ⟨hs.1, fun h hr => ?_, hs.2.2⟩
    have := hs.2.1 h hr
    simp only [List.length_cons, List.length_nil] at this
    exact ⟨this.1, by omega⟩
  case loop_exit.k =>
    rw [show min 65536 lits.toList.length = lits.toList.length by omega, List.take_length] at hinv
    exact hinv

-- The token of a sequence, with the match nibble `mTok`, then its literals.
set_option mp.autoProve false in
mp def putLiterals (w : &mut StickyWriter UInt8) (lits : &[UInt8]) (mTok : UInt8)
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
    Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero,
    Slice.toList_ofVector, Slice.toList_toVector, Slice.len, and_self, ↓reduceIte, sizeMax] at *
  all_goals try
    fail_if_success show (_ = true → _) ∧ _
    first
      | (exfalso; (try simp only [Scalar.toNat_usize] at *); omega)
      | omega
      | grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
  case post =>
    revert h_putToken; revert h_putRun
    try simp only [*]
    intro h_putRun h_putToken
    have hc := sticky_chain
      (b₁ := List.map UInt8.toNat (Enc.tokenBytes lits.toList.length mTok.toNat))
      (b₂ := List.map UInt8.toNat lits.toList)
      (by simp only [List.length_map]; exact h_putToken)
      (by simp only [List.length_map]; exact h_putRun)
    simp only [List.length_map] at hc
    exact hc

-- The literals start at `anchor` and the search is at `pos`. The invariant is `Enc.Progress`.
set_option mp.autoProve false in
public mp def encodeBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 hashCount)) (dst : &mut [UInt8])
    requires src.len ≤ 65536
    ensures (Spec.compressBound src.len ≤ dst.len → ∃ k, result = ok k) ∧
      ∀ k, result = ok k → k ≤ dst.len ∧ Spec.Encodes src.toList (dst'.toList.take k) :
    Result Unit usize := do
  let len := src.len
  let mut w := dst.stickyWriter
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
  -- close obligations (`Lean.Order.bot`) and call/slice preconditions before path goals
  all_goals try
    first
      | (show Lean.Order.bot _
         exfalso
         (try simp only [hash_idx_lt, UInt64.reduceToNat, Scalar.toNat_usize, Scalar.bound,
           Scalar.toNat_u64, sizeMax] at *)
         omega)
      | (fail_if_success show Enc.Progress _ _ _ _ _ _ _ _
         fail_if_success unfold encodeBlock.Post
         fail_if_success show (_ → ∃ k, _) ∧ _
         try (have := hinv.order; have := hinv.inside)
         try have := src.bounded
         try have := dst.bounded
         try have := w.inside
         try have := w'.inside
         simp only [encodeBlock.Pre, putLiterals.Pre, putMatch.Pre, matchLength.Pre, matchLength.Post,
           read4.Pre, sizeMax, hash_idx_lt, Slice.len, Nat.zero_add, Nat.sub_zero,
           Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Enc.ite_slice,
           UInt8.toNat_ofNat', UInt8.reduceToNat, and_self, ↓reduceIte, UInt64.toNat_ofNat',
           UInt64.reduceToNat, Scalar.toNat_usize, Scalar.bound, Scalar.toNat_u64,
           decide_eq_true_eq] at *
         first
           | omega
           | (try simp only [*, Vector.length_toList, List.length_take, List.length_drop]
              omega)
           | grind only [Slice.bounded, Window.inside, Range.bounds_of_split, Enc.Progress.order,
               Enc.Progress.inside, Vector.length_toList, List.length_take, List.length_drop,
               sizeMax, hash_idx_lt])
  -- the path out of the loop keeps the invariant
  case loop_step.then.then => exact hinv
  all_goals
    mp_split_hyps
    simp only [read4.Post, matchLength.Post, putLiterals.Post, putMatch.Post, encodeBlock.Post,
      Slice.toList_ofVector, Slice.toList_toVector, Enc.ite_slice, and_self, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, true_and, Scalar.toNat_usize,
      Scalar.toNat_u64, beq_iff_eq, decide_eq_true_eq] at *
  -- nothing is written before the loop
  case loop_entry.then => exact Enc.Progress.init (by simp [*, written]) ‹_› ‹_›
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
    exact hinv.extend (Enc.Match.ofSearch (by omega) (by omega) (by grind only) (by omega) hlong
      hlimit hrest) w (by first | rfl | exact h_putMatch.2.2)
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
  -- remaining paths: search step without a match, or contradictory tests
  all_goals first | exact hinv.skip (by omega) | contradiction

end Millipede.Examples.Lz4

mp unit
