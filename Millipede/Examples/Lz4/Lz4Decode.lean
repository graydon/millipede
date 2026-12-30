module

public import Millipede.Examples.Lz4.Lz4DecodeProof

/-!
# The LZ4 block decoder

An LZ4 block is a run of sequences, each a token byte, the bytes that extend the literal length,
the literals, a two-byte little-endian offset and the bytes that extend the match length. The
token's high four bits are the number of literals and its low four bits the match length less
four, and a nibble of 15 is extended by the following bytes, each added to it, up to the first
that is not 255. A match copies `length` bytes from `offset` bytes back in the output, which may
overlap the bytes it writes. The last sequence of a block has literals and no match.

`decodeBlock` decompresses a block of at most `n` bytes into at most `m`, where `n` and `m` are
the capacities of the arrays that hold them. It is one loop that reads one input byte per
iteration and hands it to `stepByte`, which acts on the part of a sequence the byte belongs to,
so its declared cost is linear in `n`. Each part has its own function, from `takeToken` to
`takeMatchExt`, whose contract is that part of the machine `Decoder.step` of `Lz4DecodeProof`, and
`stepByte`'s contract is the whole step. A match is copied byte by byte by `copyBack`, so an
overlapping match repeats the bytes it has just written, as the format requires.

`decodeBlock.spec` says that the decoder computes exactly `Spec.decompress`, and it is memory-safe
for every input, because each write is guarded by a test of the room left and each match by a
test of the bytes written. Its loop invariant `Decoder.Tracks` says that the decoder's variables
are the machine's state after the bytes read, and `Decoder.Tracks.next` carries it over one byte.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede Millipede.Examples.Lz4.Decoder
-- the capacity of the array that holds a compressed block
variable {n : Nat}
-- the capacity of the array a block decompresses into
variable {m : Nat}

/-- The most bytes one call of `copyBack` copies: the `nibbleMax + minMatch` bytes after an offset
or the `extMore` bytes of an extension byte, with room to spare. -/
abbrev copyMax : Nat :=
  259

/-! ## The parts of a sequence -/

-- A token.
set_option mp.autoProve false in
mp def takeToken (v : &mut Vars) (b : UInt8) requires v.pos ≤ sizeMax ∧ v.off ≤ sizeMax ensures
  v' = Decoder.token v b.toUInt8 : Unit := do
  v.lit := b.toUInt64 >>> nibbleBits
  v.nibble := b &&& nibbleMax
  if v.lit == nibbleMax then
    v.state := Part.litLength
  else if v.lit == 0 then
    v.state := Part.offsetLow
  else
    v.state := Part.literal

mp prove takeToken by
  mp_vcgen
  mp_case post => simp_all [takeToken.Post, Decoder.token]
  mp_case obligation => mp_arith [takeToken.Pre]

-- An extension byte of the literal length, with `rest` bytes after it.
set_option mp.autoProve false in
mp def takeLitLength (v : &mut Vars) (b : UInt8) (rest : usize) requires
  v.pos ≤ sizeMax ∧ v.off ≤ sizeMax ensures
  Decoder.litLength rest v b.toUInt8 = if result then some v' else none : Bool := do
  -- more literals than bytes left is malformed, and the test keeps the sum below `2^33`
  if v.lit > rest.toUInt64 then
    return false
  v.lit := v.lit + b.toUInt64
  if b != extMore then
    v.state := Part.literal
  return true

mp prove takeLitLength by
  mp_vcgen
  mp_case post => simp_all [takeLitLength.Post, Decoder.litLength]
  mp_case obligation =>
    have := b.toNat_lt
    simp_all [takeLitLength.Pre, mp_scalar] <;> omega

-- A literal.
set_option mp.autoProve false in
mp def takeLiteral (v : &mut Vars) (dst : &mut (Arr UInt8 m)) (b : UInt8) requires
  v.pos ≤ m ∧ v.off ≤ m ∧ m ≤ sizeMax ensures
  Decoder.literal m (v.view dst) b.toUInt8 = if result then some (v'.view dst') else none : Bool :=
  do
  if v.pos >= m then
    return false
  dst[v.pos] := b
  v.pos := v.pos + 1
  v.lit := v.lit -% 1
  if v.lit == 0 then
    v.state := Part.offsetLow
  return true

mp prove takeLiteral by
  mp_vcgen
  mp_case post =>
    simp_all [takeLiteral.Post, takeLiteral.Pre, Decoder.literal, Vars.view,
        Millipede.Lib.Proof.take_set_succ] <;>
      omega
  mp_case obligation => mp_arith [takeLiteral.Pre]

-- The offset's low byte.
set_option mp.autoProve false in
mp def takeOffsetLow (v : &mut Vars) (b : UInt8) requires v.pos ≤ sizeMax ∧ v.off ≤ sizeMax ensures
  v' = Decoder.offsetLow v b.toUInt8 : Unit := do
  v.offLo := b
  v.state := Part.offsetHigh

mp prove takeOffsetLow by
  mp_vcgen
  mp_case post => simp_all [takeOffsetLow.Post, Decoder.offsetLow]

/-- Positive match offset reaching into the first `pos` bytes. -/
private abbrev ValidOffset (pos off : Nat) : Prop :=
  0 < off ∧ off ≤ pos

/-- Match copy count fits after `pos` inside an output array of capacity `m`. -/
private abbrev CopyFits (pos count m : Nat) : Prop :=
  pos + count ≤ m ∧ count ≤ copyMax ∧ m ≤ sizeMax

-- Copy `count` bytes of a match from `off` bytes before `pos`, one byte at a time, so that a
-- match that overlaps the bytes it writes repeats them.
set_option mp.autoProve false in
mp def copyBack (dst : &mut (Arr UInt8 m)) (pos : usize) (off : usize) (count : usize) requires
  ValidOffset pos off ∧ CopyFits pos count m ensures
  dst'.toList.take (pos + count) = Spec.copyMatch off (dst.toList.take pos) count : Unit := do
  for j in 0...<min count copyMax
      invariant pref _ =>
      dst'.toList.take (pos + min pref.length count) =
        Spec.copyMatch off (dst.toList.take pos) (min pref.length count) do
    dst[pos + j] := dst[pos + j - off]

mp prove copyBack by
  mp_vcgen
  mp_case loop_entry => simp [Spec.copyMatch]
  case loop_step.j.then =>
    -- the loop has copied all `count` bytes
    have hj := (Range.split_usize hsplit).1
    simp only [copyBack.Pre, ValidOffset, CopyFits, copyMax, decide_eq_true_eq] at h_pre h_then
    rw [length_range_usize, show min 259 count = min pref.length count by omega]
    exact hinv
  case loop_step.j.else =>
    -- one more byte of the match
    have hj := (Range.split_usize hsplit).1
    simp only [copyBack.Pre, ValidOffset, CopyFits, copyMax, decide_eq_true_eq] at h_pre h_else
    have prev : dst'.toList.take (pos + j) = Spec.copyMatch off (dst.toList.take pos) j := by
      rwa [show min pref.length count = j by omega] at hinv
    rw [List.length_append, List.length_singleton,
      show min (pref.length + 1) count = j + 1 by omega, ← Nat.add_assoc]
    exact
      take_copy_succ prev
        ⟨by omega, by omega, by omega, by
          simp
          omega⟩
  mp_case obligation =>
    have := (Range.split_usize hsplit).1
    mp_arith [copyBack.Pre, ValidOffset, CopyFits, copyMax]
  mp_case loop_exit =>
    simp only [copyBack.Pre, ValidOffset, CopyFits, copyMax, copyBack.Post, length_range_usize] at *
    rwa [show min 259 count = count by omega] at hinv

-- The offset's high byte, after which the first `nibble + minMatch` bytes of the match are
-- copied.
set_option mp.autoProve false in
mp def takeOffsetHigh (v : &mut Vars) (dst : &mut (Arr UInt8 m)) (b : UInt8) requires
  v.pos ≤ m ∧ v.off ≤ m ∧ m ≤ sizeMax ensures
  Decoder.offsetHigh m (v.view dst) b.toUInt8 = if result then some (v'.view dst') else none :
  Bool := do
  let off := v.offLo.toUsize + 256 * b.toUsize
  if off == 0 || off > v.pos then
    return false
  let count := v.nibble.toUsize + minMatch
  if count > m - v.pos then
    return false
  copyBack (&mut dst) v.pos off count
  v.off := off
  v.pos := v.pos + count
  if v.nibble == nibbleMax then
    v.state := Part.matchExt
  else
    v.state := Part.token
  return true

mp prove takeOffsetHigh by
  mp_vcgen
  mp_case post =>
    simp_all [takeOffsetHigh.Post, takeOffsetHigh.Pre, copyBack.Post, Decoder.offsetHigh,
        Decoder.copyIn, Decoder.offsetOf, Vars.view, sizeMax] <;>
      omega
  mp_case obligation pre =>
    have := b.toNat_lt
    have := v.offLo.toNat_lt
    have := v.nibble.toNat_lt
    simp_all [takeOffsetHigh.Pre, copyBack.Pre, ValidOffset, CopyFits, copyMax, mp_scalar] <;> omega

-- An extension byte of the match length, which copies that many more bytes of the match.
set_option mp.autoProve false in
mp def takeMatchExt (v : &mut Vars) (dst : &mut (Arr UInt8 m)) (b : UInt8) requires
  v.pos ≤ m ∧ v.off ≤ m ∧ m ≤ sizeMax ensures
  Decoder.matchExt m (v.view dst) b.toUInt8 = if result then some (v'.view dst') else none : Bool :=
  do
  if v.off == 0 || v.off > v.pos then
    return false
  let count := b.toUsize
  if count > m - v.pos then
    return false
  copyBack (&mut dst) v.pos v.off count
  v.pos := v.pos + count
  if b != extMore then
    v.state := Part.token
  return true

mp prove takeMatchExt by
  mp_vcgen
  mp_case post =>
    simp_all [takeMatchExt.Post, takeMatchExt.Pre, copyBack.Post, Decoder.matchExt, Decoder.copyIn,
        Vars.view] <;>
      omega
  mp_case obligation pre =>
    have := b.toNat_lt
    have := v.nibble.toNat_lt
    simp_all [takeMatchExt.Pre, copyBack.Pre, ValidOffset, CopyFits, copyMax, mp_scalar] <;> omega

/-! ## The decoder -/

-- One byte `b` of a block, with `rest` bytes after it, handed to the part of a sequence it belongs
-- to; false where the block is malformed or the output full.
set_option mp.autoProve false in
mp def stepByte (v : &mut Vars) (dst : &mut (Arr UInt8 m)) (b : UInt8) (rest : usize) requires
  v.pos ≤ m ∧ v.off ≤ m ∧ m ≤ sizeMax ensures
  Decoder.step m rest (v.view dst) b.toUInt8 = if result then some (v'.view dst') else none :
  Bool := do
  if v.state == Part.token then
    takeToken (&mut v) b
    return true
  else if v.state == Part.litLength then
    return takeLitLength (&mut v) b rest
  else if v.state == Part.literal then
    return takeLiteral (&mut v) (&mut dst) b
  else if v.state == Part.offsetLow then
    takeOffsetLow (&mut v) b
    return true
  else if v.state == Part.offsetHigh then
    return takeOffsetHigh (&mut v) (&mut dst) b
  else
    return takeMatchExt (&mut v) (&mut dst) b

mp prove stepByte by
  mp_vcgen
  mp_case pre =>
    simp_all [stepByte.Pre, takeToken.Pre, takeLitLength.Pre, takeLiteral.Pre, takeOffsetLow.Pre,
        takeOffsetHigh.Pre, takeMatchExt.Pre, sizeMax] <;>
      omega
  -- each arm takes one part of a sequence, whose contract is that part of the machine's step
  case post.then => exact step_token_view (by simpa using h_then) h_takeToken
  case post.else.then =>
    unfold stepByte.Post
    unfold takeLitLength.Post at h_takeLitLength
    rw [step_litLength_view (by simpa using h_then), h_takeLitLength]
    cases ‹Bool› <;> rfl
  case post.else.else.then => exact (step_literal_view (by simpa using h_then)).trans h_takeLiteral
  case post.else.else.else.then => exact step_offsetLow_view (by simpa using h_then) h_takeOffsetLow
  case post.else.else.else.else.then =>
    exact (step_offsetHigh_view (by simpa using h_then)).trans h_takeOffsetHigh
  case post.else.else.else.else.else =>
    exact (step_matchExt_view (by simp_all)).trans h_takeMatchExt

-- The block is the first `srcLen` bytes of `src`. The loop's invariant says that the decoder's
-- variables are the machine's state after the bytes read, or that it has returned an error
-- where the machine fails, and the block may end only after a sequence's literals, where the
-- offset would come next.
set_option mp.autoProve false in
public mp def decodeBlock (src : &(Arr UInt8 n)) (srcLen : usize)
  (dst : &mut (Arr UInt8 m)) requires srcLen ≤ n ∧ n ≤ sizeMax ∧ m ≤ sizeMax ensures
  (∀ k, result = ok k → k ≤ m) ∧
    ∀ out,
      Spec.decompress (src.toList.take srcLen) m = some out ↔
        result = ok out.length ∧ dst'.toList.take out.length = out :
  Result Unit usize := do
  let mut v : Vars := ⟨Part.token, 0, 0, 0, 0, 0⟩
  for i in 0...<min srcLen n
      invariant pref _ =>
      Decoder.Tracks m (src.toList.take srcLen) (min pref.length srcLen) result (v'.view dst') do
    if !stepByte (&mut v) (&mut dst) src[i] (srcLen - i - 1) then
      return err ()
  if v.state == Part.offsetLow then
    return ok v.pos
  return err ()

private theorem decodeBlock_take_len {n srcLen : Nat} (src : Arr UInt8 n)
    (hle : srcLen ≤ n) (hlt : srcLen < 2 ^ 32) :
    (src.toList.take srcLen).length = srcLen ∧ (src.toList.take srcLen).length < 2 ^ 32 := by
  have h1 : (src.toList.take srcLen).length = srcLen := by
    simp
    omega
  exact ⟨h1, by omega⟩

-- The proof is a simulation: each iteration is one step of the machine, by `stepByte`'s contract
-- and `Tracks.next`, and the end of the loop gives the postcondition by `post_end`. The block is
-- `input`, the first `srcLen` bytes of `src`, and its length is `srcLen`.
mp prove decodeBlock by
  mp_vcgen
  all_goals
    have hpre_le : srcLen ≤ n := h_pre.1
    have hpre_tail := h_pre.2.2
    have hpre_lt : srcLen < 2 ^ 32 := hpre_tail.2
    have htl := decodeBlock_take_len src hpre_le hpre_lt
    have hinput := htl.1
    have hlen := htl.2
  mp_case loop_entry => exact ⟨fun _ => rfl, by simpa using tracks_zero _ dst⟩
  case loop_step.i.then =>
    obtain rfl := hinv.1 (by simp)
    have hi := (Range.split_usize hsplit).1
    simp only [decide_eq_true_eq] at h_then
    rw [length_range_usize, show min n srcLen = min pref.length srcLen by omega]
    exact ⟨fun _ => rfl, hinv.2⟩
  all_goals
    try
      obtain rfl := hinv.1 (by simp)
      have hi := (Range.split_usize hsplit).1
      simp only [decide_eq_true_eq, Nat.not_le] at h_else
      have byte := ByteAt.ofArray src h_else hpre_le
      rw [show min pref.length srcLen = i by omega] at hinv
  case pre.Millipede.Examples.Lz4.stepByte.else =>
    have :=
      hinv.2.fits (blk := ⟨m, src.toList.take srcLen, hlen⟩)
        (by
          dsimp
          omega)
    simp_all [stepByte.Pre, decodeBlock.Pre] <;> omega
  case loop_step.i.else.then =>
    simp only [stepByte.Post, UInt8.ofNat_toNat, Nat.toUInt8_eq] at h_stepByte
    have hr : ‹Bool› = false := by cases ‹Bool› <;> simp_all
    rw [hr] at h_stepByte
    exact ⟨by simp, hinv.2.fail (blk := ⟨m, src.toList.take srcLen, hlen⟩) ⟨_, _, byte, h_stepByte⟩⟩
  case loop_step.i.else.else =>
    simp only [stepByte.Post, UInt8.ofNat_toNat, Nat.toUInt8_eq] at h_stepByte
    have hr : ‹Bool› = true := by cases ‹Bool› <;> simp_all
    rw [hr] at h_stepByte
    rw [List.length_append, List.length_singleton,
      show min (pref.length + 1) srcLen = i + 1 by omega]
    exact ⟨fun _ => rfl, hinv.2.next ⟨_, _, byte, h_stepByte⟩⟩
  mp_case obligation => mp_arith [decodeBlock.Pre]
  case loop_exit.i =>
    subst_vars
    exact post_err hinv.2
  all_goals
    subst_vars
    rw [length_range_usize, show min n srcLen = (src.toList.take srcLen).length by omega] at hinv
  case loop_exit.i.then =>
    exact post_end (blk := ⟨m, src.toList.take srcLen, hlen⟩) hinv.2 (by simpa using h_then)
  case loop_exit.i.else =>
    exact
      post_end_err (blk := ⟨m, src.toList.take srcLen, hlen⟩) hinv.2
        (by simpa [Vars.view] using h_else)

end Millipede.Examples.Lz4

mp unit
