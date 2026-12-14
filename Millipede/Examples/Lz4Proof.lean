module

public import Millipede.Examples.Lz4Spec
public import Millipede.Meta.Ops

/-!
# The facts behind the proofs of the LZ4 codec

The decoder `decodeBlock` of `Millipede.Examples.Lz4Block` reads a block one byte at a time, as a
machine over the parts of a sequence, while `Spec.parse` reads it one sequence at a time. This
module relates the two, so that the decoder's own proof is a simulation of one step of the
machine per byte.

`Decoder.step` is the effect of one byte on the decoder's variables, `DState`, and
`Decoder.upto` the state after the first bytes of a block. `Decoder.rest` gives, for a state and
the bytes left, what `Spec.decompress` makes of the whole block: the parse of the bytes left,
taken up where the state stands. `Decoder.rest_cons` says that one step keeps it, `rest_nil`
that the end of the block agrees with the decoder's test at the end, and `Decoder.upto_rest`
puts them together by induction over the bytes read. The decoder's invariant `Decoder.Tracks`
says that its variables are `upto` of the bytes it has read, and `Decoder.finish_upto` is what
the decoder's last test gives.

The compressor `encodeBlock` writes a block one sequence at a time. `Enc.litBytes` and
`Enc.matchBytes` are the bytes of a sequence's two halves as its parts write them, and
`Enc.blockFrom_seq` says that the parse of a sequence followed by more bytes is that sequence's
output followed by the parse of the rest. The compressor's invariant `Enc.Prefix` says that the
bytes written so far parse to the input before the literals not yet written. `Enc.copyMatch_take`
says that a match whose bytes agree with the bytes it replaces copies the input, which
`Enc.prefix_step` uses to extend the invariant by one sequence, and `Enc.decompress_of_prefix`
closes the block with its last literals.
-/

@[expose] public section

namespace Millipede.Examples.Lz4.Spec

/-! ## Facts of the specification -/

theorem length_copyMatch (offset : Nat) (out : List UInt8) (count : Nat) :
    (copyMatch offset out count).length = out.length + count := by
  induction count generalizing out <;> simp_all [copyMatch]; omega

theorem copyMatch_add (offset : Nat) (out : List UInt8) (a b : Nat) :
    copyMatch offset out (a + b) = copyMatch offset (copyMatch offset out a) b := by
  induction a generalizing out with
  | zero => simp [copyMatch]
  | succ a ih => rw [Nat.add_right_comm]; exact ih _

theorem copyMatch_one (offset : Nat) (out : List UInt8) :
    copyMatch offset out 1 = out ++ [out.getD (out.length - offset) 0] := rfl

theorem length_expand (out : List UInt8) (seqs : List Seq) :
    out.length ≤ (expand out seqs).length := by
  induction seqs generalizing out with
  | nil => simp [expand]
  | cons s rest ih =>
    have := ih (copyMatch s.offset (out ++ s.lits) s.length)
    simp only [expand, length_copyMatch, List.length_append] at *
    omega

/-- An extension starting from `acc` is the extension from zero, plus `acc`. -/
theorem extend_eq (acc : Nat) (bytes : List UInt8) :
    extend acc bytes = (extend 0 bytes).map fun t => ⟨acc + t.value, t.rest⟩ := by
  induction bytes generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    simp only [extend]
    split
    · rw [ih, ih 255, Option.map_map]; congr 1; funext t; simp only [Function.comp, Nat.add_assoc]
    · simp

/-- An extension reads at least one byte and gives at least what it started from. -/
theorem extend_some {acc : Nat} {bytes : List UInt8} {t : Taken} (h : extend acc bytes = some t) :
    acc ≤ t.value ∧ t.rest.length < bytes.length := by
  induction bytes generalizing acc with
  | nil => simp [extend] at h
  | cons b rest ih =>
    simp only [extend] at h
    split at h
    · have := ih h; simp; omega
    · cases h; simp

theorem lengthOf_some {nibble base : Nat} {bytes : List UInt8} {t : Taken}
    (h : lengthOf nibble base bytes = some t) :
    base + nibble ≤ t.value ∧ t.rest.length ≤ bytes.length := by
  unfold lengthOf at h
  split at h
  · have := extend_some h; omega
  · cases h; simp

/-- The parse of a block does not depend on its number of steps, when there are as many as the
block has bytes. -/
theorem parseFrom_eq (f : Nat) (bytes : List UInt8) (h : bytes.length ≤ f) :
    parseFrom f bytes = parse bytes := by
  unfold parse
  suffices ∀ f g bytes, bytes.length ≤ f → bytes.length ≤ g → parseFrom f bytes = parseFrom g bytes
    from this _ _ _ h (Nat.le_refl _)
  intro f
  induction f with
  | zero => intro g bytes hf _; cases bytes <;> cases g <;> simp_all [parseFrom]
  | succ f ih =>
    intro g bytes hf hg
    cases g with
    | zero => cases bytes <;> simp_all [parseFrom]
    | succ g =>
      cases bytes with
      | nil => simp [parseFrom]
      | cons token bytes =>
        simp only [parseFrom]
        cases hl : lengthOf (token.toNat / 16) 0 bytes with
        | none => rfl
        | some lit =>
          have hlit := lengthOf_some hl
          simp only [Option.bind_some]
          split; · rfl
          split
          · rfl
          · rfl
          · rename_i lo hi rest hdrop
            have hrest : rest.length + 2 ≤ lit.rest.length := by
              have := congrArg List.length hdrop; simp at this; omega
            cases hm : lengthOf (token.toNat % 16) 4 rest with
            | none => rfl
            | some len =>
              have := lengthOf_some hm
              simp only [Option.bind_some]
              rw [ih g len.rest (by simp at hf; omega) (by simp at hg; omega)]

/-- The expansion of the rest of a block after the bytes `out`, when its sequences parse, reach
back into bytes written and fit in `cap`. A block is this after nothing. -/
def blockFrom (cap : Nat) (out bytes : List UInt8) : Option (List UInt8) :=
  (parse bytes).bind fun seqs =>
    if reaches out.length seqs ∧ (expand out seqs).length ≤ cap then some (expand out seqs)
    else none

theorem decompress_eq (block : List UInt8) (cap : Nat) :
    decompress block cap = blockFrom cap [] block :=
  rfl

/-- The output `out` at the end of a block, when it fits. -/
def ending (cap : Nat) (out : List UInt8) : Option (List UInt8) :=
  if out.length ≤ cap then some out else none

/-- The rest of a block after a match's offset `off`, when its token's low nibble is `nibble`: the
extension of the match length, then the next sequences. -/
def afterOffset (cap : Nat) (out : List UInt8) (nibble off : Nat) (bytes : List UInt8) :
    Option (List UInt8) :=
  (lengthOf nibble 4 bytes).bind fun len =>
    if 0 < off ∧ off ≤ out.length then blockFrom cap (copyMatch off out len.value) len.rest
    else none

/-- The rest of a block after the literals of a sequence: nothing, which ends the block, or the
offset and what follows it. -/
def afterLits (cap : Nat) (out : List UInt8) (nibble : Nat) : List UInt8 → Option (List UInt8)
  | [] => ending cap out
  | [_] => none
  | lo :: hi :: bytes => afterOffset cap out nibble (lo.toNat + 256 * hi.toNat) bytes

/-- The rest of a block that starts with `count` literals. -/
def withLits (cap : Nat) (out : List UInt8) (count nibble : Nat) (bytes : List UInt8) :
    Option (List UInt8) :=
  if bytes.length < count then none
  else afterLits cap (out ++ bytes.take count) nibble (bytes.drop count)

/-- A block that starts with a token is the token's literals and what follows them. -/
theorem blockFrom_cons (cap : Nat) (out : List UInt8) (token : UInt8) (bytes : List UInt8) :
    blockFrom cap out (token :: bytes) = (lengthOf (token.toNat / 16) 0 bytes).bind fun lit =>
      withLits cap out lit.value (token.toNat % 16) lit.rest := by
  simp only [blockFrom, parse, List.length_cons, parseFrom]
  cases hl : lengthOf (token.toNat / 16) 0 bytes with
  | none => rfl
  | some lit =>
    have hlit := lengthOf_some hl
    simp only [Option.bind_some, withLits]
    split; · rfl
    rename_i hlen
    split
    · rename_i hdrop
      simp [afterLits, hdrop, ending, reaches, expand, copyMatch]
    · rename_i hdrop; simp [afterLits, hdrop]
    · rename_i lo hi rest hdrop
      have hrest : rest.length + 2 ≤ lit.rest.length := by
        have := congrArg List.length hdrop; simp at this; omega
      simp only [hdrop, afterLits, afterOffset]
      cases hm : lengthOf (token.toNat % 16) 4 rest with
      | none => rfl
      | some len =>
        have hm' := lengthOf_some hm
        rw [Option.bind_some, Option.bind_some, parseFrom_eq _ _ (by omega)]
        cases hp : parse len.rest with
        | none => simp [blockFrom, hp]
        | some seqs =>
          simp only [Option.map_some, Option.bind_some, reaches, expand, blockFrom, hp,
            length_copyMatch, List.length_append, List.length_take]
          have h0 : (len.value == 0) = false := by simp; omega
          rw [h0, Bool.false_or]
          repeat' split
          all_goals simp_all

end Millipede.Examples.Lz4.Spec

namespace Millipede.Examples.Lz4.Decoder

open Millipede.Examples.Lz4.Spec

/-! ## The decoder as a machine -/

/-- The variables of `decodeBlock` between two bytes, with the bytes it has written. This is
proof-only data. -/
structure DState where
  /-- the part of a sequence the next byte belongs to: 0 the token, 1 the literal length's
  extension, 2 the literals, 3 and 4 the offset, 5 the match length's extension -/
  state : UInt64
  /-- the literal length read so far, or the literals left -/
  lit : UInt64
  /-- the token's low nibble, the match length less four -/
  nibble : UInt8
  /-- the offset's low byte -/
  offLo : UInt8
  /-- the match's offset -/
  off : Nat
  /-- the bytes written -/
  out : List UInt8

/-- The state before the first byte. -/
def init : DState := ⟨0, 0, 0, 0, 0, []⟩

/-- `count` bytes of a match at `off` after `out`, when they fit in `cap`. -/
def copyIn (cap off : Nat) (out : List UInt8) (count : Nat) : Option (List UInt8) :=
  if out.length + count ≤ cap then some (copyMatch off out count) else none

/-- The effect of the byte `b` on the decoder's variables, with `rest` bytes after it and room for
`cap` bytes of output, or `none` where the decoder returns an error. -/
def step (cap rest : Nat) (s : DState) (b : UInt8) : Option DState :=
  if s.state == 0 then
    some { s with lit := b.toUInt64 >>> 4, nibble := b &&& 15,
                  state := if b.toUInt64 >>> 4 == 15 then 1 else if b.toUInt64 >>> 4 == 0 then 3
                    else 2 }
  else if s.state == 1 then
    if s.lit > rest.toUInt64 then none
    else some { s with lit := s.lit + b.toUInt64, state := if b != 255 then 2 else s.state }
  else if s.state == 2 then
    if cap ≤ s.out.length then none
    else some { s with out := s.out ++ [b], lit := s.lit - 1,
                       state := if s.lit - 1 == 0 then 3 else s.state }
  else if s.state == 3 then some { s with offLo := b, state := 4 }
  else if s.state == 4 then
    if s.offLo.toNat + b.toNat * 256 == 0 || s.offLo.toNat + b.toNat * 256 > s.out.length then none
    else (copyIn cap (s.offLo.toNat + b.toNat * 256) s.out (s.nibble.toNat + 4)).map fun out =>
      { s with off := s.offLo.toNat + b.toNat * 256, out,
               state := if s.nibble == 15 then 5 else 0 }
  else if s.off == 0 || s.off > s.out.length then none
  else (copyIn cap s.off s.out b.toNat).map fun out =>
    { s with out, state := if b != 255 then 0 else s.state }

/-- The state after the first `i` bytes of `input`, or `none` where the decoder has returned an
error. -/
def upto (cap : Nat) (input : List UInt8) : Nat → Option DState
  | 0 => some init
  | i + 1 => (upto cap input i).bind fun s =>
    match input[i]? with
    | some b => step cap (input.length - (i + 1)) s b
    | none => none

/-- What the decoder gives at the end of its input. -/
def finish (s : DState) : Option (List UInt8) := if s.state == 3 then some s.out else none

/-- The facts that every state the decoder reaches keeps. This is a proposition. -/
structure Good (cap : Nat) (s : DState) : Prop where
  /-- the output fits -/
  fits : s.out.length ≤ cap
  /-- the nibble is one -/
  nibble : s.nibble.toNat < 16
  /-- the state is one of six -/
  state : s.state.toNat ≤ 5
  /-- an extended literal length is at least 15 -/
  lit1 : s.state = 1 → 15 ≤ s.lit.toNat
  /-- some literals are left -/
  lit2 : s.state = 2 → 0 < s.lit.toNat
  /-- the offset of a match being extended reaches into the output -/
  off : s.state.toNat = 5 → 0 < s.off ∧ s.off ≤ s.out.length

/-- What the rest of a block gives from the state `s`: the parse of the bytes left, taken up where
the state stands. -/
def rest (cap : Nat) (s : DState) (bytes : List UInt8) : Option (List UInt8) :=
  if s.state == 0 then blockFrom cap s.out bytes
  else if s.state == 1 then
    (extend s.lit.toNat bytes).bind fun t => withLits cap s.out t.value s.nibble.toNat t.rest
  else if s.state == 2 then withLits cap s.out s.lit.toNat s.nibble.toNat bytes
  else if s.state == 3 then afterLits cap s.out s.nibble.toNat bytes
  else if s.state == 4 then
    match bytes with
    | hi :: bytes => afterOffset cap s.out s.nibble.toNat (s.offLo.toNat + 256 * hi.toNat) bytes
    | [] => none
  else (extend 0 bytes).bind fun t => blockFrom cap (copyMatch s.off s.out t.value) t.rest

/-! ## Arithmetic of the decoder's variables -/

theorem toNat_hiNibble (b : UInt8) : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem land_15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4

theorem toNat_loNibble (b : UInt8) : (b &&& 15).toNat = b.toNat % 16 := by
  simp only [UInt8.toNat_and]; exact land_15 _

theorem state_cases {x : UInt64} (h : x.toNat ≤ 5) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat]; omega

/-! ## The bounds of the rest of a block -/

theorem blockFrom_some {cap : Nat} {out bytes o : List UInt8}
    (h : blockFrom cap out bytes = some o) :
    out.length ≤ o.length ∧ o.length ≤ cap := by
  unfold blockFrom at h
  cases hp : parse bytes <;> simp only [hp, Option.bind_none, Option.bind_some] at h
  · cases h
  · split at h
    · cases h; exact ⟨length_expand _ _, by omega⟩
    · cases h

theorem afterOffset_some {cap nibble off : Nat} {out bytes o : List UInt8}
    (h : afterOffset cap out nibble off bytes = some o) :
    out.length + 4 + nibble ≤ o.length ∧ o.length ≤ cap := by
  unfold afterOffset at h
  cases hl : lengthOf nibble 4 bytes <;> simp only [hl, Option.bind_none, Option.bind_some] at h
  · cases h
  · split at h
    · have := blockFrom_some h; have := lengthOf_some hl
      simp only [length_copyMatch] at *; omega
    · cases h

theorem afterLits_some {cap nibble : Nat} {out bytes o : List UInt8}
    (h : afterLits cap out nibble bytes = some o) : out.length ≤ o.length ∧ o.length ≤ cap := by
  unfold afterLits at h
  split at h
  · unfold ending at h; split at h <;> cases h; omega
  · cases h
  · have := afterOffset_some h; omega

theorem withLits_some {cap count nibble : Nat} {out bytes o : List UInt8}
    (h : withLits cap out count nibble bytes = some o) :
    out.length + count ≤ o.length ∧ o.length ≤ cap := by
  unfold withLits at h
  split at h
  · cases h
  · have := afterLits_some h; simp at this; omega

/-! ## One byte -/

theorem rest_cons {cap : Nat} {s : DState} (g : Good cap s) (b : UInt8) (bs : List UInt8)
    (hlen : bs.length < 2 ^ 32) :
    rest cap s (b :: bs) = (step cap bs.length s b).bind (rest cap · bs) := by
  rcases state_cases g.state with h | h | h | h | h | h
  · -- a token: its high nibble is the literal length, which 15 extends
    simp only [rest, step, h, beq_self_eq_true, ↓reduceIte, blockFrom_cons, Option.bind_some]
    have h16 := toNat_hiNibble b
    have hlt := b.toNat_lt
    simp only [toNat_loNibble]
    by_cases h15 : b.toNat / 16 = 15
    · have e : b.toUInt64 >>> 4 = 15 := UInt64.toNat_inj.mp (by simp [h16, h15])
      simp [e, h15, lengthOf]
    · have e : b.toUInt64 >>> 4 ≠ 15 := fun e => h15 (by rw [← h16, e]; rfl)
      by_cases h0 : b.toNat / 16 = 0
      · have e0 : b.toUInt64 >>> 4 = 0 := UInt64.toNat_inj.mp (by simp [h16, h0])
        simp [e0, h0, lengthOf, withLits]
      · have e0 : b.toUInt64 >>> 4 ≠ 0 := fun e => h0 (by rw [← h16, e]; rfl)
        simp [e, e0, h15, h16, lengthOf]
  · -- an extension byte of the literal length
    have g1 := g.lit1 h
    simp only [rest, step, h]
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq, gt_iff_lt]
    have hb := b.toNat_lt
    by_cases hbig : bs.length < s.lit.toNat
    · have e : bs.length.toUInt64 < s.lit := by
        simp [UInt64.lt_iff_toNat_lt]; omega
      simp only [e, ↓reduceIte]
      cases he : extend s.lit.toNat (b :: bs) with
      | none => rfl
      | some t =>
        have := extend_some he
        simp [withLits]; simp at this; omega
    · have e : ¬ bs.length.toUInt64 < s.lit := by
        simp [UInt64.lt_iff_toNat_lt]; omega
      have hsum : (s.lit + b.toUInt64).toNat = s.lit.toNat + b.toNat := by
        simp [UInt64.toNat_add]; omega
      simp only [e, ↓reduceIte, extend]
      by_cases h255 : b = 255
      · subst h255
        simp
        rw [Nat.mod_eq_of_lt (by omega)]
      · simp [h255, hsum]
  · -- a literal
    have g2 := g.lit2 h
    simp only [rest, step, h]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hsub : (s.lit - 1).toNat = s.lit.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega)]; simp
    by_cases hfull : cap ≤ s.out.length
    · simp only [hfull, ↓reduceIte]
      cases hw : withLits cap s.out s.lit.toNat s.nibble.toNat (b :: bs) with
      | none => rfl
      | some o => have := withLits_some hw; omega
    · simp only [hfull, ↓reduceIte]
      by_cases h1 : s.lit.toNat = 1
      · have e : s.lit - 1 = 0 := UInt64.toNat_inj.mp (by simp [hsub, h1])
        simp [e, withLits, h1, afterLits]
      · have e : s.lit - 1 ≠ 0 := fun e =>
          h1 (by have := congrArg UInt64.toNat e; simp at this; omega)
        obtain ⟨k, hk⟩ : ∃ k, s.lit.toNat = k + 1 := ⟨s.lit.toNat - 1, by omega⟩
        simp [e, withLits, hsub, hk]
  · -- the offset's low byte
    simp only [rest, step, h]
    cases bs with
    | nil => simp [afterLits]
    | cons hi r => simp [afterLits]
  · -- the offset's high byte, after which the first bytes of the match are copied
    have gn := g.nibble
    simp (config := { decide := true }) only [rest, step, h, beq_self_eq_true,
      ↓reduceIte]
    rw [Nat.mul_comm 256 b.toNat]
    by_cases hoff : s.offLo.toNat + b.toNat * 256 = 0 ∨ s.out.length < s.offLo.toNat + b.toNat * 256
    · have : ¬ (0 < s.offLo.toNat + b.toNat * 256 ∧
          s.offLo.toNat + b.toNat * 256 ≤ s.out.length) := by
        omega
      have hc : (s.offLo.toNat + b.toNat * 256 == 0 ||
          decide (s.offLo.toNat + b.toNat * 256 > s.out.length)) = true := by simp; omega
      simp only [hc, ↓reduceIte, Option.bind_none]
      simp [afterOffset, this]
    · have hok : 0 < s.offLo.toNat + b.toNat * 256 ∧
          s.offLo.toNat + b.toNat * 256 ≤ s.out.length := by
        omega
      simp only [afterOffset, hok, and_self, ↓reduceIte]
      have hoff' : ¬ (s.offLo.toNat + b.toNat * 256 == 0 ||
          decide (s.offLo.toNat + b.toNat * 256 > s.out.length)) = true := by simp; omega
      simp only [hoff', Bool.false_eq_true, ↓reduceIte, copyIn]
      by_cases hfit : s.out.length + (s.nibble.toNat + 4) ≤ cap
      · simp only [hfit, ↓reduceIte, Option.map_some, Option.bind_some]
        by_cases h15 : s.nibble = 15
        · simp [h15, lengthOf, extend_eq 19, Option.bind_map, Function.comp_def,
            copyMatch_add]
        · have h15' : s.nibble.toNat ≠ 15 := fun e => h15 (UInt8.toNat_inj.mp (by simp [e]))
          simp [h15, h15', lengthOf, Nat.add_comm 4]
      · simp only [hfit, ↓reduceIte, Option.map_none, Option.bind_none]
        cases hl : lengthOf s.nibble.toNat 4 bs with
        | none => rfl
        | some len =>
          cases hb :
              blockFrom cap (copyMatch (s.offLo.toNat + b.toNat * 256) s.out len.value) len.rest
          · simpa using hb
          · have := blockFrom_some hb; have := lengthOf_some hl
            simp only [length_copyMatch] at *; omega
  · -- an extension byte of the match length, which copies that many more bytes of the match
    have go := g.off (by simp [h])
    simp (config := { decide := true }) only [rest, step, h,
      ↓reduceIte]
    have hc : ¬ (s.off == 0 || decide (s.off > s.out.length)) = true := by simp; omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte, copyIn]
    by_cases hfit : s.out.length + b.toNat ≤ cap
    · simp only [hfit, ↓reduceIte, Option.map_some, Option.bind_some]
      by_cases h255 : b = 255
      · subst h255
        simp (config := { decide := true }) [extend, extend_eq 255, Option.bind_map,
          Function.comp_def, copyMatch_add]
      · simp [extend, h255]
    · simp only [hfit, ↓reduceIte, Option.map_none, Option.bind_none]
      cases he : extend 0 (b :: bs) with
      | none => rfl
      | some t =>
        have hv : b.toNat ≤ t.value := by
          simp only [extend] at he
          split at he
          · have := extend_some he; subst_vars; simp at *; omega
          · cases he; simp
        cases hb : blockFrom cap (copyMatch s.off s.out t.value) t.rest
        · simpa using hb
        · have := blockFrom_some hb; simp only [length_copyMatch] at this; omega

/-- At the end of the block, the rest of the block is what the decoder's last test gives. -/
theorem rest_nil {cap : Nat} {s : DState} (g : Good cap s) : rest cap s [] = finish s := by
  rcases state_cases g.state with h | h | h | h | h | h <;>
    simp (config := { decide := true }) [rest, finish, h, blockFrom, parse, parseFrom, extend,
      withLits, afterLits, ending, g.fits]
  have := g.lit2 h; omega

theorem step_good {cap rest : Nat} {s s' : DState} {b : UInt8} (g : Good cap s)
    (hlen : rest < 2 ^ 32) (h : step cap rest s b = some s') : Good cap s' := by
  have gf := g.fits; have gn := g.nibble; have gl1 := g.lit1; have gl2 := g.lit2; have go := g.off
  rcases state_cases g.state with hs | hs | hs | hs | hs | hs <;>
    simp (config := { decide := true }) only [step, hs, beq_self_eq_true,
      ↓reduceIte] at h
  all_goals (repeat' split at h) <;> simp only [Option.some.injEq, reduceCtorEq, copyIn,
    ] at h
  all_goals (try split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq, Option.map_some,
    Option.map_none] at h)
  all_goals subst h
  have h16 := toNat_hiNibble b
  have hb := b.toNat_lt
  all_goals constructor
  all_goals simp_all [length_copyMatch, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt,
    Nat.shiftRight_eq_div_pow, land_15]
  all_goals try omega
  all_goals (have := b.toNat_lt; omega)

/-! ## The bytes read -/

theorem upto_succ {cap : Nat} {input : List UInt8} {i : Nat} {s : DState}
    (h : upto cap input i = some s) (hi : i < input.length) :
    upto cap input (i + 1) = step cap (input.length - (i + 1)) s input[i] := by
  simp [upto, h, List.getElem?_eq_getElem hi]

/-- After the first `i` bytes of a block, where the decoder has not failed, the rest of the
block from its state gives what the whole block decompresses to, and where it has failed, the
block does not decompress. -/
theorem upto_rest (cap : Nat) (input : List UInt8) (hlen : input.length < 2 ^ 32) (i : Nat)
    (hi : i ≤ input.length) :
    match upto cap input i with
    | some s => Good cap s ∧ rest cap s (input.drop i) = decompress input cap
    | none => decompress input cap = none := by
  -- one byte more is one step of the machine, which `rest_cons` follows
  induction i with
  | zero =>
    refine ⟨⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init],
      by simp [init]⟩, ?_⟩
    simp [rest, init, decompress_eq]
  | succ i ih =>
    have ih := ih (by omega)
    cases hs : upto cap input i with
    | none =>
      simp only [hs] at ih
      simp [upto, hs, ih]
    | some s =>
      simp only [hs] at ih
      rw [upto_succ hs (by omega)]
      have hcons : input.drop i = input[i] :: input.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hcons, rest_cons ih.1 _ _ (by simp; omega)] at ih
      simp only [List.length_drop] at ih
      cases hstep : step cap (input.length - (i + 1)) s input[i] with
      | none => simp only [hstep, Option.bind_none] at ih; exact ih.2.symm
      | some s' =>
        simp only [hstep, Option.bind_some] at ih
        exact ⟨step_good ih.1 (by omega) hstep, ih.2⟩

/-- At the end of the block, the decoder's last test gives what the block decompresses to. -/
theorem finish_upto (cap : Nat) (input : List UInt8) (hlen : input.length < 2 ^ 32) :
    (upto cap input input.length).bind finish = decompress input cap := by
  have := upto_rest cap input hlen input.length (Nat.le_refl _)
  cases h : upto cap input input.length with
  | none => simp only [h] at this; simp [this]
  | some s =>
    simp only [h, List.drop_length] at this
    simp [← this.2, rest_nil this.1]

/-- The invariant of the decoder's loop: its variables are the state after the bytes it has read,
`i`, unless it has returned an error, which it does only where the machine fails. It is
irreducible, so that the proof's search for it among the hypotheses does not unfold it. -/
@[irreducible] def Tracks (cap : Nat) (input : List UInt8) (i : Nat)
    (result : Option (Result Unit Nat)) (s : DState) : Prop :=
  match result with
  | none => upto cap input i = some s
  | some r => r = err () ∧ upto cap input i = none

/-- Before the first byte, the decoder's variables are the machine's first state. -/
@[simp] theorem tracks_zero (cap : Nat) (input : List UInt8) :
    Tracks cap input 0 none ⟨0, 0, 0, 0, 0, []⟩ := by
  simp [Tracks, upto, init]

/-! ## The steps of the decoder's proof -/

/-- A byte the machine takes keeps the invariant. -/
theorem tracks_ok {cap i j : Nat} {input : List UInt8} {s s' : DState}
    (h : Tracks cap input i none s) (hj : j = i + 1) (hi : i < input.length)
    (hstep : step cap (input.length - j) s input[i] = some s') : Tracks cap input j none s' := by
  subst hj; simp only [Tracks] at *; rw [upto_succ h hi, hstep]

/-- A byte the machine fails on keeps the invariant with an error returned. -/
theorem tracks_err {cap i j : Nat} {input : List UInt8} {s s' : DState}
    (h : Tracks cap input i none s) (hj : j = i + 1) (hi : i < input.length)
    (hstep : step cap (input.length - j) s input[i] = none) :
    Tracks cap input j (some (err ())) s' := by
  subst hj; simp only [Tracks] at h ⊢; rw [upto_succ h hi, hstep]; simp

theorem good_of_tracks {cap i : Nat} {input : List UInt8} {s : DState}
    (h : Tracks cap input i none s) (hi : i ≤ input.length) (hlen : input.length < 2 ^ 32) :
    Good cap s := by
  have := upto_rest cap input hlen i hi
  simp only [Tracks] at h; simp only [h] at this; exact this.1

/-- An error returned means the block does not decompress. -/
theorem decompress_of_err {cap i : Nat} {input : List UInt8} {s : DState} {r : Result Unit Nat}
    (h : Tracks cap input i (some r) s) (hi : i ≤ input.length) (hlen : input.length < 2 ^ 32) :
    r = err () ∧ decompress input cap = none := by
  have := upto_rest cap input hlen i hi
  simp only [Tracks] at h; simp only [h.2] at this; exact ⟨h.1, this⟩

/-- At the end of the block, the decoder's last test gives what it decompresses to. -/
theorem decompress_of_end {cap : Nat} {input : List UInt8} {s : DState}
    (h : Tracks cap input input.length none s) (hlen : input.length < 2 ^ 32) :
    decompress input cap = finish s := by
  rw [← finish_upto cap input hlen]; simp only [Tracks] at h; simp [h]

/-- The bytes a writer has written, as a result reads them. -/
theorem some_take_iff {l : List UInt8} {k : Nat} (hk : k ≤ l.length) (out : List UInt8) :
    some (l.take k) = some out ↔
      (ok k : Result Unit Nat) = ok out.length ∧ l.take out.length = out := by
  constructor
  · intro h; cases h; simp; omega
  · rintro ⟨h1, h2⟩; cases h1; simp [h2]

/-- An error returned meets the decoder's postcondition. -/
theorem post_err {cap i : Nat} {input out : List UInt8} {s : DState} {r : Result Unit Nat}
    (h : Tracks cap input i (some r) s) (hi : i ≤ input.length) (hlen : input.length < 2 ^ 32) :
    (∀ k, r = ok k → k ≤ cap) ∧ ∀ o, decompress input cap = some o ↔
      r = ok o.length ∧ out.take o.length = o := by
  obtain ⟨hr, hd⟩ := decompress_of_err h hi hlen
  subst hr; simp [hd]

/-- The end of a block in the state that ends one meets the decoder's postcondition. -/
theorem post_end {cap pos i : Nat} {input : List UInt8} {d : Vector UInt8 cap} {s : DState}
    (h : Tracks cap input i none s) (hi : i = input.length) (hlen : input.length < 2 ^ 32)
    (hs : s.out = d.toList.take pos) (hpos : pos ≤ cap) (h3 : s.state = 3) :
    (∀ k, (ok pos : Result Unit Nat) = ok k → k ≤ cap) ∧ ∀ o, decompress input cap = some o ↔
      (ok pos : Result Unit Nat) = ok o.length ∧ d.toList.take o.length = o := by
  subst hi
  rw [decompress_of_end h hlen]
  refine ⟨by simp; omega, fun o => ?_⟩
  simp only [finish, h3, beq_self_eq_true, ↓reduceIte, hs]
  exact some_take_iff (by simp; omega) o

/-- The end of a block in any other state meets the decoder's postcondition with an error. -/
theorem post_end_err {cap i : Nat} {input out : List UInt8} {s : DState}
    (h : Tracks cap input i none s) (hi : i = input.length) (hlen : input.length < 2 ^ 32)
    (h3 : s.state ≠ 3) :
    (∀ k, (err () : Result Unit Nat) = ok k → k ≤ cap) ∧ ∀ o, decompress input cap = some o ↔
      (err () : Result Unit Nat) = ok o.length ∧ out.take o.length = o := by
  subst hi
  rw [decompress_of_end h hlen]
  simp [finish, h3]

/-- A write at a writer's position appends to what it has written. -/
theorem take_set_succ {n pos : Nat} (d : Vector UInt8 n) (b : UInt8) (h : pos < n) :
    (d.set pos b h).toList.take (pos + 1) = d.toList.take pos ++ [b] := by
  simp only [Vector.toList_set]
  rw [List.take_add_one, List.getElem?_set_self (by simpa using h), List.take_set,
    List.set_eq_of_length_le (by simp; omega)]
  rfl

/-- One byte of a match, copied from `off` bytes before a writer's position, is one more byte of
`copyMatch`. -/
theorem take_set_copy {n pos off : Nat} (d : Vector UInt8 n) (h : pos < n) (hoff : 0 < off)
    (hpos : off ≤ pos) (h' : pos - off < n) :
    (d.set pos d[pos - off] h).toList.take (pos + 1) = copyMatch off (d.toList.take pos) 1 := by
  rw [take_set_succ, copyMatch_one]
  have : pos - off < (d.toList.take pos).length := by simp; omega
  simp [List.getD_eq_getElem?_getD, show pos - off < pos by omega,
    show min pos n = pos by omega]

/-! ## The decoder's steps, in the terms of its loop

Each lemma here is one path through the body of the decoder's loop: the facts the path's tests
give, and the state the path leaves, shown to be one more step of the machine. The input is the
first `hi` bytes of the source array, and the output what the writer has written. -/

/-- `tracks_ok` for a block that is the first `hi` bytes of an array. -/
theorem tracks_src_ok {cap n hi c j : Nat} {src : Vector UInt8 n} {s s' : DState}
    (h : Tracks cap (src.toList.take hi) c none s) (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n)
    (hstep : step cap (hi - j) s (src[c]'(by omega)) = some s') :
    Tracks cap (src.toList.take hi) j none s' :=
  tracks_ok h hj (by simp; omega) (by simpa [show min hi n = hi by omega] using hstep)

/-- `tracks_err` for a block that is the first `hi` bytes of an array. -/
theorem tracks_src_err {cap n hi c j : Nat} {src : Vector UInt8 n} {s s' : DState}
    (h : Tracks cap (src.toList.take hi) c none s) (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n)
    (hstep : step cap (hi - j) s (src[c]'(by omega)) = none) :
    Tracks cap (src.toList.take hi) j (some (err ())) s' :=
  tracks_err h hj (by simp; omega) (by simpa [show min hi n = hi by omega] using hstep)

/-- `good_of_tracks` for a block that is the first `hi` bytes of an array. -/
theorem good_src {cap n hi c : Nat} {src : Vector UInt8 n} {s : DState}
    (h : Tracks cap (src.toList.take hi) c none s) (hc : c ≤ hi) (hhi : hi ≤ n) (hn : n < 2 ^ 32) :
    Good cap s :=
  good_of_tracks h (by simp; omega) (by simp; omega)

/-- A state that is none of the first five is the last. -/
theorem tracks_five {cap n hi c : Nat} {src : Vector UInt8 n} {st lit : UInt64} {nib offLo : UInt8}
    {off : Nat} {out : List UInt8}
    (h : Tracks cap (src.toList.take hi) c none ⟨st, lit, nib, offLo, off, out⟩) (hc : c ≤ hi)
    (hhi : hi ≤ n) (hn : n < 2 ^ 32) (h0 : ¬ st = 0) (h1 : ¬ st = 1) (h2 : ¬ st = 2)
    (h3 : ¬ st = 3) (h4 : ¬ st = 4) : st = 5 := by
  rcases state_cases (good_src h hc hhi hn).state with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | contradiction

/-- Before the first byte, the decoder's variables are the machine's first state. -/
theorem tracks_start {cap i k : Nat} {input l : List UInt8} (hi : i = 0) (hk : k = 0) :
    Tracks cap input i none ⟨0, 0, 0, 0, 0, l.take k⟩ := by
  subst hi hk; simp

/-- A literal with the output full is an error. -/
theorem tracks_full {cap n hi c j pos : Nat} {src : Vector UInt8 n} {d : Vector UInt8 cap}
    {lit : UInt64} {nib offLo : UInt8} {off : Nat} {s' : DState}
    (h : Tracks cap (src.toList.take hi) c none ⟨2, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hpos : cap ≤ pos) :
    Tracks cap (src.toList.take hi) j (some (err ())) s' :=
  tracks_src_err h hj hc hhi (by simp [step]; omega)

/-- A literal with room for it is written. -/
theorem tracks_write {cap n hi c j pos k : Nat} {src : Vector UInt8 n} {d : Vector UInt8 cap}
    {lit st : UInt64} {nib offLo : UInt8} {off : Nat}
    (h : Tracks cap (src.toList.take hi) c none ⟨2, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hpos : pos < cap) (hk : k = pos + 1)
    (hst : st = if lit - 1 = 0 then 3 else 2) :
    Tracks cap (src.toList.take hi) j none
      ⟨st, lit - 1, nib, offLo, off, (d.set pos (src[c]'(by omega)) hpos).toList.take k⟩ := by
  subst hk hst
  refine tracks_src_ok h hj hc hhi ?_
  rw [take_set_succ]
  simp [step, show min pos cap = pos by omega, show ¬ cap ≤ pos by omega]

/-- An offset of zero, or one before the start of the output, is an error. -/
theorem tracks_badOff {cap n hi c j pos : Nat} {src : Vector UInt8 n} {d : Vector UInt8 cap}
    {lit : UInt64} {nib offLo : UInt8} {off : Nat} {s' : DState}
    (h : Tracks cap (src.toList.take hi) c none ⟨4, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hpos : pos ≤ cap)
    (hbad : offLo.toNat + (src[c]'(by omega)).toNat * 256 = 0 ∨
      pos < offLo.toNat + (src[c]'(by omega)).toNat * 256) :
    Tracks cap (src.toList.take hi) j (some (err ())) s' := by
  refine tracks_src_err h hj hc hhi ?_
  simp (config := { decide := true }) only [step, beq_iff_eq,
    Bool.or_eq_true, gt_iff_lt, decide_eq_true_eq, List.length_take, Vector.length_toList,
    show min pos cap = pos by omega, ite_true, ite_false]
  simp only [hbad, ite_true]

/-- The bytes of a match whose first part the output has room for are copied. -/
theorem tracks_match {cap n hi c j pos pos' : Nat} {src : Vector UInt8 n} {d d' : Vector UInt8 cap}
    {lit st : UInt64} {nib offLo : UInt8} {off : Nat}
    (h : Tracks cap (src.toList.take hi) c none ⟨4, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hn : n < 2 ^ 32)
    (hnz : ¬ offLo.toNat + (src[c]'(by omega)).toNat * 256 = 0)
    (hle : ¬ pos < offLo.toNat + (src[c]'(by omega)).toNat * 256)
    (hout : d'.toList.take pos' = copyMatch (offLo.toNat + (src[c]'(by omega)).toNat * 256)
      (d.toList.take pos) (min 19 (nib.toNat + 4)))
    (hlen : pos' = pos + min 19 (nib.toNat + 4)) (hpos' : pos' ≤ cap)
    (hst : st = if nib = 15 then 5 else 0) :
    Tracks cap (src.toList.take hi) j none
      ⟨st, lit, nib, offLo, offLo.toNat + (src[c]'(by omega)).toNat * 256,
        d'.toList.take pos'⟩ := by
  have g := good_src h (by omega) hhi hn
  have hnib : nib.toNat < 16 := g.nibble
  rw [show min 19 (nib.toNat + 4) = nib.toNat + 4 by omega] at hout
  subst hst
  refine tracks_src_ok h hj hc hhi ?_
  simp (config := { decide := true }) only [step, beq_iff_eq, Bool.or_eq_true, gt_iff_lt,
    decide_eq_true_eq, List.length_take, Vector.length_toList, show min pos cap = pos by omega,
    ite_true, ite_false, hnz, hle, or_self, copyIn,
    show pos + (nib.toNat + 4) ≤ cap by omega, Option.map_some, hout]

/-- A match whose first part the output has no room for is an error. -/
theorem tracks_matchFull {cap n hi c j pos : Nat} {src : Vector UInt8 n} {d : Vector UInt8 cap}
    {lit : UInt64} {nib offLo : UInt8} {off : Nat} {s' : DState}
    (h : Tracks cap (src.toList.take hi) c none ⟨4, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hpos : pos ≤ cap)
    (hfull : cap < pos + (nib.toNat + 4)) :
    Tracks cap (src.toList.take hi) j (some (err ())) s' := by
  refine tracks_src_err h hj hc hhi ?_
  simp (config := { decide := true }) only [step, beq_iff_eq, Bool.or_eq_true, gt_iff_lt,
    decide_eq_true_eq, List.length_take, Vector.length_toList, show min pos cap = pos by omega,
    ite_true, ite_false, copyIn,
    show ¬ pos + (nib.toNat + 4) ≤ cap by omega, Option.map_none]
  split <;> rfl

/-- An extension of a match's length that the output has room for is copied. -/
theorem tracks_ext {cap n hi c j pos pos' : Nat} {src : Vector UInt8 n} {d d' : Vector UInt8 cap}
    {lit st : UInt64} {nib offLo : UInt8} {off : Nat}
    (h : Tracks cap (src.toList.take hi) c none ⟨5, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hn : n < 2 ^ 32)
    (hout : d'.toList.take pos' = copyMatch off (d.toList.take pos)
      (min 255 (src[c]'(by omega)).toNat))
    (hlen : pos' = pos + min 255 (src[c]'(by omega)).toNat) (hpos' : pos' ≤ cap)
    (hst : st = if src[c]'(by omega) = 255 then 5 else 0) :
    Tracks cap (src.toList.take hi) j none ⟨st, lit, nib, offLo, off, d'.toList.take pos'⟩ := by
  have g := good_src h (by omega) hhi hn
  have hoff := g.off rfl
  simp only [List.length_take, Vector.length_toList] at hoff
  have hb := (src[c]'(by omega)).toNat_lt
  rw [show min 255 (src[c]'(by omega)).toNat = (src[c]'(by omega)).toNat by omega] at hout
  subst hst
  refine tracks_src_ok h hj hc hhi ?_
  simp (config := { decide := true }) only [step, beq_iff_eq, Bool.or_eq_true, gt_iff_lt,
    decide_eq_true_eq, List.length_take, Vector.length_toList, show min pos cap = pos by omega,
    ite_true, ite_false, copyIn,
    show ¬ off = 0 by omega, show ¬ pos < off by omega, or_self,
    show pos + (src[c]'(by omega)).toNat ≤ cap by omega, Option.map_some, hout, bne_iff_ne, ne_eq]
  split <;> simp_all

/-- An extension of a match's length that the output has no room for is an error. -/
theorem tracks_extFull {cap n hi c j pos : Nat} {src : Vector UInt8 n} {d : Vector UInt8 cap}
    {lit : UInt64} {nib offLo : UInt8} {off : Nat} {s' : DState}
    (h : Tracks cap (src.toList.take hi) c none ⟨5, lit, nib, offLo, off, d.toList.take pos⟩)
    (hj : j = c + 1) (hc : c < hi) (hhi : hi ≤ n) (hpos : pos ≤ cap)
    (hfull : cap < pos + (src[c]'(by omega)).toNat ∨ pos < off) :
    Tracks cap (src.toList.take hi) j (some (err ())) s' := by
  refine tracks_src_err h hj hc hhi ?_
  simp (config := { decide := true }) only [step, beq_iff_eq, Bool.or_eq_true, gt_iff_lt,
    decide_eq_true_eq, List.length_take, Vector.length_toList, show min pos cap = pos by omega,
    ite_false, copyIn]
  by_cases h0 : off = 0 ∨ pos < off
  · simp only [h0, ite_true]
  · have : ¬ pos + (src[c]'(by omega)).toNat ≤ cap := by omega
    simp only [h0, this, ite_false, Option.map_none]

/-- The first value of a test that holds. -/
theorem ite_of_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    a = if c then a else b := by simp [h]

/-- The second value of a test that fails. -/
theorem ite_of_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    b = if c then a else b := by simp [h]

/-- A copy whose count is written another way. -/
theorem copy_congr {a : List UInt8} {off k k' : Nat} {base : List UInt8}
    (h : a = copyMatch off base k) (hk : k = k') : a = copyMatch off base k' := hk ▸ h

/-- One byte of a match's copy loop extends the copy by one byte. -/
theorem take_copy_step {n pos k off c c' : Nat} {base : List UInt8} {d : Vector UInt8 n}
    (hprev : d.toList.take pos = copyMatch off base c) (h : pos < n) (hk : k = pos + 1)
    (hoff : 0 < off) (hpos : off ≤ pos) (hc : c' = c + 1) :
    (d.set pos (d[pos - off]'(by omega)) h).toList.take k = copyMatch off base c' := by
  subst hk hc
  rw [take_set_copy d h hoff hpos (by omega), hprev, copyMatch_add]

end Millipede.Examples.Lz4.Decoder

/-! ## The compressor's output -/

namespace Millipede.Examples.Lz4.Enc

open Millipede.Examples.Lz4.Spec

/-- The bytes that extend a length by `rest`: as many bytes of 255 as fit, then the remainder. -/
def extBytes (rest : Nat) : List UInt8 :=
  List.replicate (rest / 255) 255 ++ [(rest % 255).toUInt8]

/-- The token of a sequence with `count` literals and the match nibble `mTok`, the extension of
the literal length and the literals. -/
def litBytes (lits : List UInt8) (mTok : Nat) : List UInt8 :=
  (min lits.length 15 * 16 + mTok).toUInt8 ::
    ((if 15 ≤ lits.length then extBytes (lits.length - 15) else []) ++ lits)

/-- A match's two-byte little-endian offset and the extension of its length. -/
def matchBytes (offset mlen : Nat) : List UInt8 :=
  (offset % 256).toUInt8 :: (offset / 256 % 256).toUInt8 ::
    (if 15 ≤ mlen - 4 then extBytes (mlen - 4 - 15) else [])

theorem toNat_toUInt8 {r : Nat} (h : r < 256) : r.toUInt8.toNat = r := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

theorem extend_extBytes (acc rest : Nat) (more : List UInt8) :
    extend acc (extBytes rest ++ more) = some ⟨acc + rest, more⟩ := by
  have hr : (rest % 255).toUInt8.toNat = rest % 255 := toNat_toUInt8 (by omega)
  have hne : (rest % 255).toUInt8 ≠ 255 := fun h => by
    have := congrArg UInt8.toNat h; simp only [hr] at this; simp at this; omega
  suffices ∀ q acc, extend acc (List.replicate q 255 ++ (rest % 255).toUInt8 :: more) =
      some ⟨acc + 255 * q + rest % 255, more⟩ by
    simp only [extBytes, List.append_assoc, List.singleton_append, this]
    congr 2; omega
  intro q
  induction q with
  | zero => intro acc; simp [extend, hne, hr]
  | succ q ih =>
    intro acc
    simp only [List.replicate_succ, List.cons_append, extend, ↓reduceIte, ih]
    congr 2; omega

theorem lengthOf_lits (len : Nat) (more : List UInt8) :
    lengthOf (min len 15) 0 ((if 15 ≤ len then extBytes (len - 15) else []) ++ more) =
      some ⟨len, more⟩ := by
  unfold lengthOf
  split
  · rw [ite_eq_left (by omega), extend_extBytes]; congr 2; omega
  · rw [ite_eq_right (by omega)]; simp; omega

theorem lengthOf_match {mlen mTok : Nat} (more : List UInt8) (h4 : 4 ≤ mlen)
    (htok : mTok = min (mlen - 4) 15) :
    lengthOf mTok 4 ((if 15 ≤ mlen - 4 then extBytes (mlen - 4 - 15) else []) ++ more) =
      some ⟨mlen, more⟩ := by
  subst htok
  unfold lengthOf
  split
  · rw [ite_eq_left (by omega), extend_extBytes]; congr 2; omega
  · rw [ite_eq_right (by omega)]; simp; omega

theorem token_div {len mTok : Nat} (h : mTok < 16) :
    (min len 15 * 16 + mTok).toUInt8.toNat / 16 = min len 15 := by
  rw [toNat_toUInt8 (by omega)]; omega

theorem token_mod {len mTok : Nat} (h : mTok < 16) :
    (min len 15 * 16 + mTok).toUInt8.toNat % 16 = mTok := by
  rw [toNat_toUInt8 (by omega)]; omega

/-- The last sequence of a block, its literals, ends the block with them. -/
theorem blockFrom_last (cap : Nat) (out lits : List UInt8) :
    blockFrom cap out (litBytes lits 0) = ending cap (out ++ lits) := by
  simp only [litBytes, blockFrom_cons, token_div (by omega : 0 < 16), lengthOf_lits,
    Option.bind_some, withLits, Nat.lt_irrefl, ↓reduceIte, List.take_length, List.drop_length,
    afterLits]

/-- A sequence with a match, followed by more bytes, is its literals and its match, then the rest
of the block after them. -/
theorem blockFrom_seq {cap off mlen mTok : Nat} (out lits more : List UInt8) (h4 : 4 ≤ mlen)
    (htok : mTok = min (mlen - 4) 15) (hoff : 0 < off) (hle : off ≤ out.length + lits.length)
    (hlt : off < 65536) :
    blockFrom cap out (litBytes lits mTok ++ (matchBytes off mlen ++ more)) =
      blockFrom cap (copyMatch off (out ++ lits) mlen) more := by
  have hm : mTok < 16 := by omega
  have hlo : (off % 256).toUInt8.toNat = off % 256 := toNat_toUInt8 (by omega)
  have hhi : (off / 256 % 256).toUInt8.toNat = off / 256 % 256 := toNat_toUInt8 (by omega)
  have hoff' : off % 256 + 256 * (off / 256 % 256) = off := by omega
  simp only [litBytes, List.cons_append, List.append_assoc, blockFrom_cons, token_div hm,
    token_mod hm, lengthOf_lits, Option.bind_some, withLits, List.length_append]
  rw [ite_eq_right (by omega), List.take_left' rfl, List.drop_left' rfl]
  simp only [matchBytes, List.cons_append, afterLits, hlo, hhi, hoff', afterOffset,
    lengthOf_match more h4 htok, Option.bind_some, List.length_append]
  rw [ite_eq_left ⟨hoff, hle⟩]

/-- A match inside `src`, from `s` to the position `p`, whose bytes agree with the bytes at `p`,
copies those bytes. -/
theorem copyMatch_take {src : List UInt8} {s p k : Nat} (hs : s < p) (hk : p + k ≤ src.length)
    (heq : ∀ j, j < k → src[s + j]? = src[p + j]?) :
    copyMatch (p - s) (src.take p) k = src.take (p + k) := by
  induction k with
  | zero => simp [copyMatch]
  | succ k ih =>
    rw [copyMatch_add, ih (by omega) (fun j hj => heq j (by omega)), copyMatch_one,
      ← Nat.add_assoc, List.take_add_one]
    have h1 : (src.take (p + k)).length = p + k := by simp; omega
    have h2 : src[s + k]'(by omega) = src[p + k]'(by omega) := by
      have := heq k (by omega)
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at this
    simp only [h1, show p + k - (p - s) = s + k by omega, List.getD_eq_getElem?_getD,
      List.getElem?_take, show s + k < p + k by omega, ↓reduceIte,
      List.getElem?_eq_getElem (by omega : s + k < src.length),
      List.getElem?_eq_getElem (by omega : p + k < src.length), Option.getD_some,
      Option.toList_some, h2]

/-- The bytes `W` the compressor has written, read back as bytes, make the start of a block that
decompresses to `out`: whatever follows them decompresses as it would after `out`. -/
def Prefix (W : List Nat) (out : List UInt8) : Prop :=
  ∀ cap more, blockFrom cap [] (W.map Nat.toUInt8 ++ more) = blockFrom cap out more

theorem map_toUInt8_toNat (l : List UInt8) : (l.map UInt8.toNat).map Nat.toUInt8 = l := by
  simp [Function.comp_def, Nat.toUInt8]

theorem prefix_nil : Prefix [] [] := fun _ _ => rfl

theorem prefix_seq {W : List Nat} {out lits : List UInt8} {off mlen mTok : Nat}
    (h : Prefix W out) (h4 : 4 ≤ mlen) (htok : mTok = min (mlen - 4) 15) (hoff : 0 < off)
    (hle : off ≤ out.length + lits.length) (hlt : off < 65536) :
    Prefix (W ++ (litBytes lits mTok).map UInt8.toNat ++ (matchBytes off mlen).map UInt8.toNat)
      (copyMatch off (out ++ lits) mlen) := by
  intro cap more
  simp only [List.map_append, map_toUInt8_toNat, List.append_assoc]
  rw [h, blockFrom_seq out lits more h4 htok hoff hle hlt]

theorem decompress_of_prefix {W : List Nat} {out lits block : List UInt8} {cap : Nat}
    (h : Prefix W out) (hb : block.map UInt8.toNat = W ++ (litBytes lits 0).map UInt8.toNat)
    (hcap : out.length + lits.length ≤ cap) : decompress block cap = some (out ++ lits) := by
  have := congrArg (List.map Nat.toUInt8) hb
  simp only [map_toUInt8_toNat, List.map_append] at this
  rw [decompress_eq, this, h, blockFrom_last]
  simp [ending, hcap]

/-- The four bytes of `l` from `i` as a little-endian number, which `read4` computes. -/
def quad (l : List UInt8) (i : Nat) : Nat :=
  (l.getD i 0).toNat + 2 ^ 8 * (l.getD (i + 1) 0).toNat + 2 ^ 16 * (l.getD (i + 2) 0).toNat +
    2 ^ 24 * (l.getD (i + 3) 0).toNat

/-- Two places with the same four bytes as a number have the same four bytes. -/
theorem quad_eq {l : List UInt8} {i j : Nat} (h : quad l i = quad l j) (t : Nat) (ht : t < 4) :
    l.getD (i + t) 0 = l.getD (j + t) 0 := by
  unfold quad at h
  have := (l.getD i 0).toNat_lt; have := (l.getD (i + 1) 0).toNat_lt
  have := (l.getD (i + 2) 0).toNat_lt; have := (l.getD (i + 3) 0).toNat_lt
  have := (l.getD j 0).toNat_lt; have := (l.getD (j + 1) 0).toNat_lt
  have := (l.getD (j + 2) 0).toNat_lt; have := (l.getD (j + 3) 0).toNat_lt
  rw [← UInt8.toNat_inj]
  match t, ht with
  | 0, _ => simp only [Nat.add_zero]; omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega

theorem or_mul {x y k : Nat} (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + 2 ^ k * y := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]; omega

/-- The bitwise little-endian word of four bytes, as `read4` computes it, is their number. -/
theorem toNat_word4 (a b c d : UInt8) :
    (a.toUInt64 ||| b.toUInt64 <<< 8 ||| c.toUInt64 <<< 16 ||| d.toUInt64 <<< 24).toNat =
      a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, Nat.shiftLeft_eq,
    UInt64.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat * 2 ^ 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : c.toNat * 2 ^ 16 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : d.toNat * 2 ^ 24 < 2 ^ 64),
    or_mul (x := a.toNat) (by omega), or_mul (x := a.toNat + 2 ^ 8 * b.toNat) (by omega),
    or_mul (x := a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat) (by omega)]

theorem map_extBytes (rest : Nat) :
    (extBytes rest).map UInt8.toNat = List.replicate (rest / 255) 255 ++ [rest % 255] := by
  simp [extBytes, List.map_replicate, toNat_toUInt8 (by omega : rest % 255 < 256)]

theorem replicate_min_succ {a q : Nat} {x : Nat} (h : a < q) :
    List.replicate (min (a + 1) q) x = List.replicate (min a q) x ++ [x] := by
  rw [show min (a + 1) q = min a q + 1 by omega, List.replicate_succ']

/-- The bitwise word of the four bytes of an array from `i`, as `read4` computes it, is `quad` of
them. -/
theorem toNat_read4 {n : Nat} (v : Vector UInt8 n) (i : Nat) (h : i + 3 < n) :
    (v[i].toUInt64 ||| v[i + 1].toUInt64 <<< 8 ||| v[i + 2].toUInt64 <<< 16 |||
      v[i + 3].toUInt64 <<< 24).toNat = quad v.toList i := by
  have e : ∀ j (hj : j < n), v.toList.getD j 0 = v[j] := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  rw [toNat_word4, quad, e i (by omega), e (i + 1) (by omega), e (i + 2) (by omega),
    e (i + 3) (by omega)]

theorem take_min_succ {l : List UInt8} {a : Nat} (h : a < l.length) :
    (l.take (min (a + 1) l.length)).map UInt8.toNat =
      (l.take (min a l.length)).map UInt8.toNat ++ [l[a].toNat] := by
  rw [show min (a + 1) l.length = a + 1 by omega, show min a l.length = a by omega,
    List.take_add_one, List.getElem?_eq_getElem h, List.map_append]
  rfl

theorem ite_min_15 (len : Nat) : (if len < 15 then len else 15) = min len 15 := by
  split <;> omega

theorem map_litBytes (lits : List UInt8) (mTok : Nat) :
    (litBytes lits mTok).map UInt8.toNat =
      (min lits.length 15 * 16 + mTok) % 256 ::
        ((if 15 ≤ lits.length then (extBytes (lits.length - 15)).map UInt8.toNat else []) ++
          lits.map UInt8.toNat) := by
  simp only [litBytes, List.map_cons, List.map_append]
  split <;> simp [Nat.toUInt8, UInt8.toNat_ofNat]

/-- A sequence the compressor writes keeps its invariant: its literals are the bytes from the
anchor to the position `pos`, and its match, found at `c`, agrees with the bytes at `pos` in its
first four bytes, by `quad`, and in the rest, by `matchLength`. -/
theorem prefix_match {src lits : List UInt8} {W W2 : List Nat} {anchor pos c r mTok : Nat}
    (h : Prefix W (src.take anchor)) (hlits : lits = (src.drop anchor).take (pos - anchor))
    (hW : W2 = W ++ (litBytes lits mTok).map UInt8.toNat ++
      (matchBytes (pos - c) r).map UInt8.toNat)
    (hap : anchor ≤ pos) (hc : c < pos) (hoff : pos - c < 65536) (h4 : 4 ≤ r)
    (hr : pos + r ≤ src.length) (htok : mTok = min (r - 4) 15) (hq : quad src c = quad src pos)
    (hm : ∀ j, 4 ≤ j → j < r → src[c + j]? = src[pos + j]?) :
    Prefix W2 (src.take (pos + r)) := by
  subst hW hlits
  have hlen : ((src.drop anchor).take (pos - anchor)).length = pos - anchor := by simp; omega
  have := prefix_seq (off := pos - c) (lits := (src.drop anchor).take (pos - anchor)) h h4 htok
    (by omega)
    (by rw [List.length_take, hlen]; omega) hoff
  have htake : src.take anchor ++ (src.drop anchor).take (pos - anchor) = src.take pos := by
    rw [← List.take_add, show anchor + (pos - anchor) = pos by omega]
  rw [htake, show pos - c = pos - c from rfl] at this
  rw [← copyMatch_take hc hr]
  · exact this
  · intro j hj
    by_cases h4j : 4 ≤ j
    · exact hm j h4j hj
    · have := quad_eq hq j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.getD_some] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), this]

/-- The bytes of the slice `lo...<lo + len` of `l`, as a call that takes the slice reads them. -/
theorem ite_slice (x l : List UInt8) (a b : Nat) :
    (if a = 0 ∧ b = l.length then x = l else x = (l.drop a).take b) = (x = (l.drop a).take b) := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp
  · rfl

/-- `prefix_match` in the terms the compressor's proof has: the facts of the calls of `read4`,
`matchLength`, `putLiterals` and `putMatch`, about the lists and the writers they were given. -/
theorem prefix_step {src l2 l3 l4 lits : List UInt8} {W W2 WL WL0 WM WM0 : List Nat}
    {ok0 ok1 ok2 : Bool} {r1 r2 : UInt64} (anchor pos : Nat) {c r mTok : Nat}
    (hm : ∀ j, 4 ≤ j → j < r → l2[c + j]? = l2[pos + j]?) (hl2 : l2 = src)
    (hM : ok2 = true → ok1 = true ∧ WM = WM0 ++ (matchBytes (pos - c) r).map UInt8.toNat)
    (hL : ok1 = true → ok0 = true ∧ WL = WL0 ++ (litBytes lits mTok).map UInt8.toNat)
    (h : ok0 = true → Prefix W (src.take anchor)) (hok : ok2 = true)
    (hr1 : r1.toNat = quad l3 c) (hr2 : r2.toNat = quad l4 pos) (hr : r1 = r2)
    (hl3 : l3 = src) (hl4 : l4 = src)
    (hW : W2 = WM) (hW1 : WM0 = WL) (hW0 : WL0 = W)
    (hlits : lits = (src.drop anchor).take (pos - anchor))
    (hap : anchor ≤ pos) (hc : c < pos) (hoff : pos - c < 65536) (h4 : 4 ≤ r)
    (hrl : pos + r ≤ src.length) (htok : mTok = min (r - 4) 15) :
    Prefix W2 (src.take (pos + r)) := by
  subst hl2 hl3 hl4 hr hW hW1 hW0
  obtain ⟨h1, hM⟩ := hM hok
  obtain ⟨h0, hL⟩ := hL h1
  exact prefix_match (h h0) hlits (by rw [hM, hL]) hap hc hoff h4 hrl htok
    (by rw [← hr1, ← hr2]) hm

end Millipede.Examples.Lz4.Enc
