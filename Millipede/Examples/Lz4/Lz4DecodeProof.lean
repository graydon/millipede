module

public import Millipede.Examples.Lz4.Lz4SpecFacts
public import Millipede.Lib.Proof

/-!
# The LZ4 decoder as a machine

The decoder `decodeBlock` of `Millipede.Examples.Lz4.Lz4Decode` reads a block one byte at a time, as a
machine over the parts of a sequence, while `Spec.parse` reads it one sequence at a time. This
module relates the two, so that the decoder's own proof is a simulation of one step of the
machine per byte.

`Vars` holds the decoder's variables, and the machine's state `DState` is those variables with the
bytes written. `step` is the effect of one byte, and dispatches on the part of a sequence the byte
belongs to: `token`, `litLength`, `literal`, `offsetLow`, `offsetHigh` and `matchExt` each say
what one part does, and the decoder has one function for each, whose contract is that part. `upto`
is the state after the first bytes of a block.

`rest` gives, for a state and the bytes left, what `Spec.decompress` makes of the whole block: the
parse of the bytes left, taken up where the state stands. One lemma for each part, from
`rest_token` to `rest_matchExt`, says that the part keeps it, `rest_cons` puts them together for
one step, and `upto_rest` follows a block by induction over the bytes read. `finish_upto` is what
the decoder's last test gives.

The decoder's loop invariant is `Tracks`: its variables are `upto` of the bytes it has read, or it
has returned an error where the machine fails. `Tracks.next` is the bridge from the contract of
one step of the code to the invariant, and `post_end`, `post_end_err` and `post_err` give the
decoder's postcondition.
-/

@[expose] public section

namespace Millipede.Examples.Lz4.Decoder

open Millipede Millipede.Examples.Lz4.Spec

/-! ## The rest of a block -/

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

/-- The offset that a sequence's two offset bytes give, the first the low byte. -/
def offsetOf (lo hi : UInt8) : Nat :=
  lo.toNat + 256 * hi.toNat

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
  | lo :: hi :: bytes => afterOffset cap out nibble (offsetOf lo hi) bytes

/-- The rest of a block that starts with `count` literals. -/
def withLits (cap : Nat) (out : List UInt8) (count nibble : Nat) (bytes : List UInt8) :
    Option (List UInt8) :=
  if bytes.length < count then none
  else afterLits cap (out ++ bytes.take count) nibble (bytes.drop count)

/-- A block that starts with a token is the token's literals and what follows them. -/
theorem blockFrom_cons (cap : Nat) (out : List UInt8) (token : UInt8) (bytes : List UInt8) :
    blockFrom cap out (token :: bytes) =
      (lengthOf (token.toNat / 16) 0 bytes).bind fun lit =>
        withLits cap out lit.value (token.toNat % 16) lit.rest := by
  simp only [blockFrom, parse, List.length_cons, parseFrom]
  cases hl : lengthOf (token.toNat / 16) 0 bytes with
  | none => rfl
  | some lit =>
    have hlit := lengthOf_some hl
    simp only [Option.bind_some, withLits]
    split
    · rfl
    rename_i hlen
    split
    · rename_i hdrop
      simp [afterLits, hdrop, ending, reaches, expand, copyMatch]
    · rename_i hdrop
      simp [afterLits, hdrop]
    · rename_i lo hi rest hdrop
      have hrest : rest.length + 2 ≤ lit.rest.length := by
        have := congrArg List.length hdrop
        simp at this
        omega
      simp only [hdrop, afterLits, afterOffset, offsetOf]
      cases hm : lengthOf (token.toNat % 16) 4 rest with
      | none => rfl
      | some len =>
        have hm' := lengthOf_some hm
        rw [Option.bind_some, Option.bind_some, parseFrom_eq _ _ (by omega)]
        cases hp : parse len.rest with
        | none => simp [blockFrom, hp]
        | some
          seqs =>
          simp only [Option.map_some, Option.bind_some, reaches, expand, blockFrom, hp,
            length_copyMatch, List.length_append, List.length_take]
          have h0 : (len.value == 0) = false := by
            simp
            omega
          rw [h0, Bool.false_or]
          repeat' split
          all_goals simp_all

theorem blockFrom_some {cap : Nat} {out bytes o : List UInt8}
    (h : blockFrom cap out bytes = some o) : out.length ≤ o.length ∧ o.length ≤ cap := by
  unfold blockFrom at h
  cases hp : parse bytes <;> simp only [hp, Option.bind_none, Option.bind_some] at h
  · cases h
  · split at h
    · cases h
      exact ⟨length_expand _ _, by omega⟩
    · cases h

theorem afterOffset_some {cap nibble off : Nat} {out bytes o : List UInt8}
    (h : afterOffset cap out nibble off bytes = some o) :
    out.length + 4 + nibble ≤ o.length ∧ o.length ≤ cap := by
  unfold afterOffset at h
  cases hl : lengthOf nibble 4 bytes <;> simp only [hl, Option.bind_none, Option.bind_some] at h
  · cases h
  · split at h
    · have := blockFrom_some h
      have := lengthOf_some hl
      simp only [length_copyMatch] at *
      omega
    · cases h

theorem afterLits_some {cap nibble : Nat} {out bytes o : List UInt8}
    (h : afterLits cap out nibble bytes = some o) : out.length ≤ o.length ∧ o.length ≤ cap := by
  unfold afterLits at h
  split at h
  · unfold ending at h
    split at h <;> cases h
    omega
  · cases h
  · have := afterOffset_some h
    omega

theorem withLits_some {cap count nibble : Nat} {out bytes o : List UInt8}
    (h : withLits cap out count nibble bytes = some o) :
    out.length + count ≤ o.length ∧ o.length ≤ cap := by
  unfold withLits at h
  split at h
  · cases h
  · have := afterLits_some h
    simp at this
    omega

/-! ## The machine -/

/-! The parts of a sequence, which the decoder's variable `state` numbers. An enum would say this
better, but a `match` on an enum field of `Vars` makes the generated bridges of `stepByte` case on
the field once for each of its six callees, which took 28 of its 33 seconds. The proofs read the
names as their numbers. -/

namespace Part

/-- the token -/
abbrev token : UInt64 :=
  0

/-- an extension byte of the literal length -/
abbrev litLength : UInt64 :=
  1

/-- a literal -/
abbrev literal : UInt64 :=
  2

/-- the offset's low byte, or the end of the block, which may come only here -/
abbrev offsetLow : UInt64 :=
  3

/-- the offset's high byte -/
abbrev offsetHigh : UInt64 :=
  4

/-- an extension byte of the match length -/
abbrev matchExt : UInt64 :=
  5

end Part

attribute [simp] Part.token Part.litLength Part.literal Part.offsetLow Part.offsetHigh Part.matchExt

/-- The decoder's variables between two bytes of a block. This is data the decoder computes with,
and the decoder's functions take it by reference. -/
structure Vars where
  /-- the part of a sequence the next byte belongs to, one of `Part` -/
  state : UInt64
  /-- the literal length read so far, or the literals left to copy -/
  lit : UInt64
  /-- the token's low nibble, the match length less four -/
  nibble : UInt8
  /-- the offset's low byte -/
  offLo : UInt8
  /-- the match's offset -/
  off : usize
  /-- the number of bytes written -/
  pos : usize
  deriving Data

/-- The machine's state between two bytes: the decoder's variables and the bytes written. This is
proof-only data. -/
structure DState where
  /-- the decoder's variables -/
  vars : Vars
  /-- the bytes written -/
  out : List UInt8

/-- The state of the decoder whose variables are `v` and whose output array is `dst`, which holds
the bytes written in its first `v.pos` bytes. -/
def Vars.view {m : Nat} (v : Vars) (dst : Vector UInt8 m) : DState :=
  ⟨v, dst.toList.take v.pos⟩

/-- The state before the first byte. -/
def init : DState :=
  ⟨⟨0, 0, 0, 0, 0, 0⟩, []⟩

/-- A token: its high nibble is the literal length, which 15 extends and 0 skips, and its low
nibble is the match length less four. -/
def token (v : Vars) (b : UInt8) : Vars :=
  { v with
    lit := b.toUInt64 >>> 4, nibble := b &&& 15,
    state :=
      if b.toUInt64 >>> 4 = 15 then Part.litLength
      else if b.toUInt64 >>> 4 = 0 then Part.offsetLow else Part.literal }

/-- An extension byte of the literal length, with `rest` bytes after it: more literals than bytes
left is malformed, and a byte other than 255 ends the extension. -/
def litLength (rest : Nat) (v : Vars) (b : UInt8) : Option Vars :=
  if rest.toUInt64 < v.lit then none
  else
    some
      { v with
        lit := v.lit + b.toUInt64, state := if b = 255 then v.state else Part.literal }

/-- A literal, written when the output has room for it; the last ends the literals. -/
def literal (cap : Nat) (s : DState) (b : UInt8) : Option DState :=
  if cap ≤ s.out.length then none
  else
    let vars : Vars :=
      { s.vars with
        pos := s.vars.pos + 1, lit := s.vars.lit - 1,
        state := if s.vars.lit - 1 = 0 then Part.offsetLow else s.vars.state }
    some ⟨vars, s.out ++ [b]⟩

/-- The offset's low byte. -/
def offsetLow (v : Vars) (b : UInt8) : Vars :=
  { v with
    offLo := b, state := Part.offsetHigh }

/-- `count` bytes of a match at `off` after `out`, when they fit in `cap`. -/
def copyIn (cap off : Nat) (out : List UInt8) (count : Nat) : Option (List UInt8) :=
  if out.length + count ≤ cap then some (copyMatch off out count) else none

/-- The offset's high byte: an offset of zero, or one before the start of the output, is
malformed, and otherwise the first `nibble + 4` bytes of the match are copied. A nibble of 15
says that extension bytes follow. -/
def offsetHigh (cap : Nat) (s : DState) (b : UInt8) : Option DState :=
  if offsetOf s.vars.offLo b = 0 ∨ s.out.length < offsetOf s.vars.offLo b then none
  else
    (copyIn cap (offsetOf s.vars.offLo b) s.out (s.vars.nibble.toNat + 4)).map fun out =>
      let vars : Vars :=
        { s.vars with
          off := offsetOf s.vars.offLo b, pos := s.vars.pos + (s.vars.nibble.toNat + 4),
          state := if s.vars.nibble = 15 then Part.matchExt else Part.token }
      ⟨vars, out⟩

/-- An extension byte of the match length, which copies that many more bytes of the match; a byte
other than 255 ends the sequence. -/
def matchExt (cap : Nat) (s : DState) (b : UInt8) : Option DState :=
  if s.vars.off = 0 ∨ s.out.length < s.vars.off then none
  else
    (copyIn cap s.vars.off s.out b.toNat).map fun out =>
      let vars : Vars :=
        { s.vars with
          pos := s.vars.pos + b.toNat, state := if b = 255 then s.vars.state else Part.token }
      ⟨vars, out⟩

/-- The effect of the byte `b` with `rest` bytes after it and room for `cap` bytes of output, or
`none` where the decoder returns an error. -/
def step (cap rest : Nat) (s : DState) (b : UInt8) : Option DState :=
  if s.vars.state = Part.token then some { s with vars := token s.vars b }
  else
    if s.vars.state = Part.litLength then
      (litLength rest s.vars b).map fun v => { s with vars := v }
    else
      if s.vars.state = Part.literal then literal cap s b
      else
        if s.vars.state = Part.offsetLow then some { s with vars := offsetLow s.vars b }
        else if s.vars.state = Part.offsetHigh then offsetHigh cap s b else matchExt cap s b

/-- The state after the first `i` bytes of `input`, or `none` where the decoder has returned an
error. -/
def upto (cap : Nat) (input : List UInt8) : Nat → Option DState
  | 0 => some init
  | i + 1 =>
    (upto cap input i).bind fun s =>
      match input[i]? with
      | some b => step cap (input.length - (i + 1)) s b
      | none => none

/-- What the decoder gives at the end of its input. -/
def finish (s : DState) : Option (List UInt8) :=
  if s.vars.state = Part.offsetLow then some s.out else none

/-- The facts that every state the decoder reaches keeps. This is proof-only evidence. -/
structure Good (cap : Nat) (s : DState) : Prop where
  /-- the output fits -/
  fits : s.out.length ≤ cap
  /-- the position counts the bytes written -/
  pos : s.vars.pos = s.out.length
  /-- the state is one of six -/
  state : s.vars.state.toNat ≤ 5
  /-- an extended literal length is at least 15 -/
  lit1 : s.vars.state = Part.litLength → 15 ≤ s.vars.lit.toNat
  /-- some literals are left -/
  lit2 : s.vars.state = Part.literal → 0 < s.vars.lit.toNat
  /-- the offset of the last match reaches at most to the start of the output -/
  offFits : s.vars.off ≤ s.out.length
  /-- the offset of a match being extended is not zero -/
  off : s.vars.state = Part.matchExt → 0 < s.vars.off

/-- What the rest of a block gives from the state `s`: the parse of the bytes left, taken up where
the state stands. -/
def rest (cap : Nat) (s : DState) (bytes : List UInt8) : Option (List UInt8) :=
  if s.vars.state = Part.token then blockFrom cap s.out bytes
  else
    if s.vars.state = Part.litLength then
      (extend s.vars.lit.toNat bytes).bind fun t =>
        withLits cap s.out t.value s.vars.nibble.toNat t.rest
    else
      if s.vars.state = Part.literal then
        withLits cap s.out s.vars.lit.toNat s.vars.nibble.toNat bytes
      else
        if s.vars.state = Part.offsetLow then afterLits cap s.out s.vars.nibble.toNat bytes
        else
          if s.vars.state = Part.offsetHigh then
            match bytes with
            | hi :: bytes =>
              afterOffset cap s.out s.vars.nibble.toNat (offsetOf s.vars.offLo hi) bytes
            | [] => none
          else
            (extend 0 bytes).bind fun t => blockFrom cap (copyMatch s.vars.off s.out t.value) t.rest

/-! ## The step, part by part

Each lemma here says which part `step` takes in a state, in the terms of the code's view of the
state, so that the proof of the code's step cites one lemma and one contract for each part.
-/

theorem step_token_view {m rest : Nat} {v v' : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h : v.state = Part.token) (part : v' = token v b) :
    step m rest (v.view dst) b = if true then some (v'.view dst) else none := by
  subst part
  simp [step, h, Vars.view, token]

theorem step_litLength_view {m rest : Nat} {v : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h : v.state = Part.litLength) :
    step m rest (v.view dst) b = (litLength rest v b).map (·.view dst) := by
  simp only [step, h, Vars.view]
  cases hlit : litLength rest v b with
  | none => rfl
  | some
    v' =>
    have hpos : v'.pos = v.pos := by
      simp only [litLength] at hlit
      split at hlit
      · cases hlit
      · cases hlit
        rfl
    simp [hpos]

theorem step_literal_view {m rest : Nat} {v : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h : v.state = Part.literal) : step m rest (v.view dst) b = literal m (v.view dst) b := by
  simp [step, h, Vars.view]

theorem step_offsetLow_view {m rest : Nat} {v v' : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h : v.state = Part.offsetLow) (part : v' = offsetLow v b) :
    step m rest (v.view dst) b = if true then some (v'.view dst) else none := by
  subst part
  simp [step, h, Vars.view, offsetLow]

theorem step_offsetHigh_view {m rest : Nat} {v : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h : v.state = Part.offsetHigh) : step m rest (v.view dst) b = offsetHigh m (v.view dst) b := by
  simp [step, h, Vars.view]

theorem step_matchExt_view {m rest : Nat} {v : Vars} {dst : Vector UInt8 m} {b : UInt8}
    (h :
      ¬v.state = Part.token ∧
        ¬v.state = Part.litLength ∧
        ¬v.state = Part.literal ∧ ¬v.state = Part.offsetLow ∧ ¬v.state = Part.offsetHigh) :
    step m rest (v.view dst) b = matchExt m (v.view dst) b := by simp [step, h, Vars.view]

/-! ## Arithmetic of the decoder's variables -/

theorem toNat_hiNibble (b : UInt8) : (b.toUInt64 >>> 4).toNat = b.toNat / 16 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem land_15 (x : Nat) : x &&& 15 = x % 16 :=
  Nat.and_two_pow_sub_one_eq_mod x 4

theorem toNat_loNibble (b : UInt8) : (b &&& 15).toNat = b.toNat % 16 := by
  simp only [UInt8.toNat_and]
  exact land_15 _

theorem state_cases {x : UInt64} (h : x.toNat ≤ 5) :
    x = Part.token ∨
      x = Part.litLength ∨
      x = Part.literal ∨ x = Part.offsetLow ∨ x = Part.offsetHigh ∨ x = Part.matchExt := by
  simp only [← UInt64.toNat_inj, UInt64.toNat_ofNat]
  omega

/-! ## One byte, part by part -/

/-- A non-empty remaining byte stream split into its next byte and trailing bytes.
This is data. -/
structure NextBytes where
  /-- next byte to consume -/
  head : UInt8
  /-- trailing bytes after `head` -/
  tail : List UInt8

theorem rest_token {cap : Nat} {s : DState} (h : s.vars.state = Part.token) (b : UInt8)
    (bs : List UInt8) : rest cap s (b :: bs) = rest cap { s with vars := token s.vars b } bs := by
  -- the token's high nibble is the literal length, which 15 extends and 0 skips
  simp only [rest, token, h, ↓reduceIte, blockFrom_cons]
  have h16 := toNat_hiNibble b
  have hlt := b.toNat_lt
  simp only [toNat_loNibble]
  by_cases h15 : b.toNat / 16 = 15
  · have e : b.toUInt64 >>> 4 = 15 := UInt64.toNat_inj.mp (by simp [h16, h15])
    simp [e, h15, lengthOf]
  · have e : b.toUInt64 >>> 4 ≠ 15 := by
      intro e
      apply h15
      rw [← h16, e]
      rfl
    by_cases h0 : b.toNat / 16 = 0
    · have e0 : b.toUInt64 >>> 4 = 0 := UInt64.toNat_inj.mp (by simp [h16, h0])
      simp [e0, h0, lengthOf, withLits]
    · have e0 : b.toUInt64 >>> 4 ≠ 0 := by
        intro e0
        apply h0
        rw [← h16, e0]
        rfl
      simp [e, e0, h15, h16, lengthOf]

theorem rest_litLength {cap : Nat} {s : DState} (g : Good cap s) (h : s.vars.state = Part.litLength)
    (inp : NextBytes) (hlen : inp.tail.length < 2 ^ 32) :
    rest cap s (inp.head :: inp.tail) =
      (litLength inp.tail.length s.vars inp.head).bind fun v =>
        rest cap { s with vars := v } inp.tail := by
  -- more literals than bytes left fails both ways, and otherwise the byte adds to the length
  obtain ⟨b, bs⟩ := inp
  dsimp only at hlen
  have g1 : 15 ≤ s.vars.lit.toNat := g.lit1 h
  simp only [rest, litLength, h, ↓reduceIte]
  have hb := b.toNat_lt
  by_cases hbig : bs.length < s.vars.lit.toNat
  · have e : bs.length.toUInt64 < s.vars.lit := by
      simp [UInt64.lt_iff_toNat_lt]
      omega
    simp only [e, ↓reduceIte, Option.bind_none]
    cases he : extend s.vars.lit.toNat (b :: bs) with
    | none => rfl
    | some t =>
      have := extend_some he
      simp [withLits]
      simp at this
      omega
  · have e : ¬bs.length.toUInt64 < s.vars.lit := by
      simp [UInt64.lt_iff_toNat_lt]
      omega
    have hsum : (s.vars.lit + b.toUInt64).toNat = s.vars.lit.toNat + b.toNat := by
      simp [UInt64.toNat_add]
      omega
    simp only [e, ↓reduceIte, extend, Option.bind_some]
    by_cases h255 : b = 255
    · subst h255
      simp
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp [h255, hsum]

theorem rest_literal {cap : Nat} {s : DState} (h : s.vars.state = Part.literal)
    (g2 : 0 < s.vars.lit.toNat) (b : UInt8) (bs : List UInt8) :
    rest cap s (b :: bs) = (literal cap s b).bind (rest cap · bs) := by
  -- a literal with the output full fails both ways, and the last literal ends the literals
  simp only [rest, literal, h, ↓reduceIte]
  have hle : (1 : UInt64) ≤ s.vars.lit := by
    simp [UInt64.le_iff_toNat_le]
    omega
  have hsub : (s.vars.lit - 1).toNat = s.vars.lit.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ hle]
    simp
  by_cases hfull : cap ≤ s.out.length
  · simp only [hfull, ↓reduceIte, Option.bind_none]
    cases hw : withLits cap s.out s.vars.lit.toNat s.vars.nibble.toNat (b :: bs) with
    | none => rfl
    | some o =>
      have := withLits_some hw
      omega
  · simp only [hfull, ↓reduceIte, Option.bind_some]
    by_cases h1 : s.vars.lit.toNat = 1
    · have e : s.vars.lit - 1 = 0 := UInt64.toNat_inj.mp (by simp [hsub, h1])
      simp [e, withLits, h1, afterLits]
    · have e : s.vars.lit - 1 ≠ 0 := by
        intro e
        have hnat := congrArg UInt64.toNat e
        simp at hnat
        omega
      obtain ⟨k, hk⟩ : ∃ k, s.vars.lit.toNat = k + 1 := ⟨s.vars.lit.toNat - 1, by omega⟩
      simp [e, withLits, hsub, hk]

theorem rest_offsetLow {cap : Nat} {s : DState} (h : s.vars.state = Part.offsetLow) (b : UInt8)
    (bs : List UInt8) :
    rest cap s (b :: bs) = rest cap { s with vars := offsetLow s.vars b } bs := by
  -- the low byte waits for the high one, and a block may not end between them
  simp only [rest, offsetLow, h]
  cases bs with
  | nil => simp [afterLits]
  | cons hi r => simp [afterLits]

theorem rest_offsetHigh {cap : Nat} {s : DState} (h : s.vars.state = Part.offsetHigh) (b : UInt8)
    (bs : List UInt8) : rest cap s (b :: bs) = (offsetHigh cap s b).bind (rest cap · bs) := by
  -- a bad offset fails both ways; otherwise the first bytes of the match are copied when they
  -- fit, and the rest of the match length follows when the nibble is 15
  simp only [rest, offsetHigh, h, ↓reduceIte, afterOffset]
  by_cases hoff : offsetOf s.vars.offLo b = 0 ∨ s.out.length < offsetOf s.vars.offLo b
  · have : ¬(0 < offsetOf s.vars.offLo b ∧ offsetOf s.vars.offLo b ≤ s.out.length) := by omega
    simp [hoff, this]
  · have hok : 0 < offsetOf s.vars.offLo b ∧ offsetOf s.vars.offLo b ≤ s.out.length := by omega
    simp only [hok, and_self, ↓reduceIte, hoff, copyIn]
    by_cases hfit : s.out.length + (s.vars.nibble.toNat + 4) ≤ cap
    · simp only [hfit, ↓reduceIte, Option.map_some, Option.bind_some]
      by_cases h15 : s.vars.nibble = 15
      · simp [h15, lengthOf, extend_eq 19, Option.bind_map, Function.comp_def, copyMatch_add]
      · have h15' : s.vars.nibble.toNat ≠ 15 := fun e => h15 (UInt8.toNat_inj.mp (by simp [e]))
        simp [h15, h15', lengthOf, Nat.add_comm 4]
    · simp only [hfit, ↓reduceIte, Option.map_none, Option.bind_none]
      cases hl : lengthOf s.vars.nibble.toNat 4 bs with
      | none => rfl
      | some
        len =>
        cases hb : blockFrom cap (copyMatch (offsetOf s.vars.offLo b) s.out len.value) len.rest
        · simpa using hb
        · have := blockFrom_some hb
          have := lengthOf_some hl
          simp only [length_copyMatch] at *
          omega

theorem rest_matchExt {cap : Nat} {s : DState} (h : s.vars.state = Part.matchExt)
    (go : 0 < s.vars.off ∧ s.vars.off ≤ s.out.length) (b : UInt8) (bs : List UInt8) :
    rest cap s (b :: bs) = (matchExt cap s b).bind (rest cap · bs) := by
  -- the byte's bytes of the match are copied when they fit, and 255 says that more follow
  simp (config := { decide := true }) only [rest, matchExt, h, ↓reduceIte]
  have hc : ¬(s.vars.off = 0 ∨ s.out.length < s.vars.off) := by omega
  simp only [hc, ↓reduceIte, copyIn]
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
    | some
      t =>
      have hv : b.toNat ≤ t.value := by
        simp only [extend] at he
        split at he
        · have := extend_some he
          subst_vars
          simp at *
          omega
        · cases he
          simp
      cases hb : blockFrom cap (copyMatch s.vars.off s.out t.value) t.rest
      · simpa using hb
      · have := blockFrom_some hb
        simp only [length_copyMatch] at this
        omega

/-- One byte keeps what the rest of the block gives: the machine's step from `s`, followed by the
rest of the block from the state it reaches. -/
theorem rest_cons {cap : Nat} {s : DState} (g : Good cap s) (b : UInt8) (bs : List UInt8)
    (hlen : bs.length < 2 ^ 32) :
    rest cap s (b :: bs) = (step cap bs.length s b).bind (rest cap · bs) := by
  rcases state_cases g.state with h | h | h | h | h | h
  · simp [rest_token h, step, h]
  · rw [rest_litLength g h ⟨b, bs⟩ hlen]
    simp only [step, h]
    simp
    cases litLength bs.length s.vars b <;> rfl
  · rw [rest_literal h (g.lit2 h)]
    simp [step, h]
  · simp [rest_offsetLow h, step, h]
  · rw [rest_offsetHigh h]
    simp [step, h]
  · rw [rest_matchExt h ⟨g.off h, g.offFits⟩]
    simp [step, h]

/-- At the end of the block, the rest of the block is what the decoder's last test gives. -/
theorem rest_nil {cap : Nat} {s : DState} (g : Good cap s) : rest cap s [] = finish s := by
  rcases state_cases g.state with h | h | h | h | h | h <;>
    simp (config := { decide := true }) [rest, finish, h, blockFrom, parse, parseFrom, extend,
      withLits, afterLits, ending, g.fits]
  have := g.lit2 h
  omega

theorem step_good {cap rest : Nat} {s s' : DState} {b : UInt8} (g : Good cap s)
    (hlen : rest < 2 ^ 32) (h : step cap rest s b = some s') : Good cap s' := by
  have gf := g.fits
  have gp := g.pos
  have gl1 := g.lit1
  have gl2 := g.lit2
  have go := g.off
  have gof := g.offFits
  rcases state_cases g.state with hs | hs | hs | hs | hs | hs <;>
    simp only [step, hs, token, litLength, literal, offsetLow, offsetHigh, matchExt, copyIn,
      ↓reduceIte] at h
  all_goals
    (repeat' split at h) <;>
      simp only [Option.some.injEq, reduceCtorEq, Option.map_some, Option.map_none] at h
  all_goals subst h
  have h16 := toNat_hiNibble b
  have hb := b.toNat_lt
  all_goals constructor
  all_goals
    simp_all [length_copyMatch, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt,
      Nat.shiftRight_eq_div_pow]
  all_goals try omega
  all_goals
    have := b.toNat_lt
    omega

/-! ## The bytes read -/

/-- A compressed block paired with its output capacity and 32-bit length bound. This is a mix of
data and proof-only evidence. -/
structure BlockInput where
  /-- maximum output capacity in bytes -/
  cap : Nat
  /-- compressed block bytes -/
  bytes : List UInt8
  /-- block length fits in 32 bits -/
  small : bytes.length < 2 ^ 32

theorem upto_succ {cap : Nat} {input : List UInt8} {i : Nat} {s : DState}
    (h : upto cap input i = some s) (hi : i < input.length) :
    upto cap input (i + 1) = step cap (input.length - (i + 1)) s input[i] := by
  simp [upto, h, List.getElem?_eq_getElem hi]

theorem good_init (cap : Nat) : Good cap init :=
  ⟨by simp [init], by simp [init], by simp [init], by simp [init], by simp [init], by simp [init],
    by simp [init]⟩

/-- After the first `i` bytes of a block, where the decoder has not failed, the rest of the
block from its state gives what the whole block decompresses to, and where it has failed, the
block does not decompress. -/
theorem upto_rest (blk : BlockInput) (i : Nat) (hi : i ≤ blk.bytes.length) :
    match upto blk.cap blk.bytes i with
    | some s => Good blk.cap s ∧ rest blk.cap s (blk.bytes.drop i) = decompress blk.bytes blk.cap
    | none => decompress blk.bytes blk.cap = none := by
  -- one byte more is one step of the machine, which `rest_cons` follows
  have hlen := blk.small
  induction i with
  | zero => exact ⟨good_init blk.cap, by simp [rest, init, decompress_eq]⟩
  | succ i ih =>
    have ih := ih (by omega)
    cases hs : upto blk.cap blk.bytes i with
    | none =>
      simp only [hs] at ih
      simp [upto, hs, ih]
    | some s =>
      simp only [hs] at ih
      rw [upto_succ hs (by omega)]
      have hcons : blk.bytes.drop i = blk.bytes[i] :: blk.bytes.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      have hdrop_lt : (blk.bytes.drop (i + 1)).length < 2 ^ 32 := by
        simp
        omega
      rw [hcons, rest_cons ih.1 _ _ hdrop_lt] at ih
      simp only [List.length_drop] at ih
      cases hstep : step blk.cap (blk.bytes.length - (i + 1)) s blk.bytes[i] with
      | none =>
        simp only [hstep, Option.bind_none] at ih
        exact ih.2.symm
      | some s' =>
        simp only [hstep, Option.bind_some] at ih
        exact ⟨step_good ih.1 (by omega) hstep, ih.2⟩

/-- At the end of the block, the decoder's last test gives what the block decompresses to. -/
theorem finish_upto (blk : BlockInput) :
    (upto blk.cap blk.bytes blk.bytes.length).bind finish = decompress blk.bytes blk.cap := by
  have := upto_rest blk blk.bytes.length (Nat.le_refl _)
  cases h : upto blk.cap blk.bytes blk.bytes.length with
  | none =>
    simp only [h] at this
    simp [this]
  | some s =>
    simp only [h, List.drop_length] at this
    simp [← this.2, rest_nil this.1]

/-! ## The decoder's loop -/

/-- The invariant of the decoder's loop: its state is the machine's after the `read` bytes it has
read, unless it has returned an error, which it does only when the block does not decompress. It
is irreducible, so that the proof's search for it among the hypotheses does not unfold it. -/
@[irreducible]
def Tracks (cap : Nat) (input : List UInt8) (read : Nat) (result : Option (Result Unit Nat))
    (s : DState) : Prop :=
  match result with
  | none => upto cap input read = some s
  | some r => r = err () ∧ decompress input cap = none

/-- The byte `byte` at position `index` of `input`, with `rest` bytes after it. This is proof-only
evidence, which the decoder's loop has for the byte it reads. -/
structure ByteAt (input : List UInt8) (index : Nat) (byte : UInt8) (rest : Nat) : Prop where
  /-- the position is inside the input -/
  inBounds : index < input.length
  /-- the input holds the byte there -/
  isByte : input[index] = byte
  /-- the bytes after it -/
  restEq : rest = input.length - (index + 1)

/-- The byte at `i` of an array is the byte at `i` of its first `len` bytes. -/
theorem ByteAt.ofArray {n len i : Nat} (src : Vector UInt8 n) (hi : i < len) (hlen : len ≤ n) :
    ByteAt (src.toList.take len) i (src[i]'(by omega)) (len - i - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
    omega
  · simp
  · simp
    omega

/-- Evidence that one byte at `read` in `input` steps `s` to `s'` with status `ok`.
This is a mix of data and proof-only evidence. -/
structure StepObs (cap read : Nat) (input : List UInt8) (s s' : DState) (ok : Bool) where
  /-- the byte read at position `read` -/
  byte : UInt8
  /-- number of bytes remaining after `read` -/
  rest : Nat
  /-- proof that `byte` occurs at `read` with `rest` trailing bytes -/
  atByte : ByteAt input read byte rest
  /-- machine transition matches `ok` and `s'` -/
  stepEq : step cap rest s byte = if ok then some s' else none

/-- Before the first byte, the decoder's variables are the machine's first state. -/
theorem tracks_zero {m : Nat} (input : List UInt8) (dst : Vector UInt8 m) :
    Tracks m input 0 none (Vars.view ⟨0, 0, 0, 0, 0, 0⟩ dst) := by
  simp [Tracks, upto, init, Vars.view]

/-- A state the decoder tracks keeps the machine's facts. -/
theorem Tracks.good {blk : BlockInput} {read : Nat} {s : DState}
    (h : Tracks blk.cap blk.bytes read none s) (hi : read ≤ blk.bytes.length) : Good blk.cap s := by
  have := upto_rest blk read hi
  simp only [Tracks] at h
  simp only [h] at this
  exact this.1

/-- The decoder's position and offset are inside its output array. -/
theorem Tracks.fits {blk : BlockInput} {read : Nat} {v : Vars} {dst : Vector UInt8 blk.cap}
    (h : Tracks blk.cap blk.bytes read none (v.view dst)) (hi : read ≤ blk.bytes.length) :
    v.pos ≤ blk.cap ∧ v.off ≤ blk.cap := by
  have g := h.good hi
  have := g.pos
  have := g.offFits
  simp [Vars.view] at *
  omega

/-- The bridge from the code to the invariant: a byte that the code's step takes, as the machine
does, keeps the invariant. -/
theorem Tracks.next {cap read : Nat} {input : List UInt8} {s s' : DState}
    (h : Tracks cap input read none s) (obs : StepObs cap read input s s' true) :
    Tracks cap input (read + 1) none s' := by
  simp only [Tracks] at h ⊢
  rw [upto_succ h obs.atByte.inBounds, obs.atByte.isByte, ← obs.atByte.restEq, obs.stepEq]
  rfl

/-- A byte on which the code's step fails, as the machine does, means that the block does not
decompress. -/
theorem Tracks.fail {blk : BlockInput} {read read' : Nat} {s s' s'' : DState}
    (h : Tracks blk.cap blk.bytes read none s) (obs : StepObs blk.cap read blk.bytes s s' false) :
    Tracks blk.cap blk.bytes read' (some (err ())) s'' := by
  have := upto_rest blk (read + 1) obs.atByte.inBounds
  simp only [Tracks] at h ⊢
  rw [upto_succ h obs.atByte.inBounds, obs.atByte.isByte, ← obs.atByte.restEq, obs.stepEq] at this
  simp_all

/-- An error returned meets the decoder's postcondition. -/
theorem post_err {cap read : Nat} {input out : List UInt8} {s : DState} {r : Result Unit Nat}
    (h : Tracks cap input read (some r) s) :
    (∀ k, r = ok k → k ≤ cap) ∧
      ∀ o, decompress input cap = some o ↔ r = ok o.length ∧ out.take o.length = o := by
  simp only [Tracks] at h
  obtain ⟨rfl, hnone⟩ := h
  simp [hnone]

/-- The end of a block in the state that ends one meets the decoder's postcondition. -/
theorem post_end {blk : BlockInput} {v : Vars} {dst : Vector UInt8 blk.cap}
    (h : Tracks blk.cap blk.bytes blk.bytes.length none (v.view dst))
    (h3 : v.state = Part.offsetLow) :
    (∀ k, (ok v.pos : Result Unit Nat) = ok k → k ≤ blk.cap) ∧
      ∀ o,
        decompress blk.bytes blk.cap = some o ↔
          (ok v.pos : Result Unit Nat) = ok o.length ∧ dst.toList.take o.length = o := by
  have hpos := (h.fits (Nat.le_refl _)).1
  rw [← finish_upto blk]
  simp only [Tracks] at h
  refine ⟨?_, fun o => ?_⟩
  · intro k hk
    cases hk
    exact hpos
  · simp only [h, Option.bind_some, finish, Vars.view, h3, ↓reduceIte]
    constructor
    · intro e
      obtain rfl := Option.some.inj e
      simp
      omega
    · rintro ⟨e1, e2⟩
      have hl : v.pos = o.length := by injection e1
      rw [hl, e2]

/-- The end of a block in any other state meets the decoder's postcondition with an error. -/
theorem post_end_err {blk : BlockInput} {out : List UInt8} {s : DState}
    (h : Tracks blk.cap blk.bytes blk.bytes.length none s) (h3 : s.vars.state ≠ Part.offsetLow) :
    (∀ k, (err () : Result Unit Nat) = ok k → k ≤ blk.cap) ∧
      ∀ o,
        decompress blk.bytes blk.cap = some o ↔
          (err () : Result Unit Nat) = ok o.length ∧ out.take o.length = o := by
  rw [← finish_upto blk]
  simp only [Tracks] at h
  simp [h, finish, h3]

/-! ## Writes to the output -/

/-- Bounds for copying one more byte of a match into an output array of capacity `n`.
This is proof-only evidence. -/
structure CopyBounds (n pos off count : Nat) (base : List UInt8) : Prop where
  /-- room remains for the next byte -/
  room : pos + count < n
  /-- match offset is positive -/
  offPos : 0 < off
  /-- match offset reaches into already-written bytes -/
  offLe : off ≤ pos + count
  /-- base prefix length equals `pos` -/
  baseLen : base.length = pos

/-- One more byte of a match, copied from `off` bytes before the position it is written at, is one
more byte of `copyMatch`. -/
theorem take_copy_succ {n pos off count : Nat} {base : List UInt8} {d : Vector UInt8 n}
    (prev : d.toList.take (pos + count) = copyMatch off base count)
    (hb : CopyBounds n pos off count base) :
    (d.set (pos + count)
            (d[pos + count - off]'(by
                have := hb.room
                have := hb.offLe
                omega))
            hb.room).toList.take
        (pos + count + 1) =
      copyMatch off base (count + 1) := by
  have hroom := hb.room
  have hoffPos := hb.offPos
  have hoffLe := hb.offLe
  have hbase := hb.baseLen
  rw [Millipede.Lib.Proof.take_set_succ, prev, copyMatch_add, copyMatch_one]
  have hlen : (copyMatch off base count).length = pos + count := by
    rw [length_copyMatch]
    omega
  congr 2
  rw [List.getD_eq_getElem?_getD, hlen, ← prev, List.getElem?_take]
  simp [show pos + count - off < pos + count by omega, show pos + count - off < n by omega]

end Millipede.Examples.Lz4.Decoder
