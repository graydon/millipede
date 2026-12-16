module

public import Millipede.Examples.Lz4.Lz4SpecFacts

/-!
# The facts behind the proof of the LZ4 encoder

The compressor `encodeBlock` of `Millipede.Examples.Lz4.Lz4Encode` writes a block one sequence at a
time, through the functions `putLiterals` and `putMatch`, whose contracts append
`Spec.literalBytes` and `Spec.matchBytes`, the two halves of `Spec.seqBytes`. Its loop invariant
says that the bytes written so far are `Spec.format` of some sequences with matches, `body`, and
`Prefix` says what the compressor knows of them: they decode to the input before the literals not
yet written, every match keeps the format's rules, and the input left after them is long enough
for the rules at the end of a block.

`Prefix.extend` adds a sequence with the match the compressor found, described by `Match`, and
`Prefix.close` shows that the rest of the input as the last literals completes a well-formed block
that decodes to the input. `copyMatch_take` is the heart of the first: a match whose bytes agree
with the bytes it replaces copies the input.

`size_extend` and `size_close` bound what is written: after the input before `anchor`, at most
`anchor + anchor / 255` bytes, so the whole block fits in `Spec.compressBound` of the input, which
is how `encodeBlock` is shown to succeed when the output has that room.
-/

@[expose] public section

namespace Millipede.Examples.Lz4.Enc

open Millipede.Examples.Lz4.Spec

/-! ## Lengths of what is written -/

@[simp] theorem length_extBytes (rest : Nat) : (extBytes rest).length = rest / 255 + 1 := by
  simp [extBytes]

@[simp] theorem length_lengthExt (len : Nat) :
    (lengthExt len).length = if 15 ≤ len then (len - 15) / 255 + 1 else 0 := by
  unfold lengthExt; split <;> simp

@[simp] theorem length_literalBytes (lits : List UInt8) (matchNibble : Nat) :
    (literalBytes lits matchNibble).length = 1 + (lengthExt lits.length).length + lits.length := by
  simp [literalBytes]; omega

@[simp] theorem length_matchBytes (offset length : Nat) :
    (matchBytes offset length).length = 2 + (lengthExt (length - 4)).length := by
  simp [matchBytes]; omega

/-- The token of a sequence with `len` literals and the match nibble `matchNibble`, then the
extension of the literal length: the bytes of `literalBytes` before the literals. -/
def tokenBytes (len matchNibble : Nat) : List UInt8 :=
  (min len 15 * 16 + matchNibble).toUInt8 :: lengthExt len

theorem literalBytes_eq (lits : List UInt8) (matchNibble : Nat) :
    literalBytes lits matchNibble = tokenBytes lits.length matchNibble ++ lits := by
  simp [literalBytes, tokenBytes]

/-- A sequence with a match takes no more bytes than the input it covers and one in 255 more, so
after the input before `anchor` at most `anchor + anchor / 255` bytes are written. -/
theorem size_extend {written anchor matchLen : Nat} (lits : List UInt8) (offset : Nat)
    (hwritten : written ≤ anchor + anchor / 255) (hlong : 4 ≤ matchLen) :
    let anchor' := anchor + lits.length + matchLen
    written + (literalBytes lits (min (matchLen - 4) 15)).length +
      (matchBytes offset matchLen).length ≤ anchor' + anchor' / 255 := by
  simp only [length_literalBytes, length_matchBytes, length_lengthExt]
  split <;> split <;> omega

/-- The last literals complete a block within `compressBound` of the input. -/
theorem size_close {written anchor : Nat} (src : List UInt8)
    (hwritten : written ≤ anchor + anchor / 255) (hanchor : anchor ≤ src.length) :
    written + (literalBytes (src.drop anchor) 0).length ≤ compressBound src.length := by
  simp only [length_literalBytes, length_lengthExt, List.length_drop, compressBound]
  split <;> omega

/-! ## Expansions of runs of sequences -/

theorem expand_append (out : List UInt8) (a b : List Seq) :
    expand out (a ++ b) = expand (expand out a) b := by
  induction a generalizing out <;> simp_all [expand]

theorem decode_append (a b : List Seq) : decode (a ++ b) = expand (decode a) b :=
  expand_append [] a b

theorem length_expand_eq (out : List UInt8) (seqs : List Seq) :
    (expand out seqs).length = out.length + (decode seqs).length := by
  induction seqs generalizing out with
  | nil => simp [expand, decode]
  | cons s rest ih =>
    unfold decode
    simp only [expand]
    rw [ih, ih (copyMatch s.offset ([] ++ s.lits) s.length)]
    simp only [length_copyMatch, List.length_append, List.nil_append]
    omega

theorem length_decode_cons (s : Seq) (rest : List Seq) :
    (decode (s :: rest)).length = s.lits.length + s.length + (decode rest).length := by
  unfold decode
  simp only [expand]
  rw [length_expand_eq, length_copyMatch]
  simp [decode]

theorem reaches_append (before : Nat) (a b : List Seq) :
    reaches before (a ++ b) = (reaches before a && reaches (before + (decode a).length) b) := by
  induction a generalizing before with
  | nil => simp [reaches, decode, expand]
  | cons s rest ih =>
    simp only [List.cons_append, reaches, ih, length_decode_cons, Bool.and_assoc]
    congr 3
    omega

/-- A match inside `src`, from `cand` to the position `pos`, whose bytes agree with the bytes at
`pos`, copies those bytes. -/
theorem copyMatch_take {src : List UInt8} {cand pos count : Nat} (hcand : cand < pos)
    (hcount : pos + count ≤ src.length)
    (agree : ∀ j, j < count → src[cand + j]? = src[pos + j]?) :
    copyMatch (pos - cand) (src.take pos) count = src.take (pos + count) := by
  induction count with
  | zero => simp [copyMatch]
  | succ count ih =>
    rw [copyMatch_add, ih (by omega) (fun j hj => agree j (by omega)), copyMatch_one,
      ← Nat.add_assoc, List.take_add_one]
    have h1 : (src.take (pos + count)).length = pos + count := by simp; omega
    have h2 : src[cand + count]'(by omega) = src[pos + count]'(by omega) := by
      have := agree count (by omega)
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at this
    simp only [h1, show pos + count - (pos - cand) = cand + count by omega,
      List.getD_eq_getElem?_getD, List.getElem?_take, show cand + count < pos + count by omega,
      ↓reduceIte, List.getElem?_eq_getElem (by omega : cand + count < src.length),
      List.getElem?_eq_getElem (by omega : pos + count < src.length), Option.getD_some,
      Option.toList_some, h2]

/-! ## The compressor's progress -/

/-- What the compressor knows of the sequences `body` it has written, when the literals not yet
written start at `anchor`. This is proof-only evidence. -/
structure Prefix (src : List UInt8) (anchor : Nat) (body : List Seq) : Prop where
  /-- the sequences decode to the input before `anchor` -/
  decodes : decode body = src.take anchor
  /-- the literals not yet written are inside the input -/
  anchorFits : anchor ≤ src.length
  /-- every match is at least four bytes long, at an offset from 1 to 65535 -/
  matchesOk : ∀ s ∈ body, 4 ≤ s.length ∧ 1 ≤ s.offset ∧ s.offset ≤ 65535
  /-- every match reaches back only into bytes already written -/
  reachesBack : reaches 0 body = true
  /-- after a match, at least five bytes of the input are left, and the input has at least 13 -/
  roomLeft : body ≠ [] → anchor + 5 ≤ src.length ∧ 13 ≤ src.length
  /-- the last match starts at least 12 bytes before the end of the input -/
  lastMatch : ∀ earlier last, body = earlier ++ [last] → anchor + 12 ≤ src.length + last.length

/-- A match the compressor takes at `pos`: `length` bytes from the earlier position `cand` that
agree with the bytes at `pos`, at an offset that two bytes hold. It starts at least 12 bytes and
ends at least 5 bytes before the end of the input. This is proof-only evidence. -/
structure Match (src : List UInt8) (pos cand length : Nat) : Prop where
  /-- the match is from an earlier position -/
  before : cand < pos
  /-- the offset fits in two bytes -/
  offsetFits : pos - cand < 65536
  /-- the match is at least four bytes long -/
  long : 4 ≤ length
  /-- the match starts at least 12 bytes before the end of the input -/
  startsEarly : pos + 12 ≤ src.length
  /-- the match ends at least 5 bytes before the end of the input -/
  endsEarly : pos + length + 5 ≤ src.length
  /-- the bytes from `cand` agree with the bytes from `pos` -/
  agree : ∀ j, j < length → src[cand + j]? = src[pos + j]?

/-- The sequence of the literals from `anchor` to `pos` and the match `m`. -/
def Match.seq {src : List UInt8} {pos cand length : Nat} (_ : Match src pos cand length)
    (anchor : Nat) : Seq :=
  ⟨(src.drop anchor).take (pos - anchor), pos - cand, length⟩

theorem prefix_nil (src : List UInt8) : Prefix src 0 [] :=
  ⟨by simp [decode, expand], by simp, by simp, rfl, by simp, by simp⟩

/-- A sequence the compressor writes, the literals from `anchor` to `pos` and the match `m` at
`pos`, keeps what it knows, with the literals not yet written now starting after the match. -/
theorem Prefix.extend {src : List UInt8} {anchor pos cand length : Nat} {body : List Seq}
    (h : Prefix src anchor body) (hpos : anchor ≤ pos) (m : Match src pos cand length) :
    Prefix src (pos + length) (body ++ [m.seq anchor]) := by
  -- the sequence's literals continue the input, and its match copies the input by `agree`
  have := m.before; have := m.long; have := m.offsetFits; have := m.startsEarly
  have := m.endsEarly
  have hlits : ((src.drop anchor).take (pos - anchor)).length = pos - anchor := by
    simp; omega
  have htake : src.take anchor ++ (src.drop anchor).take (pos - anchor) = src.take pos := by
    rw [← List.take_add, show anchor + (pos - anchor) = pos by omega]
  have hdecode : decode (body ++ [m.seq anchor]) = src.take (pos + length) := by
    rw [decode_append, h.decodes]
    simp only [expand, Match.seq, htake]
    exact copyMatch_take m.before (by omega) m.agree
  have hlenBody : (decode body).length = anchor := by
    rw [h.decodes, List.length_take]; exact Nat.min_eq_left h.anchorFits
  refine ⟨hdecode, by omega, ?_, ?_, fun _ => by omega, ?_⟩
  · intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact h.matchesOk s hs
    · simp only [Match.seq]; omega
  · rw [reaches_append, h.reachesBack, hlenBody]
    simp only [reaches, Match.seq, hlits, Bool.true_and, Bool.and_true, Bool.or_eq_true,
      beq_iff_eq, Bool.and_eq_true]
    exact .inr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  · intro earlier last heq
    obtain ⟨-, hlast⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at hlast
    subst hlast
    simp only [Match.seq]; omega

/-- The rest of the input as the last literals completes a well-formed block that decodes to the
input. -/
theorem Prefix.close {src : List UInt8} {anchor : Nat} {body : List Seq}
    (h : Prefix src anchor body) :
    let seqs := body ++ [⟨src.drop anchor, 0, 0⟩]
    WellFormed seqs ∧ decode seqs = src := by
  intro seqs
  have hdecode : decode seqs = src := by
    simp only [seqs, decode_append, h.decodes, expand, copyMatch, List.take_append_drop]
  -- with no match, nothing is written before the last literals
  have hempty : body = [] → anchor = 0 ∨ src = [] := by
    intro hbody; have := h.decodes; simp [hbody, decode, expand] at this; omega
  refine ⟨⟨⟨body, _, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩, hdecode⟩
  · intro s hs
    have := h.matchesOk s (by simpa [seqs] using hs)
    omega
  · simp only [seqs, reaches_append, h.reachesBack]; simp [reaches]
  · intro earlier last heq
    obtain ⟨-, hlast⟩ := List.append_inj' heq rfl
    simp only [List.cons.injEq, and_true] at hlast
    subst hlast
    rw [hdecode]
    by_cases hbody : body = []
    · rcases hempty hbody with rfl | rfl <;> simp <;> omega
    · have := (h.roomLeft hbody).1; simp; omega
  · intro earlier pen last heq
    have heq' : body ++ [⟨src.drop anchor, 0, 0⟩] = (earlier ++ [pen]) ++ [last] := by
      simpa [seqs] using heq
    obtain ⟨hbody, hlast⟩ := List.append_inj' heq' rfl
    simp only [List.cons.injEq, and_true] at hlast
    subst hlast
    have := h.lastMatch earlier pen hbody
    simp; omega
  · intro hshort
    rw [hdecode] at hshort
    by_cases hbody : body = []
    · simp [seqs, hbody]
    · have := (h.roomLeft hbody).2; omega

/-- Bytes written as a run of sequences, read back as bytes, are those sequences' bytes. -/
theorem map_toUInt8_toNat (l : List UInt8) : (l.map UInt8.toNat).map Nat.toUInt8 = l := by
  simp [Function.comp_def, Nat.toUInt8]

/-! ## The compressor's search -/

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

/-- The bytes at two places agree for `length` bytes when their first four agree by `quad` and
the rest one by one, as `matchLength` checks them. -/
theorem agree_of_quad {src : List UInt8} {cand pos length : Nat}
    (hquad : quad src cand = quad src pos) (hcand : cand < pos)
    (hlen : pos + length ≤ src.length)
    (rest : ∀ j, 4 ≤ j → j < length → src[cand + j]? = src[pos + j]?) :
    ∀ j, j < length → src[cand + j]? = src[pos + j]? := by
  intro j hj
  by_cases h4 : 4 ≤ j
  · exact rest j h4 hj
  · have := quad_eq hquad j (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), this]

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

/-- The bitwise word of the four bytes of an array from `i`, as `read4` computes it, is `quad` of
them. -/
theorem toNat_read4 {n : Nat} (v : Vector UInt8 n) (i : Nat) (h : i + 3 < n) :
    (v[i].toUInt64 ||| v[i + 1].toUInt64 <<< 8 ||| v[i + 2].toUInt64 <<< 16 |||
      v[i + 3].toUInt64 <<< 24).toNat = quad v.toList i := by
  have e : ∀ j (hj : j < n), v.toList.getD j 0 = v[j] := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  rw [toNat_word4, quad, e i (by omega), e (i + 1) (by omega), e (i + 2) (by omega),
    e (i + 3) (by omega)]

/-! ## The bytes the compressor's parts write -/

theorem map_extBytes (rest : Nat) :
    (extBytes rest).map UInt8.toNat = List.replicate (rest / 255) 255 ++ [rest % 255] := by
  simp [extBytes, List.map_replicate, toNat_toUInt8 (by omega : rest % 255 < 256)]

theorem replicate_min_succ {a q : Nat} {x : Nat} (h : a < q) :
    List.replicate (min (a + 1) q) x = List.replicate (min a q) x ++ [x] := by
  rw [show min (a + 1) q = min a q + 1 by omega, List.replicate_succ']

theorem take_min_succ {l : List UInt8} {a : Nat} (h : a < l.length) :
    (l.take (min (a + 1) l.length)).map UInt8.toNat =
      (l.take (min a l.length)).map UInt8.toNat ++ [l[a].toNat] := by
  rw [show min (a + 1) l.length = a + 1 by omega, show min a l.length = a by omega,
    List.take_add_one, List.getElem?_eq_getElem h, List.map_append]
  rfl

theorem ite_min_15 (len : Nat) : (if len < 15 then len else 15) = min len 15 := by
  split <;> omega

theorem map_literalBytes (lits : List UInt8) (matchNibble : Nat) :
    (literalBytes lits matchNibble).map UInt8.toNat =
      (min lits.length 15 * 16 + matchNibble) % 256 ::
        ((if 15 ≤ lits.length then (extBytes (lits.length - 15)).map UInt8.toNat else []) ++
          lits.map UInt8.toNat) := by
  simp only [literalBytes, lengthExt, List.map_cons, List.map_append]
  split <;> simp [Nat.toUInt8, UInt8.toNat_ofNat]

/-- The bytes of the slice `lo...<lo + len` of `l`, as a call that takes the slice reads them. -/
theorem ite_slice (x l : List UInt8) (a b : Nat) :
    (if a = 0 ∧ b = l.length then x = l else x = (l.drop a).take b) = (x = (l.drop a).take b) := by
  split
  · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp
  · rfl

/-! ## The compressor's writes -/

/-- A run of writes through a sticky writer whose end is `wend` that appends `bytes`: the flag
`ok`, what is written `out` and the position `wpos` before, and the same, primed, after. When the
flag holds afterwards the bytes were appended, and a writer with room for them keeps its flag and
moves past them. This is the contract of each of the compressor's parts, which also say that the
end stays. -/
def Appends (ok : Bool) (out : List Nat) (wpos wend : Nat) (bytes : List UInt8) (ok' : Bool)
    (out' : List Nat) (wpos' : Nat) : Prop :=
  (ok' → ok ∧ out' = out ++ bytes.map UInt8.toNat) ∧
    (ok → wpos + bytes.length ≤ wend → ok' ∧ wpos' = wpos + bytes.length)

theorem Appends.trans {ok ok₁ ok₂ : Bool} {out out₁ out₂ : List Nat}
    {wpos wpos₁ wpos₂ wend : Nat} {b₁ b₂ : List UInt8}
    (h₁ : Appends ok out wpos wend b₁ ok₁ out₁ wpos₁)
    (h₂ : Appends ok₁ out₁ wpos₁ wend b₂ ok₂ out₂ wpos₂) :
    Appends ok out wpos wend (b₁ ++ b₂) ok₂ out₂ wpos₂ := by
  obtain ⟨e₁, r₁⟩ := h₁
  obtain ⟨e₂, r₂⟩ := h₂
  refine ⟨fun hok => ?_, fun hok hroom => ?_⟩
  · obtain ⟨hok₁, rfl⟩ := e₂ hok
    obtain ⟨hok, rfl⟩ := e₁ hok₁
    simp [hok]
  · simp only [List.length_append] at hroom
    obtain ⟨hok₁, rfl⟩ := r₁ hok (by omega)
    obtain ⟨hok₂, rfl⟩ := r₂ hok₁ (by omega)
    simp [hok₂]; omega

/-- What the compressor's loop keeps, with the literals not yet written from `anchor` and the
search at `pos`, and a writer whose flag is `ok`, which has written `out`, whose position is
`wpos` and whose end is `wend`. While the flag holds, what is written is `format` of sequences
that `Prefix` describes, and an output with the room of `compressBound` of the input keeps the
flag and has at most `anchor + anchor / 255` bytes written. This is proof-only evidence. -/
structure Progress (src : List UInt8) (room anchor pos : Nat) (ok : Bool) (out : List Nat)
    (wpos wend : Nat) : Prop where
  /-- the literals start at or before the search -/
  order : anchor ≤ pos
  /-- the search is inside the input -/
  inside : pos ≤ src.length
  /-- what is written is sequences that `Prefix` describes -/
  encoded : ok → ∃ body, out = (format body).map UInt8.toNat ∧ Prefix src anchor body
  /-- with room for the bound, the flag holds and at most the bound so far is written -/
  fits : compressBound src.length ≤ room → ok ∧ wpos ≤ anchor + anchor / 255
  /-- the writer's end is the room -/
  atEnd : wend = room

/-- Nothing is written before the search, through a writer whose end is the room. -/
theorem Progress.init {src : List UInt8} {room : Nat} {out : List Nat} {wpos wend : Nat}
    (hout : out = []) (hpos : wpos = 0) (hend : wend = room) :
    Progress src room 0 0 true out wpos wend :=
  ⟨Nat.le_refl _, Nat.zero_le _, fun _ => ⟨[], by simp [hout, format], prefix_nil src⟩,
    fun _ => ⟨rfl, by omega⟩, hend⟩

/-- A step of the search without a match. -/
theorem Progress.skip {src : List UInt8} {room anchor pos : Nat} {ok : Bool} {out : List Nat}
    {wpos wend : Nat} (h : Progress src room anchor pos ok out wpos wend)
    (hpos : pos + 1 ≤ src.length) : Progress src room anchor (pos + 1) ok out wpos wend :=
  ⟨by have := h.order; omega, hpos, h.encoded, h.fits, h.atEnd⟩

/-- The match the search finds at `pos`: four bytes from `cand` equal to the four at `pos` as
`quad`, and `length` bytes that agree in all, up to five bytes before the end of the input. -/
theorem Match.ofSearch {src : List UInt8} {pos cand length : Nat} (hcand : cand < pos)
    (hoff : pos - cand < 65536) (hquad : quad src cand = quad src pos)
    (hstart : pos + 12 ≤ src.length) (hlong : 4 ≤ length) (hlimit : length ≤ src.length - pos - 5)
    (hrest : ∀ j, 4 ≤ j → j < length → src[cand + j]? = src[pos + j]?) :
    Match src pos cand length :=
  ⟨hcand, hoff, hlong, hstart, by omega, agree_of_quad hquad hcand (by omega) hrest⟩

theorem format_append_one (body : List Seq) (s : Seq) :
    format (body ++ [s]) = format body ++ seqBytes s := by
  simp [format]

/-- A sequence with the match `m`, written as its literals' half then its match's half by a
writer whose end stays, extends what the loop keeps. -/
theorem Progress.extend {src : List UInt8} {room anchor pos cand length : Nat} {ok ok' : Bool}
    {out out' : List Nat} {wpos wpos' wend wend' : Nat}
    (h : Progress src room anchor pos ok out wpos wend) (m : Match src pos cand length)
    (w : Appends ok out wpos wend (literalBytes ((src.drop anchor).take (pos - anchor))
      (min (length - 4) 15) ++ matchBytes (pos - cand) length) ok' out' wpos')
    (hend : wend' = wend) :
    Progress src room (pos + length) (pos + length) ok' out' wpos' wend' := by
  have := m.endsEarly; have := m.long; have := h.order
  have hseq : seqBytes (m.seq anchor) = literalBytes ((src.drop anchor).take (pos - anchor))
      (min (length - 4) 15) ++ matchBytes (pos - cand) length := by
    simp [seqBytes, Match.seq, show length ≠ 0 by omega]
  obtain ⟨wa, wr⟩ := w
  refine ⟨Nat.le_refl _, by omega, fun hok => ?_, fun hroom => ?_, by rw [hend, h.atEnd]⟩
  · obtain ⟨hok, rfl⟩ := wa hok
    obtain ⟨body, rfl, hpre⟩ := h.encoded hok
    exact ⟨body ++ [m.seq anchor], by simp [format_append_one, hseq],
      hpre.extend h.order m⟩
  · obtain ⟨hok, hat⟩ := h.fits hroom
    have hlits : ((src.drop anchor).take (pos - anchor)).length = pos - anchor := by
      simp; omega
    have hsize := size_extend ((src.drop anchor).take (pos - anchor)) (pos - cand) hat m.long
    simp only [hlits, show anchor + (pos - anchor) + length = pos + length by omega] at hsize
    simp only [List.length_append, compressBound] at wr hsize hroom
    obtain ⟨hok', rfl⟩ := wr hok (by rw [← h.atEnd] at hroom; omega)
    exact ⟨hok', by omega⟩

/-- The rest of the input as the last literals completes a well-formed block that decodes to the
input, which fits in `compressBound` of the input. -/
theorem Progress.close {src : List UInt8} {room anchor pos : Nat} {ok ok' : Bool}
    {out out' : List Nat} {wpos wpos' wend : Nat}
    {lits : List UInt8} (h : Progress src room anchor pos ok out wpos wend)
    (w : Appends ok out wpos wend (literalBytes lits 0) ok' out' wpos')
    (hlits : lits = src.drop anchor) :
    (ok' → ∀ block, out' = block.map UInt8.toNat → Encodes src block) ∧
      (compressBound src.length ≤ room → ok') := by
  subst hlits
  obtain ⟨wa, wr⟩ := w
  refine ⟨fun hok block hblock => ?_, fun hroom => ?_⟩
  · obtain ⟨hok, rfl⟩ := wa hok
    obtain ⟨body, rfl, hpre⟩ := h.encoded hok
    obtain ⟨wf, hdecode⟩ := hpre.close
    refine ⟨_, ?_, wf, hdecode⟩
    have hout : (format body).map UInt8.toNat ++ (literalBytes (src.drop anchor) 0).map UInt8.toNat =
        (format (body ++ [⟨src.drop anchor, 0, 0⟩])).map UInt8.toNat := by
      simp [format_append_one, seqBytes]
    rw [← map_toUInt8_toNat block, ← hblock, hout, map_toUInt8_toNat]
    exact parse_format wf
  · obtain ⟨hok, hat⟩ := h.fits hroom
    have := size_close src hat (by have := h.inside; have := h.order; omega)
    exact (wr hok (by rw [h.atEnd]; omega)).1

end Millipede.Examples.Lz4.Enc
