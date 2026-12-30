module

public import Millipede.Examples.Lz4.Lz4Spec

/-!
# Facts of the LZ4 block format's specification

The proofs of the decoder and of the encoder read the specification of `Lz4Spec` through the facts
here. The first say how long a match's copy and an expansion are and what an extension of a length
reads, and `parseFrom_eq` says that the parse of a block does not depend on its fuel once it has
as many steps as the block has bytes.

The rest are about writing a block. `parse_seqBytes` says that the parse of a sequence with a
match followed by more bytes is that sequence followed by the parse of the rest, and
`parse_format` follows from it by induction: a well-formed run of sequences, written by `format`,
parses back to itself. `decompress_of_encodes` says that a block that encodes some data
decompresses to it.
-/

@[expose] public section

namespace Millipede.Examples.Lz4.Spec

/-! ## Copies, expansions and lengths -/

theorem length_copyMatch (offset : Nat) (out : List UInt8) (count : Nat) :
    (copyMatch offset out count).length = out.length + count := by
  induction count generalizing out <;> simp_all [copyMatch]
  omega

theorem copyMatch_add (offset : Nat) (out : List UInt8) (a b : Nat) :
    copyMatch offset out (a + b) = copyMatch offset (copyMatch offset out a) b := by
  induction a generalizing out with
  | zero => simp [copyMatch]
  | succ a ih =>
    rw [Nat.add_right_comm]
    exact ih _

theorem copyMatch_one (offset : Nat) (out : List UInt8) :
    copyMatch offset out 1 = out ++ [out.getD (out.length - offset) 0] :=
  rfl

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
    · rw [ih, ih 255, Option.map_map]
      congr 1
      funext t
      simp only [Function.comp, Nat.add_assoc]
    · simp

/-- An extension reads at least one byte and gives at least what it started from. -/
theorem extend_some {acc : Nat} {bytes : List UInt8} {t : Taken} (h : extend acc bytes = some t) :
    acc ≤ t.value ∧ t.rest.length < bytes.length := by
  induction bytes generalizing acc with
  | nil => simp [extend] at h
  | cons b rest ih =>
    simp only [extend] at h
    split at h
    · have := ih h
      simp
      omega
    · cases h
      simp

theorem lengthOf_some {nibble base : Nat} {bytes : List UInt8} {t : Taken}
    (h : lengthOf nibble base bytes = some t) :
    base + nibble ≤ t.value ∧ t.rest.length ≤ bytes.length := by
  unfold lengthOf at h
  split at h
  · have := extend_some h
    omega
  · cases h
    simp

/-- The parse of a block does not depend on its number of steps, when there are as many as the
block has bytes. -/
theorem parseFrom_eq (f : Nat) (bytes : List UInt8) (h : bytes.length ≤ f) :
    parseFrom f bytes = parse bytes := by
  unfold parse
  suffices ∀ f g bytes, bytes.length ≤ f → bytes.length ≤ g → parseFrom f bytes = parseFrom g bytes
    from this _ _ _ h (Nat.le_refl _)
  intro f
  induction f with
  | zero =>
    intro g bytes hf _
    cases bytes <;> cases g <;> simp_all [parseFrom]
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
          split
          · rfl
          split
          · rfl
          · rfl
          · rename_i lo hi rest hdrop
            have hrest : rest.length + 2 ≤ lit.rest.length := by
              have := congrArg List.length hdrop
              simp at this
              omega
            cases hm : lengthOf (token.toNat % 16) 4 rest with
            | none => rfl
            | some len =>
              have := lengthOf_some hm
              simp only [Option.bind_some]
              have hlen1 : len.rest.length ≤ f := by
                simp at hf
                omega
              have hlen2 : len.rest.length ≤ g := by
                simp at hg
                omega
              rw [ih g len.rest hlen1 hlen2]

/-! ## Writing a block -/

theorem toNat_toUInt8 {r : Nat} (h : r < 256) : r.toUInt8.toNat = r := by
  simp [Nat.toUInt8, Nat.mod_eq_of_lt h]

theorem extend_extBytes (acc rest : Nat) (more : List UInt8) :
    extend acc (extBytes rest ++ more) = some ⟨acc + rest, more⟩ := by
  have hr : (rest % 255).toUInt8.toNat = rest % 255 := toNat_toUInt8 (by omega)
  have hne : (rest % 255).toUInt8 ≠ 255 := fun h => by
    have := congrArg UInt8.toNat h
    simp only [hr] at this
    simp at this
    omega
  suffices
    ∀ q acc,
      extend acc (List.replicate q 255 ++ (rest % 255).toUInt8 :: more) =
        some ⟨acc + 255 * q + rest % 255, more⟩
    by
    simp only [extBytes, List.append_assoc, List.singleton_append, this]
    congr 2
    omega
  intro q
  induction q with
  | zero =>
    intro acc
    simp [extend, hne, hr]
  | succ q ih =>
    intro acc
    simp only [List.replicate_succ, List.cons_append, extend, ↓reduceIte, ih]
    congr 2
    omega

/-- A length written as its nibble and its extension reads back as itself, from any base. -/
theorem lengthOf_lengthExt (base len : Nat) (more : List UInt8) :
    lengthOf (min len 15) base (lengthExt len ++ more) = some ⟨base + len, more⟩ := by
  unfold lengthOf lengthExt
  split
  · rw [ite_eq_left (by omega), extend_extBytes]
    congr 2
    omega
  · rw [ite_eq_right (by omega)]
    simp
    omega

/-- The parse of a sequence with a match, followed by more bytes, is that sequence followed by the
parse of the rest. -/
theorem parse_seqBytes {s : Seq} (more : List UInt8) (hlen : 4 ≤ s.length)
    (hoff : s.offset < 65536) : parse (seqBytes s ++ more) = (parse more).map (s :: ·) := by
  -- the token's nibbles give the two lengths, and the two bytes after the literals the offset
  have hnib : min (s.length - 4) 15 < 16 := by omega
  have htok :
    (min s.lits.length 15 * 16 + min (s.length - 4) 15).toUInt8.toNat =
      min s.lits.length 15 * 16 + min (s.length - 4) 15 :=
    toNat_toUInt8 (by omega)
  have hlo : (s.offset % 256).toUInt8.toNat = s.offset % 256 := toNat_toUInt8 (by omega)
  have hhi : (s.offset / 256 % 256).toUInt8.toNat = s.offset / 256 % 256 := toNat_toUInt8 (by omega)
  have hlit := lengthOf_lengthExt 0 s.lits.length (s.lits ++ (matchBytes s.offset s.length ++ more))
  have hmatch := lengthOf_lengthExt 4 (s.length - 4) more
  simp only [Nat.zero_add] at hlit
  rw [show 4 + (s.length - 4) = s.length by omega] at hmatch
  simp only [seqBytes, ite_eq_right (show ¬s.length = 0 by omega), literalBytes, List.cons_append,
    List.append_assoc, parse, List.length_cons, parseFrom, htok,
    show (min s.lits.length 15 * 16 + min (s.length - 4) 15) / 16 = min s.lits.length 15 by omega,
    show (min s.lits.length 15 * 16 + min (s.length - 4) 15) % 16 = min (s.length - 4) 15 by omega,
    hlit, Option.bind_some, List.length_append, List.drop_left, List.take_left]
  simp only [matchBytes, List.cons_append, List.length_cons, hmatch]
  have hmore :
    more.length ≤
      (lengthExt s.lits.length).length +
        (s.lits.length + ((lengthExt (s.length - 4)).length + 1 + 1 + more.length)) := by
    omega
  rw [hlo, hhi, show s.offset % 256 + 256 * (s.offset / 256 % 256) = s.offset by omega,
    ite_eq_right (by omega), Option.bind_some, parseFrom_eq _ _ hmore,
    parseFrom_eq _ _ (Nat.le_refl _)]

/-- The last sequence, of literals only, parses to itself and ends the block. -/
theorem parse_last (lits : List UInt8) : parse (seqBytes ⟨lits, 0, 0⟩) = some [⟨lits, 0, 0⟩] := by
  have hlit := lengthOf_lengthExt 0 lits.length lits
  have htok : (min lits.length 15 * 16 + 0).toUInt8.toNat = min lits.length 15 * 16 :=
    toNat_toUInt8 (by omega)
  simp only [Nat.zero_add] at hlit
  simp only [seqBytes, ↓reduceIte, literalBytes, parse, List.length_cons, parseFrom, htok,
    show min lits.length 15 * 16 / 16 = min lits.length 15 by omega, hlit, Option.bind_some,
    Nat.lt_irrefl, ↓reduceIte, List.drop_length, List.take_length]

/-- Sequences with matches, written by `format` and followed by more bytes, parse to themselves
followed by the parse of the rest. -/
theorem parse_format_append (body : List Seq) (h : ∀ s ∈ body, 4 ≤ s.length ∧ s.offset < 65536)
    (more : List UInt8) : parse (format body ++ more) = (parse more).map (body ++ ·) := by
  induction body with
  | nil => simp [format]
  | cons s body ih =>
    have hs := h s (by simp)
    simp only [format, List.flatMap_cons, List.append_assoc] at *
    rw [parse_seqBytes _ hs.1 hs.2, ih (fun t ht => h t (by simp [ht])), Option.map_map]
    rfl

/-- A well-formed run of sequences, written by `format`, parses back to itself. -/
theorem parse_format {seqs : List Seq} (wf : WellFormed seqs) :
    parse (format seqs) = some seqs := by
  obtain ⟨body, lits, rfl⟩ := wf.endsWithLiterals
  have hbody : ∀ s ∈ body, 4 ≤ s.length ∧ s.offset < 65536 := by
    intro s hs
    have := wf.matchesOk s (by simpa using hs)
    omega
  have := parse_format_append body hbody (seqBytes ⟨lits, 0, 0⟩)
  simp only [format, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at *
  rw [this, parse_last]
  rfl

/-- A block that encodes `data` decompresses to it, into any output with room for it. -/
theorem decompress_of_encodes {data block : List UInt8} (h : Encodes data block) {cap : Nat}
    (hcap : data.length ≤ cap) : decompress block cap = some data := by
  obtain ⟨seqs, hparse, hwf⟩ := h
  simp [decompress, hparse, hwf.1.reachesBack, hwf.2, hcap]

end Millipede.Examples.Lz4.Spec
