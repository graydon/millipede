module

public import Millipede.Format.Leaves

@[expose] public section

/-!
# Format descriptions: nested messages

A nested message `sized k e max f` is a length of `k` bytes, at most `max`, and then that many
bytes, which hold exactly one value of `f`. Its code is generated around the code of `f`, in the
calling convention of `Millipede/Format/Code.lean`:

- `parseLen` reads the length, whose width, byte order and bound `max` it takes as one `LenFmt`
  record, and checks that it is within `max` and within the input. Its contract `LenParsed` gives
  the position after the length and the position `fin` where the nested bytes end.
- The parser of `f` then reads from the sub-slice of the input that ends at `fin`, and the nested
  message parses when that parser accepts and stops exactly at `fin`. The validator works the same
  way with the validator of `f`.
- The writer writes zeros for the length, the value of `f` after them, and then `writeLen` writes
  the length of what `f` wrote over the zeros.

The lemmas of this file compose these contracts into the contract of the nested message, and the
walks of `mp format` apply them.
-/

namespace Millipede.Format

open Millipede Std.WP

set_option experimental.vcgen true

/-- What a reader of a nested message's length at `pos` returned: when the bytes from `pos` begin
with a length `n` of `k` bytes, at most `m`, that leaves at least `n` bytes, `ok` is true, `p1` is
the position after the length and `fin` is `n` bytes further; otherwise `ok` is false. -/
def LenParsed (k : Nat) (e : Endian) (m : Nat) (B : List UInt8) (pos : UInt64) (ok : Bool)
    (p1 fin : UInt64) : Prop :=
  match readUint k e (B.drop pos.toNat) with
  | none => ok = false
  | some (n, r) =>
    if n ≤ m ∧ n ≤ r.length then
      ok = true ∧ p1.toNat = pos.toNat + k ∧ fin.toNat = pos.toNat + k + n
    else ok = false

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
/-- Read the length of a nested message at `pos`, in the length prefix that `lf` describes
(`k ≤ 8` bytes, at most `max`), and the position where the nested bytes end. -/
mp def parseLen (s : &[UInt8; N]) (pos : &mut UInt64) (lf : &LenFmt) (fin : &mut UInt64)
    requires pos.toNat ≤ s.len.toNat ∧ lf.k.toNat ≤ 8
    ensures LenParsed lf.k.toNat (endian lf.big) lf.max.toNat (Slots.bytes s s.len.toNat) pos result
      pos' fin' ∧ (result = true → pos'.toNat ≤ fin'.toNat ∧ fin'.toNat ≤ s.len.toNat) : Bool := do
  let p := pos
  if s.len.toUInt64 -% p < lf.k then return false
  let n := getU (&s) p lf.k lf.big
  if n > lf.max then return false
  let q := p +% lf.k
  if s.len.toUInt64 -% q < n then return false
  pos := q
  fin := q +% n
  true

set_option mp.autoSpec false in
set_option mp.warnContractSub false in
/-- Write over the `k ≤ 8` bytes at `start` the length of the nested bytes from `start + k` to
`fin`. -/
mp def writeLen (d : &mut [UInt8; N]) (start : UInt64) (k : UInt64) (big : Bool) (fin : UInt64)
    requires start.toNat + k.toNat ≤ d.len.toNat ∧ k.toNat ≤ 8
    ensures Writes d d' start.toNat
      (encUint k.toNat (endian big) (fin.toNat - start.toNat - k.toNat)) : Unit := do
  let n := if fin ≤ start +% k then 0 else fin -% (start +% k)
  let _ := putU (&mut d) start k big n
end

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN
mp prove parseLen.spec := by
  intro s sl pos lf fin
  obtain ⟨k, big, max⟩ := lf
  vcgen [parseLen]
  all_goals obtain ⟨⟨hp, hk⟩, hsl, hf⟩ := ‹(_ ∧ _) ∧ _›
  all_goals try dsimp only at *
  all_goals simp only [UInt64.lt_iff_toNat_lt,
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)] at *
  case vc1 hk' =>
    refine ⟨?_, by simp⟩
    simp only [LenParsed, readUint_drop_none
      (show pos.toNat ≤ (Slots.bytes s sl.toNat).length by simp; omega)
      (show (Slots.bytes s sl.toNat).length < pos.toNat + k.toNat by simp; omega)]
  case vc2 hk' => exact ⟨⟨by omega, hk⟩, hsl, hf⟩
  case vc3 n _ hn hk' hmax =>
    have hrd := readUint_drop_some (e := endian big)
      (show pos.toNat + k.toNat ≤ (Slots.bytes s sl.toNat).length by simp; omega)
    refine ⟨?_, by simp⟩
    simp only [LenParsed, hrd, ← hn]
    rw [ite_eq_right (by omega)]
    trivial
  case vc4 n _ hn hk' _ hroom =>
    have hpk : (pos + k).toNat = pos.toNat + k.toNat := toNat_add_of_le (c := sl) (by omega)
    have hrd := readUint_drop_some (e := endian big)
      (show pos.toNat + k.toNat ≤ (Slots.bytes s sl.toNat).length by simp; omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), hpk] at hroom
    refine ⟨?_, by simp⟩
    simp only [LenParsed, hrd, ← hn]
    rw [ite_eq_right (by simp; omega)]
    trivial
  case vc5 n _ hn hk' hmax hroom =>
    have hpk : (pos + k).toNat = pos.toNat + k.toNat := toNat_add_of_le (c := sl) (by omega)
    have hrd := readUint_drop_some (e := endian big)
      (show pos.toNat + k.toNat ≤ (Slots.bytes s sl.toNat).length by simp; omega)
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), hpk] at hroom
    have hq : (pos + k + n).toNat = pos.toNat + k.toNat + n.toNat := by
      rw [toNat_add_of_le (a := pos + k) (b := n) (c := sl) (by rw [hpk]; omega), hpk]
    refine ⟨?_, fun _ => by rw [hq, hpk]; omega⟩
    simp only [LenParsed, hrd, ← hn]
    rw [ite_eq_left (by simp; omega)]
    exact ⟨trivial, hpk, hq⟩
mp prove writeLen.spec := by
  intro d dl start k big fin
  vcgen [writeLen]
  all_goals obtain ⟨⟨hp, _hk⟩, _hsl, _hfl⟩ := ‹(_ ∧ _) ∧ _›
  all_goals have hsk : (start + k).toNat = start.toNat + k.toNat := toNat_add_of_le (c := dl) hp
  case vc1 hle _ _ _ hw =>
    rw [UInt64.le_iff_toNat_le, hsk] at hle
    rwa [show fin.toNat - start.toNat - k.toNat = (0 : UInt64).toNat by simp; omega]
  case vc2 hlt _ _ _ hw =>
    rw [UInt64.le_iff_toNat_le, hsk] at hlt
    rwa [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hsk]; omega), hsk,
      ← Nat.sub_sub] at hw
end

/-! ## Composition -/

namespace LenParsed

variable {k : Nat} {e : Endian} {m : Nat} {B : List UInt8} {p p1 fin : UInt64}

/-- A length that was read leaves its nested bytes within the input, after the length. -/
theorem le (h : LenParsed k e m B p true p1 fin) (hp : p.toNat ≤ B.length) :
    p1.toNat ≤ fin.toNat ∧ fin.toNat ≤ B.length := by
  unfold LenParsed at h
  split at h
  · cases h
  rename_i n r hr
  split at h
  · rename_i hn
    obtain ⟨-, h1, h2⟩ := h
    obtain ⟨-, he⟩ := readUint_some hr
    have hl := congrArg List.length he
    simp only [List.length_drop, List.length_append, encUint_length] at hl
    omega
  · cases h

/-- After a length that was read, the model parses the nested message as `f` in the nested
bytes, which it must consume entirely. -/
theorem parseT_eq (h : LenParsed k e m B p true p1 fin) (f : Fmt) (t : Nat) :
    (Fmt.sized k e m f).parseT t (B.drop p.toNat) =
      match f.parseT 0 ((B.take fin.toNat).drop p1.toNat) with
      | some (v, []) => some (v, B.drop fin.toNat)
      | _ => none := by
  unfold LenParsed at h
  split at h
  · cases h
  rename_i n r hr
  split at h
  · rename_i hn
    obtain ⟨-, h1, h2⟩ := h
    obtain ⟨-, he⟩ := readUint_some hr
    have hr' : r = B.drop (p.toNat + k) := by
      have := congrArg (List.drop k) he
      simpa [List.drop_drop, Nat.add_comm] using this.symm
    subst hr'
    simp only [Fmt.parseT, hr, hn, and_self, ite_true]
    rw [h1, h2, List.drop_take]
    simp only [Nat.add_sub_cancel_left, List.drop_drop]
    rfl
  · cases h

/-- A length that was not read stops the nested message. -/
theorem parseT_none (h : LenParsed k e m B p false p1 fin) (f : Fmt) (t : Nat) :
    (Fmt.sized k e m f).parseT t (B.drop p.toNat) = none := by
  unfold LenParsed at h
  simp only [Fmt.parseT]
  split at h
  · rename_i hr; rw [hr]
  · rename_i n r hr
    rw [hr]
    split at h
    · simp at h
    · rename_i hn; simp only [hn, ite_false]

end LenParsed

/-- The bytes that the parser of a nested value reads: the input up to the end of the nested
bytes. -/
abbrev NestedBytes (B B' : List UInt8) (fin : UInt64) : Prop := B' = B.take fin.toNat

/-- The bytes of the sub-slice `s[0..fin]` are the bytes of `s` up to `fin`. -/
theorem NestedBytes.sview {N : Nat} {s : Slots UInt8 N} {len lo n n' : Nat} {fin : UInt64}
    (h0 : lo = 0) (hn : n' = fin.toNat) (hn' : n' ≤ n) (hle : n' ≤ len) :
    NestedBytes (Slots.bytes s len) (Slots.bytes (sview s lo n) n') fin := by
  subst h0 hn
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [Slots.bytes_length] at h1
  rw [Slots.bytes_getElem, List.getElem_take, Slots.bytes_getElem, sview_cell]
  by_cases hi : i < N
  · simp [show i < n by omega, hi]
  · have : s.cell i = none := by simp [Slots.cell, vget, hi]
    simp [hi, this]

/-- A nested message stops when its length does not parse. -/
theorem Parsed.sized_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B : List UInt8}
    {p p1 fin p' : UInt64} {v : Val} {t : Nat} (hl : LenParsed k e m B p false p1 fin) :
    ParsedT (.sized k e m f) t B p false p' v :=
  ParsedT.of_none (hl.parseT_none f t)

/-- A nested message stops when its value does not parse. -/
theorem Parsed.sized_inner_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 p' : UInt64} {vi v : Val} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Parsed f B' p1 false p2 vi) :
    ParsedT (.sized k e m f) t B p false p' v := by
  apply ParsedT.of_none
  rw [hl.parseT_eq f t, ← hB, ParsedT.none_of_false hi]

/-- A nested message stops when its value ends before the nested bytes do. -/
theorem Parsed.sized_early {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 p' : UInt64} {vi v : Val} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Parsed f B' p1 true p2 vi) (hne : ¬ p2.toNat = fin.toNat)
    (hp : p.toNat ≤ B.length) : ParsedT (.sized k e m f) t B p false p' v := by
  obtain ⟨h1, h2⟩ := hl.le hp
  have hlen : B'.length = fin.toNat := by rw [hB]; simp; omega
  obtain ⟨hp, -, hp2⟩ := hi.ok_eq (by omega)
  apply ParsedT.of_none
  rw [hl.parseT_eq f t, ← hB, hp]
  have : B'.drop p2.toNat ≠ [] := by simp; omega
  revert this
  cases B'.drop p2.toNat <;> simp

/-- A nested message parses as its value when that value ends where the nested bytes end. -/
theorem Parsed.sized_cont {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 : UInt64} {v : Val} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Parsed f B' p1 true p2 v) (heq : p2.toNat = fin.toNat)
    (hp : p.toNat ≤ B.length) : ParsedT (.sized k e m f) t B p true p2 v := by
  obtain ⟨h1, h2⟩ := hl.le hp
  have hlen : B'.length = fin.toNat := by rw [hB]; simp; omega
  obtain ⟨hp, -, -⟩ := hi.ok_eq (by omega)
  have hnil : B'.drop p2.toNat = [] := by simp; omega
  apply ParsedT.of_some _ (by omega)
  rw [hl.parseT_eq f t, ← hB, hp, hnil, heq]

theorem Checked.sized_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B : List UInt8}
    {p p1 fin p' : UInt64} {t : Nat} (hl : LenParsed k e m B p false p1 fin) :
    CheckedT (.sized k e m f) t B p false p' :=
  CheckedT.of_parsed (Parsed.sized_stop (v := .unit) hl)

theorem Checked.sized_inner_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 p' : UInt64} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Checked f B' p1 false p2) :
    CheckedT (.sized k e m f) t B p false p' := by
  obtain ⟨vi, hi⟩ := CheckedT.iff_parsed.mp hi
  exact CheckedT.of_parsed (Parsed.sized_inner_stop (v := .unit) hl hB hi)

theorem Checked.sized_early {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 p' : UInt64} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Checked f B' p1 true p2) (hne : ¬ p2.toNat = fin.toNat)
    (hp : p.toNat ≤ B.length) : CheckedT (.sized k e m f) t B p false p' := by
  obtain ⟨vi, hi⟩ := CheckedT.iff_parsed.mp hi
  exact CheckedT.of_parsed (Parsed.sized_early (v := .unit) hl hB hi hne hp)

theorem Checked.sized_cont {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B B' : List UInt8}
    {p p1 fin p2 : UInt64} {t : Nat} (hl : LenParsed k e m B p true p1 fin)
    (hB : NestedBytes B B' fin) (hi : Checked f B' p1 true p2) (heq : p2.toNat = fin.toNat)
    (hp : p.toNat ≤ B.length) : CheckedT (.sized k e m f) t B p true p2 := by
  obtain ⟨vi, hi⟩ := CheckedT.iff_parsed.mp hi
  exact CheckedT.of_parsed (Parsed.sized_cont hl hB hi heq hp)

/-- A nested message writes zeros for its length, its value after them, and then the length of
the value over the zeros. -/
theorem Written.sized {N : Nat} {k : Nat} {e : Endian} {m : Nat} {f : Fmt}
    {d d0 d1 d2 : Slots UInt8 N} {p p1 p2 : UInt64} {v : Val} {t : Nat}
    (h0 : Written (.skip k) d d0 p p1 .unit) (hb : Written f d0 d1 p1 p2 v)
    (hl : Writes d1 d2 p.toNat (encUint k e (p2.toNat - p.toNat - k))) :
    WrittenT (.sized k e m f) t d d2 p p2 v := by
  obtain ⟨hp1, w0⟩ := h0
  obtain ⟨hp2, w1⟩ := hb
  simp only [Fmt.writeT, List.length_replicate] at hp1 w0
  have hw : p2.toNat - p.toNat - k = (f.writeT 0 v).length := by omega
  rw [hw] at hl
  refine ⟨by simp [Fmt.writeT]; omega, fun j hj => ?_⟩
  rw [hl j hj, w1 j hj, w0 j hj]
  simp only [Fmt.writeT, List.length_append, encUint_length, List.length_replicate]
  rw [hp1]
  by_cases a : p.toNat ≤ j ∧ j < p.toNat + k
  · rw [ite_eq_left a, ite_eq_left (by omega), List.getElem?_append_left (by simp; omega)]
  · rw [ite_eq_right a]
    by_cases b : p.toNat + k ≤ j ∧ j < p.toNat + k + (f.writeT 0 v).length
    · rw [ite_eq_left b, ite_eq_left (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [encUint_length]
      congr 1; omega
    · rw [ite_eq_right b, ite_eq_right (by omega), ite_eq_right (by omega)]

end Millipede.Format
