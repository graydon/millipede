module

public import Millipede.Format.Code

@[expose] public section

/-!
# Format descriptions: the leaves `bytes`, `skip` and `const`

The Millipede code of the leaves that the key-value messages do not use, in the calling convention
of `Millipede/Format/Code.lean`.

- `parseBytes`, `writeBytes` and `checkBytes` read, write and check `bytes n` held in the first `n`
  elements of an array.
- `skipBytes` reads `skip n`, which it checks too, and `writeZeros` writes `skip K` as zeros.
- `parseConstArr` reads and checks `const l`, and `writeConstArr` writes it, for a constant whose
  bytes are the elements of an array `c` of any length `K`: `l = c.toList`.

The leaves of a length `K` take it as a size variable, so a loop over the bytes of a constant or a
run of zeros runs `K` times.
-/

namespace Millipede.Format

open Millipede Std.WP

set_option experimental.vcgen true

section
variable (N M : Nat) (hN : N < 2 ^ 32) (hM : M < 2 ^ 32)
include hN hM

set_option mp.autoSpec false in
/-- Parse `n ≤ M` bytes at `pos` into the first `n` elements of `out`. -/
mp def parseBytes (s : &[UInt8; N]) (pos : &mut UInt64) (n : UInt64) (out : &mut Arr UInt8 M)
    requires pos.toNat ≤ s.len.toNat ∧ n.toNat ≤ M
    ensures Parsed (.bytes n.toNat) (Slots.bytes s s.len.toNat) pos result pos'
      (.bytes (out'.toList.take n.toNat)) ∧ (result = true → pos'.toNat ≤ s.len.toNat) : Bool := do
  let p := pos
  if s.len.toUInt64 -% p < n then return false
  let _ := getBytes (&s) p n (&mut out)
  pos := p +% n
  true

set_option mp.autoSpec false in
/-- Write the first `n ≤ M` elements of `src` at `pos`. -/
mp def writeBytes (d : &mut [UInt8; N]) (pos : &mut UInt64) (n : UInt64) (src : &Arr UInt8 M)
    requires pos.toNat + n.toNat ≤ d.len.toNat ∧ n.toNat ≤ M
    ensures pos'.toNat = pos.toNat + n.toNat ∧
      Written (.bytes n.toNat) d d' pos pos' (.bytes (src.toList.take n.toNat)) : Unit := do
  let p := pos
  let _ := putBytes (&mut d) p (&src) n
  pos := p +% n
end

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN

set_option mp.autoSpec false in
/-- Check that `n` bytes are at `pos`, and move past them. -/
mp def checkBytes (s : &[UInt8; N]) (pos : &mut UInt64) (n : UInt64)
    requires pos.toNat ≤ s.len.toNat
    ensures Checked (.bytes n.toNat) (Slots.bytes s s.len.toNat) pos result pos' ∧
      (result = true → pos'.toNat ≤ s.len.toNat) : Bool := do
  let p := pos
  if s.len.toUInt64 -% p < n then return false
  pos := p +% n
  true

set_option mp.autoSpec false in
/-- Read `n` ignored bytes at `pos`. -/
mp def skipBytes (s : &[UInt8; N]) (pos : &mut UInt64) (n : UInt64)
    requires pos.toNat ≤ s.len.toNat
    ensures Parsed (.skip n.toNat) (Slots.bytes s s.len.toNat) pos result pos' .unit ∧
      (result = true → pos'.toNat ≤ s.len.toNat) : Bool := do
  let p := pos
  if s.len.toUInt64 -% p < n then return false
  pos := p +% n
  true

end

section
variable (N M : Nat) (hN : N < 2 ^ 32) (hM : M < 2 ^ 32)
include hN hM
mp prove parseBytes.spec := by
  intro s sl pos n out
  vcgen [parseBytes]
  all_goals obtain ⟨⟨hp, hn⟩, hsl, hf⟩ := ‹(_ ∧ _) ∧ _›
  all_goals try dsimp only at *
  all_goals simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)] at *
  case vc1 hk' =>
    refine ⟨?_, by simp⟩
    apply ParsedT.of_none
    simp only [Fmt.parseT, List.length_drop, Slots.bytes_length]
    rw [ite_eq_right (by omega)]
  case vc2 hk' => exact ⟨⟨by omega, hn⟩, hsl, hf⟩
  case vc3 _ o _ hv hk' =>
    have hpk : (pos + n).toNat = pos.toNat + n.toNat := toNat_add_of_le (c := sl) (by omega)
    refine ⟨ParsedT.of_some ?_ (by simp; omega), fun _ => by rw [hpk]; omega⟩
    simp only [Fmt.parseT, List.length_drop, Slots.bytes_length]
    rw [ite_eq_left (by omega), take_toList_eq (len := sl.toNat) hv hn (by omega), hpk, List.drop_drop,
      Nat.add_comm]
mp prove writeBytes.spec := by
  intro d dl pos n src
  vcgen [writeBytes]
  all_goals obtain ⟨⟨hp, _hn⟩, _hsl, _hf⟩ := ‹(_ ∧ _) ∧ _›
  all_goals try dsimp only at *
  case vc1 _ st _ hw =>
    have hpk : (pos + n).toNat = pos.toNat + n.toNat := toNat_add_of_le (c := dl) (by omega)
    have hl : (src.toList.take n.toNat).length = n.toNat := by simp; omega
    exact ⟨hpk, by simp [Fmt.writeT, hpk, hl], by simpa [Fmt.writeT] using hw⟩
end

section
variable (N : Nat) (hN : N < 2 ^ 32)
include hN
mp prove checkBytes.spec := by
  intro s sl pos n
  vcgen [checkBytes]
  all_goals obtain ⟨hp, -, -⟩ := ‹_ ∧ _›
  all_goals simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)] at *
  case vc1 hk' =>
    refine ⟨?_, by simp⟩
    simp only [CheckedT, Fmt.checkT, List.length_drop, Slots.bytes_length,
      show ¬ (n.toNat ≤ sl.toNat - pos.toNat) by omega, ite_false]
  case vc2 hk' =>
    have hpk : (pos + n).toNat = pos.toNat + n.toNat := toNat_add_of_le (c := sl) (by omega)
    refine ⟨?_, fun _ => by rw [hpk]; omega⟩
    simp only [CheckedT, Fmt.checkT, List.length_drop, Slots.bytes_length,
      show n.toNat ≤ sl.toNat - pos.toNat by omega, ite_true, hpk]
    simp; omega
mp prove skipBytes.spec := by
  intro s sl pos n
  vcgen [skipBytes]
  all_goals obtain ⟨hp, -, -⟩ := ‹_ ∧ _›
  all_goals simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)] at *
  case vc1 hk' =>
    refine ⟨?_, by simp⟩
    apply ParsedT.of_none
    simp only [Fmt.parseT, List.length_drop, Slots.bytes_length]
    rw [ite_eq_right (by omega)]
  case vc2 hk' =>
    have hpk : (pos + n).toNat = pos.toNat + n.toNat := toNat_add_of_le (c := sl) (by omega)
    refine ⟨ParsedT.of_some ?_ (by simp; omega), fun _ => by rw [hpk]; omega⟩
    simp only [Fmt.parseT, List.length_drop, Slots.bytes_length]
    rw [ite_eq_left (by omega), hpk, List.drop_drop, Nat.add_comm]
end

/-! ## Constants and runs of zeros of any length -/

section
variable (N K : Nat) (hN : N < 2 ^ 32) (hK : K < 2 ^ 32)
include hN hK

set_option mp.autoSpec false in
/-- Read the constant whose bytes are the `K` elements of `c` at `pos`. -/
mp def parseConstArr (s : &[UInt8; N]) (pos : &mut UInt64) (c : &Arr UInt8 K)
    requires pos.toNat ≤ s.len.toNat
    ensures Parsed (.const c.toList) (Slots.bytes s s.len.toNat) pos result pos' .unit ∧
      (result = true → pos'.toNat ≤ s.len.toNat) : Bool := do
  let p := pos
  if s.len.toUInt64 -% p < K then return false
  for i in (0 : UInt64)...<K do
    if s[(p +% i).toUsize] != c[i.toUsize] then return false
  pos := p +% K
  true

set_option mp.autoSpec false in
/-- Write `K` ignored bytes, as zeros, at `pos`. -/
mp def writeZeros (d : &mut [UInt8; N]) (pos : &mut UInt64)
    requires pos.toNat + K ≤ d.len.toNat
    ensures pos'.toNat = pos.toNat + K ∧ Written (.skip K) d d' pos pos' .unit : Unit := do
  let p := pos
  for i in (0 : UInt64)...<K do
    d[(p +% i).toUsize] := 0
  pos := p +% K

set_option mp.autoSpec false in
/-- Write the constant whose bytes are the `K` elements of `c` at `pos`. -/
mp def writeConstArr (d : &mut [UInt8; N]) (pos : &mut UInt64) (c : &Arr UInt8 K)
    requires pos.toNat + K ≤ d.len.toNat
    ensures pos'.toNat = pos.toNat + K ∧ Written (.const c.toList) d d' pos pos' .unit : Unit := do
  let p := pos
  let _ := putBytes (&mut d) p (&c) K
  pos := p +% K
end

/-- The `K` bytes of a slice at `pos` are the elements of `c` exactly when each is. -/
theorem window_eq_iff {N K : Nat} (s : Slots UInt8 N) {len pos : Nat} (c : Vector UInt8 K)
    (h : pos + K ≤ len) : ((Slots.bytes s len).drop pos).take K = c.toList ↔
      ∀ j < K, (s.cell (pos + j)).getD 0 = vget c j 0 := by
  constructor
  · intro he j hj
    have := congrArg (·[j]?) he
    simp only [List.getElem?_take, hj, ite_true, List.getElem?_drop, Slots.bytes,
      List.getElem?_map, List.getElem?_range (show pos + j < len by omega), Option.map_some,
      Vector.getElem?_toList] at this
    simpa [vget, hj] using this
  · intro hall
    apply List.ext_getElem (by simp; omega)
    intro j h1 h2
    simp only [List.length_take, List.length_drop, Slots.bytes_length] at h1
    have := hall j (by omega)
    simp only [vget, show j < K by omega, ↓reduceDIte] at this
    simp [Slots.bytes, this]

/-- The index `pos + i` of a loop over `K` bytes at `pos`, as a number. -/
theorem toNat_add_ofNat {pos len : UInt64} {i K : Nat} (hi : i < K) (h : pos.toNat + K ≤ len.toNat) :
    (pos + UInt64.ofNat i).toNat = pos.toNat + i := by
  have := len.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

section
variable (N K : Nat) (hN : N < 2 ^ 32) (hK : K < 2 ^ 32)
include hN hK
mp prove parseConstArr.spec := by
  intro s sl pos c
  vcgen [parseConstArr] invariants
  · fun done _ (_, ret, v, _) =>
      (ret = true → v = false ∧ ¬ ∀ j < K, (s.cell (pos.toNat + j)).getD 0 = vget c j 0) ∧
      (ret = false → ∀ j < done.length, (s.cell (pos.toNat + j)).getD 0 = vget c j 0)
  all_goals try dsimp only at *
  all_goals obtain ⟨hp, -, -⟩ := ‹_ ∧ _ ∧ _›
  all_goals have hsub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hp)
  all_goals simp only [UInt64.lt_iff_toNat_lt, hsub, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide))] at *
  case vc1 hlt =>
    refine ⟨?_, by simp⟩
    apply ParsedT.of_none
    simp only [Fmt.parseT, Vector.length_toList]
    rw [ite_eq_right]
    intro h
    have := congrArg List.length h
    simp at this; omega
  case vc2 => simp
  case vc3 =>
    rename_i _ _ ret v _ inv hret hge
    obtain ⟨rfl, hne⟩ := inv.1 hret
    refine ⟨?_, by simp⟩
    apply ParsedT.of_none
    simp only [Fmt.parseT, Vector.length_toList]
    rw [ite_eq_right]
    exact fun h => hne ((window_eq_iff s c (by omega)).mp h)
  case vc4 =>
    rename_i _ _ ret v _ inv hret hge
    have hall := inv.2 (by simpa using hret)
    simp only [List.length_range] at hall
    have hpk : (pos + UInt64.ofNat K).toNat = pos.toNat + K := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide)), Nat.mod_eq_of_lt (by have := sl.toNat_lt; omega)]
    refine ⟨ParsedT.of_some ?_ (by simp; omega), fun _ => by omega⟩
    simp only [Fmt.parseT, Vector.length_toList]
    rw [ite_eq_left ((window_eq_iff s c (by omega)).mpr hall), List.drop_drop, hpk, Nat.add_comm]
  case vc5 =>
    rename_i _ pref cur suff hr _ ret v _ inv hret heq hge
    obtain ⟨rfl, hlt⟩ := range_split hr
    rw [toNat_add_ofNat (len := sl) hlt (by omega),
      UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at heq
    refine ⟨fun h => absurd h (by simp [hret]), fun _ j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    by_cases e : j = pref.length
    · subst e; exact heq
    · exact inv.2 hret j (by omega)
  case vc6 =>
    rename_i _ pref cur suff hr _ ret v _ inv hret hne hge
    obtain ⟨rfl, hlt⟩ := range_split hr
    rw [toNat_add_ofNat (len := sl) hlt (by omega),
      UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at hne
    exact ⟨fun _ => ⟨trivial, fun hall => hne (hall _ hlt)⟩, fun h => absurd h (by simp)⟩
  case vc7 =>
    rename_i _ pref cur suff hr _ ret v _ inv hret _
    exact ⟨inv.1, fun h => absurd h hret⟩
mp prove writeZeros.spec := by
  intro d dl pos
  vcgen [writeZeros] invariants
  · fun done _ (_, st, _) => Writes d st pos.toNat (List.replicate done.length 0)
  all_goals try dsimp only at *
  case vc1 => simpa using Writes.nil d pos.toNat
  case vc2 hp _ st _ ih =>
    have hpk : (pos + UInt64.ofNat K).toNat = pos.toNat + K := by
      have := dl.toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide)), Nat.mod_eq_of_lt (by omega)]
    simp only [List.length_range] at ih
    exact ⟨hpk, by simp [Fmt.writeT, hpk], by simpa [Fmt.writeT] using ih⟩
  case vc3 hp pref cur suff hr _ st _ ih =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    rw [toNat_add_ofNat (len := dl) hlt hp.1]
    simpa [List.replicate_succ'] using ih.snoc 0
mp prove writeConstArr.spec := by
  intro d dl pos c
  vcgen [writeConstArr]
  all_goals try dsimp only at *
  all_goals obtain ⟨hp, hsl, hf⟩ := ‹_ ∧ _ ∧ _›
  case vc1 => exact ⟨⟨by simpa [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide))] using hp, by simp [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide))]⟩, hsl, hf⟩
  case vc2 _ st _ hw =>
    have hpk : (pos + UInt64.ofNat K).toNat = pos.toNat + K := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide)), Nat.mod_eq_of_lt (by have := dl.toNat_lt; omega)]
    simp only [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hK (by decide)), List.take_of_length_le (show c.toList.length ≤ K by simp)] at hw
    exact ⟨hpk, by simp [Fmt.writeT, hpk], by simpa [Fmt.writeT] using hw⟩
end

end Millipede.Format
