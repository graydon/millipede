module

public import Millipede.Compile.Lin
public import Millipede.Target.PMove

@[expose] public section

/-!
# The arguments of a call sequence

Both register selectors pass the arguments of a call to `g`, whose frame has `G` words, as the
padded list `padArgs G args`: the arguments followed by zeros. Argument `x` goes into `g`'s
location `x`. With `k` preserved and `c` caller-saved register locations, the arguments
`k … min (k + c) G - 1` (`cArgs`) go into caller-saved registers. Those whose operand is itself in
a caller-saved register form a parallel move (`cMoves`), which `PMove.seq` sequentialises; the
others are loaded after it. This module holds these definitions and their facts, for any register
type and any map `loc` from locations to registers.

The returned words travel by parallel moves too, between places that are registers or operands
(`Place`): `ret` moves its operands into the result registers (`retMoves`), and the caller moves
the result registers into the result locations (`resMoves`), so an operand may sit in a result
register and a result may stay in the register it arrives in.
-/

namespace Millipede.Sel

open Flat (Operand)

/-! ## The caller-saved register arguments -/

variable {R : Type} [DecidableEq R]

variable {loc : Nat → R} {d : R} {k c : Nat}

/-! ## Parallel moves between registers and operands -/

/-- Where a parallel move reads or writes: a register, or an operand that is in no register (a
slot or an immediate). -/
abbrev Place (R : Type) := R ⊕ Operand

/-- The place of operand `o` with `kc` register locations: its register for a register location. -/
def place (loc : Nat → R) (kc : Nat) : Operand → Place R
  | .slot y => if y < kc then .inl (loc y) else .inr (.slot y)
  | o => .inr o

/-- The moves of `ret`: operand `l` of `os` into result register `res (i + l)`. -/
def retMoves (res : Nat → R) (pl : Operand → Place R) : Nat → List Operand → List (Place R × Place R)
  | _, [] => []
  | i, o :: os => (.inl (res i), pl o) :: retMoves res pl (i + 1) os

/-- The moves after a call: result register `res (i + l)` into location `d + i + l`, for `l < n`. -/
def resMoves (res : Nat → R) (pl : Operand → Place R) (d : Nat) : Nat → Nat → List (Place R × Place R)
  | _, 0 => []
  | i, n + 1 => (pl (.slot (d + i)), .inl (res i)) :: resMoves res pl d (i + 1) n

theorem mem_retMoves {res : Nat → R} {pl : Operand → Place R} :
    ∀ (i : Nat) (os : List Operand) {p : Place R × Place R}, p ∈ retMoves res pl i os ↔
      ∃ l, l < os.length ∧ p = (.inl (res (i + l)), pl (os[l]?.getD (.imm 0)))
  | _, [], _ => by simp [retMoves]
  | i, o :: os, p => by
    simp only [retMoves, List.mem_cons, mem_retMoves (i + 1) os, List.length_cons]
    constructor
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨l + 1, by omega, by simp [show i + 1 + l = i + (l + 1) by omega]⟩
    · rintro ⟨l, hl, rfl⟩
      cases l with
      | zero => left; simp
      | succ l => right; exact ⟨l, by omega, by simp [show i + 1 + l = i + (l + 1) by omega]⟩

theorem mem_resMoves {res : Nat → R} {pl : Operand → Place R} {d : Nat} :
    ∀ (i n : Nat) {p : Place R × Place R}, p ∈ resMoves res pl d i n ↔
      ∃ l, l < n ∧ p = (pl (.slot (d + i + l)), .inl (res (i + l)))
  | _, 0, _ => by simp [resMoves]
  | i, n + 1, p => by
    simp only [resMoves, List.mem_cons, mem_resMoves (i + 1) n]
    constructor
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨l + 1, by omega, by simp [show i + 1 + l = i + (l + 1) by omega, Nat.add_assoc]⟩
    · rintro ⟨l, hl, rfl⟩
      cases l with
      | zero => left; simp
      | succ l => right; exact ⟨l, by omega, by simp [show i + 1 + l = i + (l + 1) by omega, Nat.add_assoc]⟩

/-- The moves of `ret` have distinct destinations when the result registers are distinct. -/
theorem retMoves_nodup {res : Nat → R} (pl : Operand → Place R) :
    ∀ (i : Nat) (os : List Operand), (∀ a b, i ≤ a → a < i + os.length → i ≤ b →
      b < i + os.length → res a = res b → a = b) → ((retMoves res pl i os).map (·.1)).Nodup
  | _, [], _ => by simp [retMoves]
  | i, o :: os, hinj => by
    simp only [retMoves, List.map_cons, List.nodup_cons, List.length_cons] at hinj ⊢
    refine ⟨fun h => ?_, retMoves_nodup pl (i + 1) os fun a b h1 h2 h3 h4 =>
      hinj a b (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.1 h
    obtain ⟨l, hl, rfl⟩ := (mem_retMoves _ _).1 hp
    have := hinj _ _ (by omega) (by omega) (Nat.le_refl _) (by omega) (Sum.inl.inj he)
    omega

/-- The moves after a call have distinct destinations when the places of the result locations are
distinct. -/
theorem resMoves_nodup {res : Nat → R} {pl : Operand → Place R} {d : Nat} :
    ∀ (i n : Nat), (∀ a b, i ≤ a → a < i + n → i ≤ b → b < i + n →
      pl (.slot (d + a)) = pl (.slot (d + b)) → a = b) → ((resMoves res pl d i n).map (·.1)).Nodup
  | _, 0, _ => by simp [resMoves]
  | i, n + 1, hinj => by
    simp only [resMoves, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, resMoves_nodup (i + 1) n fun a b h1 h2 h3 h4 =>
      hinj a b (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.1 h
    obtain ⟨l, hl, rfl⟩ := (mem_resMoves _ _).1 hp
    have := hinj (i + 1 + l) i (by omega) (by omega) (Nat.le_refl _) (by omega)
      (by rw [← Nat.add_assoc]; exact he)
    omega

/-- Places of distinct locations are distinct when `loc` is injective below `kc`. -/
theorem place_slot_inj {loc : Nat → R} {kc : Nat} (hinj : ∀ x y, x < kc → y < kc → loc x = loc y → x = y)
    {x y : Nat} (h : place loc kc (.slot x) = place loc kc (.slot y)) : x = y := by
  simp only [place] at h
  split at h <;> split at h
  · exact hinj x y ‹_› ‹_› (Sum.inl.inj h)
  · cases h
  · cases h
  · exact Operand.slot.inj (Sum.inr.inj h)

end Millipede.Sel
