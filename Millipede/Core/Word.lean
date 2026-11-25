module

@[expose] public section

/-!
# Sizes

`Word` is the type of sizes, lengths, indices and offsets, which the surface language calls
`usize`. Its carrier is a 64-bit word, and it is a definition rather than an abbreviation, so the
elaborator and Core's types tell it from `UInt64` while every `UInt64` fact still holds after
unfolding it.

A size has the arithmetic `+ - * / %` and the comparisons. The language checks `+ - *` against
overflow and `/ %` against a zero divisor, and it has no wrapping operations, shifts or bitwise
operations on sizes, because those would give different values on a target whose sizes are
narrower. The Lean operations below are the carrier's, so a sum that does not fit wraps modulo
`2^64`. The lemmas state each operation through `toNat`, which is the form in which `grind` and
`omega` reason about sizes.
-/

namespace Millipede

/-- A size, length, index or offset, held in a 64-bit word. -/
def Word : Type := UInt64

/-- The size type at the surface. -/
abbrev usize : Type := Word

namespace Word

/-- The number a size stands for. -/
def toNat (x : Word) : Nat := UInt64.toNat x
/-- The size `n mod 2^64`. -/
def ofNat (n : Nat) : Word := UInt64.ofNat n
/-- A size as a 64-bit word, which always fits. -/
def toUInt64 (x : Word) : UInt64 := x
/-- A 64-bit word as a size. The language checks that it fits. -/
def ofUInt64 (x : UInt64) : Word := x

instance instOfNat (n : Nat) : OfNat Word n := ⟨Word.ofNat n⟩
instance : Inhabited Word := ⟨Word.ofNat 0⟩
instance : DecidableEq Word := inferInstanceAs (DecidableEq UInt64)
instance : Add Word := ⟨fun a b => (UInt64.add a b : UInt64)⟩
instance : Sub Word := ⟨fun a b => (UInt64.sub a b : UInt64)⟩
instance : Mul Word := ⟨fun a b => (UInt64.mul a b : UInt64)⟩
instance : Div Word := ⟨fun a b => (UInt64.div a b : UInt64)⟩
instance : Mod Word := ⟨fun a b => (UInt64.mod a b : UInt64)⟩
instance : LT Word := ⟨fun a b => a.toNat < b.toNat⟩
instance : LE Word := ⟨fun a b => a.toNat ≤ b.toNat⟩
instance (a b : Word) : Decidable (a < b) := Nat.decLt _ _
instance (a b : Word) : Decidable (a ≤ b) := Nat.decLe _ _
instance : Repr Word := ⟨fun x _ => repr x.toNat⟩
instance : ToString Word := ⟨fun x => toString x.toNat⟩

theorem toNat_lt (x : Word) : x.toNat < 2 ^ 64 := UInt64.toNat_lt x

theorem toNat_inj {a b : Word} : a.toNat = b.toNat ↔ a = b := UInt64.toNat_inj

theorem lt_iff_toNat_lt {a b : Word} : a < b ↔ a.toNat < b.toNat := Iff.rfl

theorem le_iff_toNat_le {a b : Word} : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

/-- A numeral's number is that of the same numeral as a word, which `UInt64.reduceToNat`
evaluates. -/
@[simp] theorem toNat_ofNat (n : Nat) :
    (no_index (OfNat.ofNat n) : Word).toNat = (OfNat.ofNat n : UInt64).toNat := rfl

theorem toNat_ofNat' (n : Nat) : (Word.ofNat n).toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'

theorem toNat_add (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 :=
  UInt64.toNat_add a b

theorem toNat_sub (a b : Word) : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 :=
  UInt64.toNat_sub a b

theorem toNat_mul (a b : Word) : (a * b).toNat = a.toNat * b.toNat % 2 ^ 64 :=
  UInt64.toNat_mul a b

theorem toNat_div (a b : Word) : (a / b).toNat = a.toNat / b.toNat := UInt64.toNat_div a b

theorem toNat_mod (a b : Word) : (a % b).toNat = a.toNat % b.toNat := UInt64.toNat_mod a b

@[simp] theorem toNat_toUInt64 (x : Word) : x.toUInt64.toNat = x.toNat := rfl

@[simp] theorem toNat_ofUInt64 (x : UInt64) : (Word.ofUInt64 x).toNat = x.toNat := rfl

/-- A checked sum is the sum of the numbers. -/
theorem toNat_add_of_lt {a b : Word} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [toNat_add, Nat.mod_eq_of_lt h]

/-- A checked difference is the difference of the numbers. -/
theorem toNat_sub_of_le {a b : Word} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [toNat_sub]; have := toNat_lt b; have := toNat_lt a
  rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- A checked product is the product of the numbers. -/
theorem toNat_mul_of_lt {a b : Word} (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [toNat_mul, Nat.mod_eq_of_lt h]

end Word

end Millipede
