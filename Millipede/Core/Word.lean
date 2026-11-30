module

@[expose] public section

/-!
# Sizes

`Word` is the type of sizes, lengths, indices and offsets, which the surface language calls
`usize`. Its carrier is a 64-bit word. It is a reducible name for `UInt64`, so a size is a word in
every proof, and a size's number is `UInt64.toNat`, which is the form in which `simp`, `grind` and
`omega` reason about both. The elaborator and Core's types tell sizes from words by the name
alone.

A size has the arithmetic `+ - * / %` and the comparisons. The language checks `+ - *` against
the largest size `Word.max` and `/ %` against a zero divisor, and it has no wrapping operations,
shifts or bitwise operations on sizes, because those would give different values on a target
whose sizes are narrower. The Lean operations are the carrier's, so a sum that does not fit
wraps modulo `2^64`.

`Word.max` is the largest size of the target, `2^32 - 1` on a 32-bit target and `2^64 - 1` on a
64-bit one. It is opaque, and the one fact proofs receive about it is `Word.max_cases`, that it is
one of the two. A proof that uses only the bounds `Word.le_max` and `Word.max_le` holds on every
target. A function that needs 64-bit sizes states `requires Word.max = 2^64 - 1`.

## Theorem map

`Word.max_cases` is the one fact about `Word.max`. `Word.le_max`, `Word.max_le` and `Word.max_lt`
follow from it and are the bounds that proofs which hold on every target use.
-/

namespace Millipede

/-- A size, length, index or offset, held in a 64-bit word. -/
abbrev Word : Type := UInt64

/-- The size type at the surface. -/
abbrev usize : Type := Word

/-- The possible largest sizes, `2^32 - 1` and `2^64 - 1`. -/
def Word.Bound : Type := { n : Nat // n = 2 ^ 32 - 1 ∨ n = 2 ^ 64 - 1 }

instance : Inhabited Word.Bound := ⟨⟨2 ^ 64 - 1, .inr rfl⟩⟩

/-- The largest size with its fact. It is opaque, so the kernel never reduces it and a proof
cannot learn which of the two values it is. -/
opaque Word.bound : Word.Bound

/-- The largest size of the target. -/
def Word.max : Nat := Word.bound.val

/-- The one fact about `Word.max`: it is `2^32 - 1` or `2^64 - 1`. -/
theorem Word.max_cases : Word.max = 2 ^ 32 - 1 ∨ Word.max = 2 ^ 64 - 1 := Word.bound.property

/-- Every 32-bit size is a size. -/
theorem Word.le_max : 2 ^ 32 - 1 ≤ Word.max := by
  rcases Word.max_cases with h | h <;> rw [h] <;> decide

/-- Every size fits its 64-bit carrier. -/
theorem Word.max_le : Word.max ≤ 2 ^ 64 - 1 := by
  rcases Word.max_cases with h | h <;> rw [h] <;> decide

/-- `Word.max` is below the carrier's size. -/
theorem Word.max_lt : Word.max < 2 ^ 64 := by
  have := Word.max_le; omega

grind_pattern Word.le_max => Word.max
grind_pattern Word.max_le => Word.max

end Millipede
