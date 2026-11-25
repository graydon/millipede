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
overflow and `/ %` against a zero divisor, and it has no wrapping operations, shifts or bitwise
operations on sizes, because those would give different values on a target whose sizes are
narrower. The Lean operations are the carrier's, so a sum that does not fit wraps modulo `2^64`.
-/

namespace Millipede

/-- A size, length, index or offset, held in a 64-bit word. -/
abbrev Word : Type := UInt64

/-- The size type at the surface. -/
abbrev usize : Type := Word

end Millipede
