module

public import Lean
public import Millipede.Meta.Ops
public import Millipede.Meta.SliceOps

/-!
# Curated simp attributes and helper lemmas

This module registers the curated simp attributes `@[mp_slice]`, `@[mp_scalar]` and `@[mp_state]`
and provides small scalar/vector normalization lemmas used by `Millipede.Meta.ProofTactics`.
Keeping the attribute registrations inside `Millipede/Meta/` preserves the modularity invariant
that no module outside the elaborator defines syntax or custom attributes.
-/

public section

namespace Millipede.Meta.ProofLemmas

/-- Simplification rules for slices, vectors, lists and `written` views. -/
register_simp_attr mp_slice

/-- Simplification rules for bounded scalar conversions (`toNat`, `bound`, `sizeMax`, `<` / `≤`). -/
register_simp_attr mp_scalar

/-- Simplification rules for `Window` state views and boolean/decidable normal forms. -/
register_simp_attr mp_state

/-- A `UInt64` constructed from a `Nat` below `2^64` has the same `.toNat`. -/
public theorem u64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

/-- A `UInt8` constructed from a `Nat` below `256` has the same `.toNat`. -/
public theorem u8_toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h]

end Millipede.Meta.ProofLemmas
