module

public import Millipede.Target.X64.Lent.Pkg

@[expose] public section

/-!
# Where a call with lent memory may write

A function that an outside caller enters with lent memory may store in its stack window and in the
ranges the caller lends it writable, and nowhere else. Those addresses are its footprint `footL`.
A machine run from the entry state with write permission kept only on the footprint keeps every
byte outside it (`keep_of_footL`), so in particular every byte of a range lent read-only, which
lies outside the window and apart from the writable ranges. `LentEntry` collects what the caller's
contract gives of the lent blocks at entry: they are readable, apart from the stack window and
below `2 ^ 47`, pairwise apart, each one a range lent read-only or writable, and every writable
range is writable.

Theorem map: `footL_false` places a byte outside the footprint; `keep_of_footL` reads `run_frame`.
-/

namespace Millipede.X64

open Sel

/-- The addresses where a call with lent memory may store: the stack window of `N` words from
`lo` and the writable lent ranges `wr`. -/
def footL (lo N : Nat) (wr : List (UInt64 × Nat)) (a : UInt64) : Bool :=
  footW lo N a || wr.any fun r => decide ((a - r.1).toNat < r.2)

/-- A byte outside the stack window and outside every writable lent range is outside the
footprint. -/
theorem footL_false {lo N : Nat} {wr : List (UInt64 × Nat)} {a : UInt64}
    (hw : ¬ (lo ≤ a.toNat ∧ a.toNat < lo + 8 * N)) (hr : ∀ r ∈ wr, ¬ Memory.InRange r.1 r.2 a) :
    footL lo N wr a = false := by
  simp only [footL, footW, Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
  exact ⟨hw, fun r hr' h => hr r hr' (show (a - r.1).toNat < r.2 from of_decide_eq_true h)⟩

/-- Every byte of a writable lent range is in the footprint. -/
theorem footL_wr {lo N : Nat} {wr : List (UInt64 × Nat)} {r : UInt64 × Nat} (hr : r ∈ wr) {t : Nat}
    (ht : t < r.2) (hn : r.1.toNat + r.2 ≤ 2 ^ 64) : footL lo N wr (r.1 + UInt64.ofNat t) = true := by
  simp only [footL, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine Or.inr ⟨r, hr, ?_⟩
  rw [show r.1 + UInt64.ofNat t - r.1 = UInt64.ofNat t by
    first | grind | simp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  exact ht

/-- A machine run from a memory with write permission kept only on the footprint keeps every byte
outside the footprint, because a run stores only where memory is writable. -/
theorem keep_of_footL {oracle : Oracle} {lo N : Nat} {wr : List (UInt64 × Nat)} {m₀ : State}
    {cy e : Nat} {t : M.State}
    (hr : M.run oracle ({ m₀ with mem := m₀.mem.restrict (footL lo N wr) }, cy) e = some t)
    {a : UInt64} (ha : footL lo N wr a = false) : t.1.mem.bytes a = m₀.mem.bytes a :=
  ((run_frame e _ _ hr).2.2 a (by simp [Memory.restrict_writable, ha]))

/-- What the caller's contract gives of the blocks `lent` it lends a call whose stack window is
the `N` words from `lo`, at entry memory `m`, with the ranges `sh` lent read-only and `wr` lent
writable. This is proof-only evidence. -/
structure LentEntry (lo N : Nat) (sh wr : List (UInt64 × Nat)) (m : Memory) (lent : List Block) :
    Prop where
  /-- every lent byte is readable -/
  readable : ∀ blk ∈ lent, ∀ t, t < blk.size → m.readable (blk.base + UInt64.ofNat t) = true
  /-- every lent block lies below or above the stack window -/
  apart : ∀ blk ∈ lent, blk.base.toNat + blk.size ≤ lo ∨ lo + 8 * N ≤ blk.base.toNat
  /-- every lent block ends at or below `2 ^ 47` -/
  canon : ∀ blk ∈ lent, blk.base.toNat + blk.size ≤ 2 ^ 47
  /-- the lent blocks are pairwise apart -/
  sep : lent.Pairwise Block.Apart
  /-- each lent block is a range lent read-only or writable -/
  cover : ∀ blk ∈ lent, (blk.base, blk.size) ∈ sh ∨ (blk.base, blk.size) ∈ wr
  /-- every byte of a writable lent range is writable -/
  writable : ∀ r ∈ wr, ∀ t, t < r.2 → m.writable (r.1 + UInt64.ofNat t) = true

end Millipede.X64
