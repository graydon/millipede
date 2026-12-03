module

public import Millipede.Core.StackOracle

/-! S8 stage A trial: when does `HookSep` hold at a hooked call?

`HookSep` asks for `(b.push data).Sep`, which places the hypothetical callee block `clampGap data
gapCap gap` bytes below `b.cur.below`, where `gap` is the fill at the current count. Under option A
that fill belongs to the next counted own entry (or is `default` when none follows), so `gap` is
that later callee's frame size, read relative to its own caller. -/

@[expose] public section

namespace Millipede.S8

/-- Live blocks nested in a stack below `2 ^ 64` stay separate after the push of a block whose
clamped gap fits below the running block's `below`: the new block ends at or below `below`, so it is
apart from every live block and does not wrap. -/
theorem push_sep_of_fits {b : Blocks} {lo hi data : Nat} (hn : b.Nested lo hi) (hhi : hi < 2 ^ 64)
    (hfit : clampGap data gapCap (b.oracle b.calls).gap ≤ b.cur.below.toNat) :
    (b.push data).Sep := by
  -- the callee base is `below - clamp` without wrapping, and its block ends at or below `below`
  have hge := clampGap_ge_own data gapCap (b.oracle b.calls).gap
  have hbase : (b.calleeBase data).toNat = b.cur.below.toNat - clampGap data gapCap (b.oracle b.calls).gap := by
    simp only [Blocks.calleeBase, Fill.calleeBase]
    rw [UInt64.toNat_sub_of_le, UInt64.toNat_ofNat_of_lt']
    · have := b.cur.below.toNat_lt; simp only [UInt64.size]; omega
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt'] <;>
        (have := b.cur.below.toNat_lt; first | omega | (simp only [UInt64.size] at *; omega))
  have hend : (b.calleeBase data).toNat + data ≤ b.cur.below.toNat := by omega
  -- nesting in `[lo, hi)` implies nesting in `[0, hi)`, which `NestedList.apart` needs
  have hn0 : NestedList 0 hi b.live := by
    have mono : ∀ l : List Block, NestedList lo hi l → NestedList 0 hi l := by
      intro l; induction l with
      | nil => exact id
      | cons x t ih => cases t with
        | nil => exact fun h => ⟨h.1, Nat.zero_le _, h.2.2⟩
        | cons y r => exact fun h => ⟨h.1, Nat.zero_le _, h.2.2.1, ih h.2.2.2⟩
    exact mono _ hn
  have hap := NestedList.apart (z := ⟨b.calleeBase data, data, 0⟩) (Nat.zero_le _) hn0
    (fun x hx => by simp only [Blocks.live, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
                    subst hx; exact hend)
  have hsep := NestedList.sep hn hhi
  refine ⟨List.Pairwise.cons (fun y hy => ?_) hsep.1, fun y hy => ?_⟩
  · have := hap y hy; simpa [Block.Apart, Blocks.push] using this
  · simp only [Blocks.live, Blocks.push, List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · have := b.cur.below.toNat_lt; simp only at *; omega
    · exact hsep.2 _ List.mem_cons_self
    · exact hsep.2 _ (List.mem_cons_of_mem _ hy)

/-- The two facts option A must supply at a hooked call for `push_sep_of_fits`: the import's data
and the next own entry's gap each fit below the running block's `below`. -/
theorem push_sep_of_bounds {b : Blocks} {lo hi data : Nat} (hn : b.Nested lo hi) (hhi : hi < 2 ^ 64)
    (hdata : data ≤ b.cur.below.toNat) (hgap : (b.oracle b.calls).gap ≤ b.cur.below.toNat) :
    (b.push data).Sep :=
  push_sep_of_fits hn hhi (by simp only [clampGap, gapCap]; omega)

/-! A counterexample to `HookSep` without the gap bound. An export's root block `main` has its
`below` at 1000; `main` calls own `f` (gap 200, drop 0) whose block sits at 800; `f` calls an
import with 300 bytes of data (500 ≥ 0, so the path fits a stack window `[0, 1008)`); `f` returns
and `main` calls own `h` with gap 1000, whose block sits at 0. The fill at the import's count is
`h`'s, so the hypothetical import block starts at `800 - 1000`, which wraps. -/

/-- The block state at the import call: `f` running, `main` suspended, one counted call so far,
and the next fill is `h`'s. -/
def atImport : Blocks :=
  { oracle := fun n => if n = 1 then ⟨1000, fun _ => 0, 0⟩ else ⟨200, fun _ => 0, 0⟩,
    calls := 1, cur := ⟨800, 100, 800⟩, saved := [⟨1000, 8, 1000⟩] }

/-- The live blocks at the import call are nested in the window `[0, 1008)`. -/
theorem atImport_nested : atImport.Nested 0 1008 := by
  simp only [Blocks.Nested, Blocks.live, atImport, NestedList]; decide

/-- `h`'s block from the same oracle fill lies in the window: `1000 - 1000 = 0`. -/
theorem h_block_in_window : (⟨1000, 8, 1000⟩ : Block).below - UInt64.ofNat 1000 = 0 := by decide

/-- The push of the import's 300 bytes at the import call is not separate: the block wraps. -/
theorem atImport_not_hookSep : ¬ (atImport.push 300).Sep := by
  intro h
  have := h.2 _ List.mem_cons_self
  revert this; decide

end Millipede.S8
