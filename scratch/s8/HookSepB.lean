module

public import Millipede.Target.SelCases

/-! S8 trial, option B: `HookSep` from the import's data bound alone.

Under option B a hooked call advances the Flat call count (`Flat.CallHook.step`), and the machine
counts a call of an import stub as an entry (`Sel.ownEntry`) whose fill has gap equal to the stub's
data and drop zero (`Sel.ownFill_import`). So at a hooked call the stack oracle's fill at the
current count is the import's own, and the hypothetical callee block is placed `data` bytes below
the running block's `below`.

Theorem map: `push_sep_of_fits` (the same proof as in HookSep.lean) gives `push_sep_of_ownGap`,
the separation from the data bound when the fill's gap is at most the data; `ownRun_import_gap`
reads that gap from the machine run's oracle at an import call; `hookSep_of_import` joins them. -/

@[expose] public section

namespace Millipede.S8B

open Millipede.Sel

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

/-- When the fill at the current count has a gap of at most the pushed data, as the import's own
fill under option B does, the push keeps the blocks separate as soon as the data fits below the
running block's `below`. -/
theorem push_sep_of_ownGap {b : Blocks} {lo hi data : Nat} (hn : b.Nested lo hi) (hhi : hi < 2 ^ 64)
    (hdata : data ≤ b.cur.below.toNat) (hgap : (b.oracle b.calls).gap ≤ data) :
    (b.push data).Sep :=
  push_sep_of_fits hn hhi (by simp only [clampGap, gapCap]; omega)

/-- At a step `k` of the program's machine run that calls an import stub `g` at an address no other
own function has, the run's oracle gives, at the step's count, a fill whose gap is the stub's data.
The step is a counted entry by `ownEntry`, so `oracle_at` reads the fill there, which
`ownFill_import` computes. -/
theorem ownRun_import_gap {A : Asm.Arch} {abi : Abi A.isa} {C : Conv A} {P : Lin.Prog}
    {AP : Asm.Prog A} {symTab : String → Option UInt64} {oracle : Oracle} {m₀ : MState A.isa.Regs}
    {k g : Nat} {t : (M abi).State} {gf : Lin.Fn} {fg : Asm.Fn A} {ag : UInt64}
    (hk : (ownRun abi C P AP symTab oracle m₀).state k = some t) (hw : t.1.world.halted = false)
    (hgf : P.funs[g]? = some gf) (hc : gf.code = []) (hfg : AP.funs[g]? = some fg)
    (hz : Asm.seqSize A fg.code = 0) (hag : symTab fg.name = some ag) (hcall : A.isa.callAt t.1 = some ag)
    (hapart : ∀ i f, i < P.funs.length → i ≠ g → AP.funs[i]? = some f → symTab f.name ≠ some ag) :
    ((ownRun abi C P AP symTab oracle m₀).oracle
      ((ownRun abi C P AP symTab oracle m₀).entryCount k)).gap = gf.data := by
  -- the call is a counted entry: the stub is among the own functions and its symbol is the target
  have hent : (ownRun abi C P AP symTab oracle m₀).entryAt k = true := by
    have hg : g < P.funs.length := (List.getElem?_eq_some_iff.1 hgf).1
    have hgl : g < (AP.funs.take P.funs.length).length := by
      have := (List.getElem?_eq_some_iff.1 hfg).1; simp; omega
    have hget : (AP.funs.take P.funs.length)[g] = fg := by
      simp only [List.getElem_take]; exact (List.getElem?_eq_some_iff.1 hfg).2
    rw [ownRun, machRun_entryAt hk]
    simp only [ownEntry, hw, hcall, Bool.not_false, Bool.true_and, List.any_eq_true, beq_iff_eq]
    exact ⟨fg, hget ▸ List.getElem_mem hgl, hag⟩
  rw [MachineRun.oracle_at _ hent hk]
  exact (ownFill_import (C := C) abi g gf fg ag t hgf hc hfg hz hag hcall hapart).1

/-- `HookSep`'s push at an import call: a Flat block state that reads the machine run's oracle at
the count of the import's entry, nested in a stack below `2 ^ 64`, stays separate after the push of
the import's data whenever that data fits below the running block's `below`. -/
theorem hookSep_of_import {A : Asm.Arch} {abi : Abi A.isa} {C : Conv A} {P : Lin.Prog}
    {AP : Asm.Prog A} {symTab : String → Option UInt64} {oracle : Oracle} {m₀ : MState A.isa.Regs}
    {k g : Nat} {t : (M abi).State} {gf : Lin.Fn} {fg : Asm.Fn A} {ag : UInt64} {b : Blocks}
    {lo hi : Nat}
    (hk : (ownRun abi C P AP symTab oracle m₀).state k = some t) (hw : t.1.world.halted = false)
    (hgf : P.funs[g]? = some gf) (hc : gf.code = []) (hfg : AP.funs[g]? = some fg)
    (hz : Asm.seqSize A fg.code = 0) (hag : symTab fg.name = some ag) (hcall : A.isa.callAt t.1 = some ag)
    (hapart : ∀ i f, i < P.funs.length → i ≠ g → AP.funs[i]? = some f → symTab f.name ≠ some ag)
    (horacle : b.oracle = (ownRun abi C P AP symTab oracle m₀).oracle)
    (hcalls : b.calls = (ownRun abi C P AP symTab oracle m₀).entryCount k)
    (hn : b.Nested lo hi) (hhi : hi < 2 ^ 64) (hdata : gf.data ≤ b.cur.below.toNat) :
    (b.push gf.data).Sep :=
  push_sep_of_ownGap hn hhi hdata (by
    rw [horacle, hcalls, ownRun_import_gap hk hw hgf hc hfg hz hag hcall hapart]; exact Nat.le_refl _)

/-- The counterexample of option A is no counterexample under option B: with the import's own fill
(gap 300) at the import's count, the push of its 300 bytes is separate. -/
theorem atImportB_hookSep :
    ({ oracle := fun n => if n = 1 then ⟨300, fun _ => 0, 0⟩ else ⟨200, fun _ => 0, 0⟩,
       calls := 1, cur := ⟨800, 100, 800⟩, saved := [⟨1000, 8, 1000⟩] } : Blocks).push 300 |>.Sep :=
  push_sep_of_ownGap (lo := 0) (hi := 1008)
    (by simp only [Blocks.Nested, Blocks.live, NestedList]; decide) (by decide) (by decide) (by decide)

end Millipede.S8B
