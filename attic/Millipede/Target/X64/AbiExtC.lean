module

public import Millipede.Target.X64.AbiExt

@[expose] public section

/-!
# A run below an outside caller on any Linux platform

The run of selected code entered by a caller outside the program (`extPkg`) is stated for the
platform `{}`, which refuses calls of C functions. A module that calls C functions is selected on
a platform that accepts them, so this file states the same package and its step on any platform
`pl` whose system-call code satisfies `PlatOk`. A step that is not a call of a C function runs by
the backend's cases as before; a C call is left to the caller, which runs it by the C call's own
simulation.

Theorem map. `flex_memP`, `reach_win_ofP` and `extShape_ofP` are `flex_mem`, `reach_win_of` and
`extShape_of` on platform `pl`, the last for an extern call that is not a call of a C function.
`extPkgP` is `extPkg` on `pl`, equal to it on `{}` (`extPkgP_empty`), and `extPkgP_stepOwn` runs one
Lin step that is not a C call from a state it relates, every machine state before the end at a
call site of the program, from `Sel.Cases.step_own` and `step_heapOut`.
-/

namespace Millipede.X64

open Sel

section ExtP
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {pl : Plat}

/-- Related states of x64's selected code on platform `pl` agree on memory. -/
theorem flex_memP {bt : Sel.Bottom} {s t : Lin.State} (h : ((conv k c mb pl bt lf).flex P).R s t) :
    t.mem = s.mem := by
  change RegAlloc.Live.R P (lf.live P) s t at h
  cases hlv : lf.live P with
  | some lv => simp only [RegAlloc.Live.R, hlv] at h; exact h.mem
  | none => simp only [RegAlloc.Live.R, hlv] at h; subst h; rfl

/-- Every reachable block of a state related on platform `pl` lies in the stack window. -/
theorem reach_win_ofP {bt : Sel.Bottom} {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P A symTab lo N s m fn f a j) :
    ∀ blk ∈ s.blocks.reach, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N := by
  intro blk hb
  simp only [Blocks.reach, hM.lent, List.append_nil] at hb
  have := framesB_blocks (by have := hM.region.top; omega) hM.frames blk hb
  omega

/-- An extern call of a state related on platform `pl` that is not a call of a C function is one
of the five shapes the selector accepts. -/
theorem extShape_ofP {bt : Sel.Bottom} (hk : KC k c) (hpl : PlatOk pl)
    (hsel : SelectedWith k c mb lf P A pl) (hwf : P.Wf) {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P A symTab lo N s m fn f a j)
    (hN : (conv k c mb pl bt lf).need P + pl.sysWin ≤ 8 * N)
    {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg} {cs : Option Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr x args cs)) (hcs : cs = none) :
    Sel.ExtShape sym nr args := by
  obtain ⟨b, hC⟩ := ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  rcases (casesP (symTab := symTab) (lo := lo) (N := N) hk hpl hsel hwf hN).ext
    _ _ _ _ _ _ _ _ _ _ hsi with h | h
  · exact h.2
  · subst hcs; exact absurd h.2 (by simp)

/-- `extPkg` on platform `pl`: x64's package for a run on Linux below the bottom activation `bt`,
whose relation is the shared package's with Lin's heap holding the start state's bytes outside the
stack window. -/
noncomputable abbrev extPkgP (pl : Plat) (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog)
    (A : Asm.Prog arch) (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) : Sel.SimPkg (A := arch) linux P :=
  { Sel.pkg linux (conv k c mb pl bt lf) P A symTab lo N ((conv k c mb pl bt lf).flex P) (fun _ => False)
      (counts k c mb (lf.live P) pl) 0 with
    Match := fun oracle m₀ s t =>
      (Sel.pkg linux (conv k c mb pl bt lf) P A symTab lo N ((conv k c mb pl bt lf).flex P)
        (fun _ => False) (counts k c mb (lf.live P) pl) 0).Match oracle m₀ s t ∧ HeapOut lo N m₀ s.mem }

/-- `extPkgP` on the platform `{}` is `extPkg`. -/
theorem extPkgP_empty {bt : Sel.Bottom} :
    extPkgP {} k c mb P A symTab lo N bt lf = extPkg k c mb P A symTab lo N bt lf := rfl

/-- One Lin step that is not a call of a C function, from a state related by `extPkgP pl`, is
matched by the backend's cases, when the instruction, if a call, calls a function with code. Every
machine state of the step before its end is at a call site of the program, which needs a platform
whose system calls are one instruction each, and Lin's heap outside the stack window stays, because
the step writes only inside the blocks before and after it. -/
theorem extPkgP_stepOwn {bt : Sel.Bottom} {costModel : CostModel} (hk : KC k c) (hpl : PlatOk pl)
    (hone : pl.sysSteps = 1 ∧ pl.exitSteps = 1) (hsel : SelectedWith k c mb lf P A pl) (hwf : P.Wf)
    (hsize : Sel.CodeSized P A) (hB : (conv k c mb pl bt lf).need P + pl.sysWin ≤ 8 * N)
    {oracle : Oracle} (hO : pl.oracleOk oracle) {m₀ : State} {s s' : Lin.State} {m : State} (cy : Nat)
    (hM : (extPkgP pl k c mb P A symTab lo N bt lf).Match oracle m₀ s (m, cy))
    (hs : Lin.step costModel P oracle s = some s') (hcc : Sel.CallsCode P s)
    (hnc : ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr x args n,
      fn.code[s.pc]? ≠ some (.ext sym nr x args (some n))) :
    ∃ n m', M.run oracle (m, cy) n = some (m', cy + n) ∧
      ((extPkgP pl k c mb P A symTab lo N bt lf).Match oracle m₀ s' (m', cy + n) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧
      Sel.RunAll (A := arch) linux oracle (extPkgP pl k c mb P A symTab lo N bt lf).SpOk (m, cy) n ∧
      (∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ (extPkgP pl k c mb P A symTab lo N bt lf).counts.ins P s.fn s.pc fn ins) ∧
      Sel.OwnBefore linux P A symTab oracle m cy n := by
  obtain ⟨⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩, hH⟩ := hM
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ :=
    Sel.Cases.step_own asmLaws hsel.sel hwf (casesP hk hpl hsel hwf hB true fun _ => hone)
      oracle costModel s s' m cy hO u hR fn f a j hMa hRA (Sel.ownFill_ok (abi := linux) hd hsize) hs hcc
      fun _ => hnc
  refine ⟨n, m', h1, ?_, h3, h4, h5, h6⟩
  rcases h2 with ⟨u', hR', hRA', fn', f', a', j', hM'⟩ | h
  · -- the step writes Lin's heap only inside the blocks before and after it
    refine Or.inl ⟨⟨hd, u', hR', hRA', fn', f', a', j', hM'⟩, fun y hy => ?_⟩
    obtain ⟨hfn, hpc, -⟩ := ((conv k c mb pl bt lf).flex P).same hR
    have hb := ((conv k c mb pl bt lf).flex P).blocks hR
    have hb' := ((conv k c mb pl bt lf).flex P).blocks hR'
    rw [step_heapOut (lo := lo) (N := N) (by have := hMa.region.top; omega) hs
      (fun fn₁ _ _ _ _ cs hf hi => by
        rw [← hfn] at hf; rw [hMa.hfn] at hf; cases hf
        rw [← hpc] at hi
        refine extShape_ofP hk hpl hsel hwf hMa hB hi ?_
        cases cs with
        | none => rfl
        | some n => exact absurd (hpc ▸ hi) (hnc _ (hfn ▸ hMa.hfn) _ _ _ _ n))
      (hb ▸ reach_win_ofP hMa) (hb' ▸ reach_win_ofP hM') y hy]
    exact hH y hy
  · exact Or.inr h

end ExtP

end Millipede.X64
