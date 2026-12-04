module

public import Millipede.Object.ModuleC
public import Millipede.Link.ModuleView
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# The selector of a module that calls C functions

A module that calls C functions is selected by `Mod.x64TgtC` on the platform `Mod.cPlatMod`, which
accepts a C call only in a view that passes the module's alignment check `Mod.alignOkMod`. This file
relates that selector to x64's selector on `cPlatMod`, which the proofs of a C call speak of, and
turns the alignment check into the facts that put `rsp` on a multiple of 16 at a C call.

Theorem map. `selInstrMod_eq` says that `x64TgtC`'s selector gives every instruction of a view the
block that x64's selector on `cPlatMod` gives it, and `selFnMod_eq` lifts it to a function by
`selFn_congr`. `align_of_alignOkMod` gives `abi_align`'s hypotheses with `main` at the bottom from
`alignOkMod`, when the entry function is the view's `main` and no call reaches it.
-/

namespace Millipede.Comp.X64

/-- The selector of `x64TgtC o` gives each instruction of function `i` of the view `V` the block
that x64's selector on `cPlatMod` gives it. -/
theorem selInstrMod_eq (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (frs rls : Array Nat) {i : Nat} {fn : Lin.Fn} (hv : V.funs[i]? = some fn) (pc : Nat)
    (ins : Lin.Instr) :
    ((Mod.x64TgtC o).selFast lvo V (Sel.ticksOf V) V.funs.toArray frs rls).instr V i pc fn ins =
      Millipede.X64.selInstr (Compile.x64K o) (Compile.x64C o) o.sel lvo V i pc fn ins Mod.cPlatMod :=
  Millipede.X64.selInstrArr_eq (Compile.x64K o) (Compile.x64C o) o.sel lvo hv pc ins Mod.cPlatMod

/-- The selector of `x64TgtC o` selects each function of the view `V` as x64's selector on
`cPlatMod` does. -/
theorem selFnMod_eq (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (frs rls : Array Nat) (ms : String) {i : Nat} {fn : Lin.Fn} (hv : V.funs[i]? = some fn) :
    Sel.selFn ((Mod.x64TgtC o).selFast lvo V (Sel.ticksOf V) V.funs.toArray frs rls) V i fn =
      Sel.selFn (Millipede.X64.selector (Compile.x64K o) (Compile.x64C o) o.sel lvo Mod.cPlatMod ms V)
        V i fn :=
  Mod.selFn_congr (fun pc ins => selInstrMod_eq o lvo frs rls hv pc ins) rfl rfl

/-- A view that passes `alignOkMod`, whose `main` is the entry function and in which no call
reaches a function named as the entry function, meets `abi_align`'s hypotheses with `main` at the
bottom: every callee that makes a call is not the entry function, so it returns, and `main` does
not return. -/
theorem align_of_alignOkMod {P : Lin.Prog} (h : Mod.alignOkMod P = true)
    (hmain : (Sel.calleeFn P P.main).name = Mod.entrySym)
    (hcall : ∀ (i : Nat) (fi : Lin.Fn) (pc g : Nat) (args : List Flat.Operand) (d : Nat),
      P.funs[i]? = some fi → fi.code[pc]? = some (.call g args d) →
      (Sel.calleeFn P g).name ≠ Mod.entrySym) :
    Millipede.X64.CalleesReturn P ∧ Millipede.X64.BotParity P .main := by
  -- `alignOkMod` holds of every function of `P`, and a callee that calls is one of them
  have hall := List.all_eq_true.1 h
  constructor
  · intro i fi pc g args d hi hpc hcl
    have hne := hcall i fi pc g args d hi hpc
    cases hg : P.funs[g]? with
    | none =>
      -- the default function has no code, so it makes no call
      simp only [Sel.calleeFn, hg, Option.getD_none] at hcl
      rcases hcl with ⟨_, _, _, _, h'⟩ | ⟨_, _, _, _, _, _, h'⟩ <;> simp [default, Lin.Fn.code] at h' <;> cases h'
    | some fg =>
      simp only [Sel.calleeFn, hg, Option.getD_some] at hcl hne ⊢
      have := hall fg (List.mem_of_getElem? hg)
      simp only [hne, beq_iff_eq, ite_false, Bool.or_eq_true, Bool.not_eq_true'] at this
      rcases this with hm | hr
      · rw [Millipede.X64.makesCall_of_calls hcl] at hm; cases hm
      · exact hr
  · show Millipede.X64.returns (Sel.calleeFn P P.main) = false
    cases hg : P.funs[P.main]? with
    | none => simp [Sel.calleeFn, hg, Millipede.X64.returns]; exact List.not_mem_nil
    | some fg =>
      simp only [Sel.calleeFn, hg, Option.getD_some] at hmain ⊢
      have := hall fg (List.mem_of_getElem? hg)
      simpa [hmain] using this

end Millipede.Comp.X64
