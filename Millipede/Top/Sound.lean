module

public import Millipede.Target.X64.Pipeline
public import Millipede.Compile.LowerStack
public import Millipede.Compile.LinearizeLower
public import Millipede.Target.SelLower
public import Millipede.Object.ModuleStart
public import Millipede.Compile.LowerOf
public import Millipede.RegAlloc.Sound

@[expose] public section

/-!
# Lawful programs and the refinement of the Lin passes

A program is lawful when its building blocks, which are its lenses, constructors and splits, agree
with the layouts, and `checks_lawful` says that every program passing the checks before lowering is
lawful. `Compile.pre_lock` and `Compile.prep_lock` say that the Lin passes before selection,
validated register allocation included, are a lock-step refinement counted in whole frames, which
the module compiler's soundness proof composes with the simulation of the selected code.
-/

namespace Millipede

/-- The building blocks of a program, which are its lenses, constructors and splits, agree with
the layouts. -/
def Program.Lawful (p : Program) : Prop := p.init.Lawful ∧ p.step.Lawful

/-- Every program that passes the checks before lowering is lawful, because the checks require
every building block to carry a certificate of its law, and a certified term is lawful. -/
theorem checks_lawful {p : Program} (hm : Compile.checks p = true) : p.Lawful := by
  simp only [Compile.checks, Bool.and_eq_true] at hm
  exact ⟨p.init.lawful_of_certified hm.1.1, p.step.lawful_of_certified hm.1.2⟩

/-- The Lin passes before the allocation are a refinement counted in whole frames:
the identity operations as moves (`RegAlloc.Lock.idOps`) when `o.idOps`, then the branches on
comparisons (`RegAlloc.Branch.lock`) when `o.branches`. -/
def Compile.pre_lock (o : Compile.Options) (P : Lin.Prog) : RegAlloc.Lock P (Compile.pre o P) 0 0 :=
  let L₁ : RegAlloc.Lock P (if o.idOps then RegAlloc.idOps P else P) 0 0 :=
    if h : o.idOps then by simp only [h, ite_true]; exact RegAlloc.Lock.idOps P
    else by simp only [h]; exact RegAlloc.Lock.id P 0 0
  if h : o.branches then by
    unfold Compile.pre; simp only [h, ite_true]; exact L₁.trans (RegAlloc.Branch.lock _)
  else by unfold Compile.pre; simp only [h]; exact L₁

/-- The Lin passes of the options are a refinement at the register locations of `cl`, when they
accept the program: `pre_lock`, then the allocation's `alloc_lock`. -/
def Compile.prep_lock (o : Compile.Options) (cl : RegAlloc.Alloc.Classes) (P : Lin.Prog)
    {Q : Lin.Prog} (h : Compile.prep o cl P = .ok Q) : RegAlloc.Lock P Q cl.k cl.c :=
  (Compile.pre_lock o P).trans
    (RegAlloc.alloc_lock { cl with copies := o.copies } (Compile.pre o P) h)

end Millipede
