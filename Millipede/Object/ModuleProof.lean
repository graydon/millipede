module

public import Millipede.Top.Modules

@[expose] public section

/-!
# What a module's compile and the link establish

The linker computes the stack bound from each function's frame and callees alone, and a module
compiles only functions without a data block. `stackOf_eq` shows that the linker's bound is then
the stack bound `Lin.Prog.stackBytes` of the program, so the linked image asks for exactly the
stack of its Lin program, as a whole-program image does.

`compile_congr` shows that a module's compile reads the signatures it is given only at the
functions it imports, so a change of a function's body that keeps its signature leaves the objects
of the modules that import it unchanged.

`compileModular_sound` in Millipede/Object/ModuleSound.lean proves the statement of
`compile_sound` for the compiler that compiles module by module, which this file states.
-/

namespace Millipede.Mod

open Lin (Instr)

/-! ## The stack -/

/-- `callMax` of code without C calls that declare a stack reads only the callees of the code. -/
theorem callMax_eq (acc : List Nat) : ∀ code : List Instr, (∀ ins ∈ code, ins.cStack = 0) →
    Lin.callMax acc code = Lin.callMax acc ((callees ⟨"", 0, code, [], 0⟩).map (.call · [] 0))
  | [], _ => rfl
  | x :: xs, h => by
    have ih := callMax_eq acc xs fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hx := h x List.mem_cons_self
    cases x <;> simp_all [Lin.callMax, callees, Lin.Instr.cStack]

/-- The callees of a function whose code is calls of `l` are `l`. -/
theorem callees_calls (n : String) (fr : Nat) (r : List Flat.Operand) : ∀ l : List Nat,
    callees ⟨n, fr, l.map (.call · [] 0), r, 0⟩ = l
  | [] => rfl
  | g :: l => by
    have := callees_calls n fr r l
    simp only [callees, List.map_cons, List.filterMap_cons] at this ⊢
    rw [this]

/-- The needs of two lists of functions with the same frames and callees and without C calls or
data blocks are equal. -/
theorem needsFrom_congr (frameModel : FrameModel) : ∀ (fs gs : List Lin.Fn) (acc : List Nat),
    noCCalls fs = true → noCCalls gs = true → noData fs = true → noData gs = true →
    fs.map (fun f => (f.frame, callees f)) = gs.map (fun f => (f.frame, callees f)) →
    Lin.needsFrom frameModel acc fs = Lin.needsFrom frameModel acc gs
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | f :: fs, g :: gs, acc, hfs, hgs, hdf, hdg, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    simp only [noCCalls, List.all_cons, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      at hfs hgs
    simp only [noData, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdf hdg
    obtain ⟨⟨hf, hc⟩, hr⟩ := h
    simp only [Lin.needsFrom, Lin.fnNeed]
    have : Lin.callMax acc f.code = Lin.callMax acc g.code := by
      rw [callMax_eq acc f.code fun i hi => Lin.Instr.cStack_eq_zero (hfs.1 i hi),
        callMax_eq acc g.code fun i hi => Lin.Instr.cStack_eq_zero (hgs.1 i hi)]
      simp only [callees] at hc ⊢
      rw [hc]
    rw [hf, this, show f.dataW = g.dataW by simp [Lin.Fn.dataW, hdf.1, hdg.1]]
    exact needsFrom_congr frameModel fs gs _ (by simpa [noCCalls] using hfs.2)
      (by simpa [noCCalls] using hgs.2) (by simpa [noData] using hdf.2) (by simpa [noData] using hdg.2) hr

/-- The linker's stack bound, from the frame and the callees of every function, is the program's
stack bound when no function has a data block. -/
theorem stackOf_eq (frameModel : FrameModel) (P : Lin.Prog) (hc : noCCalls P.funs = true)
    (hd : noData P.funs = true) :
    stackOf frameModel (P.funs.map fun f => (f.frame, callees f)) P.main = P.stackBytes frameModel := by
  unfold stackOf Lin.Prog.stackBytes Lin.needs
  rw [List.map_map]
  congr 1
  refine needsFrom_congr _ _ _ _ ?_ hc ?_ hd ?_
  · simp only [noCCalls, List.all_eq_true, List.mem_map]
    rintro _ ⟨f, -, rfl⟩ ins hins
    simp only [Function.comp, List.mem_map] at hins
    obtain ⟨_, -, rfl⟩ := hins
    rfl
  · simp [noData]
  simp only [List.map_map]
  apply List.map_congr_left
  intro f _
  simp only [Function.comp, Prod.mk.injEq, true_and]
  exact callees_calls _ _ _ _

/-! ## A module's object depends on its imports' signatures only -/

theorem mapM_congr {α β ε : Type} {f g : α → Except ε β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self,
      mapM_congr (l := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem importSigs_congr {s : Src} {sigs sigs' : String → Option Sig}
    (h : ∀ n ∈ s.imports, sigs n = sigs' n) : importSigs s sigs = importSigs s sigs' := by
  unfold importSigs
  exact mapM_congr fun n hn => by simp only [h n hn]

/-- A module's compile reads the signatures it is given only at the functions it imports: two
lookups that agree there give the same object, the same exports and the same refusal. So a change
of an imported function's body that keeps its signature gives the importing module the same
object bytes. -/
theorem compile_congr (T : Tgt) (o : Compile.Options) (s : Src) {sigs sigs' : String → Option Sig}
    (h : ∀ n ∈ s.imports, sigs n = sigs' n) : compile T o s sigs = compile T o s sigs' := by
  unfold compile
  rw [importSigs_congr h]

end Millipede.Mod

namespace Millipede

/-- The statement of `compile_sound` for the compiler that compiles a program module by module, as
the driver does, on x64 Linux, for every setting of the options, every assignment of functions to
modules and every set of further functions that the modules hold. -/
def Mod.compileModular_sound.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable),
    CompileSound.Statement (compileModular o modOf top extras) x64Linux

end Millipede
