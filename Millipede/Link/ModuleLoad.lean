module

public import Millipede.Link.ModuleView
public import Millipede.Object.ModuleInit

@[expose] public section

/-!
# The selected program of a module's view, loaded where the module's code is

The proofs about a module run the selected program of the module's view, in which each import is a
stub with no code and every symbol has the name the selector gave it. The module's code is that
program without the stubs, with its symbols renamed into the names of the module's objects. This
module shows that the selected program of the view is loaded wherever the module's code is: each
own function's symbol is assigned what its renamed symbol is assigned, and each stub's symbol the
address of its import.

It also states what a link gives the proof of a module's contract. `Part.Placed` says that the
link places the module's own functions at distinct addresses and that each import whose symbol
is defined meets its contract with a run that executes none of the module's code. `Part.AbiFor` says that each export
meets its contract with its open Lin meaning in every link that places the module so, and
`Part.exps_hold` reads off that each export meets its contract there.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The symbol assignment of a compiled module's view, under the assignment `symTab` of the
module's objects. -/
def Part.symAt (P : Part) (symTab : String → Option UInt64) (s : String) : Option UInt64 :=
  symTab (fwdOf P.s P.out s)

theorem Part.symAt_fnSym (P : Part) (symTab : String → Option UInt64) (g : Nat) :
    P.symAt symTab (Sel.fnSym g) = symTab (fwdOf P.s P.out (Sel.fnSym g)) := rfl

/-- The selected function of an import's stub has no code. -/
theorem Part.stubFn_entry (P : Part) (g : Nat) : (P.stubFn g).entry = [] := by
  have hc : (stubAt (P.out.imports.toArray[·]?) (·.frame) g).code = [] := by
    simp only [stubAt]; split <;> rfl
  simp only [Part.stubFn, Part.selV, X64.selector, hc, ↓reduceIte]

/-- The selected program of a compiled module's view is loaded wherever the module's code is. An
import's stub has no code, so it is loaded wherever its symbol is, and the assignment gives each
symbol of the view what its name among the module's objects is given. -/
theorem Part.selProg_loaded {P : Part} {symTab : String → Option UInt64} {mem : Memory}
    (hl : P.asm.Loaded symTab mem) :
    P.selProg.Loaded (P.symAt symTab) mem := by
  -- the module's code is the view's selected functions renamed by `fwdOf`
  have hl' := loaded_ren x64_renLaws (show (renP X64.SI.ren (fwdOf P.s P.out)
    { funs := P.sel.map (·.1), data := P.sel.flatMap (·.2), main := 0, bss := [] }).Loaded symTab mem
    from hl)
  refine ⟨fun f hf => ?_, fun d hd => hl'.2 d (by simpa [Part.selProg] using hd)⟩
  simp only [Part.selProg, List.mem_append, List.mem_map, List.mem_range] at hf
  rcases hf with ⟨g, hg, rfl⟩ | ⟨r, hr, rfl⟩
  · -- a stub has no code, so it is loaded at any address
    intro a _
    refine ⟨[], ?_, trivial⟩
    have hb : (P.stubFn g).blocks = [] := rfl
    simp only [Asm.Fn.bytes, Asm.Fn.resolve, Asm.Fn.code, P.stubFn_entry, hb, List.flatten_nil,
      List.append_nil, Asm.resolveAt]
    rfl
  · exact hl'.1 r.1 (List.mem_map_of_mem hr)

/-- What the proof of a compiled module's contract reads of the link around it, under the symbol
assignment `symTab` and the context `Ctx` (proof-only evidence). The module's own functions of
positive size sit at distinct addresses, and each import whose symbol is defined meets its contract
there with a run that executes none of the module's own code, so the module's machine run counts each call of an
import once. -/
structure Part.Placed (P : Part) (imps : List Export) (symTab : String → Option UInt64)
    (Ctx : Memory → Prop) : Prop where
  /-- the module's own functions sit at distinct addresses -/
  distinct : Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab)
  /-- each import whose symbol is defined meets its contract there with a run that executes none of
  the module's own code -/
  quiet : ∀ e ∈ imps, QuietHolds symTab Ctx
    (fun t => Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) t.regs.rip) e

/-- The functions of compiled module `P` meet the contract with their open Lin meanings under the
imports `imps`: each exported function, called by the System V call at its symbol in a context that
keeps the module's code loaded, in which the imports meet their contracts and which places the
module as `Part.Placed` says, returns what its open Lin call answers, within that call's clock plus
`P.cg j` instructions and within its signature's stack. -/
def Part.AbiFor (P : Part) (imps : List Export) : Prop :=
  ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j → P.ar j ≤ 6 →
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx → Restricts Ctx →
    (∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX) → (∀ e ∈ imps, Holds symTab Ctx e) →
    P.Placed imps symTab Ctx → ∀ a, symTab (P.name j) = some a →
      Meets Ctx (P.sig (imps.map (Export.imp P.k)) j fn) a
        (P.answers (imps.map (Export.imp P.k)) j) (P.cg j)

/-- Each export of compiled module `P` whose symbol is defined meets its contract, in a link that
places `P` as `Part.Placed` says and in which `P`'s imports meet theirs, when `P`'s functions meet
the contract with their open Lin meanings and its exports' arguments fit the registers. Each
export's precondition is its domain, on which its open call answers. -/
theorem Part.exps_hold {P : Part} {imps : List Export} (H : P.AbiFor imps)
    (har : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j ∧ P.ar j ≤ 6)
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} (hst : Stable Ctx) (hre : Restricts Ctx)
    (hl : ∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX) (himps : ∀ e ∈ imps, Holds symTab Ctx e)
    (hpl : P.Placed imps symTab Ctx) : ∀ e ∈ (moduleOf P imps).exps, Holds symTab Ctx e := by
  intro e he a ha
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
  obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
  have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨h0, h6⟩ := har j fn hj hex
  exact (H j fn hj hex h0 h6 symTab Ctx hst hre hl himps hpl a ha).spec rfl
    fun _ _ _ _ _ hd => Part.answers_of_dom hd

end Millipede.Comp.X64
