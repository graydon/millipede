module

public import Millipede.Link.BuildISim.Placed
public import Millipede.Link.EntryStart
public import Millipede.Link.LinkCompiled
public import Millipede.Link.ModuleAbi

@[expose] public section

/-!
# The stack bounds of a compiled part against its source

A compiled part records the stack of each function in its signature, as the function's need over
the stacks its imports' signatures record (`Mod.stacksOf`). The source counts stack statically: a
member's call by `Exp.callStack` under the imports' declared stacks (`ModSrcI.stacks`) and a root
by `LibRootI.stackBound`. No theorem relates the register allocator's frames to that count, so
`Mod.buildPart` compares the two numbers for each function (`Mod.StackLimits.check`) and refuses the part
when the compiled one is larger. The theorems here read that check.

## Theorem map

- `PartBuilt.exportStack`: a member part's export, rounded up to whole words, uses at most its
  member's static stack, from the check. It feeds `MemberExport.Statement`.
- `PartBuilt.rootStack`: the open stack bound of a root part's entry function is within the root's
  static bound, from the check and `Part.sig_stack_le`. It feeds `RootPart.Statement`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The stack that the compiled part of an own member records for the member's export, rounded up to
whole words as an import counts it (`Export.imp`), is within the member's static stack
(`ModSrcI.stacks`), because the build checks it. -/
theorem PartBuilt.exportStack {o : Compile.Options} {m : ModSrcI}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m out P) (hr : m.root = none)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) {sg : Mod.Sig} (hsg : sg ∈ P.out.exports)
    (hn : sg.name = e.conv.decl.name) : 8 * ((sg.stack - 1) / 8 + 1) ≤ m.stacks.get e.mem := by
  refine Nat.le_trans (B.stack (sg.name, _, min (m.stacks.get e.mem) e.conv.decl.stackCeil) ?_)
    (Nat.min_le_left _ _)
  simp only [Mod.stackLimits, Mod.StackLimits.checks, hr, Option.toList_none, List.flatMap_nil,
    List.nil_append, List.flatMap_map]
  exact List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨sg, List.mem_filter.2 ⟨B.out ▸ hsg, by simp [hn]⟩, rfl⟩⟩

/-- The open stack bound of the entry function of the compiled part of a module's root, with machine
imports that stand for the module's imports (`ImpsAt`), is within the root's static stack bound
(`LibRootI.stackBound`) under the module's stacks. The bound is at most the entry function's
recorded stack, since each import's stack is within its signature's (`Part.sig_stack_le`), and the
build checks the recorded stack against the root's bound. -/
theorem PartBuilt.rootStack {o : Compile.Options} {m : ModSrcI}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m out P) {r : LibRootI m.ownSigs}
    (hr : m.root = some r) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (hI : ImpsAt m P calleeSems imps) :
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤
      r.stackBound x64Linux.frameModel m.stacks := by
  have M := B.compiled.run
  have htop : P.s.top.isSome = true := by rw [B.top, hr]; rfl
  obtain ⟨fn, hfn⟩ := Part.top_fn M htop
  -- the entry function's recorded signature
  have hlen : P.out.exports.length = P.passes.p.length := by
    rw [← Part.sel_length B.compiled]; exact (length_mapM_ok B.compiled.sel).trans List.length_zipIdx
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.exports[P.s.fns.length]? = some sg :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hfn).1)⟩
  have hbound := (Part.sig_stack_le M (by simpa using congrArg List.length hI.names) hI.shapes
    (fn := fn) hsg).1
  -- the build's check of that signature
  have hcheck := B.stack (sg.name, sg.stack, r.stackBound x64Linux.frameModel m.stacks) (by
    simp only [Mod.stackLimits, Mod.StackLimits.checks, hr, Option.toList_some, List.flatMap_singleton,
      List.flatMap_nil, List.append_nil]
    exact List.mem_map.2 ⟨sg, B.out ▸ List.mem_of_getElem? hsg, rfl⟩)
  rw [Part.view_main M htop]
  exact Nat.le_trans hbound hcheck

end Millipede.Comp.X64
