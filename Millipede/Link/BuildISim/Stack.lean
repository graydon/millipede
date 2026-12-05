module

public import Millipede.Link.IfaceImp

@[expose] public section

/-!
# The stack bounds of a compiled part against its source

A compiled part records the stack of each export in its signature, as the open bound of the
exported function over the stacks its imports' signatures record (`Mod.stacksOf`), and the link
reserves for the entry function its open bound (`openBound`). The source counts the same stack
statically: a member's call by `Exp.callStack` under the imports' declared stacks (`ModSrcI.stacks`)
and a root by `LibRootI.stackBound`. `ExportStack.Statement` and `RootStack.Statement` say that the
compiled bound is within the static one. They feed `MemberExport.Statement`, whose exports meet their
interfaces' stack ceilings, and `RootPart.Statement`, whose root runs within the stack its programs
declare.

Both compare the frame the register allocator lays out with the source's count of slots, data and
calls, under the x64 frame model with the part's preserved registers. No theorem relates the two
layouts, and both statements are open.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The stack that the compiled part of an own member records for the member's export, rounded up to
whole words as an import counts it (`Export.imp`), is within the member's static stack
(`ModSrcI.stacks`, which is `Exp.callStack` under the imports' declared stacks). It is open. -/
def ExportStack.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ∀ e ∈ m.exports, ∀ sg ∈ P.out.exports, sg.name = e.conv.decl.name →
      8 * ((sg.stack - 1) / 8 + 1) ≤ m.stacks.get e.mem

/-- The open stack bound of the entry function of the compiled part of a module's root, with machine
imports that stand for the module's imports (`ImpsAt`, whose stacks are within the interfaces'
declared stacks), is within the root's static stack bound (`LibRootI.stackBound`) under the module's
stacks. It is open. -/
def RootStack.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export) (r : LibRootI m.ownSigs),
    m.IsPart → m.cImports = [] → m.root = some r → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps →
    openBound P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (viewP P.out P.passes).main ≤
      r.stackBound x64Linux.frameModel m.stacks

end Millipede.Comp.X64
