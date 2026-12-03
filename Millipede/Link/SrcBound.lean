module

public import Millipede.Link.SrcLink

@[expose] public section

/-!
# The stack and step bounds of an import

A Core call of a function charges the callee's frame, which holds its parameters and slots, its own
block, which holds its saved parameters, its result and its body's own data, and the stack of the
calls inside the callee's body. An importing module's source program makes that
charge for every call of an import, so the linked program keeps the stack bound of the importer's
source when each import's declared stack is within it. `ImpStack` states that an import's declared
stack is within the Core charge of the function it compiles, and `ExportStack.Statement` states
that every compiled slot-word export meets it when its own imports do. The block is part of the
charge because a compiled export's declared stack includes the block of its own function.

`exportStack` (Millipede/Link/SrcStack.lean) proves `ExportStack.Statement`.

A Core call of a function also charges the steps of the callee's body, on top of the call's own
charge. The import contract `ImpSrc` holds the matching bound on an import's cost (`ImpCost`), which
`exportCost` (Millipede/Link/SrcLink.lean) proves for every compiled slot-word export.
-/

namespace Millipede.Comp.X64

/-- The stack that a Core call of `fn` charges under the frame model `frameModel` when every
activation keeps its data in its own block: the callee's frame, holding its parameters and slots,
its block in whole words, holding its saved parameter words, a result pointer, its result and its
body's own data, and the calls inside its body, as `Exp.ownStackBytes` charges a call with a
body. -/
def _root_.Millipede.FnDef.coreStack (fn : FnDef) (frameModel : FrameModel) : Nat :=
  frameModel.frame (frameWords (calleeWords fn.body)) +
    8 * ((8 * fn.params.length + 8 + fn.ret.size + fn.body.ownData + 7) / 8) +
    fn.body.ownStackBytes frameModel

/-- The declared stack of the import `im` is within the stack that a Core call of `fn` charges
under the x64 Linux frame model, so the importer's source bound covers each call of it. This is
proof-only evidence. -/
def ImpStack (fn : FnDef) (im : Imp) : Prop := im.stack ≤ fn.coreStack x64Linux.frameModel

/-- Every import `g` of a module, with signature `sigs[g]`, has its declared stack within the Core
charge of the added function of `extras` that the signature names. This is proof-only evidence. -/
def ImpsStack (extras : FnTable) (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg →
    ∃ fn, extras.get? sg.name = some fn ∧ ImpStack fn im

/-- Every compiled export whose parameters are words in frame slots, whose module's imports have
their declared stacks within their Core functions' charges, declares a stack within its own Core
function's charge, block included. The export's declared stack is its open bound `needsOpen`,
which counts its function's frame, its block and its deepest callee, and the module's imports,
which are the exports the link gives it, enter that bound with their declared stacks. -/
def ExportStack.Statement : Prop :=
  ∀ (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap)
    (imps : List Export) (fn : Lin.Fn),
    x.Ok k src entry → src.SlotWords → imps.length = x.part.base →
    ImpsStack x.extras x.part.out.imports (imps.map (Export.imp x.part.k)) →
    x.part.passes.p[x.j]? = some fn →
    ImpStack src.fn (Export.imp k (x.part.exp imps x.j fn))

end Millipede.Comp.X64
