module

public import Millipede.Link.Iface
public import Millipede.Core.LibProgram
public import Millipede.Core.LibMap

@[expose] public section

/-!
# A module's sources by interface, and an export that meets its interface

A module compiled without its imports' bodies is described by `ModSrcI`: its own functions form a
library over its imports' signatures (`FLib`), each import is known by its interface and the split
of its result (`IfaceConv`), and each export names a member of the library with the interface the
module publishes for it (`ExportI`). The meaning of the module's functions is the library's meaning
`FLib.sem` at a function environment for the imports, and the module's theorems hold at every
environment that meets the imports' postconditions (`FEnv.Meets`).

An export meets its interface (`ExportIfaceOk`) when, at every such environment, the member's meaning
leaves a halted world unchanged and meets the interface's postcondition from every world whose arguments
meet its precondition, and its body runs within the charge and the stack bytes that the interface
declares. A module's own functions are charged under its imports' declared charges
(`ModSrcI.costs`) and stack bytes (`ModSrcI.stacks`). A module with no imports has one environment, and there the
member's meaning is the meaning of the member's closed body, which `mp def` proves equal to its
`f.exp` (`f.close_eq`) and describes by `f.exp_denote`.

## Theorem map

- `FLib.sem_halts`: a library's meaning leaves halted worlds unchanged when its imports' meanings
  do, from `Exp.denote_halted`.
- `FLib.sem_get_closure`: a library without imports means at each member what the member's closed
  body means, from `FLib.closure_sem` and `Closure.sem_get`.
- `ExportIfaceOk.of_closed`: an export of a module without imports meets its interface when its
  member's closed body is a term whose meaning meets the postcondition and it runs within the
  declared bounds, from the two above.
-/

namespace Millipede.Comp.X64

/-- A meaning meets interface `d` when it leaves a halted world unchanged and, from any world
with arguments that meet `d`'s precondition, gives a result that meets `d`'s postcondition. This is
proof-only. -/
structure FnMeets (d : IfaceDecl) (sem : Env d.fsig.params → World → d.fsig.ret.carrier × World) :
    Prop where
  /-- a halted world stays as it is -/
  halts : ∀ env w, w.halted = true → (sem env w).2 = w
  /-- a call on the precondition from any world meets the postcondition -/
  post : ∀ env w, d.fsig.req env → d.post env w (sem env w)

/-! ## Declared bounds -/

/-- The stack bytes used by the calls inside `e` beyond the frame and own data of the activation
that runs `e`, as `Exp.ownStackBytes` counts them, with each call by signature counting the bytes
that `stacks` gives its callee. A callee called by signature keeps its own data in its own stack,
which its declared bytes include. -/
def _root_.Millipede.Exp.ownStackBytesSig {fnSigs : List FSig} (frameModel : FrameModel) (stacks : StackEnv fnSigs) :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ e₁ e₂ => max (e₁.ownStackBytesSig frameModel stacks) (e₂.ownStackBytesSig frameModel stacks)
  | _, _, .ite _ e₁ e₂ => max (e₁.ownStackBytesSig frameModel stacks) (e₂.ownStackBytesSig frameModel stacks)
  | _, _, .prim _ _ => 0
  | _, _, .callB (ps := ps) (r := r) _ body _ =>
    frameModel.frame (frameWords (calleeWords body)) +
      8 * ((8 * ps.length + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ _ eE eO => max (eE.ownStackBytesSig frameModel stacks) (eO.ownStackBytesSig frameModel stacks)
  | _, _, .ext sig _ => sig.cStack
  | _, _, .extMut sig _ k => max sig.cStack (k.ownStackBytesSig frameModel stacks)
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .case _ _ eP eQ => max (eP.ownStackBytesSig frameModel stacks) (eQ.ownStackBytesSig frameModel stacks)
  | _, _, .put _ _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .take (dflt := _) _ _ k => k.ownStackBytesSig frameModel stacks
  | _, _, .borrowShr _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .borrowMut _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .borrowMut2 _ body k => max (body.ownStackBytesSig frameModel stacks) (k.ownStackBytesSig frameModel stacks)
  | _, _, .callRefB (r := r) _ _ body args k =>
    max (frameModel.frame (frameWords (calleeWords body)) +
        8 * ((args.ptrBytes + 8 + r.size + body.ownData + 7) / 8) + body.ownStackBytesSig frameModel stacks)
      (k.ownStackBytesSig frameModel stacks)
  | _, _, .call m _ => stacks.get m
  | _, _, .callRef m _ k => max (stacks.get m) (k.ownStackBytesSig frameModel stacks)
  | _, _, .guard _ => 0
  | _, _, .loop _ _ _ c body k =>
    max (max (c.ownStackBytesSig frameModel stacks) (body.ownStackBytesSig frameModel stacks))
      (k.ownStackBytesSig frameModel stacks)

/-- The stack bytes of one call of a function of signature `s` with body `b`, when the calls inside
`b` by signature use `stacks`: its frame, its own block rounded up to whole words, which holds at
most two words per parameter, the address of the result and the body's own data, and the calls
inside it. The caller holds the arguments and the result in its own data. -/
def _root_.Millipede.Exp.callStack {fnSigs : List FSig} {s : FSig} (frameModel : FrameModel) (stacks : StackEnv fnSigs)
    (b : Exp fnSigs s.params s.ret) : Nat :=
  frameModel.frame (frameWords (calleeWords b)) +
    8 * ((16 * s.params.length + 8 + b.ownData + 7) / 8) + b.ownStackBytesSig frameModel stacks

/-- The stack bytes of each member of `fnSigs` read through the renaming `fnRen` into `fnSigs'`. -/
def _root_.Millipede.StackEnv.pull {fnSigs' : List FSig} (stacks : StackEnv fnSigs') :
    {fnSigs : List FSig} → FRen fnSigs fnSigs' → StackEnv fnSigs
  | _, .nil => .nil
  | _, .cons m fnRen => .cons (stacks.get m) (stacks.pull fnRen)

/-- The stack bytes of one call of each member of a library (`Exp.callStack`), under the stack bytes
of the members before it and of the imports' `stacks`. -/
def _root_.Millipede.FLib.stacks {importSigs : List FSig} (frameModel : FrameModel) :
    {fnSigs : List FSig} → FLib importSigs fnSigs → StackEnv importSigs → StackEnv fnSigs
  | _, .nil, stacks => stacks
  | _, .cons L _ _ fnRen b, stacks => .cons (b.callStack frameModel ((L.stacks frameModel stacks).pull fnRen))
      (L.stacks frameModel stacks)

/-- The charge for one call of each function of module `m`, under the x64 cost model: each import's
declared charge (`IfaceConv.costs`) and each own member's static bound under them (`FLib.cost`). -/
def _root_.Millipede.ModSrcI.costs (m : ModSrcI) : CostEnv m.ownSigs :=
  m.own.cost Millipede.X64.costModel (IfaceConv.costs m.imports)

/-- The stack bytes of one call of each function of module `m`, under the x64 frame model: each
import's declared bytes (`IfaceConv.stacks`) and each own member's under them (`FLib.stacks`). -/
def _root_.Millipede.ModSrcI.stacks (m : ModSrcI) : StackEnv m.ownSigs :=
  m.own.stacks x64Linux.frameModel (IfaceConv.stacks m.imports)

/-- The member of export `e` of module `m` runs within the charge its interface declares: it is
one of the module's bodies, and at every meaning of the imports that meets their postconditions,
from arguments that meet the precondition, the body's instrumented run, with each import charged
its declared charge and each own member its static bound, takes at most the declared charge at the
arguments and its ceiling. This is proof-only. -/
def ExportCostOk (m : ModSrcI) (e : ExportI m.ownSigs) : Prop :=
  ∃ B, m.own.body e.mem = some B ∧
    ∀ (oracle : Oracle) (calleeSems : FEnv (IfaceConv.sigs m.imports)), calleeSems.Meets m.posts →
      ∀ env w, e.conv.decl.fsig.req env →
        (B.body.exec oracle ((m.own.sem oracle calleeSems).pull B.fnRen) Millipede.X64.costModel
          (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps ≤
          min (e.conv.decl.charge.atArgs env) e.conv.decl.charge.ceil

/-- Export `e` of module `m` meets its interface (proof-only evidence): at every oracle and every
environment of the imports that meets their postconditions its member's meaning meets the
interface, and its member runs within the declared charge and stack. -/
structure ExportIfaceOk (m : ModSrcI) (e : ExportI m.ownSigs) : Prop where
  /-- the member's meaning meets the interface -/
  meets : ∀ (oracle : Oracle) (calleeSems : FEnv (IfaceConv.sigs m.imports)), calleeSems.Meets m.posts →
    FnMeets e.conv.decl ((m.own.sem oracle calleeSems).get e.mem)
  /-- the member runs within the declared charge -/
  cost : ExportCostOk m e
  /-- the member's stack bytes per call are within the declared bytes -/
  stack : m.stacks.get e.mem ≤ e.conv.decl.stackCeil

/-- An environment read through a renaming leaves a halted world unchanged when the environment
does. -/
theorem _root_.Millipede.FEnv.Halts.pull {fnSigs' : List FSig} {calleeSems : FEnv fnSigs'} (h : calleeSems.Halts) :
    {fnSigs : List FSig} → (fnRen : FRen fnSigs fnSigs') → (calleeSems.pull fnRen).Halts
  | _, .nil => trivial
  | _, .cons m fnRen => ⟨h.get m, FEnv.Halts.pull h fnRen⟩

/-- A library's meaning leaves a halted world unchanged at each member when its imports' meanings
do, because each body's meaning does (`Exp.denote_halted`). -/
theorem _root_.Millipede.FLib.sem_halts (oracle : Oracle) {importSigs : List FSig} {calleeSems : FEnv importSigs}
    (h : calleeSems.Halts) : {fnSigs : List FSig} → (L : FLib importSigs fnSigs) →
    (L.sem oracle calleeSems).Halts
  | _, .nil => h
  | _, .cons L _ _ ρ b =>
    ⟨fun env w hw => Exp.denote_halted oracle ((FLib.sem_halts oracle h L).pull ρ) b env w hw,
      FLib.sem_halts oracle h L⟩

/-- A library without imports means at each member what the member's closed body means. -/
theorem _root_.Millipede.FLib.sem_get_closure (oracle : Oracle) {fnSigs : List FSig} (L : FLib [] fnSigs) {s : FSig}
    (m : FMem s fnSigs) :
    (L.sem oracle .nil).get m = fun env w => (L.closure.body m).denote oracle .nil env w := by
  rw [← FLib.closure_sem, Closure.sem_get]

/-- An export meets its interface when, at every import environment, its member means what a closed
term `exp` means and `exp`'s meaning meets the interface's postcondition. A module without imports
has this form by `FLib.sem_get_closure`, with `exp` the member's closed body. A closed term leaves a
halted world unchanged, so the postcondition is all that is asked. -/
theorem ExportIfaceOk.of_closed {m : ModSrcI} (e : ExportI m.ownSigs)
    (exp : Exp [] e.conv.decl.fsig.params e.conv.decl.fsig.ret)
    (hsem : ∀ oracle calleeSems, (m.own.sem oracle calleeSems).get e.mem =
      fun env w => exp.denote oracle .nil env w)
    (hpost : ∀ oracle env w, e.conv.decl.fsig.req env →
      e.conv.decl.post env w (exp.denote oracle .nil env w))
    (hcost : ExportCostOk m e) (hstack : m.stacks.get e.mem ≤ e.conv.decl.stackCeil) :
    ExportIfaceOk m e := by
  refine ⟨fun oracle calleeSems _ => ?_, hcost, hstack⟩
  rw [hsem oracle calleeSems]
  exact ⟨fun env w hw => Exp.denote_halted oracle FEnv.halts_nil exp env w hw,
    fun env w hr => hpost oracle env w hr⟩

end Millipede.Comp.X64
