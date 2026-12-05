module

public import Millipede.Link.BuildISim
public import Millipede.Link.BuildISim.Stack

@[expose] public section

/-!
# A member's export from the open Lin call of its function

The compiled part of an own member of a module holds one function for the member, which a caller
in another module calls by the member's interface. That function realizes the member when its open
Lin call, with each import run in one step by the import's meaning, answers every entry of the
interface's contract with the member's result, within the steps of the member's body
(`LinRealizes`). The machine export of the function then meets the interface, because the link
proofs carry an open Lin call to the machine (`Part.exps_hold`, `lentAbi`).

`MemberExport.Statement` splits along that route into four pieces, stated of every member part
that the build accepts. `MemberFn.Statement` finds the member's function and its
recorded signature (piece P2a), `MemberLin.Statement` is the realization by the open Lin call
(piece P2c), `MemberIface.Statement` carries a realization within the interface's charge to the
machine export (piece P2d), and `PartBuilt.exportStack` bounds the recorded stack (piece P2e).
The first three are open.

## Theorem map

- `LinRealizes.bound`: a realization within one bound is one within any larger bound on the
  contract's entries.
- `Part.exp_mem`: an exported own function is among the part's machine exports.
- `memberExport_of_pieces`: `MemberExport.Statement` from the four pieces, with the member's
  declared cost (`ExportCostOk`) turning P2c's bound in body steps into the interface's charge.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The open Lin call of function `j` of the compiled part `P`, with the imports `I`, realizes the
meaning `sem` of the interface `x` within the clock bound `bound` (proof-only evidence). On every
entry that the interface's contract speaks of, the call at the entry's C argument words answers,
every answer's clock is within `bound`, and from a running world every answer holds the meaning's
result under the convention. -/
def LinRealizes (P : Part) (I : List Imp) (j : Nat) (x : IfaceConv)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World)
    (bound : Oracle → Env x.params → World → Nat) : Prop :=
  ∀ oracle ws rp h w vs env, IfaceEntry P.k x ws rp h vs env →
    (∃ o clk, P.answers I j oracle (x.cArgs ws rp) h w o clk) ∧
    ∀ o clk, P.answers I j oracle (x.cArgs ws rp) h w o clk → clk ≤ bound oracle env w ∧
      (w.halted = false → IfaceAnswers x (sem oracle env w) (ws.take x.words) rp h o)

/-- A realization within one bound is a realization within any bound at least as large on the
entries whose arguments meet the interface's precondition. -/
theorem LinRealizes.bound {P : Part} {I : List Imp} {j : Nat} {x : IfaceConv}
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World}
    {bound bound' : Oracle → Env x.params → World → Nat} (h : LinRealizes P I j x sem bound)
    (hle : ∀ oracle env w, x.decl.fsig.req env → bound oracle env w ≤ bound' oracle env w) :
    LinRealizes P I j x sem bound' := fun oracle ws rp hp w vs env he =>
  ⟨(h oracle ws rp hp w vs env he).1, fun o clk ha =>
    let r := (h oracle ws rp hp w vs env he).2 o clk ha
    ⟨Nat.le_trans r.1 (hle oracle env w he.req), r.2⟩⟩

/-- An exported own function of a compiled part is among the part's machine exports. -/
theorem Part.exp_mem {P : Part} (imps : List Export) {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true) :
    P.exp imps j fn ∈ (moduleOf P imps).exps := by
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter]
  exact ⟨(fn, j), ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using hj), hex⟩, rfl⟩

/-! ## The pieces -/

/-- Piece P2a: each export of a member part that the build accepts has an exported own function of
the export's name and a signature of that name recorded among the part's exports, whose shape the
function's machine export has. It is open. -/
def MemberFn.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → ∀ e ∈ m.exports, ∃ (j : Nat) (fn : Lin.Fn) (sg : Mod.Sig),
      P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧ P.name j = e.conv.decl.name ∧
      sg ∈ P.out.exports ∧ sg.name = e.conv.decl.name ∧
      ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn)

/-- Piece P2c: in a member part that the build accepts, when every member meets its obligations,
the open Lin call of the function of an export's name realizes the member's meaning within the
steps of the member's body, with each import charged its declared charge. The function is the
member's code that `Mod.addFn` compiles: the entry moves of the parameters, the body lowered by
signature and the exit stores. `memberLin_of_pieces` proves it from two open pieces, the
realization before the passes and the facts of the allocated view's placements. -/
def MemberLin.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      LinRealizes P (imps.map (Export.imp P.k)) j e.conv
        (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
        (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps)

/-- Piece P2d: in a member part that the build accepts, the machine export of an exported own
function of an export's name, whose open Lin call realizes a meaning of the export's interface
within the interface's charge, and whose recorded signature's stack, in whole words, is within the
interface's ceiling, meets the interface as an import of any module. It is open; `memberIface_at`
(Link/BuildISim/Iface.lean) proves it of each export from two open facts and the function's arity. -/
def MemberIface.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps →
    ∀ e ∈ m.exports,
    ∀ (sem : Oracle → Env e.conv.params → World → e.conv.decl.fsig.ret.carrier × World)
      (j : Nat) (fn : Lin.Fn) (sg : Mod.Sig),
      P.passes.p[j]? = some fn → P.exported j fn = true → P.name j = e.conv.decl.name →
      sg ∈ P.out.exports → sg.name = e.conv.decl.name →
      ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn) →
      LinRealizes P (imps.map (Export.imp P.k)) j e.conv sem
        (fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil) →
      8 * ((sg.stack - 1) / 8 + 1) ≤ e.conv.decl.stackCeil →
      ∀ k, ImpIface k e.conv sem e.conv.decl.callCost e.conv.decl.stackCeil ((P.exp imps j fn).imp k)

/-- `MemberExport.Statement` follows from its three open pieces and `PartBuilt.exportStack`. The member's function and recorded
signature come from P2a. The function's open Lin call realizes the member within its body's steps
(P2c), which the member's declared cost bounds by the interface's charge (`ExportCostOk`) at every
meaning of the imports that meets their postconditions, and the recorded stack is within the
member's static stack (P2e), which the export's ceiling covers. P2d then gives the interface. -/
theorem memberExport_of_pieces {o : Compile.Options} (hfn : MemberFn.Statement o)
    (hlin : MemberLin.Statement o) (hif : MemberIface.Statement o) :
    MemberExport.Statement o := by
  intro m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he hcost hstack
  obtain ⟨j, fn, sg, hj, hex, hn, hsg, hsn, hshape⟩ := hfn m sigs out P calleeSems imps hpart hc hroot hB hI e he
  obtain ⟨B, hBd, hcb⟩ := hcost
  -- the body's steps are within the interface's charge, so the realization is within it
  have hreal := (hlin m sigs out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn).bound
    (bound' := fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil)
    fun oracle env w hr => hcb oracle (calleeSems oracle) (hI.meets oracle) env w hr
  exact ⟨P.exp imps j fn, Part.exp_mem imps hj hex, hn,
    hif m sigs out P calleeSems imps hpart hc hroot hB hI e he _ j fn sg hj hex hn hsg hsn hshape hreal
      (Nat.le_trans (hB.exportStack hroot he hsg hsn) hstack),
    sg, hsg, hsn, hshape⟩

end Millipede.Comp.X64
