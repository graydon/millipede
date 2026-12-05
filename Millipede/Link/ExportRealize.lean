module

public import Millipede.Link.BuildIFactsHyp
public import Millipede.Link.SrcImps
public import Millipede.Compile.LowerSigSim

@[expose] public section

/-!
# Exports of a module compiled by interface realize their members

A module compiled by the body-free build calls each of its own members by signature, so the code
of a member must answer a call by signature as the member's meaning does. `SigFnRealizes` says
this of a function of a Lin program: called with the argument words of a call by signature, from
an environment that meets the member's precondition, its open run returns the meaning's result
within a bound, keeps the caller's memory outside the lent ranges and meets each import's
precondition. It is the counterpart for code of `SigHookSound`, which says the same of a hook.

The proof that every export of such a module realizes its interface splits in three statements,
each about the build `BuildIFacts` describes. `ImpSigHook.Statement` turns the imports' interfaces
(`ImpsIface`) into hooks that realize the imports' meanings (`ImpsSigHook`), before register
allocation. `OwnRealizes.Statement` says that each own member's function then realizes the
member's meaning within the steps of its body. `ExportMachine.Statement` carries a realization of
an export's function through register allocation, selection and the object to the machine export
that `ExportRealizes` speaks of. All three are open.

## Theorem map

`exportRealizes_of` is the headline: from the three statements, the library's safety and an
export's declared cost (`ExportCostOk`), the export realizes its interface. It weakens the bound of
`OwnRealizes.Statement` to the declared charge by `SigFnRealizes.mono`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- What the open call of function `g` of the Lin program `P` with imports `I` gives from the
argument words `vs`, memory `h`, world `w` and blocks `b` of a call by signature of convention `c`,
whose meaning gives `out` there. Every import it calls in a running world meets its precondition,
and it returns within `bound` with the meaning's world. In a running world it holds the meaning's
result under `c` and keeps every byte of its callers' blocks and lent blocks outside the lent
ranges `lent`. This is proof-only evidence. -/
structure SigFnAnswers (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (g : Nat) (c : SigConv)
    (r : Ty) (out : r.carrier × World) (bound : Nat) (lent : List (Nat × Nat)) (rp : UInt64)
    (vs : List UInt64) (h : Heap) (w : World) (b : Blocks) : Prop where
  /-- every import the run calls in a running world meets its precondition -/
  calls : CallsMeet Millipede.X64.costModel P I oracle (linEntry g (Frame.ofList vs) h w b)
  /-- the call returns within the bound, with the meaning's world, and in a running world with
  the meaning's result and the caller's bytes outside the lent ranges -/
  returns : ∃ o clk, OReturns Millipede.X64.costModel P I oracle g (Frame.ofList vs) h w b o clk ∧
    clk ≤ bound ∧ o.world = out.2 ∧
    (o.world.halted = false → SigRetAt c r out.1 rp ⟨o.rets, o.bytes, o.world⟩ ∧
      ∀ a, a < 2 ^ 64 → (∀ x ∈ lent, ¬ InR x.1 x.2 a) →
        (∃ blk ∈ b.saved ++ b.lent, InR blk.base.toNat blk.size a) →
        o.bytes (UInt64.ofNat a) = h (UInt64.ofNat a))

/-- Function `g` of the Lin program `P` with imports `I` realizes the meaning `sem` of a function
with parameters `ps`, result `r`, precondition `req` and convention `c`, within the bound `bound`:
from every running entry whose parameter words `ws` and memory hold an environment that meets
`req`, whose lent ranges are apart, whose running block is `g`'s own block and whose run keeps the
blocks apart, the call answers as the meaning does (`SigFnAnswers`). This is proof-only. -/
def SigFnRealizes (P : Lin.Prog) (I : ImpMap) (g : Nat) (c : SigConv) {ps : List Ty} {r : Ty}
    (req : Env ps → Prop) (sem : Oracle → Env ps → World → r.carrier × World)
    (bound : Oracle → Env ps → World → Nat) : Prop :=
  ∀ (oracle : Oracle) (penv : Env ps) (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World)
    (b : Blocks),
    ArgsHold c.wordParam h penv ws 0 → req penv → w.halted = false →
    Flat.RangesApart (sigLent c ps r ws rp) →
    b.cur.size = (P.funs[g]?.map (·.data)).getD 0 →
    OApartWhile Millipede.X64.costModel P I oracle (linEntry g (Frame.ofList (sigWords c ws rp)) h w b) →
    SigFnAnswers P I oracle g c r (sem oracle penv w) (bound oracle penv w) (sigLent c ps r ws rp) rp
      (sigWords c ws rp) h w b

/-- A function that realizes a meaning within a bound realizes it within every larger bound. -/
theorem SigFnRealizes.mono {P : Lin.Prog} {I : ImpMap} {g : Nat} {c : SigConv} {ps : List Ty}
    {r : Ty} {req : Env ps → Prop} {sem : Oracle → Env ps → World → r.carrier × World}
    {bound bound' : Oracle → Env ps → World → Nat} (h : SigFnRealizes P I g c req sem bound)
    (hb : ∀ oracle env w, req env → bound oracle env w ≤ bound' oracle env w) :
    SigFnRealizes P I g c req sem bound' := by
  intro oracle penv ws rp hp w b hA hreq hw hap hsz hsep
  obtain ⟨hcalls, o, clk, hret, hclk, hrest⟩ := h oracle penv ws rp hp w b hA hreq hw hap hsz hsep
  exact ⟨hcalls, o, clk, hret, Nat.le_trans hclk (hb oracle penv w hreq), hrest⟩

/-- The imports `Ib` of a module before register allocation, one for each interface of `xs` in
order, are hooks that realize the meanings `sems` within the interfaces' declared charges, at the
interfaces' conventions (`SigHookSound`). This is proof-only. -/
def ImpsSigHook : (xs : List IfaceConv) → (Oracle → FEnv (IfaceConv.sigs xs)) → List Imp → Prop
  | [], _, _ => True
  | x :: xs, sems, im :: Ib =>
    (∀ oracle, SigHookSound x.decl.conv x.decl.fsig.req
      (match sems oracle with | .cons f _ => f) x.decl.callCost (im.hook oracle)) ∧
    ImpsSigHook xs (fun oracle => match sems oracle with | .cons _ fs => fs) Ib
  | _ :: _, _, [] => False

/-- Every member of module `m` with a body meets its obligations at the meaning `calleeSems` of
the imports: from every environment that meets its precondition and every world, its body is safe
with each call read from the module's meaning. This is proof-only. -/
def OwnSafe (m : ModSrcI) (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) : Prop :=
  ∀ {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body n = some B →
    ∀ (oracle : Oracle) (env : Env s.params) (w : World), s.req env →
      B.body.safe oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen) env w

/-- The machine imports `imps` of a module built by the body-free build, which meet the imports'
interfaces at the meaning `calleeSems`, are, before register allocation, hooks that realize those
meanings within the declared charges. This is the bridge from `ImpIface` to `SigHookSound`; it is
open. -/
def ImpSigHook.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    imps.map (·.name) = P.out.imports.map (·.name) → ImpsIface P.k imps m.imports calleeSems →
    ImpsSigHook m.imports calleeSems (impsBefore P.passes.maps (imps.map (Export.imp P.k)))

/-- In a module built by the body-free build, whose imports before allocation `Ib` realize the
imports' meanings `calleeSems` (`ImpsSigHook`) and whose library is safe at them, the function
compiled for each member with a body realizes the member's meaning, called by signature at the
member's target convention, within the steps of the member's body at the module's meaning and
static bounds. The proof is by induction over the library, since a member's body calls only the
members before it, with `resolveOwn_step` sending each own call to its function; it is open. -/
def OwnRealizes.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (Ib : List Imp),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → ImpsSigHook m.imports calleeSems Ib →
    OwnSafe m calleeSems →
    ∀ {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s), m.own.body n = some B →
      SigFnRealizes (linP P) (Imp.ofList Ib) (L.linIdx n.idx) (L.targets.getD n.idx default).conv
        s.req (fun oracle => (m.own.sem oracle (calleeSems oracle)).get n)
        (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (L.hbOf n.idx) env w).steps)

/-- In a module built by the body-free build, with machine imports `imps` that meet the imports'
interfaces at `calleeSems`, an export whose function before allocation realizes its member's
meaning at the interface's convention within the declared charge, and whose member's stack is
within the declared stack, realizes its interface at the machine (`ExportRealizes`). The proof
goes through register allocation (`ModRun`), the entry of the C call (`Part.answers`,
`Part.answers_args`) and the lent memory of the export (`lentAbi`); it is open. -/
def ExportMachine.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → imps.map (·.name) = P.out.imports.map (·.name) →
    ImpsIface P.k imps m.imports calleeSems →
    ∀ e ∈ m.exports, m.stacks.get e.mem ≤ e.conv.decl.stackCeil →
      SigFnRealizes (linP P) (Imp.ofList (impsBefore P.passes.maps (imps.map (Export.imp P.k))))
        (L.linIdx e.mem.idx) e.conv.decl.conv e.conv.decl.fsig.req
        (fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem)
        (fun _ env _ => min (e.conv.decl.callCost.atArgs env) e.conv.decl.callCost.ceil) →
      ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem

/-- Every export of a module built by the body-free build realizes its interface at its member's
meaning, at every meaning of the imports that meets their postconditions and every machine imports
that meet the imports' interfaces there, when the library is safe, the member runs within its
declared charge and its stack is within the declared stack. This is the export conjunct of
`ModuleSimI`, with the library's safety (`OwnSafe`) in place of the export's own.

The imports become hooks (`ImpSigHook.Statement`), under which the export's function realizes its
member within the steps of its body (`OwnRealizes.Statement`). The declared cost bounds those steps
(`ExportCostOk`), and the machine step (`ExportMachine.Statement`) gives the machine export. -/
theorem exportRealizes_of (hown : OwnRealizes.Statement) (hmach : ExportMachine.Statement)
    (hhook : ImpSigHook.Statement) {o : Compile.Options} {m : ModSrcI}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} {P : Part} {L : BuildILayout m.ownSigs}
    (F : BuildIFacts o m sigs out P L) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hmeets : ∀ oracle, (calleeSems oracle).Meets m.posts)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    (hI : ImpsIface P.k imps m.imports calleeSems) (hsafe : OwnSafe m calleeSems) :
    ∀ e ∈ m.exports, ExportCostOk m e → m.stacks.get e.mem ≤ e.conv.decl.stackCeil →
      ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem := by
  intro e he hcost hstack
  obtain ⟨B, hB, hc⟩ := hcost
  -- the export's function realizes its member within the steps of its body
  have hR := hown o m sigs out P L F calleeSems _ hmeets (hhook o m sigs out P L F calleeSems imps hnames hI)
    hsafe e.mem B hB
  obtain ⟨htg, hhb⟩ := F.exportTarget e he
  rw [htg, hhb] at hR
  -- the declared cost bounds those steps, and the machine step gives the machine export
  exact hmach o m sigs out P L F calleeSems imps hmeets hnames hI e he hstack
    (hR.mono fun oracle env w hreq => hc oracle (calleeSems oracle) (hmeets oracle) env w hreq)

end Millipede.Comp.X64
