module

public import Millipede.Link.OwnRealize
public import Millipede.Link.OwnRealizeMem
public import Millipede.Link.OwnImps

@[expose] public section

/-!
# Own members as units, composed in library order

A module's own call is reasoned about exactly as a call of an import: the call is lowered by the
callee's signature, and the open run takes it in one step by an `Imp` that realizes the callee's
meaning as a hook (`SigHookSound`). Each member with a body is then a unit whose imports are the
module's imports and the members after it in the library, which are the only members its body
calls (`FLib.body_callee_idx`). The unit's map of imports (`unitImps`) puts the module's imports at
the first numbers and the later members' `Imp`s at their functions' numbers, so the open semantics
never enters a later member's code, and `unresolved_orun_linked` shows that the open run is then the
same in the table before and after own calls are resolved.

Two statements are open. `OwnUnit.Statement` is the per-unit claim, of the same shape as an
export's: a member's function realizes its member when every callee is such a hook. It needs the
lift of the open Flat run of the member's code to the Lin call with the unit's map of imports,
through `ImpsMatch` and `Lin.orel_run`, beside the callee's side that `fnSigWord_sim` and
`fnSigMem_sim` prove. `OwnCompose.Statement` composes the units as `linkComposeI` composes modules:
at the machine, where a callee's contract leaves its stack bytes unspecified and so does not depend
on where its block is placed, each member's function realizes the member's interface once the
later members' functions do, and that gives the `Imp` of each member and every export's contract.

Theorem map:
- `unitImps_lt`: below the number of the module's imports, the unit's map is the imports'.
- `ownHooksAfter_mono`: a map whose members' hooks cover every member after one member covers every
  member after a later one.
- `exportRealizes_of_units`: every export realizes its interface from `OwnUnit.Statement`,
  `OwnCompose.Statement` and `ImpSigHook.Statement`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- The map of imports of a unit of a module: the module's imports `Ib` before register allocation
at the first numbers, and above them the `Imp` that `ownImp` gives a function number, which stands
for an own member's function. This is data. -/
def unitImps (Ib : List Imp) (ownImp : Nat → Option Imp) : ImpMap :=
  fun g => if g < Ib.length then Ib[g]? else ownImp g

/-- Below the number of the module's imports, the unit's map is the imports'. -/
theorem unitImps_lt {Ib : List Imp} {ownImp : Nat → Option Imp} {g : Nat} (hg : g < Ib.length) :
    unitImps Ib ownImp g = Imp.ofList Ib g := by
  simp [unitImps, hg]

/-- Every member with a body after member `n` of module `m`, in the library order, has at its
function's number in the Lin view of layout `L` an `Imp` of `ownImp` whose hook realizes the
member's meaning at `calleeSems` within the member's charge, at the member's target convention
(`SigHookSound`). An import is called by the same rule (`ImpsSigHook`). This is proof-only. -/
def OwnHooksAfter (m : ModSrcI) (L : BuildILayout m.ownSigs)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (ownImp : Nat → Option Imp) (n : Nat) :
    Prop :=
  ∀ {s' : FSig} (n' : FMem s' m.ownSigs) (B' : BodyAt m.ownSigs s'), n < n'.idx →
    m.own.body n' = some B' → ∃ im, ownImp (L.linIdx n'.idx) = some im ∧
      ∀ oracle, SigHookSound (L.targets.getD n'.idx default).conv s'.req
        ((m.own.sem oracle (calleeSems oracle)).get n') (m.costs.get n') (im.hook oracle)

/-- Hooks for every member after member `n` are hooks for every member after a later member. -/
theorem ownHooksAfter_mono {m : ModSrcI} {L : BuildILayout m.ownSigs}
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {ownImp : Nat → Option Imp} {n n' : Nat}
    (h : OwnHooksAfter m L calleeSems ownImp n) (hle : n ≤ n') : OwnHooksAfter m L calleeSems ownImp n' :=
  fun c B hlt hB => h c B (by omega) hB

/-- The unit of a member: in a module built by the body-free build, whose imports before allocation
realize their meanings as hooks (`ImpsSigHook`) and whose library is safe, the function of member
`n`, whose body is `B`, realizes the member's meaning within the steps of its body, called by
signature at the member's target convention, in the open run whose map of imports holds the
module's imports and an `Imp` for every later member that realizes it as a hook (`OwnHooksAfter`).
It is the claim an export's function meets, with the later members as further imports. It is open:
its proof lifts the open Flat run of the member's entry and body (`fnSigWord_sim`, `fnSigMem_sim`),
in which every call runs as its hook by `lowerM_soundR`, to the Lin call with the unit's map of
imports through `ImpsMatch` and `Lin.orel_run`, using `unresolved_orun_linked` and
`resolveOwn_ostep` to pass from the table the code was hoisted into to the resolved Lin view. -/
def OwnUnit.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (Ib : List Imp),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → ImpsSigHook m.imports calleeSems Ib →
    OwnSafe m calleeSems →
    ∀ (ownImp : Nat → Option Imp) {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s),
      m.own.body n = some B → OwnHooksAfter m L calleeSems ownImp n.idx →
      SigFnRealizes (linP P) (unitImps Ib ownImp) (L.linIdx n.idx) (L.targets.getD n.idx default).conv
        s.req (fun oracle => (m.own.sem oracle (calleeSems oracle)).get n)
        (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (L.hbOf n.idx) env w).steps)

/-- The composition of a module's units in library order, as `linkComposeI` composes modules in
link order: in a module built by the body-free build, with machine imports `imps` that meet the
imports' interfaces at `calleeSems`, a safe library, and every unit realizing its member
(`OwnUnit.Statement`'s conclusion for this module), every export whose declared cost and stack cover
its member realizes its interface at the machine. The proof goes down the library from its last
member: each member's machine function meets the member's contract once the later members' do,
because at the machine a callee's contract leaves its stack bytes unspecified and so holds wherever
the callee's block is placed; that contract gives the `Imp` of the member that discharges the
earlier members' `OwnHooksAfter`, and an export's machine function is its member's. It is open, as
the machine step for one function (`ExportMachine.Statement`) is. -/
def OwnCompose.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (L : BuildILayout m.ownSigs), BuildIFacts o m sigs out P L →
  ∀ (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → imps.map (·.name) = P.out.imports.map (·.name) →
    ImpsIface P.k imps m.imports calleeSems → OwnSafe m calleeSems →
    (∀ (ownImp : Nat → Option Imp) {s : FSig} (n : FMem s m.ownSigs) (B : BodyAt m.ownSigs s),
      m.own.body n = some B → OwnHooksAfter m L calleeSems ownImp n.idx →
      SigFnRealizes (linP P) (unitImps (impsBefore P.passes.maps (imps.map (Export.imp P.k))) ownImp)
        (L.linIdx n.idx) (L.targets.getD n.idx default).conv
        s.req (fun oracle => (m.own.sem oracle (calleeSems oracle)).get n)
        (fun oracle env w => (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
          Millipede.X64.costModel (m.costs.pull B.fnRen) (L.hbOf n.idx) env w).steps)) →
    ∀ e ∈ m.exports, ExportCostOk m e → m.stacks.get e.mem ≤ e.conv.decl.stackCeil →
      ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem

/-- Every export of a module built by the body-free build realizes its interface at its member's
meaning, when the imports become hooks (`ImpSigHook.Statement`), every unit realizes its member
(`OwnUnit.Statement`) and the units compose (`OwnCompose.Statement`). It is the route of
`exportRealizes_of` with own calls reasoned about as import calls. -/
theorem exportRealizes_of_units (hunit : OwnUnit.Statement) (hcomp : OwnCompose.Statement)
    (hhook : ImpSigHook.Statement) {o : Compile.Options} {m : ModSrcI}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} {P : Part} {L : BuildILayout m.ownSigs}
    (F : BuildIFacts o m sigs out P L) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hmeets : ∀ oracle, (calleeSems oracle).Meets m.posts)
    (hnames : imps.map (·.name) = P.out.imports.map (·.name))
    (hI : ImpsIface P.k imps m.imports calleeSems) (hsafe : OwnSafe m calleeSems) :
    ∀ e ∈ m.exports, ExportCostOk m e → m.stacks.get e.mem ≤ e.conv.decl.stackCeil →
      ExportRealizes P imps e.conv fun oracle => (m.own.sem oracle (calleeSems oracle)).get e.mem :=
  hcomp o m sigs out P L F calleeSems imps hmeets hnames hI hsafe
    (hunit o m sigs out P L F calleeSems _ hmeets (hhook o m sigs out P L F calleeSems imps hnames hI) hsafe)

end Millipede.Comp.X64
