module

public import Millipede.Link.BuildISim.Member

@[expose] public section

/-!
# The open Flat run of a member's compiled body

A member part compiles one function for its member, and `MemberRun.Statement` says that the open
Flat run of that function's statement realizes the member's meaning within the steps of the
member's source body. The run starts from a frame that holds the C argument words, in order, in the
slots from `Flat.FR` on and zero elsewhere (`memberArgFrame`). Because the entry map of a compiled
member is part of the x64 entry map of its type, which pins argument word `j` from slot `FR + j` to
C's argument register `j`, this frame is related to every allocated frame that holds the words in
their registers.

`MemberRun.Statement` splits along that route into two pieces. `MemberFrame.Statement` relates the
argument frame to the allocated frame. `MemberEnds.Statement` says that the open Flat run from the
argument frame reaches an end (`MemberEnd`): the world has halted, or the body has finished with
only the pending return left, within the source body's steps and holding the member's result.
Two open pieces feed `MemberEnds.Statement`: `CalleeHooks.Statement` hooks each call of the body by
the import of its callee's name, and `MemberOpt.Statement` gives the compiled body, optimised or
not, the source member's result within the source body's steps.

## Theorem map

- `memberRun_of_pieces`: `MemberRun.Statement` from `MemberFrame.Statement` and
  `MemberEnds.Statement`, by `ReachLG.onextN`, which turns the reach of `MemberEnds` into an open
  Flat run (`OpenEndsAt`) whose end equals the reached state up to the clock.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The frame in which a member's compiled function starts: argument word `i` of `vs` in slot
`Flat.FR + i`, and zero in every other slot. This is data. -/
def memberArgFrame (vs : List UInt64) : Flat.Frame :=
  fun y => if Flat.FR ≤ y then vs[y - Flat.FR]?.getD 0 else 0

/-- Piece P2c-run-frame: in a member part that the build accepts, the entry map of the function of
an export's name relates the argument frame of the C argument words (`memberArgFrame`) to every
frame that holds those words in their argument registers, and the argument frame is zero in every
slot that the function zeroes at its entry. It follows from the build's check that the function's
entry map lies in the x64 entry map of its type (`fitsSig`). It is open. -/
def MemberFrame.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ∀ e ∈ m.exports, ∀ j fn, P.passes.p[j]? = some fn → P.name j = e.conv.decl.name →
      ∀ ws rp h vs env, IfaceEntry P.k e.conv ws rp h vs env →
      ∀ f, ArgsAt P.k (e.conv.cArgs ws rp) f →
        RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0)
            (memberArgFrame (e.conv.cArgs ws rp)) f ∧
          ∀ y ∈ P.zerosAt.getD (P.base + j) [], memberArgFrame (e.conv.cArgs ws rp) y = 0

/-- A state at which the open Flat run of a member's function, started from frame `G` at memory
`h`, ends with the meaning's result `r` within the clock bound `bound` (proof-only). Its world has
halted or it has finished the body with only the pending return of `ret` into `G` left, its clock is
within the bound, and from a running world the caller's outcome holds the result under the
interface `x`. -/
structure MemberEnd (P : Part) (j : Nat) (x : IfaceConv) (r : x.decl.fsig.ret.carrier × World)
    (bound : Nat) (ws : List UInt64) (rp : UInt64) (h : Flat.Heap) (w : World) (ret : List Flat.Operand)
    (G : Flat.Frame) (s : Flat.State) : Prop where
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : s.world.halted = true ∨ (s.cur = .skip ∧ s.kont = [.ret ret 0 G])
  /-- the clock is within the bound -/
  clock : s.clock ≤ bound
  /-- from a running start, the caller's outcome holds the result -/
  answers : w.halted = false → IfaceAnswers x r (ws.take x.words) rp h
    (endOf (P.lent j (x.cArgs ws rp)) h ((P.passes.p[j]?.map (·.ret.length)).getD 0)
      ⟨ret.map (·.eval s.frame), s.mem, s.world⟩)

/-- A state equal to an end up to the clock, with a clock at most the end's, is an end. -/
theorem MemberEnd.of_eraseClock {P : Part} {j : Nat} {x : IfaceConv} {r : x.decl.fsig.ret.carrier × World}
    {bound : Nat} {ws : List UInt64} {rp : UInt64} {h : Flat.Heap} {w : World} {ret : List Flat.Operand}
    {G : Flat.Frame} {s s' : Flat.State} (hP : MemberEnd P j x r bound ws rp h w ret G s')
    (hEq : Flat.eraseClock s = Flat.eraseClock s') (hcl : s.clock ≤ s'.clock) :
    MemberEnd P j x r bound ws rp h w ret G s := by
  obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := s
  obtain ⟨cur', kont', frame', mem', world', clock', blocks'⟩ := s'
  simp only [Flat.eraseClock, Flat.State.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl⟩ := hEq
  exact ⟨hP.ends, Nat.le_trans hcl hP.clock, hP.answers⟩

/-- The callees of the body `B` of a member of module `m` at the imports' meaning `calleeSems`: the
meaning of each function the body calls, its charge under the x64 cost model (`ModSrcI.costs`) and
its call target, each pulled back along the body's renaming. This is data. -/
noncomputable def memberCallees (m : ModSrcI) (oracle : Oracle) {calleeSems : FEnv (IfaceConv.sigs m.imports)}
    (hh : calleeSems.Halts) {s : FSig} (B : BodyAt m.ownSigs s) : Flat.Callees B.bodySigs :=
  ⟨(m.own.sem oracle calleeSems).pull B.fnRen, (FLib.sem_halts oracle hh m.own).pull B.fnRen,
    m.costs.pull B.fnRen, FRen.targets m.targetsL B.fnRen⟩

/-- Piece P2c-run-hooks: in a member part that the build accepts, every call that the compiled body
of an export's member makes, from the source's own functions or the optimised ones, fits the open
run setting of the imports `Part.calleeImps` (`Exp.HookOk`): each call by signature is hooked by the
import of its callee's name, whose hook realizes the callee's meaning within its charge
(`SigHookSound`, from `ImpIface.sigHook` and `refSigHook`). It is open. -/
def CalleeHooks.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P → ImpsAt m P calleeSems imps →
    ∀ e ∈ m.exports, ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) →
      ∀ B', own'.body e.mem = some B' → ∀ oracle (hh : (calleeSems oracle).Halts),
        B'.body.HookOk (openRun Millipede.X64.costModel oracle (P.calleeImps m imps))
          (memberCallees { m with own := own' } oracle hh B')

/-- The inline bodies of a module's imports agree with the imports' meaning and charges
(proof-only): each body has its import's meaning under `calleeSems`, and each import's declared
charge is at least its body's static bound. The optimiser replaces a call of such an import by its
body, so without these facts an optimised member may differ from its source. -/
structure ImportsInline (m : ModSrcI) (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) : Prop where
  /-- each inline body of an import has the import's meaning -/
  means : ∀ oracle, Opt.InlTable.Means oracle m.importTable (calleeSems oracle)
  /-- each import's declared charge covers its inline body's static bound -/
  charged : Opt.InlTable.Charged Millipede.X64.costModel m.importTable (IfaceConv.costs m.imports)

/-- Piece P2c-run-opt: the body that the front compiles for an export's member, the optimised one
or the source's, has the source member's meaning and runs within the source body's steps, when the
imports' inline bodies agree with their meaning and declared charges (`ImportsInline`). It is
proved as `memberOpt_holds` (MemberRunOpt.lean) from `ModSrcI.optimize_sem` and
`FLib.optimize_body_steps`. -/
def MemberOpt.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P → ImpsAt m P calleeSems imps →
    ImportsInline m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
      ∀ oracle env w,
        let r := B'.body.exec oracle ((own'.sem oracle (calleeSems oracle)).pull B'.fnRen)
          Millipede.X64.costModel ({ m with own := own' }.costs.pull B'.fnRen) (Hb.of !e.conv.outs.isEmpty) env w
        (r.val, r.world) = (m.own.sem oracle (calleeSems oracle)).get e.mem env w ∧
          r.steps ≤ (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
            Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps

/-- Piece P2c-run-ends: in a member part that the build accepts, when every member meets its
obligations, the open Flat run of the statement `memberStmt` that `Mod.addFn` compiles for an
export's member, from the source's own functions or the optimised ones, calling the imports
`Part.calleeImps`, started from the argument frame at every placement of the blocks, reaches an
end (`MemberEnd`) within the steps of the source member's body that holds the member's meaning.
It is open. Its proof composes three reaches of the open run, with `CalleeHooks.Statement` and
`MemberOpt.Statement`. The prologue of `CallKey.code` (`.block BP`, and under a hidden result
pointer the store and `shiftDown` of `sretBody`) and the entry moves `paramEntry` reach the lowered
body with `MHyp` at the frame shape of the key's `locs`, `n` and `d`, as the deleted
`fnSigEntry_mhyp` did for the old entry. `lowerM_sound`, through `lowerMA_eq`, at the callees
`memberCallees` and the hooks of `CalleeHooks.Statement`, runs the body to `MPost`. The exit
(`loadRet`, the copy of `sretBody`, `padExit`/`resultExit`) reaches the pending return with the
interface's answer, and `MemberOpt.Statement` turns the compiled body's result and steps into the
source member's. -/
def MemberEnds.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
      ∀ oracle ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
      ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
        root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
        let G := memberArgFrame (e.conv.cArgs ws rp)
        let ret := (memberKey { m with own := own' } e.mem e.conv.decl.name B').ret
        Flat.ReachLG (openRun Millipede.X64.costModel oracle (P.calleeImps m imps))
          (Lin.callState (memberStmt { m with own := own' } e.mem e.conv.decl.name B') ret 0 G G
            (rootFill h root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) h so root))
          (MemberEnd P j e.conv ((m.own.sem oracle (calleeSems oracle)).get e.mem env w)
            (B.body.exec oracle ((m.own.sem oracle (calleeSems oracle)).pull B.fnRen)
              Millipede.X64.costModel (m.costs.pull B.fnRen) (Hb.of !e.conv.outs.isEmpty) env w).steps
            ws rp h w ret G)

/-- `MemberRun.Statement` follows from the argument frame's relation to the allocated frame
(`MemberFrame.Statement`) and the reach of an end from it (`MemberEnds.Statement`): the reach is an
open Flat run (`ReachLG.onextN`) whose end equals the reached end up to the clock, with a clock at
most the reached end's. -/
theorem memberRun_of_pieces {o : Compile.Options} (hframe : MemberFrame.Statement o)
    (hends : MemberEnds.Statement o) : MemberRun.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn own' hown B' hB'
    oracle ws rp h w vs env hE f hf
  obtain ⟨hA, hz⟩ := hframe m out P hpart hc hroot hB e he j fn hj hn ws rp h vs env hE f hf
  refine ⟨_, hA, hz, fun so root bytes hsz => ?_⟩
  obtain ⟨n, hm, hend⟩ := ReachLG.onextN
    (hends m out P calleeSems imps hpart hc hroot hB hI hsafe e he B hBd j fn hj hn own' hown B' hB'
      oracle ws rp h w vs env hE so root bytes hsz)
  refine ⟨n, ⟨fun m' hlt hsep => (hm m' hlt hsep).1, fun m' im args d' hlt hsep hw hcall =>
    (hm m' hlt hsep).2 hw im args d' hcall, fun hsep => ?_⟩, fun hsep => ?_⟩
  · obtain ⟨s', hEq, hcl, hP⟩ := hend hsep
    exact (hP.of_eraseClock hEq hcl).ends
  · obtain ⟨s', hEq, hcl, hP⟩ := hend hsep
    exact ⟨(hP.of_eraseClock hEq hcl).clock, (hP.of_eraseClock hEq hcl).answers⟩

end Millipede.Comp.X64
