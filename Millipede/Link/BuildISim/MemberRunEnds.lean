module

public import Millipede.Link.BuildISim.MemberRun

@[expose] public section

/-!
# The reach of a member's end from its entry

The statement that `Mod.addFn` compiles for a member runs in three stretches: the prologue of the
key's code and the entry moves of the parameters, the lowered body, and the exit code that hands
back the result before the pending return. The body runs by the lowering's soundness
(`lowerM_sound`) once the entry has established its hypotheses (`MHyp`), so the member's end splits
into the entry and the exit.

## Theorem map

- `MemberEntry.Statement` (open): the prologue and `paramEntry` reach the lowered body with
  `MHyp` at a frame shape of the key (`MemberAt`).
- `MemberExit.Statement` (open): from the body's end (`MPost`) the exit code reaches a
  `MemberEnd` at the compiled body's result.
- `memberEnds_of_pieces`: `MemberEndsH.Statement` from the two, `CalleeHooks.Statement` (the
  hooks of the body's calls) and `MemberOpt.Statement` (the compiled body's result and steps are
  the source member's), with `lowerM_sound` for the body.
-/

namespace Millipede.Comp.X64

open Millipede.Mod Millipede.Flat

/-- The continuation that the code of key `k` leaves behind its lowered body: the load of the
result words (`loadRet`), the tail of `sretBody` that copies the result through the hidden
pointer, and the exit stores. This is data. -/
def memberRest (k : CallKey) : List Kont :=
  (match k.loadRet with
    | none => []
    | some (K, nw) => [.seq (ldSlots (scalarWidth (k.n - k.d)) K (.slot BP) k.d nw)]) ++
  (if k.sret then [.seq (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat (k.d - 8)))
      (copyB (.slot BP) k.d (.slot RA) 0 (k.n - k.d)))] else []) ++
  (if k.exit.isEmpty then [] else [.seq (k.exit.foldr .seq .skip)])

/-- The state `s` runs the lowered body `body` of the function of key `k` at the frame shape
`shape`, reached from the function's start `s₀` (proof-only evidence). The body's code and the
rest of the key's code are next, the shape is the key's, the lowering's hypotheses hold, the clock,
world and blocks are the start's, and memory outside the running block is the start's. -/
structure MemberAt (run : RunSetting) (k : CallKey) {fnSigs : List FSig} {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) (cs : Callees fnSigs) (env : Env ps) (ret : List Operand) (G : Frame)
    (s₀ s : State) (shape : FrameShape) : Prop where
  /-- the lowered body runs next -/
  cur : s.cur = lowerM body k.tm (shape.code k.d) cs.targets
  /-- the rest of the key's code and the pending return follow -/
  kont : s.kont = memberRest k ++ [.ret ret 0 G]
  /-- the shape's locations are the key's -/
  locs : shape.locations = k.locs
  /-- the shape's watermark is the key's -/
  bytes : shape.frameBytes = k.n
  /-- the body lies in the lowered fragment -/
  memOk : body.memOk = true
  /-- the lowering's hypotheses hold -/
  mhyp : MHyp run s.blocks body k.tm shape k.d env s.frame s.mem s.world cs
  /-- the clock is the start's -/
  clock : s.clock = s₀.clock
  /-- the world is the start's -/
  world : s.world = s₀.world
  /-- the blocks are the start's -/
  blocks : s.blocks = s₀.blocks
  /-- memory outside the running block is the start's -/
  keeps : ∀ a : UInt64, ¬ InR s₀.blocks.cur.base.toNat s₀.blocks.cur.size a.toNat → s.mem a = s₀.mem a

/-- The interface of own function `e` splits the function's Core result as its reference shape
says (proof-only): without a reference shape the declared result is the whole Core result
(`IfaceConv.ofValue`), and with one it is the pair of the declared result and the `&mut`
parameters' final values of the shape's modes (`IfaceConv.ofRef`). The module's checks compare only
the convention and the emptiness of the outputs, so without this fact an interface may promise a
result that the compiled code does not return. -/
def _root_.Millipede.MemberI.ConvFits {ownSigs : List FSig} (e : MemberI ownSigs) : Prop :=
  match e.ref? with
  | none => e.conv = IfaceConv.ofValue e.conv.decl
  | some v => e.conv = IfaceConv.ofRef e.conv.decl v.modes v.hret

/-- What the build checked of the function `j` that it compiled for member `mem` of the module `mc`
as compiled, the optimised one or the source, with body `B` and interface `x` (proof-only
evidence). The lowering's hypotheses at the body's entry rest on these facts, and they hold only of
the module that the front compiled, so the entry speaks of that module alone. -/
structure MemberBuiltAt (P : Part) (mc : ModSrcI) (x : IfaceConv) {s : FSig} (mem : FMem s mc.ownSigs)
    (B : BodyAt mc.ownSigs s) (j : Nat) : Prop where
  /-- the body lies in the lowered fragment -/
  memOk : B.body.memOk = true
  /-- each building block of the body carries a certificate of its law -/
  certified : B.body.certified = true
  /-- the body is well formed, so it obeys the block and borrow rules -/
  wf : B.body.wf = true
  /-- the parameters' words pass through the fixed slots -/
  slots : REXT + s.params.length ≤ Flat.FR
  /-- the function's own block holds the key's frame and the body's own memory -/
  data : (memberKey mc mem x.decl.name B).n + B.body.ownData ≤
    (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data
  /-- the function's recorded convention is the interface's -/
  conv : P.conv j = x.decl.conv
  /-- the interface's convention is the one the member's types give -/
  typeConv : x.decl.conv = mc.typeConv mem

/-- Piece P2c-run-entry: in a member part that the build accepts, when every member meets its
obligations, from a running world the prologue of the key's code (`.block BP`, the save and shift
of `sretBody`) and the entry moves `paramEntry` of the compiled member reach its lowered body with
the lowering's hypotheses (`MemberAt`), and the key's tail mode hands back the result as the
interface's `&mut` outputs say, when the member's function is the one the build compiled
(`MemberBuiltAt`). The safety of an optimised body (`MHyp.safe`) comes from
`ModSrcI.optimize_safe` at the imports' inline bodies (`ImportsInline`). It is open. `params_mhyp` (MemberEntry.lean) proves
the part of the entry moves for a block state whose running block is the function's. -/
def MemberEntry.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems → ImportsInline m calleeSems →
    ∀ e ∈ m.exports, ∀ j fn, P.passes.p[j]? = some fn → P.name j = e.conv.decl.name →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
      MemberBuiltAt P { m with own := own' } e.conv e.mem B' j →
      ∀ oracle (hh : (calleeSems oracle).Halts) ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
      w.halted = false →
      ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
        root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
        let G := memberArgFrame (e.conv.cArgs ws rp)
        let k := memberKey { m with own := own' } e.mem e.conv.decl.name B'
        let s₀ := Lin.callState (memberStmt { m with own := own' } e.mem e.conv.decl.name B') k.ret 0 G G
            (rootFill h root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) h so root)
        k.tm.hb = Hb.of !e.conv.outs.isEmpty ∧
        Flat.ReachLG (openRun Millipede.X64.costModel oracle (P.calleeImps m imps)) s₀
          (fun s => ∃ shape, MemberAt (openRun Millipede.X64.costModel oracle (P.calleeImps m imps)) k
            B'.body (memberCallees { m with own := own' } oracle hh B') env k.ret G s₀ s shape)

/-- Piece P2c-run-exit: in a member part that the build accepts, from the end of the lowered body
(`MPost`, with the result where the tail mode leaves it and the protected bytes kept), the rest of
the key's code (`memberRest`: the load of the result words, the copy through the hidden pointer,
the exit stores) reaches an end of the member's function (`MemberEnd`) at the compiled body's
result and within its steps, when the export's interface splits the result as its reference
shape says (`MemberI.ConvFits`). It is open. For a result in words, the rest of the key's code
reaches the pending return with the result in the returned words (`fnKey_rest_words`,
MemberExit.lean); what is left there is the module's side: the key of a part's member is
`fnKey` at the convention of its types, and the part's writable lent ranges lie in the
interface's. A result through memory and the `&mut` outputs further need `MemberAt` to pin the
saved hidden pointer and each `&mut` parameter's place to the argument words, which
`MemberEntry.Statement` would then prove. -/
def MemberExit.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems →
    ∀ e ∈ m.exports, e.ConvFits → ∀ j fn, P.passes.p[j]? = some fn → P.name j = e.conv.decl.name →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
      ∀ oracle (hh : (calleeSems oracle).Halts) ws rp h w vs env, IfaceEntry P.k e.conv ws rp h vs env →
      w.halted = false →
      ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
        root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
        let G := memberArgFrame (e.conv.cArgs ws rp)
        let k := memberKey { m with own := own' } e.mem e.conv.decl.name B'
        let s₀ := Lin.callState (memberStmt { m with own := own' } e.mem e.conv.decl.name B') k.ret 0 G G
            (rootFill h root bytes) w (P.blocksAt j (e.conv.cArgs ws rp) h so root)
        let run := openRun Millipede.X64.costModel oracle (P.calleeImps m imps)
        let cs := memberCallees { m with own := own' } oracle hh B'
        let r := B'.body.exec oracle cs.sems Millipede.X64.costModel cs.costs k.tm.hb env w
        ∀ s₁ shape, MemberAt run k B'.body cs env k.ret G s₀ s₁ shape → ∀ s₂,
          MPost s₁ s₁.blocks (memberRest k ++ [.ret k.ret 0 G])
            (TQ k.tm shape.frameBase k.d shape.locations shape.slotInfo e.conv.decl.fsig.ret)
            (Prot shape.frameBase shape.frameBytes s₁.blocks.cur.size k.d (k.tm.dsz e.conv.decl.fsig.ret) e.conv.decl.fsig.params shape.slotInfo
              shape.writable)
            r (SProt shape.locations shape.writable) s₂ →
          Flat.ReachLG run s₂ (MemberEnd P j e.conv (r.val, r.world) r.steps ws rp h w k.ret G)

/-- `MemberEnds.Statement` with two more facts of the imports' meaning that `ImpsAt` does not yet
carry and one fact of the module, for the function that the build compiled (`MemberBuiltAt`):
the imports' meaning leaves a halted world unchanged, which the lowering's callees
(`Flat.Callees.halts`) need, the imports' inline bodies agree with it (`ImportsInline`), which
`MemberOpt.Statement` needs, and each export's interface splits the result as its reference shape
says (`MemberI.ConvFits`), which `MemberExit.Statement` needs. -/
def MemberEndsH.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m out P →
    ImpsAt m P calleeSems imps → OwnSafe m calleeSems → ImportsInline m calleeSems →
    (∀ oracle, (calleeSems oracle).Halts) → (∀ e ∈ m.exports, e.ConvFits) →
    ∀ e ∈ m.exports, ∀ B, m.own.body e.mem = some B → ∀ j fn, P.passes.p[j]? = some fn →
      P.name j = e.conv.decl.name →
      ∀ own', (own' = (m.optimize (Mod.libOpt o)).own ∨ own' = m.own) → ∀ B', own'.body e.mem = some B' →
      MemberBuiltAt P { m with own := own' } e.conv e.mem B' j →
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

/-- The reach of a member's end (`MemberEndsH.Statement`) follows from the entry
(`MemberEntry.Statement`), the exit (`MemberExit.Statement`), the hooks of the body's calls
(`CalleeHooks.Statement`) and the compiled body's agreement with the source
(`MemberOpt.Statement`). A halted start is already an end. Otherwise the entry reaches the body
with `MHyp`, `lowerM_sound` runs it to `MPost`, the exit reaches an end at the compiled body's
result, and `MemberOpt` makes that result and its steps the source member's. -/
theorem memberEnds_of_pieces {o : Compile.Options} (hentry : MemberEntry.Statement o)
    (hexit : MemberExit.Statement o) (hhooks : CalleeHooks.Statement o) (hopt : MemberOpt.Statement o) :
    MemberEndsH.Statement o := by
  intro m out P calleeSems imps hpart hc hroot hB hI hsafe hinl hhalts hfits e he B hBd j fn hj hn own' hown B' hB' hbuilt
    oracle ws rp h w vs env hE so root bytes hsz
  cases hw : w.halted
  · -- the entry reaches the body, the body runs to its end, and the exit reaches the member's end
    obtain ⟨hhb, hent⟩ := hentry m out P calleeSems imps hpart hc hroot hB hI hsafe hinl e he j fn hj hn
      own' hown B' hB' hbuilt oracle (hhalts oracle) ws rp h w vs env hE hw so root bytes hsz
    obtain ⟨hval, hsteps⟩ := hopt m out P calleeSems imps hpart hc hroot hB hI hinl e he B hBd own' hown B' hB' oracle env w
    refine ReachLG.bind hent fun s₁ ⟨shape, A⟩ => ?_
    have sim := lowerM_sound _ B'.body A.memOk
      (hhooks m out P calleeSems imps hpart hc hroot hB hI e he own' hown B' hB' oracle (hhalts oracle))
      _ shape _ env s₁.kont s₁.frame s₁.mem s₁.world s₁.clock s₁.blocks A.mhyp
      s₁.blocks rfl rfl rfl
    -- the body's code runs from `s₁` itself
    have hs₁ : ∀ c, s₁.cur = c → ({ (⟨c, s₁.kont, s₁.frame, s₁.mem, s₁.world, s₁.clock, Blocks.any⟩ : State) with
        blocks := s₁.blocks } : State) = s₁ := by
      intro c hc; obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := s₁; cases hc; rfl
    rw [hs₁ _ A.cur] at sim
    refine ReachLG.bind sim fun s₂ hP => ?_
    rw [A.kont] at hP
    have hw₁ : s₁.world = w := A.world
    rw [hw₁] at hP
    unfold MPost at hP
    refine (hexit m out P calleeSems imps hpart hc hroot hB hI hsafe e he (hfits e he) j fn hj hn own' hown B' hB'
      oracle (hhalts oracle) ws rp h w vs env hE hw so root bytes hsz s₁ shape A s₂ (by unfold MPost; exact hP)).mono
      fun s E => ⟨E.ends, Nat.le_trans E.clock (hhb ▸ hsteps), fun hw' => ?_⟩
    rw [← hval, ← hhb]; exact E.answers hw'
  · -- a halted start is an end
    exact ReachLG.refl ⟨Or.inl hw, Nat.zero_le _, fun h' => absurd h' (by simp [hw])⟩

end Millipede.Comp.X64
