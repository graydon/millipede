module

public import Millipede.Compile.RefDef
public import Millipede.Compile.LowerCallRef

@[expose] public section

/-!
# Hooked calls with reference arguments

In an open run, a call of a function of another module runs in one step by a hook (`CallHook`),
which returns the callee's words and memory. A call with reference arguments passes every reference
as an address and its callee writes the `&mut` referents in place, so the hook's memory must hold
the final values of the `&mut` parameters at their referents, and the caller's other live bytes
must be unchanged. `RefHookSoundAt` says that a hook answers in this way for a reference callee
whose result is one or two words, from every entry of the callee that a call with given arguments
makes.
`callRefHook.Statement` says that such a hooked call simulates the Core call, as `msound_callRef`
does for a callee that runs as code.

Theorem map:
- `callRefHook` proves `callRefHook.Statement`. A callee that runs as code is `callRef_sim_word`.
  A hooked callee meets the lowering's hypotheses in the block a call would push
  (`callRef_calleeHyp`), so its hook answers by `RefHookSoundAt`, and the caller's half
  `callRef_word_contB` runs the continuation from the hook's words and memory.
- `lowerM_soundR` (Millipede/Compile/LowerSound.lean) uses `callRefHook` for the reference calls
  that `Exp.HookOkR` lets a run hook.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

/-- What a hooked reference call of `body` gives back when the hook `hk` runs on the argument
words `vs`, memory `h` and world `w`, and its parameters denote `penv`. The caller meets the hook's
precondition, the hook leaves the world of `body`'s Core run and costs at most its steps, and in a
running world it keeps every byte that `keep` marks and some callee frame reads the returned words
from the scratch slots from `RX` and, with the hook's memory, has the Core value as `Res` says.
This is proof-only evidence. -/
structure RefHookAnswers (run : RunSetting) {ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (hk : CallHook) (keep : Nat → Prop) (Res : (Ty.pair r (.tup os)).carrier → Frame → Heap → Prop)
    (penv : Env ps) (vs : List UInt64) (h : Heap) (w : World)
    (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) : Prop where
  /-- the call meets the hook's precondition -/
  pre : hk.pre vs h w
  /-- the hook leaves the world of the Core run -/
  world : (hk.out vs h w).world =
    (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) penv w).world
  /-- the hook costs at most the steps of the Core run -/
  cost : hk.cost vs h w ≤ (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) penv w).steps
  /-- a hook that leaves the world running keeps every byte that `keep` marks -/
  keeps : (hk.out vs h w).world.halted = false →
    ∀ a, keep a → (hk.out vs h w).mem (UInt64.ofNat a) = h (UInt64.ofNat a)
  /-- in a running world, the returned words and memory hold the Core value as `Res` says -/
  result : (hk.out vs h w).world.halted = false → ∃ f₁ : Frame,
    (retSlots RX r.slotN).map (Operand.eval f₁) = (hk.out vs h w).rets ∧
    Res (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) penv w).val f₁ (hk.out vs h w).mem

/-- The hook `hk` answers for a reference callee `body` at the call sites that pass it the arguments
`args`, whenever the callee meets the lowering's hypotheses in the block that the call pushes: it
keeps the caller's live bytes outside its free part and outside the `&mut` arguments' places,
returns the result's words, and leaves each `&mut` parameter's final value in place, as the callee's
code does (`callRef_word_code`). This is proof-only evidence. -/
def RefHookSoundAt (run : RunSetting) {varTypes ps os : List Ty} {r : Ty}
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (hk : CallHook)
    (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) : Prop :=
  ∀ (shape : FrameShape) (env : Env varTypes) (bl : Blocks) (vs : List UInt64) (h : Heap) (w : World),
    MHyp run (bl.push (callRefFrame body args).data) body (callTl r args)
      (shape.refCallee args body.wordParam (fun _ => true) env
        (bl.push (callRefFrame body args).data).cur.base.toNat (shape.frameBase + shape.frameBytes)
        ((callRefFrame body args).paramBytes + r.size))
      (callRefFrame body args).paramBytes (args.denote env)
      ((Frame.ofList vs).set BP (bl.push (callRefFrame body args).data).cur.base) h w cs →
    RefHookAnswers run body hk
      (fun a => InLive bl a ∧ (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
        ¬ args.InMut shape.slotInfo env a)
      (fun v f m => (∃ fq : Frame,
        TQ (.split 0 (args.comps r)) (bl.push (callRefFrame body args).data).cur.base.toNat
          (callRefFrame body args).paramBytes (callRefFrame body args).paramLocs
          (args.semS body.wordParam (bl.push (callRefFrame body args).data).cur.base.toNat shape.slotInfo env
            0 (shape.frameBase + shape.frameBytes) 0) (.pair r (.tup os)) v fq m) ∧
        WordsRel r v.1 f RX)
      (args.denote env) vs h w cs

/-- A call with reference arguments whose result is one or two words simulates the Core call when
its callee runs as code whose body simulates, or when the run hooks the callee with a hook that
answers for it at this call's arguments (`RefHookSoundAt`). -/
def callRefHook.Statement : Prop :=
  ∀ (run : RunSetting) {fnSigs : List FSig} {cs : Callees fnSigs} {varTypes ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u),
    args.memOk = true → args.mutOk [] = true → args.viewsOk body = true →
    body.Conf (callTl r args) = true → refWordRet r = true → ps.length ≤ ABIW →
    MSoundAt run k cs →
    CalleeOk run (refCalleeOf name body args cs) (MSoundAt run body cs) (RefHookSoundAt run body args · cs) →
    MSoundAt run (.callRefB name req body args k) cs

/-- A call with reference arguments whose result is one or two words simulates `exec` when its
callee runs as code (`callRef_sim_word`) or by a hook that answers for it. In the hooked case the
call is one step: the callee's hypotheses in the block that a call would push (`callRef_calleeHyp`)
give the hook's answers (`RefHookSoundAt`), which keep the caller's protected live bytes and return
the result's words, and the caller's half (`callRef_word_contB`) runs the continuation. -/
theorem callRefHook : callRefHook.Statement := by
  intro run fnSigs cs varTypes ps os r u name req body args k hm hmo hvw hCb hwr hw6 ihk hcall
  intro tm shape d env kk f h w c bl H
  have hrp : resPtr r = false := by simp [resPtr, hwr]
  have hw2 : r.slotN ≤ 2 := by
    simp only [refWordRet, Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.2
  have hq : REXT + ps.length ≤ FR := by simp only [REXT, FR, ABIW] at hw6 ⊢; omega
  have F := CallRefArgFacts.of H hm hvw
  obtain ⟨f₁, h₁, pass⟩ := callRef_pass H F hq
  unfold CalleeOk at hcall
  split at hcall
  case h_1 hnh => exact callRef_sim_word H hmo hCb hcall ihk hnh F pass hwr kk c
  rename_i hk hhk
  rcases hh : run.hooks with _ | hooks
  · simp [RunSetting.callHook, hh] at hhk
  simp only [RunSetting.callHook, hh] at hhk
  -- the protected bytes of the caller lie outside its free part and the `&mut` places
  have hprot : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo
      shape.writable a → (a < shape.frameBase + shape.frameBytes ∨ shape.frameBase + bl.cur.size ≤ a) ∧
      ¬ args.InMut shape.slotInfo env a := fun a ha =>
    ⟨ha.1, fun e => ha.2.2 (args.inMut_inW H.envRel H.lay F.good.mutGood F.extOk H.restr.1 e)⟩
  -- the caller's frame after the hooked call: only the scratch slots from `REXT` are written
  have hlen : ∀ f' : Frame, ((retSlots RX r.slotN).map (Operand.eval f')).length ≤ 2 := fun f' => by
    rw [(retSlots_eval f' _ _).1]; exact hw2
  have hwB : ∀ vs : List UInt64, vs.length ≤ 2 → (f₁.writes REXT vs) BP = f₁ BP := fun vs hv =>
    Frame.writes_out _ _ _ _ (by simp only [REXT, BP]; omega)
  have hwF : ∀ vs : List UInt64, vs.length ≤ 2 → ∀ x, FR ≤ x → (f₁.writes REXT vs) x = f₁ x :=
    fun vs hv x hx => Frame.writes_out _ _ _ _ (by simp only [REXT, FR] at hx ⊢; omega)
  have hcallStep : MSimAt run bl ⟨.seq (.call name
        (max (callOpsR r ps).length ((callRefFrame body args).firstFree + body.slotNeed))
        (refCalleeOf name body args cs).body (retSlots RX r.slotN) (callOpsR r ps) REXT
        (callRefFrame body args).data)
      (.seq (stSlots (scalarWidth r.size) (.slot BP) (shape.frameBytes + args.temps body.wordParam 0) REXT r.slotN)
        (lowerM k tm.up ⟨.own (shape.frameBytes + args.temps body.wordParam 0) ::
          shape.locations, shape.frameBytes + args.temps body.wordParam 0 + r.size, d⟩ cs.targets)),
      kk, f₁, h₁, w, c + (Tick.callR args.depth args.refs args.ownWords).cost run.costModel, Blocks.any⟩ kk
      (TQ tm shape.frameBase d shape.locations shape.slotInfo u)
      (Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz u) varTypes shape.slotInfo shape.writable)
      ⟨(k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (args.writeBack env
            (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
        (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world).val,
       (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (args.writeBack env
            (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
        (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world).world,
       (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).steps +
       (k.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb
        (.cons (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.1
          (args.writeBack env
            (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).val.2))
        (body.exec run.oracle cs.sems run.costModel cs.costs (Hb.of !os.isEmpty) (args.denote env) w).world).steps⟩
      (SProt shape.locations shape.writable) := by
    -- the hooked call is one step, from every block state that a call could push apart
    refine MSimAt.withPushSep hh (by simp [refCalleeOf] at hhk ⊢; simp [hhk]) H.notHalted
      fun bl' hbc hbs hbln hsep => ?_
    have Hc := callRef_calleeHyp H hCb F pass bl'
      ((Frame.ofList ((callOpsR r ps).map (Operand.eval f₁))).set BP
        (bl'.push (callRefFrame body args).data).cur.base) h₁ hbc hbs hbln hsep (Frame.set_same _ _ _)
      (fun i hi => by
        rw [Frame.set_ne _ _ (by simp only [BP, FR]; omega), callOpsR_frame]
        simp only [hrp, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.getD_eq_getElem?_getD])
      (fun _ _ => rfl)
    have A := hcall shape env bl' _ h₁ w Hc
    refine MSimAt.hook_step (bl := bl') hh hhk H.notHalted A.pre A.cost
      (fun hx => by rw [A.world] at hx ⊢; exact exec_halted run.oracle run.costModel k _ _ hx cs.halts)
      (fun hx a ha hl => A.keeps hx a ⟨hl, by rw [hbc]; exact (hprot a ha).1, (hprot a ha).2⟩)
      (fun hx => ?_) (fun hx => ?_) (fun hx => ?_)
    all_goals obtain ⟨f₂, hret, hres⟩ := A.result hx
    · rw [← hret]; exact hwB _ (hlen f₂)
    · rw [← hret]; exact fun x hx _ => hwF _ (hlen f₂) x hx
    · rw [← hret, A.world]
      exact (callRef_word_contB H hmo ihk F pass hwr kk _ bl' f₂ _ hbc hbs hbln hsep hres
        (fun a ha _ => A.keeps hx a (by rw [hbc]; exact ha)) (A.world ▸ hx)).congr hbc hbs hbln
  -- the argument code writes only the temporaries, which lie in the caller's room
  have hroom := H.room
  have htb := args.temps_le_bytes body.wordParam 0
  simp only [Exp.ownData] at hroom
  rw [FrameShape.code, lowerM_callRefB, ite_eq_right_of_eq_false _ _ (by simp [hrp]),
    ite_eq_left_of_eq_true _ _ (by simp [hwr])]
  refine (MSimAt.tick H.notHalted (MSimAt.runs H.notHalted pass.runs pass.basePtr
    (fun x hx hl => pass.outside x (hl.lt64 H.sep) (by unfold Prot at hx; unfold InR; omega))
    hcallStep)).of_eq ?_ ?_ ?_
  · simp [Exp.exec, Tl.hb_up]
  · simp [Exp.exec, Tl.hb_up]
  · simp only [Exp.exec, Tick.cost, RArgs.cost, Tl.hb_up]; omega

end Millipede.Flat
