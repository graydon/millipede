module

public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The memory refinement of `let`

`let x := e₁; e₂` lowers `e₁` to the binder's storage and `e₂` under the binder. A slot-resident
binder receives its value in its frame slots. When every tail of `e₁` can compute into the slots,
`e₁` is lowered in tail mode `Tl.word`; otherwise it is lowered to the binder's memory and the value
is loaded into the slots. The tails that compute into slots include atoms, primitives, contiguous
place reads, whole-word fields, extern and call results, and `ok` and `err`, so this module comes
after the proofs for calls and externs.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig} {cs : Callees fnSigs}

section
variable {run : RunSetting}

/-! ## `let` -/

/-- A term uses its view variables in tail mode `word k` as in mode `none`, since only the
in-place components of a `split` mode differ. -/
theorem _root_.Millipede.Exp.VSafe_word {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (k : Nat) :
    ∀ i, e.VSafe i (.word k) = e.VSafe i .none := by
  induction e
  all_goals try exact nomatch (‹FMem _ []›)
  all_goals intro i
  all_goals simp_all [Exp.VSafe, Tl.up]

/-- The frame in which the bound term of a `let` with a binder of type `s` runs: the binder's bytes
are reserved at the watermark, and the bound term writes none of the enclosing variables. This is
data, computed from the enclosing frame. -/
def FrameShape.letBound (shape : FrameShape) (s : Ty) : FrameShape :=
  { shape with writable := noW shape.writable, frameBytes := shape.frameBytes + s.size }

/-- A slot-resident binder of a `let` in the frame `shape` receives its value in the slots from
`K = FR + slotsIn shape.locations`: the code below runs the bound term `e₁` and then `rest` in a
frame whose slots from `K` hold `e₁`'s value and whose slots of the enclosing variables are
unchanged.

The bound term computes its value straight into the slots when its tails allow, and otherwise it is
lowered to its memory destination, the binder's bytes at the watermark, and the value is loaded
from there. -/
theorem msim_slotInit {varTypes : List Ty} {s β : Ty} (e₁ : Exp fnSigs varTypes s) (ih₁ : MSoundAt run e₁ cs)
    {shape : FrameShape} {env : Env varTypes} {f : Frame}
    {h : Heap} {w : World} {c : Nat} {rest : Stmt} {k : List Kont}
    {Q : β.carrier → Frame → Heap → Prop}
    {prot pf : Nat → Prop} {r₂ : Out β.carrier}
    {bl : Blocks} (H₁ : MHyp run bl e₁ .none (shape.letBound s) shape.frameBytes env f h w cs)
    (hts : s.slotTy = true)
    (hp : ∀ a, prot a → Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size shape.frameBytes
      s.size varTypes shape.slotInfo (noW shape.writable) a)
    (hpf : ∀ x, pf x → SProt shape.locations (noW shape.writable) x)
    (hhalt : (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world.halted = true →
      r₂.world = (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world)
    (h₂ : ∀ f₁ m₁, f₁ BP = f BP →
      (∀ x, FR ≤ x → x < FR + slotsIn shape.locations → f₁ x = f x) →
      WordsRel s (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).val f₁ (FR + slotsIn shape.locations) →
      (∀ a, Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size shape.frameBytes s.size varTypes
        shape.slotInfo (noW shape.writable) a → InLive bl a → m₁ (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world.halted = false →
      MSimAt run bl ⟨rest, k, f₁, m₁, (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world,
        c + (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).steps, Blocks.any⟩ k Q prot r₂ pf) :
    let K := FR + slotsIn shape.locations
    MSimAt run bl ⟨.seq (if e₁.Conf (.word K) then
          lowerM e₁ (.word K) ⟨shape.locations, shape.frameBytes + s.size, shape.frameBytes⟩ cs.targets
        else .seq (lowerM e₁ .none ⟨shape.locations, shape.frameBytes + s.size, shape.frameBytes⟩ cs.targets)
          (ldSlots (scalarWidth s.size) K (.slot BP) shape.frameBytes s.slotN)) rest,
      k, f, h, w, c, Blocks.any⟩ k Q prot
      ⟨r₂.val, r₂.world, (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).steps + r₂.steps⟩ pf := by
  intro K
  have hok := H₁.sl.ok
  -- `omega` does not look into `shape.letBound s`, so the frame's facts are stated first
  have hroom : shape.frameBytes + s.size + e₁.ownData ≤ bl.cur.size := H₁.room
  have hsz : shape.frameBase + (shape.frameBytes + s.size) + e₁.ownData ≤ 2 ^ 64 := H₁.size
  have hcov : bl.Covers shape.frameBase (shape.frameBase + (shape.frameBytes + s.size)) :=
    (H₁.cov (m := shape.frameBytes + s.size) (by omega)).1
  -- the bound term's code leaves its value in the slots from `K`
  have hX : MSimAt run bl ⟨if e₁.Conf (.word K) then
          lowerM e₁ (.word K) ⟨shape.locations, shape.frameBytes + s.size, shape.frameBytes⟩ cs.targets
        else .seq (lowerM e₁ .none ⟨shape.locations, shape.frameBytes + s.size, shape.frameBytes⟩ cs.targets)
          (ldSlots (scalarWidth s.size) K (.slot BP) shape.frameBytes s.slotN),
        .seq rest :: k, f, h, w, c, Blocks.any⟩ (.seq rest :: k)
      (fun v f' _ => WordsRel s v f' K)
      (Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size shape.frameBytes s.size varTypes
        shape.slotInfo (noW shape.writable))
      (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w) (SProt shape.locations (noW shape.writable)) := by
    split
    · -- the bound term computes its value straight into the slots, in tail mode `word K`
      rename_i hw
      have Hw : MHyp run bl e₁ (.word K) (shape.letBound s) shape.frameBytes env f h w cs :=
        { H₁ with
          conf := hw, tmOk := Tl.Ok.word_top _ hok
          dn := by simp [Tl.dsz, FrameShape.letBound]
          away := H₁.away.sub (Nat.le_refl _) (by simp [Tl.dsz])
          vs := H₁.vs.mono fun i h => by rw [Exp.VSafe_word]; exact h
          sl := H₁.sl.sub H₁.sl.rel fun i h _ => ⟨h, by simp [Tl.vars]⟩ }
      exact (ih₁.app Hw _ c).weaken
        (fun a (ha : Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size shape.frameBytes s.size
            varTypes shape.slotInfo (noW shape.writable) a) => ⟨ha.1, by simp [Tl.dsz, InR], ha.2.2⟩)
    · -- the bound term writes its value to its memory destination, from which it is loaded
      exact (MSimAt.seq_intro H₁.notHalted (MSimAt.bindKF (r₂ := ⟨(e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).val,
          (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world, 0⟩) (ih₁.app H₁ _ c) (fun _ => rfl)
        (fun a ha => ⟨ha, ha⟩) (fun x hx => ⟨hx, hx⟩)
        (fun f₁ m₁ hf₁ hfk hv hm hh => by
          obtain ⟨f', hld, hfb, hlo, hword⟩ := load_words (run := run)
            (K := K) hts (hf₁.trans H₁.bpOk) (by decide) (Nat.le_add_right _ _) hv
            (by simp only [FrameShape.letBound]; exact hcov.mono (by omega) (by omega))
            (by simp only [FrameShape.letBound]; show _ ≤ 2 ^ 64; omega)
          exact MSimAt.reaches_done hh hld rfl rfl hfb hword (fun _ _ _ => rfl)
            fun x _ hp => hlo x (SProt.lt hok hp)))).of_eq rfl rfl (by simp)
  -- then `rest` runs, in a frame whose slots of the enclosing variables are unchanged
  exact MSimAt.seq_intro H₁.notHalted (MSimAt.bindKF hX hhalt (fun a ha => ⟨hp a ha, ha⟩)
    (fun x hx => ⟨hpf x hx, hx⟩)
    fun f₁ m₁ hf₁ hfk hv hm hh => h₂ f₁ m₁ hf₁
      (fun x hx hlt => hfk x hx
        (let ⟨i, hi⟩ := hok.cover x hx hlt; ⟨i, hi, .inl (noW_getD shape.writable i)⟩))
      hv hm hh)

/-- `let` lowers the bound term to the binder's storage, which is its memory at the watermark or,
for a slot-resident binder, its frame slots, and then the body under the binder.

The bound term runs in the frame `shape.letBound s`, with its destination at the watermark. The
body then runs under one more binder, in the frame `shape.pushSlot s shape.frameBytes` or
`shape.pushOwn s shape.frameBytes`, and `MSim.unpush` takes its simulation back to the enclosing
frame. -/
theorem msound_let {varTypes : List Ty} {s t : Ty} (e₁ : Exp fnSigs varTypes s) (e₂ : Exp fnSigs (s :: varTypes) t)
    (ih₁ : MSoundAt run e₁ cs) (ih₂ : MSoundAt run e₂ cs) : MSoundAt run (.let_ e₁ e₂) cs := by
  intro tm shape d env k f h w c bl H
  have hb := H.size; have hbL := H.room; have hbase := H.base
  have hab := H.live; have hdn := H.dn; have hs := H.safe
  simp only [Exp.ownData] at hb hbL
  simp only [Exp.safeArgs, Exp.safe] at hs
  have hm₁ := Nat.le_max_left e₁.ownData e₂.ownData
  have hm₂ := Nat.le_max_right e₁.ownData e₂.ownData
  have hna₁ : ∀ i, (Exp.let_ e₁ e₂).noAddr i = true → e₁.noAddr i = true := fun i h => by
    simp only [Exp.noAddr, Bool.and_eq_true] at h; exact h.1
  have A : ArmOk (.let_ e₁ e₂) e₂ tm shape.writable :=
    { conf := conf_let H.conf, restr := H.restr.2, lawful := H.lawful.2, frozen := H.frozen.2,
      avoids := fun _ _ h => h.2 }
  -- the bound term's hypotheses, in its frame with its destination at the watermark; `omega`
  -- does not look into `shape.letBound s`, so the arithmetic fields are stated first
  have H₁ : MHyp run bl e₁ .none (shape.letBound s) shape.frameBytes env f h w cs :=
    { conf := by simp, tmOk := trivial, restr := H.restr.1, lawful := H.lawful.1
      frozen := H.frozen.1, hole := H.hole.sub fun _ _ h => h.1
      lay := H.lay.noW.mono (show shape.frameBytes ≤ shape.frameBytes + s.size by omega)
      dn := by simp [Tl.dsz, FrameShape.letBound]
      away := Lay.away H.base (Nat.le_refl _) (by simp only [Tl.dsz]; omega) H.lay hab
      base := H.base, sep := H.sep
      bpOk := H.bpOk, envRel := H.envRel, safe := hs.1, notHalted := H.notHalted
      room := show shape.frameBytes + s.size + e₁.ownData ≤ bl.cur.size by omega
      vs := H.vs.mono (fun i h => by simp only [Exp.VSafe, Bool.and_eq_true] at h; exact h.1)
      sl := H.sl.sub H.sl.rel fun i h _ => ⟨hna₁ i h, by simp [Tl.vars]⟩
      live := hab.mono (by simp only [FrameShape.letBound]; omega)
        (by simp only [FrameShape.letBound]; omega) }
  -- what the enclosing term protects, the bound term protects too
  have hp : ∀ a, Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo
      shape.writable a → Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size shape.frameBytes
        s.size varTypes shape.slotInfo (noW shape.writable) a :=
    fun a ha => ⟨by unfold Prot at ha; omega,
      fun e => by unfold InR at e; unfold Prot at ha; omega, InW.noW⟩
  -- the bound term changes no memory of the enclosing variables
  have henv₂ : ∀ m₁ : Heap, (∀ a, Prot shape.frameBase (shape.frameBytes + s.size) bl.cur.size
      shape.frameBytes s.size varTypes shape.slotInfo (noW shape.writable) a → InLive bl a →
        m₁ (UInt64.ofNat a) = h (UInt64.ofNat a)) →
      MEnvRel m₁ shape.frameBase env shape.locations shape.slotInfo := fun m₁ hm =>
    H.envRel.of_prot (shape := { shape with frameBytes := shape.frameBytes + s.size }) (sz := s.size)
      ⟨H.lay.mono (Nat.le_add_right shape.frameBytes s.size), H.base, by simp only; omega, H.sep,
        hab.mono (by simp only; omega) (by simp only; omega)⟩
      (Lay.away H.base (Nat.le_refl _) (by omega) H.lay hab) hm
  have hsafe₂ : e₂.safeArgs run.oracle cs.sems (.cons (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).val env)
      (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world := by
    rw [Exp.exec_val, Exp.exec_world]; exact hs.2
  by_cases hsb : e₂.slotBind = true
  · -- a slot-resident binder
    have hts : s.slotTy = true := by
      simp only [Exp.slotBind, Bool.and_eq_true] at hsb; exact hsb.1.1
    have hna0 : e₂.noAddr 0 = true := by
      simp only [Exp.slotBind, Bool.and_eq_true] at hsb; exact hsb.1.2
    simp only [lowerM, hsb, ↓reduceIte]
    have hbind := msim_slotInit (pf := SProt shape.locations shape.writable)
      (prot := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable)
      (Q := TQ tm shape.frameBase d shape.locations shape.slotInfo t) (k := k)
      (c := c + run.costModel.let_)
      (rest := lowerM e₂ tm.up ((shape.pushSlot s shape.frameBytes).code d) cs.targets)
      (r₂ := e₂.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).val env)
        (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world)
      e₁ ih₁ H₁ hts hp (fun x hx => hx.noW)
      (fun hh => exec_halted run.oracle run.costModel e₂ _ _ hh cs.halts)
      (fun f₁ m₁ hf₁ hfρ hw hm hh => .unpush (Nat.le_refl _) (by omega) (ih₂.app (H.pushSlot A _
        (Nat.le_refl _) (by omega) (hf₁.trans H.bpOk) (henv₂ m₁ hm)
        (H.sl.rel.below H.sl.ok hfρ) hts hw hsafe₂ hh hna0) k _))
    have := MSimAt.tick (t := .let_) H.notHalted hbind
    exact this.of_eq (by simp [Exp.exec, Tl.hb_up]) (by simp [Exp.exec, Tl.hb_up])
      (by simp [Exp.exec, Tick.cost, Tl.hb_up]; omega)
  · -- a binder in memory at the watermark
    simp only [lowerM, hsb, Bool.false_eq_true, ↓reduceIte]
    have h₁ := ih₁.app H₁ (.seq (lowerM e₂ tm.up ((shape.pushOwn s shape.frameBytes).code d) cs.targets) :: k) (c + run.costModel.let_)
    have hbind := MSimAt.bindF (pf := SProt shape.locations shape.writable)
      (prot₂ := Prot shape.frameBase shape.frameBytes bl.cur.size d (tm.dsz t) varTypes shape.slotInfo shape.writable)
      (r₂ := e₂.exec run.oracle cs.sems run.costModel cs.costs tm.up.hb (.cons (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).val env)
        (e₁.exec run.oracle cs.sems run.costModel cs.costs .copy env w).world) h₁
      (fun hh => exec_halted run.oracle run.costModel e₂ _ _ hh cs.halts) (fun a ha => ⟨hp a ha, ha⟩)
      (fun x hx => ⟨by obtain ⟨i, hi, _⟩ := hx; exact ⟨i, hi, .inl (noW_getD shape.writable i)⟩,
        hx⟩)
      (fun f₁ m₁ hf₁ hfk hv hm hh => .unpush (Nat.le_refl _) (by omega) (ih₂.app (H.push A _ (Nat.le_refl _)
        (by omega) (hf₁.trans H.bpOk) (henv₂ m₁ hm) (H.sl.rel.prot hfk) hv
        hsafe₂ hh) k _))
    have := MSimAt.tick (t := .let_) H.notHalted (MSimAt.seq_intro H.notHalted hbind)
    exact this.of_eq (by simp [Exp.exec, Tl.hb_up]) (by simp [Exp.exec, Tl.hb_up])
      (by simp [Exp.exec, Tick.cost, Tl.hb_up]; omega)

end

end Millipede.Flat
