module

public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# `lower` as a forward simulation of the reactor

The data region starts at an address `D` that the Flat semantics takes as a parameter, and every
theorem here holds for each `D` whose region fits below `2^64`. The main activation's base pointer
is `D`, which `lowerProg` reads first, so the root lives in static storage at address `D`.
`init` builds the root in place, and each reactor step runs with the root as its parameter. A step
that hands its parameter back in place copies nothing, and any other step writes its result to a
temporary above the root, which is then copied over it.

`Flat.lowerSim p oracle costModel` says that for every oracle and cost model, the Flat run of
`lowerProg p` simulates the reactor-level source semantics with factor 1. After reactor step `j`,
matched states have the source world and have either halted or reached the reactor loop head with
the root's bytes at `[D, D + size)` representing `(p.run oracle j).root`.

`Flat.lower_sound` packages this for the pipeline under the hypotheses of the memory refinement.
The program is in the lowered fragment, obeys the block rule and the borrow discipline, has lawful
building blocks and is safe; under the block rule `init` writes nothing bound outside it and `step`
writes only its root.
-/

namespace Millipede.Flat

variable {bl : Blocks}

/-- The hypotheses of the memory refinement for a program: the refinement property of `init` and
`step` for every cost model and oracle, the block rule, the borrow discipline, lawful building
blocks, and safety. On the lowered fragment `lowerM_sound` gives the refinement property. -/
structure MemHyp (p : Program) : Prop where
  initSound : ∀ run : RunSetting, run.Unhooked → MSoundAt run p.init
  stepSound : ∀ run : RunSetting, run.Unhooked → MSoundAt run p.step
  initRestr : p.init.Restr []
  stepRestr : p.step.Restr [true]
  initFrozen : p.init.Frozen
  stepFrozen : p.step.Frozen
  initLawful : p.init.Lawful
  stepLawful : p.step.Lawful
  safe : p.Safe

/-- `MemHyp` for a program in the lowered fragment. -/
theorem MemHyp.ofMemOk {p : Program} (hi : p.init.memOk = true)
    (hs : p.step.memOk = true)
    (initRestr : p.init.Restr []) (stepRestr : p.step.Restr [true])
    (initFrozen : p.init.Frozen) (stepFrozen : p.step.Frozen)
    (initLawful : p.init.Lawful) (stepLawful : p.step.Lawful) (safe : p.Safe) : MemHyp p :=
  ⟨fun run hun => lowerM_sound run _ hi (Exp.hookOk_of_unhooked hun _),
    fun run hun => lowerM_sound run _ hs (Exp.hookOk_of_unhooked hun _), initRestr, stepRestr,
    initFrozen, stepFrozen, initLawful, stepLawful, safe⟩

/-- The span of a lowered program's static memory at address `D`, `[D, D + p.memBytes)`. -/
abbrev _root_.Millipede.Program.span (p : Program) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) : Span := ⟨D.toNat, D.toNat + p.memBytes, hmem⟩

@[simp] theorem _root_.Millipede.Program.span_base (p : Program) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) : (p.span D hmem).base = D :=
  UInt64.ofNat_toNat

/-- The run setting of a lowered program at address `D`: the cost model and oracle, and the span of
its static memory. -/
abbrev _root_.Millipede.Program.setting (p : Program) (costModel : CostModel) (oracle : Oracle)
    (D : UInt64) (hmem : D.toNat + p.memBytes < UInt64.size) : RunSetting :=
  { costModel, oracle, span := p.span D hmem }

/-- The run setting of a lowered program at address `D` with the call hooks `hooks`, which is
`Program.setting` when `hooks` is `none`. -/
abbrev _root_.Millipede.Program.settingH (p : Program) (costModel : CostModel) (oracle : Oracle)
    (D : UInt64) (hmem : D.toNat + p.memBytes < UInt64.size) (hooks : Option (Callee → Option CallHook)) :
    RunSetting :=
  { costModel, oracle, span := p.span D hmem, hooks }

/-- The reactor loop of a lowered program. -/
abbrev memLoop (p : Program) : Stmt :=
  .while .skip (.imm 1) (stepCode p)

/-- One reactor step, in a run setting with call hooks `hooks` in which the step's lowering is sound, from a state whose root bytes `[D, D + size)` represent `v`: the code
simulates the step's `exec` and leaves the root bytes representing its value. The step runs in place
when it hands back its root. Otherwise it runs in tail mode `none` with the temporary
`[D + size, D + 2·size)` above the root as its destination, and `copyM` copies the result over the
root. -/
theorem stepCode_simH (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) (hooks : Option (Callee → Option CallHook))
    (hSS : MSoundAt (p.settingH costModel oracle D hmem hooks) p.step) (v : p.State.carrier) (w : World)
    (hw : w.halted = false) (hsafe : p.step.safe oracle .nil (.cons v .nil) w) (k : List Kont)
    (f : Frame)
    (m : Heap) (c : Nat) (hf : f BP = D) (hv : Data.reprBytes v (rd m D.toNat p.State.size)) :
    MSim (p.settingH costModel oracle D hmem hooks) ⟨stepCode p, k, f, m, w, c, Blocks.any⟩ k
      (fun v _ h => Data.reprBytes v (rd h D.toNat p.State.size)) (fun _ => False)
      (p.step.exec oracle .nil costModel .nil p.stepHb (.cons v .nil) w) := by
  have hmb : D.toNat + (p.State.size + max p.init.memNeed (p.stepTmp + p.step.memNeed)) <
    UInt64.size := hmem
  have hms := Nat.le_max_right p.init.memNeed (p.stepTmp + p.step.memNeed)
  have hfD : f BP = UInt64.ofNat D.toNat := by rw [hf, UInt64.ofNat_toNat]
  have henv : MEnvRel m D.toNat (.cons v .nil) [.own 0] [⟨D.toNat, none, none, none⟩] :=
    ⟨fun _ => VarRel.of_exact (by simpa using hv), trivial, trivial⟩
  have hvs : ∀ tm : Tl, VS [⟨D.toNat, none, none, none⟩] (p.step.VSafe · tm) :=
    fun _ i h => absurd (by cases i <;> rfl) h
  have hhole : HoleAv p.step [⟨D.toNat, none, none, none⟩] := fun i H h => by
    cases i <;> simp at h
  have habove : Above D.toNat [⟨D.toNat, none, none, none⟩] := Above.ownS (Nat.le_refl _) [0]
  by_cases hc : p.step.Conf (.whole 0) = true
  · have ht : p.stepTmp = 0 := by simp [Program.stepTmp, hc]
    rw [show p.stepHb = .whole 0 by simp [Program.stepHb, ← Exp.conf_whole, hc]]
    rw [ht] at hms
    have hlay : Lay D.toNat p.State.size [p.State] [.own 0] [⟨D.toNat, none, none, none⟩] [true] :=
      ⟨⟨by simp [Loc.off, Loc.size], ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun H e => by cases e⟩,
        trivial, trivial⟩
    -- the step runs in place on the root, with the root as its only variable
    have hyp : MHyp (p.settingH costModel oracle D hmem hooks) p.step (.whole 0)
        ⟨[.own 0], [⟨D.toNat, none, none, none⟩], [true], D.toNat, p.State.size⟩ 0 (.cons v .nil) f m w :=
      { conf := hc, tmOk := rfl, restr := hH.stepRestr, lawful := hH.stepLawful
        frozen := hH.stepFrozen, hole := hhole, lay := hlay, dn := by simp [Tl.dsz]
        away := ⟨Or.inl (by simp [Tl.dsz]), Or.inl (by simp [Tl.dsz]), trivial⟩
        size := by dsimp only; omega, bpOk := hfD, envRel := henv, safe := hsafe, notHalted := hw
        room := by dsimp only; simp only [Program.memBytes]; omega, vs := hvs _
        sl := SlotHyp.of_none rfl fun i => by cases i <;> rfl, lo := Nat.le_refl _, above := habove }
    have hS := hSS (.whole 0)
      ⟨[.own 0], [⟨D.toNat, none, none, none⟩], [true], D.toNat, p.State.size⟩ 0 (.cons v .nil) k f
      m w c hyp
    simp only [stepCode, hc, ↓reduceIte]
    exact (hS.post fun _ _ hq _ => by simpa [TQ] using hq).weaken fun _ h => h.elim
  · have ht : p.stepTmp = p.State.size := by simp [Program.stepTmp, hc]
    rw [show p.stepHb = .copy by simp [Program.stepHb, ← Exp.conf_whole, hc]]
    rw [ht] at hms
    have hlay : Lay D.toNat (p.State.size + p.State.size) [p.State] [.own 0]
        [⟨D.toNat, none, none, none⟩]
        [true] :=
      ⟨⟨by simp [Loc.off, Loc.size], ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun H e => by cases e⟩,
        trivial, trivial⟩
    -- the step writes its result to the temporary above the root
    have hyp : MHyp (p.settingH costModel oracle D hmem hooks) p.step .none
        ⟨[.own 0], [⟨D.toNat, none, none, none⟩], [true], D.toNat, p.State.size + p.State.size⟩
        p.State.size (.cons v .nil) f m w :=
      { conf := p.step.conf_none, tmOk := trivial, restr := hH.stepRestr
        lawful := hH.stepLawful, frozen := hH.stepFrozen, hole := hhole, lay := hlay
        dn := by simp [Tl.dsz]
        away := ⟨Or.inr (by simp [Loc.off, Loc.size]), by simp [SI.Out, Disj, Tl.dsz], trivial⟩
        size := by dsimp only; omega, bpOk := hfD, envRel := henv, safe := hsafe, notHalted := hw
        room := by dsimp only; simp only [Program.memBytes]; omega, vs := hvs _
        sl := SlotHyp.of_none rfl fun i => by cases i <;> rfl, lo := Nat.le_refl _, above := habove }
    have hS := hSS .none
      ⟨[.own 0], [⟨D.toNat, none, none, none⟩], [true], D.toNat, p.State.size + p.State.size⟩
      p.State.size (.cons v .nil) (.seq (copyM p.State.size 0 p.State.size) :: k) f m w c
      hyp
    simp only [stepCode, hc, Bool.false_eq_true, ↓reduceIte]
    have := (MSim.seq_intro (k := k) (Q := fun v _ h => Data.reprBytes v (rd h D.toNat p.State.size))
      (prot := fun _ => False) hw (MSim.bind hS (fun _ => rfl) (fun _ h => h.elim)
        (prot₂ := fun _ => False) (pf₂ := fun _ => False) (pf := fun _ => False)
        (r₂ := ⟨(p.step.exec oracle .nil costModel .nil .copy (.cons v .nil) w).val,
          (p.step.exec oracle .nil costModel .nil .copy (.cons v .nil) w).world, 0⟩) fun f₁ m₁ hf₁ hq _ hw₁ => by
        obtain ⟨f', hf', hr⟩ := copyB_runs (run := p.settingH costModel oracle D hmem hooks) (.slot BP)
          (.slot BP) (by simp) (by simp) p.State.size p.State.size 0 D.toNat D.toNat f₁ m₁
          (by simp [hf₁, hfD]) (by simp [hf₁, hfD]) (by omega) (by omega) (Or.inr (by omega))
          ⟨Nat.le_add_right _ _, by simp only [Program.memBytes]; omega⟩
          ⟨Nat.le_refl _, by simp only [Program.memBytes]; omega⟩
        refine MSim.done hw₁ hr rfl rfl (by rw [hf' BP (by decide)]) ?_ (fun _ h => h.elim)
        have hq' : Data.reprBytes (p.step.exec oracle .nil costModel .nil .copy (.cons v .nil) w).val
            (rd m₁ (D.toNat + p.State.size) p.State.size) := by simpa [TQ] using hq
        have hB := rd_wr m₁ D.toNat (rd m₁ (D.toNat + p.State.size) p.State.size) (by simp; omega)
        rw [rd_length] at hB
        simpa [hB] using hq'))
    exact this.of_eq rfl rfl (by simp)

/-- One reactor step of a closed run, `stepCode_simH` without hooks. -/
theorem stepCode_sim (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) (v : p.State.carrier) (w : World)
    (hw : w.halted = false) (hsafe : p.step.safe oracle .nil (.cons v .nil) w) (k : List Kont)
    (f : Frame)
    (m : Heap) (c : Nat) (hf : f BP = D) (hv : Data.reprBytes v (rd m D.toNat p.State.size)) :
    MSim (p.setting costModel oracle D hmem) ⟨stepCode p, k, f, m, w, c, Blocks.any⟩ k
      (fun v _ h => Data.reprBytes v (rd h D.toNat p.State.size)) (fun _ => False)
      (p.step.exec oracle .nil costModel .nil p.stepHb (.cons v .nil) w) :=
  stepCode_simH p oracle costModel hH D hmem none (hH.stepSound _ fun _ => rfl) v w hw hsafe k f m c hf hv

/-- The matching relation of the memory reactor simulation. -/
def MReactorRel (p : Program) (D : UInt64) (oracle : Oracle) : Nat → State → Prop
  | 0, t => ∃ start, t = (lowerProg p).init start
  | j + 1, t => t.world = (p.run oracle j).world ∧
    (t.world.halted = true ∨
      (t.cur = memLoop p ∧ t.kont = [] ∧ t.frame BP = D ∧
        Data.reprBytes (p.run oracle j).root (rd t.mem D.toNat p.State.size)))

/-- One reactor step in a run setting with call hooks `hooks` in which the lowerings of `init` and
`step` are sound: from a state related at reactor step `k`, the run reaches a state related at step
`k + 1`. -/
theorem mreactor_stepH (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) (hooks : Option (Callee → Option CallHook))
    (hIS : MSoundAt (p.settingH costModel oracle D hmem hooks) p.init)
    (hSS : MSoundAt (p.settingH costModel oracle D hmem hooks) p.step) (k : Nat) (t : State)
    (hR : MReactorRel p D oracle k t) :
    ∃ t', ReachL (p.settingH costModel oracle D hmem hooks) (next costModel (p.span D hmem).base oracle t) t' ∧
      MReactorRel p D oracle (k + 1) t' ∧ t'.clock ≤ t.clock + p.stepSteps oracle costModel k := by
  have hmb : D.toNat + (p.State.size + max p.init.memNeed (p.stepTmp + p.step.memNeed)) <
    UInt64.size := hmem
  have hmi := Nat.le_max_left p.init.memNeed (p.stepTmp + p.step.memNeed)
  cases k with
  | zero =>
    simp only [MReactorRel] at hR
    obtain ⟨start, rfl⟩ := hR
    -- `init` runs with no variables and builds the root at offset `0`
    have hyp : MHyp (p.settingH costModel oracle D hmem hooks) p.init .none ⟨[], [], [], D.toNat, p.State.size⟩ 0 .nil
        (Frame.zero.set BP (p.span D hmem).base) start.heap World.init :=
      { conf := by simp, tmOk := trivial, restr := hH.initRestr, lawful := hH.initLawful
        frozen := hH.initFrozen, hole := fun i H h => by simp at h, lay := trivial
        dn := by simp [Tl.dsz], away := trivial, size := by dsimp only; omega, bpOk := Frame.set_same ..
        envRel := trivial, safe := (hH.safe oracle).1, notHalted := rfl
        room := by dsimp only; simp only [Program.memBytes]; omega
        vs := fun i h => absurd (by cases i <;> rfl) h, sl := SlotHyp.of_none rfl fun _ => rfl
        lo := Nat.le_refl _, above := fun _ h => by simp at h }
    have hS := hIS .none ⟨[], [], [], D.toNat, p.State.size⟩ 0 .nil
      [.seq (memLoop p)] (Frame.zero.set BP (p.span D hmem).base) start.heap World.init 0
      hyp
    rw [Tl.hb_none] at hS
    obtain ⟨s₁, hr₁, hw₁, hc₁, h4⟩ := hS (Blocks.start start)
    have hwr : (p.init.exec oracle .nil costModel .nil .copy .nil World.init).world = (p.run oracle 0).world := Exp.exec_world _ _ _ _ _
    have hcost : (p.init.exec oracle .nil costModel .nil .copy .nil World.init).steps ≤ p.stepSteps oracle costModel 0 :=
      Nat.le_refl _
    have hr₀ : ReachL (p.settingH costModel oracle D hmem hooks) (next costModel (p.span D hmem).base oracle ((lowerProg p).init start))
        s₁ := by
      rw [next_run rfl]; simp only [lowerProg, Prog.init, exec1]
      exact ReachL.step' rfl (ReachL.step' rfl (ReachL.step' rfl hr₁))
    cases hh : (p.init.exec oracle .nil costModel .nil .copy .nil World.init).world.halted with
    | true =>
      refine ⟨s₁, hr₀, ⟨by rw [hw₁, hwr], Or.inl (by rw [hw₁, hh])⟩, ?_⟩
      simp only [Prog.init] at hc₁ ⊢; omega
    | false =>
      rcases h4 with h' | ⟨hcur, hk, hcl, hf, hv, _⟩
      · rw [hh] at h'; cases h'
      obtain ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ := s₁
      simp only at hcur hk hcl hf hv hw₁
      subst hcur hk hw₁ hcl
      refine ⟨⟨memLoop p, [], f₁, m₁, (p.init.exec oracle .nil costModel .nil .copy .nil World.init).world, 0 +
          (p.init.exec oracle .nil costModel .nil .copy .nil World.init).steps, bl₁⟩,
        hr₀.trans (ReachL.step' hh (by simp only [exec1]; exact ReachL.refl _)),
        ⟨hwr, Or.inr ⟨rfl, rfl, by simpa using hf, ?_⟩⟩, ?_⟩
      · show Data.reprBytes (p.init.denote oracle .nil .nil World.init).1 _
        rw [← Exp.exec_val oracle costModel]; simpa [TQ] using hv
      · simp only [Prog.init]; omega
  | succ j =>
    obtain ⟨cur, kont, f, m, w, c, bl⟩ := t
    simp only [MReactorRel] at hR
    obtain ⟨hw, hR⟩ := hR
    subst hw
    cases hh : (p.run oracle j).world.halted with
    | true =>
      refine ⟨⟨cur, kont, f, m, (p.run oracle j).world, c, bl⟩, by simp [next, hh]; exact ReachL.refl _, ?_,
        Nat.le_add_right _ _⟩
      simp only [MReactorRel]
      exact ⟨(p.run_halted oracle j hh).symm, Or.inl hh⟩
    | false =>
      rcases hR with h' | ⟨hcur, hk, hf, hv⟩
      · rw [hh] at h'; cases h'
      subst hcur hk
      have hS := stepCode_simH p oracle costModel hH D hmem hooks hSS (p.run oracle j).root (p.run oracle j).world hh ((hH.safe oracle).2 j)
        [.seq (memLoop p)] f m c hf hv
      obtain ⟨s₁, hr₁, hw₁, hc₁, h4⟩ := hS bl
      have hwr : (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle j).root .nil) (p.run oracle j).world).world =
          (p.run oracle (j + 1)).world := Exp.exec_world _ _ _ _ _
      have hcost : (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle j).root .nil) (p.run oracle j).world).steps ≤
          p.stepSteps oracle costModel (j + 1) := Nat.le_refl _
      have hr₀ : ReachL (p.settingH costModel oracle D hmem hooks) (next costModel (p.span D hmem).base oracle ⟨memLoop p, [], f, m,
        (p.run oracle j).world, c, bl⟩) s₁ := by
        have h10 : ((1 : UInt64) = 0) = False := by decide
        rw [next_run hh]; simp only [exec1]
        exact ReachL.step' hh (by
          simp only [exec1, eval_imm, h10, ↓reduceIte]; exact hr₁)
      cases hh' : (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle j).root .nil) (p.run oracle j).world).world.halted with
      | true =>
        refine ⟨s₁, hr₀, ⟨by rw [hw₁, hwr], Or.inl (by rw [hw₁, hh'])⟩, ?_⟩
        simp only at hc₁ ⊢; omega
      | false =>
        rcases h4 with h' | ⟨hcur, hk, hcl, hf', hv', _⟩
        · rw [hh'] at h'; cases h'
        obtain ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ := s₁
        simp only at hcur hk hcl hf' hv' hw₁
        subst hcur hk hw₁ hcl
        have hfb : f₁ BP = D := hf'.trans hf
        refine ⟨⟨memLoop p, [], f₁, m₁, (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle j).root .nil) (p.run oracle j).world).world,
            c + (p.step.exec oracle .nil costModel .nil p.stepHb (.cons (p.run oracle j).root .nil) (p.run oracle j).world).steps,
            bl₁⟩,
          hr₀.trans (ReachL.step' hh' (by simp only [exec1]; exact ReachL.refl _)),
          ⟨hwr, Or.inr ⟨rfl, rfl, hfb, ?_⟩⟩, by simp only; omega⟩
        show Data.reprBytes (p.step.denote oracle .nil (.cons (p.run oracle j).root .nil) (p.run oracle j).world).1 _
        rw [← Exp.exec_val oracle costModel]
        exact hv'

/-- One reactor step of a closed run, `mreactor_stepH` without hooks. -/
theorem mreactor_step (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) (k : Nat) (t : State)
    (hR : MReactorRel p D oracle k t) :
    ∃ t', ReachL (p.setting costModel oracle D hmem) (next costModel (p.span D hmem).base oracle t) t' ∧
      MReactorRel p D oracle (k + 1) t' ∧ t'.clock ≤ t.clock + p.stepSteps oracle costModel k :=
  mreactor_stepH p oracle costModel hH D hmem none (hH.initSound _ fun _ => rfl) (hH.stepSound _ fun _ => rfl) k t hR

/-- `lower` simulates the reactor with factor 1, for every oracle `oracle` and cost model
`costModel`, under the hypotheses of the memory refinement. -/
def lowerSim (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) : FwdSim (p.sem oracle costModel) (Flat.sem costModel D) oracle where
  Idx := Unit
  lt _ _ := False
  wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
  R _ k t := MReactorRel p D oracle k t
  factor := 1
  events_eq := by
    intro _ k t hR
    cases k with
    | zero => simp only [MReactorRel] at hR; obtain ⟨_, rfl⟩ := hR; rfl
    | succ j => simp only [MReactorRel] at hR; exact (congrArg World.events hR.1).symm
  step := by
    intro _ k t k' hR hs
    cases hs
    obtain ⟨t', ⟨n, hn, _⟩, hR', hc⟩ := mreactor_step p oracle costModel hH D hmem k t hR
    rw [Program.span_base] at hn
    refine ⟨(), t', n + 1, ?_, hR', Or.inl (Nat.succ_pos _), ?_⟩
    · rw [run_eq]; exact congrArg some hn
    · show t'.clock + 1 * p.costPrefix oracle costModel k ≤ t.clock + 1 * (p.costPrefix oracle costModel k + p.stepSteps oracle costModel k)
      omega

/-- A program that `lower` accepts has its static memory below `2^47` bytes. -/
theorem lower_memBytes47 {p : Program} {fp : Prog} (h : lower p = .ok fp) :
    p.memBytes < 2 ^ 47 := by
  unfold lower at h
  split at h
  · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
  · cases h

/-- A program that `lower` accepts has its static memory below `2^64` bytes, so its data region
fits at address `0`. -/
theorem lower_memBytes {p : Program} {fp : Prog} (h : lower p = .ok fp) :
    p.memBytes < UInt64.size :=
  Nat.lt_trans (lower_memBytes47 h) (by decide)

/-- The correctness of `lower`, in the form the pipeline composes. If `lower p = .ok fp` and the
program meets the hypotheses of the memory refinement, then for every address `D` of the data
region with room for the program's memory below `2^64`, every oracle and every cost model there is
a forward simulation with factor 1 from the reactor semantics of `p` to the Flat run of `fp`. -/
theorem lower_sound (p : Program) (fp : Prog) (h : lower p = .ok fp) (hH : MemHyp p) (D : UInt64)
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) (costModel : CostModel) (start : Start) :
    ∃ sim : FwdSim (p.sem oracle costModel) (Flat.sem costModel D) oracle, sim.factor = 1 ∧
      ∃ i, sim.R i 0 (fp.init start) := by
  unfold lower at h
  split at h
  · cases h
    exact ⟨lowerSim p oracle costModel hH D hD, rfl, (), start, rfl⟩
  · cases h

/-- The Flat run of a lowered program has the same trace as the source, for every oracle. -/
theorem lower_traceEq (p : Program) (fp : Prog) (h : lower p = .ok fp) (hH : MemHyp p)
    (D : UInt64) (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) (costModel : CostModel)
    (start : Start) :
    TraceEq ((Flat.sem costModel D).traceAt oracle (fp.init start)) (p.events oracle) := by
  obtain ⟨sim, _, i, hR⟩ := lower_sound p fp h hH D hD oracle costModel start
  have h₁ := sim.traceEq (sem_mono costModel D) hR (p.sem_neverStuck oracle costModel oracle 0)
  rw [Program.sem_traceAt] at h₁
  exact h₁.symm.trans (p.traceEq_traceAfter oracle)

/-! ## The lowered program stays in its static memory -/

/-- One transition either keeps the world or leaves the state at `skip`, since only an extern call
changes the world. -/
theorem exec1_world_or_skip (costModel : CostModel) (D : UInt64) (oracle : Oracle) (s : State) :
    (exec1 costModel D oracle s).world = s.world ∨ (exec1 costModel D oracle s).cur = .skip := by
  unfold exec1
  split <;> (try split) <;> simp

/-- A halted state reached from a start that is running or finished is at `skip`. -/
theorem nextN_halted_skip (costModel : CostModel) (D : UInt64) (oracle : Oracle) :
    ∀ (n : Nat) (s : State), (s.world.halted = true → s.cur = .skip) →
      ((nextN costModel D oracle n s).world.halted = true → (nextN costModel D oracle n s).cur = .skip)
  | 0, _, h => h
  | n + 1, s, h => by
    refine nextN_halted_skip costModel D oracle n (next costModel D oracle s) ?_
    cases hh : s.world.halted with
    | true => simp only [next, hh, ite_true]; exact fun _ => h hh
    | false =>
      rw [next_run hh]
      intro hh'
      rcases exec1_world_or_skip costModel D oracle s with e | e
      · rw [e, hh] at hh'; cases hh'
      · exact e

/-- The state a matched reactor state is in makes no memory access. -/
theorem MReactorRel.accIn (p : Program) (D : UInt64) (oracle : Oracle) (M : Span) :
    ∀ (j : Nat) (t : State), MReactorRel p D oracle j t →
      (t.world.halted = true → t.cur = .skip) → AccIn M t
  | 0, t, hR, _ => by simp only [MReactorRel] at hR; obtain ⟨_, rfl⟩ := hR; trivial
  | j + 1, t, hR, hsk => by
    simp only [MReactorRel] at hR
    rcases hR.2 with hh | ⟨hcur, _⟩
    · unfold AccIn; rw [hsk hh]; trivial
    · unfold AccIn; rw [hcur]; trivial

/-- Every state that the lowered program reaches with its data region at `D` accesses memory only
in `[D, D + p.memBytes)`, under the hypotheses of the memory refinement. The reactor simulation
runs through every reachable state, because each reactor step is at least one transition, and its
runs are bounded. -/
theorem lowerProg_accIn (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p) (D : UInt64)
    (hmem : D.toNat + p.memBytes < UInt64.size) (start : Start) (s : State)
    (hs : Reach costModel D oracle ((lowerProg p).init start) s) : AccIn (p.span D hmem) s := by
  have hsk : ∀ m, (nextN costModel D oracle m ((lowerProg p).init start)).world.halted = true →
      (nextN costModel D oracle m ((lowerProg p).init start)).cur = .skip :=
    fun m => nextN_halted_skip costModel D oracle m _ (by intro h; cases h)
  have key : ∀ j, ∃ N, MReactorRel p D oracle j (nextN costModel D oracle N ((lowerProg p).init start)) ∧ j ≤ N ∧
      ∀ m, m < N → AccIn (p.span D hmem) (nextN costModel D oracle m ((lowerProg p).init start)) := by
    intro j
    induction j with
    | zero => exact ⟨0, ⟨start, rfl⟩, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      obtain ⟨N, hR, hjN, hacc⟩ := ih
      obtain ⟨t', ⟨n, hn, hacc'⟩, hR', _⟩ := mreactor_step p oracle costModel hH D hmem j _ hR
      rw [Program.span_base] at hn hacc'
      have e : nextN costModel D oracle (N + (n + 1)) ((lowerProg p).init start) = t' := by
        rw [nextN_add]; exact hn
      refine ⟨N + (n + 1), e ▸ hR', by omega, fun m hm => ?_⟩
      rcases Nat.lt_trichotomy m N with h | h | h
      · exact hacc m h
      · subst h; exact MReactorRel.accIn p D oracle _ j _ hR (hsk m)
      · have := hacc' (m - N - 1) (by omega)
        rwa [show nextN costModel D oracle (m - N - 1) (next costModel D oracle (nextN costModel D oracle N ((lowerProg p).init start))) =
            nextN costModel D oracle m ((lowerProg p).init start) by
          rw [← show nextN costModel D oracle (m - N - 1 + 1) (nextN costModel D oracle N ((lowerProg p).init start)) =
              nextN costModel D oracle (m - N - 1) (next costModel D oracle (nextN costModel D oracle N ((lowerProg p).init start))) from rfl,

            ← nextN_add, show N + (m - N - 1 + 1) = m by omega]] at this
  obtain ⟨m, rfl⟩ := hs
  obtain ⟨N, _, hmN, hacc⟩ := key (m + 1)
  exact hacc m (by omega)

end Millipede.Flat
