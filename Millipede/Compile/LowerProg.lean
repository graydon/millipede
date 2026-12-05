module

public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# `lower` as a forward simulation of the reactor

The main activation's block holds the root at its base, and `lowerProg` first reads that base into
the base pointer. `init` builds the root in place, and each reactor step runs with the root as its
parameter. A step that hands its parameter back in place copies nothing, and any other step writes
its result to a temporary above the root, which is then copied over it. The block has
`Program.mainData` bytes, which hold the root and the larger of the two bodies' own data.

`Flat.lowerSim` says that the Flat run of `lowerProg p` simulates the reactor-level source semantics
with factor 1, for every oracle and cost model and every start whose root block has `p.mainData`
bytes, when every state that the run reaches keeps its live blocks apart. The relation
`MReactorRel` matches states after reactor step `j` that have the source world and have either
halted or reached the reactor loop head with the root's bytes at the running block's base
representing `(p.run oracle j).root`. `mreactor_stepH` runs one reactor step and feeds both
`lowerSim` and `lowerProg_accIn`, which says that every state of such a run makes its memory access
inside a live block.

The hypotheses `MemHyp` are those of the memory refinement: the program is in the lowered fragment,
obeys the block rule and the borrow discipline, has lawful building blocks and is safe; under the
block rule `init` writes nothing bound outside it and `step` writes only its root.
-/

namespace Millipede.Flat

/-- The hypotheses of the memory refinement for a program. This is proof-only evidence: the
refinement property of `init` and `step` for every closed run setting, the block rule, the borrow
discipline, lawful building blocks, and safety. On the lowered fragment the memory refinement theorem
gives the refinement property. -/
structure MemHyp (p : Program) : Prop where
  /-- `init`'s lowering refines it in every closed run -/
  initSound : ∀ run : RunSetting, run.Unhooked → MSoundAt run p.init
  /-- `step`'s lowering refines it in every closed run -/
  stepSound : ∀ run : RunSetting, run.Unhooked → MSoundAt run p.step
  /-- `init` writes nothing bound outside it -/
  initRestr : p.init.Restr []
  /-- `step` writes only its root -/
  stepRestr : p.step.Restr [true]
  /-- `init` obeys the borrow discipline -/
  initFrozen : p.init.Frozen
  /-- `step` obeys the borrow discipline -/
  stepFrozen : p.step.Frozen
  /-- `init`'s building blocks are lawful -/
  initLawful : p.init.Lawful
  /-- `step`'s building blocks are lawful -/
  stepLawful : p.step.Lawful
  /-- the program is safe -/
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

/-- The reactor loop of a lowered program. -/
abbrev memLoop (p : Program) : Stmt :=
  .while .skip (.imm 1) (stepCode p)

/-- One reactor step, in a run setting `run` in which the step's lowering is sound, from a state in
the block state `bl` whose running block has room for `p.mainData` bytes and holds at its base root
bytes that represent `v`: the code simulates the step's `exec` and leaves the root bytes
representing its value. The step runs in place when it hands back its root. Otherwise it runs in
tail mode `none` with the temporary above the root as its destination, and `copyM` copies the
result over the root. -/
theorem stepCode_simH (p : Program) (run : RunSetting) (hH : MemHyp p) (hSS : MSoundAt run p.step)
    (v : p.State.carrier) (w : World) (hw : w.halted = false)
    (hsafe : p.step.safe run.oracle .nil (.cons v .nil) w) (k : List Kont) (f : Frame) (m : Heap)
    (c : Nat) (bl : Blocks) (hsep : bl.Sep) (hroom : p.mainData ≤ bl.cur.size)
    (hf : f BP = bl.cur.base) (hv : Data.reprBytes v (rd m bl.cur.base.toNat p.State.size)) :
    MSimAt run bl ⟨stepCode p, k, f, m, w, c, Blocks.any⟩ k
      (fun v _ h => Data.reprBytes v (rd h bl.cur.base.toNat p.State.size)) (fun _ => False)
      (p.step.exec run.oracle .nil run.costModel .nil p.stepHb (.cons v .nil) w) := by
  -- the root lives at the running block's base `D`, which lies below `2^64`
  have hroom' : p.State.size + p.State.size + p.step.ownData ≤ bl.cur.size := by
    simp only [Program.mainData] at hroom; omega
  have hcl : bl.cur.base.toNat + bl.cur.size < UInt64.size := hsep.2 _ List.mem_cons_self
  generalize hD : bl.cur.base.toNat = D at hcl hv ⊢
  have hfD : f BP = UInt64.ofNat D := by rw [hf, ← hD, UInt64.ofNat_toNat]
  have henv : MEnvRel m D (.cons v .nil) [.own 0] [⟨D, none, none⟩] :=
    ⟨fun _ => VarRel.of_exact (by simpa using hv), trivial, trivial⟩
  have hvs : ∀ tm : Tl, VS [⟨D, none, none⟩] (p.step.VSafe · tm) :=
    fun _ i h => absurd (by cases i <;> rfl) h
  have hhole : HoleAv p.step [⟨D, none, none⟩] := fun i H h => by
    cases i <;> simp at h
  have hlive : ∀ fb, p.State.size ≤ fb → fb ≤ bl.cur.size →
      LiveS bl (D + fb) [p.State] [⟨D, none, none⟩] := fun fb h1 h2 =>
    ⟨⟨Blocks.Covers.cur (by simp; omega) (by simp [SI.sz, SI.lim]; omega),
      by simp [SI.Out, Disj, SI.sz, SI.lim]; omega⟩, trivial⟩
  by_cases hc : p.step.Conf (.whole 0) = true
  · rw [show p.stepHb = .whole 0 by simp [Program.stepHb, ← Exp.conf_whole, hc]]
    have hlay : Lay D p.State.size [p.State] [.own 0] [⟨D, none, none⟩] [true] :=
      ⟨⟨by simp [Loc.off, Loc.size], ⟨rfl, rfl⟩, fun _ => rfl, fun H e => by cases e⟩,
        trivial, trivial⟩
    -- the step runs in place on the root, with the root as its only variable
    have hyp : MHyp run bl p.step (.whole 0)
        ⟨[.own 0], [⟨D, none, none⟩], [true], D, p.State.size⟩ 0 (.cons v .nil) f m w :=
      { conf := hc, tmOk := rfl, restr := hH.stepRestr, lawful := hH.stepLawful
        frozen := hH.stepFrozen, hole := hhole, lay := hlay, dn := by simp [Tl.dsz]
        away := ⟨Or.inl (by simp [Tl.dsz]), Or.inl (by simp [Tl.dsz]), trivial⟩
        base := hD, sep := hsep, bpOk := hfD, envRel := henv,
        safe := Exp.safeArgs_of_safe_nil _ _ _ _ hsafe, notHalted := hw
        room := by dsimp only; omega, vs := hvs _
        sl := SlotHyp.of_none rfl fun i => by cases i <;> rfl
        live := hlive p.State.size (Nat.le_refl _) (by omega) }
    have hS := hSS (.whole 0)
      ⟨[.own 0], [⟨D, none, none⟩], [true], D, p.State.size⟩ 0 (.cons v .nil) k f m w c bl hyp
    simp only [stepCode, hc, ↓reduceIte]
    exact (hS.post fun _ _ hq _ => by simpa [TQ] using hq).weaken fun _ h => h.elim
  · rw [show p.stepHb = .copy by simp [Program.stepHb, ← Exp.conf_whole, hc]]
    have hlay : Lay D (p.State.size + p.State.size) [p.State] [.own 0] [⟨D, none, none⟩]
        [true] :=
      ⟨⟨by simp [Loc.off, Loc.size], ⟨rfl, rfl⟩, fun _ => rfl, fun H e => by cases e⟩,
        trivial, trivial⟩
    -- the step writes its result to the temporary above the root
    have hyp : MHyp run bl p.step .none
        ⟨[.own 0], [⟨D, none, none⟩], [true], D, p.State.size + p.State.size⟩
        p.State.size (.cons v .nil) f m w :=
      { conf := p.step.conf_none, tmOk := trivial, restr := hH.stepRestr
        lawful := hH.stepLawful, frozen := hH.stepFrozen, hole := hhole, lay := hlay
        dn := by simp [Tl.dsz]
        away := ⟨Or.inr (by simp [Loc.off, Loc.size]), by simp [SI.Out, Disj, Tl.dsz], trivial⟩
        base := hD, sep := hsep, bpOk := hfD, envRel := henv,
        safe := Exp.safeArgs_of_safe_nil _ _ _ _ hsafe, notHalted := hw
        room := by dsimp only; omega, vs := hvs _
        sl := SlotHyp.of_none rfl fun i => by cases i <;> rfl
        live := hlive (p.State.size + p.State.size) (by omega) (by omega) }
    have hS := hSS .none
      ⟨[.own 0], [⟨D, none, none⟩], [true], D, p.State.size + p.State.size⟩
      p.State.size (.cons v .nil) (.seq (copyM p.State.size 0 p.State.size) :: k) f m w c bl hyp
    simp only [stepCode, hc, Bool.false_eq_true, ↓reduceIte]
    -- then `copyM` copies the temporary over the root
    have := (MSimAt.seq_intro (k := k) (Q := fun v _ h => Data.reprBytes v (rd h D p.State.size))
      (prot := fun _ => False) hw (MSimAt.bind hS (fun _ => rfl) (fun _ h => h.elim)
        (prot₂ := fun _ => False) (pf₂ := fun _ => False) (pf := fun _ => False)
        (r₂ := ⟨(p.step.exec run.oracle .nil run.costModel .nil .copy (.cons v .nil) w).val,
          (p.step.exec run.oracle .nil run.costModel .nil .copy (.cons v .nil) w).world, 0⟩)
        fun f₁ m₁ hf₁ hq _ hw₁ => by
        obtain ⟨f', hf', hr⟩ := copyB_runs (run := run) (bl := bl) (.slot BP)
          (.slot BP) (by simp) (by simp) p.State.size p.State.size 0 D D f₁ m₁
          (by simp [hf₁, hfD]) (by simp [hf₁, hfD]) (by omega) (by omega) (Or.inr (by omega))
          (Blocks.Covers.cur (by omega) (by omega)) (Blocks.Covers.cur (by omega) (by omega))
        refine MSimAt.done hw₁ hr rfl rfl (by rw [hf' BP (by decide)]) ?_ (fun _ h => h.elim)
        have hq' : Data.reprBytes (p.step.exec run.oracle .nil run.costModel .nil .copy (.cons v .nil) w).val
            (rd m₁ (D + p.State.size) p.State.size) := by simpa [TQ] using hq
        have hB := rd_wr m₁ D (rd m₁ (D + p.State.size) p.State.size) (by simp; omega)
        rw [rd_length] at hB
        simpa [hB] using hq'))
    exact this.of_eq rfl rfl (by simp)

/-- The matching relation of the memory reactor simulation. At step `0` the Flat state is the start
of `lowerProg p` from a start whose root block has `p.mainData` bytes. After reactor step `j` it
has the source world and has either halted or reached the reactor loop with no continuation, the
running block of `p.mainData` bytes at its base pointer and the root's bytes at that base. -/
def MReactorRel (p : Program) (oracle : Oracle) : Nat → State → Prop
  | 0, t => ∃ start : Start, start.root.size = p.mainData ∧ t = (lowerProg p).init start
  | j + 1, t => t.world = (p.run oracle j).world ∧
    (t.world.halted = true ∨
      (t.cur = memLoop p ∧ t.kont = [] ∧ t.blocks.cur.size = p.mainData ∧
        t.frame BP = t.blocks.cur.base ∧
        Data.reprBytes (p.run oracle j).root (rd t.mem t.blocks.cur.base.toNat p.State.size)))

/-- One reactor step in a run setting `run` in which the lowerings of `init` and `step` are sound:
from a state related at reactor step `k`, the run after one transition reaches a state related at
step `k + 1`, with the clock advanced by at most the step's cost. Reactor step `0` sets the base
pointer and runs `init`; a later one enters the loop body and runs `stepCode_simH`. -/
theorem mreactor_stepH (p : Program) (run : RunSetting) (hH : MemHyp p)
    (hIS : MSoundAt run p.init) (hSS : MSoundAt run p.step) (k : Nat) (t : State)
    (hR : MReactorRel p run.oracle k t) :
    ReachLG run (next run.costModel run.oracle t) fun t' =>
      MReactorRel p run.oracle (k + 1) t' ∧
        t'.clock ≤ t.clock + p.stepSteps run.oracle run.costModel k := by
  cases k with
  | zero =>
    obtain ⟨start, hroot, rfl⟩ := hR
    have hroom : p.State.size + p.init.ownData ≤ start.root.size := by
      simp only [hroot, Program.mainData]; omega
    -- the prefix `.block BP` sets the base pointer to the root block's base
    rw [next_run rfl]; simp only [lowerProg, Prog.init, exec1]
    refine ReachLG.step' rfl (ReachLG.step' rfl (ReachLG.step' rfl (ReachLG.withSep fun hsep => ?_)))
    simp only [exec1] at hsep ⊢
    -- `init` runs with no variables and builds the root at offset `0` of the root block
    have hyp : MHyp run (Blocks.start start) p.init .none
        ⟨[], [], [], start.root.base.toNat, p.State.size⟩ 0 .nil
        (Frame.zero.set BP start.root.base) start.heap World.init :=
      { conf := by simp, tmOk := trivial, restr := hH.initRestr, lawful := hH.initLawful
        frozen := hH.initFrozen, hole := fun i H h => by simp at h, lay := trivial
        dn := by simp [Tl.dsz], away := trivial, base := rfl, sep := hsep
        bpOk := by simp [Frame.set_same]
        envRel := trivial, safe := Exp.safeArgs_of_safe_nil _ _ _ _ (hH.safe run.oracle).1, notHalted := rfl
        room := hroom
        vs := fun i h => absurd (by cases i <;> rfl) h, sl := SlotHyp.of_none rfl fun _ => rfl
        live := trivial }
    have hS := hIS .none ⟨[], [], [], start.root.base.toNat, p.State.size⟩ 0 .nil
      [.seq (memLoop p)] (Frame.zero.set BP start.root.base) start.heap World.init 0
      (Blocks.start start) hyp (Blocks.start start) rfl rfl rfl
    rw [Tl.hb_none] at hS
    have hwr : (p.init.exec run.oracle .nil run.costModel .nil .copy .nil World.init).world =
        (p.run run.oracle 0).world := Exp.exec_world _ _ _ _ _
    -- after `init`, one more transition enters the loop
    refine ReachLG.bind hS fun s₁ ⟨hw₁, hc₁, h4⟩ => ?_
    cases hh : (p.init.exec run.oracle .nil run.costModel .nil .copy .nil World.init).world.halted with
    | true =>
      exact ReachLG.refl ⟨⟨by rw [hw₁, hwr], Or.inl (by rw [hw₁, hh])⟩, by
        simp only [Program.stepSteps]; omega⟩
    | false =>
      rcases h4 with h' | ⟨hcur, hk, hcl, hf, hv, _, _, hbc, -⟩
      · rw [hh] at h'; cases h'
      obtain ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ := s₁
      simp only at hcur hk hcl hf hv hw₁ hbc
      subst hcur hk hw₁ hcl
      refine ReachLG.step' hh ?_; simp only [exec1]
      refine ReachLG.refl ⟨⟨hwr, Or.inr ⟨rfl, rfl, ?_, ?_, ?_⟩⟩, ?_⟩
      · simp [hbc, Blocks.start, hroot]
      · simpa [hbc, Blocks.start, Frame.set_same] using hf
      · show Data.reprBytes (p.init.denote run.oracle .nil .nil World.init).1 _
        rw [← Exp.exec_val run.oracle run.costModel]; simpa [TQ, hbc, Blocks.start] using hv
      · simp only [Program.stepSteps]; omega
  | succ j =>
    obtain ⟨cur, kont, f, m, w, c, bl⟩ := t
    simp only [MReactorRel] at hR
    obtain ⟨hw, hR⟩ := hR
    subst hw
    cases hh : (p.run run.oracle j).world.halted with
    | true =>
      refine ReachLG.refl ⟨?_, by simp [next, hh]⟩
      simp only [next, hh, ↓reduceIte, MReactorRel]
      exact ⟨(p.run_halted run.oracle j hh).symm, Or.inl trivial⟩
    | false =>
      rcases hR with h' | ⟨hcur, hk, hsz, hf, hv⟩
      · rw [hh] at h'; cases h'
      subst hcur hk
      have hwr : (p.step.exec run.oracle .nil run.costModel .nil p.stepHb
          (.cons (p.run run.oracle j).root .nil) (p.run run.oracle j).world).world =
          (p.run run.oracle (j + 1)).world := Exp.exec_world _ _ _ _ _
      -- the loop test passes and the body `stepCode` starts
      have h10 : ((1 : UInt64) = 0) = False := by decide
      rw [next_run hh]; simp only [exec1]
      refine ReachLG.step' hh (ReachLG.withSep fun hsep => ?_)
      simp only [exec1, eval_imm, h10, ↓reduceIte] at hsep ⊢
      have hS := stepCode_simH p run hH hSS (p.run run.oracle j).root (p.run run.oracle j).world hh
        ((hH.safe run.oracle).2 j) [.seq (memLoop p)] f m c bl hsep (by omega) hf hv bl rfl rfl rfl
      refine ReachLG.bind hS fun s₁ ⟨hw₁, hc₁, h4⟩ => ?_
      cases hh' : (p.step.exec run.oracle .nil run.costModel .nil p.stepHb
          (.cons (p.run run.oracle j).root .nil) (p.run run.oracle j).world).world.halted with
      | true =>
        exact ReachLG.refl ⟨⟨by rw [hw₁, hwr], Or.inl (by rw [hw₁, hh'])⟩, by
          simp only at hc₁ ⊢; simp only [Program.stepSteps]; omega⟩
      | false =>
        rcases h4 with h' | ⟨hcur, hk, hcl, hf', hv', _, _, hbc, -⟩
        · rw [hh'] at h'; cases h'
        obtain ⟨cur, kont, f₁, m₁, w₁, c₁, bl₁⟩ := s₁
        simp only at hcur hk hcl hf' hv' hw₁ hbc
        subst hcur hk hw₁ hcl
        refine ReachLG.step' hh' ?_; simp only [exec1]
        refine ReachLG.refl ⟨⟨hwr, Or.inr ⟨rfl, rfl, ?_, ?_, ?_⟩⟩, ?_⟩
        · simpa [hbc] using hsz
        · simpa [hbc] using hf'.trans hf
        · show Data.reprBytes (p.step.denote run.oracle .nil (.cons (p.run run.oracle j).root .nil)
            (p.run run.oracle j).world).1 _
          rw [← Exp.exec_val run.oracle run.costModel]
          simpa [hbc] using hv'
        · simp only [Program.stepSteps]; omega

/-- The closed run setting of cost model `costModel` and oracle `oracle`, which hooks no callee. -/
abbrev closedRun (costModel : CostModel) (oracle : Oracle) : RunSetting := { costModel, oracle }

/-- One reactor step of a closed run, `mreactor_stepH` with the lowerings' soundness from
`MemHyp`. -/
theorem mreactor_step (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (k : Nat) (t : State) (hR : MReactorRel p oracle k t) :
    ReachLG (closedRun costModel oracle) (next costModel oracle t) fun t' =>
      MReactorRel p oracle (k + 1) t' ∧ t'.clock ≤ t.clock + p.stepSteps oracle costModel k :=
  mreactor_stepH p (closedRun costModel oracle) hH (hH.initSound _ fun _ => rfl)
    (hH.stepSound _ fun _ => rfl) k t hR

/-- A state reachable from `s` is reachable after every further run. -/
theorem Reach.nextN {costModel : CostModel} {oracle : Oracle} {s t : State}
    (h : Reach costModel oracle s t) (m : Nat) : Reach costModel oracle s (nextN costModel oracle m t) := by
  obtain ⟨n, rfl⟩ := h; exact ⟨n + m, nextN_add ..⟩

/-- `lower` simulates the reactor with factor 1, for every oracle `oracle` and cost model
`costModel`, from a start `start` whose root block has `p.mainData` bytes, under the hypotheses of
the memory refinement, when every state reachable from the start keeps its live blocks apart. The
relation adds to `MReactorRel` that the Flat state is reachable, so that its blocks are apart. -/
def lowerSim (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (start : Start)
    (hsep : ∀ s, Reach costModel oracle ((lowerProg p).init start) s → s.blocks.Sep) :
    FwdSim (p.sem oracle costModel) (Flat.sem costModel) oracle where
  Idx := Unit
  lt _ _ := False
  wf := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩
  R _ k t := Reach costModel oracle ((lowerProg p).init start) t ∧ MReactorRel p oracle k t
  factor := 1
  events_eq := by
    intro _ k t ⟨_, hR⟩
    cases k with
    | zero => obtain ⟨_, _, rfl⟩ := hR; rfl
    | succ j => exact (congrArg World.events hR.1).symm
  step := by
    intro _ k t k' ⟨hreach, hR⟩ hs
    cases hs
    -- the closed run of the reactor step ends related, since every state on it is reachable
    obtain ⟨n, -, hp⟩ := mreactor_step p oracle costModel hH k t hR
    have hr : ∀ m, Reach costModel oracle ((lowerProg p).init start)
        (nextN costModel oracle m (next costModel oracle t)) := fun m => by
      have := hreach.nextN (1 + m); rwa [nextN_add] at this
    obtain ⟨hR', hc⟩ := hp fun m _ => hsep _ (hr m)
    refine ⟨(), _, n + 1, ?_, ⟨hr n, hR'⟩, Or.inl (Nat.succ_pos _), ?_⟩
    · rw [run_eq]; rfl
    · change (nextN costModel oracle n (next costModel oracle t)).clock ≤ _ at hc
      show (nextN costModel oracle n (next costModel oracle t)).clock + 1 * p.costPrefix oracle costModel k ≤
        t.clock + 1 * (p.costPrefix oracle costModel k + p.stepSteps oracle costModel k)
      omega

/-- The start of a lowered program is related at reactor step `0`. -/
theorem lowerSim_init (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (start : Start) (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Reach costModel oracle ((lowerProg p).init start) s → s.blocks.Sep) :
    (lowerSim p oracle costModel hH start hsep).R () 0 ((lowerProg p).init start) :=
  ⟨Reach.refl _, start, hroot, rfl⟩

/-- The program that `lower` accepts is `lowerProg p`. -/
theorem lower_eq {p : Program} {fp : Prog} (h : lower p = .ok fp) : fp = lowerProg p := by
  unfold lower at h
  split at h
  · cases h; rfl
  · cases h

/-- The Flat run of a lowered program has the same trace as the source, for every oracle and cost
model, from a start whose root block has `p.mainData` bytes, when every reachable state keeps its
live blocks apart. -/
theorem lower_traceEq (p : Program) (fp : Prog) (h : lower p = .ok fp) (hH : MemHyp p)
    (oracle : Oracle) (costModel : CostModel) (start : Start) (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Reach costModel oracle (fp.init start) s → s.blocks.Sep) :
    TraceEq ((Flat.sem costModel).traceAt oracle (fp.init start)) (p.events oracle) := by
  obtain rfl := lower_eq h
  have hR := lowerSim_init p oracle costModel hH start hroot hsep
  have h₁ := (lowerSim p oracle costModel hH start hsep).traceEq (sem_mono costModel) hR
    (p.sem_neverStuck oracle costModel oracle 0)
  rw [Program.sem_traceAt] at h₁
  exact h₁.symm.trans (p.traceEq_traceAfter oracle)

/-! ## The lowered program's accesses lie in live blocks -/

/-- One transition either keeps the world or leaves the state at `skip`, since only an extern call
changes the world. -/
theorem exec1_world_or_skip (costModel : CostModel) (oracle : Oracle) (s : State) :
    (exec1 costModel oracle s).world = s.world ∨ (exec1 costModel oracle s).cur = .skip := by
  unfold exec1
  split <;> (try split) <;> simp

/-- A halted state reached from a start that is running or finished is at `skip`. -/
theorem nextN_halted_skip (costModel : CostModel) (oracle : Oracle) :
    ∀ (n : Nat) (s : State), (s.world.halted = true → s.cur = .skip) →
      ((nextN costModel oracle n s).world.halted = true → (nextN costModel oracle n s).cur = .skip)
  | 0, _, h => h
  | n + 1, s, h => by
    refine nextN_halted_skip costModel oracle n (next costModel oracle s) ?_
    cases hh : s.world.halted with
    | true => simp only [next, hh, ite_true]; exact fun _ => h hh
    | false =>
      rw [next_run hh]
      intro hh'
      rcases exec1_world_or_skip costModel oracle s with e | e
      · rw [e, hh] at hh'; cases hh'
      · exact e

/-- A matched reactor state that is at `skip` once halted makes no memory access. -/
theorem MReactorRel.accIn {p : Program} {oracle : Oracle} :
    ∀ {j : Nat} {t : State}, MReactorRel p oracle j t →
      (t.world.halted = true → t.cur = .skip) → AccIn t
  | 0, t, hR, _ => by obtain ⟨_, _, rfl⟩ := hR; trivial
  | j + 1, t, hR, hsk => by
    rcases hR.2 with hh | ⟨hcur, _⟩
    · unfold AccIn; rw [hsk hh]; trivial
    · unfold AccIn; rw [hcur]; trivial

/-- The state that the lowered program reaches after `M` transitions from a start whose root block
has `p.mainData` bytes makes its memory access inside a live block, under the hypotheses of the
memory refinement, when the live blocks stayed apart up to that state. The reactor simulation runs
through every state, because each reactor step is at least one transition, and the refinement
gives the access of each state that a reactor step passes through. -/
theorem lowerProg_accIn (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (start : Start) (hroot : start.root.size = p.mainData) (M : Nat)
    (hsep : ∀ m, m ≤ M → (nextN costModel oracle m ((lowerProg p).init start)).blocks.Sep) :
    AccIn (nextN costModel oracle M ((lowerProg p).init start)) := by
  -- reactor step `j` ends at a transition count `N ≥ j`, with every earlier access in a live block
  have key : ∀ j, ∃ N, j ≤ N ∧
      (∀ m, m < N → m ≤ M → AccIn (nextN costModel oracle m ((lowerProg p).init start))) ∧
      (N ≤ M → MReactorRel p oracle j (nextN costModel oracle N ((lowerProg p).init start))) := by
    intro j
    induction j with
    | zero => exact ⟨0, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ => ⟨start, hroot, rfl⟩⟩
    | succ j ih =>
      obtain ⟨N, hjN, hacc, hR⟩ := ih
      by_cases hNM : N ≤ M
      · obtain ⟨n, ha, hp⟩ := mreactor_step p oracle costModel hH j _ (hR hNM)
        have shift : ∀ i, nextN costModel oracle i
            (next costModel oracle (nextN costModel oracle N ((lowerProg p).init start))) =
            nextN costModel oracle (N + 1 + i) ((lowerProg p).init start) := fun i => by
          rw [nextN_add, nextN_add]; rfl
        have hsepAt : ∀ i, N + 1 + i ≤ M → SepN (closedRun costModel oracle) i
            (next costModel oracle (nextN costModel oracle N ((lowerProg p).init start))) :=
          fun i hi k hk => by rw [shift]; exact hsep _ (by omega)
        refine ⟨N + 1 + n, by omega, fun m hm hmM => ?_, fun hle => by
          rw [← shift]; exact (hp (hsepAt n hle)).1⟩
        rcases Nat.lt_trichotomy m N with h | h | h
        · exact hacc m h hmM
        · subst h
          exact (hR hNM).accIn (nextN_halted_skip costModel oracle m _ (by intro h; cases h))
        · have := ha (m - N - 1) (by omega) (hsepAt _ (by omega))
          rwa [shift, show N + 1 + (m - N - 1) = m by omega] at this
      · exact ⟨N + 1, by omega, fun m hm hmM => hacc m (by omega) hmM,
          fun h => absurd (by omega : N ≤ M) hNM⟩
  obtain ⟨N, hMN, hacc, -⟩ := key (M + 1)
  exact hacc M (by omega) (Nat.le_refl _)

end Millipede.Flat
