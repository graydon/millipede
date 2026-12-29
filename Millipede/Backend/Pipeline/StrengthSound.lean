module

public import Millipede.Backend.Pipeline.StrengthCheck

/-!
# The soundness of the checker of strength reduction

`check_sound` says that whatever `Strength.check` accepts returns what the function returns. It
joins `padded_keeps`, for the old code padded with `tick 0`, with `lockstep_keeps`, for the new
code against the padded one.

`lockstep_keeps` runs the two codes step for step (`runSteps_lockstep`) under `Sim`: the runs
differ only in their slots' words, and the analysis's state at the index relates those words
(`Abs.Relates`). `verify_ok` turns the checker's verdict into `Verified`, and `post_sound` takes
one step at an allowed pair of instructions. A fact holds after an instruction as `transfer` moves
it, by `after_holds` and `gen_holds`, which rest on a step changing only what it writes
(`step_other`) and on the arithmetic of a step of a fact's slot or index.
-/

namespace Millipede.Backend.Strength

open Millipede.Lin
open Millipede.Flat (BinOp)

/-! ## What the facts mean -/

section Sound

variable {width : Nat}

/-- The word a fact's right side denotes. -/
@[expose]
public def Fact.value (fact : Fact) (vals : Nat → Word width) : Word width :=
  (match fact.base with
    | some base => vals base
    | none => 0) +
    (vals fact.idx + BitVec.ofNat width fact.add) * BitVec.ofNat width fact.scale

/-- A fact holds of a valuation. -/
@[expose]
public def Fact.Holds (vals : Nat → Word width) (fact : Fact) : Prop :=
  vals fact.dst = fact.value vals

/-- A fact's right side depends only on the slots it reads. -/
private theorem Fact.value_congr {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x ∈ fact.reads, vals' x = vals x) : fact.value vals' = fact.value vals := by
  cases hbase : fact.base <;> simp_all [Fact.value, Fact.reads]

/-- A fact still holds where no slot it names changed. -/
private theorem Fact.holds_keep {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x, fact.mentions x → vals' x = vals x) (holds : fact.Holds vals) :
    fact.Holds vals' := by
  unfold Fact.Holds at *
  rw [same fact.dst (by simp [Fact.mentions]), holds]
  exact (Fact.value_congr fun x hx => same x (by simp [Fact.mentions, hx])).symm

/-- A step of an instruction that is not a call changes only the slots it writes. -/
private theorem step_other (run : Opt.StepRun width)
    (notCall : ∀ sym args dsts cCall, run.instr ≠ .call sym args dsts cCall) {x : Nat}
    (hx : x ∉ defsOf run.instr) : run.next.vals x = run.state.vals x :=
  Opt.step_noncall_vals run notCall hx

/-- A step of `bin` sets its destination. -/
private theorem step_bin_vals (run : Opt.StepRun width) {dst : Nat} {op : BinOp}
    {lhs rhs : Operand Nat} (hI : run.instr = .bin dst op lhs rhs) :
    run.next.vals =
      setVal run.state.vals dst
        (op.eval (Operand.eval run.state.vals lhs) (Operand.eval run.state.vals rhs)) := by
  have hc := run.atPc
  have h := run.stepped
  rw [hI] at hc
  rw [step_bin run.setting hc] at h
  rw [← Config.running.inj (Option.some.inj h)]

/-- What `slotStep` finds. -/
private theorem slotStep_some {instr : Instr Nat} {step : SlotStep}
    (h : slotStep instr = some step) :
    instr = .bin step.slot .add (.loc step.slot) (.imm step.amount) := by
  unfold slotStep at h
  split at h
  · split at h
    · cases h
      subst_vars
      rfl
    · cases h
  · cases h

/-- The arithmetic of a fact whose slot steps: `(i + (a + e / k)) * k = (i + a) * k + e`. -/
private theorem step_slot_arith (a e k : Nat) (x base : Word width) (dvd : e % k = 0) :
    base + (x + BitVec.ofNat width (a + e / k)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k + BitVec.ofNat width e := by
  have he : e = e / k * k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero dvd)).symm
  conv =>
    rhs
    rw [he]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
  grind

/-- The arithmetic of a fact whose index steps: `((i + e) + (a - e)) * k = (i + a) * k`. -/
private theorem step_idx_arith (a e k : Nat) (x base : Word width) (le : e ≤ a) :
    base + ((x + BitVec.ofNat width e) + BitVec.ofNat width (a - e)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k := by
  have ha : a = e + (a - e) := by omega
  conv =>
    rhs
    rw [ha]
  simp only [BitVec.ofNat_add]
  grind

/-- Helper for `after_holds` when `run.instr` is a `slotStep` increment on `step.slot`. -/
private theorem after_holds_slotStep (run : Opt.StepRun width) {step : SlotStep}
    (hstep : slotStep run.instr = some step) {fact fact' : Fact} (holds : fact.Holds run.state.vals)
    (after :
      (if
            fact.dst = step.slot ∧
              step.slot ∉ fact.reads ∧ 0 < fact.scale ∧ step.amount % fact.scale = 0 then
          some { fact with add := fact.add + step.amount / fact.scale }
        else
          if
              fact.idx = step.slot ∧
                fact.dst ≠ step.slot ∧ fact.base ≠ some step.slot ∧ step.amount ≤ fact.add then
            some { fact with add := fact.add - step.amount }
          else if fact.mentions step.slot then none else some fact) =
        some fact') :
    fact'.Holds run.next.vals := by
  have eq := slotStep_some hstep
  have vals := step_bin_vals run eq
  simp only [Operand.eval, BinOp.eval] at vals
  have same : ∀ x, x ≠ step.slot → run.next.vals x = run.state.vals x := fun x hx => by
    rw [vals]
    simp [setVal, hx]
  split at after
  · rename_i c1
    have hdst : fact.dst = step.slot := by simp [c1]
    have notRead : step.slot ∉ fact.reads := by simp [c1]
    have dvd : step.amount % fact.scale = 0 := by simp [c1]
    simp only [Option.some.injEq] at after
    subst after
    have reads : ∀ x ∈ fact.reads, run.next.vals x = run.state.vals x := fun x hx =>
      same x (by grind)
    unfold Fact.Holds
    rw [Fact.value_congr (fact := { fact with add := fact.add + step.amount / fact.scale }) reads,
      vals, hdst]
    simp only [setVal, ↓reduceIte]
    rw [← hdst, holds]
    simp only [Fact.value]
    exact (step_slot_arith fact.add step.amount fact.scale (run.state.vals fact.idx) _ dvd).symm
  · split at after
    · rename_i c2
      have hidx : step.slot = fact.idx := by grind
      have ne : fact.dst ≠ step.slot := by simp [c2]
      have nb : fact.base ≠ some step.slot := by simp [c2]
      have le : step.amount ≤ fact.add := by simp [c2]
      simp only [Option.some.injEq] at after
      subst after
      unfold Fact.Holds
      rw [same _ ne, holds]
      cases hbase : fact.base with
      | none =>
        simp only [Fact.value, hbase, vals, setVal, ← hidx, ↓reduceIte]
        exact (step_idx_arith fact.add step.amount fact.scale (run.state.vals step.slot) 0 le).symm
      | some b =>
        have hb : b ≠ step.slot := fun e => nb (by rw [hbase, e])
        simp only [Fact.value, hbase, vals, setVal, hb, ← hidx, ↓reduceIte]
        exact
          (step_idx_arith fact.add step.amount fact.scale (run.state.vals step.slot)
              (run.state.vals b) le).symm
    · split at after
      · simp at after
      · rename_i free
        simp only [Option.some.injEq] at after
        subst after
        exact
          Fact.holds_keep
            (fun x hx =>
              same x fun e =>
                free
                  (by
                    rw [← e]
                    exact hx))
            holds

/-- A fact that holds before an instruction holds after it as `Fact.after` moves it. -/
private theorem after_holds (run : Opt.StepRun width) {fact fact' : Fact}
    (holds : fact.Holds run.state.vals) (after : fact.after run.instr = some fact') :
    fact'.Holds run.next.vals := by
  unfold Fact.after at after
  split at after
  · simp at after
  rename_i notCall
  have other : ∀ x, x ∉ defsOf run.instr → run.next.vals x = run.state.vals x := fun x hx =>
    step_other run (fun sym args dsts cCall eq => notCall sym args dsts cCall eq) hx
  split at after
  · rename_i step hstep
    exact after_holds_slotStep run hstep holds after
  · split at after
    · simp at after
    · rename_i free
      simp only [Option.some.injEq] at after
      subst after
      exact
        Fact.holds_keep (fun x hx => other x fun mem => free (List.any_eq_true.mpr ⟨x, mem, hx⟩))
          holds

/-- The facts an instruction establishes hold after it. -/
private theorem gen_holds (run : Opt.StepRun width) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds run.state.vals) (track : Nat → Bool) :
    ∀ fact ∈ gen track facts run.instr, fact.Holds run.next.vals := by
  intro fact mem
  unfold gen at mem
  split at mem
  · rename_i dst op lhs rhs hBin
    split at mem
    · have vals := step_bin_vals run hBin
      unfold genBin at mem
      split at mem
      · split at mem
        · rename_i ne
          simp only [List.mem_singleton] at mem
          subst mem
          simp only [Fact.Holds, Fact.value, vals, setVal, ↓reduceIte, ne, Operand.eval, BinOp.eval,
            BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.zero_add]
        · simp at mem
      · rename_i idx
        split at mem
        · rename_i ne
          simp only [List.mem_append, List.mem_filterMap] at mem
          rcases mem with plain | ⟨fact₀, mem₀, carried⟩
          · split at plain
            · rename_i ne'
              simp only [List.mem_singleton] at plain
              subst plain
              simp only [Fact.Holds, Fact.value, vals, setVal, ↓reduceIte, ne, ne', Operand.eval,
                BinOp.eval, BitVec.add_zero, BitVec.mul_one]
            · simp at plain
          · split at carried
            · rename_i cond
              obtain ⟨hdst, hbase, hidx⟩ := cond
              simp only [Option.some.injEq] at carried
              subst carried
              have h₀ := holds fact₀ mem₀
              simp only [Fact.Holds, Fact.value, hbase, hdst] at h₀
              simp only [Fact.Holds, Fact.value, vals, setVal, ↓reduceIte, ne, hidx, Operand.eval,
                BinOp.eval, h₀, BitVec.ofNat_eq_ofNat, BitVec.zero_add]
            · simp at carried
        · simp at mem
      · simp at mem
    · simp at mem
  · simp at mem

/-- The facts `transfer` gives hold after the instruction when the facts before it held. -/
public theorem transfer_holds (run : Opt.StepRun width) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds run.state.vals) (track : Nat → Bool) :
    ∀ fact ∈ transfer track facts run.instr, fact.Holds run.next.vals := by
  intro fact mem
  simp only [transfer, List.mem_append, List.mem_filterMap] at mem
  rcases mem with ⟨fact₀, mem₀, after⟩ | mem
  · exact after_holds run (holds fact₀ mem₀) after
  · exact gen_holds run holds track fact mem

/-! ## One index of the two codes -/

/-- The words of the old run's and the new run's slots, as an analysis state allows them: equal
outside the slots that may differ, and each run's facts hold. This is proof-only evidence. -/
public structure Abs.Relates (abs : Abs) (vals vals' : Nat → Word width) : Prop where
  /-- the slots that may not differ agree -/
  agree : ∀ x, x ∉ abs.diverged → vals' x = vals x
  /-- the facts of the old run hold -/
  old : ∀ fact ∈ abs.old, fact.Holds vals
  /-- the facts of the new run hold -/
  new : ∀ fact ∈ abs.new, fact.Holds vals'

/-- A state that knows less relates whatever a state that knows more relates. -/
public theorem Abs.Relates.mono {a b : Abs} {vals vals' : Nat → Word width} (le : a.le b = true)
    (rel : a.Relates vals vals') : b.Relates vals vals' := by
  simp only [Abs.le, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at le
  obtain ⟨⟨diverged, old⟩, new⟩ := le
  exact
    ⟨fun x hx => rel.agree x fun mem => hx (diverged x mem), fun fact mem =>
      rel.old fact (old fact mem), fun fact mem => rel.new fact (new fact mem)⟩

/-- A `mov`, `bin` or `frameAddr` sets its destination and goes on. -/
private theorem step_pure (setting : Setting Nat width) (pos : Opt.CodeAt) {state : State Nat width}
    {dst : Nat} (hpc : pos.pc = state.pc) (pure : pureDst pos.instr = some dst) :
    ∃ value, step setting pos.code state = some (state.next (setVal state.vals dst value)) := by
  have hc : pos.code[state.pc]? = some pos.instr := by
    rw [← hpc]
    exact pos.atPc
  cases hI : pos.instr <;> simp only [hI, pureDst, Option.some.injEq, reduceCtorEq] at pure <;>
    subst pure
  · rw [hI] at hc
    exact ⟨_, step_mov setting hc⟩
  · rw [hI] at hc
    exact ⟨_, step_bin setting hc⟩
  · rw [hI] at hc
    exact ⟨_, step_frameAddr setting hc⟩

/-- What a step of the old code and a step of the new code leave, under the state `after`: the
same return, or running states at the same index that the state relates. This is a `Prop`. -/
public def Matched (after : Abs) : Config Nat width → Config Nat width → Prop
  | .returned out, .returned out' => out' = out
  | .running next, .running next' =>
    next' = { next with vals := next'.vals } ∧ after.Relates next.vals next'.vals
  | _, _ => False

/-- The old run and the new run at the same index, where the checker allows the pair of
instructions there and the state `abs` relates the runs. This is proof-only evidence. -/
public structure PairAt (track : Nat → Bool) (code code' : List (Instr Nat))
    (state state' : State Nat width) (abs after : Abs) (instr instr' : Instr Nat) : Prop where
  /-- the old instruction -/
  old : code[state.pc]? = some instr
  /-- the new instruction -/
  new : code'[state.pc]? = some instr'
  /-- the checker allows the pair and gives the state after it -/
  post : post track abs instr instr' = some after
  /-- the runs differ only in their slots' words -/
  rest : state' = { state with vals := state'.vals }
  /-- the state relates the runs -/
  rel : abs.Relates state.vals state'.vals
  /-- the codes find every label at the same index -/
  labels : ∀ l, findLabel code' l = findLabel code l

/-- Context bundling the data for `post_sound`. This is data. -/
public structure PostCtx (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- tracked-slot predicate -/
  track : Nat → Bool
  /-- old padded code -/
  code : List (Instr Nat)
  /-- new strength-reduced code -/
  code' : List (Instr Nat)
  /-- state of the old run -/
  state : State Nat width
  /-- state of the new run -/
  state' : State Nat width
  /-- analysis state before the instruction pair -/
  abs : Abs
  /-- analysis state after the instruction pair -/
  after : Abs
  /-- instruction in `code` -/
  instr : Instr Nat
  /-- instruction in `code'` -/
  instr' : Instr Nat

/-- Helper for `post_sound` when both codes execute the same instruction. -/
private theorem post_sound_same (ctx : PostCtx width)
    (pair :
      PairAt ctx.track ctx.code ctx.code' ctx.state ctx.state' ctx.abs ctx.after ctx.instr
        ctx.instr')
    {config : Config Nat width} (h : step ctx.setting ctx.code ctx.state = some config)
    (same : ctx.instr' = ctx.instr) :
    ∃ config',
      step ctx.setting ctx.code' ctx.state' = some config' ∧ Matched ctx.after config config' := by
  have pc : ctx.state'.pc = ctx.state.pc := by rw [pair.rest]
  have new : ctx.code'[ctx.state'.pc]? = some ctx.instr := by
    rw [pc, ← same]
    exact pair.new
  have hpost := pair.post
  unfold post at hpost
  simp only [same, ↓reduceIte] at hpost
  split at hpost
  · simp at hpost
  rename_i free
  simp only [Option.some.injEq] at hpost
  have sameInstr : SameInstr ctx.code ctx.code' ctx.state ctx.state' ctx.instr :=
    ⟨pair.old, new, by rw [pair.rest], fun x mem =>
      pair.rel.agree x fun d => free (List.any_eq_true.mpr ⟨x, mem, by simpa using d⟩),
      fun l p hp => ⟨p, by rw [pair.labels, hp]⟩⟩
  obtain ⟨config', h', alike⟩ :=
    step_same ⟨ctx.setting, ctx.code, ctx.code', ctx.state, ctx.state', ctx.instr⟩ sameInstr h
  refine ⟨config', h', ?_⟩
  cases config with
  | returned out =>
    cases config' with
    | running _ => cases alike
    | returned out' => exact alike
  | running next =>
    cases config' with
    | returned _ => cases alike
    | running next' =>
      obtain ⟨hrest, agree, moved⟩ := alike
      have samePc : next'.pc = next.pc := by
        rcases moved with ⟨fall, fall'⟩ | ⟨l, found, found'⟩
        · rw [fall, fall', pc]
        · rw [pair.labels, found] at found'
          exact (Option.some.inj found').symm
      rw [← hpost]
      refine
        ⟨by rw [hrest, samePc], fun x hx => agree x ?_,
          transfer_holds ⟨ctx.setting, ctx.code, ctx.state, next, ctx.instr, pair.old, h⟩
            pair.rel.old ctx.track,
          transfer_holds ⟨ctx.setting, ctx.code', ctx.state', next', ctx.instr, new, h'⟩
            pair.rel.new ctx.track⟩
      simp only [List.mem_filter, not_and, decide_eq_true_eq] at hx
      by_cases d : x ∈ ctx.abs.diverged
      · exact Or.inr (by simpa using hx d)
      · exact Or.inl (pair.rel.agree x d)

/-- Helper for `post_sound` when a pure instruction in `code'` pairs with `tick 0` in `code`. -/
private theorem post_sound_insert (ctx : PostCtx width)
    (pair :
      PairAt ctx.track ctx.code ctx.code' ctx.state ctx.state' ctx.abs ctx.after ctx.instr
        ctx.instr')
    {config : Config Nat width} (h : step ctx.setting ctx.code ctx.state = some config)
    (isTick : ctx.instr = .tick 0) :
    ∃ config',
      step ctx.setting ctx.code' ctx.state' = some config' ∧ Matched ctx.after config config' := by
  have pc : ctx.state'.pc = ctx.state.pc := by rw [pair.rest]
  have new : ctx.code'[ctx.state'.pc]? = some ctx.instr' := by
    rw [pc]
    exact pair.new
  have hpost := pair.post
  unfold post at hpost
  by_cases heq : ctx.instr' = ctx.instr
  · exact post_sound_same ctx pair h heq
  · simp only [heq, ↓reduceIte] at hpost
    simp only [isTick, ↓reduceIte] at hpost
    obtain ⟨dst, hdst, hafter⟩ := Option.map_eq_some_iff.mp hpost
    have hOld : ctx.code[ctx.state.pc]? = some (.tick 0) := by
      rw [← isTick]
      exact pair.old
    rw [step_tick ctx.setting hOld] at h
    cases h
    obtain ⟨value, h'⟩ := step_pure ctx.setting ⟨ctx.code', ctx.state'.pc, ctx.instr', new⟩ rfl hdst
    refine ⟨_, h', ?_⟩
    rw [← hafter]
    simp only [State.next, Matched]
    refine
      ⟨by
        rw [pair.rest]
        simp, fun x hx => ?_, pair.rel.old,
        transfer_holds ⟨ctx.setting, ctx.code', ctx.state', _, ctx.instr', new, h'⟩ pair.rel.new
          ctx.track⟩
    simp only [List.mem_cons, not_or] at hx
    simp only [setVal, hx.1, ↓reduceIte, pair.rel.agree x hx.2]

/-- Helper for `post_sound` when a dropped pure instruction in `code` pairs with `tick 0` in
`code'`. -/
private theorem post_sound_drop (ctx : PostCtx width)
    (pair :
      PairAt ctx.track ctx.code ctx.code' ctx.state ctx.state' ctx.abs ctx.after ctx.instr
        ctx.instr')
    {config : Config Nat width} (h : step ctx.setting ctx.code ctx.state = some config)
    (isTick : ctx.instr' = .tick 0) :
    ∃ config',
      step ctx.setting ctx.code' ctx.state' = some config' ∧ Matched ctx.after config config' := by
  have pc : ctx.state'.pc = ctx.state.pc := by rw [pair.rest]
  have hNew : ctx.code'[ctx.state'.pc]? = some (.tick 0) := by
    rw [pc, ← isTick]
    exact pair.new
  have hpost := pair.post
  unfold post at hpost
  by_cases heq : ctx.instr' = ctx.instr
  · exact post_sound_same ctx pair h heq
  · have hnotOld : ctx.instr ≠ .tick 0 := fun h0 => heq (isTick.trans h0.symm)
    simp only [heq, ↓reduceIte] at hpost
    simp only [hnotOld, isTick, ↓reduceIte] at hpost
    obtain ⟨dst, hdst, hafter⟩ := Option.map_eq_some_iff.mp hpost
    obtain ⟨value, hstep⟩ :=
      step_pure ctx.setting ⟨ctx.code, ctx.state.pc, ctx.instr, pair.old⟩ rfl hdst
    rw [hstep] at h
    cases h
    refine ⟨_, step_tick ctx.setting hNew, ?_⟩
    rw [← hafter]
    simp only [State.next, Matched]
    refine
      ⟨by
        rw [pair.rest]
        simp, ?_⟩
    have old' :=
      transfer_holds ⟨ctx.setting, ctx.code, ctx.state, _, ctx.instr, pair.old, hstep⟩ pair.rel.old
        ctx.track
    refine ⟨fun x hx => ?_, old', pair.rel.new⟩
    dsimp only at hx
    by_cases hd : x = dst
    · subst hd
      split at hx
      · rename_i agrees
        obtain ⟨fact, mem, ok⟩ := List.any_eq_true.mp agrees
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq] at ok
        obtain ⟨⟨hdst', inNew⟩, reads⟩ := ok
        have holdsOld := old' fact mem
        have holdsNew := pair.rel.new fact inNew
        unfold Fact.Holds at holdsOld holdsNew
        dsimp only at holdsOld
        subst hdst'
        rw [holdsNew, holdsOld]
        exact
          (Fact.value_congr fun y hy => by
              obtain ⟨ne, notDiv⟩ := reads y hy
              simp only [setVal, ne, ↓reduceIte, pair.rel.agree y (by simpa using notDiv)]).symm
      · exact absurd (.head _) hx
    · have notDiv : x ∉ ctx.abs.diverged := by
        split at hx
        · exact fun h => hx (List.mem_filter.mpr ⟨h, decide_eq_true hd⟩)
        · exact fun h => hx (.tail _ h)
      simp only [setVal, hd, ↓reduceIte, pair.rel.agree x notDiv]

/-- One step of the old code is one step of the new code at an allowed pair, and the state after
the pair relates what they leave. -/
public theorem post_sound (ctx : PostCtx width)
    (pair :
      PairAt ctx.track ctx.code ctx.code' ctx.state ctx.state' ctx.abs ctx.after ctx.instr
        ctx.instr')
    {config : Config Nat width} (h : step ctx.setting ctx.code ctx.state = some config) :
    ∃ config',
      step ctx.setting ctx.code' ctx.state' = some config' ∧ Matched ctx.after config config' := by
  have hpost := pair.post
  unfold post at hpost
  split at hpost
  · exact post_sound_same ctx pair h ‹_›
  · split at hpost
    · exact post_sound_insert ctx pair h ‹_›
    · split at hpost
      · exact post_sound_drop ctx pair h ‹_›
      · simp at hpost

/-! ## The whole run -/

/-- What `verifyFrom` establishes: the codes have the same length, and the check holds at every
index. -/
private theorem verifyFrom_ok {check : Nat → Instr Nat → Instr Nat → Bool} :
    ∀ {j : Nat} {code code' : List (Instr Nat)},
      verifyFrom check j code code' = true →
        code.length = code'.length ∧
          ∀ i instr instr',
            code[i]? = some instr → code'[i]? = some instr' → check (j + i) instr instr' = true
  | _, [], [], _ => ⟨rfl, fun _ _ _ h => nomatch h⟩
  | _, [], _ :: _, h => by simp [verifyFrom] at h
  | _, _ :: _, [], h => by simp [verifyFrom] at h
  | j, instr :: rest, instr' :: rest', h => by
    simp only [verifyFrom, Bool.and_eq_true] at h
    obtain ⟨len, at_⟩ := verifyFrom_ok h.2
    refine ⟨by simp [len], fun i o n ho hn => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho hn
      subst ho hn
      exact h.1
    | succ i =>
      rw [Nat.add_comm i 1, ← Nat.add_assoc]
      exact at_ i o n ho hn

/-- What `verify` establishes. This is proof-only evidence. -/
public structure Verified (track : Nat → Bool) (code code' : List (Instr Nat))
    (states : Array (Option Abs)) : Prop where
  /-- the codes have the same length -/
  length : code.length = code'.length
  /-- the codes find every label at the same index -/
  labels : ∀ l, findLabel code' l = findLabel code l
  /-- the entry knows no facts -/
  entry :
    ∀ instr,
      code[0]? = some instr → ∃ abs, states[0]? = some (some abs) ∧ abs.old = [] ∧ abs.new = []
  /-- every index with a state allows its pair, and the state after it is below the state at
  every index it may continue at -/
  at_ :
    ∀ j instr instr' abs,
      code[j]? = some instr →
        code'[j]? = some instr' →
        states[j]? = some (some abs) →
        ∃ after,
          post track abs instr instr' = some after ∧
            ∀ q ∈ instr.succs code j,
              q < code.length → ∃ next, states[q]? = some (some next) ∧ after.le next = true

/-- What `verify` accepts is `Verified`. -/
private theorem verify_ok {track : Nat → Bool} {code code' : List (Instr Nat)}
    {states : Array (Option Abs)} (ok : verify track code code' states = true) :
    Verified track code code' states := by
  simp only [verify, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at ok
  obtain ⟨entry, all⟩ := ok
  obtain ⟨length, at_⟩ := verifyFrom_ok all
  -- every index defines the same label in both codes
  have sameLabel :
    ∀ (i : Nat) (instr instr' : Instr Nat),
      code[i]? = some instr → code'[i]? = some instr' → labelOf instr' = labelOf instr := by
    intro i instr instr' h h'
    have := at_ i instr instr' h h'
    simp only [verifyAt, Bool.and_eq_true, beq_iff_eq, Nat.zero_add] at this
    exact this.1
  refine ⟨length, fun l => findLabel_congr ?_ l, ?_, ?_⟩
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases h : code[i]? with
    | none =>
      have : code'[i]? = none := by
        simp only [List.getElem?_eq_none_iff] at h ⊢
        omega
      simp [this]
    | some
      instr =>
      obtain ⟨instr', h'⟩ : ∃ instr', code'[i]? = some instr' := by
        have := (List.getElem?_eq_some_iff.mp h).1
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      simp [h', sameLabel i instr instr' h h']
  · intro instr h
    rcases entry with empty | known
    · simp [empty] at h
    · split at known
      · rename_i abs hs
        simp only [Bool.and_eq_true, List.isEmpty_iff] at known
        exact ⟨abs, hs, known.1, known.2⟩
      · simp at known
  · intro j instr instr' abs h h' hs
    have := at_ j instr instr' h h'
    simp only [verifyAt, Bool.and_eq_true, Nat.zero_add, hs] at this
    obtain ⟨-, check⟩ := this
    split at check
    · rename_i after hpost
      refine ⟨after, hpost, fun q mem lt => ?_⟩
      have := List.all_eq_true.mp check q mem
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at this
      rcases this with ge | found
      · omega
      · split at found
        · rename_i next hn
          exact ⟨next, hn, found⟩
        · simp at found
    · simp at check

/-- The old run and the new run where the states of a verified analysis relate them. This is
proof-only evidence. -/
public structure Sim (code : List (Instr Nat)) (states : Array (Option Abs))
    (state state' : State Nat width) : Prop where
  /-- the runs differ only in their slots' words -/
  rest : state' = { state with vals := state'.vals }
  /-- at an instruction, the state there relates the runs -/
  rel :
    ∀ instr,
      code[state.pc]? = some instr →
        ∃ abs, states[state.pc]? = some (some abs) ∧ abs.Relates state.vals state'.vals

/-- A run of the old code that returns is a run of the new code that returns the same, step for
step, under a verified analysis. -/
private theorem runSteps_lockstep (setting : Setting Nat width) {track : Nat → Bool}
    {code code' : List (Instr Nat)} {states : Array (Option Abs)}
    (verified : Verified track code code' states) {out : Returned width} :
    ∀ (steps : Nat) (state state' : State Nat width),
      Sim code states state state' →
        runSteps setting code steps (.running state) = some (.returned out) →
        runSteps setting code' steps (.running state') = some (.returned out)
  | 0, _, _, _, h => by simp [runSteps] at h
  | steps + 1, state, state', sim, h => by
    simp only [runSteps] at h ⊢
    cases hstep : step setting code state with
    | none => simp [hstep] at h
    | some config =>
      rw [hstep] at h
      obtain ⟨instr, hc⟩ : ∃ instr, code[state.pc]? = some instr := by
        cases hc : code[state.pc]? with
        | none => simp [step_none setting hc] at hstep
        | some instr => exact ⟨instr, rfl⟩
      obtain ⟨instr', hc'⟩ : ∃ instr', code'[state.pc]? = some instr' := by
        have := (List.getElem?_eq_some_iff.mp hc).1
        exact
          ⟨_,
            List.getElem?_eq_getElem
              (by
                rw [← verified.length]
                exact this)⟩
      obtain ⟨abs, hs, rel⟩ := sim.rel instr hc
      obtain ⟨after, hpost, succs⟩ := verified.at_ state.pc instr instr' abs hc hc' hs
      obtain ⟨config', hstep', matched⟩ :=
        post_sound ⟨setting, track, code, code', state, state', abs, after, instr, instr'⟩
          ⟨hc, hc', hpost, sim.rest, rel, verified.labels⟩ hstep
      rw [hstep']
      cases config with
      | returned out₀ =>
        cases config' with
        | running _ => cases matched
        | returned out₁ =>
          cases matched
          dsimp only at h ⊢
          rw [runSteps_returned] at h ⊢
          exact h
      | running next =>
        cases config' with
        | returned _ => cases matched
        | running next' =>
          obtain ⟨rest, related⟩ := matched
          refine runSteps_lockstep setting verified steps next next' ⟨rest, fun instr₁ h₁ => ?_⟩ h
          obtain ⟨instr₀, h₀, hSucc⟩ := step_running hstep
          rw [hc] at h₀
          cases h₀
          obtain ⟨known, hk, le⟩ := succs next.pc hSucc.1 (List.getElem?_eq_some_iff.mp h₁).1
          exact ⟨known, hk, related.mono le⟩

/-- Code that the analysis verifies keeps what the function returns. -/
public theorem lockstep_keeps {track : Nat → Bool} (fn : Fn Nat) {code' : List (Instr Nat)}
    {states : Array (Option Abs)} (verified : Verified track fn.code code' states) :
    Opt.Keeps width fn (Opt.withCode fn code') :=
  keeps_of_runSteps fun setting state steps _ pc h => by
    refine ⟨steps, runSteps_lockstep setting verified steps state state ⟨rfl, ?_⟩ h⟩
    intro instr hi
    rw [pc] at hi ⊢
    obtain ⟨abs, hs, hEmpty⟩ := verified.entry instr hi
    exact
      ⟨abs, hs,
        ⟨fun _ _ => rfl,
          (by
            rw [hEmpty.1]
            exact fun _ h => nomatch h),
          (by
            rw [hEmpty.2]
            exact fun _ h => nomatch h)⟩⟩

/-- Whatever `check` accepts keeps what the function returns: the padded code keeps it by
`padded_keeps`, and the new code keeps what the padded code returns by `lockstep_keeps`. -/
public theorem check_sound (fn : Fn Nat) (code' : List (Instr Nat)) (ok : check fn code' = .ok ()) :
    Opt.Keeps width fn (Opt.withCode fn code') := by
  unfold check at ok
  split at ok
  · simp at ok
  · rename_i padded hpad
    dsimp only at ok
    split at ok
    · rename_i verified
      obtain ⟨pad, -⟩ := unpad_padded hpad
      exact
        (padded_keeps fn pad).trans (lockstep_keeps (Opt.withCode fn padded) (verify_ok verified))
    · simp at ok

end Sound

end Millipede.Backend.Strength
