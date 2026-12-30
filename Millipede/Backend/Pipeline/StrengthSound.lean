module

public import Millipede.Backend.Pipeline.StrengthCheck

/-!
# The soundness of the checker of strength reduction

`check_sound` says that whatever `Strength.check` accepts returns what the function returns. It
joins `padded_keeps`, for the old code padded with `tick 0`, with `lockstep_keeps`, for the new
code against the padded one.

`lockstep_keeps` runs the two codes step for step under `Sim`: the runs differ only in their
slots' words, and the analysis's state at the index relates those words (`Abs.Relates`).
`verify_ok` turns the checker's verdict into `Verified`, and `post_sound` takes one step at an
allowed pair of instructions.
-/

namespace Millipede.Backend.Strength

open Millipede.Lin
open Millipede.Flat (BinOp)

section Sound

variable {width : Nat}

/-! ## Fact semantics and transfer -/

/-- The word a fact's right side denotes. -/
private def Fact.value (fact : Fact) (vals : Nat → Word width) : Word width :=
  (match fact.base with
    | some base => vals base
    | none => 0) +
    (vals fact.idx + BitVec.ofNat width fact.add) * BitVec.ofNat width fact.scale

/-- A fact holds of a valuation. -/
private def Fact.Holds (vals : Nat → Word width) (fact : Fact) : Prop :=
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
  have eq : run.instr = .bin step.slot .add (.loc step.slot) (.imm step.amount) := by
    unfold slotStep at hstep
    split at hstep <;> try cases hstep
    split at hstep <;> cases hstep
    subst_vars
    assumption
  have vals := step_bin_vals run eq
  simp only [Operand.eval, BinOp.eval] at vals
  have same : ∀ x, x ≠ step.slot → run.next.vals x = run.state.vals x := fun x hx => by
    simp [vals, setVal, hx]
  split at after
  · rename_i c1
    obtain ⟨hdst, hreads, hscale⟩ := c1
    cases Option.some.inj after
    unfold Fact.Holds
    rw [Fact.value_congr (fact := { fact with add := fact.add + step.amount / fact.scale })
        (fun x hx => same x fun e => hreads (by simpa [Fact.reads, e] using hx)),
      vals, hdst]
    simp only [setVal, ↓reduceIte]
    rw [← hdst, holds]
    exact
      (step_slot_arith fact.add step.amount fact.scale (run.state.vals fact.idx) _ hscale.2).symm
  · split at after
    · rename_i c2
      obtain ⟨hidx, hdst, hrest⟩ := c2
      obtain ⟨hbaseNe, hle⟩ := hrest
      cases Option.some.inj after
      unfold Fact.Holds
      rw [same _ hdst, holds]
      cases hbase : fact.base with
      | none =>
        simpa [Fact.value, hbase, vals, setVal, hidx] using
          (step_idx_arith fact.add step.amount fact.scale _ 0 hle).symm
      | some b =>
        have hb : b ≠ step.slot := fun e => hbaseNe (by rw [hbase, e])
        simpa [Fact.value, hbase, vals, setVal, hb, hidx] using
          (step_idx_arith fact.add step.amount fact.scale _ (run.state.vals b) hle).symm
    · split at after <;> cases after
      rename_i free
      exact Fact.holds_keep (fun x hx => same x fun e => free (by rwa [← e])) holds

/-- A fact that holds before an instruction holds after it as `Fact.after` moves it. -/
private theorem after_holds (run : Opt.StepRun width) {fact fact' : Fact}
    (holds : fact.Holds run.state.vals) (after : fact.after run.instr = some fact') :
    fact'.Holds run.next.vals := by
  unfold Fact.after at after
  split at after <;> try simp at after
  rename_i notCall
  split at after
  · exact after_holds_slotStep run ‹_› holds after
  · split at after <;> cases after
    rename_i free
    exact
      Fact.holds_keep (fun x hx => Opt.step_noncall_vals run notCall fun mem => free ⟨x, mem, hx⟩)
        holds

/-- The facts an instruction establishes hold after it. -/
private theorem gen_holds (run : Opt.StepRun width) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds run.state.vals) (track : Nat → Bool) :
    ∀ fact ∈ gen track facts run.instr, fact.Holds run.next.vals := by
  intro fact mem
  unfold gen at mem
  split at mem <;> try simp at mem
  rename_i dst op lhs rhs hBin
  obtain ⟨_, mem⟩ := mem
  have vals := step_bin_vals run hBin
  unfold genBin at mem
  split at mem
  · split at mem <;> try simp at mem
    rename_i ne
    subst mem
    simp [Fact.Holds, Fact.value, vals, setVal, ne, Operand.eval, BinOp.eval]
  · split at mem <;> try simp at mem
    rename_i ne
    rcases mem with ⟨ne', rfl⟩ | ⟨fact₀, mem₀, ⟨hdst, hbase, hidx⟩, rfl⟩
    · simp [Fact.Holds, Fact.value, vals, setVal, ne, ne', Operand.eval, BinOp.eval]
    · have h₀ := holds fact₀ mem₀
      simp only [Fact.Holds, Fact.value, hbase, hdst] at h₀
      simp [Fact.Holds, Fact.value, vals, setVal, ne, hidx, Operand.eval, BinOp.eval, h₀]
  · simp at mem

/-- The facts `transfer` gives hold after the instruction when the facts before it held. -/
private theorem transfer_holds (run : Opt.StepRun width) {facts : List Fact}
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
private structure Abs.Relates (abs : Abs) (vals vals' : Nat → Word width) : Prop where
  /-- the slots that may not differ agree -/
  agree : ∀ x, x ∉ abs.diverged → vals' x = vals x
  /-- the facts of the old run hold -/
  old : ∀ fact ∈ abs.old, fact.Holds vals
  /-- the facts of the new run hold -/
  new : ∀ fact ∈ abs.new, fact.Holds vals'

/-- A state that knows less relates whatever a state that knows more relates. -/
private theorem Abs.Relates.mono {a b : Abs} {vals vals' : Nat → Word width} (le : a.le b = true)
    (rel : a.Relates vals vals') : b.Relates vals vals' := by
  simp only [Abs.le, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at le
  exact
    ⟨fun x hx => rel.agree x fun mem => hx (le.1.1 x mem), fun fact mem =>
      rel.old fact (le.1.2 fact mem), fun fact mem => rel.new fact (le.2 fact mem)⟩

/-- Every instruction accepted by `pureDst` is accepted by `Opt.pureDefOf`. -/
private theorem pureDst_to_pureDefOf {instr : Instr Nat} {dst : Nat}
    (h : pureDst instr = some dst) : Opt.pureDefOf instr = some dst := by
  cases instr <;> cases h <;> rfl

/-- What a step of the old code and a step of the new code leave, under the state `after`: the
same return, or running states at the same index that the state relates. This is a `Prop`. -/
private def Matched (after : Abs) : Config Nat width → Config Nat width → Prop
  | .returned out, .returned out' => out' = out
  | .running next, .running next' =>
    next' = { next with vals := next'.vals } ∧ after.Relates next.vals next'.vals
  | _, _ => False

/-- Combined data and evidence for one checked instruction pair `(instr, instr')` at `state.pc`.
This is a mix: settings, codes, states, analysis states, and instructions are data, while the
remaining fields are proofs. -/
private structure PairStep (width : Nat) where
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
  /-- the old instruction sits at `state.pc` -/
  old : code[state.pc]? = some instr
  /-- the new instruction sits at `state.pc` -/
  new : code'[state.pc]? = some instr'
  /-- the checker allows the pair and gives `after` -/
  post : post track abs instr instr' = some after
  /-- the runs differ only in their slots' words -/
  rest : state' = { state with vals := state'.vals }
  /-- `abs` relates the two valuations -/
  rel : abs.Relates state.vals state'.vals
  /-- both codes find every label at the same index -/
  labels : ∀ l, findLabel code' l = findLabel code l

/-- Helper for `post_sound` when both codes execute the same instruction. -/
private theorem post_sound_same (ps : PairStep width) {config : Config Nat width}
    (h : step ps.setting ps.code ps.state = some config) (same : ps.instr' = ps.instr) :
    ∃ config',
      step ps.setting ps.code' ps.state' = some config' ∧ Matched ps.after config config' := by
  have pc : ps.state'.pc = ps.state.pc := by rw [ps.rest]
  have new : ps.code'[ps.state'.pc]? = some ps.instr := by
    rw [pc, ← same]
    exact ps.new
  have hpost := ps.post
  unfold post at hpost
  simp only [same, ↓reduceIte] at hpost
  split at hpost
  · simp at hpost
  rename_i free
  simp only [Option.some.injEq] at hpost
  let c :=
    Opt.LiveRelCtx.ofId id ps.setting ps.code ps.code' ps.state ps.state' ps.instr
      (fun x => x ∉ ps.abs.diverged.filter (· ∉ defsOf ps.instr))
  have hOut :=
    c.step_id ⟨rfl, rfl⟩
      { mem := (congrArg State.mem ps.rest : ps.state'.mem = _),
        world := (congrArg State.world ps.rest : ps.state'.world = _),
        cost := (congrArg State.cost ps.rest : ps.state'.cost = _),
        calls := (congrArg State.calls ps.rest : ps.state'.calls = _), atOld := ps.old,
        atNew := by simpa [c] using new,
        reads := fun x mem =>
          ps.rel.agree x fun d => free (List.any_eq_true.mpr ⟨x, mem, by simpa using d⟩),
        labels := fun l p _ hp => ⟨p, by simpa [c, ps.labels] using hp⟩,
        closed := fun x hx => by
          dsimp only [c] at hx
          simp only [List.mem_filter, not_and, decide_eq_true_eq] at hx
          by_cases d : x ∈ ps.abs.diverged
          · exact .inl (by simpa using hx d)
          · exact .inr (ps.rel.agree x d) }
      h
  cases config with
  | returned out => exact ⟨.returned out, hOut, rfl⟩
  | running next =>
    obtain ⟨next', out⟩ := hOut
    have hRest : next' = { next with vals := next'.vals } := by
      have heq := out.eq_with_pc_vals
      rw [out.samePc rfl pc ps.labels] at heq
      exact heq
    rw [← hpost]
    exact
      ⟨.running next', out.stepped, hRest, out.vals,
        transfer_holds ⟨ps.setting, ps.code, ps.state, next, ps.instr, ps.old, h⟩ ps.rel.old
          ps.track,
        transfer_holds ⟨ps.setting, ps.code', ps.state', next', ps.instr, new, out.stepped⟩
          ps.rel.new ps.track⟩

/-- Helper for `post_sound` when a pure instruction in `code'` pairs with `tick 0` in `code`. -/
private theorem post_sound_insert (ps : PairStep width) {config : Config Nat width}
    (h : step ps.setting ps.code ps.state = some config) (isTick : ps.instr = .tick 0) :
    ∃ config',
      step ps.setting ps.code' ps.state' = some config' ∧ Matched ps.after config config' := by
  have new : ps.code'[ps.state'.pc]? = some ps.instr' := by
    rw [show ps.state'.pc = ps.state.pc by rw [ps.rest]]
    exact ps.new
  have hpost := ps.post
  unfold post at hpost
  by_cases heq : ps.instr' = ps.instr
  · exact post_sound_same ps h heq
  · simp only [heq, ↓reduceIte] at hpost
    simp only [isTick, ↓reduceIte] at hpost
    obtain ⟨dst, hdst, hafter⟩ := Option.map_eq_some_iff.mp hpost
    have hOld : ps.code[ps.state.pc]? = some (.tick 0) := by
      rw [← isTick]
      exact ps.old
    rw [step_tick ps.setting hOld] at h
    cases h
    have h' := Opt.step_pureDef ps.setting new (pureDst_to_pureDefOf hdst)
    refine
      ⟨_, h', by
        rw [← hafter]
        exact
          ⟨by
            rw [ps.rest]
            simp, fun x hx => by
            simp only [List.mem_cons, not_or] at hx
            simp [setVal, hx.1, ps.rel.agree x hx.2], ps.rel.old,
            transfer_holds ⟨ps.setting, ps.code', ps.state', _, ps.instr', new, h'⟩ ps.rel.new
              ps.track⟩⟩

/-- Helper for `post_sound` when a dropped pure instruction in `code` pairs with `tick 0` in
`code'`. -/
private theorem post_sound_drop (ps : PairStep width) {config : Config Nat width}
    (h : step ps.setting ps.code ps.state = some config) (isTick : ps.instr' = .tick 0) :
    ∃ config',
      step ps.setting ps.code' ps.state' = some config' ∧ Matched ps.after config config' := by
  have hNew : ps.code'[ps.state'.pc]? = some (.tick 0) := by
    rw [show ps.state'.pc = ps.state.pc by rw [ps.rest], ← isTick]
    exact ps.new
  have hpost := ps.post
  unfold post at hpost
  by_cases heq : ps.instr' = ps.instr
  · exact post_sound_same ps h heq
  · have hnotOld : ps.instr ≠ .tick 0 := fun h0 => heq (isTick.trans h0.symm)
    simp only [heq, ↓reduceIte] at hpost
    simp only [hnotOld, isTick, ↓reduceIte] at hpost
    obtain ⟨dst, hdst, hafter⟩ := Option.map_eq_some_iff.mp hpost
    have hstep := Opt.step_pureDef ps.setting ps.old (pureDst_to_pureDefOf hdst)
    rw [hstep] at h
    cases h
    refine ⟨_, step_tick ps.setting hNew, ?_⟩
    rw [← hafter]
    have old' :=
      transfer_holds ⟨ps.setting, ps.code, ps.state, _, ps.instr, ps.old, hstep⟩ ps.rel.old ps.track
    refine
      ⟨by
        rw [ps.rest]
        simp, fun x hx => ?_, old', ps.rel.new⟩
    dsimp only at hx
    by_cases hd : x = dst
    · subst hd
      split at hx
      · rename_i agrees
        obtain ⟨fact, mem, ok⟩ := List.any_eq_true.mp agrees
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq] at ok
        have holdsOld := old' fact mem
        have holdsNew := ps.rel.new fact ok.1.2
        unfold Fact.Holds at holdsOld holdsNew
        rw [ok.1.1] at holdsOld holdsNew
        rw [holdsNew, holdsOld]
        exact
          (Fact.value_congr fun y hy => by
              obtain ⟨ne, notDiv⟩ := ok.2 y hy
              simp [setVal, ne, ps.rel.agree y (by simpa using notDiv)]).symm
      · exact absurd (.head _) hx
    · have notDiv : x ∉ ps.abs.diverged := by
        split at hx
        · exact fun h => hx (List.mem_filter.mpr ⟨h, decide_eq_true hd⟩)
        · exact fun h => hx (.tail _ h)
      simp [setVal, hd, ps.rel.agree x notDiv]

/-- One step of the old code is one step of the new code at an allowed pair, and the state after
the pair relates what they leave. -/
private theorem post_sound (ps : PairStep width) {config : Config Nat width}
    (h : step ps.setting ps.code ps.state = some config) :
    ∃ config',
      step ps.setting ps.code' ps.state' = some config' ∧ Matched ps.after config config' := by
  have hpost := ps.post
  unfold post at hpost
  split at hpost
  · exact post_sound_same ps h ‹_›
  · split at hpost
    · exact post_sound_insert ps h ‹_›
    · split at hpost
      · exact post_sound_drop ps h ‹_›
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
  | _, [], _ :: _, h | _, _ :: _, [], h => by simp [verifyFrom] at h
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
private structure Verified (track : Nat → Bool) (code code' : List (Instr Nat))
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
  obtain ⟨length, at_⟩ := verifyFrom_ok ok.2
  refine ⟨length, fun l => findLabel_congr ?_ l, ?_, ?_⟩
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map]
    cases h : code[i]? with
    | none => rw [List.getElem?_eq_none (by simpa [← length] using List.getElem?_eq_none_iff.mp h)]
    | some
      instr =>
      have hlt : i < code'.length := by simpa [← length] using (List.getElem?_eq_some_iff.mp h).1
      have h' : code'[i]? = some code'[i] := List.getElem?_eq_getElem hlt
      have hl := at_ i instr _ h h'
      simp only [verifyAt, Bool.and_eq_true, beq_iff_eq, Nat.zero_add] at hl
      simp [h', hl.1]
  · intro instr h
    rcases ok.1 with empty | known
    · simp [empty] at h
    · split at known <;> try cases known
      simp only [Bool.and_eq_true, List.isEmpty_iff] at known
      exact ⟨_, ‹_›, known.1, known.2⟩
  · intro j instr instr' abs h h' hs
    have hchk := at_ j instr instr' h h'
    simp only [verifyAt, Bool.and_eq_true, Nat.zero_add, hs] at hchk
    have check := hchk.2
    split at check <;> try cases check
    refine ⟨_, ‹_›, fun q mem lt => ?_⟩
    have hq := List.all_eq_true.mp check q mem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hq
    rcases hq with ge | found
    · omega
    · split at found <;> try cases found
      exact ⟨_, ‹_›, found⟩

/-- The old run and the new run where the states of a verified analysis relate them. This is
proof-only evidence. -/
private structure Sim (code : List (Instr Nat)) (states : Array (Option Abs))
    (state state' : State Nat width) : Prop where
  /-- the runs differ only in their slots' words -/
  rest : state' = { state with vals := state'.vals }
  /-- at an instruction, the state there relates the runs -/
  rel :
    ∀ instr,
      code[state.pc]? = some instr →
        ∃ abs, states[state.pc]? = some (some abs) ∧ abs.Relates state.vals state'.vals

/-- CFG simulation bundle for code verified by `Strength.verify`. -/
private def lockstepSim (setting : Setting Nat width) {track : Nat → Bool}
    {code code' : List (Instr Nat)} {states : Array (Option Abs)}
    (verified : Verified track code code' states) : Opt.CfgSim Nat Nat width
    where
  srcSetting := setting
  dstSetting := setting
  srcCode := code
  dstCode := code'
  Inv := Sim code states
  stepSim := fun state state' config sim hstep =>
    Opt.CfgSim.stepOne <| by
      obtain ⟨instr, hc⟩ : ∃ instr, code[state.pc]? = some instr := by
        cases hc : code[state.pc]? with
        | none => simp [step_none setting hc] at hstep
        | some instr => exact ⟨instr, rfl⟩
      obtain ⟨instr', hc'⟩ : ∃ instr', code'[state.pc]? = some instr' :=
        ⟨_,
          List.getElem?_eq_getElem
            (by
              rw [← verified.length]
              exact (List.getElem?_eq_some_iff.mp hc).1)⟩
      obtain ⟨abs, hs, rel⟩ := sim.rel instr hc
      obtain ⟨after, hpost, succs⟩ := verified.at_ state.pc instr instr' abs hc hc' hs
      obtain ⟨config', hstep', matched⟩ :=
        post_sound
          ⟨setting, track, code, code', state, state', abs, after, instr, instr', hc, hc', hpost,
            sim.rest, rel, verified.labels⟩
          hstep
      refine ⟨config', hstep', ?_⟩
      cases config <;> cases config' <;> try exact False.elim matched
      · refine ⟨matched.1, fun instr₁ h₁ => ?_⟩
        obtain ⟨instr₀, h₀, hSucc⟩ := step_running hstep
        rw [hc] at h₀
        cases h₀
        obtain ⟨known, hk, le⟩ := succs _ hSucc.1 (List.getElem?_eq_some_iff.mp h₁).1
        exact ⟨known, hk, matched.2.mono le⟩
      · exact matched

/-- Code that the analysis verifies keeps what the function returns. -/
private theorem lockstep_keeps {track : Nat → Bool} (fn : Fn Nat) {code' : List (Instr Nat)}
    {states : Array (Option Abs)} (verified : Verified track fn.code code' states) :
    Opt.Keeps width fn (Opt.withCode fn code') :=
  Opt.keeps_of_runSteps fun setting state steps _ pc h =>
    (lockstepSim setting verified).runSteps_returned
      ⟨rfl, fun instr hi => by
        rw [pc] at hi ⊢
        obtain ⟨abs, hs, hEmpty⟩ := verified.entry instr hi
        exact ⟨abs, hs, fun _ _ => rfl, by simp [hEmpty.1], by simp [hEmpty.2]⟩⟩
      h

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
    · obtain ⟨pad, -⟩ := unpad_padded hpad
      exact (padded_keeps fn pad).trans (lockstep_keeps (Opt.withCode fn padded) (verify_ok ‹_›))
    · simp at ok

end Sound

end Millipede.Backend.Strength
