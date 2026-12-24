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
@[expose] public def Fact.value (fact : Fact) (vals : Nat → Word width) : Word width :=
  (match fact.base with
    | some base => vals base
    | none => 0) +
    (vals fact.idx + BitVec.ofNat width fact.add) * BitVec.ofNat width fact.scale

/-- A fact holds of a valuation. -/
@[expose] public def Fact.Holds (vals : Nat → Word width) (fact : Fact) : Prop :=
  vals fact.dst = fact.value vals

/-- A fact's right side depends only on the slots it reads. -/
private theorem Fact.value_congr {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x ∈ fact.reads, vals' x = vals x) : fact.value vals' = fact.value vals := by
  obtain ⟨dst, base, idx, scale, add⟩ := fact
  cases base <;> simp_all [Fact.value, Fact.reads]

/-- A fact still holds where no slot it names changed. -/
private theorem Fact.holds_keep {fact : Fact} {vals vals' : Nat → Word width}
    (same : ∀ x, fact.mentions x → vals' x = vals x) (holds : fact.Holds vals) :
    fact.Holds vals' := by
  unfold Fact.Holds at *
  rw [same fact.dst (by simp [Fact.mentions]), holds]
  exact (Fact.value_congr fun x hx => same x (by simp [Fact.mentions, hx])).symm

/-- A step of an instruction that is not a call changes only the slots it writes. -/
private theorem step_other (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (notCall : ∀ sym args dsts cCall, instr ≠ .call sym args dsts cCall)
    (h : step setting code state = some (.running next)) :
    ∀ x, x ∉ defsOf instr → next.vals x = state.vals x := by
  intro x hx
  have set1 :
    ∀ {dst : Nat} {val : Word width},
      some (state.next (setVal state.vals dst val)) = some (.running next) →
        defsOf instr = [dst] → next.vals x = state.vals x := by
    intro dst val h' defs
    cases h'
    have ne : x ≠ dst := fun e => hx (defs ▸ e ▸ List.mem_singleton.mpr rfl)
    simp only [setVal, ne, ↓reduceIte]
  have jump1 : ∀ l, state.jump code l = some (.running next) → next.vals = state.vals := by
    intro l h
    obtain ⟨p, -, h⟩ := Option.map_eq_some_iff.mp h
    simp only [Config.running.injEq] at h; rw [← h]
  cases instr with
  | call => exact absurd rfl (notCall _ _ _ _)
  | mov dst src => exact set1 ((step_mov setting hc).symm.trans h) rfl
  | bin dst op lhs rhs => exact set1 ((step_bin setting hc).symm.trans h) rfl
  | frameAddr dst offset => exact set1 ((step_frameAddr setting hc).symm.trans h) rfl
  | load dst w addr offset =>
    rw [step_load setting hc] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    exact set1 (congrArg some h) rfl
  | store w addr offset src =>
    rw [step_store setting hc] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h; rfl
  | loadIdx dst w base index scale
    offset =>
    rw [step_loadIdx setting hc] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    exact set1 (congrArg some h) rfl
  | storeIdx w base index scale offset
    src =>
    rw [step_storeIdx setting hc] at h
    obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
    cases h; rfl
  | syscall args dst =>
    rw [step_syscall setting hc] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hv, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact setVals_other hv fun mem => hx (by simpa [defsOf] using mem)
  | label l =>
    rw [step_label setting hc] at h; cases h; rfl
  | jmp l => rw [jump1 l ((step_jmp setting hc).symm.trans h)]
  | jnz cond l =>
    rw [step_jnz setting hc] at h
    split at h
    · rw [jump1 l h]
    · cases h; rfl
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp setting hc] at h
    split at h
    · rw [jump1 l h]
    · cases h; rfl
  | ret vals =>
    rw [step_ret setting hc] at h; cases h
  | tick n =>
    rw [step_tick setting hc] at h; cases h; rfl

/-- A step of `bin` sets its destination. -/
private theorem step_bin_vals (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {dst : Nat} {op : BinOp} {lhs rhs : Operand Nat}
    (hc : code[state.pc]? = some (.bin dst op lhs rhs))
    (h : step setting code state = some (.running next)) :
    next.vals =
      setVal state.vals dst
        (op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)) := by
  rw [step_bin setting hc] at h; cases h; rfl

/-- What `slotStep` finds. -/
private theorem slotStep_some {instr : Instr Nat} {step : SlotStep} (h : slotStep instr = some step) :
    instr = .bin step.slot .add (.loc step.slot) (.imm step.amount) := by
  unfold slotStep at h
  split at h
  · split at h
    · cases h; subst_vars; rfl
    · cases h
  · cases h

/-- The arithmetic of a fact whose slot steps: `(i + (a + e / k)) * k = (i + a) * k + e`. -/
private theorem step_slot_arith (a e k : Nat) (x base : Word width) (dvd : e % k = 0) :
    base + (x + BitVec.ofNat width (a + e / k)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k + BitVec.ofNat width e := by
  have he : e = e / k * k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero dvd)).symm
  conv =>
    rhs; rw [he]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
  grind

/-- The arithmetic of a fact whose index steps: `((i + e) + (a - e)) * k = (i + a) * k`. -/
private theorem step_idx_arith (a e k : Nat) (x base : Word width) (le : e ≤ a) :
    base + ((x + BitVec.ofNat width e) + BitVec.ofNat width (a - e)) * BitVec.ofNat width k =
      base + (x + BitVec.ofNat width a) * BitVec.ofNat width k := by
  have ha : a = e + (a - e) := by omega
  conv =>
    rhs; rw [ha]
  simp only [BitVec.ofNat_add]
  grind

/-- **A fact that holds before an instruction holds after it, as `Fact.after` moves it.** -/
private theorem after_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {fact fact' : Fact}
    (holds : fact.Holds state.vals) (after : fact.after instr = some fact') :
    fact'.Holds next.vals := by
  unfold Fact.after at after
  split at after
  · simp at after
  rename_i notCall
  have other :=
    step_other setting hc (fun sym args dsts cCall eq => notCall sym args dsts cCall eq) h
  split at after
  · rename_i step hstep
    have eq := slotStep_some hstep
    subst eq
    have vals := step_bin_vals setting hc h
    simp only [Operand.eval, BinOp.eval] at vals
    -- the slots other than the stepped one keep their words
    have same : ∀ x, x ≠ step.slot → next.vals x = state.vals x := fun x hx => by
      rw [vals]; simp [setVal, hx]
    split at after
    · -- the fact's slot steps: its word grows by the step, and its index is ahead by more
      rename_i c1
      obtain ⟨hdst, notRead, -, dvd⟩ := c1
      simp only [Option.some.injEq] at after
      subst after
      have reads : ∀ x ∈ fact.reads, next.vals x = state.vals x := fun x hx =>
        same x fun e => notRead (e ▸ hx)
      unfold Fact.Holds
      rw [Fact.value_congr (fact := { fact with add := fact.add + step.amount / fact.scale }) reads]
      rw [vals, hdst]
      simp only [setVal, ↓reduceIte]
      rw [← hdst, holds]
      simp only [Fact.value]
      exact (step_slot_arith _ _ _ _ _ dvd).symm
    · split at after
      · -- the fact's index steps: it is ahead by less
        rename_i c2
        obtain ⟨hidx, ne, nb, le⟩ := c2
        simp only [Option.some.injEq] at after
        subst after
        unfold Fact.Holds
        rw [same _ ne, holds]
        obtain ⟨dst, base, idx, scale, add⟩ := fact
        simp only at hidx nb ⊢
        subst hidx
        cases base with
        | none =>
          simp only [Fact.value, vals, setVal, ↓reduceIte]
          exact (step_idx_arith add step.amount scale (state.vals step.slot) 0 le).symm
        | some b =>
          have hb : b ≠ step.slot := fun e => nb (by rw [e])
          simp only [Fact.value, vals, setVal, hb, ↓reduceIte]
          exact (step_idx_arith add step.amount scale (state.vals step.slot) (state.vals b) le).symm
      · -- the fact names nothing the step writes
        split at after
        · simp at after
        · rename_i free
          simp only [Option.some.injEq] at after
          subst after
          exact Fact.holds_keep (fun x hx => same x fun e => free (e ▸ hx)) holds
  · split at after
    · simp at after
    · rename_i free
      simp only [Option.some.injEq] at after
      subst after
      exact
        Fact.holds_keep (fun x hx => other x fun mem => free (List.any_eq_true.mpr ⟨x, mem, hx⟩))
          holds

/-- **The facts an instruction establishes hold after it.** -/
private theorem gen_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds state.vals) (track : Nat → Bool) :
    ∀ fact ∈ gen track facts instr, fact.Holds next.vals := by
  intro fact mem
  unfold gen at mem
  split at mem
  · rename_i dst op lhs rhs
    split at mem
    · have vals := step_bin_vals setting hc h
      unfold genBin at mem
      split at mem
      · -- a product of a slot and a constant
        split at mem
        · rename_i ne
          simp only [List.mem_singleton] at mem
          subst mem
          simp only [Fact.Holds, Fact.value, vals, setVal, ↓reduceIte, ne, Operand.eval, BinOp.eval,
            BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.zero_add]
        · simp at mem
      · -- a sum of a base and a slot, and the facts about the slot it carries
        rename_i idx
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

/-- **The facts `transfer` gives hold after the instruction**, when the facts before it held. -/
public theorem transfer_holds (setting : Setting Nat width) {code : List (Instr Nat)}
    {state next : State Nat width} {instr : Instr Nat} (hc : code[state.pc]? = some instr)
    (h : step setting code state = some (.running next)) {facts : List Fact}
    (holds : ∀ fact ∈ facts, fact.Holds state.vals) (track : Nat → Bool) :
    ∀ fact ∈ transfer track facts instr, fact.Holds next.vals := by
  intro fact mem
  simp only [transfer, List.mem_append, List.mem_filterMap] at mem
  rcases mem with ⟨fact₀, mem₀, after⟩ | mem
  · exact after_holds setting hc h (holds fact₀ mem₀) after
  · exact gen_holds setting hc h holds track fact mem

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
private theorem step_pure (setting : Setting Nat width) {code : List (Instr Nat)} {state : State Nat width}
    {instr : Instr Nat} {dst : Nat} (hc : code[state.pc]? = some instr)
    (pure : pureDst instr = some dst) :
    ∃ value, step setting code state = some (state.next (setVal state.vals dst value)) := by
  cases instr <;> simp only [pureDst, Option.some.injEq, reduceCtorEq] at pure <;> subst pure
  · exact ⟨_, step_mov setting hc⟩
  · exact ⟨_, step_bin setting hc⟩
  · exact ⟨_, step_frameAddr setting hc⟩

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

/-- **One step of the old code is one step of the new code at an allowed pair**, and the state
after the pair relates what they leave. -/
public theorem post_sound (setting : Setting Nat width) {track : Nat → Bool}
    {code code' : List (Instr Nat)} {state state' : State Nat width} {abs after : Abs}
    {instr instr' : Instr Nat} (pair : PairAt track code code' state state' abs after instr instr')
    {config : Config Nat width} (h : step setting code state = some config) :
    ∃ config', step setting code' state' = some config' ∧ Matched after config config' := by
  have pc : state'.pc = state.pc := by rw [pair.rest]
  have new := pair.new
  rw [← pc] at new
  have hpost := pair.post
  unfold post at hpost
  split at hpost
  · -- the same instruction, which reads no slot that may differ
    rename_i same
    rw [same] at new
    split at hpost
    · simp at hpost
    rename_i free
    simp only [Option.some.injEq] at hpost
    subst hpost
    have sameInstr : SameInstr code code' state state' instr :=
      ⟨pair.old, new, by rw [pair.rest], fun x mem =>
        pair.rel.agree x fun d => free (List.any_eq_true.mpr ⟨x, mem, by simpa using d⟩),
        fun l p hp => ⟨p, by rw [pair.labels, hp]⟩⟩
    obtain ⟨config', h', alike⟩ := step_same setting sameInstr h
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
          · rw [pair.labels, found] at found'; exact (Option.some.inj found').symm
        refine
          ⟨by rw [hrest, samePc], fun x hx => agree x ?_,
            transfer_holds setting pair.old h pair.rel.old track,
            transfer_holds setting new h' pair.rel.new track⟩
        simp only [List.mem_filter, not_and, decide_eq_true_eq] at hx
        by_cases d : x ∈ abs.diverged
        · exact Or.inr (by simpa using hx d)
        · exact Or.inl (pair.rel.agree x d)
  -- the runs' other fields agree, which a step of each keeps
  obtain ⟨pc₀, vals₀, mem₀, world₀, cost₀, calls₀⟩ := state
  obtain ⟨pc₁, vals₁, mem₁, world₁, cost₁, calls₁⟩ := state'
  have rest := pair.rest
  simp only [State.mk.injEq, true_and] at rest pc
  obtain ⟨-, rfl, rfl, rfl, rfl⟩ := rest
  subst pc
  have rel := pair.rel
  dsimp only at rel h new
  split at hpost
  · -- an inserted instruction against a `tick 0`
    rename_i isTick
    obtain ⟨dst, hdst, rfl⟩ := Option.map_eq_some_iff.mp hpost
    rw [step_tick setting (isTick ▸ pair.old)] at h
    cases h
    obtain ⟨value, h'⟩ :=
      step_pure setting (state := ⟨pc₁, vals₁, mem₁, world₁, cost₁, calls₁⟩) new hdst
    refine ⟨_, h', ?_⟩
    simp only [State.next, Matched]
    refine ⟨rfl, fun x hx => ?_, rel.old, transfer_holds setting new h' rel.new track⟩
    simp only [List.mem_cons, not_or] at hx
    simp only [setVal, hx.1, ↓reduceIte, rel.agree x hx.2]
  split at hpost
  · -- a dropped instruction against a `tick 0`
    rename_i isTick
    obtain ⟨dst, hdst, rfl⟩ := Option.map_eq_some_iff.mp hpost
    obtain ⟨value, hstep⟩ := step_pure setting pair.old hdst
    rw [hstep] at h
    cases h
    refine
      ⟨_, step_tick setting (state := ⟨pc₁, vals₁, mem₁, world₁, cost₁, calls₁⟩) (isTick ▸ new), ?_⟩
    simp only [State.next, Matched]
    refine ⟨rfl, ?_⟩
    have old' := transfer_holds setting pair.old hstep rel.old track
    refine ⟨fun x hx => ?_, old', rel.new⟩
    simp only at old' ⊢
    dsimp only at hx
    by_cases hd : x = dst
    · -- the slot agrees when a fact of the new run gives it the old run's word
      subst hd
      split at hx
      · rename_i agrees
        obtain ⟨fact, mem, ok⟩ := List.any_eq_true.mp agrees
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, ne_eq] at ok
        obtain ⟨⟨hdst', inNew⟩, reads⟩ := ok
        have holdsOld := old' fact mem
        have holdsNew := rel.new fact inNew
        unfold Fact.Holds at holdsOld holdsNew
        subst hdst'
        rw [holdsNew, holdsOld]
        exact
          (Fact.value_congr fun y hy => by
              obtain ⟨ne, notDiv⟩ := reads y hy
              simp only [setVal, ne, ↓reduceIte, rel.agree y (by simpa using notDiv)]).symm
      · exact absurd (.head _) hx
    · have notDiv : x ∉ abs.diverged := by
        split at hx
        · exact fun h => hx (List.mem_filter.mpr ⟨h, decide_eq_true hd⟩)
        · exact fun h => hx (.tail _ h)
      simp only [setVal, hd, ↓reduceIte, rel.agree x notDiv]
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

/-- **What `verify` accepts is `Verified`.** -/
private theorem verify_ok {track : Nat → Bool} {code code' : List (Instr Nat)} {states : Array (Option Abs)}
    (ok : verify track code code' states = true) : Verified track code code' states := by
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
        simp only [List.getElem?_eq_none_iff] at h ⊢; omega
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

/-- **A run of the old code that returns is a run of the new code that returns the same**, step
for step, under a verified analysis. -/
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
                rw [← verified.length]; exact this)⟩
      obtain ⟨abs, hs, rel⟩ := sim.rel instr hc
      obtain ⟨after, hpost, succs⟩ := verified.at_ state.pc instr instr' abs hc hc' hs
      obtain ⟨config', hstep', matched⟩ :=
        post_sound setting ⟨hc, hc', hpost, sim.rest, rel, verified.labels⟩ hstep
      rw [hstep']
      cases config with
      | returned out₀ =>
        cases config' with
        | running _ => cases matched
        | returned out₁ =>
          cases matched; dsimp only at h ⊢; rw [runSteps_returned] at h ⊢; exact h
      | running next =>
        cases config' with
        | returned _ => cases matched
        | running next' =>
          obtain ⟨rest, related⟩ := matched
          refine runSteps_lockstep setting verified steps next next' ⟨rest, fun instr₁ h₁ => ?_⟩ h
          -- the next index is one the pair may continue at, so its state is above `after`
          obtain ⟨instr₀, h₀, mem, -⟩ := step_running hstep
          rw [hc] at h₀
          cases h₀
          obtain ⟨known, hk, le⟩ := succs next.pc mem (List.getElem?_eq_some_iff.mp h₁).1
          exact ⟨known, hk, related.mono le⟩

/-- **Code that the analysis verifies keeps what the function returns.** -/
public theorem lockstep_keeps {track : Nat → Bool} (fn : Fn Nat) {code' : List (Instr Nat)}
    {states : Array (Option Abs)} (verified : Verified track fn.code code' states) :
    Opt.Keeps width fn (Opt.withCode fn code') :=
  keeps_of_runSteps fun setting state steps _ pc h => by
    refine ⟨steps, runSteps_lockstep setting verified steps state state ⟨rfl, ?_⟩ h⟩
    intro instr hi
    rw [pc] at hi ⊢
    obtain ⟨abs, hs, old, new⟩ := verified.entry instr hi
    exact
      ⟨abs, hs,
        ⟨fun _ _ => rfl,
          (by
            rw [old]; exact fun _ h => nomatch h),
          (by
            rw [new]; exact fun _ h => nomatch h)⟩⟩

/-- **Whatever `check` accepts keeps what the function returns**: the padded code keeps it by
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
