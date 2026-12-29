module

public import Millipede.Compile.LinSem

/-!
# The steps of a Lin function between two units of cost

A run of a Lin function takes few steps for each unit of cost it charges, when no cycle of its
code avoids `tick`. The build checks this with a rank for each instruction, which falls along
every jump and fall-through between instructions that charge nothing and is below the span.
`Ranked` says so, `Ranked.steps_le` proves that a run that returns after `steps` instructions
charges at least `steps / span` units of cost, and `ranks` computes the ranks the check uses.

The bound is for the denial of service the cost of a function is declared to prevent: what an
attacker can do is bounded by the cost the run charges, which Flat's cost bound limits, times a
constant of the function's code.
-/

namespace Millipede.Lin

variable {L : Type} [DecidableEq L] {width : Nat}

/-- The units of cost an instruction charges. -/
@[expose]
public def Instr.charge : Instr L → Nat
  | .tick n => n
  | _ => 0

/-- The indices an instruction at `pc` may continue at. -/
@[expose]
public def Instr.succs (code : List (Instr L)) (pc : Nat) : Instr L → List Nat
  | .jmp l => (findLabel code l).toList
  | .jnz _ l | .jcmp _ _ _ l => (pc + 1) :: (findLabel code l).toList
  | .ret _ => []
  | _ => [pc + 1]

/-- A rank of the instructions of `code`, below `span`, that falls from an instruction to every
instruction it may continue at when it charges nothing. This is a `Prop`. -/
public structure Ranked (code : List (Instr L)) (rank : Nat → Nat) (span : Nat) : Prop where
  /-- every rank is below the span -/
  below : ∀ pc instr, code[pc]? = some instr → rank pc < span
  /-- the rank falls along an instruction that charges nothing -/
  falls :
    ∀ pc instr,
      code[pc]? = some instr →
        instr.charge = 0 → ∀ q ∈ instr.succs code pc, (code[q]?).isSome → rank q < rank pc

/-- The post-step transition of one running Lin instruction: its next program counter lies among
the instruction's successors and its cost rises by the instruction's charge. This is proof-only
evidence. -/
public structure StepEffect (code : List (Instr L)) (state state' : State L width)
    (instr : Instr L) : Prop where
  /-- the next program counter is a successor of `instr` at `state.pc` -/
  nextPc : state'.pc ∈ instr.succs code state.pc
  /-- the step adds the instruction's charge to `state.cost` -/
  cost : state'.cost = state.cost + instr.charge

/-- What one instruction does: the instruction run, where it goes and what it charges. -/
public theorem step_running {setting : Setting L width} {code : List (Instr L)}
    {state state' : State L width} (h : step setting code state = some (.running state')) :
    ∃ instr, code[state.pc]? = some instr ∧ StepEffect code state state' instr := by
  unfold step at h
  cases hget : code[state.pc]? with
  | none =>
    rw [hget] at h
    cases h
  | some instr =>
    refine ⟨instr, rfl, ?_⟩
    rw [hget] at h
    suffices hPair : state'.pc ∈ instr.succs code state.pc ∧ state'.cost = state.cost + instr.charge
      from ⟨hPair.1, hPair.2⟩
    cases instr <;> simp only [State.next, State.jump] at h <;> (try split at h) <;>
      (try split at h) <;>
      (try split at h) <;>
      simp_all [Instr.succs, Option.map_eq_some_iff, Instr.charge] <;>
      (try subst_vars) <;>
      (try
          obtain ⟨_, _, rfl⟩ := ‹∃ a, _ ∧ _›
          simp) <;>
      (try simp) <;>
      (try omega) <;>
      (try
          right
          assumption)

/-- A step that returns is a `ret`, and the cost it leaves is the cost charged. -/
public theorem step_returned {setting : Setting L width} {code : List (Instr L)}
    {state : State L width} {out : Returned width}
    (h : step setting code state = some (.returned out)) :
    ∃ vals, code[state.pc]? = some (.ret vals) ∧ out.cost = state.cost := by
  unfold step at h
  cases hget : code[state.pc]? with
  | none =>
    rw [hget] at h
    cases h
  | some instr =>
    rw [hget] at h
    cases instr <;> simp only [State.next, State.jump] at h <;> (try split at h) <;>
      (try split at h) <;>
      (try split at h) <;>
      simp_all [Option.map_eq_some_iff] <;>
      subst_vars <;>
      rfl

/-- What a returning run from a state of ranked code establishes: the starting index holds an
instruction, the final cost is at least the starting cost, and some step count bounded by the
cost rise in spans plus the starting rank reaches the return. This is proof-only evidence. -/
private structure RankedRun (setting : Setting L width) (code : List (Instr L)) (rank : Nat → Nat)
    (span : Nat) (state : State L width) (out : Returned width) : Prop where
  /-- the starting program counter lies inside `code` -/
  validPc : (code[state.pc]?).isSome
  /-- the run never lowers cost -/
  costLe : state.cost ≤ out.cost
  /-- some step count reaches `out` within the ranked bound -/
  bounded :
    ∃ steps,
      steps + state.cost * span ≤ out.cost * span + rank state.pc + 1 ∧
        runSteps setting code steps (.running state) = some (.returned out)

/-- A run that returns takes few steps for the cost it charges. From a state at an instruction
of a ranked code, a run that returns takes at most as many steps as lets them and the cost already
charged, in spans, stay within the cost the run leaves, plus the state's rank and one. -/
private theorem Ranked.steps_le {code : List (Instr L)} {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked code rank span) (setting : Setting L width) (fuel : Nat) :
    ∀ (state : State L width) (out : Returned width),
      runSteps setting code fuel (.running state) = some (.returned out) →
        RankedRun setting code rank span state out := by
  induction fuel with
  | zero =>
    intro state out h
    cases h
  | succ fuel ih =>
    intro state out h
    simp only [runSteps] at h
    cases hstep : step setting code state with
    | none =>
      rw [hstep] at h
      cases h
    | some config =>
      rw [hstep] at h
      cases config with
      | returned
        out' =>
        simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at h
        subst h
        obtain ⟨vals, hget, hcost⟩ := step_returned hstep
        have := ranked.below _ _ hget
        refine
          { validPc := by simp [hget]
            costLe := by omega
            bounded :=
              ⟨1, by
                rw [hcost]
                omega, by simp [runSteps, hstep]⟩ }
      | running next =>
        obtain ⟨instr, hget, effect⟩ := step_running hstep
        have rest := ih next out h
        obtain ⟨steps, bound, hruns⟩ := rest.bounded
        have below := ranked.below _ _ hget
        have hcost := effect.cost
        have hvalid := rest.validPc
        have hcostLe := rest.costLe
        refine
          { validPc := by simp [hget]
            costLe := by omega
            bounded := ⟨steps + 1, ?_, by simp [runSteps, hstep, hruns]⟩ }
        by_cases charges : instr.charge = 0
        · have := ranked.falls _ _ hget charges next.pc effect.nextPc hvalid
          rw [charges, Nat.add_zero] at hcost
          rw [hcost] at bound
          omega
        · have one : span ≤ instr.charge * span :=
            Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero charges)
          rw [hcost, Nat.add_mul] at bound
          have bn : rank next.pc < span := by
            obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hvalid
            exact ranked.below _ _ hi
          omega

/-- The inputs to a `Fn.run` or `Fn.entry` call. This is data. -/
private structure RunInput (L : Type) (width : Nat) where
  /-- the function being invoked -/
  fn : Fn L
  /-- the machine setting -/
  setting : Setting L width
  /-- the argument words -/
  args : List (Word width)
  /-- the caller memory -/
  mem : Memory
  /-- the external world -/
  world : World

/-- Decomposed facts from a returning `Fn.run`: the entry state, the pre-leave returned outcome,
the `Config.leave` equation, and the entry state's initial pc and cost. This is proof-only
evidence. -/
private structure FnRunInv (input : RunInput L width) (fuel : Nat) (out : Returned width)
    (state : State L width) (raw : Returned width) : Prop where
  /-- `Fn.entry` succeeds with `state` -/
  entry : input.fn.entry input.setting input.args input.mem input.world = some state
  /-- `runSteps` returns `raw` from `state` -/
  ran : runSteps input.setting input.fn.code fuel (.running state) = some (.returned raw)
  /-- leaving the frame turns `raw` into `out` -/
  leave :
    Config.leave input.setting.dataAddr input.fn.dataBytes (.returned raw) =
      (Config.returned out : Config L width)
  /-- the entry state begins at program counter `0` with zero cost -/
  pcCost : state.pc = 0 ∧ state.cost = 0

/-- An entry state produced by `Fn.entry` begins at program counter `0` with zero cost. -/
private theorem fn_entry_pc_cost {input : RunInput L width} {state : State L width}
    (h : input.fn.entry input.setting input.args input.mem input.world = some state) :
    state.pc = 0 ∧ state.cost = 0 := by
  simp only [Fn.entry] at h
  cases hmem : enterFrame input.mem input.setting.dataAddr input.fn.dataBytes with
  | none => simp [hmem] at h
  | some entryMem =>
    simp only [hmem, Option.bind_some] at h
    cases hvals : setVals (input.setting.junk 0) input.fn.params input.args with
    | none => simp [hvals] at h
    | some vals =>
      simp only [hvals, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

/-- A returning `Fn.run` decomposes into an entry state and a pre-leave returned outcome. -/
private theorem fn_run_returned_inv {input : RunInput L width} {fuel : Nat} {out : Returned width}
    (h : input.fn.run input.setting input.args input.mem input.world fuel = some (.returned out)) :
    ∃ state raw, FnRunInv input fuel out state raw := by
  simp only [Fn.run] at h
  cases hentry : input.fn.entry input.setting input.args input.mem input.world with
  | none => simp [hentry] at h
  | some state =>
    simp only [hentry, Option.bind_some] at h
    cases hrun : runSteps input.setting input.fn.code fuel (.running state) with
    | none => simp [hrun] at h
    | some config =>
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      cases config with
      | running _ => simp [Config.leave] at h
      | returned raw => exact ⟨state, raw, hentry, hrun, h, fn_entry_pc_cost hentry⟩

/-- A function of ranked code that returns does so in at most `cost + 1` spans of steps, where
`cost` is the cost it charges. -/
-- readability-allow: binders (public API called by Link/CostSteps.lean and guarded by Tests/Axioms.lean)
public theorem Fn.runs_bounded {fn : Fn L} {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked fn.code rank span) {setting : Setting L width} {args : List (Word width)}
    {mem : Memory} {world : World} {out : Returned width} (h : fn.Runs setting args mem world out) :
    ∃ steps,
      steps ≤ (out.cost + 1) * span ∧
        fn.run setting args mem world steps = some (.returned out) := by
  obtain ⟨⟨fuel, ran⟩, -⟩ := h
  let input : RunInput L width := ⟨fn, setting, args, mem, world⟩
  obtain ⟨state, raw, inv⟩ := fn_run_returned_inv (input := input) ran
  have hleave :
    out =
      { raw with
        outcome :=
          { raw.outcome with
            mem := leaveFrame raw.outcome.mem setting.dataAddr fn.dataBytes } } := by
    simpa [Config.leave, input] using inv.leave.symm
  have ranSteps := ranked.steps_le setting fuel state raw inv.ran
  obtain ⟨steps, bound, hruns⟩ := ranSteps.bounded
  have below : rank state.pc < span := by
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp ranSteps.validPc
    exact ranked.below _ _ hi
  refine ⟨steps, ?_, ?_⟩
  · rw [inv.pcCost.2, Nat.zero_mul, Nat.add_zero] at bound
    rw [hleave, Nat.add_mul, Nat.one_mul]
    show steps ≤ raw.cost * span + span
    omega
  · simp only [Fn.run, show fn.entry setting args mem world = some state from inv.entry,
      Option.bind_some, hruns, Option.map_some]
    exact congrArg some inv.leave

/-! ## The check -/

/-- The ranks the check tries: the length of the longest run of instructions that charge nothing
from each instruction, found by relaxing along the continuations as many times as there are
instructions. The check below does not trust them. -/
private def ranks (code : List (Instr L)) : Array Nat :=
  let n := code.length
  let instrs := code.toArray
  let table : Array (List Nat) :=
    (Array.range n).map fun pc => (instrs[pc]!.succs code pc).filter (· < n)
  let relax (r : Array Nat) : Array Nat :=
    (Array.range n).map fun pc =>
      if instrs[pc]!.charge = 0 then (table[pc]!.foldl (fun most q => max most (r[q]! + 1)) 0)
      else 0
  (List.range n).foldl (fun r _ => relax r) (Array.replicate n 0)

/-- Whether the ranks fall along every instruction that charges nothing. -/
private def checkRanks (code : List (Instr L)) (rank : Array Nat) : Bool :=
  (List.range code.length).all fun pc =>
    match code[pc]? with
    | none => true
    | some instr =>
      instr.charge != 0 ||
        (instr.succs code pc).all fun q =>
          !decide (q < code.length) || rank.getD q 0 < rank.getD pc 0

/-- The span of the code: one more than its largest rank, when the ranks fall along every
instruction that charges nothing, so that no cycle of the code avoids a charge. -/
public def tickSpan (code : List (Instr L)) : Option Nat :=
  let rank := ranks code
  if checkRanks code rank then some (rank.foldl max 0 + 1) else none

/-- A list element is at most the fold of `max` over the list. -/
private theorem le_foldl_max :
    ∀ (xs : List Nat) (start x : Nat), (x ≤ start ∨ x ∈ xs) → x ≤ xs.foldl max start
  | [], start, x, h => by simpa using h
  | y :: xs, start, x, h => by
    simp only [List.foldl_cons]
    refine le_foldl_max xs _ x ?_
    rcases h with h | h
    · exact .inl (Nat.le_trans h (Nat.le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl (Nat.le_max_right _ _)
      · exact .inr h

omit [DecidableEq L] in
/-- The ranks the check accepts are a rank of the code below its span. -/
public theorem tickSpan_ranked {code : List (Instr L)} {span : Nat}
    (h : tickSpan code = some span) : ∃ rank, Ranked code rank span := by
  unfold tickSpan at h
  dsimp only at h
  split at h
  · rename_i checked
    cases h
    refine
      ⟨fun pc => (ranks code).getD pc 0, fun pc instr hget => ?_,
        fun pc instr hget free q hq valid => ?_⟩
    · refine Nat.lt_succ_of_le ?_
      rw [← Array.foldl_toList]
      refine le_foldl_max _ _ _ ?_
      by_cases inside : pc < (ranks code).size
      · exact .inr (by simp [Array.getD, inside])
      · exact .inl (by simp [Array.getD, inside])
    · have hpc : pc < code.length := (List.getElem?_eq_some_iff.mp hget).1
      have checkedAt :=
        List.all_eq_true.mp (by simpa only [checkRanks] using checked) pc (List.mem_range.mpr hpc)
      simp only [hget, Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at checkedAt
      rcases checkedAt with notFree | each
      · exact absurd free notFree
      · have := each q hq
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at this
        rcases this with out | lt
        · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp valid
          exact absurd (List.getElem?_eq_some_iff.mp hi).1 out
        · exact lt
  · cases h

end Millipede.Lin
