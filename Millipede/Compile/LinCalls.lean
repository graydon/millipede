module

public import Millipede.Compile.LinTicks

/-!
# The callees a Lin function pays for

The machine steps of a call of a function include the steps of every callee it calls, and each
callee's declared cost bounds those of one of its calls. A run reaches an instruction that lies
on no cycle of the code at most once, and when every cycle of the code charges cost it reaches any
instruction at most once between two units of cost. So a function pays for a callee called
outside its loops once, and for a callee called inside a loop once for each unit of cost the run
charges.

`CallsBounded` states this with a potential for each instruction, which falls along every
instruction by at least the cost of the callee it calls, and rises by at most `perTick` for each
unit of cost the instruction charges and by `perStep`. A run that returns then pays its callees at
most the potential at its entry, `perTick` for each unit of cost and `perStep` for each step, which
`Backend.select_correct_within` proves of the machine's steps. `callBound` computes a potential
whose `perTick` is at most the cost of the calls on cycles and checks it, and `callBound_bounded`
proves that a potential the check accepts is one. `runSteps_cost_le` says that a run that
returns starts at an instruction and only adds cost.
-/

namespace Millipede.Lin

variable {L : Type} [DecidableEq L] {width : Nat}

/-- The machine steps an instruction may take besides its own: `callCost` of the callee of a call,
and none for every other instruction. -/
@[expose]
public def Instr.callCharge (callCost : String → Nat) : Instr L → Nat
  | .call sym _ _ _ => callCost sym
  | _ => 0

/-- A potential of the instructions of `code` that bounds the costs of the callees a run calls:
along every instruction it falls by at least the cost of the instruction's callee, and it rises by
at most `perTick` for each unit of cost the instruction charges and `perStep`. This is a `Prop`. -/
public structure CallsBounded (code : List (Instr L)) (callCost : String → Nat)
    (potential : Nat → Nat) (perTick perStep : Nat) : Prop where
  /-- the potential falls along an instruction by the cost of its callee, up to its charge -/
  falls :
    ∀ pc instr,
      code[pc]? = some instr →
        ∀ q ∈ instr.succs code pc,
          (code[q]?).isSome →
            instr.callCharge callCost + potential q ≤
              potential pc + instr.charge * perTick + perStep

/-- **A run that returns starts at an instruction and only adds cost.** -/
public theorem runSteps_cost_le {setting : Setting L width} {code : List (Instr L)} :
    ∀ (fuel : Nat) (state : State L width) (out : Returned width),
      runSteps setting code fuel (.running state) = some (.returned out) →
        (code[state.pc]?).isSome ∧ state.cost ≤ out.cost
  | 0, _, _, h => by cases h
  | fuel + 1, state, out, h => by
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
        obtain ⟨vals, hget, hcost⟩ := step_returned hstep
        exact
          ⟨by simp [hget], by
            rw [← h, hcost]
            exact Nat.le_refl _⟩
      | running next =>
        obtain ⟨instr, hget, effect⟩ := step_running hstep
        have hcost := effect.cost
        have := (runSteps_cost_le fuel next out h).2
        exact ⟨by simp [hget], by omega⟩

/-! ## The check -/

/-- The indices each instruction of `code` may continue at within the code. -/
private def succTable (code : List (Instr L)) : Array (List Nat) :=
  let instrs := code.toArray
  (Array.range code.length).map fun pc => (instrs[pc]!.succs code pc).filter (· < code.length)

/-- Whether a path of continuations from one of `start` reaches `target`, searching depth first
and visiting each index once. -/
public def reaches (table : Array (List Nat)) (start : List Nat) (target : Nat) : Bool :=
  Id.run do
    let mut seen : Array Bool := Array.replicate table.size false
    let mut stack : List Nat := start
    for _ in [0:3 * table.size + start.length + 1] do
      match stack with
      | [] =>
        return false
      | pc :: rest =>
        if pc == target then
          return true
        stack := rest
        if !seen[pc]! then
          seen := seen.set! pc true
          stack := table[pc]! ++ stack
    return false

/-- The largest rise of the potential per unit of cost that the check tries: the sum of the costs
of the callees of the calls that lie on a cycle of the code. Every cycle charges at least one unit
of cost when the code has a `Lin.tickSpan`, so this rise pays for every call of a cycle. -/
private def cyclePerTick (code : List (Instr L)) (callCost : String → Nat) : Nat :=
  let table := succTable code
  ((List.range code.length).zip code).foldl
    (fun sum (pc, instr) =>
      match instr with
      | .call sym _ _ _ => if reaches table table[pc]! pc then sum + callCost sym else sum
      | _ => sum)
    0

/-- One pass of the potential the check tries, over the instructions from the last to the first:
each takes the largest potential of its continuations plus the cost of its callee, less
`perTick` for each unit of cost it charges. -/
private def relaxCalls (code : List (Instr L)) (table : Array (List Nat)) (callCost : String → Nat)
    (perTick : Nat) (potential : Array Nat) : Array Nat :=
  let instrs := code.toArray
  (List.range code.length).reverse.foldl
    (fun potential pc =>
      let instr := instrs[pc]!
      let most := table[pc]!.foldl (fun most q => max most potential[q]!) 0
      potential.set! pc (most + instr.callCharge callCost - instr.charge * perTick))
    potential

/-- The potential the check tries, relaxed until it stops changing, at most once for each
instruction and once more. The check below does not trust it. -/
private def callPotential (code : List (Instr L)) (callCost : String → Nat) (perTick : Nat) :
    Array Nat :=
  let table := succTable code
  let rec go : Nat → Array Nat → Array Nat
    | 0, potential => potential
    | fuel + 1, potential =>
      let next := relaxCalls code table callCost perTick potential
      if next == potential then potential else go fuel next
  go (code.length + 1) (Array.replicate code.length 0)

/-- Whether the potential falls along every instruction as `CallsBounded` says, with no rise per
step. -/
public def checkCalls (code : List (Instr L)) (callCost : String → Nat) (potential : Array Nat)
    (perTick : Nat) : Bool :=
  (List.range code.length).all fun pc =>
    match code[pc]? with
    | none => true
    | some instr =>
      (instr.succs code pc).all fun q =>
        !decide (q < code.length) ||
          decide
            (instr.callCharge callCost + potential.getD q 0 ≤
              potential.getD pc 0 + instr.charge * perTick)

/-- What the callees of a function may cost a run of its code, as `callBound` finds it. This is
data. -/
public structure CallBound where
  /-- the potential at the entry, which pays for the calls outside loops -/
  entry : Nat
  /-- the potential's rise for each unit of cost, which pays for the calls on cycles -/
  perTick : Nat
  deriving DecidableEq, Repr

/-- The bound on the costs of the callees of a function's code with the rise `perTick`, when the
check accepts the potential it tries. -/
private def callBoundAt (code : List (Instr L)) (callCost : String → Nat) (perTick : Nat) :
    Option CallBound :=
  let potential := callPotential code callCost perTick
  if checkCalls code callCost potential perTick then some ⟨potential.getD 0 0, perTick⟩ else none

/-- The bound on the costs of the callees of a function's code, with the least rise the check
accepts among `cyclePerTick` divided by 32, 16, 8, 4, 2 and 1. An iteration of a loop charges a
unit of cost for each node of its body, so a rise smaller than the cost of its calls pays for
them. -/
public def callBound (code : List (Instr L)) (callCost : String → Nat) : Option CallBound :=
  let most := cyclePerTick code callCost
  ([32, 16, 8, 4, 2, 1].map fun parts => (most + parts - 1) / parts).findSome?
    (callBoundAt code callCost)

omit [DecidableEq L] in
/-- **A bound the check accepts is one**: its potential falls along every instruction as
`CallsBounded` says. -/
public theorem callBound_bounded {code : List (Instr L)} {callCost : String → Nat}
    {bound : CallBound} (h : callBound code callCost = some bound) :
    ∃ potential,
      CallsBounded code callCost potential bound.perTick 0 ∧ potential 0 = bound.entry := by
  obtain ⟨perTick, -, h⟩ := List.exists_of_findSome?_eq_some h
  unfold callBoundAt at h
  dsimp only at h
  split at h
  · rename_i checked
    cases h
    refine
      ⟨fun pc => (callPotential code callCost perTick).getD pc 0,
        ⟨fun pc instr hget q hq valid => ?_⟩, rfl⟩
    have hpc : pc < code.length := (List.getElem?_eq_some_iff.mp hget).1
    have checkedAt :=
      List.all_eq_true.mp (by simpa only [checkCalls] using checked) pc (List.mem_range.mpr hpc)
    simp only [hget, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at checkedAt
    rcases checkedAt q hq with out | le
    · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp valid
      exact absurd (List.getElem?_eq_some_iff.mp hi).1 out
    · omega
  · cases h

end Millipede.Lin
