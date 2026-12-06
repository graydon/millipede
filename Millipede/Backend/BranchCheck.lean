module

public import Millipede.Backend.Branch
public import Millipede.Backend.LinStep

/-!
# The checker of the branch pass

`checkBranch` validates the output of the branch pass instruction by instruction: each
instruction of the new code is the instruction of the old code at the same index, or the
conditional jump that `fuseBranch` makes of it and the instruction before it. The checker does
not trust `branchFn`, so the pass may change without touching the proof.

`BranchCheck.sound` says that when the checker accepts, the new function runs exactly as the old
one, for every setting, argument list and number of steps, on a target whose words have at least
one bit. The proof keeps an invariant of the old run, `FusedHold`, which says that when the next
instruction is a `jnz d l` that the pass rewrote, the slot `d` holds the comparison of the
instruction before it. Under the invariant one step of the new code is one step of the old code
(`step_branch_eq`), and every step establishes the invariant (`fusedHold_step`), because a fused
`jnz` is not a label, so it is reached only from the comparison before it.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Check `rewritten` against `code` from one instruction on, given the instruction before it. -/
def checkBranchFrom : Option (Instr Nat) → List (Instr Nat) → List (Instr Nat) → Except String Unit
  | _, [], [] => .ok ()
  | prev, instr :: rest, instr' :: rest' =>
    if instr' = instr ∨ prev.bind (fuseBranch · instr) = some instr' then
      checkBranchFrom (some instr) rest rest'
    else .error s!"the branch pass made {repr instr'} of {repr instr}"
  | _, _, _ => .error "the branch pass changed the length of the code"

/-- Check the output of the branch pass on one function against its input. -/
def checkBranch (fn fn' : Fn Nat) : Except String Unit :=
  if fn'.name = fn.name ∧ fn'.params = fn.params ∧ fn'.results = fn.results ∧
      fn'.dataBytes = fn.dataBytes ∧ fn'.stackSlots = fn.stackSlots then
    checkBranchFrom none fn.code fn'.code
  else .error s!"the branch pass changed the header of {fn.name}"

/-! ## The checker's facts -/

/-- What the checker establishes about one index: the new instruction is the old one, or the
fusion of the old one with the instruction before it. -/
def BranchAt (code code' : List (Instr Nat)) (pc : Nat) : Prop :=
  ∀ instr', code'[pc]? = some instr' → ∃ instr, code[pc]? = some instr ∧
    (instr' = instr ∨ ∃ p prev, pc = p + 1 ∧ code[p]? = some prev ∧
      fuseBranch prev instr = some instr')

/-- A fused instruction is a conditional jump, which defines no label. -/
theorem labelOf_fuseBranch {prev instr fused : Instr Nat} (h : fuseBranch prev instr = some fused) :
    labelOf instr = labelOf fused := by
  unfold fuseBranch at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  obtain ⟨-, rfl⟩ := h
  rfl

/-- What `checkBranchFrom` establishes: the codes define the same labels at the same indices, and
every new instruction is the old one or a fusion. -/
theorem checkBranchFrom_ok {prev : Option (Instr Nat)} {code code' : List (Instr Nat)}
    (ok : checkBranchFrom prev code code' = .ok ()) :
    code.map labelOf = code'.map labelOf ∧
      (∀ instr', code'[0]? = some instr' → ∃ instr, code[0]? = some instr ∧
        (instr' = instr ∨ prev.bind (fuseBranch · instr) = some instr')) ∧
      ∀ pc, BranchAt code code' (pc + 1) := by
  induction code generalizing prev code' with
  | nil =>
    cases code' with
    | nil => simp [BranchAt]
    | cons _ _ => simp [checkBranchFrom] at ok
  | cons instr rest ih =>
    cases code' with
    | nil => simp [checkBranchFrom] at ok
    | cons instr' rest' =>
      simp only [checkBranchFrom] at ok
      split at ok
      · rename_i same
        obtain ⟨labels, first, later⟩ := ih ok
        refine ⟨?_, by simpa using same, ?_⟩
        · simp only [List.map_cons, labels, List.cons.injEq, and_true]
          rcases same with rfl | fused
          · rfl
          · cases prev with
            | none => simp at fused
            | some p => exact labelOf_fuseBranch fused
        · intro pc
          cases pc with
          | zero =>
            intro j hj
            obtain ⟨i, hi, eq⟩ := first j (by simpa using hj)
            refine ⟨i, by simpa using hi, ?_⟩
            rcases eq with rfl | fused
            · exact .inl rfl
            · exact .inr ⟨0, instr, rfl, rfl, by simpa using fused⟩
          | succ pc =>
            intro j hj
            obtain ⟨i, hi, eq⟩ := later pc j (by simpa using hj)
            refine ⟨i, by simpa using hi, ?_⟩
            rcases eq with rfl | ⟨p, prevI, hp, hprev, fused⟩
            · exact .inl rfl
            · exact .inr ⟨p + 1, prevI, by omega, by simpa using hprev, fused⟩
      · simp at ok

/-- What `fuseBranch` needs of its inputs. -/
theorem fuseBranch_some {prev instr fused : Instr Nat} (h : fuseBranch prev instr = some fused) :
    ∃ d op lhs rhs l cmp, prev = .bin d op lhs rhs ∧ instr = .jnz (.loc d) l ∧
      cmpOfBinOp op = some cmp ∧ lhs ≠ .loc d ∧ rhs ≠ .loc d ∧ fused = .jcmp cmp lhs rhs l := by
  unfold fuseBranch at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  rename_i cmp hc
  obtain ⟨⟨rfl, hl, hr⟩, rfl⟩ := h
  exact ⟨_, _, _, _, _, cmp, rfl, rfl, hc, hl, hr, rfl⟩

/-- On a word of at least one bit, a comparison operation gives a nonzero word exactly when the
comparison of the conditional jump that replaces it holds. -/
theorem cmpOfBinOp_eval {width : Nat} (pos : 0 < width) {op : BinOp} {cmp : Cmp}
    (h : cmpOfBinOp op = some cmp) :
    ∀ lhs rhs : Word width, (op.eval lhs rhs ≠ 0) ↔ cmp.eval lhs rhs = true := by
  intro lhs rhs
  have one : (1 : Word width) ≠ 0 := by
    intro h1
    have := congrArg BitVec.toNat h1
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp pos))] at this
  cases op <;> simp [cmpOfBinOp] at h <;> subst h <;>
    by_cases c : lhs = rhs <;> simp [BinOp.eval, Cmp.eval, c] <;> omega

/-! ## The simulation -/

section Simulation

variable {width : Nat}

/-- The comparison `prev` that the pass fused into the next jump holds in `vals`. -/
def FuseHolds (prev : Instr Nat) (vals : Nat → Word width) : Prop :=
  match prev with
  | .bin d op lhs rhs => vals d = op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | _ => True

/-- The invariant of a run of the old code: when the next instruction is one the pass fused with
the instruction before it, the fused comparison holds. -/
def FusedHold (code : List (Instr Nat)) (state : State Nat width) : Prop :=
  ∀ p prev instr fused, state.pc = p + 1 → code[p]? = some prev → code[state.pc]? = some instr →
    fuseBranch prev instr = some fused → FuseHolds prev state.vals

/-- An operand that is not the slot `d` keeps its word when `d` is set. -/
theorem eval_setVal_ne {d : Nat} {op : Operand Nat} (ne : op ≠ .loc d) :
    ∀ (vals : Nat → Word width) (value : Word width),
      Operand.eval (setVal vals d value) op = Operand.eval vals op := by
  intro vals value
  cases op with
  | loc l => simp only [Operand.eval, setVal]; simp_all
  | imm _ => rfl

/-- Every step of the old code establishes the invariant: a fused `jnz` is not a label, so a step
reaches it only from the comparison before it, which sets the slot the `jnz` tests. -/
theorem fusedHold_step (setting : Setting Nat width) (code : List (Instr Nat)) :
    ∀ state state' : State Nat width,
      step setting code state = some (.running state') → FusedHold code state' := by
  intro state state' h p prev instr fused hpc hprev hinstr hfuse
  obtain ⟨d, op, lhs, rhs, l, cmp, rfl, rfl, -, hl, hr, -⟩ := fuseBranch_some hfuse
  rcases step_pc setting h with next | ⟨l', found⟩
  · -- the step ran the comparison at `p`
    have hp : p = state.pc := by omega
    subst hp
    rw [step_bin setting hprev] at h
    simp only [State.next, Option.some.injEq, Config.running.injEq] at h
    subst h
    simp only [FuseHolds, eval_setVal_ne hl, eval_setVal_ne hr]
    simp [setVal]
  · -- a jump lands on a label, which is not the fused `jnz`
    rw [findLabel_get found] at hinstr
    cases hinstr

/-- What the checker establishes about the old code `code` and the new code `code'` of the
branch pass. This is proof-only evidence. -/
structure BranchCodes (code code' : List (Instr Nat)) : Prop where
  /-- the two codes have the same labels at the same indices -/
  labels : code.map labelOf = code'.map labelOf
  /-- every instruction of the new code is the old one or a fused jump -/
  at_ : ∀ pc, BranchAt code code' pc

/-- The checker's facts at every index, from the checker's success on a whole code. -/
theorem checkBranchFrom_none_ok {code code' : List (Instr Nat)}
    (ok : checkBranchFrom none code code' = .ok ()) : BranchCodes code code' := by
  obtain ⟨labels, first, later⟩ := checkBranchFrom_ok ok
  refine ⟨labels, fun pc => ?_⟩
  cases pc with
  | zero =>
    intro instr' h
    obtain ⟨instr, hi, eq⟩ := first instr' h
    exact ⟨instr, hi, by simpa using eq⟩
  | succ pc => exact later pc

/-- Under the invariant, one step of the new code is one step of the old code. -/
theorem step_branch_eq (pos : 0 < width) (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (codes : BranchCodes code code') :
    ∀ state : State Nat width, FusedHold code state →
      step setting code' state = step setting code state := by
  intro state inv
  have sameLabels : ∀ l, findLabel code' l = findLabel code l :=
    fun l => (findLabel_congr codes.labels l).symm
  have len : code'.length = code.length := by
    simpa using (congrArg List.length codes.labels).symm
  cases hj : code'[state.pc]? with
  | none =>
    -- both codes end at the same index
    have hi : code[state.pc]? = none := by
      simp only [List.getElem?_eq_none_iff] at hj ⊢; omega
    rw [step_none setting hj, step_none setting hi]
  | some instr' =>
    obtain ⟨instr, hi, same | ⟨p, prev, hpc, hprev, hfuse⟩⟩ := codes.at_ state.pc instr' hj
    · subst same
      exact step_congr setting (by rw [hj, hi]) sameLabels
    · -- a fused jump decides as the `jnz` it replaces
      have holds := inv p prev instr instr' hpc hprev hi hfuse
      obtain ⟨d, op, lhs, rhs, l, cmp, rfl, rfl, hcmp, -, -, rfl⟩ := fuseBranch_some hfuse
      simp only [FuseHolds] at holds
      rw [step_jcmp setting hj, step_jnz setting hi]
      simp only [Operand.eval, holds, cmpOfBinOp_eval pos hcmp, State.jump, sameLabels]

/-- Under the invariant, every run of the new code is the run of the old code. -/
theorem runSteps_branch_eq (pos : 0 < width) (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (codes : BranchCodes code code') :
    ∀ (steps : Nat) (state : State Nat width), FusedHold code state →
      runSteps setting code' steps (.running state) = runSteps setting code steps (.running state) := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro state inv
    simp only [runSteps]
    rw [step_branch_eq pos setting codes state inv]
    cases h : step setting code state with
    | none => rfl
    | some config =>
      cases config with
      | running state' => exact ih state' (fusedHold_step setting code state state' h)
      | returned _ => simp

/-- A function and the output of the branch pass that `checkBranch` accepted. This is a mix: `fn`
and `result` are data, and `ok` is the checker's success. -/
structure BranchAccepted where
  /-- the function before the branch pass -/
  fn : Fn Nat
  /-- the function the branch pass gave -/
  result : Fn Nat
  /-- the checker accepted `result` as the branch pass's output on `fn` -/
  ok : checkBranch fn result = .ok ()

/-- When `checkBranch` accepts the output `fn'` of the branch pass on `fn`, the two functions run
alike: for every setting, call and number of steps, `fn'` reaches the configuration `fn` reaches,
on a target whose words have at least one bit. The proof is `runSteps_branch_eq` from the entry,
where the invariant holds because no instruction comes before the first. -/
theorem BranchCheck.sound (pos : 0 < width) (pass : BranchAccepted) (setting : Setting Nat width)
    (call : CallInputs width) :
    ∀ steps : Nat, pass.result.run setting call.args call.mem call.world steps =
      pass.fn.run setting call.args call.mem call.world steps := by
  intro steps
  obtain ⟨fn, fn', ok⟩ := pass
  obtain ⟨args, mem, world⟩ := call
  dsimp only
  unfold checkBranch at ok
  split at ok
  · rename_i header
    have codes := checkBranchFrom_none_ok ok
    simp only [Fn.run, Fn.entry, header.2.1, header.2.2.2.1]
    cases enterFrame mem setting.dataAddr fn.dataBytes with
    | none => rfl
    | some entryMem =>
      cases setVals (setting.junk 0) fn.params args with
      | none => rfl
      | some vals =>
        simp only [Option.map_some, Option.bind_some]
        rw [runSteps_branch_eq pos setting codes steps _ (fun _ _ _ _ hpc => by
          simp at hpc)]
  · simp at ok

/-- When `checkBranch` accepts, the new function returns on a call exactly when the old one does,
with the same outcome. -/
theorem BranchCheck.runs_iff (pos : 0 < width) (pass : BranchAccepted) (setting : Setting Nat width)
    (call : CallInputs width) :
    ∀ out : Returned width, pass.result.Runs setting call.args call.mem call.world out ↔
      pass.fn.Runs setting call.args call.mem call.world out := by
  intro out
  have results : pass.result.results = pass.fn.results := by
    have ok := pass.ok
    unfold checkBranch at ok
    split at ok
    · rename_i header; exact header.2.2.1
    · simp at ok
  simp only [Fn.Runs, BranchCheck.sound pos pass setting call, results]

end Simulation

end Millipede.Backend
