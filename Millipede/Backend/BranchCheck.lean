module

public import Millipede.Backend.Branch
public import Millipede.Backend.LinStep

/-!
# The checker of the branch pass

`checkBranch` validates the output of the branch pass instruction by instruction: each new
instruction is the old one at the same index, or the jump `fuseBranch` makes of it and the
instruction before it, so the pass itself is not trusted.

`BranchCheck.sound` says that when the checker accepts, the new function runs exactly as the old
one. The proof keeps the invariant `FusedHold`: when the next instruction is a rewritten
`jnz d l`, the slot `d` holds the comparison before it. Under it one new step is one old step
(`step_branch_eq`), and every step keeps it (`fusedHold_step`), because a fused `jnz` is not a
label and is reached only from the comparison before it.
-/

namespace Millipede.Backend

open Millipede.Lin
open Millipede.Flat (BinOp)

/-- Check `rewritten` against `code` from one instruction on, given the instruction before it. -/
@[expose]
public def checkBranchFrom :
    Option (Instr Nat) → List (Instr Nat) → List (Instr Nat) → Except String Unit
  | _, [], [] => .ok ()
  | prev, instr :: rest, instr' :: rest' =>
    if instr' = instr ∨ prev.bind (fuseBranch · instr) = some instr' then
      checkBranchFrom (some instr) rest rest'
    else .error ("the branch pass made " ++ toString (repr instr') ++ s!" of {repr instr}")
  | _, _, _ => .error "the branch pass changed the length of the code"

/-- Check the output of the branch pass on one function against its input. -/
@[expose]
public def checkBranch (fn fn' : Fn Nat) : Except String Unit :=
  if
      fn'.name = fn.name ∧
        fn'.params = fn.params ∧
        fn'.results = fn.results ∧
        fn'.dataBytes = fn.dataBytes ∧ fn'.stackSlots = fn.stackSlots then
    checkBranchFrom none fn.code fn'.code
  else .error s!"the branch pass changed the header of {fn.name}"

/-! ## The checker's facts -/

/-- The instruction before the index `pc` of `code`, where `prev` comes before the first. -/
private def prevAt (prev : Option (Instr Nat)) (code : List (Instr Nat)) : Nat → Option (Instr Nat)
  | 0 => prev
  | p + 1 => code[p]?

/-- Advancing `prevAt` past a cons cell records the head instruction as the new predecessor. -/
private theorem prevAt_cons (prev : Option (Instr Nat)) (instr : Instr Nat)
    (rest : List (Instr Nat)) (pc : Nat) :
    prevAt prev (instr :: rest) (pc + 1) = prevAt (some instr) rest pc := by cases pc <;> rfl

/-- What the checker establishes about the old code `code` and the new code `code'` of the branch
pass, where `prev` comes before both: the same labels at the same indices, and every new instruction
is the old one or its fusion with the instruction before it. This is proof-only evidence. -/
private structure BranchCodes (prev : Option (Instr Nat)) (code code' : List (Instr Nat)) :
    Prop where
  /-- the two codes have the same labels at the same indices -/
  labels : code.map labelOf = code'.map labelOf
  /-- every instruction of the new code is the old one or a fused jump -/
  at_ :
    ∀ pc instr',
      code'[pc]? = some instr' →
        ∃ instr,
          code[pc]? = some instr ∧
            (instr' = instr ∨ (prevAt prev code pc).bind (fuseBranch · instr) = some instr')

/-- Components of a fused comparison and conditional branch. This is data. -/
private structure FusedBranchData where
  /-- destination slot written by the comparison -/
  dst : Nat
  /-- binary comparison operator -/
  op : BinOp
  /-- left operand of the comparison -/
  lhs : Operand Nat
  /-- right operand of the comparison -/
  rhs : Operand Nat
  /-- jump target label -/
  label : Nat
  /-- fused comparison kind for `jcmp` -/
  cmp : Cmp

/-- Evidence that `fuseBranch prev instr = some fused` fused a comparison with a conditional jump
described by `data`. This is proof-only evidence. -/
private structure FusedBranchSpec (prev instr fused : Instr Nat) (data : FusedBranchData) :
    Prop where
  /-- `prev` is the comparison writing `data.dst` -/
  prevEq : prev = .bin data.dst data.op data.lhs data.rhs
  /-- `instr` is the conditional jump testing `data.dst` -/
  instrEq : instr = .jnz (.loc data.dst) data.label
  /-- `data.op` corresponds to `data.cmp` -/
  cmpEq : cmpOfBinOp data.op = some data.cmp
  /-- the left operand is distinct from `data.dst` -/
  lhsNe : data.lhs ≠ .loc data.dst
  /-- the right operand is distinct from `data.dst` -/
  rhsNe : data.rhs ≠ .loc data.dst
  /-- `fused` is the fused `jcmp` instruction -/
  fusedEq : fused = .jcmp data.cmp data.lhs data.rhs data.label

/-- What `fuseBranch` needs of its inputs. -/
private theorem fuseBranch_some {prev instr fused : Instr Nat}
    (h : fuseBranch prev instr = some fused) :
    ∃ data : FusedBranchData, FusedBranchSpec prev instr fused data := by
  unfold fuseBranch at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  rename_i cmp hc
  obtain ⟨hCond, rfl⟩ := h
  obtain ⟨rfl, hl, hr⟩ := hCond
  exact ⟨⟨_, _, _, _, _, cmp⟩, ⟨rfl, rfl, hc, hl, hr, rfl⟩⟩

/-- A fused instruction is a conditional jump, which defines no label. -/
private theorem labelOf_fuseBranch {prev instr fused : Instr Nat}
    (h : fuseBranch prev instr = some fused) : labelOf instr = labelOf fused := by
  obtain ⟨_, hFuse⟩ := fuseBranch_some h
  rw [hFuse.instrEq, hFuse.fusedEq]
  rfl

/-- What `checkBranchFrom` establishes. -/
private theorem checkBranchFrom_ok {prev : Option (Instr Nat)} {code code' : List (Instr Nat)}
    (ok : checkBranchFrom prev code code' = .ok ()) : BranchCodes prev code code' := by
  induction code generalizing prev code' with
  | nil =>
    cases code' with
    | nil => exact ⟨rfl, fun _ _ h => by simp at h⟩
    | cons _ _ => simp [checkBranchFrom] at ok
  | cons instr rest ih =>
    cases code' with
    | nil => simp [checkBranchFrom] at ok
    | cons instr' rest' =>
      simp only [checkBranchFrom] at ok
      split at ok
      · rename_i same
        obtain ⟨labels, later⟩ := ih ok
        refine ⟨?_, fun pc j hj => ?_⟩
        · simp only [List.map_cons, labels, List.cons.injEq, and_true]
          rcases same with rfl | fused
          · rfl
          · obtain ⟨p, -, fused⟩ := Option.bind_eq_some_iff.mp fused
            exact labelOf_fuseBranch fused
        · cases pc with
          | zero =>
            cases hj
            exact ⟨instr, rfl, same⟩
          | succ pc => simpa [prevAt_cons] using later pc j (by simpa using hj)
      · simp at ok

/-- On a word of at least one bit, a comparison operation gives a nonzero word exactly when the
comparison of the conditional jump that replaces it holds. -/
private theorem cmpOfBinOp_eval {width : Nat} (pos : 0 < width) {op : BinOp} {cmp : Cmp}
    (h : cmpOfBinOp op = some cmp) :
    ∀ lhs rhs : Word width, (op.eval lhs rhs ≠ 0) ↔ cmp.eval lhs rhs = true := by
  intro lhs rhs
  have one : (1 : Word width) ≠ 0 := by
    intro h1
    have := congrArg BitVec.toNat h1
    simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp pos))] at this
  cases op <;> simp only [cmpOfBinOp, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    by_cases c : lhs = rhs <;>
    simp [BinOp.eval, Cmp.eval, c] <;>
    omega

/-! ## The simulation -/

section Simulation

variable {width : Nat}

/-- The comparison `prev` that the pass fused into the next jump holds in `vals`. -/
private def FuseHolds (prev : Instr Nat) (vals : Nat → Word width) : Prop :=
  match prev with
  | .bin d op lhs rhs => vals d = op.eval (Operand.eval vals lhs) (Operand.eval vals rhs)
  | .mov .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. | .call .. |
    .syscall .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => True

/-- The invariant of a run of the old code: when the next instruction is one the pass fused with
the instruction before it, the fused comparison holds. -/
private def FusedHold (code : List (Instr Nat)) (state : State Nat width) : Prop :=
  ∀ prev instr fused,
    prevAt none code state.pc = some prev →
      code[state.pc]? = some instr → fuseBranch prev instr = some fused → FuseHolds prev state.vals

/-- An operand that is not the slot `d` keeps its word when `d` is set. -/
private theorem eval_setVal_ne {d : Nat} {op : Operand Nat} (ne : op ≠ .loc d)
    (vals : Nat → Word width) (value : Word width) :
    Operand.eval (setVal vals d value) op = Operand.eval vals op := by
  cases op with
  | imm _ => rfl
  | loc _ =>
    simp only [Operand.eval, setVal]
    split <;>
      first
      | rfl
      | exact absurd (congrArg Operand.loc ‹_›) ne

/-- Every step of the old code establishes the invariant: a fused `jnz` is not a label, so a step
reaches it only from the comparison before it, which sets the slot the `jnz` tests. -/
private theorem fusedHold_step (setting : Setting Nat width) (code : List (Instr Nat))
    {state state' : State Nat width} (h : step setting code state = some (.running state')) :
    FusedHold code state' := by
  intro prev instr fused hprev hinstr hfuse
  obtain ⟨data, hFuse⟩ := fuseBranch_some hfuse
  rw [hFuse.prevEq] at hprev ⊢
  rw [hFuse.instrEq] at hinstr
  rcases step_pc setting h with next | ⟨l', found⟩
  · rw [next] at hprev
    rw [step_bin setting hprev] at h
    simp only [State.next, Option.some.injEq, Config.running.injEq] at h
    subst h
    simp [FuseHolds, eval_setVal_ne hFuse.lhsNe, eval_setVal_ne hFuse.rhsNe, setVal]
  · rw [findLabel_get found] at hinstr
    cases hinstr

/-- Under the invariant, one step of the new code is one step of the old code. -/
private theorem step_branch_eq (pos : 0 < width) (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (codes : BranchCodes none code code') {state : State Nat width}
    (inv : FusedHold code state) : step setting code' state = step setting code state := by
  have sameLabels : ∀ l, findLabel code' l = findLabel code l := fun l =>
    (findLabel_congr codes.labels l).symm
  cases hj : code'[state.pc]? with
  | none =>
    have hi : code[state.pc]? = none := by
      have hLen := congrArg List.length codes.labels
      simp only [List.length_map] at hLen
      simp only [List.getElem?_eq_none_iff] at hj ⊢
      omega
    rw [step_none setting hj, step_none setting hi]
  | some instr' =>
    obtain ⟨instr, hi, same | fused⟩ := codes.at_ state.pc instr' hj
    · subst same
      exact step_congr setting (by rw [hj, hi]) sameLabels
    · obtain ⟨prev, hprev, hfuse⟩ := Option.bind_eq_some_iff.mp fused
      have holds := inv prev instr instr' hprev hi hfuse
      obtain ⟨data, hFuse⟩ := fuseBranch_some hfuse
      rw [hFuse.prevEq] at holds
      rw [hFuse.instrEq] at hi
      rw [hFuse.fusedEq] at hj
      simp only [FuseHolds] at holds
      rw [step_jcmp setting hj, step_jnz setting hi]
      simp only [Operand.eval, holds, cmpOfBinOp_eval pos hFuse.cmpEq, State.jump, sameLabels]

/-- Under the invariant, every run of the new code is the run of the old code. -/
private theorem runSteps_branch_eq (pos : 0 < width) (setting : Setting Nat width)
    {code code' : List (Instr Nat)} (codes : BranchCodes none code code') (steps : Nat) :
    ∀ state : State Nat width,
      FusedHold code state →
        runSteps setting code' steps (.running state) =
          runSteps setting code steps (.running state) := by
  induction steps with
  | zero => exact fun _ _ => rfl
  | succ steps ih =>
    intro state inv
    simp only [runSteps, step_branch_eq pos setting codes inv]
    cases h : step setting code state with
    | none => rfl
    | some config =>
      cases config with
      | running state' => exact ih state' (fusedHold_step setting code h)
      | returned _ => simp

/-- A function and the output of the branch pass that `checkBranch` accepted. This is a mix: `fn`
and `result` are data, and `ok` is the checker's success. -/
public structure BranchAccepted where
  /-- the function before the branch pass -/
  fn : Fn Nat
  /-- the function the branch pass gave -/
  result : Fn Nat
  /-- the checker accepted `result` as the branch pass's output on `fn` -/
  ok : checkBranch fn result = .ok ()

/-- When `checkBranch` accepts the output `fn'` of the branch pass on `fn`, for every setting,
call and number of steps `fn'` reaches the configuration `fn` reaches. -/
public theorem BranchCheck.sound (pos : 0 < width) (pass : BranchAccepted)
    (setting : Setting Nat width) (call : CallInputs width) :
    ∀ steps : Nat,
      pass.result.run setting call.args call.mem call.world steps =
        pass.fn.run setting call.args call.mem call.world steps := by
  intro steps
  obtain ⟨fn, fn', ok⟩ := pass
  unfold checkBranch at ok
  split at ok
  · rename_i header
    simp only [Fn.run, Fn.entry, header.2.1, header.2.2.2.1]
    cases enterFrame call.mem setting.dataAddr fn.dataBytes <;> try rfl
    cases setVals (setting.junk 0) fn.params call.args <;> try rfl
    simp only [Option.map_some, Option.bind_some]
    rw [runSteps_branch_eq pos setting (checkBranchFrom_ok ok) steps _
        (fun _ _ _ h => by simp [prevAt] at h)]
  · cases ok

/-- When `checkBranch` accepts, the new function returns exactly what the old one returns. -/
public theorem BranchCheck.runs_iff (pos : 0 < width) (pass : BranchAccepted)
    (setting : Setting Nat width) (call : CallInputs width) :
    ∀ out : Returned width,
      pass.result.Runs setting call.args call.mem call.world out ↔
        pass.fn.Runs setting call.args call.mem call.world out := by
  intro out
  have results : pass.result.results = pass.fn.results := by
    have ok := pass.ok
    unfold checkBranch at ok
    split at ok
    · rename_i header
      exact header.2.2.1
    · simp at ok
  simp only [Fn.Runs, BranchCheck.sound pos pass setting call, results]

end Simulation

end Millipede.Backend
