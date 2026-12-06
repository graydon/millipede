module

public import Millipede.Compile.Linearize
public import Millipede.Compile.LinSem

/-!
# Correctness of linearize

`Linearize.correct` proves `Linearize.Correctness`: when a Flat function returns, its linearized
code run under the Lin semantics returns the same result words, memory, events and cost. The Lin
run uses the Flat context's calls, oracle and system calls, the same data block, and no location
is destroyed by a call.

The proof is a forward simulation. A Flat state corresponds to the Lin state with the same slots,
memory, world and cost, at the index in the code that the simulation is at. `exec_sim` shows, by
induction on the fuel of the Flat interpreter, that when the code of a statement lies at index
`pc` of the function's code, the Lin code from `pc` reaches the state that corresponds to the
statement's outcome: the index just past its code when it falls through, the label of the
enclosing `block` or `loop` when it branches, and the return when it returns. A jump finds its
label because `stmt_labels` shows that the labels a statement places are distinct, so
`findLabel_of_getElem?` finds each one where it was placed.
-/

@[expose] public section

namespace Millipede.Linearize

open Millipede.Flat (Stmt)
open Millipede.Lin (Instr Config findLabel runSteps)

/-! ## Labels -/

/-- The label an instruction places, if it is a label. -/
def labelOf? {L : Type} : Instr L → Option Nat
  | .label l => some l
  | _ => none

/-- The labels placed in a piece of code, in order. -/
def labelsOf {L : Type} (code : List (Instr L)) : List Nat := code.filterMap labelOf?

@[simp] theorem labelsOf_nil {L : Type} : labelsOf ([] : List (Instr L)) = [] := rfl

@[simp] theorem labelsOf_append {L : Type} (first second : List (Instr L)) :
    labelsOf (first ++ second) = labelsOf first ++ labelsOf second := by
  simp [labelsOf]

@[simp] theorem labelsOf_cons {L : Type} (instr : Instr L) (code : List (Instr L)) :
    labelsOf (instr :: code) = (labelOf? instr).toList ++ labelsOf code := by
  cases h : labelOf? instr <;> simp [labelsOf, h]

/-- A label placed at some index of the code is among the code's labels. -/
theorem mem_labelsOf {L : Type} {code : List (Instr L)} {pc l : Nat}
    (h : code[pc]? = some (.label l)) : l ∈ labelsOf code := by
  simp only [labelsOf, List.mem_filterMap]
  exact ⟨.label l, List.mem_of_getElem? h, rfl⟩

/-- In code whose labels are distinct, `findLabel` finds a label at the index where it is
placed. -/
theorem findLabel_of_getElem? {L : Type} {code : List (Instr L)} {pc l : Nat}
    (distinct : (labelsOf code).Nodup) (h : code[pc]? = some (.label l)) :
    findLabel code l = some pc := by
  induction code generalizing pc with
  | nil => simp at h
  | cons instr code ih =>
    cases pc with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [findLabel]
    | succ pc =>
      simp only [List.getElem?_cons_succ] at h
      rw [labelsOf_cons, List.nodup_append] at distinct
      have found : findLabel code l = some pc := ih distinct.2.1 h
      cases instr with
      | label l' =>
        have differ : l' ≠ l := by
          intro same
          subst same
          exact distinct.2.2 l' (by simp [labelOf?]) l' (mem_labelsOf h) rfl
        simp [findLabel, differ, found]
      | _ => simp [findLabel, found]

/-- The code of a statement uses label numbers from `next` on, places each of its labels once,
and places only labels below the next unused number. -/
theorem stmt_labels (s : Stmt) (targets : List Nat) (next : Nat) :
    next ≤ (stmt s targets next).next ∧ (labelsOf (stmt s targets next).code).Nodup ∧
      ∀ l ∈ labelsOf (stmt s targets next).code, next ≤ l ∧ l < (stmt s targets next).next := by
  induction s generalizing targets next with
  | br depth =>
    simp only [stmt]
    split <;> simp [labelOf?]
  | seq first second ihFirst ihSecond =>
    have firstFacts := ihFirst targets next
    have secondFacts := ihSecond targets (stmt first targets next).next
    simp only [stmt]
    generalize stmt first targets next = firstOut at *
    generalize stmt second targets firstOut.next = secondOut at *
    simp only [labelsOf_append, List.nodup_append]
    grind
  | ite cond thenBranch elseBranch ihThen ihElse =>
    have elseFacts := ihElse targets (next + 2)
    have thenFacts := ihThen targets (stmt elseBranch targets (next + 2)).next
    simp only [stmt]
    generalize stmt elseBranch targets (next + 2) = elseOut at *
    generalize stmt thenBranch targets elseOut.next = thenOut at *
    simp only [labelsOf_cons, labelsOf_append, labelOf?, Option.toList_some, Option.toList_none,
      labelsOf_nil, List.nodup_append, List.nodup_cons, List.nil_append, List.singleton_append]
    grind
  | block body ih =>
    have bodyFacts := ih (next :: targets) (next + 1)
    simp only [stmt]
    generalize stmt body (next :: targets) (next + 1) = bodyOut at *
    simp only [labelsOf_cons, labelsOf_append, labelOf?, Option.toList_some, labelsOf_nil,
      List.nodup_append, List.nodup_cons, List.append_nil]
    grind
  | loop body ih =>
    have bodyFacts := ih (next :: targets) (next + 1)
    simp only [stmt]
    generalize stmt body (next :: targets) (next + 1) = bodyOut at *
    simp only [labelsOf_cons, labelOf?, Option.toList_some, List.nodup_cons, List.singleton_append]
    grind
  | _ => simp [stmt, labelOf?]

/-! ## Code in place -/

/-- The piece of code `piece` lies in `code` from index `pc` on. -/
def At {L : Type} (code : List (Instr L)) (pc : Nat) (piece : List (Instr L)) : Prop :=
  ∀ i, i < piece.length → code[pc + i]? = piece[i]?

theorem At.left {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code pc first := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem At.right {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code (pc + first.length) second := by
  intro i hi
  have := h (first.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem At.head {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : code[pc]? = some instr := by
  simpa using h 0 (by simp)

theorem At.tail {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : At code (pc + 1) piece := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  rw [show pc + (i + 1) = pc + 1 + i by omega] at this
  simpa using this

/-! ## The simulation -/

-- the width of a word in bits
variable {width : Nat}

/-- The Lin setting of a run of a Flat function in context `ctx` with its data block at
`dataAddr`: the same oracle, system calls and calls, and no location destroyed by a call. Junk
words are zero, which is what Flat's slots start with. -/
def setting (ctx : Flat.Ctx width) (dataAddr : Nat) : Lin.Setting Nat width where
  oracle := ctx.oracle
  syscalls := ctx.syscalls
  calls := ctx.env
  dataAddr := dataAddr
  clobbered := fun _ => false
  junk := fun _ _ => 0

/-- The Lin state that corresponds to a Flat state at index `pc`, after `calls` calls. -/
def toLin (st : Flat.State width) (pc calls : Nat) : Lin.State Nat width where
  pc := pc
  vals := st.frame.slots
  mem := st.mem
  world := st.world
  cost := st.cost
  calls := calls

/-- The Lin code a simulation runs and the setting it runs under. This is data, fixed for the
whole simulation of one function. -/
structure LinCode (width : Nat) where
  /-- the setting of the Lin run -/
  setting : Lin.Setting Nat width
  /-- the linearized function's code -/
  code : List (Instr Nat)

/-- Lin code runs from one configuration to another in some number of steps. -/
def Reaches (lin : LinCode width) (start finish : Config Nat width) : Prop :=
  ∃ steps : Nat, runSteps lin.setting lin.code steps start = some finish

theorem Reaches.refl (lin : LinCode width) (config : Config Nat width) :
    Reaches lin config config := ⟨0, rfl⟩

theorem Reaches.trans {lin : LinCode width} {start middle finish : Config Nat width} (first : Reaches lin start middle)
    (second : Reaches lin middle finish) : Reaches lin start finish := by
  obtain ⟨n, hn⟩ := first
  obtain ⟨m, hm⟩ := second
  exact ⟨n + m, by rw [Lin.runSteps_add, hn]; exact hm⟩

theorem Reaches.single {lin : LinCode width}
    {state : Lin.State Nat width} {finish : Config Nat width}
    (h : Lin.step lin.setting lin.code state = some finish) :
    Reaches lin (.running state) finish :=
  ⟨1, by simp [runSteps, h]⟩

/-- What the Lin code from `start` does when the Flat statement whose code ends at index `pcEnd`
has the outcome `outcome`. It reaches the corresponding state at `pcEnd` when the statement falls
through, at the label of the `depth`th target when it branches, and the return when it returns,
and the data block stays in place. Nothing is claimed when the statement is stuck or runs out of
fuel. -/
def Matches (lin : LinCode width) (targets : List Nat)
    (start : Lin.State Nat width) (pcEnd : Nat) : Flat.Outcome width → Prop
  | .normal st' => st'.frame.dataAddr = lin.setting.dataAddr ∧
      ∃ calls, Reaches lin (.running start) (.running (toLin st' pcEnd calls))
  | .branch depth st' => st'.frame.dataAddr = lin.setting.dataAddr ∧
      ∀ label pc, targets[depth]? = some label → findLabel lin.code label = some pc →
        ∃ calls, Reaches lin (.running start) (.running (toLin st' pc calls))
  | .ret vals st' => Reaches lin (.running start)
      (.returned { outcome := { results := vals, mem := st'.mem, world := st'.world },
                   cost := st'.cost })
  | .stuck => True
  | .outOfFuel => True

/-- A run that first reaches `middle` and then does what an outcome says does what it says. -/
theorem Matches.pre {lin : LinCode width}
    {targets : List Nat} {start middle : Lin.State Nat width} {pcEnd : Nat}
    {outcome : Flat.Outcome width}
    (first : Reaches lin (.running start) (.running middle))
    (rest : Matches lin targets middle pcEnd outcome) :
    Matches lin targets start pcEnd outcome := by
  cases outcome with
  | normal st' =>
    obtain ⟨addr, calls, reach⟩ := rest
    exact ⟨addr, calls, first.trans reach⟩
  | branch depth st' =>
    obtain ⟨addr, reach⟩ := rest
    refine ⟨addr, fun label pc hl hp => ?_⟩
    obtain ⟨calls, reach⟩ := reach label pc hl hp
    exact ⟨calls, first.trans reach⟩
  | ret vals st' => exact first.trans rest
  | stuck => trivial
  | outOfFuel => trivial

/-! ## Instructions that are not control -/

@[simp] theorem eval_operand (frame : Flat.Frame width) (op : Flat.Operand) :
    Lin.Operand.eval frame.slots (operand op) = op.eval frame := by
  cases op <;> rfl

@[simp] theorem evalList_operand (frame : Flat.Frame width) (ops : List Flat.Operand) :
    Lin.Operand.evalList frame.slots (ops.map operand) = ops.map (·.eval frame) := by
  simp [Lin.Operand.evalList, Function.comp_def]

@[simp] theorem setVal_slots (frame : Flat.Frame width) (dst : Nat) (value : Word width) :
    Lin.setVal frame.slots dst value = (frame.set dst value).slots := rfl

/-- Setting slots to the results of a call, when there are as many results as slots, is what
Flat's `Frame.setAll` does. -/
theorem setVals_eq_setAll (frame : Flat.Frame width) (dsts : List Nat)
    (results : List (Word width)) (same : results.length = dsts.length) :
    Lin.setVals frame.slots dsts results = some (frame.setAll dsts results).slots := by
  induction dsts generalizing frame results with
  | nil => cases results <;> simp_all [Lin.setVals, Flat.Frame.setAll]
  | cons dst dsts ih =>
    cases results with
    | nil => simp at same
    | cons result results =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      simp only [Lin.setVals, Flat.Frame.setAll]
      exact ih (frame.set dst result) results same

@[simp] theorem setAll_dataAddr (frame : Flat.Frame width) (dsts : List Nat)
    (results : List (Word width)) : (frame.setAll dsts results).dataAddr = frame.dataAddr := by
  induction dsts generalizing frame results with
  | nil => rfl
  | cons dst dsts ih => cases results <;> simp [Flat.Frame.setAll, ih, Flat.Frame.set]

/-- The Lin code of a call or system call does what Flat's `finishCall` says. -/
theorem matches_finishCall {lin : LinCode width} {targets : List Nat} {st : Flat.State width}
    {pc calls : Nat} {dsts : List Nat} {result : Option (CallOutcome width)}
    (addr : st.frame.dataAddr = lin.setting.dataAddr)
    (stepEq : ∀ out : CallOutcome width, result = some out →
      out.results.length = dsts.length →
      Lin.step lin.setting lin.code (toLin st pc calls) =
        (Lin.setVals st.frame.slots dsts out.results).map fun vals =>
          .running { pc := pc + 1, vals, mem := out.mem, world := out.world, cost := st.cost,
                     calls := calls + 1 }) :
    Matches lin targets (toLin st pc calls) (pc + 1)
      (Flat.finishCall st dsts result) := by
  cases result with
  | none => trivial
  | some out =>
    simp only [Flat.finishCall]
    split
    · next same =>
      refine ⟨by simp [setAll_dataAddr, addr], calls + 1, Reaches.single ?_⟩
      rw [stepEq out rfl same, setVals_eq_setAll _ _ _ same]
      rfl
    · trivial

/-- The end index of a matched outcome can be restated by an equal one. -/
theorem Matches.congr_pc {lin : LinCode width}
    {targets : List Nat} {start : Lin.State Nat width} {pcEnd pcEnd' : Nat}
    {outcome : Flat.Outcome width} (same : pcEnd = pcEnd')
    (h : Matches lin targets start pcEnd outcome) :
    Matches lin targets start pcEnd' outcome := same ▸ h

/-- When the code from `pcMid` reaches `pcEnd` without changing the state, an outcome that
falls through at `pcMid` falls through at `pcEnd`, and every other outcome is unchanged. -/
theorem Matches.post {lin : LinCode width}
    {targets : List Nat} {start : Lin.State Nat width} {pcMid pcEnd : Nat}
    {outcome : Flat.Outcome width}
    (rest : Matches lin targets start pcMid outcome)
    (after : ∀ (st' : Flat.State width) (calls : Nat),
      Reaches lin (.running (toLin st' pcMid calls))
        (.running (toLin st' pcEnd calls))) :
    Matches lin targets start pcEnd outcome := by
  cases outcome with
  | normal st' =>
    obtain ⟨addr, calls, reach⟩ := rest
    exact ⟨addr, calls, reach.trans (after st' calls)⟩
  | _ => exact rest

/-- A label instruction steps to the next index. -/
theorem reaches_label {lin : LinCode width}
    {pc label : Nat} (st : Flat.State width) (calls : Nat)
    (h : lin.code[pc]? = some (.label label)) :
    Reaches lin (.running (toLin st pc calls)) (.running (toLin st (pc + 1) calls)) :=
  Reaches.single (by simp [Lin.step, toLin, h, Lin.State.next])

/-- A jump steps to the index of its label. -/
theorem reaches_jmp {lin : LinCode width}
    {pc label target : Nat} (st : Flat.State width) (calls : Nat)
    (h : lin.code[pc]? = some (.jmp label)) (found : findLabel lin.code label = some target) :
    Reaches lin (.running (toLin st pc calls)) (.running (toLin st target calls)) :=
  Reaches.single (by simp [Lin.step, toLin, h, Lin.State.jump, found])

/-! ## The simulation of statements -/

/-- When the code of a statement lies at index `pc` of a function's code whose labels are
distinct, the Lin code from `pc` does what the Flat statement's outcome says, for every fuel.

The proof is by induction on the fuel and by cases on the statement. An instruction that is not
control takes one Lin step. A sequence runs its first part and then its second. An `ite` takes
the `jnz` to its then-branch or falls into its else-branch and jumps over the then-branch. A
`block` turns a branch to its own label into falling through, and a `loop` turns a branch to its
own label into a run of the whole loop again, by the induction hypothesis. -/
theorem exec_sim (ctx : Flat.Ctx width) (dataAddr : Nat) (code : List (Instr Nat))
    (distinct : (labelsOf code).Nodup) :
    ∀ (fuel : Nat) (s : Stmt) (targets : List Nat) (next : Nat) (st : Flat.State width)
      (pc calls : Nat),
      At code pc (stmt s targets next).code → st.frame.dataAddr = dataAddr →
      Matches ⟨setting ctx dataAddr, code⟩ targets (toLin st pc calls)
        (pc + (stmt s targets next).code.length) (Flat.exec ctx fuel s st) := by
  intro fuel
  induction fuel with
  | zero => intros; simp [Flat.exec, Matches]
  | succ fuel ih =>
    intro s targets next st pc calls hat addr
    cases s with
    | skip =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      exact ⟨addr, calls, Reaches.refl ..⟩
    | mov dst src =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, calls, Reaches.single ?_⟩
      simp [Lin.step, toLin, hat.head, Lin.State.next]
    | bin dst op lhs rhs =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, calls, Reaches.single ?_⟩
      simp [Lin.step, toLin, hat.head, Lin.State.next]
    | frameAddr dst offset =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, calls, Reaches.single ?_⟩
      simp [Lin.step, toLin, hat.head, Lin.State.next, setting, addr]
    | load dst accessWidth addrOp offset =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      split
      · trivial
      · next value hload =>
        refine ⟨addr, calls, Reaches.single ?_⟩
        simp [Lin.step, toLin, hat.head, hload, Lin.State.next]
    | store accessWidth addrOp offset src =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      split
      · trivial
      · next mem' hstore =>
        refine ⟨addr, calls, Reaches.single ?_⟩
        simp [Lin.step, toLin, hat.head, hstore]
    | call sym args dsts =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      apply matches_finishCall addr
      intro out hout _
      simp [Lin.step, toLin, hat.head, setting, hout]
    | syscall args dst =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      apply matches_finishCall addr
      intro out hout _
      simp [Lin.step, toLin, hat.head, setting, hout]
    | ret vals =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      apply Reaches.single
      simp [Lin.step, toLin, hat.head]
    | tick n =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, calls, Reaches.single ?_⟩
      simp [Lin.step, toLin, hat.head]
    | br depth =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, fun label target hl hp => ⟨calls, Reaches.single ?_⟩⟩
      simp only [hl] at hat
      simp [Lin.step, toLin, hat.head, Lin.State.jump, hp]
    | seq first second =>
      simp only [stmt, Flat.exec] at hat ⊢
      have firstSim := ih first targets next st pc calls hat.left addr
      cases hfirst : Flat.exec ctx fuel first st with
      | normal st' =>
        rw [hfirst] at firstSim
        obtain ⟨addr', calls', reach⟩ := firstSim
        have secondSim := ih second targets (stmt first targets next).next st' _ calls' hat.right
          addr'
        exact Matches.congr_pc (by simp; omega) (Matches.pre reach secondSim)
      | _ => rw [hfirst] at firstSim; exact firstSim
    | ite cond thenBranch elseBranch =>
      simp only [stmt, Flat.exec] at hat ⊢
      generalize hElse : stmt elseBranch targets (next + 2) = elseOut at hat
      generalize hThen : stmt thenBranch targets elseOut.next = thenOut at hat
      -- where each piece of the code lies
      have rest := hat.tail.right
      have atJmp : code[pc + 1 + elseOut.code.length]? = some (.jmp (next + 1)) := rest.head
      have atThen : code[pc + 1 + elseOut.code.length + 1]? = some (.label next) :=
        rest.tail.head
      have atEnd : code[pc + 1 + elseOut.code.length + 1 + 1 + thenOut.code.length]? =
          some (.label (next + 1)) := rest.tail.tail.right.head
      have findThen := findLabel_of_getElem? distinct atThen
      have findEnd := findLabel_of_getElem? distinct atEnd
      apply Matches.congr_pc (pcEnd := pc + 1 + elseOut.code.length + 1 + 1 +
        thenOut.code.length + 1) (by simp; omega)
      split
      · next isZero =>
        -- the `jnz` falls through into the else-branch, which jumps over the then-branch
        have elseSim := ih elseBranch targets (next + 2) st (pc + 1) calls
          (hElse ▸ hat.tail.left) addr
        rw [hElse] at elseSim
        refine Matches.pre (Reaches.single ?_) (Matches.post elseSim fun st' calls' =>
          (reaches_jmp st' calls' atJmp findEnd).trans (reaches_label st' calls' atEnd))
        simp [Lin.step, toLin, hat.head, isZero, Lin.State.next]
      · next nonZero =>
        -- the `jnz` jumps to the label of the then-branch
        have thenSim := ih thenBranch targets elseOut.next st
          (pc + 1 + elseOut.code.length + 1 + 1) calls (hThen ▸ rest.tail.tail.left) addr
        rw [hThen] at thenSim
        refine Matches.pre ((Reaches.single ?_).trans (reaches_label st calls atThen))
          (Matches.post thenSim fun st' calls' => reaches_label st' calls' atEnd)
        simp [Lin.step, toLin, hat.head, Lin.State.jump, findThen]
        exact fun isZero => absurd isZero nonZero
    | block body =>
      simp only [stmt, Flat.exec] at hat ⊢
      have bodySim := ih body (next :: targets) (next + 1) st pc calls hat.left addr
      have atEnd := hat.right.head
      have findEnd := findLabel_of_getElem? distinct atEnd
      apply Matches.congr_pc (pcEnd := pc + (stmt body (next :: targets) (next + 1)).code.length
        + 1) (by simp <;> omega)
      cases hbody : Flat.exec ctx fuel body st with
      | normal st' =>
        rw [hbody] at bodySim
        exact Matches.post bodySim fun st' calls' => reaches_label st' calls' atEnd
      | branch depth st' =>
        rw [hbody] at bodySim
        obtain ⟨addr', reach⟩ := bodySim
        cases depth with
        | zero =>
          -- a branch to the block's own label falls through after the label
          obtain ⟨calls', reach⟩ := reach next _ rfl findEnd
          exact ⟨addr', calls', reach.trans (reaches_label st' calls' atEnd)⟩
        | succ depth =>
          exact ⟨addr', fun label target hl hp => reach label target (by simpa using hl) hp⟩
      | _ => rw [hbody] at bodySim; exact bodySim
    | loop body =>
      have hatLoop := hat
      simp only [stmt, Flat.exec] at hat ⊢
      have atHead := hat.head
      have findHead := findLabel_of_getElem? distinct atHead
      have enter := reaches_label (lin := ⟨setting ctx dataAddr, code⟩) st calls atHead
      have bodySim := ih body (next :: targets) (next + 1) st (pc + 1) calls hat.tail addr
      apply Matches.congr_pc (pcEnd := pc + 1 + (stmt body (next :: targets) (next + 1)).code.length)
        (by simp; omega)
      cases hbody : Flat.exec ctx fuel body st with
      | normal st' =>
        rw [hbody] at bodySim
        exact Matches.pre enter bodySim
      | branch depth st' =>
        rw [hbody] at bodySim
        obtain ⟨addr', reach⟩ := bodySim
        cases depth with
        | zero =>
          -- a branch to the loop's own label runs the whole loop again
          obtain ⟨calls', reach⟩ := reach next pc rfl findHead
          have again := ih (.loop body) targets next st' pc calls' hatLoop addr'
          exact Matches.pre (enter.trans reach) (Matches.congr_pc (by simp [stmt]; omega) again)
        | succ depth =>
          exact ⟨addr', fun label target hl hp => by
            obtain ⟨calls', reach⟩ := reach label target (by simpa using hl) hp
            exact ⟨calls', enter.trans reach⟩⟩
      | _ => rw [hbody] at bodySim; exact Matches.pre enter bodySim

/-! ## The simulation of functions -/

theorem At.self {L : Type} (code : List (Instr L)) : At code 0 code := by
  intro i _
  simp

/-- Setting the locations `start`, `start + 1`, … to a list of words sets each to the word in its
position and keeps the others. -/
theorem setVals_range' (vals : Nat → Word width) (start : Nat) (args : List (Word width)) :
    Lin.setVals vals (List.range' start args.length) args =
      some fun i => if start ≤ i ∧ i < start + args.length then args.getD (i - start) 0
        else vals i := by
  induction args generalizing start vals with
  | nil =>
    simp only [List.length_nil, List.range'_zero, Lin.setVals, Option.some.injEq]
    funext i
    simp only [Nat.add_zero]
    split <;> first | rfl | omega
  | cons arg args ih =>
    simp only [List.length_cons, List.range'_succ, Lin.setVals, ih, Option.some.injEq]
    funext i
    simp only [Lin.setVal]
    by_cases below : i < start
    · simp [show ¬ start + 1 ≤ i by omega, show ¬ start ≤ i by omega, show i ≠ start by omega]
    · by_cases here : i = start
      · subst here; simp; omega
      · have : i - start = (i - (start + 1)) + 1 := by omega
        simp [here, this]
        grind

/-- One call of a Flat function as linearize's theorem sees it: the context of the run, the
address of the function's data block, and what the caller gives. This is data. -/
structure FlatCall (width : Nat) where
  /-- the calls, oracle and system calls of the run -/
  ctx : Flat.Ctx width
  /-- the address of the function's data block, which the stack oracle chose -/
  dataAddr : Nat
  /-- the argument words and the caller's memory and world -/
  inputs : Lin.CallInputs width

/-- Flat's run of `flatFn` on `call` enters the function, with memory `entryMem`: the call has as
many arguments as the function has parameters, and the data block fits. This is proof-only
evidence, the two checks `Flat.Fn.run` makes before it runs the body. -/
structure Entered (call : FlatCall width) (flatFn : Flat.Fn) (entryMem : Memory) : Prop where
  /-- there is one argument word per parameter -/
  arity : call.inputs.args.length = flatFn.params
  /-- the data block is added to the caller's memory, giving `entryMem` -/
  frame : enterFrame call.inputs.mem call.dataAddr flatFn.dataBytes = some entryMem

/-- The entry state of a linearized function is the Lin state of Flat's entry state. -/
theorem entry_eq (call : FlatCall width) (flatFn : Flat.Fn) {entryMem : Memory}
    (entered : Entered call flatFn entryMem) :
    (fn flatFn).entry (setting call.ctx call.dataAddr) call.inputs.args call.inputs.mem
        call.inputs.world =
      some (toLin { frame := Flat.Frame.entry call.inputs.args call.dataAddr, mem := entryMem,
                    world := call.inputs.world, cost := 0 } 0 0) := by
  obtain ⟨ctx, dataAddr, ⟨args, mem, world⟩⟩ := call
  obtain ⟨arity, entered⟩ := entered
  dsimp only at arity entered ⊢
  have ranged := setVals_range' (fun _ => 0) 0 args
  simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at ranged
  simp only [Lin.Fn.entry, fn, setting, entered, Option.bind_some, List.range_eq_range',
    ← arity, ranged, Option.map_some,
    toLin, Flat.Frame.entry, Option.some.injEq, Lin.State.mk.injEq, and_true, true_and]
  funext i
  split
  · rfl
  · grind

/-- Linearize is correct: when a Flat function, called on `call` with its context, data block,
arguments, memory and world, returns `out` within some fuel, the Lin function that linearize gives
for it, run with the same calls, oracle, system calls and data block, returns the same result
words, memory, events and cost. It is proved by `correct`, so it is not an open claim. -/
def Correctness : Prop :=
  ∀ (width : Nat) (call : FlatCall width) (flatFn : Flat.Fn) (fuel : Nat)
    (out : Flat.Returned width),
    flatFn.run call.ctx fuel call.dataAddr call.inputs.world call.inputs.args call.inputs.mem =
      .returned out →
    (fn flatFn).Runs (setting call.ctx call.dataAddr) call.inputs.args call.inputs.mem
      call.inputs.world out

/-- Linearize is correct. The body's code lies at index 0 of the function's code, whose labels
are distinct by `stmt_labels`, so `exec_sim` gives a Lin run to the return, or to the end of the
body's code when the body falls through, where the final `ret []` returns no words. -/
theorem correct : Correctness := by
  intro width call flatFn fuel out ran
  obtain ⟨ctx, dataAddr, ⟨args, mem, world⟩⟩ := call
  dsimp only at ran ⊢
  simp only [Flat.Fn.run] at ran
  split at ran
  · contradiction
  · next arity =>
    have arity : args.length = flatFn.params := by simpa using arity
    split at ran
    · contradiction
    rename_i entryMem entered
    have distinct : (labelsOf (fn flatFn).code).Nodup := by
      simpa [fn, labelOf?] using (stmt_labels flatFn.body [] 0).2.1
    have bodyAt : At (fn flatFn).code 0 (stmt flatFn.body [] 0).code :=
      (At.self (fn flatFn).code).left
    have sim := exec_sim ctx dataAddr (fn flatFn).code distinct fuel flatFn.body [] 0
      { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 } 0 0 bodyAt
      rfl
    have entry := entry_eq ⟨ctx, dataAddr, ⟨args, mem, world⟩⟩ flatFn ⟨arity, entered⟩
    split at ran
    · next vals st' outcome =>
      rw [outcome] at sim
      split at ran
      · next count =>
        cases ran
        obtain ⟨steps, reach⟩ := sim
        exact ⟨⟨steps, by rw [Lin.Fn.run, entry, Option.bind_some, reach]; rfl⟩,
          by simpa [fn] using count⟩
      · contradiction
    · next st' outcome =>
      rw [outcome] at sim
      split at ran
      · next noResults =>
        cases ran
        obtain ⟨_, calls, reach⟩ := sim
        have atRet : (fn flatFn).code[(stmt flatFn.body [] 0).code.length]? = some (.ret []) := by
          simp [fn]
        obtain ⟨steps, reach⟩ := reach.trans (Reaches.single (finish := .returned
          { outcome := { results := [], mem := st'.mem, world := st'.world }, cost := st'.cost })
          (by simp [Lin.step, toLin, atRet, Lin.Operand.evalList]))
        exact ⟨⟨steps, by rw [Lin.Fn.run, entry, Option.bind_some, reach]; rfl⟩,
          by simp [fn, noResults]⟩
      · contradiction
    all_goals contradiction

/-- Every function of a Flat module has a function of the linearized module, with the same symbol,
that returns what it returns. -/
theorem module_correct (flatModule : Flat.Module) (flatFn : Flat.Fn)
    (member : flatFn ∈ flatModule.fns) :
    ∃ linFn ∈ (linearize flatModule).fns, linFn.name = flatFn.name ∧
      ∀ (width : Nat) (call : FlatCall width) (fuel : Nat) (out : Flat.Returned width),
        flatFn.run call.ctx fuel call.dataAddr call.inputs.world call.inputs.args
            call.inputs.mem = .returned out →
        linFn.Runs (setting call.ctx call.dataAddr) call.inputs.args call.inputs.mem
          call.inputs.world out :=
  ⟨fn flatFn, List.mem_map_of_mem member, rfl,
    fun width call fuel out => correct width call flatFn fuel out⟩

end Millipede.Linearize
