module

public import Millipede.Compile.Linearize
public import Millipede.Compile.LinSem

/-!
# Correctness of linearize

`Linearize.correct` proves `Linearize.Correctness`: when a Flat function returns, its linearized
code returns the same result words, memory, events and cost under the Lin semantics, with the
Flat context's calls, oracle and system calls and the same data block.

The proof is a forward simulation in which a Flat state corresponds to the Lin state with the same
slots, memory, world and cost. `FlatToLinSim.exec` shows, by induction on the fuel, that the Lin
code of a statement reaches the state that corresponds to the statement's outcome: the end of its
code when it falls through, the label of the enclosing `block` or `loop` when it branches, and the
return when it returns. A jump finds its label because `stmt_labels` shows that the labels are
distinct, so `findLabel_of_getElem?` finds each where it was placed.
-/

namespace Millipede.Linearize

open Millipede.Flat (Stmt)
open Millipede.Lin (Instr Config findLabel runSteps)

/-! ## Labels -/

/-- The label an instruction places, if it is a label. -/
private def labelOf? {L : Type} : Instr L → Option Nat
  | .label l => some l
  | _ => none

/-- The labels placed in a piece of code, in order. -/
private def labelsOf {L : Type} (code : List (Instr L)) : List Nat :=
  code.filterMap labelOf?

@[simp]
private theorem labelsOf_nil {L : Type} : labelsOf ([] : List (Instr L)) = [] :=
  rfl

@[simp]
private theorem labelsOf_append {L : Type} (first second : List (Instr L)) :
    labelsOf (first ++ second) = labelsOf first ++ labelsOf second :=
  List.filterMap_append

@[simp]
private theorem labelsOf_cons {L : Type} (instr : Instr L) (code : List (Instr L)) :
    labelsOf (instr :: code) = (labelOf? instr).toList ++ labelsOf code := by
  cases h : labelOf? instr <;> simp [labelsOf, h]

/-- A label placed at some index of the code is among the code's labels. -/
private theorem mem_labelsOf {L : Type} {code : List (Instr L)} {pc l : Nat}
    (h : code[pc]? = some (.label l)) : l ∈ labelsOf code :=
  List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? h, rfl⟩

private theorem findLabel_cons_ne {L : Type} {instr : Instr L} {code : List (Instr L)} {l : Nat}
    (ne : labelOf? instr ≠ some l) :
    findLabel (instr :: code) l = (findLabel code l).map (· + 1) := by
  cases instr with
  | label l' =>
    simp only [labelOf?, ne_eq, Option.some.injEq] at ne
    simp [findLabel, ne]
  | _ => rfl

/-- In code whose labels are distinct, `findLabel` finds a label at the index where it is
placed. -/
private theorem findLabel_of_getElem? {L : Type} {code : List (Instr L)} {pc l : Nat}
    (distinct : (labelsOf code).Nodup) (h : code[pc]? = some (.label l)) :
    findLabel code l = some pc := by
  match code, pc, distinct, h with
  | [], _, _, h => simp at h
  | instr :: _, 0, _, h =>
    cases h
    simp [findLabel]
  | instr :: code, pc + 1, distinct,
    h =>
    rw [labelsOf_cons, List.nodup_append] at distinct
    have ne : labelOf? instr ≠ some l := fun eq =>
      distinct.2.2 l (by simp [eq]) l (mem_labelsOf h) rfl
    rw [findLabel_cons_ne ne, findLabel_of_getElem? distinct.2.1 h]
    rfl

/-- Every label placed in `code` is distinct and satisfies `pred`. -/
private def LabelsIn {L : Type} (code : List (Instr L)) (pred : Nat → Prop) : Prop :=
  (labelsOf code).Nodup ∧ ∀ l ∈ labelsOf code, pred l

private theorem LabelsIn.of_none {L : Type} {instr : Instr L} {code : List (Instr L)}
    {pred : Nat → Prop} (h : labelOf? instr = none) (rest : LabelsIn code pred) :
    LabelsIn (instr :: code) pred := by simpa [LabelsIn, h] using rest

private theorem LabelsIn.label {L : Type} (l : Nat) :
    LabelsIn ([.label l] : List (Instr L)) (· = l) := by simp [LabelsIn, labelOf?]

private theorem LabelsIn.append {L : Type} {first second : List (Instr L)} {P Q : Nat → Prop}
    (hf : LabelsIn first P) (hs : LabelsIn second Q) (disj : ∀ l, P l → ¬Q l) :
    LabelsIn (first ++ second) (fun l => P l ∨ Q l) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [labelsOf_append, List.nodup_append]
    refine ⟨hf.1, hs.1, fun x hx y hy eq => ?_⟩
    subst eq
    exact disj x (hf.2 x hx) (hs.2 x hy)
  · rw [labelsOf_append] at hl
    rcases List.mem_append.mp hl with hl | hl
    · exact Or.inl (hf.2 l hl)
    · exact Or.inr (hs.2 l hl)

private theorem LabelsIn.mono {L : Type} {code : List (Instr L)} {P Q : Nat → Prop}
    (h : LabelsIn code P) (imp : ∀ l, P l → Q l) : LabelsIn code Q :=
  ⟨h.1, fun l hl => imp l (h.2 l hl)⟩

/-- Label freshness for a linearized piece of code starting at label `next`. -/
private def LabelsFresh (out : Out) (next : Nat) : Prop :=
  next ≤ out.next ∧ LabelsIn out.code (fun l => next ≤ l ∧ l < out.next)

private theorem labelsFresh_ite {cond : Flat.Operand} (next : Nat) {eOut tOut : Out}
    (he : LabelsFresh eOut (next + 2)) (ht : LabelsFresh tOut eOut.next) :
    LabelsFresh
      {
        code :=
          .jnz (operand cond) next ::
            (eOut.code ++ .jmp (next + 1) :: .label next :: (tOut.code ++ [.label (next + 1)])),
        next := tOut.next }
      next := by
  have heLe := he.1
  have htLe := ht.1
  have tPart := ht.2.append (LabelsIn.label (next + 1)) fun l hl h => by omega
  have rhsPart :=
    LabelsIn.of_none (instr := .jmp (next + 1)) rfl
      ((LabelsIn.label next).append tPart fun l h1 h2 => by omega)
  exact
    ⟨by
      dsimp only
      omega,
      LabelsIn.of_none rfl
        ((he.2.append rhsPart fun l h1 h2 => by omega).mono fun l hl => by
          dsimp only
          omega)⟩

private theorem stmt_labels (s : Stmt) (targets : List Nat) (next : Nat) :
    LabelsFresh (stmt s targets next) next := by
  induction s generalizing targets next with
  | br depth =>
    simp only [stmt]
    split
    · exact ⟨Nat.le_refl _, by simp [LabelsIn, labelOf?]⟩
    · exact ⟨Nat.le_succ next, by simp [LabelsIn, labelOf?]⟩
  | seq first second ihFirst ihSecond =>
    have hf := ihFirst targets next
    have hs := ihSecond targets (stmt first targets next).next
    have hfLe := hf.1
    have hsLe := hs.1
    exact
      ⟨Nat.le_trans hfLe hsLe,
        (hf.2.append hs.2 fun l h1 h2 => by omega).mono fun l hl => by
          dsimp only [stmt]
          omega⟩
  | ite cond thenBranch elseBranch ihThen ihElse =>
    simpa only [stmt, List.append_assoc, List.cons_append, List.nil_append] using
      labelsFresh_ite (cond := cond) next (ihElse targets (next + 2))
        (ihThen targets (stmt elseBranch targets (next + 2)).next)
  | block body ih =>
    have hb := ih (next :: targets) (next + 1)
    have hbLe := hb.1
    exact
      ⟨Nat.le_trans (Nat.le_succ next) hbLe,
        (hb.2.append (LabelsIn.label next) fun l h1 h2 => by omega).mono fun l hl => by
          dsimp only [stmt]
          omega⟩
  | loop body ih =>
    have hb := ih (next :: targets) (next + 1)
    have hbLe := hb.1
    exact
      ⟨Nat.le_trans (Nat.le_succ next) hbLe,
        ((LabelsIn.label next).append hb.2 fun l h1 h2 => by omega).mono fun l hl => by
          dsimp only [stmt]
          omega⟩
  | _ => exact ⟨Nat.le_refl _, by simp [stmt, LabelsIn, labelOf?]⟩

/-! ## Code in place -/

/-- The piece of code `piece` lies in `code` from index `pc` on. -/
public def At {L : Type} (code : List (Instr L)) (pc : Nat) (piece : List (Instr L)) : Prop :=
  ∀ i, i < piece.length → code[pc + i]? = piece[i]?

public theorem At.left {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code pc first := fun i hi => by
  have hlt : i < (first ++ second).length := by
    simp
    omega
  rw [h i hlt, List.getElem?_append_left hi]

public theorem At.right {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code (pc + first.length) second := fun i hi => by
  have hlt : first.length + i < (first ++ second).length := by
    simp
    omega
  simpa [Nat.add_assoc, List.getElem?_append_right] using h (first.length + i) hlt

public theorem At.head {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : code[pc]? = some instr := by simpa using h 0 (by simp)

public theorem At.tail {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : At code (pc + 1) piece := fun i hi => by
  have hlt : i + 1 < (instr :: piece).length := by
    simp
    omega
  simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) hlt

/-! ## The simulation -/

-- the width of a word in bits
variable {width : Nat}

/-- The Lin setting of a Flat run in context `ctx` with its data block at `dataAddr`: no location
is destroyed by a call, and junk words are zero, as Flat's slots start. -/
@[expose]
public def setting (ctx : Flat.Ctx width) (dataAddr : Nat) : Lin.Setting Nat width :=
  { oracle := ctx.oracle, syscalls := ctx.syscalls, calls := ctx.env, dataAddr,
    clobbered := fun _ => false, junk := fun _ _ => 0 }

/-- The Lin state that corresponds to a Flat state at index `pc`, after `calls` calls. -/
public def toLin (st : Flat.State width) (pc calls : Nat) : Lin.State Nat width :=
  { pc, vals := st.frame.slots, mem := st.mem, world := st.world, cost := st.cost, calls }

/-- The Lin code a simulation runs and its setting, which is data fixed for one function. -/
public structure LinCode (width : Nat) where
  /-- the setting of the Lin run -/
  setting : Lin.Setting Nat width
  /-- the linearized function's code -/
  code : List (Instr Nat)

/-- Lin code runs from one configuration to another in some number of steps. -/
public def Reaches (lin : LinCode width) (start finish : Config Nat width) : Prop :=
  ∃ steps : Nat, runSteps lin.setting lin.code steps start = some finish

public theorem Reaches.trans {lin : LinCode width} {start middle finish : Config Nat width}
    (first : Reaches lin start middle) (second : Reaches lin middle finish) :
    Reaches lin start finish := by
  obtain ⟨n, hn⟩ := first
  obtain ⟨m, hm⟩ := second
  refine ⟨n + m, ?_⟩
  rw [Lin.runSteps_add, hn]
  exact hm

public theorem Reaches.single {lin : LinCode width} {state : Lin.State Nat width}
    {finish : Config Nat width} (h : Lin.step lin.setting lin.code state = some finish) :
    Reaches lin (.running state) finish :=
  ⟨1, by simp [runSteps, h]⟩

/-- What the Lin code from `start` does when the Flat statement whose code ends at `pcEnd` has
the outcome `outcome`: it reaches the corresponding state at `pcEnd`, at the label of the branch's
target, or at the return, with the data block in place. A stuck or unfuelled run claims nothing. -/
private def Matches (lin : LinCode width) (targets : List Nat) (start : Lin.State Nat width)
    (pcEnd : Nat) : Flat.Outcome width → Prop
  | .normal st' =>
    st'.frame.dataAddr = lin.setting.dataAddr ∧
      ∃ calls, Reaches lin (.running start) (.running (toLin st' pcEnd calls))
  | .branch depth st' =>
    st'.frame.dataAddr = lin.setting.dataAddr ∧
      ∀ label pc,
        targets[depth]? = some label →
          findLabel lin.code label = some pc →
          ∃ calls, Reaches lin (.running start) (.running (toLin st' pc calls))
  | .ret vals st' =>
    Reaches lin (.running start)
      (.returned
        { outcome := { results := vals, mem := st'.mem, world := st'.world }, cost := st'.cost })
  | .stuck => True
  | .outOfFuel => True

/-- A run that first reaches `middle` and then matches `outcome` matches `outcome`. -/
private theorem Matches.pre {lin : LinCode width} {targets : List Nat}
    {start middle : Lin.State Nat width} {pcEnd : Nat}
    (first : Reaches lin (.running start) (.running middle)) :
    ∀ {outcome : Flat.Outcome width},
      Matches lin targets middle pcEnd outcome → Matches lin targets start pcEnd outcome := by
  intro outcome rest
  cases outcome with
  | normal _ => exact ⟨rest.1, rest.2.imp fun _ => first.trans⟩
  | branch _ _ => exact ⟨rest.1, fun l pc hl hp => (rest.2 l pc hl hp).imp fun _ => first.trans⟩
  | ret _ _ => exact first.trans rest
  | _ => trivial

/-- The end index of a matched outcome can be restated by an equal one. -/
private theorem Matches.congr_pc {lin : LinCode width} {targets : List Nat}
    {start : Lin.State Nat width} {pcEnd pcEnd' : Nat} (same : pcEnd = pcEnd') :
    ∀ {outcome : Flat.Outcome width},
      Matches lin targets start pcEnd outcome → Matches lin targets start pcEnd' outcome := by
  intro outcome h
  rw [← same]
  exact h

/-- When the code from `pcMid` reaches `pcEnd` without changing the state, an outcome that
falls through at `pcMid` falls through at `pcEnd`, and every other outcome is unchanged. -/
private theorem Matches.post {lin : LinCode width} {targets : List Nat}
    {start : Lin.State Nat width} {pcMid pcEnd : Nat}
    (after :
      ∀ (st' : Flat.State width) (calls : Nat),
        Reaches lin (.running (toLin st' pcMid calls)) (.running (toLin st' pcEnd calls))) :
    ∀ {outcome : Flat.Outcome width},
      Matches lin targets start pcMid outcome → Matches lin targets start pcEnd outcome := by
  intro outcome rest
  cases outcome with
  | normal st' => exact ⟨rest.1, rest.2.imp fun calls reach => reach.trans (after st' calls)⟩
  | _ => exact rest

/-- A label instruction steps to the next index. -/
private theorem reaches_label {lin : LinCode width} {pc label : Nat} (st : Flat.State width)
    (calls : Nat) (h : lin.code[pc]? = some (.label label)) :
    Reaches lin (.running (toLin st pc calls)) (.running (toLin st (pc + 1) calls)) :=
  Reaches.single (by simp [Lin.step, toLin, h, Lin.State.next])

/-! ## Instructions that are not control -/

@[simp]
private theorem eval_operand (frame : Flat.Frame width) (op : Flat.Operand) :
    Lin.Operand.eval frame.slots (operand op) = op.eval frame := by cases op <;> rfl

@[simp]
private theorem evalList_operand (frame : Flat.Frame width) (ops : List Flat.Operand) :
    Lin.Operand.evalList frame.slots (ops.map operand) = ops.map (·.eval frame) := by
  simp [Lin.Operand.evalList, Function.comp_def]

@[simp]
private theorem setVal_slots (frame : Flat.Frame width) (dst : Nat) (value : Word width) :
    Lin.setVal frame.slots dst value = (frame.set dst value).slots :=
  rfl

/-- Setting slots to the results of a call, when there are as many results as slots, is what
Flat's `Frame.setAll` does. -/
private theorem setVals_eq_setAll (frame : Flat.Frame width) (dsts : List Nat)
    (results : List (Word width)) (same : results.length = dsts.length) :
    Lin.setVals frame.slots dsts results = some (frame.setAll dsts results).slots := by
  match dsts, results, same with
  | .cons _ _, .nil, same | .nil, .cons _ _, same => simp at same
  | .nil, .nil, _ => rfl
  | .cons d dsts, .cons r results,
    same =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at same
    simp only [Lin.setVals, Flat.Frame.setAll, setVal_slots]
    exact setVals_eq_setAll (frame.set d r) dsts results same

@[simp]
private theorem setAll_dataAddr (frame : Flat.Frame width) (dsts : List Nat)
    (results : List (Word width)) : (frame.setAll dsts results).dataAddr = frame.dataAddr := by
  induction dsts generalizing frame results with
  | nil => cases results <;> rfl
  | cons d dsts ih =>
    cases results with
    | nil => rfl
    | cons r results => simp [Flat.Frame.setAll, ih, Flat.Frame.set]

/-! ## The `FlatToLinSim` step combinator -/

/-- Context, code position, and machine state for simulating one Flat statement by its linearized
Lin code. This is a mix of data and proof-only evidence. -/
private structure FlatToLinSim (width : Nat) where
  /-- the Flat evaluation context -/
  ctx : Flat.Ctx width
  /-- the frame data-block address -/
  dataAddr : Nat
  /-- the whole linearized function code -/
  code : List (Instr Nat)
  /-- labels in the linearized function code are distinct -/
  distinct : (labelsOf code).Nodup
  /-- the enclosing `block` and `loop` branch target labels, innermost first -/
  targets : List Nat
  /-- the next fresh label number -/
  next : Nat
  /-- the Flat state before the statement -/
  st : Flat.State width
  /-- the starting program counter in `code` -/
  pc : Nat
  /-- the call counter in the Lin state -/
  calls : Nat

/-- The `LinCode` fixed by a simulation context. -/
private abbrev FlatToLinSim.lin (sim : FlatToLinSim width) : LinCode width :=
  ⟨setting sim.ctx sim.dataAddr, sim.code⟩

/-- The Lin state corresponding to `sim`'s current Flat state and position. -/
private abbrev FlatToLinSim.linState (sim : FlatToLinSim width) : Lin.State Nat width :=
  toLin sim.st sim.pc sim.calls

/-- A statement `s` simulates cleanly at `sim` for `fuel` steps whenever its linearized code lies
at `sim.pc` and the frame data-block address matches `sim.dataAddr`. -/
private def FlatToLinSim.Step (sim : FlatToLinSim width) (s : Stmt) (fuel : Nat) : Prop :=
  At sim.code sim.pc (stmt s sim.targets sim.next).code →
    sim.st.frame.dataAddr = sim.dataAddr →
    Matches sim.lin sim.targets sim.linState (sim.pc + (stmt s sim.targets sim.next).code.length)
      (Flat.exec sim.ctx fuel s sim.st)

/-- The Lin code of a call or system call matches Flat's `finishCall`. -/
private theorem FlatToLinSim.matches_finishCall {sim : FlatToLinSim width} {dsts : List Nat}
    {result : Option (CallOutcome width)} (addr : sim.st.frame.dataAddr = sim.dataAddr)
    (stepEq :
      ∀ out : CallOutcome width,
        result = some out →
          out.results.length = dsts.length →
          Lin.step sim.lin.setting sim.code sim.linState =
            (Lin.setVals sim.st.frame.slots dsts out.results).map fun vals =>
              .running
                { pc := sim.pc + 1, vals, mem := out.mem, world := out.world, cost := sim.st.cost,
                  calls := sim.calls + 1 }) :
    Matches sim.lin sim.targets sim.linState (sim.pc + 1) (Flat.finishCall sim.st dsts result) := by
  cases result with
  | none => trivial
  | some out =>
    simp only [Flat.finishCall]
    split
    · next same =>
        refine ⟨by simp [setting, addr], sim.calls + 1, Reaches.single ?_⟩
        rw [stepEq out rfl same, setVals_eq_setAll _ _ _ same]
        rfl
    · trivial

/-- Sequential composition combinator for `FlatToLinSim.Step`. -/
private theorem FlatToLinSim.step_seq {sim : FlatToLinSim width} {first second : Stmt} {fuel : Nat}
    (firstStep : sim.Step first fuel)
    (secondStep :
      ∀ st' calls',
        ({ sim with
              next := (stmt first sim.targets sim.next).next, st := st',
              pc := sim.pc + (stmt first sim.targets sim.next).code.length, calls := calls' }).Step
          second fuel) :
    sim.Step (.seq first second) (fuel + 1) := by
  intro hat addr
  have firstSim := firstStep hat.left addr
  simp only [stmt, Flat.exec]
  generalize Flat.exec sim.ctx fuel first sim.st = outcome at firstSim ⊢
  cases outcome with
  | normal st' =>
    obtain ⟨addr', calls', reach⟩ := firstSim
    have endEq :
      sim.pc + (stmt first sim.targets sim.next).code.length +
          (stmt second sim.targets (stmt first sim.targets sim.next).next).code.length =
        sim.pc +
          ((stmt first sim.targets sim.next).code ++
              (stmt second sim.targets (stmt first sim.targets sim.next).next).code).length := by
      simp
      omega
    exact Matches.congr_pc endEq (Matches.pre reach (secondStep st' calls' hat.right addr'))
  | _ => exact firstSim

/-- Conditional combinator for `FlatToLinSim.Step`. -/
private theorem FlatToLinSim.step_ite {sim : FlatToLinSim width} {cond : Flat.Operand}
    {thenBranch elseBranch : Stmt} {fuel : Nat}
    (elseStep :
      ({ sim with
            next := sim.next + 2, pc := sim.pc + 1 }).Step
        elseBranch fuel)
    (thenStep :
      ({ sim with
            next := (stmt elseBranch sim.targets (sim.next + 2)).next,
            pc := sim.pc + 1 + (stmt elseBranch sim.targets (sim.next + 2)).code.length + 2 }).Step
        thenBranch fuel) :
    sim.Step (.ite cond thenBranch elseBranch) (fuel + 1) := by
  intro hat addr
  simp only [stmt, Flat.exec] at hat ⊢
  have elseSim := elseStep hat.tail.left addr
  have thenSim := thenStep hat.tail.right.tail.tail.left addr
  generalize hElse : stmt elseBranch sim.targets (sim.next + 2) = elseOut at hat elseSim thenSim
  generalize hThen : stmt thenBranch sim.targets elseOut.next = thenOut at hat thenSim
  have rest := hat.tail.right
  have atJmp := rest.head
  have atThen := rest.tail.head
  have atEnd := rest.tail.tail.right.head
  have endEq :
    sim.pc + 1 + elseOut.code.length + 1 + 1 + thenOut.code.length + 1 =
      sim.pc +
        (.jnz (operand cond) sim.next ::
            (elseOut.code ++
              .jmp (sim.next + 1) ::
                .label sim.next :: (thenOut.code ++ [.label (sim.next + 1)]))).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  split
  · next
      isZero =>
      refine Matches.pre (Reaches.single ?_) (Matches.post (fun st' calls' => ?_) elseSim)
      · simp [Lin.step, toLin, hat.head, isZero, Lin.State.next]
      · refine (Reaches.single ?_).trans (reaches_label st' calls' atEnd)
        simp [Lin.step, toLin, atJmp, Lin.State.jump, findLabel_of_getElem? sim.distinct atEnd]
  · next
      nonZero =>
      refine
        Matches.pre ((Reaches.single ?_).trans (reaches_label sim.st sim.calls atThen))
          (Matches.post (fun st' calls' => reaches_label st' calls' atEnd) thenSim)
      simp [Lin.step, toLin, hat.head, Lin.State.jump, findLabel_of_getElem? sim.distinct atThen]
      exact fun h => absurd h nonZero

/-- Block combinator for `FlatToLinSim.Step`. -/
private theorem FlatToLinSim.step_block {sim : FlatToLinSim width} {body : Stmt} {fuel : Nat}
    (bodyStep :
      ({ sim with
            targets := sim.next :: sim.targets, next := sim.next + 1 }).Step
        body fuel) :
    sim.Step (.block body) (fuel + 1) := by
  intro hat addr
  have bodySim := bodyStep hat.left addr
  simp only [stmt, Flat.exec] at hat ⊢
  have atEnd := hat.right.head
  have endEq :
    sim.pc + (stmt body (sim.next :: sim.targets) (sim.next + 1)).code.length + 1 =
      sim.pc +
        ((stmt body (sim.next :: sim.targets) (sim.next + 1)).code ++
            [Instr.label sim.next]).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  generalize Flat.exec sim.ctx fuel body sim.st = outcome at bodySim ⊢
  cases outcome with
  | normal _ => exact Matches.post (fun st' calls' => reaches_label st' calls' atEnd) bodySim
  | branch depth st' =>
    obtain ⟨addr', reach⟩ := bodySim
    cases depth with
    | zero =>
      exact
        ⟨addr',
          (reach sim.next _ rfl (findLabel_of_getElem? sim.distinct atEnd)).imp fun _ r =>
            r.trans (reaches_label st' _ atEnd)⟩
    | succ _ => exact ⟨addr', fun label target hl hp => reach label target (by simpa using hl) hp⟩
  | _ => exact bodySim

/-- Loop combinator for `FlatToLinSim.Step`. -/
private theorem FlatToLinSim.step_loop {sim : FlatToLinSim width} {body : Stmt} {fuel : Nat}
    (bodyStep :
      ({ sim with
            targets := sim.next :: sim.targets, next := sim.next + 1, pc := sim.pc + 1 }).Step
        body fuel)
    (contStep :
      ∀ st' calls',
        ({ sim with
              st := st', calls := calls' }).Step
          (.loop body) fuel) :
    sim.Step (.loop body) (fuel + 1) := by
  intro hat addr
  have bodySim := bodyStep hat.tail addr
  have hatLoop := hat
  simp only [stmt, Flat.exec] at hat ⊢
  have atHead := hat.head
  have enter := reaches_label (lin := sim.lin) sim.st sim.calls atHead
  have endEq :
    sim.pc + 1 + (stmt body (sim.next :: sim.targets) (sim.next + 1)).code.length =
      sim.pc +
        (.label sim.next :: (stmt body (sim.next :: sim.targets) (sim.next + 1)).code).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  generalize Flat.exec sim.ctx fuel body sim.st = outcome at bodySim ⊢
  cases outcome with
  | branch depth st' =>
    obtain ⟨addr', reach⟩ := bodySim
    cases depth with
    | zero =>
      obtain ⟨calls', reach⟩ :=
        reach sim.next sim.pc rfl (findLabel_of_getElem? sim.distinct atHead)
      have loopEq :
        sim.pc + (stmt (.loop body) sim.targets sim.next).code.length =
          sim.pc + 1 + (stmt body (sim.next :: sim.targets) (sim.next + 1)).code.length := by
        simp [stmt]
        omega
      exact
        Matches.pre (enter.trans reach)
          (Matches.congr_pc loopEq (contStep st' calls' hatLoop addr'))
    | succ _ =>
      exact
        ⟨addr', fun label target hl hp =>
          (reach label target (by simpa using hl) hp).imp fun _ => enter.trans⟩
  | _ => exact Matches.pre enter bodySim

/-- Every non-control Flat statement simulates in one Lin step, or zero steps for `skip`. -/
private theorem FlatToLinSim.step_simple {sim : FlatToLinSim width} {s : Stmt} {fuel : Nat}
    (hat : At sim.code sim.pc (stmt s sim.targets sim.next).code)
    (addr : sim.st.frame.dataAddr = sim.dataAddr)
    (isSimple :
      (match s with
        | .br _ | .seq .. | .ite .. | .block _ | .loop _ => false
        | _ => true) =
        true) :
    Matches sim.lin sim.targets sim.linState (sim.pc + (stmt s sim.targets sim.next).code.length)
      (Flat.exec sim.ctx (fuel + 1) s sim.st) := by
  cases s with
  | br _
  | seq _ _
  | ite _ _ _
  | block _
  | loop _ => cases isSimple
  | skip =>
    simpa [stmt, Flat.exec, Flat.execSimple, Matches, setting] using ⟨addr, sim.calls, 0, rfl⟩
  | ret vals =>
    simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
    exact Reaches.single (by simp [Lin.step, toLin, hat.head])
  | call sym args dsts
    cCall =>
    simp only [stmt, Flat.exec, Flat.execSimple, List.length_singleton] at hat ⊢
    exact
      sim.matches_finishCall addr fun out hout _ => by
        simp [Lin.step, toLin, hat.head, setting, hout]
  | syscall args
    dst =>
    simp only [stmt, Flat.exec, Flat.execSimple, List.length_singleton] at hat ⊢
    exact
      sim.matches_finishCall addr fun out hout _ => by
        simp [Lin.step, toLin, hat.head, setting, hout]
  | load d w a o
  | store w a o
    src =>
    simp only [stmt, Flat.exec, Flat.execSimple, List.length_singleton] at hat ⊢
    split
    · trivial
    · exact
        ⟨addr, sim.calls, Reaches.single (by simp [Lin.step, toLin, hat.head, Lin.State.next, *])⟩
  | frameAddr d
    o =>
    simp only [stmt, Flat.exec, Flat.execSimple, List.length_singleton] at hat ⊢
    exact
      ⟨addr, sim.calls,
        Reaches.single (by simp [Lin.step, toLin, hat.head, Lin.State.next, setting, addr])⟩
  | mov d src
  | bin d op l r
  | tick n =>
    simp only [stmt, Flat.exec, Flat.execSimple, List.length_singleton] at hat ⊢
    exact ⟨addr, sim.calls, Reaches.single (by simp [Lin.step, toLin, hat.head, Lin.State.next, *])⟩

/-- When the code of a statement lies at `sim.pc` of a function's code whose labels are distinct,
the Lin code from `sim.pc` matches the Flat statement's outcome for every fuel.

The proof proceeds by induction on the fuel and delegates each control-flow constructor to its
`FlatToLinSim` step combinator. -/
private theorem FlatToLinSim.exec (fuel : Nat) (s : Stmt) (sim : FlatToLinSim width) :
    sim.Step s fuel := by
  induction fuel generalizing s sim with
  | zero =>
    intro _ _
    simp [Flat.exec, Matches]
  | succ fuel ih =>
    cases s with
    | br depth =>
      intro hat addr
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, fun label target hl hp => ⟨sim.calls, Reaches.single ?_⟩⟩
      simp only [hl] at hat
      simp [Lin.step, toLin, hat.head, Lin.State.jump, hp]
    | seq first second => exact sim.step_seq (ih first _) fun _ _ => ih second _
    | ite cond thenBranch elseBranch => exact sim.step_ite (ih elseBranch _) (ih thenBranch _)
    | block body => exact sim.step_block (ih body _)
    | loop body => exact sim.step_loop (ih body _) fun _ _ => ih (.loop body) _
    | _ =>
      intro hat addr
      exact sim.step_simple hat addr rfl

/-! ## The simulation of functions -/

/-- Setting the locations `start`, `start + 1`, … to a list of words sets each to the word in its
position and keeps the others. -/
private theorem setVals_range' (vals : Nat → Word width) (start : Nat) (args : List (Word width)) :
    Lin.setVals vals (List.range' start args.length) args =
      some fun i =>
        if start ≤ i ∧ i < start + args.length then args.getD (i - start) 0 else vals i := by
  induction args generalizing start vals with
  | nil =>
    simp only [List.length_nil, List.range'_zero, Lin.setVals, Option.some.injEq]
    funext i
    split
    · omega
    · rfl
  | cons arg args
    ih =>
    simp only [List.length_cons, List.range'_succ, Lin.setVals, ih, Option.some.injEq]
    funext i
    simp only [Lin.setVal]
    by_cases eq : i = start
    · subst eq
      simp [show ¬(i + 1 ≤ i ∧ i < i + 1 + args.length) by omega,
        show i ≤ i ∧ i < i + (args.length + 1) by omega]
    · by_cases hi : start + 1 ≤ i ∧ i < start + 1 + args.length
      · have hi' : start ≤ i ∧ i < start + (args.length + 1) := by omega
        rw [ite_eq_left hi, ite_eq_left hi', show i - start = (i - (start + 1)) + 1 by omega]
        simp
      · have hi' : ¬(start ≤ i ∧ i < start + (args.length + 1)) := by omega
        rw [ite_eq_right hi, ite_eq_right hi', ite_eq_right eq]

/-- One call of a Flat function as linearize's theorem sees it: the context of the run, the
address of the function's data block, and what the caller gives. This is data. -/
public structure FlatCall (width : Nat) where
  /-- the calls, oracle and system calls of the run -/
  ctx : Flat.Ctx width
  /-- the address of the function's data block, which the stack oracle chose -/
  dataAddr : Nat
  /-- the argument words and the caller's memory and world -/
  inputs : Lin.CallInputs width

/-- Linearize is correct: when a Flat function called on `call` returns `out` within some fuel,
the Lin function that linearize gives for it, run in the same context with the same data block,
returns the same result words, memory, events and cost. It is proved by `correct`. -/
@[expose]
public def Correctness : Prop :=
  ∀ (width : Nat) (call : FlatCall width) (flatFn : Flat.Fn) (fuel : Nat)
    (out : Flat.Returned width),
    flatFn.run call.ctx fuel call.dataAddr call.inputs.world call.inputs.args call.inputs.mem =
        .returned out →
      (fn flatFn).Runs (setting call.ctx call.dataAddr) call.inputs.args call.inputs.mem
        call.inputs.world out

/-- Linearize is correct. The body's code lies at index 0 of the function's code, whose labels
are distinct by `stmt_labels`, so `FlatToLinSim.exec` gives a Lin run to the return, or to the end
of the body's code when the body falls through, where the final `ret []` returns no words. -/
public theorem correct : Correctness := by
  intro width ⟨ctx, dataAddr, ⟨args, mem, world⟩⟩ flatFn fuel out ran
  simp only [Flat.Fn.run] at ran
  split at ran
  · contradiction
  rename_i arity
  split at ran
  · contradiction
  rename_i entryMem entered
  have entry :
    (fn flatFn).entry (setting ctx dataAddr) args mem world =
      some
        (toLin { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 } 0
          0) := by
    have ranged := setVals_range' (fun _ => 0) 0 args
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at ranged
    have paramsEq : flatFn.params = args.length := by
      simp at arity
      omega
    simp only [Lin.Fn.entry, fn, setting, entered, Option.bind_some, List.range_eq_range', paramsEq,
      ranged, Option.map_some, toLin, Flat.Frame.entry, Option.some.injEq, Lin.State.mk.injEq,
      and_true, true_and]
    funext i
    split <;> simp [List.getD_eq_getElem?_getD, *]
  have distinct : (labelsOf (fn flatFn).code).Nodup := by
    simpa [fn, labelOf?] using (stmt_labels flatFn.body [] 0).2.1
  let startSt : Flat.State width :=
    { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 }
  have sim :=
    FlatToLinSim.exec fuel flatFn.body
      ⟨ctx, dataAddr, (fn flatFn).code, distinct, [], 0, startSt, 0, 0⟩
      (fun i hi => by simp [fn, List.getElem?_append_left hi]) rfl
  split at ran <;> (try split at ran) <;> cases ran <;> rename_i st' outcome _ <;>
    rw [outcome] at sim
  · obtain ⟨steps, reach⟩ := sim
    refine ⟨⟨steps, ?_⟩, by simp [fn, *]⟩
    rw [Lin.Fn.run, entry, Option.bind_some, reach]
    rfl
  · obtain ⟨_, calls, reach⟩ := sim
    obtain ⟨steps, reach⟩ :=
      reach.trans
        (Reaches.single (finish :=
          .returned
            { outcome := { results := [], mem := st'.mem, world := st'.world }, cost := st'.cost })
          (by simp [Lin.step, toLin, fn, Lin.Operand.evalList]))
    refine ⟨⟨steps, ?_⟩, by simp [fn, *]⟩
    rw [Lin.Fn.run, entry, Option.bind_some, reach]
    rfl

end Millipede.Linearize
