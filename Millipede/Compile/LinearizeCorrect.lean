module

public import Millipede.Compile.Linearize
public import Millipede.Compile.LinSem

/-!
# Correctness of linearize

`Linearize.correct` proves `Linearize.Correctness`: when a Flat function returns, its linearized
code returns the same result words, memory, events and cost under the Lin semantics, with the
Flat context's calls, oracle and system calls and the same data block.

The proof is a forward simulation in which a Flat state corresponds to the Lin state with the same
slots, memory, world and cost. `exec_sim` shows, by induction on the fuel, that the Lin code of a
statement reaches the state that corresponds to the statement's outcome: the end of its code when
it falls through, the label of the enclosing `block` or `loop` when it branches, and the return
when it returns. A jump finds its label because `stmt_labels` shows that the labels are distinct,
so `findLabel_of_getElem?` finds each where it was placed.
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

private theorem nodup_append_of {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup)
    (disj : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha, hb, disj⟩

/-- The label-freshness invariant for a linearized piece of code starting at label `next`. This is
proof-only evidence. -/
private structure LabelsFresh (out : Out) (next : Nat) : Prop where
  /-- the next unused label number never decreases -/
  nextLe : next ≤ out.next
  /-- every label placed in the code is distinct -/
  nodup : (labelsOf out.code).Nodup
  /-- every placed label lies in the half-open range `[next, out.next)` -/
  inRange : ∀ l ∈ labelsOf out.code, next ≤ l ∧ l < out.next

/-- Label freshness for a conditional statement assembled from its two branches. -/
private theorem labelsFresh_ite {cond : Flat.Operand} (next : Nat) {eOut tOut : Out}
    (he : LabelsFresh eOut (next + 2)) (ht : LabelsFresh tOut eOut.next) :
    LabelsFresh
      {
        code :=
          .jnz (operand cond) next ::
            (eOut.code ++ .jmp (next + 1) :: .label next :: (tOut.code ++ [.label (next + 1)])),
        next := tOut.next }
      next := by
  have leE := he.nextLe
  have leT := ht.nextLe
  have bndE := he.inRange
  have bndT := ht.inRange
  refine
    { nextLe := by
        dsimp only
        omega
      nodup := ?_
      inRange := ?_ }
  · simp only [labelsOf_cons, labelsOf_append, labelsOf_nil, labelOf?, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, List.append_nil]
    refine nodup_append_of he.nodup ?_ ?_
    · refine List.nodup_cons.mpr ⟨fun h => ?_, ?_⟩
      · rcases List.mem_append.mp h with h | h
        · have := bndT next h
          omega
        · simp at h
      · refine nodup_append_of ht.nodup (by simp) fun x hx y hy => ?_
        have := bndT x hx
        simp at hy
        omega
    · intro x hx y hy
      have := bndE x hx
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · rcases List.mem_append.mp hy with hy | hy
        · have := bndT y hy
          omega
        · simp at hy
          omega
  · intro l hl
    dsimp only at hl ⊢
    simp only [labelsOf_cons, labelsOf_append, labelsOf_nil, labelOf?, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, List.append_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with hl | rfl | hl | rfl
    · have := bndE l hl
      omega
    · omega
    · have := bndT l hl
      omega
    · omega

/-- Label freshness for a sequential composition of two statements. -/
private theorem labelsFresh_seq {next : Nat} {a b : Out} (ha : LabelsFresh a next)
    (hb : LabelsFresh b a.next) :
    LabelsFresh { code := a.code ++ b.code, next := b.next } next := by
  have le1 := ha.nextLe
  have le2 := hb.nextLe
  refine
    ⟨by
      dsimp only
      omega, ?_, ?_⟩
  · simp only [labelsOf_append]
    refine nodup_append_of ha.nodup hb.nodup fun x hx y hy => ?_
    have := ha.inRange x hx
    have := hb.inRange y hy
    omega
  · intro l hl
    dsimp only at hl ⊢
    simp only [labelsOf_append, List.mem_append] at hl
    rcases hl with hl | hl
    · have := ha.inRange l hl
      omega
    · have := hb.inRange l hl
      omega

/-- The code of a statement uses label numbers from `next` on, places each of its labels once,
and places only labels below the next unused number. -/
private theorem stmt_labels (s : Stmt) (targets : List Nat) (next : Nat) :
    LabelsFresh (stmt s targets next) next := by
  induction s generalizing targets next with
  | br depth =>
    simp only [stmt]
    split
    · exact ⟨Nat.le_refl _, by simp [labelOf?], by simp [labelOf?]⟩
    · exact ⟨Nat.le_succ next, by simp [labelOf?], by simp [labelOf?]⟩
  | seq first second ihFirst ihSecond =>
    exact labelsFresh_seq (ihFirst targets next) (ihSecond targets (stmt first targets next).next)
  | ite cond thenBranch elseBranch ihThen
    ihElse =>
    have he := ihElse targets (next + 2)
    have ht := ihThen targets (stmt elseBranch targets (next + 2)).next
    simpa only [stmt, List.append_assoc, List.cons_append, List.nil_append] using
      labelsFresh_ite (cond := cond) next he ht
  | block body ih =>
    have hb := ih (next :: targets) (next + 1)
    have le := hb.nextLe
    simp only [stmt]
    refine ⟨Nat.le_trans (Nat.le_succ next) le, ?_, ?_⟩
    · simp only [labelsOf_append, labelsOf_cons, labelsOf_nil, labelOf?, Option.toList_some,
        List.append_nil]
      refine nodup_append_of hb.nodup (by simp) fun x hx y hy => ?_
      have := hb.inRange x hx
      simp at hy
      omega
    · intro l hl
      dsimp only at hl ⊢
      simp only [labelsOf_append, labelsOf_cons, labelsOf_nil, labelOf?, Option.toList_some,
        List.append_nil, List.mem_append] at hl
      rcases hl with hl | hl
      · have := hb.inRange l hl
        omega
      · simp at hl
        omega
  | loop body ih =>
    have hb := ih (next :: targets) (next + 1)
    have le := hb.nextLe
    simp only [stmt]
    refine ⟨Nat.le_trans (Nat.le_succ next) le, ?_, ?_⟩
    · simp only [labelsOf_cons, labelOf?, Option.toList_some, List.singleton_append]
      refine List.nodup_cons.mpr ⟨fun h => ?_, hb.nodup⟩
      have := hb.inRange next h
      omega
    · intro l hl
      dsimp only at hl ⊢
      simp only [labelsOf_cons, labelOf?, Option.toList_some, List.singleton_append,
        List.mem_cons] at hl
      rcases hl with rfl | hl
      · omega
      · have := hb.inRange l hl
        omega
  | _ => exact ⟨Nat.le_refl _, by simp [stmt, labelOf?], by simp [stmt, labelOf?]⟩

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

/-- The simulation environment for linearize, combining the Lin code and setting with the enclosing
block and loop branch target labels. This is data. -/
private structure SimEnv (width : Nat) where
  /-- the linearized function's code and Lin setting -/
  lin : LinCode width
  /-- the enclosing `block` and `loop` branch target labels, innermost first -/
  targets : List Nat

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
private def Matches (env : SimEnv width) (start : Lin.State Nat width) (pcEnd : Nat) :
    Flat.Outcome width → Prop
  | .normal st' =>
    st'.frame.dataAddr = env.lin.setting.dataAddr ∧
      ∃ calls, Reaches env.lin (.running start) (.running (toLin st' pcEnd calls))
  | .branch depth st' =>
    st'.frame.dataAddr = env.lin.setting.dataAddr ∧
      ∀ label pc,
        env.targets[depth]? = some label →
          findLabel env.lin.code label = some pc →
          ∃ calls, Reaches env.lin (.running start) (.running (toLin st' pc calls))
  | .ret vals st' =>
    Reaches env.lin (.running start)
      (.returned
        { outcome := { results := vals, mem := st'.mem, world := st'.world }, cost := st'.cost })
  | .stuck => True
  | .outOfFuel => True

/-- A run that first reaches `middle` and then does what an outcome says does what it says. -/
private theorem Matches.pre {env : SimEnv width} {start middle : Lin.State Nat width} {pcEnd : Nat}
    {outcome : Flat.Outcome width} (first : Reaches env.lin (.running start) (.running middle))
    (rest : Matches env middle pcEnd outcome) : Matches env start pcEnd outcome := by
  cases outcome with
  | normal _ => exact ⟨rest.1, rest.2.imp fun _ => first.trans⟩
  | branch _ _ => exact ⟨rest.1, fun l pc hl hp => (rest.2 l pc hl hp).imp fun _ => first.trans⟩
  | ret _ _ => exact first.trans rest
  | _ => trivial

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

/-- Inputs for simulating a single call or system-call instruction at `(pc, calls)`. This is
data. -/
private structure CallStep (width : Nat) where
  /-- the Flat state before the call -/
  st : Flat.State width
  /-- the program counter of the call instruction -/
  pc : Nat
  /-- the count of prior calls in the Lin state -/
  calls : Nat
  /-- the destination slots for the call's results -/
  dsts : List Nat

/-- The Lin code of a call or system call does what Flat's `finishCall` says. -/
private theorem matches_finishCall {env : SimEnv width} {result : Option (CallOutcome width)}
    (step : CallStep width) (addr : step.st.frame.dataAddr = env.lin.setting.dataAddr)
    (stepEq :
      ∀ out : CallOutcome width,
        result = some out →
          out.results.length = step.dsts.length →
          Lin.step env.lin.setting env.lin.code (toLin step.st step.pc step.calls) =
            (Lin.setVals step.st.frame.slots step.dsts out.results).map fun vals =>
              .running
                { pc := step.pc + 1, vals, mem := out.mem, world := out.world, cost := step.st.cost,
                  calls := step.calls + 1 }) :
    Matches env (toLin step.st step.pc step.calls) (step.pc + 1)
      (Flat.finishCall step.st step.dsts result) := by
  cases result with
  | none => trivial
  | some out =>
    simp only [Flat.finishCall]
    split
    · next same =>
        refine ⟨by simp [addr], step.calls + 1, Reaches.single ?_⟩
        rw [stepEq out rfl same, setVals_eq_setAll _ _ _ same]
        rfl
    · trivial

/-- The end index of a matched outcome can be restated by an equal one. -/
private theorem Matches.congr_pc {env : SimEnv width} {start : Lin.State Nat width}
    {pcEnd pcEnd' : Nat} {outcome : Flat.Outcome width} (same : pcEnd = pcEnd')
    (h : Matches env start pcEnd outcome) : Matches env start pcEnd' outcome := by
  rw [← same]
  exact h

/-- When the code from `pcMid` reaches `pcEnd` without changing the state, an outcome that
falls through at `pcMid` falls through at `pcEnd`, and every other outcome is unchanged. -/
private theorem Matches.post {env : SimEnv width} {start : Lin.State Nat width} {pcMid pcEnd : Nat}
    {outcome : Flat.Outcome width} (rest : Matches env start pcMid outcome)
    (after :
      ∀ (st' : Flat.State width) (calls : Nat),
        Reaches env.lin (.running (toLin st' pcMid calls)) (.running (toLin st' pcEnd calls))) :
    Matches env start pcEnd outcome := by
  cases outcome with
  | normal st' => exact ⟨rest.1, rest.2.imp fun calls reach => reach.trans (after st' calls)⟩
  | _ => exact rest

/-- A label instruction steps to the next index. -/
private theorem reaches_label {lin : LinCode width} {pc label : Nat} (st : Flat.State width)
    (calls : Nat) (h : lin.code[pc]? = some (.label label)) :
    Reaches lin (.running (toLin st pc calls)) (.running (toLin st (pc + 1) calls)) :=
  Reaches.single (by simp [Lin.step, toLin, h, Lin.State.next])

/-! ## The simulation of statements -/

/-- The state and code position of one statement simulation step in `exec_sim`. This is data. -/
private structure SimSite (width : Nat) where
  /-- the Flat context -/
  ctx : Flat.Ctx width
  /-- the frame data-block address -/
  dataAddr : Nat
  /-- the whole linearized function code -/
  code : List (Instr Nat)
  /-- the enclosing branch targets -/
  targets : List Nat
  /-- the next fresh label number -/
  next : Nat
  /-- the Flat state before the statement -/
  st : Flat.State width
  /-- the starting program counter in `code` -/
  pc : Nat
  /-- the call counter in the Lin state -/
  calls : Nat

/-- The `SimEnv` derived from a `SimSite`. -/
private def SimSite.env (site : SimSite width) : SimEnv width :=
  ⟨⟨setting site.ctx site.dataAddr, site.code⟩, site.targets⟩

/-- Hypotheses for simulating a conditional statement at `site`. This is proof-only evidence. -/
private structure IteSim (site : SimSite width) (cond : Flat.Operand) (thenBranch elseBranch : Stmt)
    (fuel : Nat) : Prop where
  /-- labels in the enclosing function code are distinct -/
  distinct : (labelsOf site.code).Nodup
  /-- the linearized conditional lies at `site.pc` -/
  atCode : At site.code site.pc (stmt (.ite cond thenBranch elseBranch) site.targets site.next).code
  /-- the else branch simulates cleanly -/
  elseSim :
    Matches site.env (toLin site.st (site.pc + 1) site.calls)
      (site.pc + 1 + (stmt elseBranch site.targets (site.next + 2)).code.length)
      (Flat.exec site.ctx fuel elseBranch site.st)
  /-- the then branch simulates cleanly -/
  thenSim :
    let elseLen := (stmt elseBranch site.targets (site.next + 2)).code.length
    let thenOut := stmt thenBranch site.targets (stmt elseBranch site.targets (site.next + 2)).next
    Matches site.env (toLin site.st (site.pc + 1 + elseLen + 1 + 1) site.calls)
      (site.pc + 1 + elseLen + 1 + 1 + thenOut.code.length)
      (Flat.exec site.ctx fuel thenBranch site.st)

/-- The `ite` case of `exec_sim`, given simulations for the else and then branches. -/
private theorem exec_sim_ite {site : SimSite width} {cond : Flat.Operand}
    {thenBranch elseBranch : Stmt} {fuel : Nat} (h : IteSim site cond thenBranch elseBranch fuel) :
    Matches site.env (toLin site.st site.pc site.calls)
      (site.pc + (stmt (.ite cond thenBranch elseBranch) site.targets site.next).code.length)
      (Flat.exec site.ctx (fuel + 1) (.ite cond thenBranch elseBranch) site.st) := by
  have hat := h.atCode
  have elseSim := h.elseSim
  have thenSim := h.thenSim
  simp only [stmt, Flat.exec] at hat ⊢
  generalize hElse : stmt elseBranch site.targets (site.next + 2) = elseOut at hat elseSim thenSim
  generalize hThen : stmt thenBranch site.targets elseOut.next = thenOut at hat thenSim
  have rest := hat.tail.right
  have atJmp := rest.head
  have atThen := rest.tail.head
  have atEnd := rest.tail.tail.right.head
  have endEq :
    site.pc + 1 + elseOut.code.length + 1 + 1 + thenOut.code.length + 1 =
      site.pc +
        (.jnz (operand cond) site.next ::
            (elseOut.code ++
              .jmp (site.next + 1) ::
                .label site.next :: (thenOut.code ++ [.label (site.next + 1)]))).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  split
  · next
      isZero =>
      refine Matches.pre (Reaches.single ?_) (Matches.post elseSim fun st' calls' => ?_)
      · simp [SimSite.env, Lin.step, toLin, hat.head, isZero, Lin.State.next]
      · refine (Reaches.single ?_).trans (reaches_label st' calls' atEnd)
        simp [SimSite.env, Lin.step, toLin, atJmp, Lin.State.jump,
          findLabel_of_getElem? h.distinct atEnd]
  · next
      nonZero =>
      refine
        Matches.pre ((Reaches.single ?_).trans (reaches_label site.st site.calls atThen))
          (Matches.post thenSim fun st' calls' => reaches_label st' calls' atEnd)
      simp [SimSite.env, Lin.step, toLin, hat.head, Lin.State.jump,
        findLabel_of_getElem? h.distinct atThen]
      exact fun h => absurd h nonZero

/-- Hypotheses for simulating a `block` statement at `site`. This is proof-only evidence. -/
private structure BlockSim (site : SimSite width) (body : Stmt) (fuel : Nat) : Prop where
  /-- labels in the enclosing function code are distinct -/
  distinct : (labelsOf site.code).Nodup
  /-- the linearized block lies at `site.pc` -/
  atCode : At site.code site.pc (stmt (.block body) site.targets site.next).code
  /-- the block body simulates cleanly -/
  bodySim :
    Matches ⟨site.env.lin, site.next :: site.targets⟩ (toLin site.st site.pc site.calls)
      (site.pc + (stmt body (site.next :: site.targets) (site.next + 1)).code.length)
      (Flat.exec site.ctx fuel body site.st)

/-- The `block` case of `exec_sim`, given the body simulation. -/
private theorem exec_sim_block {site : SimSite width} {body : Stmt} {fuel : Nat}
    (h : BlockSim site body fuel) :
    Matches site.env (toLin site.st site.pc site.calls)
      (site.pc + (stmt (.block body) site.targets site.next).code.length)
      (Flat.exec site.ctx (fuel + 1) (.block body) site.st) := by
  have hat := h.atCode
  have bodySim := h.bodySim
  simp only [stmt, Flat.exec] at hat ⊢
  have atEnd := hat.right.head
  have endEq :
    site.pc + (stmt body (site.next :: site.targets) (site.next + 1)).code.length + 1 =
      site.pc +
        ((stmt body (site.next :: site.targets) (site.next + 1)).code ++
            [Instr.label site.next]).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  generalize Flat.exec site.ctx fuel body site.st = outcome at bodySim ⊢
  cases outcome with
  | normal _ => exact Matches.post bodySim fun st' calls' => reaches_label st' calls' atEnd
  | branch depth st' =>
    obtain ⟨addr', reach⟩ := bodySim
    cases depth with
    | zero =>
      exact
        ⟨addr',
          (reach site.next _ rfl (findLabel_of_getElem? h.distinct atEnd)).imp fun _ r =>
            r.trans (reaches_label st' _ atEnd)⟩
    | succ _ =>
      exact
        ⟨addr', fun label target hl hp => reach label target (by simpa [SimSite.env] using hl) hp⟩
  | _ => exact bodySim

/-- Hypotheses for simulating a `loop` statement at `site`. This is proof-only evidence. -/
private structure LoopSim (site : SimSite width) (body : Stmt) (fuel : Nat) : Prop where
  /-- labels in the enclosing function code are distinct -/
  distinct : (labelsOf site.code).Nodup
  /-- the linearized loop lies at `site.pc` -/
  atCode : At site.code site.pc (stmt (.loop body) site.targets site.next).code
  /-- one iteration of the loop body simulates cleanly -/
  bodySim :
    Matches ⟨site.env.lin, site.next :: site.targets⟩ (toLin site.st (site.pc + 1) site.calls)
      (site.pc + 1 + (stmt body (site.next :: site.targets) (site.next + 1)).code.length)
      (Flat.exec site.ctx fuel body site.st)
  /-- continuing the loop with one less unit of fuel simulates cleanly -/
  contSim :
    ∀ (st' : Flat.State width) (calls' : Nat),
      st'.frame.dataAddr = site.dataAddr →
        Matches site.env (toLin st' site.pc calls')
          (site.pc + (stmt (.loop body) site.targets site.next).code.length)
          (Flat.exec site.ctx fuel (.loop body) st')

/-- The `loop` case of `exec_sim`, given simulations for one body step and loop continuation. -/
private theorem exec_sim_loop {site : SimSite width} {body : Stmt} {fuel : Nat}
    (h : LoopSim site body fuel) :
    Matches site.env (toLin site.st site.pc site.calls)
      (site.pc + (stmt (.loop body) site.targets site.next).code.length)
      (Flat.exec site.ctx (fuel + 1) (.loop body) site.st) := by
  have hat := h.atCode
  have bodySim := h.bodySim
  simp only [stmt, Flat.exec] at hat ⊢
  have atHead := hat.head
  have enter := reaches_label (lin := site.env.lin) site.st site.calls atHead
  have endEq :
    site.pc + 1 + (stmt body (site.next :: site.targets) (site.next + 1)).code.length =
      site.pc +
        (.label site.next ::
            (stmt body (site.next :: site.targets) (site.next + 1)).code).length := by
    simp
    omega
  apply Matches.congr_pc endEq
  generalize Flat.exec site.ctx fuel body site.st = outcome at bodySim ⊢
  cases outcome with
  | branch depth st' =>
    obtain ⟨addr', reach⟩ := bodySim
    cases depth with
    | zero =>
      obtain ⟨calls', reach⟩ :=
        reach site.next site.pc rfl (findLabel_of_getElem? h.distinct atHead)
      have loopEq :
        site.pc + (stmt (.loop body) site.targets site.next).code.length =
          site.pc + 1 + (stmt body (site.next :: site.targets) (site.next + 1)).code.length := by
        simp [stmt]
        omega
      exact Matches.pre (enter.trans reach) (Matches.congr_pc loopEq (h.contSim st' calls' addr'))
    | succ _ =>
      exact
        ⟨addr', fun label target hl hp =>
          (reach label target (by simpa [SimSite.env] using hl) hp).imp fun _ => enter.trans⟩
  | _ => exact Matches.pre enter bodySim

/-- The `seq` case of `exec_sim`, chaining the simulations of the two substatements. -/
private theorem exec_sim_seq {site : SimSite width} {first second : Stmt} {fuel : Nat}
    (firstSim :
      Matches site.env (toLin site.st site.pc site.calls)
        (site.pc + (stmt first site.targets site.next).code.length)
        (Flat.exec site.ctx fuel first site.st))
    (secondSim :
      ∀ (st' : Flat.State width) (calls' : Nat),
        st'.frame.dataAddr = site.dataAddr →
          Matches site.env
            (toLin st' (site.pc + (stmt first site.targets site.next).code.length) calls')
            (site.pc + (stmt first site.targets site.next).code.length +
              (stmt second site.targets (stmt first site.targets site.next).next).code.length)
            (Flat.exec site.ctx fuel second st')) :
    Matches site.env (toLin site.st site.pc site.calls)
      (site.pc + (stmt (.seq first second) site.targets site.next).code.length)
      (Flat.exec site.ctx (fuel + 1) (.seq first second) site.st) := by
  simp only [stmt, Flat.exec]
  generalize Flat.exec site.ctx fuel first site.st = outcome at firstSim ⊢
  cases outcome with
  | normal st' =>
    obtain ⟨addr', calls', reach⟩ := firstSim
    have endEq :
      site.pc + (stmt first site.targets site.next).code.length +
          (stmt second site.targets (stmt first site.targets site.next).next).code.length =
        site.pc +
          ((stmt first site.targets site.next).code ++
              (stmt second site.targets (stmt first site.targets site.next).next).code).length := by
      simp
      omega
    exact Matches.congr_pc endEq (Matches.pre reach (secondSim st' calls' addr'))
  | _ => exact firstSim

/-- The function-level parameters fixed across `exec_sim`: the Flat context, the frame data
address, and the linearized code list. This is data. -/
private structure SimProg (width : Nat) where
  /-- the Flat evaluation context -/
  ctx : Flat.Ctx width
  /-- the stack data address for the current frame -/
  dataAddr : Nat
  /-- the linearized function code -/
  code : List (Instr Nat)

/-- The induction-varying state of a statement simulation: enclosing branch targets, next fresh
label, Flat state, Lin program counter, and Lin call count. This is data. -/
private structure SimPos (width : Nat) where
  /-- the enclosing branch target labels -/
  targets : List Nat
  /-- the next fresh label number -/
  next : Nat
  /-- the Flat state before the statement -/
  st : Flat.State width
  /-- the starting program counter in the linearized code -/
  pc : Nat
  /-- the call counter in the Lin state -/
  calls : Nat

/-- Every non-control Flat statement simulates in one Lin step, or zero steps for `skip`. -/
private theorem exec_sim_simple {prog : SimProg width} {pos : SimPos width} {statement : Stmt}
    (isSimple :
      (match statement with
        | .br _ | .seq .. | .ite .. | .block _ | .loop _ => false
        | _ => true) =
        true)
    (hat : At prog.code pos.pc (stmt statement pos.targets pos.next).code)
    (addr : pos.st.frame.dataAddr = prog.dataAddr) :
    Matches ⟨⟨setting prog.ctx prog.dataAddr, prog.code⟩, pos.targets⟩
      (toLin pos.st pos.pc pos.calls) (pos.pc + (stmt statement pos.targets pos.next).code.length)
      (Flat.execSimple prog.ctx pos.st statement) := by
  cases statement <;>
    first
    | ( cases isSimple
        done)
    | ( simp only [stmt, Flat.execSimple] at hat ⊢
        try split
        all_goals
          first
          | trivial
          | ( apply matches_finishCall ⟨pos.st, pos.pc, pos.calls, _⟩ addr
              intro out hout _
              simp [Lin.step, toLin, hat.head, setting, hout])
          | ( apply Reaches.single
              simp [Lin.step, toLin, hat.head])
          | ( refine ⟨addr, pos.calls, Reaches.single ?_⟩
              simp [Lin.step, toLin, hat.head, Lin.State.next, setting, *])
          | exact ⟨addr, pos.calls, 0, rfl⟩)

/-- When the code of a statement lies at index `pos.pc` of a function's code whose labels are
distinct, the Lin code from `pos.pc` does what the Flat statement's outcome says, for every fuel.

The proof is by induction on the fuel. An instruction that is not control takes one Lin step, and
an `ite` takes its `jnz`. A `block` turns a branch to its own label into falling through, and a
`loop` turns one into a run of the whole loop again, by the induction hypothesis. -/
private theorem exec_sim (prog : SimProg width) (distinct : (labelsOf prog.code).Nodup)
    (fuel : Nat) :
    ∀ (statement : Stmt) (pos : SimPos width),
      At prog.code pos.pc (stmt statement pos.targets pos.next).code →
        pos.st.frame.dataAddr = prog.dataAddr →
        Matches ⟨⟨setting prog.ctx prog.dataAddr, prog.code⟩, pos.targets⟩
          (toLin pos.st pos.pc pos.calls)
          (pos.pc + (stmt statement pos.targets pos.next).code.length)
          (Flat.exec prog.ctx fuel statement pos.st) := by
  induction fuel with
  | zero =>
    intros
    simp [Flat.exec, Matches]
  | succ fuel ih =>
    intro statement pos hat addr
    let site : SimSite width :=
      ⟨prog.ctx, prog.dataAddr, prog.code, pos.targets, pos.next, pos.st, pos.pc, pos.calls⟩
    cases statement with
    | br depth =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, fun label target hl hp => ⟨pos.calls, Reaches.single ?_⟩⟩
      simp only [hl] at hat
      simp [Lin.step, toLin, hat.head, Lin.State.jump, hp]
    | seq first second =>
      have firstSim := ih first pos hat.left addr
      exact
        exec_sim_seq (site := site) firstSim fun st' calls' addr' =>
          ih second
            ⟨pos.targets, (stmt first pos.targets pos.next).next, st',
              pos.pc + (stmt first pos.targets pos.next).code.length, calls'⟩
            hat.right addr'
    | ite cond thenBranch elseBranch =>
      have hatIte := hat
      simp only [stmt] at hat
      have elseSim :=
        ih elseBranch ⟨pos.targets, pos.next + 2, pos.st, pos.pc + 1, pos.calls⟩ hat.tail.left addr
      have thenSim :=
        ih thenBranch
          ⟨pos.targets, (stmt elseBranch pos.targets (pos.next + 2)).next, pos.st,
            pos.pc + 1 + (stmt elseBranch pos.targets (pos.next + 2)).code.length + 1 + 1,
            pos.calls⟩
          hat.tail.right.tail.tail.left addr
      exact exec_sim_ite (site := site) ⟨distinct, hatIte, elseSim, thenSim⟩
    | block
      body =>
      have bodySim :=
        ih body ⟨pos.next :: pos.targets, pos.next + 1, pos.st, pos.pc, pos.calls⟩ hat.left addr
      exact exec_sim_block (site := site) ⟨distinct, hat, bodySim⟩
    | loop
      body =>
      have bodySim :=
        ih body ⟨pos.next :: pos.targets, pos.next + 1, pos.st, pos.pc + 1, pos.calls⟩ hat.tail addr
      exact
        exec_sim_loop (site := site)
          ⟨distinct, hat, bodySim, fun st' calls' addr' =>
            ih (.loop body) ⟨pos.targets, pos.next, st', pos.pc, calls'⟩ hat addr'⟩
    | _ => exact exec_sim_simple rfl hat addr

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
    split <;>
      first
      | omega
      | rfl
  | cons arg args
    ih =>
    simp only [List.length_cons, List.range'_succ, Lin.setVals, ih, Option.some.injEq]
    funext i
    simp only [Lin.setVal]
    by_cases eq : i = start
    · subst eq
      simp [show ¬(i + 1 ≤ i ∧ i < i + 1 + args.length) by omega,
        show i ≤ i ∧ i < i + (args.length + 1) by omega]
    · split <;> split <;>
        first
        | omega
        | ( simp
            done)
        | ( rw [show i - start = (i - (start + 1)) + 1 by omega]
            simp)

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
are distinct by `stmt_labels`, so `exec_sim` gives a Lin run to the return, or to the end of the
body's code when the body falls through, where the final `ret []` returns no words. -/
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
    simpa [fn, labelOf?] using (stmt_labels flatFn.body [] 0).nodup
  have sim :=
    exec_sim ⟨ctx, dataAddr, (fn flatFn).code⟩ distinct fuel flatFn.body
      ⟨[], 0, { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 }, 0, 0⟩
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

/-- Every function of a Flat module has a function of the linearized module, with the same symbol,
that returns what it returns. -/
private theorem module_correct (flatModule : Flat.Module) (flatFn : Flat.Fn)
    (member : flatFn ∈ flatModule.fns) :
    ∃ linFn ∈ (linearize flatModule).fns,
      linFn.name = flatFn.name ∧
        ∀ (width : Nat) (call : FlatCall width) (fuel : Nat) (out : Flat.Returned width),
          flatFn.run call.ctx fuel call.dataAddr call.inputs.world call.inputs.args
                call.inputs.mem =
              .returned out →
            linFn.Runs (setting call.ctx call.dataAddr) call.inputs.args call.inputs.mem
              call.inputs.world out :=
  ⟨fn flatFn, List.mem_map_of_mem member, rfl, fun width call fuel out =>
    correct width call flatFn fuel out⟩

end Millipede.Linearize
