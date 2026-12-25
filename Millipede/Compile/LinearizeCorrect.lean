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
    simp only [labelOf?, ne_eq, Option.some.injEq] at ne; simp [findLabel, ne]
  | _ => rfl

/-- In code whose labels are distinct, `findLabel` finds a label at the index where it is
placed. -/
private theorem findLabel_of_getElem? {L : Type} {code : List (Instr L)} {pc l : Nat}
    (distinct : (labelsOf code).Nodup) (h : code[pc]? = some (.label l)) :
    findLabel code l = some pc := by
  match code, pc, distinct, h with
  | [], _, _, h => simp at h
  | instr :: _, 0, _, h =>
    cases h; simp [findLabel]
  | instr :: code, pc + 1, distinct,
    h =>
    rw [labelsOf_cons, List.nodup_append] at distinct
    have ne : labelOf? instr ≠ some l := fun eq =>
      distinct.2.2 l (by simp [eq]) l (mem_labelsOf h) rfl
    rw [findLabel_cons_ne ne, findLabel_of_getElem? distinct.2.1 h]; rfl

private theorem nodup_append_of {a b : List Nat} (ha : a.Nodup) (hb : b.Nodup)
    (disj : ∀ x ∈ a, ∀ y ∈ b, x ≠ y) : (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha, hb, disj⟩

/-- The code of a statement uses label numbers from `next` on, places each of its labels once,
and places only labels below the next unused number. -/
private theorem stmt_labels (s : Stmt) (targets : List Nat) (next : Nat) :
    next ≤ (stmt s targets next).next ∧
      (labelsOf (stmt s targets next).code).Nodup ∧
      ∀ l ∈ labelsOf (stmt s targets next).code, next ≤ l ∧ l < (stmt s targets next).next := by
  induction s generalizing targets next with
  | br depth =>
    simp only [stmt]; split <;> simp [labelOf?]
  | seq first second ihFirst
    ihSecond =>
    obtain ⟨le1, nd1, bnd1⟩ := ihFirst targets next
    obtain ⟨le2, nd2, bnd2⟩ := ihSecond targets (stmt first targets next).next
    simp only [stmt, labelsOf_append]
    exact
      ⟨by omega,
        nodup_append_of nd1 nd2 fun x hx y hy => by
          have := bnd1 x hx; have := bnd2 y hy; omega,
        by
        rintro l hl;
        rcases List.mem_append.mp hl with hl | hl <;>
          first
          | (have := bnd1 l hl; omega)
          | (have := bnd2 l hl; omega)⟩
  | ite cond thenBranch elseBranch ihThen
    ihElse =>
    obtain ⟨leE, ndE, bndE⟩ := ihElse targets (next + 2)
    obtain ⟨leT, ndT, bndT⟩ := ihThen targets (stmt elseBranch targets (next + 2)).next
    simp only [stmt, labelsOf_cons, labelsOf_append, labelsOf_nil, labelOf?, Option.toList_none,
      Option.toList_some, List.nil_append, List.singleton_append, List.append_nil]
    generalize (stmt elseBranch targets (next + 2)) = eOut at *
    generalize (stmt thenBranch targets eOut.next) = tOut at *
    refine
      ⟨by omega,
        nodup_append_of ndE
          (List.nodup_cons.mpr
            ⟨fun h => ?_,
              nodup_append_of ndT (by simp) fun x hx y hy => by
                have := bndT x hx; simp at hy; omega⟩)
          fun x hx y hy => ?_,
        fun l hl => ?_⟩
    · rcases List.mem_append.mp h with h | h <;>
        first
        | exact absurd (bndT next h) (by omega)
        | simp at h
    · have := bndE x hx
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · rcases List.mem_append.mp hy with hy | hy <;>
          first
          | (have := bndT y hy; omega)
          | (simp at hy; omega)
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with hl | rfl | hl | rfl <;>
        first
        | omega
        | (have := bndE l hl; omega)
        | (have := bndT l hl; omega)
  | block body ih =>
    obtain ⟨le, nd, bnd⟩ := ih (next :: targets) (next + 1)
    simp only [stmt, labelsOf_append, labelsOf_cons, labelsOf_nil, labelOf?, Option.toList_some,
      List.append_nil]
    exact
      ⟨by omega,
        nodup_append_of nd (by simp) fun x hx y hy => by
          have := bnd x hx; simp at hy; omega,
        fun l hl => by
        rcases List.mem_append.mp hl with hl | hl <;>
          first
          | (have := bnd l hl; omega)
          | (simp at hl; omega)⟩
  | loop body ih =>
    obtain ⟨le, nd, bnd⟩ := ih (next :: targets) (next + 1)
    simp only [stmt, labelsOf_cons, labelOf?, Option.toList_some, List.singleton_append]
    exact
      ⟨by omega,
        List.nodup_cons.mpr
          ⟨fun h => by
            have := bnd next h; omega, nd⟩,
        fun l hl => by
        rcases List.mem_cons.mp hl with rfl | hl <;>
          first
          | omega
          | (have := bnd l hl; omega)⟩
  | _ => exact ⟨Nat.le_refl _, by simp [stmt, labelOf?], by simp [stmt, labelOf?]⟩

/-! ## Code in place -/

/-- The piece of code `piece` lies in `code` from index `pc` on. -/
public def At {L : Type} (code : List (Instr L)) (pc : Nat) (piece : List (Instr L)) : Prop :=
  ∀ i, i < piece.length → code[pc + i]? = piece[i]?

public theorem At.left {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code pc first := fun i hi => by
  rw [h i
      (by
        simp; omega),
    List.getElem?_append_left hi]

public theorem At.right {L : Type} {code first second : List (Instr L)} {pc : Nat}
    (h : At code pc (first ++ second)) : At code (pc + first.length) second := fun i hi => by
  simpa [Nat.add_assoc, List.getElem?_append_right] using
    h (first.length + i)
      (by
        simp; omega)

public theorem At.head {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : code[pc]? = some instr := by simpa using h 0 (by simp)

public theorem At.tail {L : Type} {code piece : List (Instr L)} {instr : Instr L} {pc : Nat}
    (h : At code pc (instr :: piece)) : At code (pc + 1) piece := fun i hi => by
  simpa [Nat.add_assoc, Nat.add_comm 1] using
    h (i + 1)
      (by
        simp; omega)

/-! ## The simulation -/

-- the width of a word in bits
variable {width : Nat}

/-- The Lin setting of a Flat run in context `ctx` with its data block at `dataAddr`: no location
is destroyed by a call, and junk words are zero, as Flat's slots start. -/
@[expose] public def setting (ctx : Flat.Ctx width) (dataAddr : Nat) : Lin.Setting Nat width :=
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
    Reaches lin start finish :=
  let ⟨n, hn⟩ := first;
  let ⟨m, hm⟩ := second;
  ⟨n + m, by
    rw [Lin.runSteps_add, hn]; exact hm⟩

public theorem Reaches.single {lin : LinCode width} {state : Lin.State Nat width}
    {finish : Config Nat width} (h : Lin.step lin.setting lin.code state = some finish) :
    Reaches lin (.running state) finish :=
  ⟨1, by simp [runSteps, h]⟩

/-- What the Lin code from `start` does when the Flat statement whose code ends at `pcEnd` has
the outcome `outcome`: it reaches the corresponding state at `pcEnd`, at the label of the branch's
target, or at the return, with the data block in place. A stuck or unfuelled run claims nothing. -/
public def Matches (lin : LinCode width) (targets : List Nat) (start : Lin.State Nat width) (pcEnd : Nat) :
    Flat.Outcome width → Prop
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

/-- A run that first reaches `middle` and then does what an outcome says does what it says. -/
public theorem Matches.pre {lin : LinCode width} {targets : List Nat} {start middle : Lin.State Nat width}
    {pcEnd : Nat} {outcome : Flat.Outcome width}
    (first : Reaches lin (.running start) (.running middle))
    (rest : Matches lin targets middle pcEnd outcome) :
    Matches lin targets start pcEnd outcome := by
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
private theorem setVals_eq_setAll (frame : Flat.Frame width) (dsts : List Nat) (results : List (Word width))
    (same : results.length = dsts.length) :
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
private theorem setAll_dataAddr (frame : Flat.Frame width) (dsts : List Nat) (results : List (Word width)) :
    (frame.setAll dsts results).dataAddr = frame.dataAddr := by
  induction dsts generalizing frame results with
  | nil => cases results <;> rfl
  | cons d dsts ih =>
    cases results with
    | nil => rfl
    | cons r results => simp [Flat.Frame.setAll, ih, Flat.Frame.set]

/-- The Lin code of a call or system call does what Flat's `finishCall` says. -/
private theorem matches_finishCall {lin : LinCode width} {targets : List Nat} {st : Flat.State width}
    {pc calls : Nat} {dsts : List Nat} {result : Option (CallOutcome width)}
    (addr : st.frame.dataAddr = lin.setting.dataAddr)
    (stepEq :
      ∀ out : CallOutcome width,
        result = some out →
          out.results.length = dsts.length →
          Lin.step lin.setting lin.code (toLin st pc calls) =
            (Lin.setVals st.frame.slots dsts out.results).map fun vals =>
              .running
                { pc := pc + 1, vals, mem := out.mem, world := out.world, cost := st.cost,
                  calls := calls + 1 }) :
    Matches lin targets (toLin st pc calls) (pc + 1) (Flat.finishCall st dsts result) := by
  cases result with
  | none => trivial
  | some out =>
    simp only [Flat.finishCall]
    split
    · next same =>
        exact
          ⟨by simp [addr], calls + 1,
            Reaches.single
              (by
                rw [stepEq out rfl same, setVals_eq_setAll _ _ _ same]; rfl)⟩
    · trivial

/-- The end index of a matched outcome can be restated by an equal one. -/
private theorem Matches.congr_pc {lin : LinCode width} {targets : List Nat} {start : Lin.State Nat width}
    {pcEnd pcEnd' : Nat} {outcome : Flat.Outcome width} (same : pcEnd = pcEnd')
    (h : Matches lin targets start pcEnd outcome) : Matches lin targets start pcEnd' outcome :=
  same ▸ h

/-- When the code from `pcMid` reaches `pcEnd` without changing the state, an outcome that
falls through at `pcMid` falls through at `pcEnd`, and every other outcome is unchanged. -/
public theorem Matches.post {lin : LinCode width} {targets : List Nat} {start : Lin.State Nat width}
    {pcMid pcEnd : Nat} {outcome : Flat.Outcome width}
    (rest : Matches lin targets start pcMid outcome)
    (after :
      ∀ (st' : Flat.State width) (calls : Nat),
        Reaches lin (.running (toLin st' pcMid calls)) (.running (toLin st' pcEnd calls))) :
    Matches lin targets start pcEnd outcome := by
  cases outcome with
  | normal st' => exact ⟨rest.1, rest.2.imp fun calls reach => reach.trans (after st' calls)⟩
  | _ => exact rest

/-- A label instruction steps to the next index. -/
private theorem reaches_label {lin : LinCode width} {pc label : Nat} (st : Flat.State width) (calls : Nat)
    (h : lin.code[pc]? = some (.label label)) :
    Reaches lin (.running (toLin st pc calls)) (.running (toLin st (pc + 1) calls)) :=
  Reaches.single (by simp [Lin.step, toLin, h, Lin.State.next])

/-! ## The simulation of statements -/

/-- When the code of a statement lies at index `pc` of a function's code whose labels are
distinct, the Lin code from `pc` does what the Flat statement's outcome says, for every fuel.

The proof is by induction on the fuel. An instruction that is not control takes one Lin step, and
an `ite` takes its `jnz`. A `block` turns a branch to its own label into falling through, and a
`loop` turns one into a run of the whole loop again, by the induction hypothesis. -/
private theorem exec_sim (ctx : Flat.Ctx width) (dataAddr : Nat) (code : List (Instr Nat))
    (distinct : (labelsOf code).Nodup) :
    ∀ (fuel : Nat) (s : Stmt) (targets : List Nat) (next : Nat) (st : Flat.State width)
      (pc calls : Nat),
      At code pc (stmt s targets next).code →
        st.frame.dataAddr = dataAddr →
        Matches ⟨setting ctx dataAddr, code⟩ targets (toLin st pc calls)
          (pc + (stmt s targets next).code.length) (Flat.exec ctx fuel s st) := by
  intro fuel
  induction fuel with
  | zero =>
    intros; simp [Flat.exec, Matches]
  | succ fuel ih =>
    intro s targets next st pc calls hat addr
    cases s with
    | br depth =>
      simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      refine ⟨addr, fun label target hl hp => ⟨calls, Reaches.single ?_⟩⟩
      simp only [hl] at hat
      simp [Lin.step, toLin, hat.head, Lin.State.jump, hp]
    | seq first second =>
      simp only [stmt, Flat.exec] at hat ⊢
      have firstSim := ih first targets next st pc calls hat.left addr
      generalize Flat.exec ctx fuel first st = outcome at firstSim ⊢
      cases outcome with
      | normal st' =>
        obtain ⟨addr', calls', reach⟩ := firstSim
        exact
          Matches.congr_pc
            (by
              simp; omega)
            (Matches.pre reach (ih second targets _ st' _ calls' hat.right addr'))
      | _ => exact firstSim
    | ite cond thenBranch elseBranch =>
      simp only [stmt, Flat.exec] at hat ⊢
      generalize hElse : stmt elseBranch targets (next + 2) = elseOut at hat
      generalize hThen : stmt thenBranch targets elseOut.next = thenOut at hat
      have rest := hat.tail.right
      have atJmp := rest.head; have atThen := rest.tail.head
      have atEnd := rest.tail.tail.right.head
      apply
        Matches.congr_pc (pcEnd := pc + 1 + elseOut.code.length + 1 + 1 + thenOut.code.length + 1)
          (by
            simp; omega)
      split
      · next
          isZero =>
          have elseSim :=
            ih elseBranch targets (next + 2) st (pc + 1) calls (hElse ▸ hat.tail.left) addr
          rw [hElse] at elseSim
          exact
            Matches.pre
              (Reaches.single (by simp [Lin.step, toLin, hat.head, isZero, Lin.State.next]))
              (Matches.post elseSim fun st' calls' =>
                (Reaches.single
                      (by
                        simp [Lin.step, toLin, atJmp, Lin.State.jump,
                          findLabel_of_getElem? distinct atEnd])).trans
                  (reaches_label st' calls' atEnd))
      · next
          nonZero =>
          have thenSim :=
            ih thenBranch targets elseOut.next st (pc + 1 + elseOut.code.length + 1 + 1) calls
              (hThen ▸ rest.tail.tail.left) addr
          rw [hThen] at thenSim
          exact
            Matches.pre
              ((Reaches.single
                    (by
                      simp [Lin.step, toLin, hat.head, Lin.State.jump,
                        findLabel_of_getElem? distinct atThen]
                      exact fun h => absurd h nonZero)).trans
                (reaches_label st calls atThen))
              (Matches.post thenSim fun st' calls' => reaches_label st' calls' atEnd)
    | block body =>
      simp only [stmt, Flat.exec] at hat ⊢
      have bodySim := ih body (next :: targets) (next + 1) st pc calls hat.left addr
      have atEnd := hat.right.head
      apply
        Matches.congr_pc (pcEnd := pc + (stmt body (next :: targets) (next + 1)).code.length + 1)
          (by simp <;> omega)
      generalize Flat.exec ctx fuel body st = outcome at bodySim ⊢
      cases outcome with
      | normal _ => exact Matches.post bodySim fun st' calls' => reaches_label st' calls' atEnd
      | branch depth st' =>
        obtain ⟨addr', reach⟩ := bodySim
        cases depth with
        | zero =>
          exact
            ⟨addr',
              (reach next _ rfl (findLabel_of_getElem? distinct atEnd)).imp fun _ r =>
                r.trans (reaches_label st' _ atEnd)⟩
        | succ _ =>
          exact ⟨addr', fun label target hl hp => reach label target (by simpa using hl) hp⟩
      | _ => exact bodySim
    | loop body =>
      have hatLoop := hat
      simp only [stmt, Flat.exec] at hat ⊢
      have atHead := hat.head
      have enter := reaches_label (lin := ⟨setting ctx dataAddr, code⟩) st calls atHead
      have bodySim := ih body (next :: targets) (next + 1) st (pc + 1) calls hat.tail addr
      apply
        Matches.congr_pc (pcEnd := pc + 1 + (stmt body (next :: targets) (next + 1)).code.length)
          (by
            simp; omega)
      generalize Flat.exec ctx fuel body st = outcome at bodySim ⊢
      cases outcome with
      | branch depth st' =>
        obtain ⟨addr', reach⟩ := bodySim
        cases depth with
        | zero =>
          obtain ⟨calls', reach⟩ := reach next pc rfl (findLabel_of_getElem? distinct atHead)
          exact
            Matches.pre (enter.trans reach)
              (Matches.congr_pc
                (by
                  simp [stmt]; omega)
                (ih (.loop body) targets next st' pc calls' hatLoop addr'))
        | succ _ =>
          exact
            ⟨addr', fun label target hl hp =>
              (reach label target (by simpa using hl) hp).imp fun _ => enter.trans⟩
      | _ => exact Matches.pre enter bodySim
    | _ =>
      -- an instruction that is not control takes one step, or none for `skip`
      clear ih; simp only [stmt, Flat.exec, Flat.execSimple] at hat ⊢
      try split
      all_goals
        first
        | trivial
        | ( apply matches_finishCall addr; intro out hout _
            simp [Lin.step, toLin, hat.head, setting, hout])
        | (apply Reaches.single; simp [Lin.step, toLin, hat.head])
        | ( refine ⟨addr, calls, Reaches.single ?_⟩
            simp [Lin.step, toLin, hat.head, Lin.State.next, setting, *])
        | exact ⟨addr, calls, 0, rfl⟩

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
    funext i;
    split <;>
      first
      | omega
      | rfl
  | cons arg args
    ih =>
    simp only [List.length_cons, List.range'_succ, Lin.setVals, ih, Option.some.injEq]
    funext i; simp only [Lin.setVal]
    by_cases eq : i = start
    · subst eq;
      simp [show ¬(i + 1 ≤ i ∧ i < i + 1 + args.length) by omega,
        show i ≤ i ∧ i < i + (args.length + 1) by omega]
    · split <;> split <;>
        first
        | omega
        | (simp; done)
        | (rw [show i - start = (i - (start + 1)) + 1 by omega]; simp)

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
@[expose] public def Correctness : Prop :=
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
  split at ran; · contradiction
  rename_i arity
  split at ran; · contradiction
  rename_i entryMem entered
  have entry :
    (fn flatFn).entry (setting ctx dataAddr) args mem world =
      some
        (toLin { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 } 0
          0) := by
    have ranged := setVals_range' (fun _ => 0) 0 args
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] at ranged
    simp only [Lin.Fn.entry, fn, setting, entered, Option.bind_some, List.range_eq_range',
      show flatFn.params = args.length by
          simp at arity; omega,
      ranged, Option.map_some, toLin, Flat.Frame.entry, Option.some.injEq, Lin.State.mk.injEq,
      and_true, true_and]
    funext i
    split <;> simp [List.getD_eq_getElem?_getD, *]
  have distinct : (labelsOf (fn flatFn).code).Nodup := by
    simpa [fn, labelOf?] using (stmt_labels flatFn.body [] 0).2.1
  have sim :=
    exec_sim ctx dataAddr (fn flatFn).code distinct fuel flatFn.body [] 0
      { frame := Flat.Frame.entry args dataAddr, mem := entryMem, world, cost := 0 } 0 0
      (fun i hi => by simp [fn, List.getElem?_append_left hi]) rfl
  split at ran <;> (try split at ran) <;> cases ran <;> rename_i st' outcome _ <;>
    rw [outcome] at sim
  · obtain ⟨steps, reach⟩ := sim
    exact
      ⟨⟨steps, by
          rw [Lin.Fn.run, entry, Option.bind_some, reach]; rfl⟩,
        by simp [fn, *]⟩
  · obtain ⟨_, calls, reach⟩ := sim
    obtain ⟨steps, reach⟩ :=
      reach.trans
        (Reaches.single (finish :=
          .returned
            { outcome := { results := [], mem := st'.mem, world := st'.world }, cost := st'.cost })
          (by simp [Lin.step, toLin, fn, Lin.Operand.evalList]))
    exact
      ⟨⟨steps, by
          rw [Lin.Fn.run, entry, Option.bind_some, reach]; rfl⟩,
        by simp [fn, *]⟩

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
