module

public import Millipede.Backend.SelMem

/-!
# Runs of selected code

This module lifts runs of individual selector pieces into runs of a full instruction list and then
into runs of the target machine. `Straight.codeSteps`, `RunsIn.codeSteps`, and `CodeStepsIn.lift`
embed piece runs where they sit in selected code, `BlockRuns` and `SkipIf` compose straight-line
code with forward conditional skips without index arithmetic, and `CodeStepsIn.machine` turns a
run of `stepCode` into a machine run over placed bytes using `Laws.assembledRuns`.
-/

namespace Millipede.Backend

namespace SelTarget

/-! ## Runs of the machine -/

/-- Running `first` steps and then `second` more is running `first + second` steps. -/
public theorem stepN_add (t : SelTarget) (env : t.Env) (first second : Nat) (state : t.State) :
    t.stepN env (first + second) state = (t.stepN env first state).bind (t.stepN env second) := by
  induction first generalizing state with
  | zero => simp [stepN]
  | succ first ih =>
    rw [Nat.succ_add]; simp only [stepN]; cases t.step env state <;> simp [ih]

/-- Two runs that keep the stack pointer in bounds join into one. -/
public theorem SpWithin.append {t : SelTarget} {env : t.Env} {state middle : t.State}
    {first second low high : Nat} (hfirst : t.SpWithin env state first low high)
    (hmiddle : t.stepN env first state = some middle)
    (hsecond : t.SpWithin env middle second low high) :
    t.SpWithin env state (first + second) low high := fun k reached hk hstep => by
  by_cases hle : k ≤ first
  · exact hfirst k reached hle hstep
  · obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hle)
    rw [stepN_add, hmiddle, Option.bind_some] at hstep; exact hsecond rest reached (by omega) hstep

/-- A run of no steps keeps the stack pointer in bounds when its state does. -/
public theorem SpWithin.zero {t : SelTarget} {env : t.Env} {state : t.State} {low high : Nat}
    (hin : t.SpIn low high state) : t.SpWithin env state 0 low high := fun k _ hk hstep => by
  obtain rfl : k = 0 := by omega
  simp only [stepN, Option.some.injEq] at hstep; exact hstep ▸ hin

/-- Whether the stack pointer is in bounds depends only on its value. -/
public theorem SpIn.of_sp {t : SelTarget} {low high : Nat} {state state' : t.State}
    (hin : t.SpIn low high state) (sp : t.regs state' t.sp = t.regs state t.sp) :
    t.SpIn low high state' := by
  obtain ⟨v, hv, lo, hi⟩ := hin; exact ⟨v, sp.trans hv, lo, hi⟩

/-- Bounds on the stack pointer may be widened. -/
public theorem SpIn.widen {t : SelTarget} {low high low' high' : Nat} {state : t.State}
    (hin : t.SpIn low high state) (hlow : low' ≤ low) (hhigh : high ≤ high') :
    t.SpIn low' high' state := by
  obtain ⟨v, hv, lo, hi⟩ := hin; exact ⟨v, hv, by omega, by omega⟩

/-- A run whose intermediate stack pointers stay as at the start and whose start and end are in
bounds keeps the stack pointer in bounds. -/
public theorem SpWithin.of_keeps {t : SelTarget} {env : t.Env} {state middle : t.State}
    {steps low high : Nat} (ran : t.stepN env steps state = some middle)
    (keeps :
      ∀ k inner,
        k < steps → t.stepN env k state = some inner → t.regs inner t.sp = t.regs state t.sp)
    (first : t.SpIn low high state) (last : t.SpIn low high middle) :
    t.SpWithin env state steps low high := fun k _ hk hreach => by
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · exact first.of_sp (keeps k _ hlt hreach)
  · exact (Option.some.inj (ran.symm.trans hreach)) ▸ last

/-- A run whose first piece keeps the stack pointer as at its start before each step and whose
rest stays in bounds keeps the stack pointer in bounds. -/
public theorem SpWithin.append_keeps {t : SelTarget} (laws : t.Laws) {env : t.Env} {state middle : t.State}
    {addr : BitVec t.wordBits} {first rest low high : Nat} (bound : t.SpIn low high state)
    (hfirst : t.stepN env first (t.withPc state addr) = some middle)
    (hinner :
      ∀ k inner,
        k < first →
          t.stepN env k (t.withPc state addr) = some inner →
          t.regs inner t.sp = t.regs (t.withPc state addr) t.sp)
    (hwithin : t.SpWithin env middle rest low high) :
    t.SpWithin env (t.withPc state addr) (first + rest) low high :=
  SpWithin.append
    (SpWithin.of_keeps hfirst hinner (bound.of_sp (by rw [laws.regs_withPc]))
      (hwithin 0 _ (Nat.zero_le _) rfl))
    hfirst hwithin

/-! ## Code stays placed -/

/-- A memory keeps itself. -/
public theorem MemKept.refl (mem : Memory) : MemKept mem mem :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Memories kept one after the other are kept. -/
public theorem MemKept.trans {first middle last : Memory} (hfirst : MemKept first middle)
    (hlast : MemKept middle last) : MemKept first last :=
  ⟨hlast.regions.trans hfirst.regions, fun addr h => by
    rw [hlast.bytes addr
        (by
          rw [(access_of_regions hfirst.regions _ _).2]; exact h),
      hfirst.bytes addr h]⟩

/-- A run of machine steps keeps the regions and every byte that may not be written. -/
public theorem MemKept.of_stepN {t : SelTarget} (laws : t.Laws) {env : t.Env} :
    ∀ (steps : Nat) {state next : t.State},
      t.stepN env steps state = some next → MemKept (t.mem state) (t.mem next)
  | 0, _, _, hrun => by
    simp only [stepN, Option.some.injEq] at hrun; subst hrun; exact .refl _
  | steps + 1, state, next, hrun => by
    simp only [stepN, Option.bind_eq_some_iff] at hrun; obtain ⟨middle, hstep, hrest⟩ := hrun
    exact (laws.step_kept env state middle hstep).trans (MemKept.of_stepN laws steps hrest)

/-- Code stays placed when the memory keeps it. -/
public theorem CodeIn.of_kept {t : SelTarget} {env : t.Env} {code : List CodePiece} {mem mem' : Memory}
    (codeIn : t.CodeIn env mem code) (hkept : MemKept mem mem') : t.CodeIn env mem' code :=
  fun piece hpiece =>
    have hp := codeIn piece hpiece
    ⟨Eq.trans (List.map_congr_left fun i hi => hkept.bytes _ (hp.readOnly i (by simpa using hi)))
      hp.bytesAt,
    hp.fetchable, fun i hi => by
    rw [(access_of_regions hkept.regions _ _).2]; exact hp.readOnly i hi, hp.noWrap⟩

/-- An assembled function stays placed when the memory keeps the code. -/
public theorem Placed.of_kept {t : SelTarget} {env : t.Env} {placement : Placement} {instrs : List t.Instr}
    {asm : AsmOut} {mem mem' : Memory} (placed : t.Placed env placement instrs asm mem)
    (hkept : MemKept mem mem') : t.Placed env placement instrs asm mem' :=
  { placed with codeIn := placed.codeIn.of_kept hkept }

/-! ## Runs of instruction lists -/

/-- `stepCode` does not read the next address, and leaves it as it was. -/
private theorem stepCode_withPc {t : SelTarget} (laws : t.Laws) (code : List t.Instr) (pc : Nat)
    (state : t.State) (addr : BitVec t.wordBits) :
    t.stepCode code pc (t.withPc state addr) =
      (t.stepCode code pc state).map fun next =>
        { next with state := t.withPc next.state addr } := by
  unfold stepCode
  cases code[pc]? with
  | none => rfl
  | some instr =>
    simp only
    cases hctl : t.ctl instr with
    | plain =>
      simp [laws.exec_withPc _ _ _ hctl, Option.map_map]; rfl
    | label l
    | stop => rfl
    | jump l =>
      simp [Option.map_map]; rfl
    | branch holds l =>
      dsimp only; rw [laws.branch_withPc instr holds l state addr hctl]
      cases holds state with
      | none => rfl
      | some t => cases t <;> simp [Option.map_map] <;> rfl

/-- `stepCode` keeps the exit status. -/
private theorem stepCode_exitStatus {t : SelTarget} (laws : t.Laws) {code : List t.Instr} {pc : Nat}
    {state : t.State} {next : t.CodeStep} (hstep : t.stepCode code pc state = some next) :
    t.exitStatus next.state = t.exitStatus state := by
  unfold stepCode at hstep
  split at hstep; · cases hstep
  split at hstep
  · obtain ⟨_, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact laws.exec_exitStatus _ _ _ hafter
  · cases hstep; rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; rfl
  · obtain ⟨_, -, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    split at hstep
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hstep; rfl
    · cases hstep; rfl
  · cases hstep

/-- Two runs of `stepCode` one after the other make one, taking the steps of both. -/
public theorem CodeStepsIn.trans {t : SelTarget} {code : List t.Instr} {low high : Nat}
    {firstSteps secondSteps pc mid pc' : Nat} {state middle state' : t.State}
    (first : t.CodeStepsIn code low high firstSteps pc state mid middle)
    (second : t.CodeStepsIn code low high secondSteps mid middle pc' state') :
    t.CodeStepsIn code low high (secondSteps + firstSteps) pc state pc' state' := by
  induction first with
  | refl => exact second
  | step _ pc state next _ _ bound stepped _ ih =>
    rw [← Nat.add_assoc]; exact .step _ _ _ _ _ _ bound stepped (ih second)

/-- Bounds on the stack pointer of a run may be widened. -/
public theorem CodeStepsIn.widen {t : SelTarget} {code : List t.Instr} {low high low' high' : Nat}
    {steps pc pc' : Nat} {state state' : t.State}
    (run : t.CodeStepsIn code low high steps pc state pc' state') (hlow : low' ≤ low)
    (hhigh : high ≤ high') : t.CodeStepsIn code low' high' steps pc state pc' state' := by
  induction run with
  | refl => exact .refl _ _
  | step _ _ _ _ _ _ bound stepped _ ih =>
    exact .step _ _ _ _ _ _ (bound.widen hlow hhigh) stepped ih

/-- A piece sits in a list of instructions from `start`. -/
@[expose] public def PieceAt {I : Type} (code piece : List I) (start : Nat) : Prop :=
  ∀ i (h : i < piece.length), code[start + i]? = some piece[i]

/-- A piece that sits in a list is no longer than the list. -/
public theorem PieceAt.length_le {I : Type} {code piece : List I} {start : Nat}
    (at_ : PieceAt code piece start) : piece.length ≤ code.length := by
  by_cases empty : piece.length = 0; · omega
  exact
    (Nat.le_of_lt_succ
      (by
        have := (List.getElem?_eq_some_iff.mp (at_ (piece.length - 1) (by omega))).1; omega))

/-- The parts of a piece that sits in a list sit there too. -/
public theorem PieceAt.append {I : Type} {code first second : List I} {start : Nat}
    (at_ : PieceAt code (first ++ second) start) :
    PieceAt code first start ∧ PieceAt code second (start + first.length) :=
  ⟨fun i h => by
    rw [at_ i
        (by
          simp; omega),
      List.getElem_append_left h],
    fun i h => by
    rw [Nat.add_assoc,
      at_ (first.length + i)
        (by
          simp; omega),
      List.getElem_append_right (by omega)]
    simp⟩

/-- The instruction at `pc` of a run of plain instructions steps as `exec` gives it. -/
public theorem stepCode_plain {t : SelTarget} {code : List t.Instr} {pc : Nat} {instr : t.Instr}
    {state next : t.State} (at_ : code[pc]? = some instr) (plain : t.ctl instr = .plain)
    (ran : t.exec state instr = some next) :
    t.stepCode code pc state = some { pc := pc + 1, state := next } := by
  simp [stepCode, at_, plain, ran]

/-- **A run of a piece without jumps runs in `stepCode` from where it sits.** -/
public theorem RunsIn.codeSteps {t : SelTarget} {code piece : List t.Instr} {start low high : Nat}
    {state final : t.State} (run : t.RunsIn low high piece state final)
    (at_ : PieceAt code piece start) :
    t.CodeStepsIn code low high piece.length start state (start + piece.length) final := by
  induction run generalizing start with
  | nil => exact .refl _ _
  | cons instr rest state middle final bound plain ran _
    ih =>
    have := (PieceAt.append (first := [instr]) at_)
    refine .step _ _ _ _ _ _ bound (stepCode_plain (by simpa using this.1 0 (by simp)) plain ran) ?_
    simpa [Nat.add_assoc, Nat.add_comm 1] using ih this.2

/-- Straight code keeps the stack pointer. -/
public theorem Straight.sp {t : SelTarget} {piece : List t.Instr} {state final : t.State}
    (run : t.Straight piece state final) : t.regs final t.sp = t.regs state t.sp := by
  induction run with
  | nil => rfl
  | cons _ _ _ _ _ _ _ sp _ ih => exact ih.trans sp

/-- Straight code keeps the exit status. -/
public theorem Straight.exitStatus {t : SelTarget} (laws : t.Laws) {piece : List t.Instr}
    {state final : t.State} (run : t.Straight piece state final) :
    t.exitStatus final = t.exitStatus state := by
  induction run with
  | nil => rfl
  | cons _ _ _ _ _ _ ran _ _ ih => exact ih.trans (laws.exec_exitStatus _ _ _ ran)

/-- Straight code from a state whose stack pointer is in bounds runs in those bounds. -/
public theorem Straight.runsIn {t : SelTarget} {piece : List t.Instr} {low high : Nat}
    {state final : t.State} (run : t.Straight piece state final) (bound : t.SpIn low high state) :
    t.RunsIn low high piece state final := by
  induction run with
  | nil => exact .nil _ bound
  | cons _ _ _ _ _ plain ran sp _ ih => exact .cons _ _ _ _ _ bound plain ran (ih (bound.of_sp sp))

/-- **Straight code runs in `stepCode` from where it sits**, with the stack pointer as at the
start before every step. -/
public theorem Straight.codeSteps {t : SelTarget} {code piece : List t.Instr} {start low high : Nat}
    {state final : t.State} (run : t.Straight piece state final) (at_ : PieceAt code piece start)
    (bound : t.SpIn low high state) :
    t.CodeStepsIn code low high piece.length start state (start + piece.length) final :=
  (run.runsIn bound).codeSteps at_

/-- Two straight pieces one after the other make one. -/
public theorem Straight.append {t : SelTarget} {first second : List t.Instr} {state middle final : t.State}
    (one : t.Straight first state middle) (two : t.Straight second middle final) :
    t.Straight (first ++ second) state final := by
  induction one with
  | nil => exact two
  | cons _ _ _ _ _ plain ran sp _ ih => exact .cons _ _ _ _ _ plain ran sp (ih two)

/-- Two runs without jumps one after the other make one. -/
public theorem RunsIn.append {t : SelTarget} {low high : Nat} {first second : List t.Instr}
    {state middle final : t.State} (one : t.RunsIn low high first state middle)
    (two : t.RunsIn low high second middle final) :
    t.RunsIn low high (first ++ second) state final := by
  induction one with
  | nil => exact two
  | cons _ _ _ _ _ bound plain ran _ ih => exact .cons _ _ _ _ _ bound plain ran (ih two)

/-- Bounds on the stack pointer of a run without jumps may be widened. -/
public theorem RunsIn.widen {t : SelTarget} {low high low' high' : Nat} {piece : List t.Instr}
    {state final : t.State} (run : t.RunsIn low high piece state final) (hlow : low' ≤ low)
    (hhigh : high ≤ high') : t.RunsIn low' high' piece state final := by
  induction run with
  | nil _ bound => exact .nil _ (bound.widen hlow hhigh)
  | cons _ _ _ _ _ bound plain ran _ ih =>
    exact .cons _ _ _ _ _ (bound.widen hlow hhigh) plain ran ih

/-- A run without jumps ends with the stack pointer in bounds. -/
public theorem RunsIn.last {t : SelTarget} {low high : Nat} {piece : List t.Instr} {state final : t.State}
    (run : t.RunsIn low high piece state final) : t.SpIn low high final := by
  induction run with
  | nil _ bound => exact bound
  | cons _ _ _ _ _ _ _ _ _ ih => exact ih

/-- A run without jumps keeps the exit status. -/
public theorem RunsIn.exitStatus {t : SelTarget} (laws : t.Laws) {low high : Nat} {piece : List t.Instr}
    {state final : t.State} (run : t.RunsIn low high piece state final) :
    t.exitStatus final = t.exitStatus state := by
  induction run with
  | nil => rfl
  | cons _ _ _ _ _ _ _ ran _ ih => exact ih.trans (laws.exec_exitStatus _ _ _ ran)

/-- **A run of a piece's own list runs in a list that holds the piece**, when every label the
piece finds in itself the list finds at the same place in the piece. -/
public theorem CodeStepsIn.lift {t : SelTarget} {code piece : List t.Instr} {start low high : Nat}
    (at_ : PieceAt code piece start)
    (labels : ∀ l k, t.labelIndex piece l = some k → t.labelIndex code l = some (start + k))
    {steps pc pc' : Nat} {state state' : t.State}
    (run : t.CodeStepsIn piece low high steps pc state pc' state') :
    t.CodeStepsIn code low high steps (start + pc) state (start + pc') state' := by
  induction run with
  | refl => exact .refl _ _
  | step _ pc state next pc' state' bound stepped _
    ih =>
    refine .step _ _ _ { next with pc := start + next.pc } _ _ bound ?_ ih
    unfold stepCode at stepped ⊢
    cases hget : piece[pc]? with
    | none => simp [hget] at stepped
    | some instr =>
      have hlt := (List.getElem?_eq_some_iff.mp hget).1
      rw [at_ pc hlt, show piece[pc] = instr from (List.getElem?_eq_some_iff.mp hget).2]
      rw [hget] at stepped
      simp only at stepped ⊢
      cases hctl : t.ctl instr <;> simp only [hctl] at stepped ⊢
      · obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp stepped; simp [h, Nat.add_assoc]
      · cases stepped; simp [Nat.add_assoc]
      · obtain ⟨k, h, rfl⟩ := Option.map_eq_some_iff.mp stepped; simp [labels _ _ h]
      · obtain ⟨taken, htaken, stepped⟩ := Option.bind_eq_some_iff.mp stepped
        rw [htaken, Option.bind_some]
        cases taken <;> simp only [Bool.false_eq_true, ite_false, ite_true] at stepped ⊢
        · cases stepped; simp [Nat.add_assoc]
        · obtain ⟨k, h, rfl⟩ := Option.map_eq_some_iff.mp stepped; simp [labels _ _ h]
      · cases stepped

/-! ## Selected code on the machine -/

/-- **A run of the selected instructions is a run of the machine**, between the addresses of its
first and last instructions, keeping the stack pointer in bounds, in at most two machine steps
for each step of `stepCode`. The proof takes the steps one at a time with `assembledRuns`; a
machine step keeps the code and the exit status. -/
public theorem CodeStepsIn.machine {t : SelTarget} (laws : t.Laws) {env : t.Env} {placement : Placement}
    {instrs : List t.Instr} {asm : AsmOut} {low high count pc pc' : Nat} {state state' : t.State}
    (run : t.CodeStepsIn instrs low high count pc state pc' state') :
    t.Placed env placement instrs asm (t.mem state) →
      t.exitStatus state = none →
      t.SpIn low high state' →
      ∃ steps,
        steps ≤ 2 * count ∧
          t.stepN env steps (t.withPc state (codeAddr placement asm pc t.wordBits)) =
            some (t.withPc state' (codeAddr placement asm pc' t.wordBits)) ∧
          t.SpWithin env (t.withPc state (codeAddr placement asm pc t.wordBits)) steps low
            high := by
  induction run with
  | refl pc state =>
    exact fun _ _ hend => ⟨0, by omega, rfl, SpWithin.zero (hend.of_sp (by rw [laws.regs_withPc]))⟩
  | step count pc state next pc' state' hin hstep _
    ih =>
    intro hplaced hrun hend
    -- the first step, on the machine, from the address of its instruction
    let start := t.withPc state (codeAddr placement asm pc t.wordBits)
    have hstepAt := stepCode_withPc laws instrs pc state (codeAddr placement asm pc t.wordBits)
    rw [hstep, Option.map_some] at hstepAt
    obtain ⟨first, hle, hfirst, hinner⟩ :=
      laws.assembledRuns env placement instrs asm start pc _
        (by
          rw [show t.mem start = t.mem state from laws.mem_withPc _ _]; exact hplaced)
        (by
          rw [laws.exitStatus_withPc]; exact hrun)
        (laws.pc_withPc _ _) hstepAt
    simp only [laws.withPc_withPc] at hfirst
    -- the rest, from a state where the code is still placed and the process still runs
    have hkept := MemKept.of_stepN laws first hfirst
    rw [laws.mem_withPc, laws.mem_withPc] at hkept
    obtain ⟨rest, hrestLe, hrest, hwithin⟩ :=
      ih (hplaced.of_kept hkept) ((stepCode_exitStatus laws hstep).trans hrun) hend
    refine
      ⟨first + rest, by omega, by
        rw [stepN_add, hfirst, Option.bind_some]; exact hrest,
        SpWithin.append_keeps laws hin hfirst hinner hwithin⟩

/-! ## Block runs and conditional skips -/

/-- A single step of `stepCode` from a state whose stack pointer is in bounds is a one-step
`CodeStepsIn` run, with all step counts and endpoints implicit. -/
public theorem CodeStepsIn.single {t : SelTarget} {code : List t.Instr}
    {low high pc nextPc : Nat} {state nextState : t.State} (bound : t.SpIn low high state)
    (stepped : t.stepCode code pc state = some { pc := nextPc, state := nextState }) :
    t.CodeStepsIn code low high 1 pc state nextPc nextState :=
  .step 0 pc state { pc := nextPc, state := nextState } nextPc nextState bound stepped (.refl _ _)

/-- Every instruction list sits inside itself starting at index `0`. -/
public theorem PieceAt.self {I : Type} (code : List I) : PieceAt code code 0 := by
  intro i hi
  rw [Nat.zero_add]
  exact List.getElem?_eq_getElem hi

/-- A run without jumps starts with the stack pointer in bounds. -/
public theorem RunsIn.first {t : SelTarget} {low high : Nat} {piece : List t.Instr}
    {state final : t.State} (run : t.RunsIn low high piece state final) :
    t.SpIn low high state := by
  cases run with
  | nil _ bound => exact bound
  | cons _ rest _ mid _ bound _ _ _ => exact bound

/-- Every instruction in a straight-line run is plain, so the piece defines no labels. -/
public theorem Straight.noLabels {t : SelTarget} {piece : List t.Instr} {state final : t.State}
    (run : t.Straight piece state final) : t.NoLabels piece := by
  induction run with
  | nil =>
    intro instr hi
    cases hi
  | cons instr rest _ _ _ plain _ _ _ ih =>
    intro item mem label hctl
    rcases List.mem_cons.mp mem with rfl | memRest
    · rw [plain] at hctl
      cases hctl
    · exact ih item memRest label hctl

/-- Finding a label in `first` finds it at the same index in `first ++ second`. -/
private theorem labelIndex_append_left {t : SelTarget} {first second : List t.Instr}
    {label idx : Nat} (found : t.labelIndex first label = some idx) :
    t.labelIndex (first ++ second) label = some idx := by
  unfold labelIndex at found ⊢
  rw [List.findIdx?_append, found]
  rfl

/-- Finding a label in `second` shifts its index by `first.length` when `first` has no labels. -/
private theorem labelIndex_append_right {t : SelTarget} {first second : List t.Instr}
    {label idx : Nat} (noLabels : t.NoLabels first)
    (found : t.labelIndex second label = some idx) :
    t.labelIndex (first ++ second) label = some (first.length + idx) := by
  unfold labelIndex at found ⊢
  rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr, found]
  · simp [Nat.add_comm]
  · intro instr hi
    cases hctl : t.ctl instr with
    | label other => exact absurd hctl (noLabels instr hi other)
    | plain | jump _ | branch _ _ | stop => rfl

/-- Evidence that an instruction block `code` runs from index `0` to `code.length` in at most
`code.length` steps of `stepCode`, keeping the stack pointer in `[low, high]` at entry, at exit,
and before every step. This is proof-only evidence. -/
public structure BlockRuns (t : SelTarget) (low high : Nat) (code : List t.Instr)
    (state final : t.State) : Prop where
  /-- the block runs from `0` to `code.length` in at most `code.length` steps -/
  ran : ∃ steps, steps ≤ code.length ∧ t.CodeStepsIn code low high steps 0 state code.length final
  /-- the stack pointer lies in `[low, high]` at block entry -/
  spStart : t.SpIn low high state
  /-- the stack pointer lies in `[low, high]` at block exit -/
  spEnd : t.SpIn low high final

/-- A straight-line run of `code` is a block run when the starting stack pointer is in bounds. -/
public theorem BlockRuns.ofStraight {t : SelTarget} {low high : Nat} {code : List t.Instr}
    {state final : t.State} (run : t.Straight code state final) (bound : t.SpIn low high state) :
    t.BlockRuns low high code state final := by
  have steps := run.codeSteps (PieceAt.self code) bound
  rw [Nat.zero_add] at steps
  exact {
    ran := ⟨code.length, Nat.le_refl _, steps⟩
    spStart := bound
    spEnd := bound.of_sp run.sp
  }

/-- Prepending straight-line code to a block run yields a block run of their concatenation. -/
public theorem BlockRuns.prependStraight {t : SelTarget} {low high : Nat}
    {pre body : List t.Instr} {state mid final : t.State}
    (rest : t.BlockRuns low high body mid final) (first : t.Straight pre state mid) :
    t.BlockRuns low high (pre ++ body) state final := by
  obtain ⟨restSteps, restLe, restRun⟩ := rest.ran
  have bound : t.SpIn low high state := rest.spStart.of_sp first.sp.symm
  obtain ⟨atPre, atBody⟩ := PieceAt.append (PieceAt.self (pre ++ body))
  rw [Nat.zero_add] at atBody
  have firstRun := first.codeSteps atPre bound
  rw [Nat.zero_add] at firstRun
  have labels : ∀ label idx, t.labelIndex body label = some idx →
      t.labelIndex (pre ++ body) label = some (pre.length + idx) :=
    fun _ _ hk => labelIndex_append_right first.noLabels hk
  have lifted := restRun.lift atBody labels
  rw [Nat.add_zero] at lifted
  have joined := firstRun.trans lifted
  rw [← List.length_append] at joined
  have stepBound : restSteps + pre.length ≤ (pre ++ body).length := by
    simp only [List.length_append]
    omega
  exact {
    ran := ⟨restSteps + pre.length, stepBound, joined⟩
    spStart := bound
    spEnd := rest.spEnd
  }

/-- Appending straight-line code to a block run yields a block run of their concatenation. -/
public theorem BlockRuns.appendStraight {t : SelTarget} {low high : Nat}
    {body tail : List t.Instr} {state mid final : t.State}
    (first : t.BlockRuns low high body state mid) (second : t.Straight tail mid final) :
    t.BlockRuns low high (body ++ tail) state final := by
  obtain ⟨firstSteps, firstLe, firstRun⟩ := first.ran
  obtain ⟨atBody, atTail⟩ := PieceAt.append (PieceAt.self (body ++ tail))
  rw [Nat.zero_add] at atTail
  have labels : ∀ label idx, t.labelIndex body label = some idx →
      t.labelIndex (body ++ tail) label = some (0 + idx) := by
    intro label idx hk
    rw [Nat.zero_add]
    exact labelIndex_append_left hk
  have lifted := firstRun.lift atBody labels
  rw [Nat.zero_add, Nat.zero_add] at lifted
  have secondRun := second.codeSteps atTail first.spEnd
  have joined := lifted.trans secondRun
  rw [← List.length_append] at joined
  have stepBound : tail.length + firstSteps ≤ (body ++ tail).length := by
    simp only [List.length_append]
    omega
  exact {
    ran := ⟨tail.length + firstSteps, stepBound, joined⟩
    spStart := first.spStart
    spEnd := first.spEnd.of_sp second.sp
  }

/-- A forward conditional skip block `[branch] ++ body ++ [labelInstr]` for `target` that jumps to
`labelInstr` when `holds` evaluates to `true` and otherwise falls through `body` and steps past
`labelInstr`. This is data. -/
public structure SkipIf where
  /-- the target whose instruction set the block belongs to -/
  target : SelTarget
  /-- the conditional branch instruction at the start of the block -/
  branch : target.Instr
  /-- the condition predicate tested by `branch` -/
  holds : target.State → Option Bool
  /-- the skipped body executed on fallthrough -/
  body : List target.Instr
  /-- the closing label instruction -/
  labelInstr : target.Instr
  /-- the label number that `branch` jumps to and `labelInstr` defines -/
  label : Nat

/-- The instruction list of a conditional skip block. -/
@[expose] public def SkipIf.code (skip : SkipIf) : List skip.target.Instr :=
  [skip.branch] ++ skip.body ++ [skip.labelInstr]

/-- A conditional skip block is well-formed when its head branches on `skip.holds` to `skip.label`,
its body defines no labels, and its tail defines `skip.label`. This is proof-only evidence. -/
public structure SkipIf.WellFormed (skip : SkipIf) : Prop where
  /-- the head instruction branches on `skip.holds` to `skip.label` -/
  branchCtl : skip.target.ctl skip.branch = .branch skip.holds skip.label
  /-- the skipped body defines no labels -/
  bodyNoLabels : skip.target.NoLabels skip.body
  /-- the closing instruction defines `skip.label` -/
  targetCtl : skip.target.ctl skip.labelInstr = .label skip.label

/-- In a well-formed conditional skip, `labelIndex` finds `skip.labelInstr` right after
`skip.body`. -/
private theorem SkipIf.labelIndex_eq (skip : SkipIf) (wf : skip.WellFormed) :
    skip.target.labelIndex skip.code skip.label = some (1 + skip.body.length) := by
  have noLabelsPre : skip.target.NoLabels ([skip.branch] ++ skip.body) := by
    intro instr mem label hctl
    rcases List.mem_append.mp mem with headMem | bodyMem
    · obtain rfl := List.mem_singleton.mp headMem
      rw [wf.branchCtl] at hctl
      cases hctl
    · exact wf.bodyNoLabels instr bodyMem label hctl
  have targetIdx : skip.target.labelIndex [skip.labelInstr] skip.label = some 0 := by
    unfold labelIndex
    simp [wf.targetCtl]
  have found := labelIndex_append_right noLabelsPre targetIdx
  have idxEq : ([skip.branch] ++ skip.body).length + 0 = 1 + skip.body.length := by
    simp
    omega
  rw [idxEq] at found
  exact found

/-- Stepping at the closing label of a well-formed conditional skip advances to `skip.code.length`
without changing the state. -/
private theorem SkipIf.step_target (skip : SkipIf) (wf : skip.WellFormed)
    (state : skip.target.State) :
    skip.target.stepCode skip.code (1 + skip.body.length) state =
      some { pc := skip.code.length, state } := by
  have atTarget : skip.code[1 + skip.body.length]? = some skip.labelInstr := by
    have parts := PieceAt.append (PieceAt.self skip.code)
    have get := parts.2 0 (by simp)
    have idxEq : 0 + ([skip.branch] ++ skip.body).length + 0 = 1 + skip.body.length := by
      simp
      omega
    rw [idxEq] at get
    simpa using get
  have lenEq : 1 + skip.body.length + 1 = skip.code.length := by
    simp [SkipIf.code]
    omega
  unfold stepCode
  simp only [atTarget, wf.targetCtl, lenEq]

/-- When the branch condition holds, a well-formed conditional skip jumps over its body and leaves
the state unchanged. -/
public theorem SkipIf.run_taken (skip : SkipIf) {low high : Nat} {state : skip.target.State}
    (wf : skip.WellFormed) (taken : skip.holds state = some true)
    (bound : skip.target.SpIn low high state) :
    skip.target.BlockRuns low high skip.code state state := by
  -- Step 1: the branch jumps directly to the closing label
  have atBranch : skip.code[0]? = some skip.branch := by
    simp [SkipIf.code]
  have stepBranch :
      skip.target.stepCode skip.code 0 state = some { pc := 1 + skip.body.length, state } := by
    unfold stepCode
    simp only [atBranch, wf.branchCtl, taken, Option.bind_some, ↓reduceIte, skip.labelIndex_eq wf,
      Option.map_some]
  -- Step 2: the closing label advances past the end of the block
  have branchRun := CodeStepsIn.single bound stepBranch
  have endRun := CodeStepsIn.single bound (skip.step_target wf state)
  have ran := branchRun.trans endRun
  have stepBound : 1 + 1 ≤ skip.code.length := by
    simp [SkipIf.code]
  exact {
    ran := ⟨1 + 1, stepBound, ran⟩
    spStart := bound
    spEnd := bound
  }

/-- When the branch condition fails, a well-formed conditional skip falls through its body and
steps past its closing label. -/
public theorem SkipIf.run_fallthrough (skip : SkipIf) {low high : Nat}
    {state final : skip.target.State} (wf : skip.WellFormed)
    (notTaken : skip.holds state = some false)
    (bodyRun : skip.target.RunsIn low high skip.body state final) :
    skip.target.BlockRuns low high skip.code state final := by
  -- Step 1: the branch falls through to index 1
  have atBranch : skip.code[0]? = some skip.branch := by
    simp [SkipIf.code]
  have stepBranch : skip.target.stepCode skip.code 0 state = some { pc := 1, state } := by
    unfold stepCode
    simp only [atBranch, wf.branchCtl, notTaken, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
  -- Step 2: the body runs from index 1 to `1 + skip.body.length`
  have atBody : PieceAt skip.code skip.body 1 := by
    obtain ⟨atHeadBody, _⟩ := PieceAt.append (PieceAt.self skip.code)
    obtain ⟨_, atBody⟩ := PieceAt.append atHeadBody
    simpa [List.length_cons, List.length_nil] using atBody
  have branchRun := CodeStepsIn.single bodyRun.first stepBranch
  have bodySteps := bodyRun.codeSteps atBody
  -- Step 3: the closing label advances past the end of the block
  have endRun := CodeStepsIn.single bodyRun.last (skip.step_target wf final)
  have ran := (branchRun.trans bodySteps).trans endRun
  have stepBound : 1 + (skip.body.length + 1) ≤ skip.code.length := by
    simp [SkipIf.code]
    omega
  exact {
    ran := ⟨1 + (skip.body.length + 1), stepBound, ran⟩
    spStart := bodyRun.first
    spEnd := bodyRun.last
  }

end SelTarget

end Millipede.Backend
