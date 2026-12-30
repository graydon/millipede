module

public import Millipede.Backend.Pipeline.UnrollCore

/-!
# Loop unrolling: bounded guard and loop-step traces

`UnrollStep` provides loop label-lookup lemmas, the state-agreement abbreviation `Agree`, and
the bounded trace lemmas `runInit`, `runStepToHead`, `runGuard_enter`, and `runGuard_exit` for a
constant-bound loop.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin Millipede.Backend.Opt.CodeSlice

/-! ## Loop labels and state agreement -/

private theorem labelsOf_init (lp : Loop) : labelsOf lp.initInstrs = [] := by
  cases h : lp.bound <;> simp [Loop.initInstrs, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

private theorem labelsOf_guard (lp : Loop) : labelsOf lp.guardInstrs = loopLabels lp := by
  cases h : lp.lAfter <;>
    simp [Loop.guardInstrs, loopLabels, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

/-- The labels defined in `lp.toInstrs` are the guard labels followed by the body labels. -/
public theorem labelsOf_toInstrs (lp : Loop) :
    labelsOf lp.toInstrs = loopLabels lp ++ labelsOf lp.body := by
  simp [Loop.toInstrs, Loop.stepInstrs, labelsOf_append, labelsOf_init, labelsOf_guard,
    labelsOf_cons, labelsOf_nil, Backend.labelOf]

/-- Two states agree on memory, world, cost, call count, and all locations outside `mask`. -/
public abbrev Agree (width : Nat) (mask : List Nat) (s₁ s₂ : State Nat width) : Prop :=
  MaskAgree width mask s₁ s₂

/-- Stepping a non-call instruction preserves every slot not defined by that instruction. -/
public theorem step_preserves_vals {width : Nat} (run : Opt.StepRun width) {x : Nat}
    (hnocall :
      match run.instr with
      | .call _ _ _ _ => False
      | _ => True)
    (hndef : ∀ r ∈ Backend.defsOf run.instr, r ≠ x) : run.next.vals x = run.state.vals x :=
  Opt.step_noncall_vals run (fun sym args dsts cCall eq => by simp [eq] at hnocall) fun hx =>
    hndef x hx rfl

/-! ## Loop execution traces -/

section RunStepsHelpers

variable {width : Nat}
variable {setting : Setting Nat width}
variable {code : List (Instr Nat)}
variable {out : Returned width}

/-- Peeling one running step off a returning `runSteps` trace strictly reduces fuel. -/
private theorem runSteps_step {fuel : Nat} {st st' : State Nat width}
    (hstep : step setting code st = some (.running st'))
    (hrun : runSteps setting code fuel (.running st) = some (.returned out)) :
    ∃ fuel', fuel' < fuel ∧ runSteps setting code fuel' (.running st') = some (.returned out) := by
  cases fuel with
  | zero => simp [runSteps] at hrun
  | succ f =>
    simp only [runSteps, hstep] at hrun
    exact ⟨f, Nat.lt_succ_self f, hrun⟩

/-- Prepending one step to a returning `runSteps` trace produces a returning trace from `st`. -/
public theorem runSteps_cons {st : State Nat width} {cfg : Config Nat width}
    (hstep : step setting code st = some cfg)
    (hrest : ∃ fuel, runSteps setting code fuel cfg = some (.returned out)) :
    ∃ fuel', runSteps setting code fuel' (.running st) = some (.returned out) := by
  obtain ⟨fuel, h⟩ := hrest
  exact ⟨fuel + 1, by simp [runSteps, hstep, h]⟩

end RunStepsHelpers

/-- A loop `lp` embedded between surrounding slices `pre` and `post`. All fields are data. -/
public structure LoopSlice where
  /-- instructions preceding the loop -/
  pre : List (Instr Nat)
  /-- constant-bound loop being unrolled -/
  lp : Loop
  /-- instructions following the loop, starting at `lp.lExit` -/
  post : List (Instr Nat)

/-- The full original code obtained by splicing `s.lp` between `s.pre` and `s.post`. -/
@[expose]
public def LoopSlice.code (s : LoopSlice) : List (Instr Nat) :=
  s.pre ++ s.lp.toInstrs ++ s.post

/-- Program counter of the loop header inside `s.code`. -/
public abbrev LoopSlice.headPc (s : LoopSlice) : Nat :=
  s.pre.length + s.lp.initInstrs.length

/-- Program counter of the start of `s.lp.body` inside `s.code`. -/
public abbrev LoopSlice.bodyPc (s : LoopSlice) : Nat :=
  s.headPc + s.lp.guardInstrs.length

/-- Static well-formedness and isolation facts for a loop slice `s`. All fields are proofs. -/
public structure LoopValid (width : Nat) (s : LoopSlice) : Prop where
  /-- labels in the original code are unique -/
  nodupOld : (labelsOf s.code).Nodup
  /-- `s.lp` is isolated from `s.pre`, `s.post`, and its own body -/
  safe : LoopSafe width s.pre s.lp s.post
  /-- `s.post` begins with `.label s.lp.lExit` -/
  hasExit : ∃ tail, s.post = .label s.lp.lExit :: tail

private theorem guard_label_notin_init (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) {l : Nat}
    (hl : l ∈ loopLabels s.lp) : l ∉ labelsOf (s.pre ++ s.lp.initInstrs) := by
  have hsub :
    labelsOf s.code =
      labelsOf (s.pre ++ s.lp.initInstrs) ++ labelsOf s.lp.guardInstrs ++
        labelsOf (s.lp.body ++ s.lp.stepInstrs ++ s.post) := by
    simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]
  rw [hsub] at hNodup
  exact not_mem_prefix_of_nodup hNodup (by rwa [labelsOf_guard])

private theorem findLabel_old_head (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lHead = some (s.pre.length + s.lp.initInstrs.length) := by
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lHead) (by simp [loopLabels])
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ s.lp.body ++ s.lp.stepInstrs ++ s.post)
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1]
  simp [Loop.guardInstrs, Backend.findLabel_cons, Backend.labelOf, List.length_append]

private theorem findLabel_old_then (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lThen =
      some
        (s.pre.length + s.lp.initInstrs.length +
          match s.lp.lAfter with
          | some _ => 5
          | none => 4) := by
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lThen) (by simp [loopLabels])
  have hne : s.lp.lHead ≠ s.lp.lThen := by
    have hg : (labelsOf s.lp.guardInstrs).Nodup := by
      simp only [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.nodup_append] at hNodup
      grind
    cases ha : s.lp.lAfter <;>
      simp [Loop.guardInstrs, ha, labelsOf, Opt.CodeSlice.labelsOf, Backend.labelOf] at hg <;>
      grind
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post))
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1, findLabel_append_mem (by simp [labelsOf_guard, loopLabels])]
  cases ha : s.lp.lAfter <;>
    simp [Loop.guardInstrs, findLabel, ha, hne, List.length_append, Nat.add_assoc]

private theorem findLabel_old_exit (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup)
    (hPost : ∃ tail, s.post = .label s.lp.lExit :: tail) :
    findLabel s.code s.lp.lExit = some (s.pre.length + s.lp.toInstrs.length) := by
  obtain ⟨tail, ht⟩ := hPost
  have h1 : s.lp.lExit ∉ labelsOf (s.pre ++ s.lp.toInstrs) := by
    simp only [LoopSlice.code, ht, labelsOf_append, labelsOf_cons, Backend.labelOf,
      List.nodup_append, List.nodup_cons] at hNodup
    exact fun hm => hNodup.2.2 _ (by simpa [labelsOf_append] using hm) _ List.mem_cons_self rfl
  rw [LoopSlice.code, ht, findLabel_append_notin h1]
  simp [findLabel, List.length_append]

/-- A returning execution trace of `s.code` starting from state `st` within `fuel` steps. This is a
mix: `setting`, `fuel`, `st`, and `out` are data, while `ran` is a proof. -/
public structure TraceAt (s : LoopSlice) (width : Nat) where
  /-- execution setting -/
  setting : Setting Nat width
  /-- remaining step budget -/
  fuel : Nat
  /-- current state in `s.code` -/
  st : State Nat width
  /-- expected return value and cost -/
  out : Returned width
  /-- `s.code` terminates with `out` within `fuel` steps -/
  ran : runSteps setting s.code fuel (.running st) = some (.returned out)

/-- Counter and optional bound register invariant for loop `s.lp` at counter value `n`. This is
proof-only evidence. -/
public structure LoopRegs (s : LoopSlice) (width n : Nat) (st : State Nat width) : Prop where
  /-- the loop counter holds `n` -/
  counter : st.vals s.lp.counter = BitVec.ofNat width n
  /-- any bound register holds `s.lp.hi` -/
  bound : ∀ b, s.lp.bound = some b → st.vals b = BitVec.ofNat width s.lp.hi

/-- Outcome of advancing a `TraceAt` trace to `targetPc` while preserving all slots outside `mask`.
This is proof-only evidence. -/
public structure TraceOut {s : LoopSlice} {width : Nat} (tr : TraceAt s width) (mask : List Nat)
    (targetPc fuel₁ : Nat) (st₁ : State Nat width) : Prop where
  /-- remaining fuel strictly decreases -/
  fuelLt : fuel₁ < tr.fuel
  /-- `s.code` still returns `tr.out` from `st₁` -/
  ran : runSteps tr.setting s.code fuel₁ (.running st₁) = some (.returned tr.out)
  /-- `st₁` sits at `targetPc` -/
  pc : st₁.pc = targetPc
  /-- `st₁` agrees with `tr.st` outside `mask` -/
  agree : Agree width mask tr.st st₁

/-- Preconditions for stepping the loop guard at the header with counter value `n`. This is
proof-only evidence. -/
public structure GuardAt (s : LoopSlice) (width n : Nat) (st : State Nat width) : Prop where
  /-- `st` sits at the loop header -/
  pc : st.pc = s.headPc
  /-- `n` fits in `width` bits -/
  nLt : n < 2 ^ width
  /-- counter and bound registers hold `n` and `s.lp.hi` -/
  regs : LoopRegs s width n st

/-- Updating only `pc` preserves `Agree`. -/
private theorem agree_pc {width : Nat} {mask : List Nat} {st : State Nat width} {p : Nat} :
    Agree width mask st { st with pc := p } :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Updating `pc` and one masked slot preserves `Agree`. -/
private theorem agree_setVal {width : Nat} {mask : List Nat} {st : State Nat width} {p d : Nat}
    {v : Word width} (hd : d ∈ mask) :
    Agree width mask st
      { st with
        pc := p, vals := setVal st.vals d v } :=
  ⟨fun x hx => by simp [setVal, show x ≠ d from fun e => hx (by rwa [e])], rfl, rfl, rfl, rfl⟩

/-- Bundled intermediate trace position for stepping through a bounded loop guard or step sequence.
This is a mix: `s`, `tr`, `mask`, `pc`, `fuel`, and `st` are data, while `out` is proof-only
evidence. -/
private structure TraceState (width : Nat) where
  /-- loop slice being executed -/
  s : LoopSlice
  /-- initial returning trace -/
  tr : TraceAt s width
  /-- masked scratch slots -/
  mask : List Nat
  /-- current program counter -/
  pc : Nat
  /-- remaining step budget -/
  fuel : Nat
  /-- current machine state -/
  st : State Nat width
  /-- trace reachability witness to `st` at `pc` -/
  out : TraceOut tr mask pc fuel st

/-- Advance a `TraceState` by one running step that preserves `Agree`. -/
private theorem TraceState.thenStep {width : Nat} (ts : TraceState width) {st' : State Nat width}
    (hstep : step ts.tr.setting ts.s.code ts.st = some (.running st'))
    (hag : Agree width ts.mask ts.st st') : ∃ f', TraceOut ts.tr ts.mask st'.pc f' st' := by
  obtain ⟨f', hlt, hr⟩ := runSteps_step hstep ts.out.ran
  exact ⟨f', Nat.lt_trans hlt ts.out.fuelLt, hr, rfl, ts.out.agree.trans hag⟩

/-- Advance a `TraceState` by one label instruction at `ts.pc`. -/
private theorem TraceState.thenLabel {width l : Nat} (ts : TraceState width)
    (hat : ts.s.code[ts.pc]? = some (.label l)) :
    ∃ f', TraceOut ts.tr ts.mask (ts.pc + 1) f' { ts.st with pc := ts.pc + 1 } := by
  have hs := Backend.step_label ts.tr.setting (state := ts.st) (by rwa [ts.out.pc])
  dsimp only [State.next] at hs
  rw [ts.out.pc] at hs
  exact ts.thenStep hs agree_pc

/-- Running `s.lp.initInstrs` advances `pc` to the loop header and initializes counter and bound. -/
public theorem runInit {width : Nat} {s : LoopSlice} (hSafe : LoopSafe width s.pre s.lp s.post)
    (tr : TraceAt s width) (hpc : tr.st.pc = s.pre.length) :
    ∃ fuel₁ st₁, TraceOut tr (scratch s.lp) s.headPc fuel₁ st₁ ∧ LoopRegs s width s.lp.lo st₁ := by
  cases hb : s.lp.bound with
  | none =>
    have hat : s.code[tr.st.pc]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov tr.setting hat) tr.ran
    exact
      ⟨f1, _,
        ⟨hlt1, hr1, by simp [hpc, LoopSlice.headPc, Loop.initInstrs, hb],
          agree_setVal (by simp [scratch])⟩,
        ⟨by simp [setVal, Operand.eval], fun _ h => nomatch hb.symm.trans h⟩⟩
  | some
    b =>
    have hat0 : s.code[tr.st.pc]? = some (.mov b (.imm s.lp.hi)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov tr.setting hat0) tr.ran
    have hat1 : s.code[tr.st.pc + 1]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f2, out2⟩ :=
      TraceState.thenStep
        ⟨s, tr, scratch s.lp, tr.st.pc + 1, f1, _,
          ⟨hlt1, hr1, rfl, agree_setVal (by simp [scratch, guardRegs, hb])⟩⟩
        (Backend.step_mov tr.setting hat1) (agree_setVal (by simp [scratch]))
    exact
      ⟨f2, _,
        ⟨out2.fuelLt, out2.ran, by simp [hpc, LoopSlice.headPc, Loop.initInstrs, hb], out2.agree⟩,
        ⟨by simp [setVal, Operand.eval], fun _ h => by
          cases Option.some.inj (hb.symm.trans h)
          simp [setVal, (hSafe.boundNe b hb).1, Operand.eval]⟩⟩

/-- Running `s.lp.stepInstrs` increments the counter and jumps back to `s.lp.lHead`. -/
public theorem runStepToHead {width k : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width) (hpc : tr.st.pc = s.bodyPc + s.lp.body.length)
    (regs : LoopRegs s width (s.lp.lo + k) tr.st) :
    ∃ fuel₁ st₁,
      TraceOut tr (scratch s.lp) s.headPc fuel₁ st₁ ∧ LoopRegs s width (s.lp.lo + (k + 1)) st₁ := by
  let pfx := s.pre ++ s.lp.initInstrs ++ s.lp.guardInstrs ++ s.lp.body
  have hpfx : tr.st.pc = pfx.length := by simpa [pfx, List.length_append, Nat.add_assoc] using hpc
  have hcode : s.code = pfx ++ s.lp.stepInstrs ++ s.post := by
    simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]
  have hat0 : s.code[tr.st.pc]? = some (.bin s.lp.counter .add (.loc s.lp.counter) (.imm 1)) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 0) (by simp [Loop.stepInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_bin tr.setting hat0) tr.ran
  let stMid : State Nat width :=
    { tr.st with
      pc := tr.st.pc + 1
      vals :=
        setVal tr.st.vals s.lp.counter
          (Flat.BinOp.add.eval (Operand.eval tr.st.vals (.loc s.lp.counter))
            (Operand.eval tr.st.vals (.imm 1))) }
  let ts1 : TraceState width :=
    ⟨s, tr, scratch s.lp, tr.st.pc + 1, f1, stMid,
      ⟨hlt1, by simpa [stMid, State.next] using hr1, rfl, agree_setVal (by simp [scratch])⟩⟩
  have hat1 : s.code[tr.st.pc + 1]? = some (.jmp s.lp.lHead) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 1) (by simp [Loop.stepInstrs])
  have hst1 := Backend.step_jmp tr.setting (state := stMid) hat1
  rw [State.jump, findLabel_old_head s valid.nodupOld] at hst1
  obtain ⟨f2, out2⟩ := ts1.thenStep hst1 agree_pc
  exact
    ⟨f2, _, out2,
      ⟨by
        simp [stMid, setVal, Flat.BinOp.eval, Operand.eval, regs.counter, ← BitVec.ofNat_add,
          Nat.add_assoc],
        fun b hb => by simp [stMid, setVal, (valid.safe.boundNe b hb).1, regs.bound b hb]⟩⟩

private theorem code_get_guard (s : LoopSlice) {k : Nat} {instr : Instr Nat}
    (hi : s.lp.guardInstrs[k]? = some instr) : s.code[s.headPc + k]? = some instr := by
  let pfx := s.pre ++ s.lp.initInstrs
  rw [show s.headPc = pfx.length by simp [pfx, List.length_append],
    show s.code = pfx ++ s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post) by
      simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]]
  exact (getElem?_mid pfx s.lp.guardInstrs _ (List.getElem?_eq_some_iff.mp hi).1).trans hi

/-- Intermediate outcome after stepping the header label and guard comparison. This is proof-only
evidence. -/
private structure GuardTestOut {width n : Nat} {s : LoopSlice} (tr : TraceAt s width) (fuel₂ : Nat)
    (st₂ : State Nat width) : Prop where
  /-- trace advance to the conditional jump instruction -/
  trace : TraceOut tr (guardRegs s.lp) (s.headPc + 2) fuel₂ st₂
  /-- counter and bound registers are unchanged -/
  regs : LoopRegs s width n st₂
  /-- the unsigned comparison matches `decide (n < s.lp.hi)` -/
  cmpEval :
    Cmp.eval .ult (Operand.eval st₂.vals (.loc s.lp.counter)) (Operand.eval st₂.vals s.lp.boundOp) =
      decide (n < s.lp.hi)

private theorem runGuard_test {width n : Nat} {s : LoopSlice}
    (hSafe : LoopSafe width s.pre s.lp s.post) (tr : TraceAt s width)
    (atHead : GuardAt s width n tr.st) : ∃ f2 st2, GuardTestOut (n := n) tr f2 st2 := by
  have hat0 : s.code[tr.st.pc]? = some (.label s.lp.lHead) := by
    rw [atHead.pc]
    simpa using code_get_guard s (k := 0) (by simp [Loop.guardInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_label tr.setting hat0) tr.ran
  have hat1 : s.code[s.headPc + 1]? = some (.bin s.lp.test .ult (.loc s.lp.counter) s.lp.boundOp) :=
    code_get_guard s (k := 1) (by simp [Loop.guardInstrs])
  obtain ⟨f2, out2⟩ :=
    TraceState.thenStep
      ⟨s, tr, guardRegs s.lp, s.headPc + 1, f1, _, ⟨hlt1, hr1, by simp [atHead.pc], agree_pc⟩⟩
      (Backend.step_bin tr.setting (by simpa only [atHead.pc] using hat1))
      (agree_setVal (by simp [guardRegs]))
  have hc2 : ∀ v, setVal tr.st.vals s.lp.test v s.lp.counter = BitVec.ofNat width n := fun _ => by
    simp [setVal, hSafe.counterNeTest, atHead.regs.counter]
  have hb2 :
    ∀ v b, s.lp.bound = some b → setVal tr.st.vals s.lp.test v b = BitVec.ofNat width s.lp.hi :=
    fun _ b hbeq => by simp [setVal, (hSafe.boundNe b hbeq).2, atHead.regs.bound b hbeq]
  refine ⟨f2, _, ⟨out2.fuelLt, out2.ran, by simp [atHead.pc], out2.agree⟩, ⟨hc2 _, hb2 _⟩, ?_⟩
  have hbo :
    ∀ v, Operand.eval (setVal tr.st.vals s.lp.test v) s.lp.boundOp = BitVec.ofNat width s.lp.hi :=
    fun v => by cases hlp : s.lp.bound <;> simp [Loop.boundOp, hlp, Operand.eval, hb2 v]
  dsimp only
  rw [hbo]
  simp only [Operand.eval, hc2, Cmp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt atHead.nLt,
    Nat.mod_eq_of_lt hSafe.hiLt]

/-- Step the guard `jcmp` after `GuardTestOut`, returning the branch outcome for `n < s.lp.hi`. -/
private theorem GuardTestOut.stepJcmp {width n f2 : Nat} {s : LoopSlice} {tr : TraceAt s width}
    {st2 : State Nat width} (t : GuardTestOut (n := n) tr f2 st2) :
    step tr.setting s.code st2 =
      if decide (n < s.lp.hi) = true then st2.jump s.code s.lp.lThen
      else some (st2.next st2.vals) := by
  have hjcmp :=
    Backend.step_jcmp tr.setting (state := st2)
      (by
        rw [t.trace.pc]
        exact
          code_get_guard s (k := 2) (instr :=
            .jcmp .ult (.loc s.lp.counter) s.lp.boundOp s.lp.lThen) (by simp [Loop.guardInstrs]))
  rwa [t.cmpEval] at hjcmp

/-- When `n < s.lp.hi`, running the guard enters the start of `s.lp.body`. -/
public theorem runGuard_enter {width n : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width) (atHead : GuardAt s width n tr.st) (hlt : n < s.lp.hi) :
    ∃ fuel₁ st₁, TraceOut tr (guardRegs s.lp) s.bodyPc fuel₁ st₁ ∧ LoopRegs s width n st₁ := by
  obtain ⟨f2, st2, testOut⟩ := runGuard_test valid.safe tr atHead
  have hjcmp := testOut.stepJcmp
  simp only [decide_eq_true hlt, ↓reduceIte, State.jump,
    findLabel_old_then s valid.nodupOld] at hjcmp
  obtain ⟨f3, out3⟩ :=
    TraceState.thenStep ⟨s, tr, guardRegs s.lp, s.headPc + 2, f2, st2, testOut.trace⟩ hjcmp agree_pc
  let off :=
    match s.lp.lAfter with
    | none => 4
    | some _ => 5
  obtain ⟨f4, out4⟩ :=
    TraceState.thenLabel ⟨s, tr, guardRegs s.lp, _, f3, _, out3⟩
      (by
        dsimp only
        have :=
          code_get_guard s (k := off) (instr := .label s.lp.lThen)
            (by cases hla : s.lp.lAfter <;> simp [off, Loop.guardInstrs, hla])
        cases hla : s.lp.lAfter <;> simpa [off, hla] using this)
  cases hla : s.lp.lAfter with
  | none =>
    exact
      ⟨f4, _,
        ⟨out4.fuelLt, out4.ran, by simp [LoopSlice.bodyPc, LoopSlice.headPc, Loop.guardInstrs, hla],
          out4.agree⟩,
        ⟨testOut.regs.counter, testOut.regs.bound⟩⟩
  | some
    la =>
    obtain ⟨f5, out5⟩ :=
      TraceState.thenLabel ⟨s, tr, guardRegs s.lp, _, f4, _, out4⟩
        (by
          simpa [off, hla] using
            code_get_guard s (k := 6) (instr := .label la) (by simp [Loop.guardInstrs, hla]))
    exact
      ⟨f5, _,
        ⟨out5.fuelLt, out5.ran, by simp [LoopSlice.bodyPc, LoopSlice.headPc, Loop.guardInstrs, hla],
          out5.agree⟩,
        ⟨testOut.regs.counter, testOut.regs.bound⟩⟩

/-- When `¬ n < s.lp.hi`, running the guard jumps directly to `s.lp.lExit`. -/
public theorem runGuard_exit {width n : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width) (atHead : GuardAt s width n tr.st) (hnlt : ¬n < s.lp.hi) :
    ∃ fuel₁ st₁, TraceOut tr (scratch s.lp) (s.pre.length + s.lp.toInstrs.length) fuel₁ st₁ := by
  obtain ⟨f2, st2, testOut⟩ := runGuard_test valid.safe tr atHead
  have hjcmp := testOut.stepJcmp
  simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte] at hjcmp
  obtain ⟨f3, out3⟩ :=
    TraceState.thenStep ⟨s, tr, guardRegs s.lp, s.headPc + 2, f2, st2, testOut.trace⟩ hjcmp agree_pc
  have hjmp :=
    Backend.step_jmp tr.setting (state := { st2 with pc := st2.pc + 1 })
      (by
        rw [testOut.trace.pc]
        exact code_get_guard s (k := 3) (instr := .jmp s.lp.lExit) (by simp [Loop.guardInstrs]))
  rw [State.jump, findLabel_old_exit s valid.nodupOld valid.hasExit] at hjmp
  obtain ⟨f4, out4⟩ := TraceState.thenStep ⟨s, tr, guardRegs s.lp, _, f3, _, out3⟩ hjmp agree_pc
  exact
    ⟨f4, _, out4.fuelLt, out4.ran, out4.pc,
      MaskAgree.mono (fun _ hx => List.mem_cons_of_mem _ hx) out4.agree⟩

end Millipede.Backend.Unroll
