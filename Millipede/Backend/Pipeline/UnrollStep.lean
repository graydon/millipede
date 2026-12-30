module

public import Millipede.Backend.Pipeline.UnrollCore

/-!
# Loop unrolling: bounded guard and loop-step traces

`UnrollStep` provides loop label-lookup lemmas, the state-agreement abbreviation `Agree`, and
bounded trace lemmas (`runInit`, `runStepToHead`, `runGuard_enter`, `runGuard_exit`) for a
constant-bound loop. Single-step lockstep simulation is delegated directly to
`Opt.LiveRelCtx.ofId` and `Opt.LiveRelCtx.step_id`.
-/

namespace Millipede.Backend.Unroll

open Millipede.Lin Millipede.Backend.Opt.CodeSlice

/-! ## Loop labels and state agreement -/

/-- Loop initialization instructions define no labels. -/
private theorem labelsOf_init (lp : Loop) : labelsOf lp.initInstrs = [] := by
  cases h : lp.bound <;> simp [Loop.initInstrs, h, labelsOf_cons, labelsOf_nil, Backend.labelOf]

/-- Loop guard instructions define exactly `loopLabels lp`. -/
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

-- word width in bits
variable {width : Nat}
-- execution setting
variable {setting : Setting Nat width}
-- instruction list being executed
variable {code : List (Instr Nat)}
-- expected returned value and cost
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

/-- Static well-formedness and isolation facts for a loop slice `s`. All fields are proofs. -/
public structure LoopValid (width : Nat) (s : LoopSlice) : Prop where
  /-- labels in the original code are unique -/
  nodupOld : (labelsOf s.code).Nodup
  /-- `s.lp` is isolated from `s.pre`, `s.post`, and its own body -/
  safe : LoopSafe width s.pre s.lp s.post
  /-- `s.post` begins with `.label s.lp.lExit` -/
  hasExit : ∃ tail, s.post = .label s.lp.lExit :: tail

/-- Guard labels of `s.lp` do not appear before the guard in `s.pre ++ s.lp.initInstrs`. -/
private theorem guard_label_notin_init (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) {l : Nat}
    (hl : l ∈ loopLabels s.lp) : l ∉ labelsOf (s.pre ++ s.lp.initInstrs) := by
  have hsub :
    labelsOf s.code =
      labelsOf (s.pre ++ s.lp.initInstrs) ++ labelsOf s.lp.guardInstrs ++
        labelsOf (s.lp.body ++ s.lp.stepInstrs ++ s.post) := by
    simp [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.append_assoc]
  rw [hsub] at hNodup
  exact
    not_mem_prefix_of_nodup hNodup
      (by
        rw [labelsOf_guard]
        exact hl)

/-- The header label `s.lp.lHead` resolves to `s.pre.length + s.lp.initInstrs.length` in `s.code`. -/
private theorem findLabel_old_head (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lHead = some (s.pre.length + s.lp.initInstrs.length) := by
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lHead) (by simp [loopLabels])
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ s.lp.body ++ s.lp.stepInstrs ++ s.post)
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1]
  simp [Loop.guardInstrs, Backend.findLabel_cons, Backend.labelOf, List.length_append]

/-- The body-entry label `s.lp.lThen` resolves to its guard offset in `s.code`. -/
private theorem findLabel_old_then (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup) :
    findLabel s.code s.lp.lThen =
      some
        (s.pre.length + s.lp.initInstrs.length +
          (match s.lp.lAfter with
          | some _ => 5
          | none => 4)) := by
  have h1 := guard_label_notin_init s hNodup (l := s.lp.lThen) (by simp [loopLabels])
  have hne : s.lp.lHead ≠ s.lp.lThen := by
    have hg : (labelsOf s.lp.guardInstrs).Nodup := by
      simp only [LoopSlice.code, Loop.toInstrs, labelsOf_append, List.nodup_append] at hNodup
      grind
    cases ha : s.lp.lAfter <;>
      simp [Loop.guardInstrs, ha, labelsOf, Opt.CodeSlice.labelsOf, Backend.labelOf] at hg
    · exact Ne.symm hg.1
    · exact Ne.symm hg.1.1
  rw [show
      s.code =
        (s.pre ++ s.lp.initInstrs) ++ (s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post))
      by simp [LoopSlice.code, Loop.toInstrs, List.append_assoc],
    findLabel_append_notin h1, findLabel_append_mem (by simp [labelsOf_guard, loopLabels])]
  cases ha : s.lp.lAfter <;>
    simp [Loop.guardInstrs, findLabel, ha, hne, List.length_append, Nat.add_assoc]

/-- The exit label `s.lp.lExit` resolves to `s.pre.length + s.lp.toInstrs.length` in `s.code`. -/
private theorem findLabel_old_exit (s : LoopSlice) (hNodup : (labelsOf s.code).Nodup)
    (hPost : ∃ tail, s.post = .label s.lp.lExit :: tail) :
    findLabel s.code s.lp.lExit = some (s.pre.length + s.lp.toInstrs.length) := by
  cases s with
  | mk pre lp post =>
    dsimp only at hPost
    obtain ⟨tail, rfl⟩ := hPost
    have h1 : lp.lExit ∉ labelsOf (pre ++ lp.toInstrs) := by
      simp only [LoopSlice.code, labelsOf_append, labelsOf_cons, Backend.labelOf, List.nodup_append,
        List.nodup_cons] at hNodup
      exact fun hm => hNodup.2.2 _ (by simpa [labelsOf_append] using hm) _ List.mem_cons_self rfl
    rw [LoopSlice.code, findLabel_append_notin h1]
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
  pc : st.pc = s.pre.length + s.lp.initInstrs.length
  /-- `n` fits in `width` bits -/
  nLt : n < 2 ^ width
  /-- counter and bound registers hold `n` and `s.lp.hi` -/
  regs : LoopRegs s width n st

/-- Running `s.lp.initInstrs` advances `pc` to the loop header and initializes counter and bound. -/
public theorem runInit {width : Nat} {s : LoopSlice} (hSafe : LoopSafe width s.pre s.lp s.post)
    (tr : TraceAt s width) (hpc : tr.st.pc = s.pre.length) :
    ∃ fuel₁ st₁,
      TraceOut tr (scratch s.lp) (s.pre.length + s.lp.initInstrs.length) fuel₁ st₁ ∧
        LoopRegs s width s.lp.lo st₁ := by
  let goal := tr.setting
  cases hb : s.lp.bound with
  | none =>
    have hat : s.code[tr.st.pc]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov goal hat) tr.ran
    exact
      ⟨f1, _,
        ⟨hlt1, hr1, by simp [hpc, Loop.initInstrs, hb],
          ⟨fun x hx => by
            simp [setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e])], rfl, rfl,
            rfl, rfl⟩⟩,
        ⟨by simp [setVal, Operand.eval], fun _ h => nomatch hb.symm.trans h⟩⟩
  | some b =>
    have hbne := hSafe.boundNe b hb
    have hat0 : s.code[tr.st.pc]? = some (.mov b (.imm s.lp.hi)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_mov goal hat0) tr.ran
    have hat1 : s.code[tr.st.pc + 1]? = some (.mov s.lp.counter (.imm s.lp.lo)) := by
      simp [hpc, LoopSlice.code, Loop.toInstrs, Loop.initInstrs, hb, List.append_assoc]
    obtain ⟨f2, hlt2, hr2⟩ := runSteps_step (Backend.step_mov goal hat1) hr1
    exact
      ⟨f2, _,
        ⟨Nat.lt_trans hlt2 hlt1, hr2, by simp [hpc, Loop.initInstrs, hb],
          ⟨fun x hx => by
            simp [setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e]),
              show x ≠ b from fun e => hx (by simp [scratch, guardRegs, hb, e])],
            rfl, rfl, rfl, rfl⟩⟩,
        ⟨by simp [setVal, Operand.eval], fun _ h => by
          cases Option.some.inj (hb.symm.trans h)
          simp [setVal, hbne.1, Operand.eval]⟩⟩

/-- Running `s.lp.stepInstrs` increments the counter and jumps back to `s.lp.lHead`. -/
public theorem runStepToHead {width k : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width)
    (hpc :
      tr.st.pc = s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length + s.lp.body.length)
    (regs : LoopRegs s width (s.lp.lo + k) tr.st) :
    ∃ fuel₁ st₁,
      TraceOut tr (scratch s.lp) (s.pre.length + s.lp.initInstrs.length) fuel₁ st₁ ∧
        LoopRegs s width (s.lp.lo + (k + 1)) st₁ := by
  let pfx := s.pre ++ s.lp.initInstrs ++ s.lp.guardInstrs ++ s.lp.body
  have hpfx : tr.st.pc = pfx.length := by simpa [pfx, List.length_append, Nat.add_assoc] using hpc
  have hcode : s.code = pfx ++ s.lp.stepInstrs ++ s.post := by
    simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]
  have hat0 : s.code[tr.st.pc]? = some (.bin s.lp.counter .add (.loc s.lp.counter) (.imm 1)) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 0) (by simp [Loop.stepInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_bin tr.setting hat0) tr.ran
  have hat1 : s.code[tr.st.pc + 1]? = some (.jmp s.lp.lHead) := by
    rw [hcode, hpfx]
    exact getElem?_mid pfx s.lp.stepInstrs s.post (i := 1) (by simp [Loop.stepInstrs])
  let nextVal :=
    Flat.BinOp.add.eval (Operand.eval tr.st.vals (.loc s.lp.counter))
      (Operand.eval tr.st.vals (.imm 1))
  let stMid : State Nat width :=
    { tr.st with
      pc := tr.st.pc + 1, vals := setVal tr.st.vals s.lp.counter nextVal }
  have hst1 := Backend.step_jmp tr.setting (state := stMid) hat1
  rw [State.jump, findLabel_old_head s valid.nodupOld] at hst1
  obtain ⟨f2, hlt2, hr2⟩ := runSteps_step hst1 (by simpa [stMid, State.next] using hr1)
  exact
    ⟨f2, _,
      ⟨Nat.lt_trans hlt2 hlt1, hr2, rfl,
        ⟨fun x hx => by
          simp [stMid, setVal, show x ≠ s.lp.counter from fun e => hx (by simp [scratch, e])], rfl,
          rfl, rfl, rfl⟩⟩,
      ⟨by
        simp [stMid, nextVal, setVal, Flat.BinOp.eval, Operand.eval, regs.counter,
          ← BitVec.ofNat_add, Nat.add_assoc],
        fun b hb => by simp [stMid, setVal, (valid.safe.boundNe b hb).1, regs.bound b hb]⟩⟩

/-- Fetch instruction `k` of `s.lp.guardInstrs` from `s.code`. -/
private theorem code_get_guard (s : LoopSlice) {k : Nat} {instr : Instr Nat}
    (hk : k < s.lp.guardInstrs.length) (hi : s.lp.guardInstrs[k]? = some instr) :
    s.code[s.pre.length + s.lp.initInstrs.length + k]? = some instr := by
  let pfx := s.pre ++ s.lp.initInstrs
  have hpfx : pfx.length = s.pre.length + s.lp.initInstrs.length := by
    simp [pfx, List.length_append]
  rw [← hpfx,
    show s.code = pfx ++ s.lp.guardInstrs ++ (s.lp.body ++ s.lp.stepInstrs ++ s.post) by
      simp [LoopSlice.code, pfx, Loop.toInstrs, List.append_assoc]]
  exact (getElem?_mid pfx s.lp.guardInstrs _ hk).trans hi

/-- Intermediate outcome after stepping the header label and guard comparison. This is proof-only
evidence. -/
private structure GuardTestOut {width n : Nat} {s : LoopSlice} (tr : TraceAt s width) (fuel₂ : Nat)
    (st₂ : State Nat width) : Prop where
  /-- trace advance to the conditional jump instruction -/
  trace : TraceOut tr (guardRegs s.lp) (s.pre.length + s.lp.initInstrs.length + 2) fuel₂ st₂
  /-- counter and bound registers are unchanged -/
  regs : LoopRegs s width n st₂
  /-- the unsigned comparison matches `decide (n < s.lp.hi)` -/
  cmpEval :
    Cmp.eval .ult (Operand.eval st₂.vals (.loc s.lp.counter)) (Operand.eval st₂.vals s.lp.boundOp) =
      decide (n < s.lp.hi)

/-- Execute the `label` and `ult` test instructions that begin `s.lp.guardInstrs`. -/
private theorem runGuard_test {width n : Nat} {s : LoopSlice}
    (hSafe : LoopSafe width s.pre s.lp s.post) (tr : TraceAt s width)
    (atHead : GuardAt s width n tr.st) : ∃ f2 st2, GuardTestOut (n := n) tr f2 st2 := by
  have hat0 : s.code[tr.st.pc]? = some (.label s.lp.lHead) := by
    rw [atHead.pc]
    simpa using code_get_guard s (k := 0) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  obtain ⟨f1, hlt1, hr1⟩ := runSteps_step (Backend.step_label tr.setting hat0) tr.ran
  let st1 : State Nat width := { tr.st with pc := tr.st.pc + 1 }
  have hat1 : s.code[st1.pc]? = some (.bin s.lp.test .ult (.loc s.lp.counter) s.lp.boundOp) := by
    rw [show st1.pc = s.pre.length + s.lp.initInstrs.length + 1 by simp [st1, atHead.pc]]
    exact code_get_guard s (k := 1) (by simp [Loop.guardInstrs]) (by simp [Loop.guardInstrs])
  obtain ⟨f2, hlt2, hr2⟩ :=
    runSteps_step (Backend.step_bin tr.setting hat1) (by simpa [st1, State.next] using hr1)
  let testVal :=
    Flat.BinOp.ult.eval (Operand.eval st1.vals (.loc s.lp.counter))
      (Operand.eval st1.vals s.lp.boundOp)
  let st2 : State Nat width :=
    { st1 with
      pc := st1.pc + 1, vals := setVal st1.vals s.lp.test testVal }
  have hc2 : st2.vals s.lp.counter = BitVec.ofNat width n := by
    simp [st2, st1, setVal, hSafe.counterNeTest, atHead.regs.counter]
  have hb2 : ∀ b, s.lp.bound = some b → st2.vals b = BitVec.ofNat width s.lp.hi := fun b hbeq => by
    simp [st2, st1, setVal, (hSafe.boundNe b hbeq).2, atHead.regs.bound b hbeq]
  have hbo : Operand.eval st2.vals s.lp.boundOp = BitVec.ofNat width s.lp.hi := by
    cases hlp : s.lp.bound <;> simp [Loop.boundOp, hlp, Operand.eval, hb2]
  exact
    ⟨f2, st2,
      ⟨Nat.lt_trans hlt2 hlt1, by simpa [st2, State.next] using hr2, by simp [st2, st1, atHead.pc],
        ⟨fun x hx => by
          simp [st2, st1, setVal, show x ≠ s.lp.test from fun e => hx (by simp [guardRegs, e])],
          rfl, rfl, rfl, rfl⟩⟩,
      ⟨hc2, hb2⟩, by
      rw [hbo]
      simp [Operand.eval, hc2, Cmp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt atHead.nLt,
        Nat.mod_eq_of_lt hSafe.hiLt]⟩

/-- When `n < s.lp.hi`, running the guard enters the start of `s.lp.body`. -/
public theorem runGuard_enter {width n : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width) (atHead : GuardAt s width n tr.st) (hlt : n < s.lp.hi) :
    ∃ fuel₁ st₁,
      TraceOut tr (guardRegs s.lp) (s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length)
          fuel₁ st₁ ∧
        LoopRegs s width n st₁ := by
  obtain ⟨f2, st2, testOut⟩ := runGuard_test valid.safe tr atHead
  have hjcmp :=
    Backend.step_jcmp tr.setting
      (by
        rw [testOut.trace.pc]
        exact
          code_get_guard s (k := 2) (instr :=
            .jcmp .ult (.loc s.lp.counter) s.lp.boundOp s.lp.lThen) (by simp [Loop.guardInstrs])
            (by simp [Loop.guardInstrs]))
  rw [testOut.cmpEval] at hjcmp
  simp only [decide_eq_true hlt, ↓reduceIte, State.jump,
    findLabel_old_then s valid.nodupOld] at hjcmp
  obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp testOut.trace.ran
  let off :=
    match s.lp.lAfter with
    | none => 4
    | some _ => 5
  let st3 : State Nat width := { st2 with pc := s.pre.length + s.lp.initInstrs.length + off }
  obtain ⟨f4, hlt4, hr4⟩ :=
    runSteps_step
      (Backend.step_label tr.setting (state := st3)
        (code_get_guard s (k := off) (instr := .label s.lp.lThen)
          (by cases hla : s.lp.lAfter <;> simp [off, Loop.guardInstrs, hla])
          (by cases hla : s.lp.lAfter <;> simp [off, Loop.guardInstrs, hla])))
      (by cases hla : s.lp.lAfter <;> simpa [st3, off, hla] using hr3)
  have mkOut :
    ∀ {f st},
      f < f2 →
        runSteps tr.setting s.code f (.running st) = some (.returned tr.out) →
        st = { st2 with pc := s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length } →
        TraceOut tr (guardRegs s.lp)
            (s.pre.length + s.lp.initInstrs.length + s.lp.guardInstrs.length) f st ∧
          LoopRegs s width n st :=
    fun {f st} hflt hran hst => by
    subst hst
    exact
      ⟨⟨Nat.lt_trans hflt testOut.trace.fuelLt, hran, rfl,
          ⟨testOut.trace.agree.vals, testOut.trace.agree.mem, testOut.trace.agree.world,
            testOut.trace.agree.cost, testOut.trace.agree.calls⟩⟩,
        ⟨testOut.regs.counter, testOut.regs.bound⟩⟩
  cases hla : s.lp.lAfter with
  | none =>
    exact ⟨f4, _, mkOut (Nat.lt_trans hlt4 hlt3) hr4 (by simp [st3, off, Loop.guardInstrs, hla])⟩
  | some la =>
    let st4 : State Nat width := { st3 with pc := st3.pc + 1 }
    obtain ⟨f5, hlt5, hr5⟩ :=
      runSteps_step
        (Backend.step_label tr.setting
          (by
            rw [show st4.pc = s.pre.length + s.lp.initInstrs.length + 6 by
                simp [st4, st3, off, hla]]
            exact
              code_get_guard s (k := 6) (instr := .label la) (by simp [Loop.guardInstrs, hla])
                (by simp [Loop.guardInstrs, hla])))
        (by simpa [st4, State.next] using hr4)
    exact
      ⟨f5, _,
        mkOut (Nat.lt_trans hlt5 (Nat.lt_trans hlt4 hlt3)) hr5
          (by simp [st4, st3, off, Loop.guardInstrs, hla])⟩

/-- When `¬ n < s.lp.hi`, running the guard jumps directly to `s.lp.lExit`. -/
public theorem runGuard_exit {width n : Nat} {s : LoopSlice} (valid : LoopValid width s)
    (tr : TraceAt s width) (atHead : GuardAt s width n tr.st) (hnlt : ¬n < s.lp.hi) :
    ∃ fuel₁ st₁, TraceOut tr (scratch s.lp) (s.pre.length + s.lp.toInstrs.length) fuel₁ st₁ := by
  obtain ⟨f2, st2, testOut⟩ := runGuard_test valid.safe tr atHead
  have hjcmp :=
    Backend.step_jcmp tr.setting
      (by
        rw [testOut.trace.pc]
        exact
          code_get_guard s (k := 2) (instr :=
            .jcmp .ult (.loc s.lp.counter) s.lp.boundOp s.lp.lThen) (by simp [Loop.guardInstrs])
            (by simp [Loop.guardInstrs]))
  rw [testOut.cmpEval] at hjcmp
  simp only [decide_eq_false hnlt, Bool.false_eq_true, ↓reduceIte] at hjcmp
  obtain ⟨f3, hlt3, hr3⟩ := runSteps_step hjcmp testOut.trace.ran
  let st3 : State Nat width := { st2 with pc := st2.pc + 1 }
  have hjmp :=
    Backend.step_jmp tr.setting
      (by
        rw [show st3.pc = s.pre.length + s.lp.initInstrs.length + 3 by simp [st3, testOut.trace.pc]]
        exact
          code_get_guard s (k := 3) (instr := .jmp s.lp.lExit) (by simp [Loop.guardInstrs])
            (by simp [Loop.guardInstrs]))
  rw [State.jump, findLabel_old_exit s valid.nodupOld valid.hasExit] at hjmp
  obtain ⟨f4, hlt4, hr4⟩ := runSteps_step hjmp (by simpa [st3, State.next] using hr3)
  exact
    ⟨f4, _, Nat.lt_trans hlt4 (Nat.lt_trans hlt3 testOut.trace.fuelLt), hr4, rfl,
      MaskAgree.mono (fun _ hx => List.mem_cons_of_mem _ hx)
        ⟨testOut.trace.agree.vals, testOut.trace.agree.mem, testOut.trace.agree.world,
          testOut.trace.agree.cost, testOut.trace.agree.calls⟩⟩

end Millipede.Backend.Unroll
