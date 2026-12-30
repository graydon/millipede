module

import Millipede.Compile.LowerSimValueProofs
public import Millipede.Compile.LowerSimControlProofs

/-!
# The simulation of a `match` on numerals

`switch_sim` proves that a `match` on numerals simulates when its arms and its default do. Its
code finds the scrutinee's word and then runs a chain of tests, one per case, each comparing the
word with the case's numeral into a fresh slot and running the case's arm when they are equal.
`cases_ends` follows the chain to the arm Core runs, or to the default, and `branch_ends`
gives that arm's finish from the state after the tests, which change only temporaries.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Arm `k` of a list of arms. -/
@[expose]
public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- Preconditions for a numeral `match` test chain, holding the scrutinee `n` in an allocated
operand with all values and cases below `2 ^ w`. This is proof-only evidence. -/
public structure ChainReady {w : Nat} (alloc : Alloc) (fst : Flat.State w) (op : Flat.Operand)
    (cases : List Nat) (n : Nat) : Prop where
  /-- the word width is nonzero -/
  w_pos : 0 < w
  /-- the operand holds the number -/
  word : op.eval fst.frame = BitVec.ofNat w n
  /-- the operand's slot was allocated before the chain -/
  below : ∀ j, op = .slot j → j < alloc.nextSlot
  /-- the number fits a word -/
  small : n < 2 ^ w
  /-- the cases fit a word -/
  casesSmall : ∀ c ∈ cases, c < 2 ^ w

/-- Inputs for one equality test step in a word-sized switch chain. This is data. -/
public structure ChainStep (w : Nat) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx w
  /-- the allocator state before the test -/
  alloc : Alloc
  /-- the Flat state before the test -/
  fst : Flat.State w
  /-- the scrutinee operand -/
  op : Flat.Operand
  /-- the remaining case numerals -/
  cases : List Nat
  /-- the scrutinee's numeric value -/
  scrutVal : Nat
  /-- the numeral compared in this test -/
  caseVal : Nat
  /-- the fresh slot receiving the comparison result -/
  testSlot : Nat
  /-- the code run when `scrutVal = caseVal` -/
  thenCode : Flat.Stmt
  /-- the code run when `scrutVal ≠ caseVal` -/
  elseCode : Flat.Stmt
  /-- the postcondition satisfied by the chain's outcome -/
  goal : Flat.Outcome w → Prop

/-- Proof obligations for a single test step in a word-sized switch chain. This is proof-only
evidence. -/
public structure ChainTestObligations {w : Nat} (step : ChainStep w) : Prop where
  /-- the test slot is freshly allocated at or above `step.alloc` -/
  above : step.alloc.nextSlot ≤ step.testSlot
  /-- the tested numeral fits in a `w`-bit word -/
  caseSmall : step.caseVal < 2 ^ w
  /-- continuation handling the chosen branch after the test updates only fresh temporaries -/
  next :
    ∀ fst',
      OnlyFresh step.alloc step.fst fst' →
        step.op.eval fst'.frame = BitVec.ofNat w step.scrutVal →
        ∃ o,
          Ends step.ctx (if step.scrutVal = step.caseVal then step.thenCode else step.elseCode) fst'
              o ∧
            step.goal o

/-- One test of a chain compares the scrutinee's number with `step.caseVal` into a fresh slot
`step.testSlot` and runs `step.thenCode` when they are equal and `step.elseCode` otherwise, from a
state that differs only in that slot, where the operand still holds the number. -/
public theorem ChainReady.test {w : Nat} (step : ChainStep w)
    (ready : ChainReady step.alloc step.fst step.op step.cases step.scrutVal)
    (ob : ChainTestObligations step) :
    ∃ o,
      Ends step.ctx
          (.seq (.bin step.testSlot .eq step.op (.imm step.caseVal))
            (.ite (.slot step.testSlot) step.thenCode step.elseCode))
          step.fst o ∧
        step.goal o := by
  let testVal := Flat.BinOp.eval .eq (step.op.eval step.fst.frame) (BitVec.ofNat w step.caseVal)
  let fst₁ : Flat.State w := { step.fst with frame := step.fst.frame.set step.testSlot testVal }
  have fresh : OnlyFresh step.alloc step.fst fst₁ :=
    OnlyFresh.set (fst := step.fst) ob.above testVal
  have wordAfter : step.op.eval fst₁.frame = BitVec.ofNat w step.scrutVal := by
    rw [fresh.operand ready.below, ready.word]
  obtain ⟨o, ends, goal⟩ := ob.next fst₁ fresh wordAfter
  have binReach :
    Reaches step.ctx (.bin step.testSlot .eq step.op (.imm step.caseVal)) step.fst fst₁ :=
    Reaches.bin step.fst step.testSlot .eq step.op (.imm step.caseVal)
  refine ⟨o, Ends.seq_normal binReach ?_, goal⟩
  by_cases same : step.scrutVal = step.caseVal
  · have nonzero : Flat.Operand.eval fst₁.frame (.slot step.testSlot) ≠ 0 := by
      have hwPos := ready.w_pos
      simp [fst₁, testVal, Flat.BinOp.eval, ready.word, same]
      omega
    exact
      Ends.ite_true ⟨step.ctx, .slot step.testSlot, step.thenCode, step.elseCode, fst₁, o⟩ nonzero
        (by simpa [same] using ends)
  · refine Ends.ite_false ?_ (by simpa [same] using ends)
    simp only [fst₁, testVal, Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval,
      ready.word]
    exact
      ite_eq_right_iff.2 fun h =>
        absurd ((ofNat_eq_iff step.scrutVal step.caseVal ready.small ob.caseSmall).1 h) same

/-- Fixed environment shared across the recursive steps of `cases_ends`. This is data. -/
private structure CasesEnv (w : Nat) where
  /-- the Flat execution context -/
  ctx : Flat.Ctx w
  /-- the lowering scope -/
  scope : Scope
  /-- the lowered default branch code -/
  dflt : Flat.Stmt
  /-- the switch destination -/
  dest : Dest
  /-- the outcome predicate to establish -/
  goal : Flat.Outcome w → Prop
  /-- the scrutinee's numeric value -/
  scrutVal : Nat

/-- The chain of tests that `lowerCases` writes runs the arm of the first case equal to the
scrutinee's number, or the default when there is none, from a state that differs from the chain's
first only in temporaries. -/
private theorem cases_ends {w : Nat} (env : CasesEnv w) (op : Flat.Operand) :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerCases env.scope cases arms env.dflt op env.dest m = .ok (code, m') →
        ChainReady m fst op cases env.scrutVal →
        (firstCase cases env.scrutVal = none →
          ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends env.ctx env.dflt fst' o ∧ env.goal o) →
        (∀ k arm m₀ m₀' armCode,
          firstCase cases env.scrutVal = some k →
            armAt arms k = some arm →
            lowerExp env.scope arm env.dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends env.ctx armCode fst' o ∧ env.goal o) →
        ∃ o, Ends env.ctx code fst o ∧ env.goal o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    simp only [lowerCases_cons_cons, testEq] at lowered
    obtain ⟨testRes, midTest, hTest⟩ := simBind_ok lowered
    have hTestP := simFresh_bind_ok hTest.1
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hTestP
    obtain ⟨armCode, afterArm, hArm⟩ := simBind_ok hTest.2
    obtain ⟨othersCode, mOut, hOthers⟩ := simBind_ok hArm.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hOthers.2
    have growsArm := (Alloc.Grows.bump m 1).trans (simGrows_lowerExp hArm.1)
    have gOthers := lowerCases_grows rest env.scope cs env.dflt op env.dest _ _ _ hOthers.1
    refine
      ready.test
        ⟨env.ctx, m, fst, op, c :: cs, env.scrutVal, c, m.nextSlot, armCode, othersCode, env.goal⟩
        ⟨Nat.le_refl _, ready.casesSmall c (by simp), fun fst₁ fresh₁ word => ?_⟩
    by_cases same : env.scrutVal = c
    · simpa [same] using
        armOk 0 arm _ _ armCode (by simp [firstCase, same]) rfl hArm.1 (Alloc.Grows.bump m 1)
          gOthers fst₁ fresh₁
    have rest' : firstCase (c :: cs) env.scrutVal = (firstCase cs env.scrutVal).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      cases_ends env op cs rest afterArm mOut othersCode fst₁ hOthers.1
        ⟨ready.w_pos, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) growsArm.slots,
          ready.small, fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono growsArm.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_) low
            (growsArm.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono growsArm.slots)))
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_nil_cons] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_cons_nil] at lowered

/-- Preconditions for a 32-bit numeral `match` test chain on 64-bit cases, holding the scrutinee's
low and high 32-bit words in allocated operands with values below `2 ^ 64`. This is proof-only
evidence. -/
private structure ChainReadyWide (alloc : Alloc) (fst : Flat.State 32) (lo hi : Flat.Operand)
    (cases : List Nat) (n : Nat) : Prop where
  /-- the low operand holds the low 32 bits -/
  loWord : lo.eval fst.frame = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- the high operand holds the high 32 bits -/
  hiWord : hi.eval fst.frame = BitVec.ofNat 32 (n / 2 ^ 32)
  /-- the operands' slots were allocated before the chain -/
  below : ∀ j, (lo = .slot j ∨ hi = .slot j) → j < alloc.nextSlot
  /-- the number fits 64 bits -/
  small : n < 2 ^ 64
  /-- the cases fit 64 bits -/
  casesSmall : ∀ c ∈ cases, c < 2 ^ 64

/-- Two unequal 64-bit numbers differ in either their low 32 bits or their high 32 bits, so their
word-wise equality conjunction evaluates to zero. -/
private theorem wide_eq_zero_of_ne {n c : Nat} (nSmall : n < 2 ^ 64) (cSmall : c < 2 ^ 64)
    (neq : n ≠ c) :
    Flat.BinOp.eval .band
        (Flat.BinOp.eval .eq (BitVec.ofNat 32 (n % 2 ^ 32)) (BitVec.ofNat 32 (c % 2 ^ 32)))
        (Flat.BinOp.eval .eq (BitVec.ofNat 32 (n / 2 ^ 32)) (BitVec.ofNat 32 (c / 2 ^ 32))) =
      0#32 := by
  have hne : n % 2 ^ 32 ≠ c % 2 ^ 32 ∨ n / 2 ^ 32 ≠ c / 2 ^ 32 := by omega
  simp only [Flat.BinOp.eval]
  rcases hne with hne | hne
  · have hne' : BitVec.ofNat 32 (n % 2 ^ 32) ≠ BitVec.ofNat 32 (c % 2 ^ 32) := fun h =>
      hne
        ((ofNat_eq_iff (n % 2 ^ 32) (c % 2 ^ 32) (Nat.mod_lt _ (by decide))
              (Nat.mod_lt _ (by decide))).1
          h)
    simp [hne']
  · have hne' : BitVec.ofNat 32 (n / 2 ^ 32) ≠ BitVec.ofNat 32 (c / 2 ^ 32) := fun h =>
      hne ((ofNat_eq_iff (n / 2 ^ 32) (c / 2 ^ 32) (by omega) (by omega)).1 h)
    simp [hne']

/-- One wide-case comparison block evaluates `lo == c % 2^32`, `hi == c / 2^32`, and their bitwise
conjunction into three consecutive fresh slots using `FreshPhase.of_isPure`. -/
private theorem wide_test_phase {ctx : Flat.Ctx 32} {m : Alloc} {fst : Flat.State 32}
    {lo hi : Flat.Operand} :
    ∀ {cases : List Nat} {n c : Nat},
      ChainReadyWide m fst lo hi cases n →
        c < 2 ^ 64 →
        FreshPhase ctx m { m with nextSlot := m.nextSlot + 3 }
          (seqs
            [.bin m.nextSlot .eq lo (.imm (c % 2 ^ 32)),
              .bin (m.nextSlot + 1) .eq hi (.imm (c / 2 ^ 32)),
              .bin (m.nextSlot + 2) .band (.slot m.nextSlot) (.slot (m.nextSlot + 1))])
          fst fun fst' =>
          lo.eval fst'.frame = BitVec.ofNat 32 (n % 2 ^ 32) ∧
            hi.eval fst'.frame = BitVec.ofNat 32 (n / 2 ^ 32) ∧
            fst'.frame.slots (m.nextSlot + 2) = if n = c then BitVec.ofNat 32 1 else 0#32 := by
  intro cases n c ready cSmall
  have hWrites :
    ∀
      d ∈
        pureWrites
          (seqs
            [.bin m.nextSlot .eq lo (.imm (c % 2 ^ 32)),
              .bin (m.nextSlot + 1) .eq hi (.imm (c / 2 ^ 32)),
              .bin (m.nextSlot + 2) .band (.slot m.nextSlot) (.slot (m.nextSlot + 1))]),
      m.nextSlot ≤ d := by
    intro d hd
    simp only [seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
    omega
  refine FreshPhase.of_isPure rfl hWrites (Alloc.Grows.bump m 3) ?_
  have hFp :=
    FramePreserved.of_isPure (fp := Footprint.fresh m.nextSlot) (st := fst) (code :=
      seqs
        [.bin m.nextSlot .eq lo (.imm (c % 2 ^ 32)),
          .bin (m.nextSlot + 1) .eq hi (.imm (c / 2 ^ 32)),
          .bin (m.nextSlot + 2) .band (.slot m.nextSlot) (.slot (m.nextSlot + 1))])
      rfl hWrites
  have hSlotOf : ∀ {op : Flat.Operand} {k : Nat}, k ∈ operandSlots op → op = .slot k := by
    intro op k hk
    cases op with
    | imm _ => simp [operandSlots] at hk
    | slot j =>
      simp only [operandSlots, List.mem_singleton] at hk
      rw [hk]
  have hHi₁ : ∀ v, hi.eval (fst.frame.set m.nextSlot v) = hi.eval fst.frame := fun v =>
    operand_eval_set_ne fun k hk hEq => by
      have := ready.below k (.inr (hSlotOf hk))
      omega
  have hLo₃ : lo.eval (runPure fst.frame _) = lo.eval fst.frame :=
    hFp.eval_eq fun k hk => by
      simp only [Footprint.fresh]
      have := ready.below k (.inl (hSlotOf hk))
      omega
  have hHi₃ : hi.eval (runPure fst.frame _) = hi.eval fst.frame :=
    hFp.eval_eq fun k hk => by
      simp only [Footprint.fresh]
      have := ready.below k (.inr (hSlotOf hk))
      omega
  refine ⟨hLo₃.trans ready.loWord, hHi₃.trans ready.hiWord, ?_⟩
  simp only [seqs, runPure, Frame.set_slots, Operand.eval_slot, Operand.eval_imm, ↓reduceIte,
    show m.nextSlot ≠ m.nextSlot + 1 by omega, hHi₁, ready.loWord, ready.hiWord]
  by_cases same : n = c
  · simp [same, Flat.BinOp.eval]
  · simp [same, wide_eq_zero_of_ne ready.small cSmall same]

/-- The chain of tests that `lowerCasesWide` writes runs the matching arm or default. -/
private theorem casesWide_ends (env : CasesEnv 32) (lo hi : Flat.Operand) :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State 32),
      lowerCasesWide env.scope cases arms env.dflt lo hi env.dest m = .ok (code, m') →
        ChainReadyWide m fst lo hi cases env.scrutVal →
        (firstCase cases env.scrutVal = none →
          ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends env.ctx env.dflt fst' o ∧ env.goal o) →
        (∀ k arm m₀ m₀' armCode,
          firstCase cases env.scrutVal = some k →
            armAt arms k = some arm →
            lowerExp env.scope arm env.dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends env.ctx armCode fst' o ∧ env.goal o) →
        ∃ o, Ends env.ctx code fst o ∧ env.goal o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    simp only [lowerCasesWide, testEq] at lowered
    obtain ⟨_, _, hLo⟩ := simBind_ok lowered
    have hLoP := simFresh_bind_ok hLo.1
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hLoP
    obtain ⟨_, _, hHi⟩ := simBind_ok hLo.2
    have hHiP := simFresh_bind_ok hHi.1
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hHiP
    obtain ⟨armCode, afterArm, hArm⟩ := simBind_ok (simFresh_bind_ok hHi.2)
    obtain ⟨othersCode, mOut, hOthers⟩ := simBind_ok hArm.2
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hOthers.2
    have hArm3 :
      lowerExp env.scope arm env.dest { m with nextSlot := m.nextSlot + 3 } =
        .ok (armCode, afterArm) := by
      simpa only [Nat.add_assoc] using hArm.1
    have growsArm := (Alloc.Grows.bump m 3).trans (simGrows_lowerExp hArm3)
    have gOthers := lowerCasesWide_grows rest env.scope cs env.dflt lo hi env.dest _ _ _ hOthers.1
    have hPhase := wide_test_phase (ctx := env.ctx) ready (ready.casesSmall c (by simp))
    obtain ⟨fst₁, r₁⟩ := hPhase
    obtain ⟨loW, hiW, testEqVal⟩ := r₁.post
    have hIte :
      ∃ o, Ends env.ctx (.ite (.slot (m.nextSlot + 2)) armCode othersCode) fst₁ o ∧ env.goal o := by
      by_cases same : env.scrutVal = c
      · obtain ⟨o, ends, goal⟩ :=
          armOk 0 arm _ _ armCode (by simp [firstCase, same]) rfl hArm3 (Alloc.Grows.bump m 3)
            gOthers fst₁ r₁.fresh
        exact
          ⟨o,
            Ends.ite_true ⟨env.ctx, .slot (m.nextSlot + 2), armCode, othersCode, fst₁, o⟩
              (by simp [testEqVal, same]) ends,
            goal⟩
      · have rest' :
          firstCase (c :: cs) env.scrutVal = (firstCase cs env.scrutVal).map (· + 1) := by
          simp [firstCase, Ne.symm same]
        obtain ⟨o, ends, goal⟩ :=
          casesWide_ends env lo hi cs rest afterArm mOut othersCode fst₁ hOthers.1
            ⟨loW, hiW, fun j h => Nat.lt_of_lt_of_le (ready.below j h) growsArm.slots, ready.small,
              fun c' h => ready.casesSmall c' (by simp [h])⟩
            (fun none fst' fresh =>
              dfltOk (by simp [rest', none]) fst' (r₁.fresh.trans (fresh.mono growsArm.slots)))
            (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
              armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_)
                low (growsArm.trans g₀) g₁ fst' (r₁.fresh.trans (fresh.mono growsArm.slots)))
        exact ⟨o, Ends.ite_false (by simp [testEqVal, same]) ends, goal⟩
    obtain ⟨o, hIteEnd, hGoal⟩ := hIte
    refine ⟨o, ?_, hGoal⟩
    have hApp :=
      Ends.seqs_append (xs :=
        [.bin m.nextSlot .eq lo (.imm (c % 2 ^ 32)),
          .bin (m.nextSlot + 1) .eq hi (.imm (c / 2 ^ 32)),
          .bin (m.nextSlot + 2) .band (.slot m.nextSlot) (.slot (m.nextSlot + 1))])
        (ys := [.ite (.slot (m.nextSlot + 2)) armCode othersCode]) r₁.reaches hIteEnd (by simp)
    simpa only [List.cons_append, List.nil_append, Nat.add_assoc] using hApp
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCasesWide] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCasesWide] at lowered

/-! ## Arms -/

/-- Relates arm `k` of `arms` to expression `arm` so evaluation, borrow-checker visits,
simulation, and call targets agree. This is proof-only evidence. -/
public structure ArmAt (arms : ExpList) (k : Nat) (arm : Exp) : Prop where
  /-- it runs as the arm -/
  eval : ∀ ctx st, arms.evalArm ctx k st = arm.eval ctx st
  /-- it is visited as the arm -/
  visit : ∀ ctx st, Borrow.NoAlias.visitArm ctx arms k st = Borrow.NoAlias.visits ctx arm st
  /-- it simulates when the list does -/
  sim : ∀ width, ArmsSim width arms → ExpSim width arm
  /-- its calls are among the list's -/
  calls : ∀ x ∈ callSites arm, x ∈ callSites.armSites arms
  /-- its C calls are among the list's -/
  externs : ∀ x ∈ externSites arm, x ∈ externSites.armSites arms
  /-- its system calls are among the list's -/
  syscalls : ∀ x ∈ syscallSites arm, x ∈ syscallSites.armSites arms

/-- Arm `k` of a list is what `ArmAt` says. -/
public theorem armAt_some :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm → ArmAt arms k arm
  | .cons _ _, 0, _, h => by
    simp only [armAt, Option.some.injEq] at h
    subst h
    exact
      ⟨fun _ _ => rfl, fun _ _ => by simp [Borrow.NoAlias.visitArm], fun _ h => h.1, fun _ m =>
        List.mem_append_left _ m, fun _ m => List.mem_append_left _ m, fun _ m =>
        List.mem_append_left _ m⟩
  | .cons _ rest, k + 1, _, h => by
    have ih := armAt_some (arms := rest) h
    exact
      ⟨ih.eval, fun _ _ => by simp [Borrow.NoAlias.visitArm, ih.visit], fun w h => ih.sim w h.2,
        fun x m => by simp [callSites.armSites, ih.calls x m], fun x m => by
        simp [externSites.armSites, ih.externs x m], fun x m => by
        simp [syscallSites.armSites, ih.syscalls x m]⟩
  | .nil, _, _, h => by simp [armAt] at h

/-- Each arm of a `match` on numerals has a type that is the arms' whenever it is some type. -/
public theorem casesTy_at {ctx : Check.Ctx} :
    ∀ {count : Nat} {arms : ExpList} {ty : Option Ty} {k : Nat} {arm : Exp},
      Check.casesTy ctx count arms = .ok ty →
        armAt arms k = some arm →
        ∃ tk, Check.typeOf ctx arm = .ok tk ∧ ∀ t, tk = some t → ty = some t
  | n + 1, .cons a rest, ty, k, arm, h, at_ => by
    simp only [Check.casesTy] at h
    obtain ⟨ta, ha, hAfterHead⟩ := simExBind_ok h
    obtain ⟨trest, hrest, joined⟩ := simExBind_ok hAfterHead
    have both := join_some joined
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_
      subst at_
      exact ⟨ta, ha, both.1⟩
    | succ k =>
      obtain ⟨tk, typed, same⟩ := casesTy_at (count := n) hrest at_
      exact ⟨tk, typed, fun t ht => both.2 t (same t ht)⟩
  | 0, .nil, _, _, _, _, at_ => by simp [armAt] at at_
  | 0, .cons _ _, _, _, _, h, _ | _ + 1, .nil, _, _, _, h, _ => by simp [Check.casesTy] at h

/-- Each arm of a `match` on numerals passes the borrow checker when the arms do. -/
private theorem borrowCases_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {r : List Borrow.Target},
      Borrow.borrowCases ctx loans live arms = .ok r →
        armAt arms k = some arm → ∃ r', Borrow.borrowExp ctx loans live arm = .ok r'
  | .cons a rest, k, arm, r, h, at_ => by
    simp only [Borrow.borrowCases] at h
    obtain ⟨ra, ha, hAfterHead⟩ := simExBind_ok h
    obtain ⟨rrest, hrest, _⟩ := simExBind_ok hAfterHead
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_
      subst at_
      exact ⟨ra, ha⟩
    | succ k => exact borrowCases_at hrest at_
  | .nil, _, _, _, _, at_ => by simp [armAt] at at_

/-! ## `match` on numerals -/

/-- Typing evidence unpacked from a numeral `match`, recording the scalar scrutinee, unsigned
restriction, in-range cases, typed arms, typed default, and joined result type. This is
proof-only evidence. -/
public structure TypedSwitch (ctx : Check.Ctx) (scrut : Atom) (cases : List Nat) (arms : ExpList)
    (dflt : Exp) (ty : Option Ty) (scalar : Core.Scalar) (armsTy dfltTy : Option Ty) : Prop where
  /-- scrutinee atom has scalar type `scalar` -/
  scrutTy : Check.atomTy ctx scrut = .ok (.scalar scalar)
  /-- scrutinee scalar type is not signed 32-bit -/
  notI32 : scalar ≠ .i32
  /-- every case numeral fits in `scalar` at `ctx.width` -/
  fits : ∀ c ∈ cases, c < scalar.size ctx.width
  /-- switch arms type-check to `armsTy` -/
  armsTyped : Check.casesTy ctx cases.length arms = .ok armsTy
  /-- default branch type-checks to `dfltTy` -/
  dfltTyped : Check.typeOf ctx dflt = .ok dfltTy
  /-- joined arm and default types equal `ty` -/
  joined : Check.join armsTy dfltTy "the arms of a `match`" = .ok ty

/-- Components of a `match` on numerals expression. This is data. -/
public structure SwitchTerm where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the case numerals matched in order -/
  cases : List Nat
  /-- the arm expressions, one per case numeral -/
  arms : ExpList
  /-- the default expression when no case matches -/
  dflt : Exp

/-- The Core expression represented by a `SwitchTerm`. -/
@[expose]
public def SwitchTerm.exp (term : SwitchTerm) : Exp :=
  .switch term.scrut term.cases term.arms term.dflt

/-- Type-checking a numeral `match` produces a `TypedSwitch` witness with a scalar scrutinee,
in-range cases, and arms and default joining into `ty`. -/
public theorem typed_switch {ctx : Check.Ctx} (term : SwitchTerm) {ty : Option Ty}
    (h : Check.typeOf ctx (.switch term.scrut term.cases term.arms term.dflt) = .ok ty) :
    ∃ s armsTy dfltTy,
      TypedSwitch ctx term.scrut term.cases term.arms term.dflt ty s armsTy dfltTy := by
  simp only [Check.typeOf] at h
  obtain ⟨t, typed, rest⟩ := simExBind_ok h
  cases t <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest
  split at rest
  · next
      hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨armsTy, hArms, hAfterArms⟩ := simExBind_ok rest
      obtain ⟨dfltTy, hDflt, hJoin⟩ := simExBind_ok hAfterArms
      exact ⟨_, armsTy, dfltTy, typed, hcond.1, hcond.2, hArms, hDflt, hJoin⟩
  · cases rest

/-- Shared state unpacked at the start of `switch_sim` before branching on whether the scrutinee
is wide. This is data. -/
private structure SwitchStart (width : Width) where
  /-- the switch term being simulated -/
  term : SwitchTerm
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- the Core outcome of the switch -/
  out : Core.Outcome
  /-- the lowered scrutinee type reported by `atomSrc` -/
  scrutTyL : Ty
  /-- the allocator state after inspecting `atomSrc` -/
  midSrc : Alloc
  /-- the scrutinee's scalar type -/
  scalar : Core.Scalar
  /-- the checked type of the arms -/
  armsTy : Option Ty
  /-- the checked type of the default branch -/
  dfltTy : Option Ty
  /-- the scrutinee's numeric value -/
  scrutVal : Nat

/-- Proof obligations unpacked at the start of `switch_sim`. This is proof-only evidence. -/
private structure SwitchStartOk {width : Width} (s : SwitchStart width) : Prop where
  /-- pre-state invariant for the switch expression -/
  before : Before s.base.run s.base.low s.base.chk s.term.exp s.base.state s.base.flatState
  /-- allocator grows across `atomSrc` -/
  growsSrc : Alloc.Grows s.base.low.before s.midSrc
  /-- simulation invariant at `s.midSrc` after the switch's tick -/
  invMid :
    Inv s.base.run s.base.low.scope s.midSrc s.base.state.tick
      { s.base.flatState with cost := s.base.flatState.cost + 1 }
  /-- lowered scrutinee type equals `.scalar s.scalar` -/
  scrutTyEq : s.scrutTyL = .scalar s.scalar
  /-- typed-switch evidence -/
  typed :
    TypedSwitch s.base.chk.ctx s.term.scrut s.term.cases s.term.arms s.term.dflt s.base.chk.ty
      s.scalar s.armsTy s.dfltTy
  /-- borrow-checker pass for the arms -/
  borrowArms :
    ∃ r, Borrow.borrowCases s.base.chk.ctx s.base.chk.loans s.base.chk.liveAfter s.term.arms = .ok r
  /-- borrow-checker pass for the default branch -/
  borrowDflt :
    ∃ r, Borrow.borrowExp s.base.chk.ctx s.base.chk.loans s.base.chk.liveAfter s.term.dflt = .ok r
  /-- scrutinee evaluates to `.scalar s.scalar s.scrutVal` -/
  scrutEval : s.term.scrut.eval width s.base.state.cells = some (.scalar s.scalar s.scrutVal)
  /-- arm-or-default Core evaluation matches `s.out` -/
  evalBranch :
    (match firstCase s.term.cases s.scrutVal with
      | some k => s.term.arms.evalArm s.base.run.core k s.base.state.tick
      | none => s.term.dflt.eval s.base.run.core s.base.state.tick) =
      some s.out
  /-- every visit inside the chosen branch is sound -/
  soundBranch :
    ∀ visit,
      visit ∈
          { exp := s.term.exp, state := s.base.state } ::
            (match firstCase s.term.cases s.scrutVal with
            | some k => Borrow.NoAlias.visitArm s.base.run.core s.term.arms k s.base.state.tick
            | none => Borrow.NoAlias.visits s.base.run.core s.term.dflt s.base.state.tick) →
        VisitOk width s.base.run.core visit

/-- When no case numeral matches, the default branch ends with the switch's `Finish`. -/
private theorem switch_dflt_ends {width : Width} {s : SwitchStart width} (ok : SwitchStartOk s)
    (simDflt : ExpSim width s.term.dflt) :
    ∀ {afterScrut afterDflt : Alloc} {dfltCode : Flat.Stmt} {fstScrut : Flat.State width.bits},
      Alloc.Grows s.midSrc afterScrut →
        lowerExp s.base.low.scope s.term.dflt s.base.low.dest afterScrut =
          .ok (dfltCode, afterDflt) →
        Alloc.Grows afterDflt s.base.low.after →
        OnlyFresh s.midSrc { s.base.flatState with cost := s.base.flatState.cost + 1 } fstScrut →
        firstCase s.term.cases s.scrutVal = none →
        ∀ fst',
          OnlyFresh afterDflt fstScrut fst' →
            ∃ o,
              Ends s.base.run.flat dfltCode fst' o ∧
                Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
                  s.base.flatState s.out o := by
  intro afterScrut afterDflt dfltCode fstScrut growsScrut dfltOk growsChain freshScrut hNone fst'
    fresh
  have gDflt := simGrows_lowerExp dfltOk
  have freshAll :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 } fst' :=
    (freshScrut.mono ok.growsSrc.slots).trans
      (fresh.mono (ok.growsSrc.trans (growsScrut.trans gDflt)).slots)
  have evalDflt := ok.evalBranch
  have soundDflt := ok.soundBranch
  simp only [hNone] at evalDflt soundDflt
  have part :
    IteBranch s.base.low s.base.chk s.term.exp s.term.dflt
      ⟨s.base.low.scope, s.base.low.dest, afterScrut, afterDflt, dfltCode⟩ s.dfltTy :=
    ⟨dfltOk, ok.growsSrc.trans growsScrut, growsChain, ok.typed.dfltTyped,
      (join_some ok.typed.joined).2, ok.borrowDflt,
      ⟨fun x h => by simp [SwitchTerm.exp, callSites, h], fun x h => by
        simp [SwitchTerm.exp, externSites, h], fun x h => by
        simp [SwitchTerm.exp, syscallSites, h]⟩⟩
  exact
    branch_ends
      ⟨s.base.run, s.base.low, s.base.chk, s.term.exp, s.term.dflt,
        ⟨s.base.low.scope, s.base.low.dest, afterScrut, afterDflt, dfltCode⟩, s.dfltTy,
        s.base.state, s.base.flatState, fst', s.out⟩
      simDflt
      ⟨part, ok.before, freshAll, fun v m => soundDflt v (List.mem_cons_of_mem _ m), evalDflt⟩

/-- When case numeral `k` matches, arm `k` ends with the switch's `Finish`. -/
private theorem switch_arm_ends {width : Width} {s : SwitchStart width} (ok : SwitchStartOk s)
    (simArms : ArmsSim width s.term.arms) :
    ∀ {afterScrut afterDflt : Alloc} {dfltCode : Flat.Stmt} {fstScrut : Flat.State width.bits},
      Alloc.Grows s.midSrc afterScrut →
        lowerExp s.base.low.scope s.term.dflt s.base.low.dest afterScrut =
          .ok (dfltCode, afterDflt) →
        OnlyFresh s.midSrc { s.base.flatState with cost := s.base.flatState.cost + 1 } fstScrut →
        ∀ k arm m₀ m₀' armCode,
          firstCase s.term.cases s.scrutVal = some k →
            armAt s.term.arms k = some arm →
            lowerExp s.base.low.scope arm s.base.low.dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows afterDflt m₀ →
            Alloc.Grows m₀' s.base.low.after →
            ∀ fst',
              OnlyFresh afterDflt fstScrut fst' →
                ∃ o,
                  Ends s.base.run.flat armCode fst' o ∧
                    Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty
                      s.base.low.dest s.base.flatState s.out o := by
  intro afterScrut afterDflt dfltCode fstScrut growsScrut dfltOk freshScrut k arm m₀ m₀' armCode
    first at_ lowArm g g' fst' fresh
  have gDflt := simGrows_lowerExp dfltOk
  have freshAll :
    OnlyFresh s.base.low.before { s.base.flatState with cost := s.base.flatState.cost + 1 } fst' :=
    (freshScrut.mono ok.growsSrc.slots).trans
      (fresh.mono (ok.growsSrc.trans (growsScrut.trans gDflt)).slots)
  have ar := armAt_some at_
  have evalArm := ok.evalBranch
  have soundArm := ok.soundBranch
  simp only [first, ar.eval, ar.visit] at evalArm soundArm
  obtain ⟨tk, armTyped, same⟩ := casesTy_at ok.typed.armsTyped at_
  obtain ⟨_, borrowArms⟩ := ok.borrowArms
  have part :
    IteBranch s.base.low s.base.chk s.term.exp arm
      ⟨s.base.low.scope, s.base.low.dest, m₀, m₀', armCode⟩ tk :=
    ⟨lowArm, ok.growsSrc.trans (growsScrut.trans (gDflt.trans g)), g', armTyped, fun t ht =>
      (join_some ok.typed.joined).1 t (same t ht), borrowCases_at borrowArms at_,
      ⟨fun x h => by simp [SwitchTerm.exp, callSites, ar.calls x h], fun x h => by
        simp [SwitchTerm.exp, externSites, ar.externs x h], fun x h => by
        simp [SwitchTerm.exp, syscallSites, ar.syscalls x h]⟩⟩
  exact
    branch_ends
      ⟨s.base.run, s.base.low, s.base.chk, s.term.exp, arm,
        ⟨s.base.low.scope, s.base.low.dest, m₀, m₀', armCode⟩, tk, s.base.state, s.base.flatState,
        fst', s.out⟩
      (ar.sim width simArms)
      ⟨part, ok.before, freshAll, fun v m => soundArm v (List.mem_cons_of_mem _ m), evalArm⟩

/-- A 64-bit scalar `match` on a 32-bit target simulates when its arms and default do. -/
private theorem switch_wide_sim {s : SwitchStart .w32} (ok : SwitchStartOk s)
    (simArms : ArmsSim .w32 s.term.arms) (simDflt : ExpSim .w32 s.term.dflt) :
    (s.scalar = .u64 ∨ s.scalar = .i64) →
      (do
            let (c, alo, ahi) ← atomWide s.base.low.scope s.term.scrut
            let dfltCode ← lowerExp s.base.low.scope s.term.dflt s.base.low.dest
            let chain ←
              lowerCasesWide s.base.low.scope s.term.cases s.term.arms dfltCode alo ahi
                  s.base.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.base.low.code, s.base.low.after) →
      ∃ fuel,
        Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
          s.base.flatState s.out
          (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  intro hw32s rest
  obtain ⟨wideRes, m₁, hWide⟩ := simBind_ok rest
  obtain ⟨wideCode, alo, ahi⟩ := wideRes
  obtain ⟨dfltCode, m₂, hDflt⟩ := simBind_ok hWide.2
  obtain ⟨chain, m₃, hChain⟩ := simBind_ok hDflt.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hChain.2
  subst afterEq
  simp only [seqs] at codeEq
  have hwLt : Width.w32.bytes < s.scalar.bytes .w32 := by
    rcases hw32s with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have g₂ := simGrows_lowerExp hDflt.1
  have hWidePh :=
    FreshPhase.of_atomWide (call := ⟨s.term.scrut, s.scalar, s.scrutVal, wideCode, alo, ahi, m₁⟩)
      ok.invMid ⟨hWide.1, ok.scrutEval, hwLt⟩
  have hsmall : s.scrutVal < 2 ^ 64 := by
    have hlt := ok.before.inv.tick.atom_lt ok.scrutEval
    rcases hw32s with h | h <;> simpa [h, Scalar.size] using hlt
  have hcasesSmall : ∀ c' ∈ s.term.cases, c' < 2 ^ 64 := fun c' mem => by
    have hfit := ok.typed.fits c' mem
    rw [ok.before.agrees.width] at hfit
    rcases hw32s with h | h <;> simpa [h, Scalar.size] using hfit
  have hbelow := atomWide_below ok.invMid ok.scrutEval hWide.1
  let env : CasesEnv 32 :=
    ⟨s.base.run.flat, s.base.low.scope, dfltCode, s.base.low.dest,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out,
      s.scrutVal⟩
  have gChain :=
    lowerCasesWide_grows s.term.arms s.base.low.scope s.term.cases dfltCode alo ahi s.base.low.dest
      _ _ _ hChain.1
  obtain ⟨o, ends, finish⟩ :=
    hWidePh.then_ends (tailCode := chain) (goal :=
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out)
      fun fst₁ fresh₁ hWords =>
      casesWide_ends env alo ahi s.term.cases s.term.arms m₂ s.base.low.after chain fst₁ hChain.1
        { loWord := hWords.1, hiWord := hWords.2
          below := fun j hj =>
            Nat.lt_of_lt_of_le (hbelow j (by rcases hj with hj | hj <;> simp [hj, operandSlots]))
              g₂.slots
          small := hsmall, casesSmall := hcasesSmall }
        (switch_dflt_ends ok simDflt (simGrows_atomWide hWide.1) hDflt.1 gChain fresh₁)
        (switch_arm_ends ok simArms (simGrows_atomWide hWide.1) hDflt.1 fresh₁)
  obtain ⟨_, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick (ctx := s.base.run.flat) s.base.flatState 1) ends
  exact ⟨fuel, by simpa only [← codeEq, ran] using finish⟩

/-- A word-sized scalar `match` simulates when its arms and default do. -/
private theorem switch_narrow_sim {width : Width} {s : SwitchStart width} (ok : SwitchStartOk s)
    (simArms : ArmsSim width s.term.arms) (simDflt : ExpSim width s.term.dflt) :
    Ty.isWide width (.scalar s.scalar) = false →
      (do
            let (c, op) ← atomOperand s.base.low.scope s.term.scrut
            let dfltCode ← lowerExp s.base.low.scope s.term.dflt s.base.low.dest
            let chain ←
              lowerCases s.base.low.scope s.term.cases s.term.arms dfltCode op s.base.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.base.low.code, s.base.low.after) →
      ∃ fuel,
        Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
          s.base.flatState s.out
          (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  intro hNarrow rest
  obtain ⟨opRes, m₁, hOp⟩ := simBind_ok rest
  obtain ⟨dfltCode, m₂, hDflt⟩ := simBind_ok hOp.2
  obtain ⟨chain, m₃, hChain⟩ := simBind_ok hDflt.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hChain.2
  subst afterEq
  simp only [seqs] at codeEq
  have g₁ := simGrows_atomOperand hOp.1
  have g₂ := simGrows_lowerExp hDflt.1
  let midCtx : InvStateCtx width :=
    ⟨s.base.run, s.base.low.scope, s.midSrc, s.base.state.tick,
      { s.base.flatState with cost := s.base.flatState.cost + 1 }⟩
  obtain ⟨fst₁, opAtom⟩ :=
    atomOperand_word_view (query :=
      ⟨midCtx, m₁, s.term.scrut, opRes.1, opRes.2, s.scalar, s.scrutVal⟩) ok.invMid hOp.1
      ok.scrutEval
  have opWord := opAtom.word
  rw [Scalar.word_of_ne width ok.typed.notI32] at opWord
  have hle : s.scalar.size width ≤ 2 ^ width.bits := by
    have hnb : s.scalar.bytes width ≤ width.bytes :=
      Nat.le_of_not_lt fun hlt => by simp [Ty.isWide, hlt] at hNarrow
    rcases width.valid with h | h <;> cases hS : s.scalar <;>
      simp [hS, Scalar.bytes, Scalar.size, Width.bytes, h] at hnb ⊢ <;>
      omega
  have hbelow : ∀ j, opRes.2 = .slot j → j < m₂.nextSlot := fun j hj =>
    Nat.lt_of_lt_of_le
      (atomOperand_below (c := midCtx) ok.invMid ⟨s.term.scrut, opRes.1, j, m₁⟩
        (by simpa [← hj] using hOp.1))
      g₂.slots
  let env : CasesEnv width.bits :=
    ⟨s.base.run.flat, s.base.low.scope, dfltCode, s.base.low.dest,
      Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
        s.base.flatState s.out,
      s.scrutVal⟩
  have gChain :=
    lowerCases_grows s.term.arms s.base.low.scope s.term.cases dfltCode opRes.2 s.base.low.dest _ _
      _ hChain.1
  obtain ⟨o, ends, finish⟩ :=
    cases_ends env opRes.2 s.term.cases s.term.arms m₂ s.base.low.after chain fst₁ hChain.1
      { w_pos := by rcases width.valid with h | h <;> simp [h]
        word := opWord, below := hbelow
        small := Nat.lt_of_lt_of_le (ok.before.inv.tick.atom_lt ok.scrutEval) hle
        casesSmall := fun c' mem =>
          Nat.lt_of_lt_of_le
            (by simpa [ok.before.agrees.width, ok.before.inv.scopeWidth] using ok.typed.fits c' mem)
            hle }
      (switch_dflt_ends ok simDflt g₁ hDflt.1 gChain opAtom.fresh)
      (switch_arm_ends ok simArms g₁ hDflt.1 opAtom.fresh)
  obtain ⟨_, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick (ctx := s.base.run.flat) s.base.flatState 1)
      (Ends.seq_normal opAtom.reach ends)
  refine ⟨fuel, ?_⟩
  rw [← codeEq, ran]
  exact finish

/-- A successful `Atom.evalNat` implies `Atom.eval` returns some scalar with that value. -/
private theorem evalNat_some_eval {width : Width} {cells : List Val} {atom : Atom} {n : Nat}
    (h : atom.evalNat width cells = some n) : ∃ s, atom.eval width cells = some (.scalar s n) := by
  cases hev : Atom.eval width cells atom <;> simp only [Atom.evalNat, hev] at h
  · cases h
  · rename_i v
    cases v <;> cases h
    exact ⟨_, rfl⟩

/-- A wide scalar on a valid target width implies the target is 32-bit and the scalar is 64-bit. -/
private theorem wide_scalar_w32 {width : Width} {s : Core.Scalar}
    (hWide : Ty.isWide width (.scalar s) = true) : width = .w32 ∧ (s = .u64 ∨ s = .i64) := by
  have hwLt : width.bytes < s.bytes width := by simpa [Ty.isWide] using hWide
  rcases width.valid with h | h
  · have hw : width = .w32 := by
      cases width
      simp at h
      subst h
      rfl
    refine ⟨hw, ?_⟩
    cases s <;> simp [Scalar.bytes, hw, Width.bytes, Width.w32] at hwLt <;> simp
  · exfalso
    cases s <;> simp [Scalar.bytes, h, Width.bytes] at hwLt

/-- A `match` on numerals simulates when its arms and its default do. The scrutinee's code
leaves its word, `cases_ends` follows the chain of tests to the arm Core runs or to the default,
and `branch_ends` gives that branch's finish as the `match`'s. -/
public theorem switch_sim (width : Width) (term : SwitchTerm) (simArms : ArmsSim width term.arms)
    (simDflt : ExpSim width term.dflt) : ExpSim width term.exp := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [SwitchTerm.exp, lowerExp_switch] at lowered
  obtain ⟨srcRes, midSrc, hSrc⟩ := simBind_ok lowered
  obtain ⟨srcCode, srcKind, srcTy⟩ := srcRes
  obtain ⟨sc, armsTy, hTypedRest⟩ := typed_switch term before.typed
  obtain ⟨dfltTy, hTyped⟩ := hTypedRest
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [SwitchTerm.exp, Borrow.borrowExp] at borrowed
  obtain ⟨_, _, hAfterScrut⟩ := simExBind_ok borrowed
  obtain ⟨rArms, hBorrowArms, hAfterArms⟩ := simExBind_ok hAfterScrut
  obtain ⟨rDflt, hBorrowDflt, _⟩ := simExBind_ok hAfterArms
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [SwitchTerm.exp, Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hn : term.scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
    simp only [hn] at eval soundAll
    obtain ⟨scalar', scrutEval⟩ := evalNat_some_eval hn
    have inv₀ := before.inv.tick
    have g₀ := simGrows_atomSrc hSrc.1
    have invMid : Inv run low.scope midSrc st.tick { fst with cost := fst.cost + 1 } :=
      inv₀.realloc (inv₀.allocated.grow g₀)
    have hScEq : scalar' = sc := inv₀.atom_scalar before.agrees hTyped.scrutTy scrutEval
    rw [hScEq] at scrutEval
    have scrutTyEq : srcTy = .scalar sc :=
      atomSrc_typed before.agrees
        ⟨term.scrut, .scalar sc, low.before, midSrc, srcCode, srcKind, srcTy⟩ hTyped.scrutTy hSrc.1
    have hWideEq : Ty.isWide low.scope.width srcTy = Ty.isWide width (.scalar sc) := by
      rw [scrutTyEq, before.inv.scopeWidth]
    let start : SwitchStart width :=
      ⟨term, ⟨run, low, chk, st, fst⟩, out, srcTy, midSrc, sc, armsTy, dfltTy, n⟩
    have startOk : SwitchStartOk start :=
      ⟨before, g₀, invMid, scrutTyEq, hTyped, ⟨rArms, hBorrowArms⟩, ⟨rDflt, hBorrowDflt⟩, scrutEval,
        eval, soundAll⟩
    have rest := hSrc.2
    by_cases hWide : Ty.isWide width (.scalar sc) = true
    · simp only [hWideEq, hWide, ↓reduceIte] at rest
      obtain ⟨rfl, hw32s⟩ := wide_scalar_w32 hWide
      exact switch_wide_sim startOk simArms simDflt hw32s rest
    · have hNarrow : Ty.isWide width (.scalar sc) = false := Bool.eq_false_iff.2 hWide
      simp only [hWideEq, hNarrow, Bool.false_eq_true, ↓reduceIte] at rest
      exact switch_narrow_sim startOk simArms simDflt hNarrow rest

/-- Inputs locating one arm inside a borrow-checked switch. This is data. -/
public structure BorrowCaseQuery where
  /-- typing context of the switch -/
  ctx : Check.Ctx
  /-- active borrow loans -/
  loans : List Borrow.Loan
  /-- live variable levels after the switch -/
  live : List Nat
  /-- switch arm expressions -/
  arms : ExpList
  /-- index of the selected arm -/
  idx : Nat
  /-- selected arm expression -/
  arm : Exp

/-- Borrow checking a list of switch arms implies borrow checking the selected arm succeeds. -/
public theorem borrowCases_at_ok (q : BorrowCaseQuery) {r : List Borrow.Target}
    (h : Borrow.borrowCases q.ctx q.loans q.live q.arms = .ok r)
    (hat : armAt q.arms q.idx = some q.arm) :
    ∃ r', Borrow.borrowExp q.ctx q.loans q.live q.arm = .ok r' :=
  borrowCases_at h hat

end Millipede.Lower.Sim
