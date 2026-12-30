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

/-- A successful monadic bind in `M` yields an intermediate value, allocator state, and proofs for
both steps. -/
private theorem switchBind_ok {α β : Type} {step : M α} {cont : α → M β} {before after : Alloc}
    {result : β} (h : (step >>= cont) before = .ok (result, after)) :
    ∃ value mid, step before = .ok (value, mid) ∧ cont value mid = .ok (result, after) :=
  M.bind_ok.1 h

/-- A successful `freshSlot` bind passes `before.nextSlot` and the incremented allocator to the
continuation. -/
private theorem switchFresh_bind_ok {α : Type} {cont : Nat → M α} {before after : Alloc}
    {result : α} (h : (freshSlot >>= cont) before = .ok (result, after)) :
    cont before.nextSlot { before with nextSlot := before.nextSlot + 1 } = .ok (result, after) := by
  obtain ⟨slot, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- A successful `Except.bind` yields an intermediate value and proofs for both steps. -/
private theorem switchExBind_ok {ε α β : Type} {step : Except ε α} {cont : α → Except ε β}
    {result : β} (h : (step >>= cont) = .ok result) :
    ∃ value, step = .ok value ∧ cont value = .ok result :=
  except_bind_ok.1 h

/-- Lowering an expression grows the allocator monotonically. -/
private theorem switchLowerExp_grows {scope : Scope} {exp : Exp} {dest : Dest}
    {before after : Alloc} {code : Flat.Stmt}
    (h : lowerExp scope exp dest before = .ok (code, after)) : Alloc.Grows before after :=
  lowerExp_grows exp scope dest before code after h

/-- Lowering `atomSrc` grows the allocator monotonically. -/
private theorem switchAtomSrc_grows {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Src × Ty} (h : atomSrc scope atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomSrc scope atom before res after h

/-- Lowering `atomOperand` grows the allocator monotonically. -/
private theorem switchAtomOperand_grows {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand} (h : atomOperand scope atom before = .ok (res, after)) :
    Alloc.Grows before after :=
  grows_atomOperand scope atom before res after h

/-- Lowering `atomWide` grows the allocator monotonically. -/
private theorem switchAtomWide_grows {scope : Scope} {atom : Atom} {before after : Alloc}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand}
    (h : atomWide scope atom before = .ok (res, after)) : Alloc.Grows before after :=
  grows_atomWide scope atom before res after h

/-- Arm `k` of a list of arms. -/
@[expose]
public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- What the chain of tests of a `match` on numerals needs: the scrutinee's number `n` in its
operand, whose slot was allocated before the chain, and numbers and cases below `2 ^ w`. This is
proof-only evidence. -/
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
  /-- the scrutinee operand -/
  op : Flat.Operand
  /-- the switch destination -/
  dest : Dest
  /-- the outcome predicate to establish -/
  goal : Flat.Outcome w → Prop
  /-- the scrutinee's numeric value -/
  scrutVal : Nat

/-- Pieces unpacked from one cons step of `lowerCases`. This is data. -/
private structure CasesConsParts where
  /-- lowered code of the head arm -/
  armCode : Flat.Stmt
  /-- allocator state after lowering the head arm -/
  afterArm : Alloc
  /-- lowered code for the remaining cases -/
  othersCode : Flat.Stmt

/-- Proof obligations unpacked from one cons step of `lowerCases`. This is proof-only evidence. -/
private structure CasesConsOk (scope : Scope) (caseVal : Nat) (cases : List Nat) (arm : Exp)
    (rest : ExpList) (dflt : Flat.Stmt) (op : Flat.Operand) (dest : Dest) (before after : Alloc)
    (code : Flat.Stmt) (parts : CasesConsParts) : Prop where
  /-- the head arm lowers from the bumped allocator -/
  armOk :
    lowerExp scope arm dest { before with nextSlot := before.nextSlot + 1 } =
      .ok (parts.armCode, parts.afterArm)
  /-- the remaining cases lower from `parts.afterArm` -/
  othersOk : lowerCases scope cases rest dflt op dest parts.afterArm = .ok (parts.othersCode, after)
  /-- the combined code compares `op` with `caseVal` and branches -/
  codeEq :
    code =
      .seq (.bin before.nextSlot .eq op (.imm caseVal))
        (.ite (.slot before.nextSlot) parts.armCode parts.othersCode)

/-- Inputs describing one cons step of a lowered case chain. This is data. -/
private structure CasesConsInput where
  /-- the case numeral at the head of the chain -/
  caseVal : Nat
  /-- the remaining case numerals -/
  cases : List Nat
  /-- the arm expression for `caseVal` -/
  arm : Exp
  /-- the remaining arm expressions -/
  rest : ExpList
  /-- allocator state before lowering the chain -/
  before : Alloc
  /-- allocator state after lowering the chain -/
  after : Alloc
  /-- the combined Flat code for the chain -/
  code : Flat.Stmt

/-- Pair of case numerals and arm expressions for `lowerCases`. This is data. -/
private structure CaseArmList where
  /-- the case numerals -/
  cases : List Nat
  /-- the corresponding arm expressions -/
  arms : ExpList

/-- Lowering `lowerCases` grows the allocator monotonically. -/
private theorem switchCases_grows {w : Nat} {env : CasesEnv w} {cl : CaseArmList}
    {before after : Alloc} {code : Flat.Stmt}
    (h :
      lowerCases env.scope cl.cases cl.arms env.dflt env.op env.dest before = .ok (code, after)) :
    Alloc.Grows before after :=
  lowerCases_grows cl.arms env.scope cl.cases env.dflt env.op env.dest before code after h

/-- A successful cons step of `lowerCases` decomposes into `CasesConsParts` and `CasesConsOk`. -/
private theorem lowerCases_cons_parts {w : Nat} (env : CasesEnv w) (inp : CasesConsInput)
    (lowered :
      lowerCases env.scope (inp.caseVal :: inp.cases) (.cons inp.arm inp.rest) env.dflt env.op
          env.dest inp.before =
        .ok (inp.code, inp.after)) :
    ∃ parts : CasesConsParts,
      CasesConsOk env.scope inp.caseVal inp.cases inp.arm inp.rest env.dflt env.op env.dest
        inp.before inp.after inp.code parts := by
  simp only [lowerCases_cons_cons, testEq] at lowered
  obtain ⟨testRes, midTest, hTest⟩ := switchBind_ok lowered
  have hPureTest := switchFresh_bind_ok hTest.1
  obtain ⟨testEqRes, midTestEq⟩ := M.pure_ok.1 hPureTest
  subst testEqRes
  subst midTestEq
  obtain ⟨armCode, afterArm, hArm⟩ := switchBind_ok hTest.2
  obtain ⟨othersCode, afterOthers, hOthers⟩ := switchBind_ok hArm.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hOthers.2
  subst afterEq
  exact ⟨⟨armCode, afterArm, othersCode⟩, hArm.1, hOthers.1, codeEq.symm⟩

/-- The chain of tests that `lowerCases` writes runs the arm of the first case equal to the
scrutinee's number, or the default when there is none, from a state that differs from the chain's
first only in temporaries. -/
private theorem cases_ends {w : Nat} (env : CasesEnv w) :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerCases env.scope cases arms env.dflt env.op env.dest m = .ok (code, m') →
        ChainReady m fst env.op cases env.scrutVal →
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
    obtain ⟨parts, hParts⟩ := lowerCases_cons_parts env ⟨c, cs, arm, rest, m, m', code⟩ lowered
    have gArm := switchLowerExp_grows hParts.armOk
    have gOthers := switchCases_grows (env := env) (cl := ⟨cs, rest⟩) hParts.othersOk
    have growsArm : Alloc.Grows m parts.afterArm := (Alloc.Grows.bump m 1).trans gArm
    have hCode :
      code =
        .seq (.bin m.nextSlot .eq env.op (.imm c))
          (.ite (.slot m.nextSlot) parts.armCode parts.othersCode) :=
      hParts.codeEq
    rw [hCode]
    refine
      ready.test
        ⟨env.ctx, m, fst, env.op, c :: cs, env.scrutVal, c, m.nextSlot, parts.armCode,
          parts.othersCode, env.goal⟩
        ⟨Nat.le_refl _, ready.casesSmall c (by simp), fun fst₁ fresh₁ word => ?_⟩
    by_cases same : env.scrutVal = c
    · simpa [same] using
        armOk 0 arm _ _ parts.armCode (by simp [firstCase, same]) rfl hParts.armOk
          (Alloc.Grows.bump m 1) gOthers fst₁ fresh₁
    have rest' : firstCase (c :: cs) env.scrutVal = (firstCase cs env.scrutVal).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      cases_ends env cs rest parts.afterArm m' parts.othersCode fst₁ hParts.othersOk
        ⟨ready.w_pos, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) growsArm.slots,
          ready.small, fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono growsArm.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_) low
            (growsArm.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono growsArm.slots)))
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_nil_cons] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_cons_nil] at lowered

/-- What the wide chain of tests of a 32-bit `match` on 64-bit numerals needs: the scrutinee's
low and high 32-bit words, whose slots were allocated before the chain, and numbers and cases below
`2 ^ 64`. This is proof-only evidence. -/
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

/-- Inputs for one wide 64-bit equality test step on a 32-bit target. This is data. -/
private structure ChainWideStep where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- the allocator state before the test -/
  alloc : Alloc
  /-- the Flat state before the test -/
  fst : Flat.State 32
  /-- the low 32-bit scrutinee operand -/
  lo : Flat.Operand
  /-- the high 32-bit scrutinee operand -/
  hi : Flat.Operand
  /-- the remaining case numerals -/
  cases : List Nat
  /-- the scrutinee's 64-bit numeric value -/
  scrutVal : Nat
  /-- the 64-bit numeral compared in this test -/
  caseVal : Nat
  /-- the slot holding the low-word equality result -/
  slotLo : Nat
  /-- the slot holding the high-word equality result -/
  slotHi : Nat
  /-- the slot holding the combined equality result -/
  slotBoth : Nat
  /-- the code run when `scrutVal = caseVal` -/
  thenCode : Flat.Stmt
  /-- the code run when `scrutVal ≠ caseVal` -/
  elseCode : Flat.Stmt
  /-- the outcome predicate to establish -/
  goal : Flat.Outcome 32 → Prop

/-- Proof obligations for one wide 64-bit equality test step. This is proof-only evidence. -/
private structure ChainWideObligations (step : ChainWideStep) : Prop where
  /-- the low-word test slot is freshly allocated -/
  aboveLo : step.alloc.nextSlot ≤ step.slotLo
  /-- the high-word test slot is strictly above the low-word slot -/
  aboveHi : step.slotLo < step.slotHi
  /-- the combined test slot is strictly above the high-word slot -/
  aboveBoth : step.slotHi < step.slotBoth
  /-- the tested numeral fits in 64 bits -/
  caseSmall : step.caseVal < 2 ^ 64
  /-- continuation handling the chosen branch after the three test slots are written -/
  next :
    ∀ fst',
      OnlyFresh step.alloc step.fst fst' →
        step.lo.eval fst'.frame = BitVec.ofNat 32 (step.scrutVal % 2 ^ 32) →
        step.hi.eval fst'.frame = BitVec.ofNat 32 (step.scrutVal / 2 ^ 32) →
        ∃ o,
          Ends step.ctx (if step.scrutVal = step.caseVal then step.thenCode else step.elseCode) fst'
              o ∧
            step.goal o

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

/-- One test of a wide chain compares `step.lo` with `step.caseVal % 2 ^ 32` and `step.hi` with
`step.caseVal / 2 ^ 32`, takes their conjunction into `step.slotBoth`, and branches to
`step.thenCode` when `step.scrutVal = step.caseVal` and `step.elseCode` otherwise. -/
private theorem ChainReadyWide.test (step : ChainWideStep)
    (ready : ChainReadyWide step.alloc step.fst step.lo step.hi step.cases step.scrutVal)
    (ob : ChainWideObligations step) :
    ∃ o,
      Ends step.ctx
          (seqs
            [.bin step.slotLo .eq step.lo (.imm (step.caseVal % 2 ^ 32)),
              .bin step.slotHi .eq step.hi (.imm (step.caseVal / 2 ^ 32)),
              .bin step.slotBoth .band (.slot step.slotLo) (.slot step.slotHi),
              .ite (.slot step.slotBoth) step.thenCode step.elseCode])
          step.fst o ∧
        step.goal o := by
  let v₁ :=
    Flat.BinOp.eval .eq (step.lo.eval step.fst.frame) (BitVec.ofNat 32 (step.caseVal % 2 ^ 32))
  let v₂ :=
    Flat.BinOp.eval .eq (step.hi.eval step.fst.frame) (BitVec.ofNat 32 (step.caseVal / 2 ^ 32))
  let v₃ := Flat.BinOp.eval .band v₁ v₂
  let f₁ : Flat.State 32 := { step.fst with frame := step.fst.frame.set step.slotLo v₁ }
  let f₂ : Flat.State 32 := { f₁ with frame := f₁.frame.set step.slotHi v₂ }
  let f₃ : Flat.State 32 := { f₂ with frame := f₂.frame.set step.slotBoth v₃ }
  have aboveLo := ob.aboveLo
  have aboveHi := ob.aboveHi
  have aboveBoth := ob.aboveBoth
  have fresh₁ := OnlyFresh.set (fst := step.fst) aboveLo v₁
  have fresh₂ : OnlyFresh step.alloc step.fst f₂ :=
    fresh₁.trans (OnlyFresh.set (fst := f₁) (by omega) v₂)
  have fresh₃ : OnlyFresh step.alloc step.fst f₃ :=
    fresh₂.trans (OnlyFresh.set (fst := f₂) (by omega) v₃)
  have r₁ :
    Reaches step.ctx (.bin step.slotLo .eq step.lo (.imm (step.caseVal % 2 ^ 32))) step.fst f₁ :=
    Reaches.bin step.fst step.slotLo .eq step.lo (.imm (step.caseVal % 2 ^ 32))
  have hhi₁ : step.hi.eval f₁.frame = step.hi.eval step.fst.frame :=
    fresh₁.operand (fun j hj => ready.below j (.inr hj))
  have r₂ :
    Reaches step.ctx (.bin step.slotHi .eq step.hi (.imm (step.caseVal / 2 ^ 32))) f₁ f₂ := by
    simpa [f₁, v₂, hhi₁] using Reaches.bin f₁ step.slotHi .eq step.hi (.imm (step.caseVal / 2 ^ 32))
  have ht₁ : f₂.frame.slots step.slotLo = v₁ := by
    simp [f₂, f₁, Frame.set_slots, show step.slotLo ≠ step.slotHi by omega]
  have r₃ :
    Reaches step.ctx (.bin step.slotBoth .band (.slot step.slotLo) (.slot step.slotHi)) f₂ f₃ := by
    simpa only [f₃, v₃, Flat.Operand.eval, ht₁,
      show f₂.frame.slots step.slotHi = v₂ by simp [f₂, Frame.set_slots]] using
      Reaches.bin f₂ step.slotBoth .band (.slot step.slotLo) (.slot step.slotHi)
  have ht : f₃.frame.slots step.slotBoth = v₃ := by simp [f₃, Frame.set_slots]
  obtain ⟨o, ends, goal⟩ :=
    ob.next f₃ fresh₃ (by rw [fresh₃.operand (fun j hj => ready.below j (.inl hj)), ready.loWord])
      (by rw [fresh₃.operand (fun j hj => ready.below j (.inr hj)), ready.hiWord])
  refine ⟨o, Ends.seqs_cons r₁ (Ends.seqs_cons r₂ (Ends.seqs_cons r₃ ?_)), goal⟩
  by_cases same : step.scrutVal = step.caseVal
  · have hv₃ : v₃ = BitVec.ofNat 32 1 := by
      simp [v₃, v₁, v₂, Flat.BinOp.eval, ready.loWord, ready.hiWord, same]
    exact
      Ends.ite_true ⟨step.ctx, .slot step.slotBoth, step.thenCode, step.elseCode, f₃, o⟩
        (by simp [ht, hv₃]) (by simpa [same] using ends)
  · have hv₃ : v₃ = 0#32 := by
      simpa only [v₃, v₁, v₂, ready.loWord, ready.hiWord] using
        wide_eq_zero_of_ne ready.small ob.caseSmall same
    exact Ends.ite_false (by simp [ht, hv₃]) (by simpa [same] using ends)

/-- Fixed environment shared across the recursive steps of `casesWide_ends`. This is data. -/
private structure CasesWideEnv where
  /-- the 32-bit Flat execution context -/
  ctx : Flat.Ctx 32
  /-- the lowering scope -/
  scope : Scope
  /-- the lowered default branch code -/
  dflt : Flat.Stmt
  /-- the low 32-bit scrutinee operand -/
  lo : Flat.Operand
  /-- the high 32-bit scrutinee operand -/
  hi : Flat.Operand
  /-- the switch destination -/
  dest : Dest
  /-- the outcome predicate to establish -/
  goal : Flat.Outcome 32 → Prop
  /-- the scrutinee's 64-bit numeric value -/
  scrutVal : Nat

/-- Proof obligations unpacked from one cons step of `lowerCasesWide`. This is proof-only
evidence. -/
private structure CasesWideConsOk (env : CasesWideEnv) (caseVal : Nat) (cases : List Nat)
    (arm : Exp) (rest : ExpList) (before after : Alloc) (code : Flat.Stmt)
    (parts : CasesConsParts) : Prop where
  /-- the head arm lowers after allocating three temporary test slots -/
  armOk :
    lowerExp env.scope arm env.dest { before with nextSlot := before.nextSlot + 3 } =
      .ok (parts.armCode, parts.afterArm)
  /-- the remaining cases lower from `parts.afterArm` -/
  othersOk :
    lowerCasesWide env.scope cases rest env.dflt env.lo env.hi env.dest parts.afterArm =
      .ok (parts.othersCode, after)
  /-- the combined code compares both words, conjuncts them, and branches -/
  codeEq :
    code =
      seqs
        [.bin before.nextSlot .eq env.lo (.imm (caseVal % 2 ^ 32)),
          .bin (before.nextSlot + 1) .eq env.hi (.imm (caseVal / 2 ^ 32)),
          .bin (before.nextSlot + 2) .band (.slot before.nextSlot) (.slot (before.nextSlot + 1)),
          .ite (.slot (before.nextSlot + 2)) parts.armCode parts.othersCode]

/-- Lowering `lowerCasesWide` grows the allocator monotonically. -/
private theorem switchCasesWide_grows {env : CasesWideEnv} {cases : List Nat} {arms : ExpList}
    {before after : Alloc} {code : Flat.Stmt}
    (h :
      lowerCasesWide env.scope cases arms env.dflt env.lo env.hi env.dest before =
        .ok (code, after)) :
    Alloc.Grows before after :=
  lowerCasesWide_grows arms env.scope cases env.dflt env.lo env.hi env.dest before code after h

/-- A successful cons step of `lowerCasesWide` decomposes into `CasesConsParts` and
`CasesWideConsOk`. -/
private theorem lowerCasesWide_cons_parts (env : CasesWideEnv) (inp : CasesConsInput)
    (lowered :
      lowerCasesWide env.scope (inp.caseVal :: inp.cases) (.cons inp.arm inp.rest) env.dflt env.lo
          env.hi env.dest inp.before =
        .ok (inp.code, inp.after)) :
    ∃ parts : CasesConsParts,
      CasesWideConsOk env inp.caseVal inp.cases inp.arm inp.rest inp.before inp.after inp.code
        parts := by
  simp only [lowerCasesWide, testEq] at lowered
  obtain ⟨loRes, midLo, hLo⟩ := switchBind_ok lowered
  have hLoPure := switchFresh_bind_ok hLo.1
  obtain ⟨loEq, midLoEq⟩ := M.pure_ok.1 hLoPure
  subst loEq
  subst midLoEq
  obtain ⟨hiRes, midHi, hHi⟩ := switchBind_ok hLo.2
  have hHiPure := switchFresh_bind_ok hHi.1
  obtain ⟨hiEq, midHiEq⟩ := M.pure_ok.1 hHiPure
  subst hiEq
  subst midHiEq
  have hAfterBoth := switchFresh_bind_ok hHi.2
  obtain ⟨armCode, afterArm, hArm⟩ := switchBind_ok hAfterBoth
  obtain ⟨othersCode, afterOthers, hOthers⟩ := switchBind_ok hArm.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hOthers.2
  subst afterEq
  have hArm3 :
    lowerExp env.scope inp.arm env.dest { inp.before with nextSlot := inp.before.nextSlot + 3 } =
      .ok (armCode, afterArm) := by
    simpa only [Nat.add_assoc] using hArm.1
  exact ⟨⟨armCode, afterArm, othersCode⟩, hArm3, hOthers.1, by simpa [seqs] using codeEq.symm⟩

/-- The chain of tests that `lowerCasesWide` writes runs the matching arm or default. -/
private theorem casesWide_ends (env : CasesWideEnv) :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State 32),
      lowerCasesWide env.scope cases arms env.dflt env.lo env.hi env.dest m = .ok (code, m') →
        ChainReadyWide m fst env.lo env.hi cases env.scrutVal →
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
    obtain ⟨parts, hParts⟩ := lowerCasesWide_cons_parts env ⟨c, cs, arm, rest, m, m', code⟩ lowered
    have gArm := switchLowerExp_grows hParts.armOk
    have gOthers := switchCasesWide_grows (env := env) hParts.othersOk
    have growsArm : Alloc.Grows m parts.afterArm := (Alloc.Grows.bump m 3).trans gArm
    have hCode :
      code =
        seqs
          [.bin m.nextSlot .eq env.lo (.imm (c % 2 ^ 32)),
            .bin (m.nextSlot + 1) .eq env.hi (.imm (c / 2 ^ 32)),
            .bin (m.nextSlot + 2) .band (.slot m.nextSlot) (.slot (m.nextSlot + 1)),
            .ite (.slot (m.nextSlot + 2)) parts.armCode parts.othersCode] :=
      hParts.codeEq
    rw [hCode]
    refine
      ready.test
        ⟨env.ctx, m, fst, env.lo, env.hi, c :: cs, env.scrutVal, c, m.nextSlot, m.nextSlot + 1,
          m.nextSlot + 2, parts.armCode, parts.othersCode, env.goal⟩
        ⟨Nat.le_refl _, Nat.lt_succ_self _, Nat.lt_succ_self _, ready.casesSmall c (by simp),
          fun fst₁ fresh₁ loW hiW => ?_⟩
    by_cases same : env.scrutVal = c
    · simpa [same] using
        armOk 0 arm _ _ parts.armCode (by simp [firstCase, same]) rfl hParts.armOk
          (Alloc.Grows.bump m 3) gOthers fst₁ fresh₁
    have rest' : firstCase (c :: cs) env.scrutVal = (firstCase cs env.scrutVal).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      casesWide_ends env cs rest parts.afterArm m' parts.othersCode fst₁ hParts.othersOk
        ⟨loW, hiW, fun j h => Nat.lt_of_lt_of_le (ready.below j h) growsArm.slots, ready.small,
          fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono growsArm.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_) low
            (growsArm.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono growsArm.slots)))
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCasesWide] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCasesWide] at lowered

/-! ## Arms -/

/-- What arm `k` of a list is when it is `arm`: it runs, is visited and simulates as `arm`, and
makes only the list's calls. This is proof-only evidence. -/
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
    obtain ⟨ta, ha, hAfterHead⟩ := switchExBind_ok h
    obtain ⟨trest, hrest, joined⟩ := switchExBind_ok hAfterHead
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
    obtain ⟨ra, ha, hAfterHead⟩ := switchExBind_ok h
    obtain ⟨rrest, hrest, _⟩ := switchExBind_ok hAfterHead
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_
      subst at_
      exact ⟨ra, ha⟩
    | succ k => exact borrowCases_at hrest at_
  | .nil, _, _, _, _, at_ => by simp [armAt] at at_

/-! ## `match` on numerals -/

/-- Typing evidence unpacked from a `match` on numerals: scalar scrutinee, unsigned restriction,
in-range cases, typed arms, typed default, and joined result type. This is proof-only evidence. -/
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

/-- Witness types unpacked when type-checking a `match` on numerals. This is data. -/
private structure SwitchTypedWitness where
  /-- scrutinee scalar type -/
  scalar : Core.Scalar
  /-- checked type of the arms -/
  armsTy : Option Ty
  /-- checked type of the default branch -/
  dfltTy : Option Ty

/-- Type-checking a `SwitchTerm` produces a `SwitchTypedWitness` and `TypedSwitch` evidence. -/
private theorem typed_switch_pack {ctx : Check.Ctx} {term : SwitchTerm} {ty : Option Ty}
    (h : Check.typeOf ctx term.exp = .ok ty) :
    ∃ w : SwitchTypedWitness,
      TypedSwitch ctx term.scrut term.cases term.arms term.dflt ty w.scalar w.armsTy w.dfltTy := by
  simp only [SwitchTerm.exp, Check.typeOf] at h
  obtain ⟨t, typed, rest⟩ := switchExBind_ok h
  cases t <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest
  split at rest
  · next
      hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨armsTy, hArms, hAfterArms⟩ := switchExBind_ok rest
      obtain ⟨dfltTy, hDflt, hJoin⟩ := switchExBind_ok hAfterArms
      exact ⟨⟨_, armsTy, dfltTy⟩, typed, hcond.1, hcond.2, hArms, hDflt, hJoin⟩
  · cases rest

/-- How the checker sees a `match` on numerals: a scalar scrutinee, cases that fit its type,
and arms and a default whose types join into the `match`'s. -/
-- readability-allow: binders (public LowerSimSwitch API called by LabelSoundLock, LowerCtExpr, TypeSoundExp)
public theorem typed_switch {ctx : Check.Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} {ty : Option Ty} (h : Check.typeOf ctx (.switch scrut cases arms dflt) = .ok ty) :
    ∃ s armsTy dfltTy, TypedSwitch ctx scrut cases arms dflt ty s armsTy dfltTy := by
  obtain ⟨w, hTyped⟩ := typed_switch_pack (term := ⟨scrut, cases, arms, dflt⟩) h
  exact ⟨w.scalar, w.armsTy, w.dfltTy, hTyped⟩

/-- Inductive simulation hypotheses for the arms and default branch of a switch. This is
proof-only evidence. -/
private structure SwitchSims (width : Width) (term : SwitchTerm) : Prop where
  /-- every arm expression simulates -/
  arms : ArmsSim width term.arms
  /-- the default expression simulates -/
  dflt : ExpSim width term.dflt

/-- Shared state unpacked at the start of `switch_sim` before branching on whether the scrutinee
is wide. This is data. -/
private structure SwitchStart (width : Width) where
  /-- the switch term being simulated -/
  term : SwitchTerm
  /-- the enclosing function run -/
  run : Run width
  /-- the lowered switch expression -/
  low : Lowered
  /-- the checked switch expression -/
  chk : Checked
  /-- the Core state before the switch -/
  st : State
  /-- the Flat state before the switch -/
  fst : Flat.State width.bits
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
  before : Before s.run s.low s.chk s.term.exp s.st s.fst
  /-- allocator grows across `atomSrc` -/
  growsSrc : Alloc.Grows s.low.before s.midSrc
  /-- simulation invariant at `s.midSrc` after the switch's tick -/
  invMid : Inv s.run s.low.scope s.midSrc s.st.tick { s.fst with cost := s.fst.cost + 1 }
  /-- lowered scrutinee type equals `.scalar s.scalar` -/
  scrutTyEq : s.scrutTyL = .scalar s.scalar
  /-- typed-switch evidence -/
  typed :
    TypedSwitch s.chk.ctx s.term.scrut s.term.cases s.term.arms s.term.dflt s.chk.ty s.scalar
      s.armsTy s.dfltTy
  /-- borrow-checker pass for the arms -/
  borrowArms : ∃ r, Borrow.borrowCases s.chk.ctx s.chk.loans s.chk.liveAfter s.term.arms = .ok r
  /-- borrow-checker pass for the default branch -/
  borrowDflt : ∃ r, Borrow.borrowExp s.chk.ctx s.chk.loans s.chk.liveAfter s.term.dflt = .ok r
  /-- scrutinee evaluates to `.scalar s.scalar s.scrutVal` -/
  scrutEval : s.term.scrut.eval width s.st.cells = some (.scalar s.scalar s.scrutVal)
  /-- arm-or-default Core evaluation matches `s.out` -/
  evalBranch :
    (match firstCase s.term.cases s.scrutVal with
      | some k => s.term.arms.evalArm s.run.core k s.st.tick
      | none => s.term.dflt.eval s.run.core s.st.tick) =
      some s.out
  /-- every visit inside the chosen branch is sound -/
  soundBranch :
    ∀ visit,
      visit ∈
          { exp := s.term.exp, state := s.st } ::
            (match firstCase s.term.cases s.scrutVal with
            | some k => Borrow.NoAlias.visitArm s.run.core s.term.arms k s.st.tick
            | none => Borrow.NoAlias.visits s.run.core s.term.dflt s.st.tick) →
        VisitOk width s.run.core visit

/-- Outcome of evaluating a wide scrutinee atom in `switch_wide_sim`. This is proof-only
evidence. -/
private structure SwitchWideAtom (run : Run .w32) (alloc : Alloc) (code : Flat.Stmt)
    (lo hi : Flat.Operand) (n : Nat) (fst fst' : Flat.State 32) : Prop where
  /-- the wide atom code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the low operand holds the low 32 bits -/
  loWord : lo.eval fst'.frame = BitVec.ofNat 32 (n % 2 ^ 32)
  /-- the high operand holds the high 32 bits -/
  hiWord : hi.eval fst'.frame = BitVec.ofNat 32 (n / 2 ^ 32)

/-- `atomWide_word` yields `SwitchWideAtom` for a wide scrutinee atom. -/
private theorem switch_atomWide_word {s : SwitchStart .w32}
    {res : Flat.Stmt × Flat.Operand × Flat.Operand} {after : Alloc} (ok : SwitchStartOk s)
    (hWide : atomWide s.low.scope s.term.scrut s.midSrc = .ok (res, after))
    (wide : Width.w32.bytes < s.scalar.bytes .w32) :
    ∃ fst',
      SwitchWideAtom s.run s.midSrc res.1 res.2.1 res.2.2 s.scrutVal
        { s.fst with cost := s.fst.cost + 1 } fst' := by
  obtain ⟨fst', hWideOut⟩ := atomWide_word ok.invMid hWide ok.scrutEval wide
  revert hWideOut
  simp only [and_imp]
  intro reach fresh loW hiW
  exact ⟨fst', reach, fresh, loW, hiW⟩

/-- Outcome of evaluating a word-sized scrutinee atom in `switch_narrow_sim`. This is proof-only
evidence. -/
private structure SwitchNarrowAtom {width : Width} (run : Run width) (alloc : Alloc)
    (code : Flat.Stmt) (op : Flat.Operand) (n : Nat) (fst fst' : Flat.State width.bits) : Prop where
  /-- the operand code reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the operand holds the scrutinee's number -/
  word : op.eval fst'.frame = BitVec.ofNat width.bits n

/-- `atomOperand_word` produces `SwitchNarrowAtom` when the scalar is not signed 32-bit. -/
private theorem switch_atomOperand_word {width : Width} {s : SwitchStart width}
    {res : Flat.Stmt × Flat.Operand} {after : Alloc} (ok : SwitchStartOk s)
    (hOp : atomOperand s.low.scope s.term.scrut s.midSrc = .ok (res, after)) :
    ∃ fst',
      SwitchNarrowAtom s.run s.midSrc res.1 res.2 s.scrutVal { s.fst with cost := s.fst.cost + 1 }
        fst' := by
  obtain ⟨fuel, fst', rest⟩ := atomOperand_word ok.invMid hOp ok.scrutEval
  obtain ⟨exec, fresh, word⟩ := rest
  rw [Scalar.word_of_ne width ok.typed.notI32] at word
  exact ⟨fst', ⟨fuel, exec⟩, fresh, word⟩

/-- Allocator milestones surrounding the default branch and case chain in `switch_sim`. This is
data. -/
private structure SwitchBranchState {width : Width} (s : SwitchStart width) where
  /-- allocator state after lowering the scrutinee -/
  afterScrut : Alloc
  /-- allocator state after lowering the default branch -/
  afterDflt : Alloc
  /-- lowered Flat code for the default branch -/
  dfltCode : Flat.Stmt
  /-- Flat state after evaluating the scrutinee -/
  fstScrut : Flat.State width.bits

/-- Proof obligations connecting the scrutinee and default branch to `cases_ends`. This is
proof-only evidence. -/
private structure SwitchBranchReady {width : Width} {s : SwitchStart width}
    (bs : SwitchBranchState s) : Prop where
  /-- allocator grows across the scrutinee -/
  growsScrut : Alloc.Grows s.midSrc bs.afterScrut
  /-- lowering the default branch succeeds -/
  dfltOk :
    lowerExp s.low.scope s.term.dflt s.low.dest bs.afterScrut = .ok (bs.dfltCode, bs.afterDflt)
  /-- allocator grows across the case chain -/
  growsChain : Alloc.Grows bs.afterDflt s.low.after
  /-- evaluating the scrutinee modifies only temporaries above `s.midSrc` -/
  freshScrut : OnlyFresh s.midSrc { s.fst with cost := s.fst.cost + 1 } bs.fstScrut

/-- When no case numeral matches, the default branch ends with the switch's `Finish`. -/
private theorem switch_dflt_ends {width : Width} {s : SwitchStart width} {bs : SwitchBranchState s}
    (ok : SwitchStartOk s) (ready : SwitchBranchReady bs) (simDflt : ExpSim width s.term.dflt) :
    firstCase s.term.cases s.scrutVal = none →
      ∀ fst',
        OnlyFresh bs.afterDflt bs.fstScrut fst' →
          ∃ o,
            Ends s.run.flat bs.dfltCode fst' o ∧
              Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out o := by
  intro hNone fst' fresh
  have gDflt := switchLowerExp_grows ready.dfltOk
  have freshAll : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fst' :=
    (ready.freshScrut.mono ok.growsSrc.slots).trans
      (fresh.mono (ok.growsSrc.trans (ready.growsScrut.trans gDflt)).slots)
  have evalDflt := ok.evalBranch
  have soundDflt := ok.soundBranch
  simp only [hNone] at evalDflt soundDflt
  have part :
    IteBranch s.low s.chk s.term.exp s.term.dflt
      ⟨s.low.scope, s.low.dest, bs.afterScrut, bs.afterDflt, bs.dfltCode⟩ s.dfltTy :=
    ⟨ready.dfltOk, ok.growsSrc.trans ready.growsScrut, ready.growsChain, ok.typed.dfltTyped,
      (join_some ok.typed.joined).2, ok.borrowDflt,
      ⟨fun x h => by simp [SwitchTerm.exp, callSites, h], fun x h => by
        simp [SwitchTerm.exp, externSites, h], fun x h => by
        simp [SwitchTerm.exp, syscallSites, h]⟩⟩
  exact
    branch_ends
      ⟨s.run, s.low, s.chk, s.term.exp, s.term.dflt,
        ⟨s.low.scope, s.low.dest, bs.afterScrut, bs.afterDflt, bs.dfltCode⟩, s.dfltTy, s.st, s.fst,
        fst', s.out⟩
      simDflt
      ⟨part, ok.before, freshAll, fun v m => soundDflt v (List.mem_cons_of_mem _ m), evalDflt⟩

/-- When case numeral `k` matches, arm `k` ends with the switch's `Finish`. -/
private theorem switch_arm_ends {width : Width} {s : SwitchStart width} {bs : SwitchBranchState s}
    (ok : SwitchStartOk s) (ready : SwitchBranchReady bs) (simArms : ArmsSim width s.term.arms) :
    ∀ k arm m₀ m₀' armCode,
      firstCase s.term.cases s.scrutVal = some k →
        armAt s.term.arms k = some arm →
        lowerExp s.low.scope arm s.low.dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows bs.afterDflt m₀ →
        Alloc.Grows m₀' s.low.after →
        ∀ fst',
          OnlyFresh bs.afterDflt bs.fstScrut fst' →
            ∃ o,
              Ends s.run.flat armCode fst' o ∧
                Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out o := by
  intro k arm m₀ m₀' armCode first at_ lowArm g g' fst' fresh
  have gDflt := switchLowerExp_grows ready.dfltOk
  have freshAll : OnlyFresh s.low.before { s.fst with cost := s.fst.cost + 1 } fst' :=
    (ready.freshScrut.mono ok.growsSrc.slots).trans
      (fresh.mono (ok.growsSrc.trans (ready.growsScrut.trans gDflt)).slots)
  have ar := armAt_some at_
  have evalArm := ok.evalBranch
  have soundArm := ok.soundBranch
  simp only [first, ar.eval, ar.visit] at evalArm soundArm
  obtain ⟨tk, armTyped, same⟩ := casesTy_at ok.typed.armsTyped at_
  obtain ⟨_, borrowArms⟩ := ok.borrowArms
  have part : IteBranch s.low s.chk s.term.exp arm ⟨s.low.scope, s.low.dest, m₀, m₀', armCode⟩ tk :=
    ⟨lowArm, ok.growsSrc.trans (ready.growsScrut.trans (gDflt.trans g)), g', armTyped, fun t ht =>
      (join_some ok.typed.joined).1 t (same t ht), borrowCases_at borrowArms at_,
      ⟨fun x h => by simp [SwitchTerm.exp, callSites, ar.calls x h], fun x h => by
        simp [SwitchTerm.exp, externSites, ar.externs x h], fun x h => by
        simp [SwitchTerm.exp, syscallSites, ar.syscalls x h]⟩⟩
  exact
    branch_ends
      ⟨s.run, s.low, s.chk, s.term.exp, arm, ⟨s.low.scope, s.low.dest, m₀, m₀', armCode⟩, tk, s.st,
        s.fst, fst', s.out⟩
      (ar.sim width simArms)
      ⟨part, ok.before, freshAll, fun v m => soundArm v (List.mem_cons_of_mem _ m), evalArm⟩

/-- A 64-bit scalar `match` on a 32-bit target simulates when its arms and default do. -/
private theorem switch_wide_sim {s : SwitchStart .w32} (ok : SwitchStartOk s)
    (sims : SwitchSims .w32 s.term) (hw32s : s.scalar = .u64 ∨ s.scalar = .i64)
    (rest :
      (do
            let (c, alo, ahi) ← atomWide s.low.scope s.term.scrut
            let dfltCode ← lowerExp s.low.scope s.term.dflt s.low.dest
            let chain ←
              lowerCasesWide s.low.scope s.term.cases s.term.arms dfltCode alo ahi s.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.low.code, s.low.after)) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨wideRes, m₁, hWide⟩ := switchBind_ok rest
  obtain ⟨dfltCode, m₂, hDflt⟩ := switchBind_ok hWide.2
  obtain ⟨chain, m₃, hChain⟩ := switchBind_ok hDflt.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hChain.2
  subst afterEq
  simp only [seqs] at codeEq
  have hwLt : Width.w32.bytes < s.scalar.bytes .w32 := by
    rcases hw32s with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have g₁ := switchAtomWide_grows hWide.1
  have g₂ := switchLowerExp_grows hDflt.1
  obtain ⟨fst₁, wideAtom⟩ := switch_atomWide_word ok hWide.1 hwLt
  have hsmall : s.scrutVal < 2 ^ 64 := by
    have hlt := ok.before.inv.tick.atom_lt ok.scrutEval
    rcases hw32s with h | h <;> simpa [h, Scalar.size] using hlt
  have hcasesSmall : ∀ c' ∈ s.term.cases, c' < 2 ^ 64 := fun c' mem => by
    have hfit := ok.typed.fits c' mem
    rw [ok.before.agrees.width] at hfit
    rcases hw32s with h | h <;> simpa [h, Scalar.size] using hfit
  have hbelow := atomWide_below ok.invMid ok.scrutEval hWide.1
  let env : CasesWideEnv :=
    ⟨s.run.flat, s.low.scope, dfltCode, wideRes.2.1, wideRes.2.2, s.low.dest,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out, s.scrutVal⟩
  let bs : SwitchBranchState s := ⟨m₁, m₂, dfltCode, fst₁⟩
  have branchReady : SwitchBranchReady bs :=
    ⟨g₁, hDflt.1, switchCasesWide_grows (env := env) hChain.1, wideAtom.fresh⟩
  obtain ⟨o, ends, finish⟩ :=
    casesWide_ends env s.term.cases s.term.arms m₂ s.low.after chain fst₁ hChain.1
      { loWord := wideAtom.loWord, hiWord := wideAtom.hiWord
        below := fun j hj => by
          dsimp only [env] at hj
          exact
            Nat.lt_of_lt_of_le (hbelow j (by rcases hj with hj | hj <;> simp [hj, operandSlots]))
              g₂.slots
        small := hsmall, casesSmall := hcasesSmall } (switch_dflt_ends ok branchReady sims.dflt)
      (switch_arm_ends ok branchReady sims.arms)
  obtain ⟨_, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick (ctx := s.run.flat) s.fst 1) (Ends.seq_normal wideAtom.reach ends)
  refine ⟨fuel, ?_⟩
  rw [← codeEq, ran]
  exact finish

/-- A word-sized scalar `match` simulates when its arms and default do. -/
private theorem switch_narrow_sim {width : Width} {s : SwitchStart width} (ok : SwitchStartOk s)
    (sims : SwitchSims width s.term) (hNarrow : Ty.isWide width (.scalar s.scalar) = false)
    (rest :
      (do
            let (c, op) ← atomOperand s.low.scope s.term.scrut
            let dfltCode ← lowerExp s.low.scope s.term.dflt s.low.dest
            let chain ← lowerCases s.low.scope s.term.cases s.term.arms dfltCode op s.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.low.code, s.low.after)) :
    ∃ fuel,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out
        (Flat.exec s.run.flat fuel s.low.code s.fst) := by
  obtain ⟨opRes, m₁, hOp⟩ := switchBind_ok rest
  obtain ⟨dfltCode, m₂, hDflt⟩ := switchBind_ok hOp.2
  obtain ⟨chain, m₃, hChain⟩ := switchBind_ok hDflt.2
  obtain ⟨codeEq, afterEq⟩ := M.pure_ok.1 hChain.2
  subst afterEq
  simp only [seqs] at codeEq
  have g₁ := switchAtomOperand_grows hOp.1
  have g₂ := switchLowerExp_grows hDflt.1
  obtain ⟨fst₁, opAtom⟩ := switch_atomOperand_word ok hOp.1
  have hle : s.scalar.size width ≤ 2 ^ width.bits := by
    have hnb : s.scalar.bytes width ≤ width.bytes :=
      Nat.le_of_not_lt fun hlt => by simp [Ty.isWide, hlt] at hNarrow
    rcases width.valid with h | h <;> cases hS : s.scalar <;>
      simp [hS, Scalar.bytes, Scalar.size, Width.bytes, h] at hnb ⊢ <;>
      omega
  have hbelow : ∀ j, opRes.2 = .slot j → j < m₂.nextSlot := by
    intro j hj
    have hOpSlot :
      atomOperand s.low.scope s.term.scrut s.midSrc = .ok ((opRes.1, .slot j), m₁) := by
      rw [← hj]
      exact hOp.1
    exact Nat.lt_of_lt_of_le (atomOperand_below ok.invMid hOpSlot) g₂.slots
  let env : CasesEnv width.bits :=
    ⟨s.run.flat, s.low.scope, dfltCode, opRes.2, s.low.dest,
      Finish s.run s.low.scope s.low.before s.chk.ty s.low.dest s.fst s.out, s.scrutVal⟩
  let bs : SwitchBranchState s := ⟨m₁, m₂, dfltCode, fst₁⟩
  have branchReady : SwitchBranchReady bs :=
    ⟨g₁, hDflt.1, switchCases_grows (env := env) (cl := ⟨s.term.cases, s.term.arms⟩) hChain.1,
      opAtom.fresh⟩
  have casesSmall : ∀ c' ∈ s.term.cases, c' < 2 ^ width.bits := by
    intro c' mem
    refine Nat.lt_of_lt_of_le (ok.typed.fits c' mem) ?_
    rw [ok.before.agrees.width, ok.before.inv.scopeWidth]
    exact hle
  obtain ⟨o, ends, finish⟩ :=
    cases_ends env s.term.cases s.term.arms m₂ s.low.after chain fst₁ hChain.1
      { w_pos := by rcases width.valid with h | h <;> simp [h]
        word := opAtom.word, below := hbelow
        small := Nat.lt_of_lt_of_le (ok.before.inv.tick.atom_lt ok.scrutEval) hle
        casesSmall } (switch_dflt_ends ok branchReady sims.dflt)
      (switch_arm_ends ok branchReady sims.arms)
  obtain ⟨_, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick (ctx := s.run.flat) s.fst 1) (Ends.seq_normal opAtom.reach ends)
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
  obtain ⟨srcRes, midSrc, hSrc⟩ := switchBind_ok lowered
  obtain ⟨w, hTyped⟩ := typed_switch_pack before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [SwitchTerm.exp, Borrow.borrowExp] at borrowed
  obtain ⟨_, _, hAfterScrut⟩ := switchExBind_ok borrowed
  obtain ⟨rArms, hBorrowArms, hAfterArms⟩ := switchExBind_ok hAfterScrut
  obtain ⟨rDflt, hBorrowDflt, _⟩ := switchExBind_ok hAfterArms
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [SwitchTerm.exp, Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hn : term.scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
    simp only [hn] at eval soundAll
    obtain ⟨scalar', scrutEval⟩ := evalNat_some_eval hn
    have inv₀ := before.inv.tick
    have g₀ := switchAtomSrc_grows hSrc.1
    have invMid : Inv run low.scope midSrc st.tick { fst with cost := fst.cost + 1 } :=
      inv₀.realloc (inv₀.allocated.grow g₀)
    have hScEq : scalar' = w.scalar := inv₀.atom_scalar before.agrees hTyped.scrutTy scrutEval
    rw [hScEq] at scrutEval
    have scrutTyEq : srcRes.2.2 = .scalar w.scalar :=
      atomSrc_typed before.agrees hTyped.scrutTy hSrc.1
    have hWideEq : Ty.isWide low.scope.width srcRes.2.2 = Ty.isWide width (.scalar w.scalar) := by
      rw [scrutTyEq, before.inv.scopeWidth]
    let start : SwitchStart width :=
      ⟨term, run, low, chk, st, fst, out, srcRes.2.2, midSrc, w.scalar, w.armsTy, w.dfltTy, n⟩
    have startOk : SwitchStartOk start :=
      ⟨before, g₀, invMid, scrutTyEq, hTyped, ⟨rArms, hBorrowArms⟩, ⟨rDflt, hBorrowDflt⟩, scrutEval,
        eval, soundAll⟩
    have rest := hSrc.2
    by_cases hWide : Ty.isWide width (.scalar w.scalar) = true
    · simp only [hWideEq, hWide, ↓reduceIte] at rest
      obtain ⟨rfl, hw32s⟩ := wide_scalar_w32 hWide
      exact switch_wide_sim startOk ⟨simArms, simDflt⟩ hw32s rest
    · have hNarrow : Ty.isWide width (.scalar w.scalar) = false := Bool.eq_false_iff.2 hWide
      simp only [hWideEq, hNarrow, Bool.false_eq_true, ↓reduceIte] at rest
      exact switch_narrow_sim startOk ⟨simArms, simDflt⟩ hNarrow rest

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
