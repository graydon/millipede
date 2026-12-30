module

import Millipede.Compile.LowerSimValueProofs
public import Millipede.Compile.LowerSimControlProofs

/-!
# The simulation of a `match` on numerals and shared tag-test chains

`switch_sim` proves that a `match` on numerals simulates when its arms and its default do. Its
code finds the scrutinee's word (or 32-bit limb pair on 32-bit targets for 64-bit scalars) and
then runs a chain of tests, one per case, each comparing the scrutinee with the case's numeral
into a fresh slot and running the case's arm when they are equal.

`TagChain` and `TagChain.ends` factor the shared structural chain induction over `ExpList` used
by `lowerCases`, `lowerCasesWide`, and `lowerArms` (in `LowerSimMatch`). `branch_ends` supplies
the chosen arm's or default's `Finish` from the state after the tests, which change only
temporaries.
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
  have fresh := OnlyFresh.set (fst := step.fst) ob.above testVal
  obtain ⟨o, ends, goal⟩ := ob.next fst₁ fresh (by rw [fresh.operand ready.below, ready.word])
  refine
    ⟨o, Ends.seq_normal (Reaches.bin step.fst step.testSlot .eq step.op (.imm step.caseVal)) ?_,
      goal⟩
  by_cases same : step.scrutVal = step.caseVal
  · exact
      Ends.ite_true ⟨step.ctx, .slot step.testSlot, step.thenCode, step.elseCode, fst₁, o⟩
        (by
          have := ready.w_pos
          simp [fst₁, testVal, Flat.BinOp.eval, ready.word, same]
          omega)
        (by simpa [same] using ends)
  · refine Ends.ite_false ?_ (by simpa [same] using ends)
    simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, ready.word]
    exact
      ite_eq_right_iff.2 fun h =>
        absurd ((ofNat_eq_iff step.scrutVal step.caseVal ready.small ob.caseSmall).1 h) same

/-! ## Unified tag-test chain -/

/-- Active position inside a compiled tag-test chain: tag cursor, remaining arms, allocator
bounds, lowered statement, and Flat state. This is data. -/
public structure ChainAt (w : Nat) (Cursor : Type) where
  /-- tag cursor (remaining case numerals for `switch`, or next tag index for `matchEnum`) -/
  cursor : Cursor
  /-- remaining arm expressions -/
  arms : ExpList
  /-- allocator state before this chain segment -/
  before : Alloc
  /-- allocator state after this chain segment -/
  after : Alloc
  /-- lowered Flat statement for this chain segment -/
  code : Flat.Stmt
  /-- Flat state at entry to this chain segment -/
  fst : Flat.State w

/-- Specification of a compiled tag-test chain (`lowerCases`, `lowerCasesWide`, or `lowerArms`)
over `ExpList`, factoring the shared structural induction into `TagChain.ends`. This is a mix of
data and specifications. -/
public structure TagChain (w : Nat) (Cursor : Type) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- outcome predicate to establish -/
  goal : Flat.Outcome w → Prop
  /-- lowering relation at a chain position -/
  lowers : ChainAt w Cursor → Prop
  /-- chain-entry invariant at a chain position -/
  ready : ChainAt w Cursor → Prop
  /-- base case when no arms remain -/
  onNil :
    ∀ {pos : ChainAt w Cursor},
      pos.arms = .nil → lowers pos → ready pos → ∃ o, Ends ctx pos.code pos.fst o ∧ goal o
  /-- step case when an arm and tail remain, given the inductive handler for the tail -/
  onCons :
    ∀ {arm : Exp} {rest : ExpList} {pos : ChainAt w Cursor},
      pos.arms = .cons arm rest →
        lowers pos →
        ready pos →
        (∀ (cur' : Cursor) (mNext : Alloc) (elseCode : Flat.Stmt) (fst₁ : Flat.State w),
          lowers ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ →
            ready ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ →
            ∃ o, Ends ctx elseCode fst₁ o ∧ goal o) →
        ∃ o, Ends ctx pos.code pos.fst o ∧ goal o

/-- Length of an `ExpList`, used for well-founded induction over the mutually inductive `ExpList`. -/
private def expListLen : ExpList → Nat
  | .nil => 0
  | .cons _ rest => expListLen rest + 1

/-- Walks any compiled tag-test chain (`lowerCases`, `lowerCasesWide`, or `lowerArms`) by
induction on the number of remaining arms in `pos.arms`. -/
public theorem TagChain.ends {w : Nat} {Cursor : Type} (chain : TagChain w Cursor)
    (pos : ChainAt w Cursor) (hLow : chain.lowers pos) (hReady : chain.ready pos) :
    ∃ o, Ends chain.ctx pos.code pos.fst o ∧ chain.goal o := by
  generalize hLen : expListLen pos.arms = n
  induction n generalizing pos with
  | zero =>
    cases hA : pos.arms with
    | nil => exact chain.onNil hA hLow hReady
    | cons _ _ => simp [hA, expListLen] at hLen
  | succ n ih =>
    cases hA : pos.arms with
    | nil => simp [hA, expListLen] at hLen
    | cons arm rest =>
      simp only [hA, expListLen, Nat.add_right_cancel_iff] at hLen
      exact
        chain.onCons hA hLow hReady fun cur' mNext elseCode fst₁ hTail hReady' =>
          ih ⟨cur', rest, mNext, pos.after, elseCode, fst₁⟩ hTail hReady' hLen

/-! ## Wide 64-bit equality test on 32-bit targets -/

/-- Two unequal 64-bit numbers differ in either their low 32 bits or their high 32 bits, so their
word-wise equality conjunction evaluates to zero. -/
private theorem wide_eq_zero_of_ne {n c : Nat} (nSmall : n < 2 ^ 64) (cSmall : c < 2 ^ 64)
    (neq : n ≠ c) :
    Flat.BinOp.eval .band
        (Flat.BinOp.eval .eq (BitVec.ofNat 32 (n % 2 ^ 32)) (BitVec.ofNat 32 (c % 2 ^ 32)))
        (Flat.BinOp.eval .eq (BitVec.ofNat 32 (n / 2 ^ 32)) (BitVec.ofNat 32 (c / 2 ^ 32))) =
      0#32 := by
  simp only [Flat.BinOp.eval]
  by_cases hLo : BitVec.ofNat 32 (n % 2 ^ 32) = BitVec.ofNat 32 (c % 2 ^ 32)
  · have hLoN := congrArg BitVec.toNat hLo
    have hHi : BitVec.ofNat 32 (n / 2 ^ 32) ≠ BitVec.ofNat 32 (c / 2 ^ 32) := fun h => by
      have hHiN := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hLoN hHiN
      omega
    simp [hHi]
  · simp [hLo]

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

/-- One test of a wide chain compares `s.op` (low word) and `hi` (high word) against `s.caseVal`'s
32-bit limbs into `s.alloc.nextSlot .. +2` and branches to `s.thenCode` or `s.elseCode`. -/
private theorem ChainReadyWide.test (s : ChainStep 32) {hi : Flat.Operand}
    (ready : ChainReadyWide s.alloc s.fst s.op hi s.cases s.scrutVal)
    (caseSmall : s.caseVal < 2 ^ 64)
    (next :
      ∀ fst',
        OnlyFresh s.alloc s.fst fst' →
          s.op.eval fst'.frame = BitVec.ofNat 32 (s.scrutVal % 2 ^ 32) →
          hi.eval fst'.frame = BitVec.ofNat 32 (s.scrutVal / 2 ^ 32) →
          ∃ o,
            Ends s.ctx (if s.scrutVal = s.caseVal then s.thenCode else s.elseCode) fst' o ∧
              s.goal o) :
    ∃ o,
      Ends s.ctx
          (seqs
            [.bin s.alloc.nextSlot .eq s.op (.imm (s.caseVal % 2 ^ 32)),
              .bin (s.alloc.nextSlot + 1) .eq hi (.imm (s.caseVal / 2 ^ 32)),
              .bin (s.alloc.nextSlot + 2) .band (.slot s.alloc.nextSlot)
                (.slot (s.alloc.nextSlot + 1)),
              .ite (.slot (s.alloc.nextSlot + 2)) s.thenCode s.elseCode])
          s.fst o ∧
        s.goal o := by
  let xs : List Flat.Stmt :=
    [.bin s.alloc.nextSlot .eq s.op (.imm (s.caseVal % 2 ^ 32)),
      .bin (s.alloc.nextSlot + 1) .eq hi (.imm (s.caseVal / 2 ^ 32)),
      .bin (s.alloc.nextSlot + 2) .band (.slot s.alloc.nextSlot) (.slot (s.alloc.nextSlot + 1))]
  have hHiU :=
    (OnlyFresh.set (fst := s.fst) (Nat.le_refl s.alloc.nextSlot)
          (Flat.BinOp.eval .eq (s.op.eval s.fst.frame)
            (BitVec.ofNat 32 (s.caseVal % 2 ^ 32)))).operand
      fun j hj => ready.below j (.inr hj)
  obtain ⟨fst', r⟩ :=
    FreshPhase.of_isPure (ctx := s.ctx) (a := s.alloc) (b := s.alloc) (code := seqs xs) (stF :=
      s.fst) (Q := fun fst' =>
      fst'.frame.slots (s.alloc.nextSlot + 2) =
        Flat.BinOp.eval .band
          (Flat.BinOp.eval .eq (s.op.eval s.fst.frame) (BitVec.ofNat 32 (s.caseVal % 2 ^ 32)))
          (Flat.BinOp.eval .eq (hi.eval s.fst.frame) (BitVec.ofNat 32 (s.caseVal / 2 ^ 32))))
      (by simp [xs, seqs, isPure])
      (fun d hd => by
        simp only [xs, seqs, pureWrites, List.mem_append, List.mem_singleton] at hd
        omega)
      (Alloc.Grows.refl _)
      (by
        simp only [xs, seqs, runPure, Frame.set_slots, ↓reduceIte, Operand.eval_imm,
          Operand.eval_slot, show s.alloc.nextSlot ≠ s.alloc.nextSlot + 1 by omega, hHiU])
  obtain ⟨o, ends, goal⟩ :=
    next fst' r.fresh (by rw [r.fresh.operand fun j hj => ready.below j (.inl hj), ready.loWord])
      (by rw [r.fresh.operand fun j hj => ready.below j (.inr hj), ready.hiWord])
  refine ⟨o, Ends.seqs_append (xs := xs) r.reaches ?_ (by simp), goal⟩
  by_cases same : s.scrutVal = s.caseVal
  · exact
      Ends.ite_true ⟨s.ctx, .slot (s.alloc.nextSlot + 2), s.thenCode, s.elseCode, fst', o⟩
        (by
          simp only [Operand.eval_slot, r.post, ready.loWord, ready.hiWord, same, Flat.BinOp.eval]
          decide)
        (by simpa [same] using ends)
  · exact
      Ends.ite_false
        (by
          simp only [Operand.eval_slot, r.post, ready.loWord, ready.hiWord]
          exact wide_eq_zero_of_ne ready.small caseSmall same)
        (by simpa [same] using ends)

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
      ⟨fun _ _ => rfl, fun _ _ => by simp [Borrow.NoAlias.visitArm], fun _ h => h.1, fun _ =>
        List.mem_append_left _, fun _ => List.mem_append_left _, fun _ => List.mem_append_left _⟩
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
  | n + 1, .cons _ rest, _, k, _, h, at_ => by
    obtain ⟨ta, ha, hAfter⟩ := simExBind_ok (by simpa only [Check.casesTy] using h)
    obtain ⟨_, hrest, joined⟩ := simExBind_ok hAfter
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
  | .cons _ rest, k, _, _, h, at_ => by
    obtain ⟨ra, ha, hAfter⟩ := simExBind_ok (by simpa only [Borrow.borrowCases] using h)
    obtain ⟨_, hrest, _⟩ := simExBind_ok hAfter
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
  obtain ⟨t, typed, rest⟩ := simExBind_ok (by simpa only [Check.typeOf] using h)
  cases t <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest
  split at rest
  · next
      hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨armsTy, hArms, hAfter⟩ := simExBind_ok rest
      obtain ⟨dfltTy, hDflt, hJoin⟩ := simExBind_ok hAfter
      exact ⟨_, armsTy, dfltTy, typed, hcond.1, hcond.2, hArms, hDflt, hJoin⟩
  · cases rest

/-- Shared context unpacked at the start of `switch_sim` before branching on scrutinee width.
This is data. -/
private structure SwitchStart (width : Width) where
  /-- the switch term being simulated -/
  term : SwitchTerm
  /-- shared expression simulation context -/
  base : ExpSimCtx width
  /-- the Core outcome of the switch -/
  out : Core.Outcome
  /-- allocator state after `atomSrc` -/
  midSrc : Alloc
  /-- scrutinee scalar type -/
  scalar : Core.Scalar
  /-- checked type of the arms -/
  armsTy : Option Ty
  /-- checked type of the default branch -/
  dfltTy : Option Ty
  /-- scrutinee numeric value -/
  scrutVal : Nat

/-- Whole-switch `Finish` postcondition for `s`. -/
private abbrev SwitchStart.finish {width : Width} (s : SwitchStart width)
    (o : Flat.Outcome width.bits) : Prop :=
  Finish s.base.run s.base.low.scope s.base.low.before s.base.chk.ty s.base.low.dest
    s.base.flatState s.out o

/-- Proof obligations unpacked at the start of `switch_sim`, shared by narrow and wide lowering.
This is proof-only evidence. -/
private structure SwitchStartOk {width : Width} (s : SwitchStart width) : Prop where
  /-- pre-state invariant for the switch expression -/
  before : Before s.base.run s.base.low s.base.chk s.term.exp s.base.state s.base.flatState
  /-- every arm expression simulates -/
  simArms : ArmsSim width s.term.arms
  /-- the default expression simulates -/
  simDflt : ExpSim width s.term.dflt
  /-- allocator grows across `atomSrc` -/
  growsSrc : Alloc.Grows s.base.low.before s.midSrc
  /-- simulation invariant at `s.midSrc` after the switch's tick -/
  invMid :
    Inv s.base.run s.base.low.scope s.midSrc s.base.state.tick
      { s.base.flatState with cost := s.base.flatState.cost + 1 }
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

/-- Parameterizes `TagChain` over narrow (`lowerCases`) vs wide (`lowerCasesWide`) switch chains,
so both widths share `switch_after_scrut` and `switch_chain_ends`. This is a mix of data and
specifications. -/
private structure SwitchChainMode {width : Width} (s : SwitchStart width) where
  /-- case-chain lowering function parameterized by the default branch code -/
  lowerFn : Flat.Stmt → List Nat → ExpList → Alloc → Except String (Flat.Stmt × Alloc)
  /-- scrutinee-preservation invariant at `(alloc, fst, cases)` -/
  ready : Alloc → Flat.State width.bits → List Nat → Prop
  /-- number of temporary slots bumped before lowering each arm -/
  slotBump : Nat
  /-- lowering the case chain grows the allocator -/
  grows : ∀ {d cs arms m code m'}, lowerFn d cs arms m = .ok (code, m') → Alloc.Grows m m'
  /-- base case: lowering empty lists returns `d` with unchanged allocator -/
  nilPure : ∀ {d m m' code}, lowerFn d [] .nil m = .ok (code, m') → d = code ∧ m = m'
  /-- non-empty cases with empty arms is impossible -/
  noMismatchNil : ∀ {d c cs m m' code}, ¬lowerFn d (c :: cs) .nil m = .ok (code, m')
  /-- empty cases with non-empty arms is impossible -/
  noMismatchCons : ∀ {d arm rest m m' code}, ¬lowerFn d [] (.cons arm rest) m = .ok (code, m')
  /-- cons step unpacks the arm and tail lowering and runs one fresh equality test -/
  stepTest :
    ∀ {d c cs arm rest m m' code fst},
      lowerFn d (c :: cs) (.cons arm rest) m = .ok (code, m') →
        ready m fst (c :: cs) →
        (∀ {armCode afterArm othersCode},
          lowerExp s.base.low.scope arm s.base.low.dest
                { m with nextSlot := m.nextSlot + slotBump } =
              .ok (armCode, afterArm) →
            lowerFn d cs rest afterArm = .ok (othersCode, m') →
            Alloc.Grows afterArm m' →
            ∀ fst₁,
              OnlyFresh m fst fst₁ →
                ready afterArm fst₁ cs →
                ∃ o,
                  Ends s.base.run.flat (if s.scrutVal = c then armCode else othersCode) fst₁ o ∧
                    s.finish o) →
        ∃ o, Ends s.base.run.flat code fst o ∧ s.finish o

/-- Post-scrutinee, post-default state passed into `switch_chain_ends`. This is a mix of data and
specifications. -/
private structure SwitchChainRun {width : Width} {s : SwitchStart width}
    (mode : SwitchChainMode s) where
  /-- start obligations of the enclosing switch -/
  ok : SwitchStartOk s
  /-- allocator state after lowering the scrutinee -/
  afterScrut : Alloc
  /-- allocator state after lowering the default branch -/
  afterDflt : Alloc
  /-- lowered Flat code for the default branch -/
  dfltCode : Flat.Stmt
  /-- Flat state after evaluating the scrutinee -/
  fstScrut : Flat.State width.bits
  /-- allocator grows across the scrutinee -/
  growsScrut : Alloc.Grows s.midSrc afterScrut
  /-- lowering the default branch succeeds -/
  dfltOk :
    lowerExp s.base.low.scope s.term.dflt s.base.low.dest afterScrut = .ok (dfltCode, afterDflt)
  /-- allocator grows across the case chain -/
  growsChain : Alloc.Grows afterDflt s.base.low.after
  /-- evaluating the scrutinee modifies only temporaries above `s.midSrc` -/
  freshScrut :
    OnlyFresh s.midSrc { s.base.flatState with cost := s.base.flatState.cost + 1 } fstScrut

/-- Chain-position invariant carried across `TagChain.ends` for numeral switches. -/
private def switchChainReady {width : Width} {s : SwitchStart width} {mode : SwitchChainMode s}
    (cr : SwitchChainRun mode) (p : ChainAt width.bits (List Nat × Nat)) : Prop :=
  mode.ready p.before p.fst p.cursor.1 ∧
    Alloc.Grows cr.afterDflt p.before ∧
    OnlyFresh cr.afterDflt cr.fstScrut p.fst ∧
    (firstCase p.cursor.1 s.scrutVal = none → firstCase s.term.cases s.scrutVal = none) ∧
    (∀ k,
      firstCase p.cursor.1 s.scrutVal = some k →
        firstCase s.term.cases s.scrutVal = some (p.cursor.2 + k)) ∧
    ∀ k arm, armAt p.arms k = some arm → armAt s.term.arms (p.cursor.2 + k) = some arm

section switchHelpers

-- Shared width, switch start, chain mode, run state, matched arm, allocator bounds, and Flat state.
variable {width : Width} {s : SwitchStart width} {mode : SwitchChainMode s}
  {cr : SwitchChainRun mode} {arm : Exp} {idx : Nat} {mBefore afterArm m₁ : Alloc}
  {armCode chainCode scrutCode : Flat.Stmt} {fst₁ : Flat.State width.bits}
  {Q : Flat.State width.bits → Prop}

/-- When no case matches, the default branch ends with the switch's `Finish`. -/
private theorem switch_dflt_ends (cr : SwitchChainRun mode)
    (hNone : firstCase s.term.cases s.scrutVal = none)
    (fresh : OnlyFresh cr.afterDflt cr.fstScrut fst₁) :
    ∃ o, Ends s.base.run.flat cr.dfltCode fst₁ o ∧ s.finish o := by
  have gDflt := simGrows_lowerExp cr.dfltOk
  have evalDflt := cr.ok.evalBranch
  have soundDflt := cr.ok.soundBranch
  simp only [hNone] at evalDflt soundDflt
  exact
    branch_ends
      ⟨s.base, s.term.exp, s.term.dflt,
        ⟨s.base.low.scope, s.base.low.dest, cr.afterScrut, cr.afterDflt, cr.dfltCode⟩, s.dfltTy,
        fst₁, s.out⟩
      cr.ok.simDflt
      ⟨cr.dfltOk, cr.ok.growsSrc.trans cr.growsScrut, cr.growsChain, cr.ok.typed.dfltTyped,
        (join_some cr.ok.typed.joined).2, cr.ok.borrowDflt,
        ⟨fun _ h => by simp [SwitchTerm.exp, callSites, h], fun _ h => by
          simp [SwitchTerm.exp, externSites, h], fun _ h => by
          simp [SwitchTerm.exp, syscallSites, h]⟩,
        cr.ok.before,
        (cr.freshScrut.mono cr.ok.growsSrc.slots).trans
          (fresh.mono (cr.ok.growsSrc.trans (cr.growsScrut.trans gDflt)).slots),
        fun v m => soundDflt v (List.mem_cons_of_mem _ m), evalDflt⟩

/-- When a switch case matches, the selected arm ends with the switch's `Finish`. -/
private theorem switch_arm_ends (hHit : firstCase s.term.cases s.scrutVal = some idx)
    (hAt : armAt s.term.arms idx = some arm)
    (hArmOk :
      lowerExp s.base.low.scope arm s.base.low.dest
          { mBefore with nextSlot := mBefore.nextSlot + mode.slotBump } =
        .ok (armCode, afterArm))
    (hBounds :
      Alloc.Grows cr.afterDflt mBefore ∧
        Alloc.Grows afterArm s.base.low.after ∧ OnlyFresh cr.afterDflt cr.fstScrut fst₁) :
    ∃ o, Ends s.base.run.flat armCode fst₁ o ∧ s.finish o := by
  have gDflt := simGrows_lowerExp cr.dfltOk
  have ar := armAt_some hAt
  have evalArm := cr.ok.evalBranch
  have soundArm := cr.ok.soundBranch
  simp only [hHit, ar.eval, ar.visit] at evalArm soundArm
  obtain ⟨tk, armTyped, sameTy⟩ := casesTy_at cr.ok.typed.armsTyped hAt
  obtain ⟨_, borrowArms⟩ := cr.ok.borrowArms
  exact
    branch_ends
      ⟨s.base, s.term.exp, arm, ⟨s.base.low.scope, s.base.low.dest, _, _, _⟩, tk, fst₁, s.out⟩
      (ar.sim width cr.ok.simArms)
      ⟨hArmOk,
        cr.ok.growsSrc.trans
          (cr.growsScrut.trans
            (gDflt.trans (hBounds.1.trans (Alloc.Grows.bump mBefore mode.slotBump)))),
        hBounds.2.1, armTyped, fun t ht => (join_some cr.ok.typed.joined).1 t (sameTy t ht),
        borrowCases_at borrowArms hAt,
        ⟨fun x h => by simp [SwitchTerm.exp, callSites, ar.calls x h], fun x h => by
          simp [SwitchTerm.exp, externSites, ar.externs x h], fun x h => by
          simp [SwitchTerm.exp, syscallSites, ar.syscalls x h]⟩,
        cr.ok.before,
        (cr.freshScrut.mono cr.ok.growsSrc.slots).trans
          (hBounds.2.2.mono (cr.ok.growsSrc.trans (cr.growsScrut.trans gDflt)).slots),
        fun v m => soundArm v (List.mem_cons_of_mem _ m), evalArm⟩

/-- Unified switch chain simulation instantiating `TagChain.ends` for both narrow (`lowerCases`)
and wide (`lowerCasesWide`) numeral switches. -/
private theorem switch_chain_ends (cr : SwitchChainRun mode)
    (hLow :
      mode.lowerFn cr.dfltCode s.term.cases s.term.arms cr.afterDflt =
        .ok (chainCode, s.base.low.after))
    (hReady : mode.ready cr.afterDflt cr.fstScrut s.term.cases) :
    ∃ o, Ends s.base.run.flat chainCode cr.fstScrut o ∧ s.finish o :=
  ({      ctx := s.base.run.flat, goal := s.finish
          lowers := fun p =>
            mode.lowerFn cr.dfltCode p.cursor.1 p.arms p.before = .ok (p.code, s.base.low.after)
          ready := switchChainReady cr
          onNil := fun {p} hNil hL hR => by
            rw [hNil] at hL
            cases hc : p.cursor.1 with
            | cons _ _ => exact (mode.noMismatchNil (by rwa [hc] at hL)).elim
            | nil =>
              obtain ⟨hEq, _⟩ := mode.nilPure (by rwa [hc] at hL)
              obtain ⟨_, _, hRest⟩ := hR
              obtain ⟨hFresh, hNone, _⟩ := hRest
              rw [← hEq]
              exact switch_dflt_ends cr (hNone (by simp [hc, firstCase])) hFresh
          onCons := fun {arm rest p} hCons hL hR ih => by
            rw [hCons] at hL
            cases hc : p.cursor.1 with
            | nil => exact (mode.noMismatchCons (by rwa [hc] at hL)).elim
            | cons c cs =>
              rw [hc] at hL
              obtain ⟨hReadyP, hGrowsP, hFreshRest⟩ := hR
              obtain ⟨hFreshP, hNoneMap, hTailMap⟩ := hFreshRest
              obtain ⟨hSomeMap, hArmMap⟩ := hTailMap
              rw [hc] at hReadyP hNoneMap hSomeMap
              rw [hCons] at hArmMap
              refine
                mode.stepTest hL hReadyP fun hArmOk hOthersOk gOthers fst₁ fresh₁ readyTail => ?_
              have gArm :=
                (Alloc.Grows.bump p.before mode.slotBump).trans (simGrows_lowerExp hArmOk)
              have freshStep := hFreshP.trans (fresh₁.mono hGrowsP.slots)
              by_cases same : s.scrutVal = c
              · simpa [same] using
                  switch_arm_ends (cr := cr) (hSomeMap 0 (by simp [firstCase, same]))
                    (hArmMap 0 arm rfl) hArmOk ⟨hGrowsP, gOthers, freshStep⟩
              · have rest' :
                  firstCase (c :: cs) s.scrutVal = (firstCase cs s.scrutVal).map (· + 1) := by
                  simp [firstCase, Ne.symm same]
                simpa [same] using
                  ih (cs, p.cursor.2 + 1) _ _ fst₁ hOthersOk
                    ⟨readyTail, hGrowsP.trans gArm, freshStep, fun hN =>
                      hNoneMap (by simp [rest', hN]), fun k hS => by
                      simpa [Nat.add_assoc, Nat.add_comm 1 k] using
                        hSomeMap (k + 1) (by simp [rest', hS]),
                      fun k arm' hA => by
                      simpa [Nat.add_assoc, Nat.add_comm 1 k] using hArmMap (k + 1) arm' hA⟩ } :
        TagChain width.bits (List Nat × Nat)).ends
    ⟨(s.term.cases, 0), s.term.arms, cr.afterDflt, s.base.low.after, chainCode, cr.fstScrut⟩ hLow
    ⟨hReady, Alloc.Grows.refl _, OnlyFresh.refl _ _, id, fun _ h => by simpa using h, fun _ _ h =>
      by simpa using h⟩

/-- Shared post-scrutinee runner: unpacks the default branch and case chain, executes the
scrutinee `FreshPhase` followed by `switch_chain_ends`, and wraps `.tick 1`. -/
private theorem switch_after_scrut (ok : SwitchStartOk s)
    (hRest :
      (do
            let dfltCode ← lowerExp s.base.low.scope s.term.dflt s.base.low.dest
            let chain ← mode.lowerFn dfltCode s.term.cases s.term.arms
            pure (seqs [.tick 1, scrutCode, chain]))
          m₁ =
        .ok (s.base.low.code, s.base.low.after))
    (scrutPh :
      FreshPhase s.base.run.flat s.midSrc m₁ scrutCode
        { s.base.flatState with cost := s.base.flatState.cost + 1 } Q)
    (mkReady :
      ∀ {dfltCode : Flat.Stmt} {m₂ : Alloc} {fst₁ : Flat.State width.bits},
        lowerExp s.base.low.scope s.term.dflt s.base.low.dest m₁ = .ok (dfltCode, m₂) →
          Q fst₁ → mode.ready m₂ fst₁ s.term.cases) :
    ∃ fuel, s.finish (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨dfltCode, m₂, hDflt⟩ := simBind_ok hRest
  obtain ⟨chain, _, hChain⟩ := simBind_ok hDflt.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hChain.2
  simp only [seqs] at codeEq
  obtain ⟨fst₁, rScrut⟩ := scrutPh
  obtain ⟨o, ends, finish⟩ :=
    switch_chain_ends
      ⟨ok, m₁, m₂, dfltCode, fst₁, rScrut.grows, hDflt.1, mode.grows hChain.1, rScrut.fresh⟩
      hChain.1 (mkReady hDflt.1 rScrut.post)
  obtain ⟨_, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick (ctx := s.base.run.flat) s.base.flatState 1)
      (Ends.seq_normal rScrut.reaches ends)
  exact ⟨fuel, by simpa only [← codeEq, ran] using finish⟩

end switchHelpers

section switchStep

-- Shared switch start, default code, operands, case components, allocators, and Flat state.
variable {width : Width} {s : SwitchStart width} {s32 : SwitchStart .w32}
  {dfltCode code : Flat.Stmt} {op alo ahi : Flat.Operand} {c : Nat} {cs : List Nat} {arm : Exp}
  {rest : ExpList} {m m' : Alloc} {fst : Flat.State width.bits} {fst32 : Flat.State 32}

/-- One step of `lowerCasesWide` unpacks the arm and tail and executes `ChainReadyWide.test`. -/
private theorem switch_wide_step
    (hL :
      lowerCasesWide s32.base.low.scope (c :: cs) (.cons arm rest) dfltCode alo ahi
          s32.base.low.dest m =
        .ok (code, m'))
    (hR : ChainReadyWide m fst32 alo ahi (c :: cs) s32.scrutVal)
    (cont :
      ∀ {armCode afterArm othersCode},
        lowerExp s32.base.low.scope arm s32.base.low.dest { m with nextSlot := m.nextSlot + 3 } =
            .ok (armCode, afterArm) →
          lowerCasesWide s32.base.low.scope cs rest dfltCode alo ahi s32.base.low.dest afterArm =
            .ok (othersCode, m') →
          Alloc.Grows afterArm m' →
          ∀ fst₁,
            OnlyFresh m fst32 fst₁ →
              ChainReadyWide afterArm fst₁ alo ahi cs s32.scrutVal →
              ∃ o,
                Ends s32.base.run.flat (if s32.scrutVal = c then armCode else othersCode) fst₁ o ∧
                  s32.finish o) :
    ∃ o, Ends s32.base.run.flat code fst32 o ∧ s32.finish o := by
  simp only [lowerCasesWide, testEq] at hL
  obtain ⟨_, _, hLo⟩ := simBind_ok hL
  have hLoP := simFresh_bind_ok hLo.1
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hLoP
  obtain ⟨_, _, hHi⟩ := simBind_ok hLo.2
  have hHiP := simFresh_bind_ok hHi.1
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hHiP
  obtain ⟨armCode, afterArm, hArm⟩ := simBind_ok (simFresh_bind_ok hHi.2)
  obtain ⟨othersCode, afterOthers, hOthers⟩ := simBind_ok hArm.2
  obtain ⟨hCode, rfl⟩ := M.pure_ok.1 hOthers.2
  have hArm3 :
    lowerExp s32.base.low.scope arm s32.base.low.dest { m with nextSlot := m.nextSlot + 3 } =
      .ok (armCode, afterArm) := by
    simpa only [Nat.add_assoc] using hArm.1
  have gArm := (Alloc.Grows.bump m 3).trans (simGrows_lowerExp hArm3)
  rw [← hCode]
  dsimp only
  simp only [Nat.add_assoc]
  exact
    hR.test
      ⟨s32.base.run.flat, m, fst32, alo, c :: cs, s32.scrutVal, c, m.nextSlot, armCode, othersCode,
        _⟩
      (hR.casesSmall c (by simp)) fun fst' fresh' loW hiW =>
      cont hArm3 hOthers.1
        (lowerCasesWide_grows rest s32.base.low.scope cs dfltCode alo ahi s32.base.low.dest afterArm
          othersCode afterOthers hOthers.1)
        fst' fresh'
        ⟨loW, hiW, fun j hj => Nat.lt_of_lt_of_le (hR.below j hj) gArm.slots, hR.small,
          fun c' hc' => hR.casesSmall c' (by simp [hc'])⟩

/-- One step of `lowerCases` unpacks the arm and tail and executes `ChainReady.test`. -/
private theorem switch_narrow_step
    (hL :
      lowerCases s.base.low.scope (c :: cs) (.cons arm rest) dfltCode op s.base.low.dest m =
        .ok (code, m'))
    (hR : ChainReady m fst op (c :: cs) s.scrutVal)
    (cont :
      ∀ {armCode afterArm othersCode},
        lowerExp s.base.low.scope arm s.base.low.dest { m with nextSlot := m.nextSlot + 1 } =
            .ok (armCode, afterArm) →
          lowerCases s.base.low.scope cs rest dfltCode op s.base.low.dest afterArm =
            .ok (othersCode, m') →
          Alloc.Grows afterArm m' →
          ∀ fst₁,
            OnlyFresh m fst fst₁ →
              ChainReady afterArm fst₁ op cs s.scrutVal →
              ∃ o,
                Ends s.base.run.flat (if s.scrutVal = c then armCode else othersCode) fst₁ o ∧
                  s.finish o) :
    ∃ o, Ends s.base.run.flat code fst o ∧ s.finish o := by
  simp only [lowerCases_cons_cons, testEq] at hL
  obtain ⟨_, _, hTest⟩ := simBind_ok hL
  have hTestP := simFresh_bind_ok hTest.1
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hTestP
  obtain ⟨armCode, afterArm, hArm⟩ := simBind_ok hTest.2
  obtain ⟨othersCode, afterOthers, hOthers⟩ := simBind_ok hArm.2
  obtain ⟨hCode, rfl⟩ := M.pure_ok.1 hOthers.2
  have gArm := (Alloc.Grows.bump m 1).trans (simGrows_lowerExp hArm.1)
  rw [← hCode]
  exact
    hR.test
      ⟨s.base.run.flat, m, fst, op, c :: cs, s.scrutVal, c, m.nextSlot, armCode, othersCode, _⟩
      ⟨Nat.le_refl _, hR.casesSmall c (by simp), fun fst' fresh' word =>
        cont hArm.1 hOthers.1
          (lowerCases_grows rest s.base.low.scope cs dfltCode op s.base.low.dest afterArm othersCode
            afterOthers hOthers.1)
          fst' fresh'
          ⟨hR.w_pos, word, fun j hj => Nat.lt_of_lt_of_le (hR.below j hj) gArm.slots, hR.small,
            fun c' hc' => hR.casesSmall c' (by simp [hc'])⟩⟩

end switchStep

/-- A 64-bit scalar `match` on a 32-bit target simulates when its arms and default do. -/
private theorem switch_wide_sim {s : SwitchStart .w32} (ok : SwitchStartOk s)
    (hw32s : s.scalar = .u64 ∨ s.scalar = .i64)
    (rest :
      (do
            let (c, alo, ahi) ← atomWide s.base.low.scope s.term.scrut
            let dfltCode ← lowerExp s.base.low.scope s.term.dflt s.base.low.dest
            let chain ←
              lowerCasesWide s.base.low.scope s.term.cases s.term.arms dfltCode alo ahi
                  s.base.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.base.low.code, s.base.low.after)) :
    ∃ fuel, s.finish (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨wideRes, m₁, hWide⟩ := simBind_ok rest
  obtain ⟨wideCode, alo, ahi⟩ := wideRes
  have hwLt : Width.w32.bytes < s.scalar.bytes .w32 := by
    rcases hw32s with h | h <;> simp [h, Scalar.bytes, Width.bytes, Width.w32]
  have hbelow := atomWide_below ok.invMid ok.scrutEval hWide.1
  exact
    switch_after_scrut (mode :=
      { lowerFn := fun d cs arms =>
          lowerCasesWide s.base.low.scope cs arms d alo ahi s.base.low.dest
        ready := fun m fst cs => ChainReadyWide m fst alo ahi cs s.scrutVal
        slotBump := 3
        grows := fun {d cs arms m code m'} h =>
          lowerCasesWide_grows arms s.base.low.scope cs d alo ahi s.base.low.dest m code m' h
        nilPure := M.pure_ok.1
        noMismatchNil := by simp [lowerCasesWide]
        noMismatchCons := by simp [lowerCasesWide]
        stepTest := fun hL hR cont => switch_wide_step hL hR cont }) ok hWide.2
      (FreshPhase.of_atomWide (call := ⟨s.term.scrut, s.scalar, s.scrutVal, wideCode, alo, ahi, m₁⟩)
        ok.invMid ⟨hWide.1, ok.scrutEval, hwLt⟩)
      fun hDflt hWords =>
      ⟨hWords.1, hWords.2, fun j hj =>
        Nat.lt_of_lt_of_le (hbelow j (by rcases hj with hj | hj <;> simp [hj, operandSlots]))
          (simGrows_lowerExp hDflt).slots,
        by
        rcases hw32s with h | h <;>
          simpa [h, Scalar.size] using ok.before.inv.tick.atom_lt ok.scrutEval,
        fun c' mem => by
        have hfit := ok.typed.fits c' mem
        rw [ok.before.agrees.width] at hfit
        rcases hw32s with h | h <;> simpa [h, Scalar.size] using hfit⟩

/-- A narrow scalar type's size fits within `2 ^ width.bits`. -/
private theorem narrow_scalar_size_le {width : Width} {sc : Core.Scalar}
    (hNarrow : Ty.isWide width (.scalar sc) = false) : sc.size width ≤ 2 ^ width.bits := by
  have hnb : sc.bytes width ≤ width.bytes :=
    Nat.le_of_not_lt fun hlt => by simp [Ty.isWide, hlt] at hNarrow
  rcases width.valid with h | h <;> cases sc <;>
    simp [Scalar.bytes, Scalar.size, Width.bytes, h] at hnb ⊢ <;>
    omega

/-- A word-sized scalar `match` simulates when its arms and default do. -/
private theorem switch_narrow_sim {width : Width} {s : SwitchStart width} (ok : SwitchStartOk s)
    (hNarrow : Ty.isWide width (.scalar s.scalar) = false)
    (rest :
      (do
            let (c, op) ← atomOperand s.base.low.scope s.term.scrut
            let dfltCode ← lowerExp s.base.low.scope s.term.dflt s.base.low.dest
            let chain ←
              lowerCases s.base.low.scope s.term.cases s.term.arms dfltCode op s.base.low.dest
            pure (seqs [.tick 1, c, chain]))
          s.midSrc =
        .ok (s.base.low.code, s.base.low.after)) :
    ∃ fuel, s.finish (Flat.exec s.base.run.flat fuel s.base.low.code s.base.flatState) := by
  obtain ⟨opRes, m₁, hOp⟩ := simBind_ok rest
  obtain ⟨opCode, op⟩ := opRes
  have hle := narrow_scalar_size_le hNarrow
  exact
    switch_after_scrut (mode :=
      { lowerFn := fun d cs arms => lowerCases s.base.low.scope cs arms d op s.base.low.dest
        ready := fun m fst cs => ChainReady m fst op cs s.scrutVal
        slotBump := 1
        grows := fun {d cs arms m code m'} h =>
          lowerCases_grows arms s.base.low.scope cs d op s.base.low.dest m code m' h
        nilPure := M.pure_ok.1
        noMismatchNil := by simp [lowerCases_cons_nil]
        noMismatchCons := by simp [lowerCases_nil_cons]
        stepTest := fun hL hR cont => switch_narrow_step hL hR cont }) ok hOp.2
      (FreshPhase.of_atomOperand ok.invMid hOp.1 ok.scrutEval) fun hDflt opWord =>
      ⟨by rcases width.valid with h | h <;> simp [h], by
        simpa only [Scalar.word_of_ne width ok.typed.notI32] using opWord, fun j hj =>
        Nat.lt_of_lt_of_le
          (atomOperand_below (c :=
            ⟨s.base.run, s.base.low.scope, s.midSrc, s.base.state.tick,
              { s.base.flatState with cost := s.base.flatState.cost + 1 }⟩)
            ok.invMid ⟨s.term.scrut, opCode, j, m₁⟩
            (by
              subst hj
              exact hOp.1))
          (simGrows_lowerExp hDflt).slots,
        Nat.lt_of_lt_of_le (ok.before.inv.tick.atom_lt ok.scrutEval) hle, fun c' mem =>
        Nat.lt_of_lt_of_le
          (by
            simpa only [ok.before.agrees.width, ok.before.inv.scopeWidth] using
              ok.typed.fits c' mem)
          hle⟩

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
leaves its word (or 32-bit limb pair), `switch_chain_ends` follows the chain of tests to the arm
Core runs or to the default, and `branch_ends` gives that branch's finish as the `match`'s. -/
public theorem switch_sim (width : Width) (term : SwitchTerm) (simArms : ArmsSim width term.arms)
    (simDflt : ExpSim width term.dflt) : ExpSim width term.exp := by
  intro run low chk st fst out before eval
  obtain ⟨srcRes, midSrc, hSrc⟩ :=
    simBind_ok (by simpa only [SwitchTerm.exp, lowerExp_switch] using before.lowered)
  obtain ⟨srcCode, srcKind, srcTy⟩ := srcRes
  obtain ⟨scalar, armsTy, hTyRest⟩ := typed_switch term before.typed
  obtain ⟨dfltTy, hTyped⟩ := hTyRest
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, _, hAfterScrut⟩ :=
    simExBind_ok (by simpa only [SwitchTerm.exp, Borrow.borrowExp] using borrowed)
  obtain ⟨rArms, hBorrowArms, hAfterArms⟩ := simExBind_ok hAfterScrut
  obtain ⟨rDflt, hBorrowDflt, _⟩ := simExBind_ok hAfterArms
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [SwitchTerm.exp, Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hn : term.scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
    simp only [hn] at eval soundAll
    obtain ⟨_, scrutEval⟩ := evalNat_some_eval hn
    have inv₀ := before.inv.tick
    have g₀ := simGrows_atomSrc hSrc.1
    rw [inv₀.atom_scalar before.agrees hTyped.scrutTy scrutEval] at scrutEval
    have scrutTyEq : srcTy = .scalar scalar :=
      atomSrc_typed before.agrees
        ⟨term.scrut, .scalar scalar, low.before, midSrc, srcCode, srcKind, srcTy⟩ hTyped.scrutTy
        hSrc.1
    have hWideEq : Ty.isWide low.scope.width srcTy = Ty.isWide width (.scalar scalar) := by
      rw [scrutTyEq, before.inv.scopeWidth]
    let start : SwitchStart width :=
      ⟨term, ⟨run, low, chk, st, fst⟩, out, midSrc, scalar, armsTy, dfltTy, n⟩
    have startOk : SwitchStartOk start :=
      ⟨before, simArms, simDflt, g₀, inv₀.realloc (inv₀.allocated.grow g₀), hTyped,
        ⟨rArms, hBorrowArms⟩, ⟨rDflt, hBorrowDflt⟩, scrutEval, eval, soundAll⟩
    have rest := hSrc.2
    by_cases hWide : Ty.isWide width (.scalar scalar) = true
    · simp only [hWideEq, hWide, ↓reduceIte] at rest
      obtain ⟨rfl, hw32s⟩ := wide_scalar_w32 hWide
      exact switch_wide_sim startOk hw32s rest
    · have hNarrow := Bool.eq_false_iff.2 hWide
      simp only [hWideEq, hNarrow, Bool.false_eq_true, ↓reduceIte] at rest
      exact switch_narrow_sim startOk hNarrow rest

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
