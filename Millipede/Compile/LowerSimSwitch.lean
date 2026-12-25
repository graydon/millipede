module

import Millipede.Compile.LowerSimValueProofs
public import Millipede.Compile.LowerSimControlProofs

/-!
# The simulation of a `match` on numerals

`switch_sim` proves that a `match` on numerals simulates when its arms and its default do. Its
code finds the scrutinee's word and then runs a chain of tests, one per case, each comparing the
word with the case's numeral into a fresh slot and running the case's arm when they are equal.
`cases_ends` follows the chain to the arm Core runs, or to the default, and `branch_finish`
gives that arm's finish from the state after the tests, which change only temporaries.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {w : Nat} {ctx : Flat.Ctx w}

/-- Arm `k` of a list of arms. -/
@[expose] public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- What the chain of tests of a `match` on numerals needs: 64-bit words, the scrutinee's number
`n` in its operand, whose slot was allocated before the chain, and numbers and cases below
`2 ^ 64`. This is proof-only evidence. -/
public structure ChainReady (alloc : Alloc) (fst : Flat.State w) (op : Flat.Operand) (cases : List Nat)
    (n : Nat) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the operand holds the number -/
  word : op.eval fst.frame = BitVec.ofNat w n
  /-- the operand's slot was allocated before the chain -/
  below : ∀ j, op = .slot j → j < alloc.nextSlot
  /-- the number fits a word -/
  small : n < 2 ^ 64
  /-- the cases fit a word -/
  casesSmall : ∀ c ∈ cases, c < 2 ^ 64

/-- One test of a chain compares the scrutinee's number with `c` into a fresh slot `t` and runs
`thenCode` when they are equal and `elseCode` otherwise, from a state that differs only in that
slot, where the operand still holds the number. -/
public theorem ChainReady.test {alloc : Alloc} {fst : Flat.State w} {op : Flat.Operand} {cases : List Nat}
    {n c t : Nat} {thenCode elseCode : Flat.Stmt} {G : Flat.Outcome w → Prop}
    (ready : ChainReady alloc fst op cases n) (above : alloc.nextSlot ≤ t) (cSmall : c < 2 ^ 64)
    (next :
      ∀ fst',
        OnlyFresh alloc fst fst' →
          op.eval fst'.frame = BitVec.ofNat w n →
          ∃ o, Ends ctx (if n = c then thenCode else elseCode) fst' o ∧ G o) :
    ∃ o,
      Ends ctx (.seq (.bin t .eq op (.imm c)) (.ite (.slot t) thenCode elseCode)) fst o ∧ G o := by
  obtain ⟨bits, word, below, small, -⟩ := ready
  subst bits
  have fresh :=
    OnlyFresh.set (fst := fst) above (Flat.BinOp.eval .eq (op.eval fst.frame) (BitVec.ofNat 64 c))
  obtain ⟨o, ends, goal⟩ := next _ fresh (by rw [fresh.operand below, word])
  refine ⟨o, Ends.seq_normal (Reaches.bin _ _ _ _ _) ?_, goal⟩
  by_cases same : n = c
  · subst same; exact Ends.ite_true (by simp [Flat.BinOp.eval, word]) (by simpa using ends)
  · refine Ends.ite_false ?_ (by simpa [same] using ends)
    simp only [Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, word]
    exact ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n c small cSmall).1 h) same

/-- The chain of tests that `lowerCases` writes runs the arm of the first case equal to the
scrutinee's number, or the default when there is none, from a state that differs from the chain's
first only in temporaries. -/
private theorem cases_ends {scope : Scope} {dflt : Flat.Stmt} {op : Flat.Operand} {dest : Dest}
    {G : Flat.Outcome w → Prop} {n : Nat} :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst : Flat.State w),
      lowerCases scope cases arms dflt op dest m = .ok (code, m') →
        ChainReady m fst op cases n →
        (firstCase cases n = none →
          ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx dflt fst' o ∧ G o) →
        (∀ k arm m₀ m₀' armCode,
          firstCase cases n = some k →
            armAt arms k = some arm →
            lowerExp scope arm dest m₀ = .ok (armCode, m₀') →
            Alloc.Grows m m₀ →
            Alloc.Grows m₀' m' →
            ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx armCode fst' o ∧ G o) →
        ∃ o, Ends ctx code fst o ∧ G o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    simp only [lowerCases_cons_cons, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain
      ⟨⟨tc, test⟩, a₁, ⟨t, a₀, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, armCode, a₂, armOk', others, a₃,
        othersOk, rfl, rfl⟩ :=
      lowered
    have gArm := lowerExp_grows _ _ _ _ _ _ armOk'
    have gOthers := lowerCases_grows _ _ _ _ _ _ _ _ _ othersOk
    have grows₁ : Alloc.Grows m a₂ :=
      ⟨by
        have := gArm.slots; simp only at this; omega, gArm.top, gArm.size, gArm.fit, gArm.align,
        gArm.work⟩
    refine ready.test (Nat.le_refl _) (ready.casesSmall c (by simp)) fun fst₁ fresh₁ word => ?_
    by_cases same : n = c
    · subst same
      simpa using
        armOk 0 arm _ _ armCode (by simp [firstCase]) rfl armOk' (Alloc.Grows.bump m 1) gOthers fst₁
          fresh₁
    have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
      simp [firstCase, Ne.symm same]
    simpa [same] using
      cases_ends cs rest a₂ _ others fst₁ othersOk
        ⟨ready.bits, word, fun j h => Nat.lt_of_lt_of_le (ready.below j h) grows₁.slots,
          ready.small, fun c' h => ready.casesSmall c' (by simp [h])⟩
        (fun none fst' fresh =>
          dfltOk (by simp [rest', none]) fst' (fresh₁.trans (fresh.mono grows₁.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh =>
          armOk (k + 1) arm' m₀ m₀' code' (by simp [rest', first]) (by simpa [armAt] using at_) low
            (grows₁.trans g₀) g₁ fst' (fresh₁.trans (fresh.mono grows₁.slots)))
  | [], .cons _ _, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_nil_cons] at lowered
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCases_cons_nil] at lowered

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
    simp only [armAt, Option.some.injEq] at h; subst h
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
    obtain ⟨ta, ha, trest, hrest, joined⟩ := by simpa only [Check.casesTy, except_bind_ok] using h
    have both := join_some joined
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_; subst at_; exact ⟨ta, ha, both.1⟩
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
    obtain ⟨ra, ha, rrest, hrest, -⟩ := by simpa only [Borrow.borrowCases, except_bind_ok] using h
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_; subst at_; exact ⟨ra, ha⟩
    | succ k => exact borrowCases_at hrest at_
  | .nil, _, _, _, _, at_ => by simp [armAt] at at_

/-! ## `match` on numerals -/

/-- How the checker sees a `match` on numerals: a scalar scrutinee, cases that fit its type,
and arms and a default whose types join into the `match`'s. -/
public theorem typed_switch {ctx : Check.Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} {ty : Option Ty} (h : Check.typeOf ctx (.switch scrut cases arms dflt) = .ok ty) :
    ∃ s armsTy dfltTy,
      Check.atomTy ctx scrut = .ok (.scalar s) ∧
        s ≠ .i32 ∧
        (∀ c ∈ cases, c < s.size ctx.width) ∧
        Check.casesTy ctx cases.length arms = .ok armsTy ∧
        Check.typeOf ctx dflt = .ok dfltTy ∧
        Check.join armsTy dfltTy "the arms of a `match`" = .ok ty := by
  obtain ⟨t, typed, rest⟩ := by simpa only [Check.typeOf, except_bind_ok] using h
  cases t <;> simp only [throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at rest
  split at rest
  · next
      hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨armsTy, hArms, dfltTy, hDflt, hJoin⟩ := by simpa only [except_bind_ok] using rest
      exact ⟨_, armsTy, dfltTy, typed, hcond.1, hcond.2, hArms, hDflt, hJoin⟩
  · cases rest

/-- A `match` on numerals simulates when its arms and its default do. The scrutinee's code
leaves its word, `cases_ends` follows the chain of tests to the arm Core runs or to the default,
and `branch_ends` gives that branch's finish as the `match`'s. -/
public theorem switch_sim (width : Width) {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (simArms : ArmsSim width arms) (simDflt : ExpSim width dflt) :
    ExpSim width (.switch scrut cases arms dflt) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨c, op⟩, m₁, h₁, dfltCode, m₂, h₂, chain, _, h₃, lowCode, rfl⟩ := by
    simpa only [lowerExp_switch, M.bind_ok, M.pure_ok, seqs] using before.lowered
  dsimp only at h₃
  obtain ⟨s, armsTy, dfltTy, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨-, -, _, borrowArms, _, borrowDflt, -⟩ := borrowed
  have both := join_some joined
  have bits := before.inv.runOk.bits
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := lowerExp_grows _ _ _ _ _ _ h₂
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval soundAll
  cases hn : scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
    simp only [hn] at eval soundAll
    obtain ⟨s', vScrut⟩ : ∃ s, scrut.eval width st.cells = some (.scalar s n) := by
      cases hn' : Atom.eval width st.cells scrut <;> simp only [Atom.evalNat, hn'] at hn
      · cases hn
      · cases ‹Val› <;> cases hn; exact ⟨_, rfl⟩
    have inv₀ := before.inv.tick
    obtain ⟨fuel₁, fst₁, exec₁, fresh₁, word⟩ := atomOperand_word inv₀ h₁ vScrut
    -- the scrutinee is of its type, which is not `Int32`, so its word is its number
    obtain rfl := inv₀.atom_scalar before.agrees scrutTy vScrut
    rw [Scalar.word_of_ne notI32] at word
    have start :
      ∀ {fst'},
        OnlyFresh m₂ fst₁ fst' → OnlyFresh low.before { fst with cost := fst.cost + 1 } fst' :=
      fun fresh => fresh₁.trans (fresh.mono (g₁.trans g₂).slots)
    obtain ⟨o, ends, finish⟩ :=
      cases_ends (ctx := run.flat) (G := Finish run low.scope low.before chk.ty low.dest fst out)
        cases arms m₂ _ chain fst₁ h₃
        { bits, word
          below := fun j hj => Nat.lt_of_lt_of_le (atomOperand_below inv₀ (hj ▸ h₁)) g₂.slots
          small := Nat.lt_of_lt_of_le (inv₀.atom_lt vScrut) (Scalar.size_le_64 bits s')
          casesSmall := fun c' mem =>
            Nat.lt_of_lt_of_le (fits c' mem)
              (by
                rw [before.agrees.width.trans before.inv.scopeWidth];
                exact Scalar.size_le_64 bits s') }
        (fun none fst' fresh => by
          simp only [none] at eval soundAll
          exact
            branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₁, m₂, dfltCode⟩) simDflt
              ⟨h₂, g₁, lowerCases_grows _ _ _ _ _ _ _ _ _ h₃, dfltTyped, both.2, ⟨_, borrowDflt⟩,
                ⟨fun x h => by simp [callSites, h], fun x h => by simp [externSites, h], fun x h =>
                  by simp [syscallSites, h]⟩⟩
              before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
        (fun k arm m₀ m₀' armCode first at_ lowArm g g' fst' fresh => by
          have ar := armAt_some at_
          simp only [first, ar.eval, ar.visit] at eval soundAll
          obtain ⟨tk, armTyped, same⟩ := casesTy_at armsTyped at_
          exact
            branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₀, m₀', armCode⟩)
              (ar.sim width simArms)
              ⟨lowArm, g₁.trans (g₂.trans g), g', armTyped, fun t ht => both.1 t (same t ht),
                borrowCases_at borrowArms at_,
                ⟨fun x h => by simp [callSites, ar.calls x h], fun x h => by
                  simp [externSites, ar.externs x h], fun x h => by
                  simp [syscallSites, ar.syscalls x h]⟩⟩
              before (start fresh) (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
    obtain ⟨fueled, fuel, ran⟩ :=
      Ends.seq_normal (Reaches.tick (ctx := run.flat) fst 1) (Ends.seq_normal ⟨fuel₁, exec₁⟩ ends)
    exact
      ⟨fuel, by
        rw [← lowCode, ran]; exact finish⟩

end Millipede.Lower.Sim
