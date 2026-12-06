module

public import Millipede.Compile.LowerSimValueProofs
public import Millipede.Compile.LowerSimMatch
public import Millipede.Compile.LowerSimControlProofs

/-!
# The simulation of a `match` on numerals

`switch_sim` proves that a `match` on numerals simulates when its arms and its default do. Its
code finds the scrutinee's word and then runs a chain of tests, one per case, each comparing the
word with the case's numeral into a fresh slot and running the case's arm when they are equal.
`cases_ends` follows the chain to the arm Core runs, or to the default, and `branch_finish`
gives that arm's finish from the state after the tests, which change only temporaries.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

variable {w : Nat} {ctx : Flat.Ctx w}

theorem Ends.ite_true {cond : Flat.Operand} {a b : Flat.Stmt} {st : Flat.State w}
    {out : Flat.Outcome w} (nonzero : cond.eval st.frame ≠ 0) (h : Ends ctx a st out) :
    Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

@[simp] theorem Operand.eval_slot (frame : Flat.Frame w) (k : Nat) :
    (Flat.Operand.slot k).eval frame = frame.slots k := rfl

@[simp] theorem Operand.eval_imm (frame : Flat.Frame w) (v : Nat) :
    (Flat.Operand.imm v).eval frame = BitVec.ofNat w v := rfl

/-- Arm `k` of a list of arms. -/
def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- What the chain of tests of a `match` on numerals needs: 64-bit words, the scrutinee's number
`n` in its operand, whose slot was allocated before the chain, and numbers and cases below
`2 ^ 64`. This is proof-only evidence. -/
structure ChainReady (alloc : Alloc) (fst : Flat.State w) (op : Flat.Operand) (cases : List Nat)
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

/-- The chain of tests that `lowerCases` writes runs the arm of the first case equal to the
scrutinee's number, or the default when there is none, from a state that differs from the chain's
first only in temporaries. -/
theorem cases_ends {scope : Scope} {dflt : Flat.Stmt} {op : Flat.Operand} {dest : Dest}
    {G : Flat.Outcome w → Prop} {n : Nat} :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt)
      (fst : Flat.State w), lowerCases scope cases arms dflt op dest m = .ok (code, m') →
      ChainReady m fst op cases n →
      (firstCase cases n = none → ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx dflt fst' o ∧ G o) →
      (∀ k arm m₀ m₀' armCode, firstCase cases n = some k → armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') → Alloc.Grows m m₀ →
        Alloc.Grows m₀' m' → ∀ fst', OnlyFresh m fst fst' → ∃ o, Ends ctx armCode fst' o ∧ G o) →
      ∃ o, Ends ctx code fst o ∧ G o
  | [], .nil, m, m', code, fst, lowered, _, dfltOk, _ => by
    simp only [lowerCases, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact dfltOk rfl fst (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, m', code, fst, lowered, ready, dfltOk, armOk => by
    have ih := cases_ends (G := G) (n := n) (scope := scope) (dflt := dflt) (op := op) (dest := dest)
      cs rest
    obtain ⟨bits, word, below, small, casesSmall⟩ := ready
    subst bits
    simp only [lowerCases, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨⟨tc, test⟩, a₁, ⟨t, a₀, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, armCode, a₂, armOk',
      others, a₃, othersOk, rfl, rfl⟩ := lowered
    have gArm := lowerExp_grows _ _ _ _ _ _ armOk'
    have gOthers := lowerCases_grows _ _ _ _ _ _ _ _ _ othersOk
    have cSmall := casesSmall c (by simp)
    -- the test leaves 1 when the number is the case and 0 otherwise
    let eqWord : Word 64 := Flat.BinOp.eval .eq (op.eval fst.frame) (BitVec.ofNat 64 c)
    let fst₁ : Flat.State 64 := { fst with frame := fst.frame.set m.nextSlot eqWord }
    have fresh₁ : OnlyFresh m fst fst₁ := OnlyFresh.set (Nat.le_refl _) _
    have tested : Reaches ctx (.bin m.nextSlot .eq op (.imm c)) fst fst₁ := Reaches.bin _ _ _ _ _
    by_cases same : n = c
    · subst same
      have nonzero : (Flat.Operand.slot m.nextSlot).eval fst₁.frame ≠ 0 := by
        simp [fst₁, eqWord, Flat.BinOp.eval, word]
      obtain ⟨o, ends, goal⟩ := armOk 0 arm _ _ armCode (by simp [firstCase]) rfl armOk'
        ⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩ gOthers fst₁ fresh₁
      exact ⟨o, Ends.seq_normal tested (Ends.ite_true nonzero ends), goal⟩
    · have zero : (Flat.Operand.slot m.nextSlot).eval fst₁.frame = 0 := by
        simp only [fst₁, eqWord, Operand.eval_slot, Frame.set_slots, ↓reduceIte, Flat.BinOp.eval,
          word]
        exact ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n c small cSmall).1 h) same
      have grows₁ : Alloc.Grows m a₂ := ⟨by have := gArm.slots; simp only at this; omega,
        gArm.top, gArm.size, gArm.fit⟩
      have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by
        simp [firstCase, Ne.symm same]
      obtain ⟨o, ends, goal⟩ := ih a₂ _ others fst₁ othersOk
        { bits := rfl
          word := by
            cases op with
            | imm _ => exact word
            | slot j =>
              have := below j rfl
              simpa [fst₁, show j ≠ m.nextSlot by omega] using word
          below := fun j h => Nat.lt_of_lt_of_le (below j h) grows₁.slots
          small, casesSmall := fun c' h => casesSmall c' (by simp [h]) }
        (fun none fst' fresh => dfltOk (by simp [rest', none]) fst'
          (fresh₁.trans (fresh.mono grows₁.slots)))
        (fun k arm' m₀ m₀' code' first at_ low g₀ g₁ fst' fresh => armOk (k + 1) arm' m₀ m₀' code'
          (by simp [rest', first]) (by simpa [armAt] using at_) low (grows₁.trans g₀) g₁ fst'
          (fresh₁.trans (fresh.mono grows₁.slots)))
      exact ⟨o, Ends.seq_normal tested (Ends.ite_false zero ends), goal⟩
  | [], .cons _ _, _, _, _, _, lowered, _, _, _
  | _ :: _, .nil, _, _, _, _, lowered, _, _, _ => by simp [lowerCases] at lowered

/-! ## Arms -/

/-- Arm `k` of a list runs as the list's arm `k`. -/
theorem evalArm_at {ctx : Core.Ctx} : ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : Core.State},
    armAt arms k = some arm → arms.evalArm ctx k st = arm.eval ctx st
  | .cons _ _, 0, _, _, h => by simp only [armAt, Option.some.injEq] at h; subst h; rfl
  | .cons _ rest, k + 1, _, _, h => evalArm_at (arms := rest) h
  | .nil, _, _, _, h => by simp [armAt] at h

/-- Arm `k` of a list is visited as the list's arm `k`. -/
theorem visitArm_at {ctx : Core.Ctx} : ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : Core.State},
    armAt arms k = some arm → Borrow.NoAlias.visitArm ctx arms k st = Borrow.NoAlias.visits ctx arm st
  | .cons _ _, 0, _, _, h => by
    simp only [armAt, Option.some.injEq] at h; subst h; simp [Borrow.NoAlias.visitArm]
  | .cons _ rest, k + 1, _, _, h => by
    simp only [Borrow.NoAlias.visitArm]; exact visitArm_at (arms := rest) h
  | .nil, _, _, _, h => by simp [armAt] at h

/-- The calls an arm makes are among its list's. -/
theorem armSites_at : ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm →
    (∀ x ∈ callSites arm, x ∈ callSites.armSites arms) ∧
    (∀ x ∈ externSites arm, x ∈ externSites.armSites arms) ∧
    (∀ x ∈ syscallSites arm, x ∈ syscallSites.armSites arms)
  | .cons _ _, 0, _, h => by
    simp only [armAt, Option.some.injEq] at h; subst h
    simp only [callSites.armSites, externSites.armSites, syscallSites.armSites, List.mem_append]
    exact ⟨fun _ m => .inl m, fun _ m => .inl m, fun _ m => .inl m⟩
  | .cons _ rest, k + 1, _, h => by
    obtain ⟨a, b, c⟩ := armSites_at (arms := rest) h
    simp only [callSites.armSites, externSites.armSites, syscallSites.armSites, List.mem_append]
    exact ⟨fun x m => .inr (a x m), fun x m => .inr (b x m), fun x m => .inr (c x m)⟩
  | .nil, _, _, h => by simp [armAt] at h

/-- The common type of two branches is each one's whenever that is some type. -/
theorem join_some {a b c : Option Ty} {what : String} (h : Check.join a b what = .ok c) :
    (∀ t, a = some t → c = some t) ∧ ∀ t, b = some t → c = some t := by
  cases a with
  | none =>
    cases b <;> (simp only [Check.join, Except.ok.injEq] at h; subst h; simp)
  | some s =>
    cases b with
    | none => simp only [Check.join, Except.ok.injEq] at h; subst h; simp
    | some t =>
      simp only [Check.join] at h
      split at h
      · next same =>
        simp only [Except.ok.injEq] at h; subst h
        rw [eq_of_beq same]; simp
      · cases h

/-- Each arm of a `match` on numerals has a type that is the arms' whenever it is some type. -/
theorem casesTy_at {ctx : Check.Ctx} : ∀ {count : Nat} {arms : ExpList} {ty : Option Ty} {k : Nat}
    {arm : Exp}, Check.casesTy ctx count arms = .ok ty → armAt arms k = some arm →
    ∃ tk, Check.typeOf ctx arm = .ok tk ∧ ∀ t, tk = some t → ty = some t
  | n + 1, .cons a rest, ty, k, arm, h, at_ => by
    simp only [Check.casesTy, except_bind_ok] at h
    obtain ⟨ta, ha, trest, hrest, joined⟩ := h
    have both := join_some joined
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at at_; subst at_
      exact ⟨ta, ha, both.1⟩
    | succ k =>
      obtain ⟨tk, typed, same⟩ := casesTy_at (count := n) hrest at_
      exact ⟨tk, typed, fun t ht => both.2 t (same t ht)⟩
  | 0, .nil, _, _, _, _, at_ => by simp [armAt] at at_
  | 0, .cons _ _, _, _, _, h, _ => by simp [Check.casesTy] at h
  | _ + 1, .nil, _, _, _, h, _ => by simp [Check.casesTy] at h

/-- Each arm of a `match` on numerals passes the borrow checker when the arms do. -/
theorem borrowCases_at {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {r : List Borrow.Target},
    Borrow.borrowCases ctx loans live arms = .ok r → armAt arms k = some arm →
    ∃ r', Borrow.borrowExp ctx loans live arm = .ok r'
  | .cons a rest, k, arm, r, h, at_ => by
    simp only [Borrow.borrowCases, except_bind_ok] at h
    obtain ⟨ra, ha, rrest, hrest, -⟩ := h
    cases k with
    | zero => simp only [armAt, Option.some.injEq] at at_; subst at_; exact ⟨ra, ha⟩
    | succ k => exact borrowCases_at hrest at_
  | .nil, _, _, _, _, at_ => by simp [armAt] at at_

/-! ## A branch after a prefix -/

/-- What a branch of a term starts from: the term's lowering, checker's view and destination,
the Core state after the term's tick and the Flat state `fst₀` after its tick, related by `Inv`,
and a later Flat state `fst'` that differs from it only in temporaries. This is proof-only
evidence. -/
structure BranchStart {width : Width} (run : Run width) (low : Lowered) (chk : Checked)
    (target : Target) (st : Core.State) (fst₀ fst' : Flat.State width.bits) : Prop where
  /-- the states are related -/
  inv : Inv run low.scope low.before st fst₀
  /-- the checker's context describes the scope -/
  agrees : Agrees low.scope chk.ctx
  /-- the destination may receive the term's value -/
  dest : ∀ t, chk.ty = some t → DestOk run low.scope low.before fst₀ t low.dest target
  /-- the data block holds what the term allocates -/
  fits : low.after.dataMax ≤ run.dataBytes
  /-- the later state differs only in temporaries -/
  fresh : OnlyFresh low.before fst₀ fst'

/-- A branch of a term that its code runs after code that changes only temporaries ends as the
term finishes. The branch's `Before` comes from the term's, and its finish from the state after
the prefix becomes the term's by `Finish.after`. -/
theorem branch_ends {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {whole e : Exp} {branchLow : Lowered} {ty : Option Ty} {target : Target} {st : Core.State}
    {fst₀ fst' : Flat.State width.bits} {out : Core.Outcome} (sim : ExpSim width e)
    (part : IteBranch low chk whole e branchLow ty)
    (start : BranchStart run low chk target st fst₀ fst') (callees : Callees run whole)
    (sound : ∀ visit ∈ Borrow.NoAlias.visits run.core e st, visit.sound width)
    (eval : e.eval run.core st = some out) :
    ∃ o, Ends run.flat branchLow.code fst' o ∧
      Finish run low.scope low.before chk.ty low.dest target fst₀ out o := by
  have keeps := start.fresh.keeps (run := run) (scope := low.scope) (ty := none)
  have dest := fun t ht => (start.dest t (part.same t ht)).keep keeps part.growsBefore
  obtain ⟨fuel, finish⟩ := sim run ⟨low.scope, low.dest, branchLow.before, branchLow.after,
      branchLow.code⟩ ⟨chk.ctx, ty, chk.loans, chk.liveAfter⟩ target st fst' out
    { lowered := part.lowered
      fits := Nat.le_trans part.growsAfter.size start.fits
      typed := part.typed
      borrowed := part.borrowed
      agrees := start.agrees
      callees := callees.mono part.sites
      inv := (start.fresh.inv start.inv).realloc (start.inv.allocated.grow part.growsBefore)
      sound
      dest := fun t ht => (dest t ht).1 }
    eval
  exact ⟨_, ⟨finish.fueled, fuel, rfl⟩, (finish.retype part.same).after
    ⟨keeps, part.growsBefore, start.inv.allocated,
      fun t ht => ((start.dest t ht).keep keeps part.growsBefore).2⟩⟩

/-! ## `match` on numerals -/

/-- Every arm of a list that simulates simulates. -/
theorem ArmsSim.at {width : Width} : ∀ {arms : ExpList} {k : Nat} {arm : Exp},
    ArmsSim width arms → armAt arms k = some arm → ExpSim width arm
  | .cons _ _, 0, _, h, at_ => by simp only [armAt, Option.some.injEq] at at_; subst at_; exact h.1
  | .cons _ rest, k + 1, _, h, at_ => ArmsSim.at (arms := rest) h.2 at_
  | .nil, _, _, _, at_ => by simp [armAt] at at_

/-- A destination stays one after the tick, which changes only the cost. -/
theorem Before.destTick {width : Width} {run : Run width} {low : Lowered} {chk : Checked}
    {e : Exp} {target : Target} {st : Core.State} {fst : Flat.State width.bits}
    (before : Before run low chk e target st fst) :
    ∀ t, chk.ty = some t →
      DestOk run low.scope low.before { fst with cost := fst.cost + 1 } t low.dest target :=
  fun t ht => ((before.dest t ht).keep (ty' := none) (fst' := { fst with cost := fst.cost + 1 })
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (Alloc.Grows.refl _)).1

/-- How `lower` lowers a `match` on numerals: the scrutinee's operand, the default, and the
chain of tests that ends in the default. -/
theorem lowered_switch {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    {low : Lowered}
    (h : lowerExp low.scope (.switch scrut cases arms dflt) low.dest low.before =
      .ok (low.code, low.after)) :
    ∃ c op m₁ dfltCode m₂ chain, atomOperand low.scope scrut low.before = .ok ((c, op), m₁) ∧
      lowerExp low.scope dflt low.dest m₁ = .ok (dfltCode, m₂) ∧
      lowerCases low.scope cases arms dfltCode op low.dest m₂ = .ok (chain, low.after) ∧
      low.code = .seq (.tick 1) (.seq c chain) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨c, op⟩, m₁, h₁, dfltCode, m₂, h₂, chain, m₃, h₃, eq, rfl⟩ := h
  exact ⟨c, op, m₁, dfltCode, m₂, chain, h₁, h₂, h₃, eq.symm⟩

/-- How the checker sees a `match` on numerals: a scalar scrutinee, cases that fit its type,
and arms and a default whose types join into the `match`'s. -/
theorem typed_switch {ctx : Check.Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.switch scrut cases arms dflt) = .ok ty) :
    ∃ s armsTy dfltTy, Check.atomTy ctx scrut = .ok (.scalar s) ∧
      (∀ c ∈ cases, c < s.size ctx.width) ∧
      Check.casesTy ctx cases.length arms = .ok armsTy ∧ Check.typeOf ctx dflt = .ok dfltTy ∧
      Check.join armsTy dfltTy "the arms of a `match`" = .ok ty := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨t, typed, rest⟩ := h
  cases t with
  | scalar s =>
    simp only at rest
    split at rest
    · next hall =>
      simp only [except_bind_ok] at rest
      obtain ⟨armsTy, harms, dfltTy, hdflt, joined⟩ := rest
      refine ⟨s, armsTy, dfltTy, typed, fun c mem => ?_, harms, hdflt, joined⟩
      simp only [List.all_eq_true, decide_eq_true_eq] at hall
      exact hall c mem
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- How the borrow checker sees a `match` on numerals: its arms and its default each with the
`match`'s loans and live levels. -/
theorem borrowed_switch {chk : Checked} {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp}
    (h : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter
      (.switch scrut cases arms dflt) = .ok result) :
    (∃ r, Borrow.borrowCases chk.ctx chk.loans chk.liveAfter arms = .ok r) ∧
      ∃ r, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter dflt = .ok r := by
  obtain ⟨result, h⟩ := h
  simp only [Borrow.borrowExp, except_bind_ok] at h
  obtain ⟨-, -, r₁, first, r₂, second, -⟩ := h
  exact ⟨⟨r₁, first⟩, ⟨r₂, second⟩⟩

/-- An atom whose value is any scalar has that value. -/
theorem Atom.evalNat_eval {width : Width} {cells : List Val} {a : Atom} {n : Nat}
    (h : a.evalNat width cells = some n) : ∃ s, a.eval width cells = some (.scalar s n) := by
  unfold Atom.evalNat at h
  split at h
  · next s m heq => simp only [Option.some.injEq] at h; subst h; exact ⟨s, heq⟩
  · cases h

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
theorem Scalar.size_le_64 {width : Width} (bits : width.bits = 64) (s : Scalar) :
    s.size width ≤ 2 ^ 64 := by
  cases s <;> simp [Scalar.size, bits]

/-- A `match` on numerals simulates when its arms and its default do. The scrutinee's code
leaves its word, `cases_ends` follows the chain of tests to the arm Core runs or to the default,
and `branch_ends` gives that branch's finish as the `match`'s. -/
theorem switch_sim (width : Width) {scrut : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} (simArms : ArmsSim width arms) (simDflt : ExpSim width dflt) :
    ExpSim width (.switch scrut cases arms dflt) := by
  intro run low chk target st fst out before eval
  obtain ⟨c, op, m₁, dfltCode, m₂, chain, h₁, h₂, h₃, lowCode⟩ := lowered_switch before.lowered
  obtain ⟨s, armsTy, dfltTy, scrutTy, fits, armsTyped, dfltTyped, joined⟩ :=
    typed_switch before.typed
  obtain ⟨borrowArms, borrowDflt⟩ := borrowed_switch before.borrowed
  have both := join_some joined
  have bits := before.inv.runOk.bits
  have coreWidth := before.inv.runOk.coreWidth
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := lowerExp_grows _ _ _ _ _ _ h₂
  have g₃ := lowerCases_grows _ _ _ _ _ _ _ _ _ h₃
  have soundAll := before.sound
  rw [Borrow.NoAlias.visits.eq_def] at soundAll
  simp only [Exp.eval, coreWidth] at eval soundAll
  cases hn : scrut.evalNat width st.cells with
  | none => simp [hn] at eval
  | some n =>
  simp only [hn] at eval soundAll
  obtain ⟨s', vScrut⟩ := Atom.evalNat_eval hn
  have inv₀ := before.inv.tick 1
  obtain ⟨fuel₁, fst₁, exec₁, fresh₁, word⟩ := atomOperand_word inv₀ h₁ vScrut
  have nSmall := Nat.lt_of_lt_of_le (inv₀.atom_lt vScrut) (Scalar.size_le_64 bits s')
  have ctxWidth : chk.ctx.width = width := before.agrees.width.trans before.inv.scopeWidth
  have start : ∀ fst', OnlyFresh low.before { fst with cost := fst.cost + 1 } fst' →
      BranchStart run low chk target st.tick { fst with cost := fst.cost + 1 } fst' :=
    fun fst' fresh => ⟨inv₀, before.agrees, before.destTick, before.fits, fresh⟩
  have callSub : ∀ x ∈ callSites dflt, x ∈ callSites (.switch scrut cases arms dflt) :=
    fun x h => by simp [callSites, h]
  obtain ⟨o, ends, finish⟩ := cases_ends (ctx := run.flat)
    (G := Finish run low.scope low.before chk.ty low.dest target { fst with cost := fst.cost + 1 }
      out) cases arms m₂ low.after chain fst₁ h₃
    { bits, word
      below := fun j hj => Nat.lt_of_lt_of_le (atomOperand_below inv₀ (hj ▸ h₁)) g₂.slots
      small := nSmall
      casesSmall := fun c' mem => Nat.lt_of_lt_of_le (fits c' mem)
        (by rw [ctxWidth]; exact Scalar.size_le_64 bits s) }
    (fun none fst' fresh => by
      simp only [none] at eval soundAll
      exact branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₁, m₂, dfltCode⟩)
        simDflt ⟨h₂, g₁, g₃, dfltTyped, both.2, borrowDflt,
          ⟨callSub, fun x h => by simp [externSites, h], fun x h => by simp [syscallSites, h]⟩⟩
        (start fst' (fresh₁.trans (fresh.mono (g₁.trans g₂).slots))) before.callees
        (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
    (fun k arm m₀ m₀' armCode first at_ lowArm g g' fst' fresh => by
      simp only [first] at eval soundAll
      rw [evalArm_at at_] at eval
      rw [visitArm_at at_] at soundAll
      obtain ⟨tk, armTyped, same⟩ := casesTy_at armsTyped at_
      obtain ⟨sc, se, ss⟩ := armSites_at at_
      exact branch_ends (low := low) (branchLow := ⟨low.scope, low.dest, m₀, m₀', armCode⟩)
        (simArms.at at_) ⟨lowArm, g₁.trans (g₂.trans g), g', armTyped,
          fun t ht => both.1 t (same t ht), borrowCases_at borrowArms.choose_spec at_,
          ⟨fun x h => by simp [callSites, sc x h], fun x h => by simp [externSites, se x h],
            fun x h => by simp [syscallSites, ss x h]⟩⟩
        (start fst' (fresh₁.trans (fresh.mono (g₁.trans g₂).slots)))
        before.callees (fun v m => soundAll v (List.mem_cons_of_mem _ m)) eval)
  obtain ⟨fueled, fuel, ran⟩ := Ends.seq_normal (Reaches.tick (ctx := run.flat) fst 1)
    (Ends.seq_normal ⟨fuel₁, exec₁⟩ ends)
  refine ⟨fuel, ?_⟩
  rw [lowCode, ran]
  exact finish.restart rfl rfl

end Millipede.Lower.Sim
