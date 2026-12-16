module

public import Millipede.Core.CostSized

/-!
# The steps of a run stay within the bound in the sizes of the arguments

`Exp.eval_keeps_facts` proves that a term that keeps the facts, as `Exp.keeps` checks, ends with
cells of which the facts still hold. `Exp.eval_steps_sized` proves that the steps of every run of a
term from a store of which the facts hold stay within `Exp.sized`, by the same induction as
`Exp.eval_steps_le`, with `Exp.iterate_steps_le` counting the iterations of a loop that the facts
bound. `Fn.steps_le_sized` applies it to a function's body from its entry cells, whose facts
`entryCells_facts` gives.
-/

@[expose] public section

namespace Millipede.Core

/-! ## The facts survive a term that keeps them -/

theorem FactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) : FactsHold ok [] cells :=
  fun _ _ _ h => by simp at h

/-- A new cell of which nothing is known keeps the facts of the cells below it. -/
theorem FactsHold.push_none {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) (v : Val) :
    FactsHold ok (none :: facts) (v :: cells) := fun i k w known found => by
  cases i with
  | zero => simp at known
  | succ i => exact holds i k w (by simpa using known) (by simpa using found)

/-- A new cell no larger than what its fact says keeps the facts. -/
theorem FactsHold.push {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    {fact : Option SizeLin} {v : Val} (holds : FactsHold ok facts cells)
    (here : ∀ b, fact = some b → ok b v) :
    FactsHold ok (fact :: facts) (v :: cells) := fun i k w known found => by
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at known found
    subst known found; exact here k rfl
  | succ i => exact holds i k w (by simpa using known) (by simpa using found)

/-- Removing the innermost cell keeps the facts of the cells below it. -/
theorem FactsHold.tail {ok : SizeLin → Val → Prop} {fact : Option SizeLin} {facts : Facts}
    {cells : List Val}
    (holds : FactsHold ok (fact :: facts) cells) : FactsHold ok facts cells.tail :=
  fun i k w known found => holds (i + 1) k w (by simpa using known) (by
    cases cells with
    | nil => simp at found
    | cons c cs => simpa using found)

/-- The facts that hold after a term hold of every store of which the facts hold. -/
theorem FactsHold.after {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) (e : Exp) :
    FactsHold ok (Facts.after facts e) cells := by
  unfold Facts.after; split
  · exact holds
  · exact FactsHold.nil ok cells

/-- Writing a part of a value keeps the value's size. -/
theorem Val.set_cons_size {v v' new : Val} {k : Nat} {rest : List Nat}
    (h : v.set (k :: rest) new = some v') : v'.size = v.size := by
  cases v <;> simp only [Val.set, reduceCtorEq] at h
  (repeat' split at h) <;> try contradiction
  cases h; simp [Val.size]

/-- Writing a part of a value keeps what `ok` says of it. This is a `Prop`. -/
def PartsKeep (ok : SizeLin → Val → Prop) : Prop :=
  ∀ (b : SizeLin) (v v' new : Val) (k : Nat) (rest : List Nat), v.set (k :: rest) new = some v' →
    ok b v → ok b v'

/-- Writing a part of a value keeps its size. -/
theorem sizeOk_set {sizes : List Nat} : PartsKeep (SizeOk sizes) := fun _ _ _ _ _ _ changed ok => by
  simp only [SizeOk, Val.set_cons_size changed]; exact ok

/-- Writing a place keeps the facts when the place is a part of a value, which keeps its size, or
a cell of which nothing is known. -/
theorem FactsHold.set {ok : SizeLin → Val → Prop} {facts : Facts} {st st' : State} {path : Path}
    {v : Val} (okSet : PartsKeep ok)
    (holds : FactsHold ok facts st.cells) (written : st.set path v = some st')
    (allowed : path.sel ≠ [] ∨ facts.getD (st.cells.length - 1 - path.root) none = none) :
    FactsHold ok facts st'.cells := by
  unfold State.set State.cellAt at written
  split at written <;> try contradiction
  rename_i cell found
  split at found <;> try contradiction
  split at written <;> try contradiction
  rename_i cell' changed
  cases written
  intro i k w known at'
  simp only [List.getElem?_set] at at'
  split at at'
  · -- the written cell: a part of it, whose size stays, or a cell nothing is known of
    rename_i same
    subst same
    split at at' <;> try contradiction
    simp only [Option.some.injEq] at at'
    rcases allowed with nonempty | unknown
    · obtain ⟨k', rest, hsel⟩ := List.exists_cons_of_ne_nil nonempty
      rw [hsel] at changed
      subst at'
      exact okSet _ _ _ _ _ _ changed (holds _ k cell known found)
    · simp [List.getD_eq_getElem?_getD, known] at unknown
  · exact holds i k w known at'

/-- A place that `placeKeeps` allows resolves to a part of a value or to a cell nothing is known
of. -/
theorem placeKeeps_resolve {width : Width} {st : State} {facts : Facts} {p : Place} {path : Path}
    (keeps : placeKeeps facts p = true) (resolved : p.resolve width st = some path) :
    path.sel ≠ [] ∨ facts.getD (st.cells.length - 1 - path.root) none = none := by
  cases p with
  | var i =>
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    right
    simp only [placeKeeps, Option.isNone_iff_eq_none] at keeps
    rwa [show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  | field base k =>
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    simp
  | index base a =>
    simp only [Place.resolve] at resolved
    (repeat' split at resolved) <;> cases resolved <;> simp
  | deref base => simp [placeKeeps] at keeps

/-- Iterating a loop body that keeps an invariant of the state keeps it. -/
theorem Exp.iterate_invariant {body : Nat → State → Option Outcome} {P : State → Prop}
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      P st → Exp.iterate body count counter st = some out → P out.state
  | 0, _, st, out, holds, h => by cases h; exact holds
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals rename_i hs; have first := keeps _ _ _ holds hs
    all_goals first
      | (cases h; exact first)
      | exact Exp.iterate_invariant keeps count (counter + 1) _ out first h

/-- Writing back the finals of a call that passes nothing exclusive keeps the state. -/
theorem State.writeBack_shared {st st' : State} :
    ∀ {tys : List Ty} {vals finals : List Val}, (∀ ty ∈ tys, ty.isExclusive = false) →
      st.writeBack tys vals finals = some st' → st' = st
  | [], [], [], _, h => by simp only [State.writeBack, Option.some.injEq] at h; exact h.symm
  | [], [], _ :: _, _, h => by simp [State.writeBack] at h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [State.writeBack] at h
  | ty :: tys, _ :: _, _, shared, h => by
    simp only [State.writeBack, shared ty (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte] at h
    exact State.writeBack_shared (fun t m => shared t (List.mem_cons_of_mem _ m)) h

mutual
/-- **A term that keeps the facts keeps them**: the cells it leaves are those it started with,
each either unchanged, changed in a part, which keeps its size, or unknown. -/
theorem Exp.eval_keeps_facts (ctx : Ctx) {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) :
    ∀ (e : Exp) (facts : Facts) (st : State) (out : Outcome), e.keeps facts = true →
      FactsHold ok facts st.cells → e.eval ctx st = some out →
        FactsHold ok facts out.state.cells
  | .atom _, _, st, out, _, holds, h | .bin .., _, st, out, _, holds, h
  | .checked .., _, st, out, _, holds, h | .un .., _, st, out, _, holds, h
  | .read _, _, st, out, _, holds, h | .borrow .., _, st, out, _, holds, h
  | .borrow2 .., _, st, out, _, holds, h | .slice .., _, st, out, _, holds, h
  | .len _, _, st, out, _, holds, h | .mk .., _, st, out, _, holds, h
  | .ctor .., _, st, out, _, holds, h | .brk, _, st, out, _, holds, h
  | .cont, _, st, out, _, holds, h | .ret _, _, st, out, _, holds, h => by
    simp only [Exp.eval] at h
    repeat' split at h
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact holds)
      | (cases h; exact holds)
      | cases h
  | .call _ sig _, _, st, out, keeps, holds, h => by
    -- a call that passes nothing exclusive writes no cell back
    simp only [Exp.keeps, List.all_eq_true, Bool.not_eq_true'] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [State.writeBack_shared keeps written]
    exact holds
  | .letIn _ bound body, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb
    all_goals have first := Exp.eval_keeps_facts ctx okSet bound facts st.tick _ keeps.1 holds hb
    · obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Exp.eval_keeps_facts ctx okSet body _ _ _ keeps.2 (first.push_none _) ran).tail
    · cases h; exact first
  | .assign p rhs, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb
    all_goals have first := Exp.eval_keeps_facts ctx okSet rhs facts st.tick _ keeps.2 holds hb
    · split at h <;> try contradiction
      rename_i path resolved
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
      exact first.set okSet written (placeKeeps_resolve keeps.1 resolved)
    · cases h; exact first
  | .seq a b, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    all_goals rename_i hb
    all_goals have one := Exp.eval_keeps_facts ctx okSet a facts st.tick _ keeps.1 holds hb
    · exact Exp.eval_keeps_facts ctx okSet b _ _ _ keeps.2 one h
    · cases h; exact one
  | .ite _ a b, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact Exp.eval_keeps_facts ctx okSet a _ st.tick _ keeps.1 holds h
    · exact Exp.eval_keeps_facts ctx okSet b _ st.tick _ keeps.2 holds h
  | .matchEnum _ arms, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps] at keeps
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o', ran, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (ExpList.evalArm_keeps_facts ctx okSet arms _ _ _ _ keeps (holds.push_none _) ran).tail
  | .switch _ _ arms dflt, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact ExpList.evalArm_keeps_facts ctx okSet arms _ _ st.tick _ keeps.1 holds h
    · exact Exp.eval_keeps_facts ctx okSet dflt _ st.tick _ keeps.2 holds h
  | .loop ty lo hi limit body, facts, st, out, keeps, holds, h => by
    simp only [Exp.keeps] at keeps
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    refine Exp.iterate_invariant (P := fun s => FactsHold ok facts s.cells)
      (fun i s o inv ran => ?_) _ _ st.tick _ holds h
    obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact (Exp.eval_keeps_facts ctx okSet body _ _ _ keeps (inv.push_none _) ranBody).tail

/-- Evaluating an arm keeps the facts, as `Exp.eval_keeps_facts` says of a term. -/
theorem ExpList.evalArm_keeps_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (arms : ExpList) (facts : Facts) (k : Nat) (st : State) (out : Outcome),
      arms.keeps facts = true → FactsHold ok facts st.cells → arms.evalArm ctx k st = some out →
        FactsHold ok facts out.state.cells
  | .nil, _, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm _, _, 0, _, _, keeps, holds, h => by
    simp only [ExpList.keeps, Bool.and_eq_true] at keeps
    exact Exp.eval_keeps_facts ctx okSet arm _ _ _ keeps.1 holds h
  | .cons _ rest, _, k + 1, _, _, keeps, holds, h => by
    simp only [ExpList.keeps, Bool.and_eq_true] at keeps
    exact ExpList.evalArm_keeps_facts ctx okSet rest _ k _ _ keeps.2 holds h
end

/-! ## The steps of a run -/

/-- **A loop runs at most `n` iterations** when it has at most `n` to run, or when every iteration
that goes on to the next has a counter below `stop` and `n` reaches one past it. Each iteration
from a state of which `P` holds takes at most `per` steps, and one that goes on leaves `P`
holding. -/
theorem Exp.iterate_steps_le {body : Nat → State → Option Outcome} {P : State → Prop}
    {per stop : Nat} :
    ∀ (count counter n : Nat) (st : State) (out : Outcome),
      (∀ i s o, counter ≤ i → i < counter + count → P s → body i s = some o →
        o.state.steps ≤ s.steps + per ∧
          (o.signal = .cont ∨ (∃ v, o.signal = .normal v) → P o.state ∧ i < stop)) →
      (count ≤ n ∨ (stop + 1 ≤ counter + n ∧ 0 < n)) →
      P st → Exp.iterate body count counter st = some out → out.state.steps ≤ st.steps + n * per
  | 0, _, n, st, out, _, _, _, h => by cases h; simp
  | count + 1, counter, n, st, out, step, enough, holds, h => by
    have one : 0 < n := by omega
    have perLe : per ≤ n * per := Nat.le_mul_of_pos_left per one
    -- an iteration that goes on: the rest of the loop runs at most `n - 1` iterations
    have goesOn : ∀ (o : State) (signal : Signal), body counter st = some ⟨signal, o⟩ →
        (signal = .cont ∨ ∃ v, signal = .normal v) →
        Exp.iterate body count (counter + 1) o = some out → out.state.steps ≤ st.steps + n * per := by
      intro o signal ran isGoing rest
      obtain ⟨le, going⟩ := step counter st _ (by omega) (by omega) holds ran
      obtain ⟨holds', below⟩ := going isGoing
      have restLe := Exp.iterate_steps_le count (counter + 1) (n - 1) o out
        (fun i s o lo hi => step i s o (by omega) (by omega)) (by omega) holds' rest
      have : (n - 1) * per + per = n * per := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
      dsimp only at le
      omega
    -- an iteration that leaves the loop is the last
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    · exact goesOn _ _ ‹_› (.inr ⟨_, rfl⟩) h
    · exact goesOn _ _ ‹_› (.inl rfl) h
    all_goals rename_i ran
    all_goals have le := (step counter st _ (by omega) (by omega) holds ran).1
    all_goals cases h; dsimp only at le ⊢; omega

/-- A variable is a scalar of a type exactly when its cell holds a scalar of that type. -/
theorem Atom.evalScalar_var {width : Width} {cells : List Val} {ty : Scalar} {i n : Nat} :
    Atom.evalScalar width cells ty (.var i) = some n ↔ cells[i]? = some (.scalar ty n) := by
  simp only [Atom.evalScalar, Atom.eval]
  split <;> rename_i found
  · split <;> simp_all
  · constructor
    · intro h; cases h
    · intro h; exact absurd h (found _ _)

/-- A body that starts with `guardTerm` and goes on to the next iteration found its counter below
the snapshot. -/
theorem guard_continues {ctx : Ctx} {ty : Scalar} {snapshot : Nat} {rest : Exp} {st : State}
    {o : Outcome} (unsigned : ty.signed = false)
    (ran : (Exp.seq (guardTerm ty snapshot) rest).eval ctx st = some o)
    (going : o.signal = .cont ∨ ∃ v, o.signal = .normal v) :
    ∃ snap i, st.cells[snapshot + 1]? = some (.scalar ty snap) ∧
      st.cells[0]? = some (.scalar ty i) ∧ i < snap := by
  -- the comparison of the snapshot with the counter, and the branch on its result
  cases snap : Atom.evalScalar ctx.width st.cells ty (.var (snapshot + 1)) <;>
    cases counter : Atom.evalScalar ctx.width st.cells ty (.var 0) <;>
    simp only [Exp.eval, guardTerm, State.tick, State.push, snap, counter, reduceCtorEq] at ran
  rename_i a b
  refine ⟨a, b, Atom.evalScalar_var.mp snap, Atom.evalScalar_var.mp counter, ?_⟩
  refine Nat.lt_of_not_le fun le => ?_
  simp [BinOp.apply, BinOp.applyNat, unsigned, Val.bool, Atom.evalScalar, Atom.eval, le] at ran
  obtain ⟨_, rfl⟩ := ran
  rcases going with h | ⟨_, h⟩ <;> cases h

/-- A body that `guardSnapshot?` recognises starts with `guardTerm`. -/
theorem guardSnapshot?_eq {body : Exp} {snapshot : Nat} (h : guardSnapshot? body = some snapshot) :
    ∃ ty rest, ty.signed = false ∧ body = .seq (guardTerm ty snapshot) rest := by
  unfold guardSnapshot? at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, _, by simp_all, rfl⟩

/-- A fact read with a default of none is the fact at that index. -/
theorem Facts.getD_some {facts : Facts} {j : Nat} {k : SizeLin} (h : facts.getD j none = some k) :
    facts[j]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases found : facts[j]? <;> simp_all

/-- An atom's value is no larger than what `atomFact` says of it. -/
theorem atomFact_sound {width : Width} {sizes : List Nat} {facts : Facts} {cells : List Val}
    {a : Atom} {v : Val} {b : SizeLin} (holds : FactsHold (SizeOk sizes) facts cells)
    (known : atomFact facts a = some b) (found : a.eval width cells = some v) :
    v.size ≤ b.eval sizes := by
  cases a with
  | var j => exact holds j b v (Facts.getD_some known) found
  | lit ty n =>
    simp only [atomFact, Option.some.injEq] at known
    subst known
    simp only [Atom.eval] at found
    split at found <;> cases found
    simp [Val.size]
  | unit => cases known

/-- Resolving a variable `j` with a fact in `facts` reads its cell and bounds its size. -/
theorem resolve_var_size {ctx : Ctx} {sizes : List Nat} {facts : Facts} {st : State} {j : Nat}
    {k : SizeLin} {path : Path} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (fact : facts[j]? = some (some k))
    (resolved : (Place.var j).resolve ctx.width st = some path) :
    ∃ cell, st.get path = some cell ∧ cell.size ≤ k.eval sizes := by
  cases found : st.cells[j]? with
  | none =>
    have outside : ¬ j < st.cells.length := fun lt => by
      simp [List.getElem?_eq_getElem lt] at found
    simp [Place.resolve, outside] at resolved
  | some cell =>
    have lt : j < st.cells.length := (List.getElem?_eq_some_iff.mp found).1
    have get : st.get ⟨st.cells.length - 1 - j, []⟩ = some cell := by
      simp only [State.get, State.cellAt, Val.get]
      simp only [show st.cells.length - 1 - j < st.cells.length by omega, ↓reduceIte,
        show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega, found]
    simp only [Place.resolve, lt, ↓reduceIte, Option.some.injEq] at resolved
    subst resolved
    exact ⟨cell, get, holds j k cell fact found⟩

/-- A `mapM` preserves list length when it succeeds. -/
private theorem length_mapM_eq {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases ha : f a <;> simp only [ha, reduceCtorEq] at h
    cases hrest : rest.mapM f <;> simp_all [Pure.pure]
    cases h; simp [ih]

/-- The value a variable is bound to is no larger than what `factOf` says of it. -/
theorem factOf_sound {ctx : Ctx} {sizes : List Nat} {facts : Facts} {bound : Exp} {st st' : State}
    {v : Val} {k : SizeLin} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (known : factOf facts bound = some k)
    (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) : v.size ≤ k.eval sizes := by
  cases bound with
  | atom a =>
    simp only [factOf] at known
    simp only [Exp.eval, Option.map_eq_some_iff] at ran
    obtain ⟨w, found, same⟩ := ran
    cases same
    exact atomFact_sound holds known found
  | len p =>
    cases p with
    | var j =>
      simp only [factOf] at known
      have fact := Facts.getD_some known
      simp only [Exp.eval] at ran
      cases hres : (Place.var j).resolve ctx.width st with
      | none => simp [hres] at ran
      | some path =>
        simp only [hres] at ran
        obtain ⟨cell, get, sizeLe⟩ := resolve_var_size holds fact hres
        simp only [get] at ran
        cases cell <;> simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq,
          Signal.normal.injEq, reduceCtorEq] at ran sizeLe <;> (try obtain ⟨⟨rfl⟩, -⟩ := ran) <;>
          simpa [Val.size] using sizeLe
    | _ => simp [factOf] at known
  | slice _ p lo hi =>
    simp only [factOf, sliceFact] at known
    simp only [Exp.eval] at ran
    split at ran <;> try cases ran
    rename_i path l h hres _ hiIs
    have byAtom : ∀ a, atomFact facts hi = some a → v.size ≤ a.eval sizes := by
      intro a ha
      have upper : h ≤ a.eval sizes := by
        simp only [Atom.evalScalar] at hiIs
        split at hiIs <;> try cases hiIs
        rename_i w n found
        split at hiIs <;> cases hiIs
        simpa [Val.size] using atomFact_sound holds ha found
      split at ran <;> try cases ran
      all_goals split at ran <;> cases ran
      all_goals simp only [Val.size]; omega
    have byPlace : ∀ b, placeFact facts p = some b → v.size ≤ b.eval sizes := by
      intro b hb
      cases p with
      | var j =>
        simp only [placeFact] at hb
        obtain ⟨cell, get, sizeLe⟩ := resolve_var_size holds (Facts.getD_some hb) hres
        simp only [get] at ran
        cases cell <;> simp only [reduceCtorEq] at ran
        · split at ran <;> cases ran
          simp only [Val.size] at sizeLe ⊢; omega
        · split at ran <;> cases ran
          simp only [Val.size] at sizeLe ⊢; omega
      | _ => cases hb
    cases ha : atomFact facts hi <;> cases hb : placeFact facts p <;>
      simp only [ha, hb, Option.some.injEq, reduceCtorEq] at known
    · subst known; exact byPlace _ hb
    · subst known; exact byAtom _ ha
    · split at known <;> cases known
      · exact byPlace _ hb
      · exact byAtom _ ha
  | mk ty args =>
    cases ty with
    | arr elem n =>
      simp only [factOf, Option.some.injEq] at known
      subst known
      simp only [Exp.eval, Option.map_eq_some_iff] at ran
      obtain ⟨vs, hmap, same⟩ := ran
      cases same
      simp only [Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap, Nat.le_refl]
    | _ => cases known
  | letIn _ bound body =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    cases hb : bound.eval ctx st.tick with
    | none => simp [hb] at ran
    | some o1 =>
      obtain ⟨sig, st1⟩ := o1
      cases sig <;> simp only [hb, Option.map_eq_some_iff, Option.some.injEq, Outcome.mk.injEq,
        false_and, reduceCtorEq] at ran
      obtain ⟨o2, ranBody, popEq⟩ := ran
      obtain ⟨sig2, st2⟩ := o2
      simp only [Outcome.pop, Outcome.mk.injEq] at popEq
      cases popEq.1
      have after : FactsHold (SizeOk sizes) (Facts.after facts bound) st1.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx sizeOk_set bound facts st.tick _ ‹_› holds hb
        · exact FactsHold.nil _ _
      have holds' : FactsHold (SizeOk sizes)
          ((if body.keeps [factOf facts bound] then factOf facts bound else none) ::
            Facts.after facts bound) (st1.push _).cells :=
        after.push fun b hbFact => by
          split at hbFact <;> try cases hbFact
          exact factOf_sound (st := st.tick) holds ‹_› hb
      exact factOf_sound holds' known ranBody
  | seq first second =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    cases hf : first.eval ctx st.tick with
    | none => simp [hf] at ran
    | some o1 =>
      obtain ⟨sig, st1⟩ := o1
      cases sig <;> simp only [hf, Option.some.injEq, Outcome.mk.injEq, false_and,
        reduceCtorEq] at ran
      have after : FactsHold (SizeOk sizes) (Facts.after facts first) st1.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx sizeOk_set first facts st.tick _ ‹_› holds hf
        · exact FactsHold.nil _ _
      exact factOf_sound after known ran
  | ite c th el =>
    simp only [factOf] at known
    cases hth : factOf facts th <;> cases hel : factOf facts el <;>
      simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
    subst known
    rename_i a b
    have joinLe := SizeLin.le_eval_join a b sizes
    simp only [Exp.eval] at ran
    split at ran <;> try cases ran
    · have le := factOf_sound (st := st.tick) holds hth ran
      omega
    · have le := factOf_sound (st := st.tick) holds hel ran
      omega
  | _ => simp [factOf] at known

/-- **A loop's steps stay within `loopSized`.** Each iteration takes at most the body's bound and
keeps the facts when the body keeps them. A loop whose upper bound is a known variable runs at most
that variable's value times, one whose body starts with a guard at a known snapshot stops at the
first counter that reaches the snapshot, and any loop runs at most its static bound times. -/
theorem loop_steps_sized {ctx : Ctx} {sizes : List Nat} {facts : Facts} {ty : Scalar} {hi : Atom}
    {limit : Nat} {body : Exp} {st : State} {out : Outcome} {l h : Nat}
    (holds : FactsHold (SizeOk sizes) facts st.cells)
    (hiIs : hi.evalScalar ctx.width st.cells ty = some h) (fits : h - l ≤ limit)
    (bodyLe : ∀ s o, FactsHold (SizeOk sizes) (Facts.after (none :: facts) body) s.cells →
      body.eval ctx s = some o →
        o.state.steps ≤ s.steps + (body.sized (Facts.after (none :: facts) body)).eval sizes)
    (ran : Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
      (h - l) l st.tick = some out) :
    out.state.steps ≤ st.steps +
      (loopSized facts hi limit body (body.sized (Facts.after (none :: facts) body))).eval sizes := by
  generalize bodyBound : body.sized (Facts.after (none :: facts) body) = B at bodyLe ⊢
  -- the facts an iteration starts from, which hold at every iteration when the body keeps them
  let P : State → Prop := fun s =>
    body.keeps (none :: facts) = true → FactsHold (SizeOk sizes) facts s.cells
  have once : ∀ i s o, P s →
      (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some o →
        o.state.steps ≤ s.steps + B.eval sizes ∧ P o.state := by
    intro i s o inv ranOnce
    obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
    have bodyFacts : FactsHold (SizeOk sizes) (Facts.after (none :: facts) body)
        (s.push (.scalar ty i)).cells := by
      unfold Facts.after; split
      · exact (inv ‹_›).push_none _
      · exact FactsHold.nil _ _
    refine ⟨by simpa [Outcome.pop, State.pop, State.push] using bodyLe _ _ bodyFacts ranBody,
      fun keeps => ?_⟩
    exact (Exp.eval_keeps_facts ctx sizeOk_set body _ _ _ keeps ((inv keeps).push_none _)
      ranBody).tail
  -- at most `count` iterations, the number the loop has
  have counted : ∀ n, h - l ≤ n → out.state.steps ≤ st.steps + 1 + n * B.eval sizes := fun n le =>
    Exp.iterate_steps_le (P := P) (stop := l + (h - l)) (h - l) l n st.tick out
      (fun i s o lo hi inv ranOnce => let ⟨le, keeps⟩ := once i s o inv ranOnce
        ⟨le, fun _ => ⟨keeps, hi⟩⟩) (.inl le) (fun _ => holds) ran
  -- the upper bound is a variable no larger than `k`
  have byKnown : ∀ k, B.isConst = true → knownBound facts hi = some k →
      out.state.steps ≤ st.steps + (SizeLin.plus 1 (.scale B.const k)).eval sizes := by
    intro k isConst known
    cases hi with
    | var j =>
      have size := holds j k _ (Facts.getD_some known) (Atom.evalScalar_var.mp hiIs)
      simp only [SizeOk, Val.size] at size
      have run := counted _ (Nat.le_trans (Nat.sub_le h l) size)
      have mul := Nat.mul_le_mul_right B.const size
      rw [SizeLin.eval_isConst isConst] at run
      simp only [SizeLin.eval_plus, SizeLin.eval_scale]
      rw [Nat.mul_comm]; omega
    | _ => simp [knownBound] at known
  -- the body starts with a guard at a snapshot no larger than `k`
  have byGuard : ∀ k, B.isConst = true → guardedBound facts body = some k →
      out.state.steps ≤ st.steps + (SizeLin.plus (1 + B.const) (.scale B.const k)).eval sizes := by
    intro k isConst guarded
    simp only [guardedBound, Option.bind_eq_some_iff] at guarded
    obtain ⟨snapshot, isGuard, guarded⟩ := guarded
    split at guarded <;> try contradiction
    rename_i keeps
    obtain ⟨ty', rest, unsigned, rfl⟩ := guardSnapshot?_eq isGuard
    -- an iteration that goes on has a counter below the snapshot, which argument `k` bounds
    have stopped := Exp.iterate_steps_le (P := P) (stop := k.eval sizes) (h - l) l
      (k.eval sizes + 1) st.tick out
      (fun i s o _ _ inv ranOnce => by
        obtain ⟨le, inv'⟩ := once i s o inv ranOnce
        refine ⟨le, fun going => ⟨inv', ?_⟩⟩
        obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
        obtain ⟨snap, i', isSnap, isCounter, below⟩ := guard_continues unsigned ranBody going
        simp only [State.push, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Val.scalar.injEq] at isSnap isCounter
        obtain ⟨-, rfl⟩ := isCounter
        have := (inv keeps) snapshot k _ (Facts.getD_some guarded) isSnap
        simp only [SizeOk, Val.size] at this
        omega)
      (.inr ⟨by omega, by omega⟩) (fun _ => holds) ran
    simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst isConst] at stopped ⊢
    simp only [Nat.add_mul, Nat.one_mul, State.tick] at stopped
    rw [Nat.mul_comm B.const]; omega
  -- the static bound
  have static : out.state.steps ≤ st.steps + (SizeLin.plus 1 (.scale limit B)).eval sizes := by
    have := counted limit fits
    have := Nat.mul_le_mul_right (B.eval sizes) fits
    simp only [SizeLin.eval_plus, SizeLin.eval_scale] at this ⊢
    omega
  unfold loopSized
  split
  · exact byKnown _ ‹_› ‹_›
  · exact byGuard _ ‹_› ‹_›
  · exact static

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- **The steps of a run stay within `Exp.sized`** from a store of which the facts hold. The proof
follows `Exp.eval_steps_le` arm by arm: a binding's variable starts with the fact `factOf` gives,
the facts after a term hold when it keeps them, and `loop_steps_sized` counts a loop's
iterations. -/
theorem Exp.eval_steps_sized (ctx : Ctx) (sizes : List Nat) :
    ∀ (e : Exp) (facts : Facts) (st : State) (out : Outcome),
      FactsHold (SizeOk sizes) facts st.cells →
      e.eval ctx st = some out → out.state.steps ≤ st.steps + (e.sized facts).eval sizes
  | .letIn ty bound body, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus, SizeLin.eval_add]
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sized ctx sizes bound facts st.tick _ holds ran
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have after : FactsHold (SizeOk sizes) (Facts.after facts bound) st'.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx sizeOk_set bound facts st.tick _ ‹_› holds ran
        · exact FactsHold.nil _ _
      have second := Exp.eval_steps_sized ctx sizes body _ (st'.push v) o
        (after.push fun k (known : letFact facts bound body = some k) =>
          factOf_sound (st := st.tick) holds (by unfold letFact at known; split at known <;> first | exact known | cases known) ran)
        ranBody
      simp only [State.tick, State.push, Outcome.pop, State.pop] at first second ⊢
      omega
    · rename_i signal st' _ ran
      cases h
      have := Exp.eval_steps_sized ctx sizes bound facts st.tick _ holds ran
      simp only [State.tick] at this ⊢
      omega
  | .assign p rhs, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus]
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sized ctx sizes rhs facts st.tick _ holds ran
      split at h <;> try contradiction
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
      -- writing a place keeps the step count
      have same : st''.steps = st'.steps := by
        unfold State.set at written; (repeat' split at written) <;> cases written; rfl
      simp only [State.tick, Outcome.value] at first ⊢
      omega
    · rename_i signal st' _ ran
      cases h
      have := Exp.eval_steps_sized ctx sizes rhs facts st.tick _ holds ran
      simp only [State.tick] at this ⊢
      omega
  | .seq first second, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus, SizeLin.eval_add]
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have one := Exp.eval_steps_sized ctx sizes first facts st.tick _ holds ran
      have after : FactsHold (SizeOk sizes) (Facts.after facts first) st'.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx sizeOk_set first facts st.tick _ ‹_› holds ran
        · exact FactsHold.nil _ _
      have two := Exp.eval_steps_sized ctx sizes second _ st' out after h
      simp only [State.tick] at one two ⊢
      omega
    · rename_i signal st' _ ran
      cases h
      have := Exp.eval_steps_sized ctx sizes first facts st.tick _ holds ran
      simp only [State.tick] at this ⊢
      omega
  | .ite cond a b, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (a.sized facts) (b.sized facts) sizes
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · have := Exp.eval_steps_sized ctx sizes a facts st.tick _ holds h
      simp only [State.tick] at this; omega
    · have := Exp.eval_steps_sized ctx sizes b facts st.tick _ holds h
      simp only [State.tick] at this; omega
  | .matchEnum scrut arms, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus]
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    have := ExpList.evalArm_steps_sized ctx sizes arms _ _ _ _ (holds.push_none _) ran
    simp only [State.tick, State.push, Outcome.pop, State.pop] at this ⊢
    omega
  | .switch scrut cases arms dflt, facts, st, out, holds, h => by
    simp only [Exp.sized, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (arms.sized facts) (dflt.sized facts) sizes
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · have := ExpList.evalArm_steps_sized ctx sizes arms facts _ st.tick _ holds h
      simp only [State.tick] at this; omega
    · have := Exp.eval_steps_sized ctx sizes dflt facts st.tick _ holds h
      simp only [State.tick] at this; omega
  | .loop ty lo hi limit body, facts, st, out, holds, h => by
    simp only [Exp.sized]
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i hiIs fits
    exact loop_steps_sized holds hiIs fits
      (fun s o inv ran => Exp.eval_steps_sized ctx sizes body _ s o inv ran) h
  | .atom _, _, st, out, _, h | .bin .., _, st, out, _, h | .checked .., _, st, out, _, h
  | .un .., _, st, out, _, h | .read _, _, st, out, _, h | .borrow .., _, st, out, _, h
  | .borrow2 .., _, st, out, _, h | .slice .., _, st, out, _, h | .len _, _, st, out, _, h
  | .mk .., _, st, out, _, h | .ctor .., _, st, out, _, h | .call .., _, st, out, _, h
  | .brk, _, st, out, _, h | .cont, _, st, out, _, h | .ret _, _, st, out, _, h => by
    simp only [Exp.sized, SizeLin.eval_ofNat]
    simp only [Exp.eval] at h
    all_goals (repeat' split at h) <;> simp_all [Option.map_eq_some_iff]
    all_goals (try (obtain ⟨_, _, rfl⟩ := h; simp))
    all_goals (try (obtain ⟨_, rfl⟩ := h; simp))
/-- The steps of a run of an arm stay within the largest bound of the arms. -/
theorem ExpList.evalArm_steps_sized (ctx : Ctx) (sizes : List Nat) :
    ∀ (arms : ExpList) (facts : Facts) (k : Nat) (st : State) (out : Outcome),
      FactsHold (SizeOk sizes) facts st.cells → arms.evalArm ctx k st = some out →
        out.state.steps ≤ st.steps + (arms.sized facts).eval sizes
  | .nil, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, facts, 0, st, out, holds, h => by
    have := SizeLin.le_eval_join (arm.sized facts) (rest.sized facts) sizes
    have := Exp.eval_steps_sized ctx sizes arm facts st out holds h
    simp only [ExpList.sized]; omega
  | .cons arm rest, facts, k + 1, st, out, holds, h => by
    have := SizeLin.le_eval_join (arm.sized facts) (rest.sized facts) sizes
    have := ExpList.evalArm_steps_sized ctx sizes rest facts k st out holds h
    simp only [ExpList.sized]; omega
end

/-! ## A function's body from its entry cells -/

/-- The cell of each parameter at a call's entry is no larger than its argument: a slice
parameter's cell is a slice of the whole array passed, and any other parameter's cell is a
reference or the argument itself. -/
theorem entryCells_params : ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
    entryCells tys vals next = some en → en.params.length = vals.length ∧
      ∀ (k : Nat) (p v : Val), en.params[k]? = some p → vals[k]? = some v → p.size ≤ v.size
  | [], [], _, en, h => by
    simp only [entryCells, Option.some.injEq] at h; subst h; simp
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [entryCells] at h
  | ty :: tys, v :: vals, next, en, h => by
    -- the parameter's own cell, and the rest by induction
    have step : ∀ (n : Nat) (p : Val) (rest : EntryCells), entryCells tys vals n = some rest →
        p.size ≤ v.size → en.params = p :: rest.params →
        en.params.length = (v :: vals).length ∧
          ∀ (k : Nat) (p' v' : Val), en.params[k]? = some p' → (v :: vals)[k]? = some v' →
            p'.size ≤ v'.size := by
      intro n p rest found le same
      obtain ⟨len, sizes⟩ := entryCells_params tys vals _ rest found
      refine ⟨by simp [same, len], fun k p' v' atP atV => ?_⟩
      rw [same] at atP
      cases k with
      | zero => simp at atP atV; subst atP atV; exact le
      | succ k => exact sizes k p' v' (by simpa using atP) (by simpa using atV)
    simp only [entryCells] at h
    split at h
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact step _ _ rest found (by simp [Val.size]) rfl
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact step _ _ rest found (by simp [Val.size]) rfl
    · cases h
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      exact step _ _ rest found (Nat.le_refl _) rfl

/-- A call's entry cells exist only for as many arguments as parameters. -/
theorem entryCells_length : ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
    entryCells tys vals next = some en → tys.length = vals.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [entryCells] at h
  | ty :: tys, v :: vals, next, en, h => by
    simp only [entryCells] at h
    split at h <;> try contradiction
    all_goals obtain ⟨rest, found, -⟩ := Option.map_eq_some_iff.mp h
    all_goals simpa using entryCells_length tys vals _ rest found

/-- The facts of `entryFacts` hold of a call's entry cells. -/
theorem entryFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    FactsHold (SizeOk (vals.map Val.size)) (entryFacts vals.length)
      (en.params.reverse ++ en.targets.reverse) := by
  obtain ⟨len, sizes⟩ := entryCells_params tys vals 0 en entry
  intro i k w known found
  obtain ⟨inRange, isK⟩ := List.getElem?_eq_some_iff.mp known
  simp only [entryFacts, List.length_map, List.length_reverse, List.length_range] at inRange
  simp only [entryFacts, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, Option.some.injEq] at isK
  subst isK
  rw [List.getElem?_append_left (by simp [len]; omega), List.getElem?_reverse (by simp [len]; omega)]
    at found
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have := sizes _ w v (by rw [len] at found; exact found) atV
  simp only [SizeOk, SizeLin.eval_single, Nat.one_mul, List.getD_eq_getElem?_getD,
    List.getElem?_map,
    atV, Option.map_some, Option.getD_some]
  exact this

/-- **The steps of a function's body stay within `Fn.sized`** at the sizes of its arguments, from
its entry cells, by `Exp.eval_steps_sized` from the facts of `entryFacts`. -/
theorem Fn.steps_le_sized {ctx : Ctx} {f : Fn} {vals : List Val} {en : EntryCells} {world : World}
    {out : Outcome} (entry : entryCells f.sig.params vals 0 = some en)
    (ran : f.body.eval ctx { cells := en.params.reverse ++ en.targets.reverse, world, steps := 0 } =
      some out) :
    out.state.steps ≤ f.sized.eval (vals.map Val.size) := by
  have same : f.sig.params.length = vals.length := entryCells_length _ _ _ _ entry
  have := Exp.eval_steps_sized ctx (vals.map Val.size) f.body _ _ out (entryFacts_hold entry) ran
  simpa [Fn.sized, same] using this

end Millipede.Core
