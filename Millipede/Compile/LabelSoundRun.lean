module

public import Millipede.Compile.LabelSoundState
public import Millipede.Compile.BorrowSoundCall

/-!
# One run of a term the label check accepts

A run of a term that Core's label check accepts keeps what `Holds` says of its store and gives
back values without references. Under a secret program counter it also changes no public cell and
no event, and it leaves its block early only where the check's outcome says that it may. `run`
proves this by structural induction over the term, with one lemma per constructor, and `runArms`
proves it of the arms of a `match`.

Each constructor's lemma reads what the check gave the term's parts from an inversion lemma such
as `check_letIn`. `Holds.set` and `Holds.writeBack` cover the writes of assignments and calls,
`refBound_run` covers the reference or slice a `let` binds, and `call_run` covers calls, whose
callees meet `EnvLabelled`. `check_bounded` proves that the check gives a value at least the
program counter's label, which `assign_run` uses, and `exit_result`, that the check allows an
early exit under a secret program counter only when the function's result is secret.
-/

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow allPointBelow allPointBelow_iff get_refFree
  held_set_sublist held_of_refFree pointsBelow_of_held mapM_getElem? passArgs_getElem?
  callExtern_refFree)

/-! ## What the check gives

Each lemma below reads, from a check of a term that succeeded, the checks of its parts and the
outcome built from them. -/

/-- A step of the check succeeds only when the step before it does. -/
theorem ok_of_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  match x, h with | .ok a, h => ⟨a, rfl, h⟩

theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h; split at h <;> simp_all [refuse]

theorem check_seq {scope : Scope} {cells : List Cell} {pc : Bool} {first second : Exp} {out : Out}
    (h : check scope cells pc (.seq first second) = .ok out) :
    ∃ a b, check scope cells pc first = .ok a ∧ check scope cells (pc || a.exit) second = .ok b ∧
      out = .at pc b.value (a.exit || b.exit) := by
  simp only [check] at h
  obtain ⟨a, ha, h⟩ := ok_of_bind h
  obtain ⟨b, hb, h⟩ := ok_of_bind h
  exact ⟨a, b, ha, hb, (Except.ok.inj h).symm⟩

theorem check_letIn {scope : Scope} {cells : List Cell} {pc : Bool} {ty : Ty} {bound body : Exp}
    {out : Out} (h : check scope cells pc (.letIn ty bound body) = .ok out) :
    (∃ cell direct, refBound cells bound = some (.ok (cell, direct)) ∧
      check scope (cell :: cells) pc body = .ok out) ∨
    (refBound cells bound = none ∧ ∃ b secret fx o, check scope cells pc bound = .ok b ∧
      (b.value = true → secret = true) ∧
      check scope (⟨secret, false, fx⟩ :: cells) (pc || b.exit) body = .ok o ∧
      out = .at pc o.value (b.exit || o.exit)) := by
  simp only [check] at h
  split at h
  · rename_i label hl
    obtain ⟨⟨cell, direct⟩, hlabel, h⟩ := ok_of_bind h
    refine .inl ⟨cell, direct, by rw [hl, hlabel], ?_⟩
    split at h
    · cases h
    · exact unbind_ok h
  · rename_i hl
    obtain ⟨b, hb, h⟩ := ok_of_bind h
    refine .inr ⟨hl, b, ?_⟩
    split at h <;> obtain ⟨o, ho, h⟩ := ok_of_bind h
    · exact ⟨true, _, o, hb, fun _ => rfl, unbind_ok ho, (Except.ok.inj h).symm⟩
    · exact ⟨b.value, _, o, hb, id, unbind_ok ho, (Except.ok.inj h).symm⟩

theorem check_assign {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place} {rhs : Exp}
    {out : Out} (h : check scope cells pc (.assign p rhs) = .ok out) :
    ∃ r l, check scope cells pc rhs = .ok r ∧ placeLabel cells p = .ok l ∧
      ((r.value || l.index) = true → l.root = true) ∧ out = .at pc false r.exit := by
  simp only [check] at h
  obtain ⟨r, hr, h⟩ := ok_of_bind h
  obtain ⟨l, hl, h⟩ := ok_of_bind h
  split at h
  · split at h <;> cases h
  · rename_i fits
    exact ⟨r, l, hr, hl, fun e => by simp_all, (Except.ok.inj h).symm⟩

theorem check_ite {scope : Scope} {cells : List Cell} {pc : Bool} {c : Atom} {t e : Exp}
    {out : Out} (h : check scope cells pc (.ite c t e) = .ok out) :
    ∃ lc ot oe, atomLabel cells c = .ok lc ∧ check scope cells (pc || lc) t = .ok ot ∧
      check scope cells (pc || lc) e = .ok oe ∧
      out = .at pc (lc || ot.value || oe.value) (ot.exit || oe.exit) := by
  simp only [check] at h
  obtain ⟨lc, hc, h⟩ := ok_of_bind h
  obtain ⟨ot, ht, h⟩ := ok_of_bind h
  obtain ⟨oe, he, h⟩ := ok_of_bind h
  exact ⟨lc, ot, oe, hc, ht, he, (Except.ok.inj h).symm⟩

theorem check_matchEnum {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place}
    {arms : ExpList} {out : Out} (h : check scope cells pc (.matchEnum p arms) = .ok out) :
    ∃ l o, placeLabel cells p = .ok l ∧
      checkArms scope (⟨pc || l.root || l.index, false, false⟩ :: cells) (pc || l.root || l.index)
        arms = .ok o ∧ out = .at pc (pc || l.root || l.index || o.value) o.exit := by
  simp only [check] at h
  obtain ⟨l, hl, h⟩ := ok_of_bind h
  obtain ⟨o, ho, h⟩ := ok_of_bind h
  exact ⟨l, o, hl, unbind_ok ho, (Except.ok.inj h).symm⟩

theorem check_switch {scope : Scope} {cells : List Cell} {pc : Bool} {a : Atom} {cases : List Nat}
    {arms : ExpList} {dflt : Exp} {out : Out}
    (h : check scope cells pc (.switch a cases arms dflt) = .ok out) :
    ∃ la oa od, atomLabel cells a = .ok la ∧ checkArms scope cells (pc || la) arms = .ok oa ∧
      check scope cells (pc || la) dflt = .ok od ∧
      out = .at pc (la || oa.value || od.value) (oa.exit || od.exit) := by
  simp only [check] at h
  obtain ⟨la, ha, h⟩ := ok_of_bind h
  obtain ⟨oa, hoa, h⟩ := ok_of_bind h
  obtain ⟨od, hod, h⟩ := ok_of_bind h
  exact ⟨la, oa, od, ha, hoa, hod, (Except.ok.inj h).symm⟩

theorem check_loop {scope : Scope} {cells : List Cell} {pc : Bool} {ty : Scalar} {lo hi : Atom}
    {limit : Nat} {body : Exp} {out : Out}
    (h : check scope cells pc (.loop ty lo hi limit body) = .ok out) :
    ∃ ll lh o, atomLabel cells lo = .ok ll ∧ atomLabel cells hi = .ok lh ∧
      check scope (⟨pc || ll || lh, false, false⟩ :: cells) (pc || ll || lh) body = .ok o ∧
      (out = .at pc false o.exit ∧ ((pc || ll || lh) = false → o.exit = false) ∨
        (pc || ll || lh) = false ∧
        ∃ o', check scope (⟨true, false, false⟩ :: cells) true body = .ok o' ∧
          out = .at pc false o'.exit) := by
  simp only [check] at h
  obtain ⟨ll, hll, h⟩ := ok_of_bind h
  obtain ⟨lh, hlh, h⟩ := ok_of_bind h
  obtain ⟨o, ho, h⟩ := ok_of_bind h
  split at h
  · obtain ⟨o', ho', h⟩ := ok_of_bind h
    exact ⟨ll, lh, o, hll, hlh, unbind_ok ho, .inr ⟨by simp_all, o', unbind_ok ho',
      (Except.ok.inj h).symm⟩⟩
  · exact ⟨ll, lh, o, hll, hlh, unbind_ok ho, .inl ⟨(Except.ok.inj h).symm, fun hin => by
      cases hx : o.exit <;> simp_all⟩⟩

theorem check_call {scope : Scope} {cells : List Cell} {pc : Bool} {callee : Callee} {sig : Sig}
    {args : List Atom} {out : Out} (h : check scope cells pc (.call callee sig args) = .ok out) :
    ∃ value, callLabel scope.labels cells pc callee sig args = .ok value ∧
      out = .at pc value false := by
  simp only [check] at h
  obtain ⟨value, hv, h⟩ := ok_of_bind h
  exact ⟨value, hv, (Except.ok.inj h).symm⟩

theorem check_ret {scope : Scope} {cells : List Cell} {pc : Bool} {a : Atom} {out : Out}
    (h : check scope cells pc (.ret a) = .ok out) :
    ∃ la, atomLabel cells a = .ok la ∧ ((la || pc) = true → scope.result = true) ∧
      out = .at pc false pc := by
  simp only [check] at h
  obtain ⟨la, ha, h⟩ := ok_of_bind h
  split at h
  · cases h
  · exact ⟨la, ha, fun e => by simp_all, (Except.ok.inj h).symm⟩

theorem check_exit {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {out : Out}
    (leaves : e = .brk ∨ e = .cont) (h : check scope cells pc e = .ok out) :
    (pc = true → scope.result = true) ∧ out = .at pc false pc := by
  rcases leaves with rfl | rfl <;> simp only [check] at h <;> obtain ⟨u, hu, h⟩ := ok_of_bind h <;>
    simp only [exitOk] at hu <;> split at hu
  all_goals first | cases hu; done | exact ⟨fun e => by simp_all, (Except.ok.inj h).symm⟩

theorem checkArms_cons {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {es : ExpList}
    {out : Out} (h : checkArms scope cells pc (.cons e es) = .ok out) :
    ∃ o os, check scope cells pc e = .ok o ∧ checkArms scope cells pc es = .ok os ∧
      out = ⟨o.value || os.value, o.exit || os.exit⟩ := by
  simp only [checkArms] at h
  obtain ⟨o, ho, h⟩ := ok_of_bind h
  obtain ⟨os, hos, h⟩ := ok_of_bind h
  exact ⟨o, os, ho, hos, (Except.ok.inj h).symm⟩

/-! ## Labels the check gives -/

/-- What the check gives any term it accepts: a value label at least the program counter, and an
early exit under a secret program counter only when the result is secret. This is a `Prop`. -/
structure Bounded (scope : Scope) (pc : Bool) (out : Out) : Prop where
  /-- the value is secret under a secret program counter -/
  value : pc = true → out.value = true
  /-- an early exit under a secret program counter needs a secret result -/
  exit : out.exit = true → scope.result = true
  /-- a term that may leave early under a secret program counter has a secret value -/
  exitValue : out.exit = true → out.value = true

theorem Bounded.at {scope : Scope} {pc value exit : Bool} (ok : exit = true → scope.result = true) :
    Bounded scope pc (.at pc value exit) :=
  ⟨fun e => by simp [Out.at, e], ok, fun e => by simp_all [Out.at]⟩

/-- Two early exits joined need a secret result when each does. -/
theorem exit_or {a b result : Bool} (ha : a = true → result = true) (hb : b = true → result = true) :
    (a || b) = true → result = true := by
  cases a <;> simp_all

mutual
/-- **The check bounds the labels it gives**: a term's value label is at least the program
counter, and a term may leave early under a secret program counter only when the function's result
is secret, which `exitOk` and the check of `return` require. -/
theorem check_bounded (scope : Scope) : ∀ (e : Exp) (cells : List Cell) (pc : Bool) (out : Out),
    check scope cells pc e = .ok out → Bounded scope pc out
  | .atom _, _, _, _, h | .bin .., _, _, _, h | .checked .., _, _, _, h | .un .., _, _, _, h
  | .read _, _, _, _, h | .len _, _, _, _, h | .mk .., _, _, _, h | .ctor .., _, _, _, h
  | .borrow .., _, _, _, h | .borrow2 .., _, _, _, h | .slice .., _, _, _, h => by
    simp only [check] at h
    repeat obtain ⟨_, -, h⟩ := ok_of_bind h
    first | cases h; done | (cases h; exact Bounded.at nofun)
  | .call .., _, _, _, h => by
    obtain ⟨_, -, rfl⟩ := check_call h; exact Bounded.at nofun
  | .letIn _ bound body, cells, pc, out, h => by
    rcases check_letIn h with ⟨target, -, -, hb⟩ | ⟨-, b, secret, fx, o, hb, -, ho, rfl⟩
    · exact check_bounded scope body _ _ _ hb
    · exact Bounded.at (exit_or (check_bounded scope bound _ _ _ hb).exit
        (check_bounded scope body _ _ _ ho).exit)
  | .assign _ rhs, _, _, _, h => by
    obtain ⟨r, -, hr, -, -, rfl⟩ := check_assign h
    exact Bounded.at (check_bounded scope rhs _ _ _ hr).exit
  | .seq first second, _, _, _, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := check_seq h
    exact Bounded.at (exit_or (check_bounded scope first _ _ _ ha).exit
      (check_bounded scope second _ _ _ hb).exit)
  | .ite _ t f, _, _, _, h => by
    obtain ⟨_, ot, of, -, ht, hf, rfl⟩ := check_ite h
    exact Bounded.at (exit_or (check_bounded scope t _ _ _ ht).exit
      (check_bounded scope f _ _ _ hf).exit)
  | .matchEnum _ arms, _, _, _, h => by
    obtain ⟨_, o, -, ho, rfl⟩ := check_matchEnum h
    exact Bounded.at (checkArms_bounded scope arms _ _ _ ho).exit
  | .switch _ _ arms dflt, _, _, _, h => by
    obtain ⟨_, oa, od, -, ha, hd, rfl⟩ := check_switch h
    exact Bounded.at (exit_or (checkArms_bounded scope arms _ _ _ ha).exit
      (check_bounded scope dflt _ _ _ hd).exit)
  | .loop _ _ _ _ body, _, _, _, h => by
    obtain ⟨_, _, o, -, -, ho, ⟨rfl, -⟩ | ⟨-, o', ho', rfl⟩⟩ := check_loop h
    · exact Bounded.at (check_bounded scope body _ _ _ ho).exit
    · exact Bounded.at (check_bounded scope body _ _ _ ho').exit
  | .brk, _, _, _, h | .cont, _, _, _, h => by
    obtain ⟨ok, rfl⟩ := check_exit (by simp) h; exact Bounded.at ok
  | .ret _, _, _, _, h => by
    obtain ⟨_, -, ok, rfl⟩ := check_ret h; exact Bounded.at fun e => ok (by simp [e])
/-- The check bounds the labels it gives the arms of a `match`, as `check_bounded` says of a
term. -/
theorem checkArms_bounded (scope : Scope) : ∀ (arms : ExpList) (cells : List Cell) (pc : Bool)
    (out : Out), checkArms scope cells pc arms = .ok out → Bounded scope pc out
  | .nil, _, _, _, h => by cases h; exact Bounded.at nofun
  | .cons e es, _, _, _, h => by
    obtain ⟨o, os, ho, hos, rfl⟩ := checkArms_cons h
    have one := check_bounded scope e _ _ _ ho
    have rest := checkArms_bounded scope es _ _ _ hos
    exact ⟨fun e => by simp [one.value e], exit_or one.exit rest.exit, fun e => by
      simp only [Bool.or_eq_true] at e ⊢; exact e.imp one.exitValue rest.exitValue⟩
end

/-- **An early exit needs a secret result**: a term the check accepts leaves early under a secret
program counter only when the function's result is secret. -/
theorem exit_result {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {out : Out}
    (h : check scope cells pc e = .ok out) (exit : out.exit = true) : scope.result = true :=
  (check_bounded scope e cells pc out h).exit exit

/-- The arms of a `match` the check accepts leave early under a secret program counter only when
the function's result is secret. -/
theorem exitArms_result {scope : Scope} {cells : List Cell} {pc : Bool} {arms : ExpList}
    {out : Out} (h : checkArms scope cells pc arms = .ok out) (exit : out.exit = true) :
    scope.result = true :=
  (checkArms_bounded scope arms cells pc out h).exit exit

/-! ## What a run keeps -/

/-- Whether the value a signal carries, when it carries one, holds no reference. -/
def _root_.Millipede.Core.Signal.free : Signal → Bool
  | .normal v | .ret v => refFree v
  | .brk | .cont => true

/-- Whether a signal leaves its block early, by `break`, `continue` or `return`. -/
def _root_.Millipede.Core.Signal.early : Signal → Bool
  | .normal _ => false
  | .brk | .cont | .ret _ => true

/-- What a run from `st` to the outcome `r` of a term the check accepts under the program counter
`pc`, with outcome `out`, keeps: the store still holds what the labels `cells` say, the value the
term finishes or returns with holds no reference, and under a secret program counter the run
changes no public cell and no event and leaves early only where `out` says it may. This is a
`Prop`. -/
structure Ran (cells : List Cell) (pc : Bool) (out : Out) (st : State) (r : Outcome) : Prop where
  /-- the store after the run holds what the labels say -/
  holds : Holds cells r.state
  /-- the value the run finishes or returns with holds no reference -/
  free : r.signal.free = true
  /-- under a secret program counter, no public cell and no event changed -/
  keeps : pc = true → Keeps cells st r.state
  /-- under a secret program counter, an early exit is one the check allowed -/
  exit : pc = true → r.signal.early = true → out.exit = true

theorem Keeps.tick (cells : List Cell) (st : State) : Keeps cells st st.tick :=
  ⟨fun _ _ _ _ => rfl, rfl⟩

/-- A run that finishes at once with a value without references keeps the store. -/
theorem Ran.value {cells : List Cell} {pc : Bool} {out : Out} {st : State} {v : Val}
    (h : Holds cells st) (free : refFree v = true) : Ran cells pc out st (.value v st.tick) :=
  ⟨h.tick, free, fun _ => Keeps.tick cells st, nofun⟩

/-- A run of a part of a term, from a state the run of the whole reached under a program counter
at most the part's, is a run of the whole when the part's early exits are the whole's. -/
theorem Ran.sub {cells : List Cell} {pc pc' : Bool} {out out' : Out} {st st' : State}
    {r : Outcome} (ran : Ran cells pc' out' st' r) (keeps : pc = true → Keeps cells st st')
    (raised : pc = true → pc' = true) (exit : pc = true → out'.exit = true → out.exit = true) :
    Ran cells pc out st r :=
  ⟨ran.holds, ran.free, fun e => (keeps e).trans (ran.keeps (raised e)),
    fun e early => exit e (ran.exit (raised e) early)⟩

/-- A run in the scope of one more cell is a run outside it once the cell is gone. -/
theorem Ran.pop {cells : List Cell} {c : Cell} {pc : Bool} {out : Out} {st : State} {v : Val}
    {r : Outcome} (ran : Ran (c :: cells) pc out (st.push v) r) : Ran cells pc out st r.pop :=
  ⟨ran.holds.pop, ran.free, fun e => (ran.keeps e).push, ran.exit⟩

/-- Every run of a term the check accepts keeps what the store's labels say. This is a `Prop`. -/
def RunOk (scope : Scope) (ctx : Ctx) (e : Exp) : Prop :=
  ∀ (cells : List Cell) (pc : Bool) (out : Out) (st : State) (r : Outcome),
    check scope cells pc e = .ok out → Holds cells st → e.eval ctx st = some r →
      Ran cells pc out st r

/-- Every run of an arm of a list the check accepts keeps what the store's labels say. This is a
`Prop`. -/
def ArmsRunOk (scope : Scope) (ctx : Ctx) (arms : ExpList) : Prop :=
  ∀ (cells : List Cell) (pc : Bool) (out : Out) (k : Nat) (st : State) (r : Outcome),
    checkArms scope cells pc arms = .ok out → Holds cells st → arms.evalArm ctx k st = some r →
      Ran cells pc out st r

/-! ## Terms that only compute a value -/

theorem atom_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.atom a) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨l, hl, -⟩ := ok_of_bind h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.atom_free hl hv)

/-- An operation on scalars gives a scalar or a `Result` of one, which holds no reference. -/
theorem arith_run (scope : Scope) (ctx : Ctx) (e : Exp)
    (arith : (∃ op ty a b, e = .bin op ty a b) ∨ (∃ op ty a b, e = .checked op ty a b) ∨
      ∃ op ty a, e = .un op ty a) : RunOk scope ctx e := by
  intro cells pc out st r h holds ev
  rcases arith with ⟨op, _, _, _, rfl⟩ | ⟨op, _, _, _, rfl⟩ | ⟨op, _, _, rfl⟩ <;>
    simp only [Exp.eval] at ev <;> split at ev <;> (try cases ev) <;>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev <;> refine Ran.value holds ?_
  · cases op <;> simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.result] at hv <;>
      (repeat' split at hv) <;> cases hv <;> rfl
  · simp only [CheckedOp.apply] at hv
    split at hv <;> cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
      split <;> rfl
  · cases op <;> simp only [UnOp.apply] at hv <;> (try split at hv) <;> cases hv <;> rfl

theorem read_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.read p) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨l, hl, -⟩ := ok_of_bind h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i path hpath
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.get_free (holds.resolve hl hpath).1 hv)

theorem len_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.len p) := by
  intro cells pc out st r h holds ev
  simp only [Exp.eval] at ev
  repeat' split at ev
  all_goals first | cases ev; done | (cases ev; exact Ran.value holds rfl)

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | x :: xs, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := ok_of_bind h
    obtain ⟨bs, hbs, -⟩ := ok_of_bind h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, hb⟩
    · exact mapM_ok hbs y hy

theorem mk_run (scope : Scope) (ctx : Ctx) (ty : Ty) (args : List Atom) :
    RunOk scope ctx (.mk ty args) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨ls, hls, -⟩ := ok_of_bind h
  obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp ev
  refine Ran.value holds (allPointBelow_iff.mpr fun v hv => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvs i v hi
  obtain ⟨l, hl⟩ := mapM_ok hls a (List.mem_of_getElem? ha)
  exact holds.atom_free hl hav

theorem ctor_run (scope : Scope) (ctx : Ctx) (ty : Ty) (tag : Nat) (a : Atom) :
    RunOk scope ctx (.ctor ty tag a) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨l, hl, -⟩ := ok_of_bind h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (by simpa [pointsBelow] using holds.atom_free hl hv)

/-- A reference made outside a `let` is refused. -/
theorem ref_run (scope : Scope) (ctx : Ctx) (e : Exp)
    (ref : (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨
      ∃ x p lo hi, e = .slice x p lo hi) :
    RunOk scope ctx e := by
  intro cells pc out st r h
  rcases ref with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h

theorem exit_run (scope : Scope) (ctx : Ctx) (e : Exp) (leaves : e = .brk ∨ e = .cont) :
    RunOk scope ctx e := by
  intro cells pc out st r h holds ev
  obtain ⟨-, rfl⟩ := check_exit leaves h
  rcases leaves with rfl | rfl <;> cases ev <;>
    exact ⟨holds.tick, rfl, fun _ => Keeps.tick cells st, fun e _ => e⟩

theorem ret_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.ret a) := by
  intro cells pc out st r h holds ev
  obtain ⟨l, hl, -, rfl⟩ := check_ret h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨holds.tick, holds.atom_free hl hv, fun _ => Keeps.tick cells st, fun e _ => e⟩

/-! ## Terms that run others -/

theorem seq_run {scope : Scope} {ctx : Ctx} {first second : Exp} (okFirst : RunOk scope ctx first)
    (okSecond : RunOk scope ctx second) : RunOk scope ctx (.seq first second) := by
  intro cells pc out st r h holds ev
  obtain ⟨a, b, ha, hb, rfl⟩ := check_seq h
  simp only [Exp.eval] at ev
  split at ev
  · rename_i hf
    have one := okFirst _ _ _ _ _ ha holds.tick hf
    exact (okSecond _ _ _ _ _ hb one.holds ev).sub (fun e => (Keeps.tick cells st).trans (one.keeps e))
      (by simp_all) (by simp_all [Out.at])
  · rename_i hf; cases ev
    exact (okFirst _ _ _ _ _ ha holds.tick hf).sub (fun _ => Keeps.tick cells st) id
      (by simp_all [Out.at])
  · cases ev

theorem ite_run {scope : Scope} {ctx : Ctx} {c : Atom} {t f : Exp} (okThen : RunOk scope ctx t)
    (okElse : RunOk scope ctx f) : RunOk scope ctx (.ite c t f) := by
  intro cells pc out st r h holds ev
  obtain ⟨lc, ot, of, -, ht, hf, rfl⟩ := check_ite h
  simp only [Exp.eval] at ev
  split at ev
  · exact (okThen _ _ _ _ _ ht holds.tick ev).sub (fun _ => Keeps.tick cells st) (by simp_all)
      (by simp_all [Out.at])
  · exact (okElse _ _ _ _ _ hf holds.tick ev).sub (fun _ => Keeps.tick cells st) (by simp_all)
      (by simp_all [Out.at])
  · cases ev

theorem switch_run {scope : Scope} {ctx : Ctx} {a : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} (okArms : ArmsRunOk scope ctx arms) (okDflt : RunOk scope ctx dflt) :
    RunOk scope ctx (.switch a cases arms dflt) := by
  intro cells pc out st r h holds ev
  obtain ⟨la, oa, od, -, ha, hd, rfl⟩ := check_switch h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact (okArms _ _ _ _ _ _ ha holds.tick ev).sub (fun _ => Keeps.tick cells st) (by simp_all)
      (by simp_all [Out.at])
  · exact (okDflt _ _ _ _ _ hd holds.tick ev).sub (fun _ => Keeps.tick cells st) (by simp_all)
      (by simp_all [Out.at])

theorem cons_run {scope : Scope} {ctx : Ctx} {e : Exp} {es : ExpList} (okArm : RunOk scope ctx e)
    (okRest : ArmsRunOk scope ctx es) : ArmsRunOk scope ctx (.cons e es) := by
  intro cells pc out k st r h holds ev
  obtain ⟨o, os, ho, hos, rfl⟩ := checkArms_cons h
  cases k with
  | zero => exact (okArm _ _ _ _ _ ho holds ev).sub (fun _ => Keeps.refl cells st) id (by simp_all)
  | succ k =>
    exact (okRest _ _ _ _ _ _ hos holds ev).sub (fun _ => Keeps.refl cells st) id (by simp_all)

/-! ## Writes -/

/-- Writing a part of an array keeps its length. -/
theorem agg_set_length {es : List Val} {k : Nat} {rest : List Nat} {x v' : Val}
    (h : (Val.agg es).set (k :: rest) x = some v') :
    ∃ es', v' = .agg es' ∧ es'.length = es.length := by
  simp only [Val.set] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨_, rfl, by simp⟩

/-- **A write keeps the store**: writing a value without references into a cell that holds no
reference keeps what the store holds, and changes only that cell, so a write into a secret cell
keeps the public cells and the world. The written cell held no reference, and a part of it
replaced by a value without one leaves it without one. A write into a fixed array is
below its top or an array of its length, which `keep` says, so the array keeps its length. -/
theorem Holds.set {cells : List Cell} {st st' : State} {path : Path} {secret : Bool} {v : Val}
    (h : Holds cells st) (lies : LiesIn cells path secret) (free : refFree v = true)
    (keep : ∀ s, cells[cells.length - 1 - path.root]? = some ⟨s, false, true⟩ → path.sel ≠ [] ∨
      ∀ elems, st.cellAt path.root = some (.agg elems) →
        ∃ elems', v = .agg elems' ∧ elems'.length = elems.length)
    (set : st.set path v = some st') :
    Holds cells st' ∧ Shaped cells st st' ∧ (secret = true → Keeps cells st st') := by
  unfold State.set at set
  split at set <;> try cases set
  rename_i cell hcell
  split at set <;> cases set
  rename_i cell' hset
  obtain ⟨rootLt, fx, label⟩ := lies
  have lt : path.root < st.cells.length := h.length ▸ rootLt
  have label' : cells[st.cells.length - 1 - path.root]? = some ⟨secret, false, fx⟩ := by
    rw [h.length]; exact label
  have hcell' := hcell
  rw [cellAt_eq lt] at hcell
  have new : refFree cell' = true := by
    have old := (h.cell _ _ _ label' hcell).1 rfl
    exact pointsBelow_of_held fun x hx => by
      simpa [held_of_refFree _ old] using (held_set_sublist free hset).subset hx
  have at_ : ∀ idx, idx < st.cells.length →
      (st.cells.set (st.cells.length - 1 - path.root) cell')[idx]? =
        if st.cells.length - 1 - path.root = idx then some cell' else st.cells[idx]? := by
    intro idx lt'
    split
    · rename_i e; subst e; exact List.getElem?_set_self (by omega)
    · exact List.getElem?_set_ne ‹_›
  -- the cell at the path's root is the only one that changes
  have shaped :
      Shaped cells st { st with cells := st.cells.set (st.cells.length - 1 - path.root) cell' } := by
    intro root s elems fixedAt got
    have rlt : root < st.cells.length := by
      simp only [State.cellAt] at got; split at got <;> simp_all
    simp only [State.cellAt, List.length_set, rlt, ite_true] at got ⊢
    rw [at_ _ (by omega)]
    split
    · rename_i e
      have re : root = path.root := by omega
      subst re
      rw [got, Option.some.injEq] at hcell
      subst hcell
      rw [label] at fixedAt; cases fixedAt
      cases hs : path.sel with
      | nil =>
        rw [hs] at hset; cases hset
        rcases keep _ label with ne | agg
        · exact absurd hs ne
        · obtain ⟨es, rfl, len⟩ := agg elems hcell'
          exact ⟨es, rfl, len⟩
      | cons k rest =>
        rw [hs] at hset
        obtain ⟨es, rfl, len⟩ := agg_set_length hset
        exact ⟨es, rfl, len⟩
    · exact ⟨elems, got, rfl⟩
  refine ⟨⟨by simp [h.length], fun idx c w hc hw => ?_, fun idx w hw => ?_⟩, shaped,
    fun s => ⟨fun idx c hc pub => ?_, rfl⟩⟩
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same
      rw [label'] at hc; cases hc
      simp only [List.getElem?_set_self (show st.cells.length - 1 - path.root < st.cells.length by
        omega), Option.some.injEq] at hw
      subst hw; exact ⟨fun _ => new, nofun⟩
    · exact h.cell idx c w hc (by simpa [List.getElem?_set_ne same] using hw)
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same
      simp only [List.getElem?_set_self (show st.cells.length - 1 - path.root < st.cells.length by
        omega), Option.some.injEq] at hw
      subst hw; exact SliceOk.free new
    · exact (h.slices idx w (by simpa [List.getElem?_set_ne same] using hw)).shaped shaped
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same; rw [label'] at hc; cases hc; simp_all [Cell.seen]
    · exact List.getElem?_set_ne same

/-- A write at a path the check resolved keeps the store. -/
theorem Holds.setDeep {cells : List Cell} {st st' : State} {path : Path} {secret : Bool} {v : Val}
    (h : Holds cells st) (lies : LiesIn cells path secret ∧ Deep cells path)
    (free : refFree v = true) (set : st.set path v = some st') :
    Holds cells st' ∧ Shaped cells st st' ∧ (secret = true → Keeps cells st st') :=
  h.set lies.1 free (fun s e => .inl (lies.2 s e)) set

/-! ## References bound by `let` -/

/-- A cell bound to a reference or slice into an older cell that holds no reference and has the
new cell's label holds what its label says. -/
theorem CellOk.top {cells : List Cell} {cell : Cell} {v : Val} (ref : cell.ref = true)
    (ok : ∃ path fx, v.target = some path ∧ path.root < cells.length ∧
      cells[cells.length - 1 - path.root]? = some ⟨cell.secret, false, fx⟩ ∧
      (fx = true → v = .ref path → path.sel ≠ []) ∧
      (cell.fixed = true → fx = true ∧ path.sel = [] ∧ ∃ start len, v = .slice path start len)) :
    CellOk (cell :: cells) 0 cell v := by
  obtain ⟨path, fx, points, lt, label, rest⟩ := ok
  exact ⟨fun e => by simp_all, fun _ =>
    ⟨path, fx, points, by simp; omega, by rw [level_push lt]; exact label, rest⟩⟩

/-- A cell that holds a reference or slice points into an older cell of its label. -/
theorem Holds.copy {cells : List Cell} {st : State} {idx : Nat} {c : Cell} {v : Val}
    (h : Holds cells st) (hc : cells[idx]? = some c) (ref : c.ref = true)
    (got : st.cells[idx]? = some v) :
    ∃ path fx, v.target = some path ∧ path.root < cells.length ∧
      cells[cells.length - 1 - path.root]? = some ⟨c.secret, false, fx⟩ ∧
      (fx = true → v = .ref path → path.sel ≠ []) ∧
      (c.fixed = true → fx = true ∧ path.sel = [] ∧ ∃ start len, v = .slice path start len) := by
  obtain ⟨path, fx, points, lt, label, rest⟩ := (h.cell idx c v hc got).2 ref
  exact ⟨path, fx, points, by omega, label, rest⟩

/-- A place the check accepts as an array or slice resolves into a cell of the label it gives,
or holds a slice into one. -/
theorem Holds.view {cells : List Cell} {st : State} {width : Width} {p : Place} {l : PlaceLabel}
    {path : Path} {v : Val} (h : Holds cells st) (hl : viewPlace cells p = .ok l)
    (hr : p.resolve width st = some path) (got : st.get path = some v) :
    (∀ elems, v = .agg elems → LiesIn cells path l.root) ∧
    (∀ array start len, v = .slice array start len → LiesIn cells array l.root) := by
  cases p with
  | var idx =>
    simp only [Place.resolve] at hr; split at hr <;> cases hr
    exact h.resolve_view hl (by assumption) got
  | _ =>
    have lies := (h.resolve hl hr).1
    refine ⟨fun _ _ => lies, fun _ _ _ hv => ?_⟩
    have := h.get_free lies got; subst hv; simp [pointsBelow] at this

/-- A place the check accepts as an array or slice holds a slice only when it is a variable,
whose own cell holds the slice. -/
theorem Holds.view_slice {cells : List Cell} {st : State} {width : Width} {p : Place}
    {l : PlaceLabel} {path array : Path} {start len : Nat} (h : Holds cells st)
    (hl : viewPlace cells p = .ok l) (hr : p.resolve width st = some path)
    (got : st.get path = some (.slice array start len)) :
    ∃ idx, p = .var idx ∧ st.cells[idx]? = some (.slice array start len) := by
  cases p with
  | var idx =>
    simp only [Place.resolve] at hr; split at hr <;> cases hr
    exact ⟨idx, rfl, by rwa [get_var ‹_›] at got⟩
  | _ =>
    have := h.get_free (h.resolve hl hr).1 got
    simp [pointsBelow] at this

theorem fixedSlice_var {cells : List Cell} {p : Place} (h : fixedSlice cells p = true) :
    ∃ idx c, p = .var idx ∧ cells[idx]? = some c ∧ c.ref = true ∧ c.fixed = true := by
  unfold fixedSlice at h
  split at h
  · rename_i idx
    split at h
    · rename_i c hc
      simp only [Bool.and_eq_true] at h
      exact ⟨idx, c, rfl, hc, h.1, h.2⟩
    · cases h
  · cases h

theorem fixedArray_var {cells : List Cell} {p : Place} (h : fixedArray cells p = true) :
    ∃ idx c, p = .var idx ∧ cells[idx]? = some c ∧ c.ref = false ∧ c.fixed = true := by
  unfold fixedArray at h
  split at h
  · rename_i idx
    split at h
    · rename_i c hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨idx, c, rfl, hc, h.1, h.2⟩
    · cases h
  · cases h

/-- The value at a path to all of a cell is the cell's. -/
theorem get_nil {st : State} {path : Path} (sel : path.sel = []) :
    st.get path = st.cellAt path.root := by
  obtain ⟨root, sel'⟩ := path
  cases sel
  simp only [State.get]
  split <;> simp_all [Val.get]

theorem SliceOk.tick {cells : List Cell} {st : State} {v : Val} (ok : SliceOk cells st v) :
    SliceOk cells st.tick v := ok

/-- **A bound reference points where its label says**: a term that `refBound` recognises gives,
without changing the store, a reference or slice into a cell that holds no reference and has the
label `refBound` gives. A borrow resolves its place into such a cell, a slice views one, and a
copy of a reference variable points where the variable's own cell does. A slice of all of a slice
parameter's array lies within it, and a fixed slice is a slice of a fixed slice. -/
theorem refBound_run {cells : List Cell} {bound : Exp} {cell : Cell} {direct : Option Nat}
    {ctx : Ctx} {st : State} {r : Outcome} (h : refBound cells bound = some (.ok (cell, direct)))
    (holds : Holds cells st) (ev : bound.eval ctx st = some r) :
    ∃ v, r = .value v st.tick ∧ CellOk (cell :: cells) 0 cell v ∧ SliceOk cells st v := by
  match bound with
  | .borrow x p =>
    obtain ⟨l, hl, h⟩ := ok_of_bind (Option.some.inj h)
    split at h <;> cases h
    obtain ⟨path, hpath, rfl⟩ := Option.map_eq_some_iff.mp ev
    obtain ⟨⟨lt, fx, label⟩, deep⟩ := holds.resolve hl hpath
    refine ⟨_, rfl, CellOk.top rfl ⟨path, fx, rfl, lt, label, fun e _ => deep _ (e ▸ label), nofun⟩,
      fun _ _ _ _ e => by cases e⟩
  | .slice x p lo hi =>
    obtain ⟨l, hl, h⟩ := ok_of_bind (Option.some.inj h)
    obtain ⟨llo, -, h⟩ := ok_of_bind h
    obtain ⟨lhi, -, h⟩ := ok_of_bind h
    dsimp only at h
    split at h
    · cases h
    split at h <;> cases h
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    rename_i path a b hpath _ _
    -- a fixed slice views a fixed slice variable or a fixed array variable
    have fixedVar : (fixedSlice cells p || fixedArray cells p) = true →
        ∃ idx c, p = .var idx ∧ cells[idx]? = some c ∧ c.fixed = true ∧ c.secret = l.root ∧
          (c.ref = false → path = ⟨st.cells.length - 1 - idx, []⟩) := fun e => by
      simp only [Bool.or_eq_true] at e
      rcases e with e | e
      · obtain ⟨idx, c, rfl, hc, ref, fixed⟩ := fixedSlice_var e
        simp only [viewPlace, viewLabel, hc] at hl
        cases hl
        exact ⟨idx, c, rfl, hc, fixed, rfl, by simp [ref]⟩
      · obtain ⟨idx, c, rfl, hc, ref, fixed⟩ := fixedArray_var e
        simp only [viewPlace, viewLabel, hc] at hl
        cases hl
        simp only [Place.resolve] at hpath; split at hpath <;> cases hpath
        exact ⟨idx, c, rfl, hc, fixed, rfl, fun _ => rfl⟩
    split at ev <;> try cases ev
    · rename_i elems got
      split at ev <;> cases ev
      rename_i fits
      obtain ⟨lt, fx, label⟩ := (holds.view hl hpath got).1 elems rfl
      refine ⟨_, rfl, CellOk.top rfl ⟨path, fx, rfl, lt, label, nofun, fun e => ?_⟩, ?_⟩
      · obtain ⟨idx, c, rfl, hc, fixed, sec, plain⟩ := fixedVar e
        cases ref : c.ref
        · -- a fixed array variable, all of whose cell the slice views
          obtain rfl := plain ref
          have lt' : idx < cells.length := by
            rcases List.getElem?_eq_some_iff.mp hc with ⟨lt', -⟩; exact lt'
          have lt'' : idx < st.cells.length := holds.length ▸ lt'
          simp only [holds.length, index_of_level lt', hc, Option.some.injEq] at label
          cases c; simp only at ref fixed sec; subst ref fixed sec
          simp only [Cell.mk.injEq] at label
          exact ⟨by simp_all, rfl, _, _, rfl⟩
        · -- a fixed slice variable holds a slice, not an array
          simp only [Place.resolve] at hpath; split at hpath <;> cases hpath
          rw [get_var ‹_›] at got
          obtain ⟨_, _, points, -⟩ := holds.copy hc ref got
          simp [Val.target] at points
      · rintro array start len s ⟨⟩ sel -
        exact ⟨elems, by rw [← get_nil sel]; exact got, by omega⟩
    · rename_i array start len got
      split at ev <;> cases ev
      rename_i fits
      obtain ⟨idx, rfl, hv⟩ := holds.view_slice hl hpath got
      obtain ⟨lt, fx, label⟩ := (holds.view hl hpath got).2 array start len rfl
      refine ⟨_, rfl, CellOk.top rfl ⟨array, fx, rfl, lt, label, nofun, fun e => ?_⟩, ?_⟩
      · obtain ⟨idx', c, e', hc, fixed, sec, -⟩ := fixedVar e
        cases e'
        cases ref : c.ref
        · -- a variable that holds no reference holds no slice
          have := (holds.cell idx c _ hc hv).1 ref; simp [pointsBelow] at this
        obtain ⟨t, fx', points, -, label', -, rest⟩ := holds.copy hc ref hv
        simp only [Val.target, Option.some.injEq] at points; subst points
        obtain ⟨fx'', sel, -⟩ := rest fixed
        rw [sec, label] at label'; cases label'
        exact ⟨fx'', sel, _, _, rfl⟩
      · rintro array' start' len' s ⟨⟩ sel cell
        obtain ⟨elems, got', inside⟩ := holds.slices idx _ hv array start len s rfl sel cell
        exact ⟨elems, got', by omega⟩
  | .atom (.var idx) =>
    simp only [refBound] at h
    split at h <;> try cases h
    rename_i c hc
    split at h <;> cases h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨v, rfl, CellOk.top ‹_› (holds.copy hc ‹_› hv), holds.slices idx v hv⟩
  | .read (.var idx) =>
    simp only [refBound] at h
    split at h <;> try cases h
    rename_i c hc
    split at h <;> cases h
    simp only [Exp.eval] at ev
    split at ev <;> try cases ev
    rename_i path hpath
    simp only [Place.resolve] at hpath
    split at hpath <;> cases hpath
    rename_i lt
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    rw [get_var lt] at hv
    exact ⟨v, rfl, CellOk.top ‹_› (holds.copy hc ‹_› hv), holds.slices idx v hv⟩
  -- every other term binds no reference; listing them spares the match a search for them
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..)
  | .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call ..
  | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk
  | .cont | .ret .. => simp [refBound] at h

/-! ## Terms that bind or write -/

theorem letIn_run {scope : Scope} {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (okBound : RunOk scope ctx bound) (okBody : RunOk scope ctx body) :
    RunOk scope ctx (.letIn ty bound body) := by
  intro cells pc out st r h holds ev
  simp only [Exp.eval] at ev
  rcases check_letIn h with ⟨cell, direct, hl, hb⟩ | ⟨-, b, secret, fx, o, hb, -, ho, rfl⟩
  · -- a reference or slice, which points into a cell of the label `cell` gives
    split at ev
    · rename_i v st' hv
      obtain ⟨w, hw, top, slice⟩ := refBound_run hl holds.tick hv
      cases hw
      obtain ⟨r', ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      exact (okBody _ _ _ _ _ hb (holds.tick.tick.push top slice.tick) ran).pop.sub
        (fun _ => (Keeps.tick cells st).trans (Keeps.tick cells _)) id (fun _ e => e)
    · rename_i hne hv
      obtain ⟨w, hw, -⟩ := refBound_run hl holds.tick hv
      cases hw; exact (hne _ rfl).elim
    · cases ev
  · -- any other value, which holds no reference
    split at ev
    · rename_i v st' hv
      have one := okBound _ _ _ _ _ hb holds.tick hv
      obtain ⟨r', ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      exact (okBody _ _ _ _ _ ho (one.holds.push ⟨fun _ => one.free, nofun⟩ (.free one.free))
        ran).pop.sub
        (fun e => (Keeps.tick cells st).trans (one.keeps e)) (by simp_all) (by simp_all [Out.at])
    · rename_i hv; cases ev
      exact (okBound _ _ _ _ _ hb holds.tick hv).sub (fun _ => Keeps.tick cells st) id
        (by simp_all [Out.at])
    · cases ev

theorem assign_run {scope : Scope} {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : RunOk scope ctx rhs) :
    RunOk scope ctx (.assign p rhs) := by
  intro cells pc out st r h holds ev
  obtain ⟨o, l, ho, hl, fits, rfl⟩ := check_assign h
  simp only [Exp.eval] at ev
  split at ev
  · -- the place lies in a cell that holds no reference, secret under a secret program counter
    rename_i v st' hv
    have one := okRhs _ _ _ _ _ ho holds.tick hv
    split at ev <;> try cases ev
    rename_i path hpath
    obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp ev
    have written := one.holds.setDeep (one.holds.resolve hl hpath) one.free hset
    exact ⟨written.1, rfl, fun e => (Keeps.tick cells st).trans ((one.keeps e).trans
      (written.2.2 (fits (by simp [(check_bounded scope rhs _ _ _ ho).value e])))), nofun⟩
  · rename_i hv; cases ev
    exact (okRhs _ _ _ _ _ ho holds.tick hv).sub (fun _ => Keeps.tick cells st) id
      (by simp_all [Out.at])
  · cases ev

theorem matchEnum_run {scope : Scope} {ctx : Ctx} {p : Place} {arms : ExpList}
    (okArms : ArmsRunOk scope ctx arms) : RunOk scope ctx (.matchEnum p arms) := by
  intro cells pc out st r h holds ev
  obtain ⟨l, o, hl, ho, rfl⟩ := check_matchEnum h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i path hpath
  split at ev <;> try cases ev
  rename_i tag payload got
  obtain ⟨r', ran, rfl⟩ := Option.map_eq_some_iff.mp ev
  -- the payload is read from a cell that holds no reference
  have free : refFree payload = true := by
    simpa [pointsBelow] using holds.get_free (holds.resolve hl hpath).1 got
  exact (okArms _ _ _ _ _ _ ho (holds.tick.push ⟨fun _ => free, nofun⟩ (.free free)) ran).pop.sub
    (fun _ => Keeps.tick cells st) (by simp_all) (by simp_all [Out.at])

/-- Iterations of a loop body that each keep the store keep it. -/
theorem iterate_ran {cells : List Cell} {pc : Bool} {out : Out}
    {body : Nat → State → Option Outcome}
    (step : ∀ i st r, Holds cells st → body i st = some r → Ran cells pc out st r) :
    ∀ (count counter : Nat) (st : State) (r : Outcome), Holds cells st →
      Exp.iterate body count counter st = some r → Ran cells pc out st r
  | 0, _, st, r, holds, ev => by cases ev; exact ⟨holds, rfl, fun _ => Keeps.refl cells st, nofun⟩
  | count + 1, counter, st, r, holds, ev => by
    simp only [Exp.iterate] at ev
    split at ev
    case' h_1 | h_2 =>
      rename_i hb
      have one := step _ _ _ holds hb
      exact (iterate_ran step count (counter + 1) _ r one.holds ev).sub one.keeps id (fun _ e => e)
    · rename_i hb; cases ev
      have one := step _ _ _ holds hb
      exact ⟨one.holds, rfl, one.keeps, nofun⟩
    · rename_i hb; cases ev; exact step _ _ _ holds hb
    · cases ev

theorem loop_run {scope : Scope} {ctx : Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (okBody : RunOk scope ctx body) : RunOk scope ctx (.loop ty lo hi limit body) := by
  intro cells pc out st r h holds ev
  obtain ⟨ll, lh, o, -, -, ho, alt⟩ := check_loop h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  -- each iteration runs the body with the counter, a scalar, in one more cell
  have ran := iterate_ran (cells := cells) (pc := pc || ll || lh) (out := o) (fun i s r' held step => by
      obtain ⟨r'', ran, rfl⟩ := Option.map_eq_some_iff.mp step
      exact (okBody _ _ _ _ _ ho (held.push ⟨fun _ => rfl, nofun⟩ (.free rfl)) ran).pop) _ _ _ _ holds.tick
      ev
  refine ran.sub (fun _ => Keeps.tick cells st) (fun e => by simp [e]) fun e x => ?_
  rcases alt with ⟨rfl, -⟩ | ⟨off, -⟩
  · exact x
  · simp_all

/-! ## Calls -/

/-- Labels that fit the parameters mark exactly the slices. -/
theorem slicesFit_iff {slices : List Bool} {tys : List Ty} (h : slicesFit slices tys = true)
    (k : Nat) : slices[k]? = some true ↔ (tys.map Inline.isSlice)[k]? = some true := by
  simp only [slicesFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← h.2, List.getElem?_append]
  split
  · rfl
  · rename_i ge
    simp only [List.getElem?_replicate]
    constructor
    · intro e; rw [List.getElem?_eq_none (by omega)] at e; cases e
    · intro e; split at e <;> simp_all

/-- Two lists of values that agree in shape at the slices one list of marks gives agree at the
slices another gives, when both mark the same. -/
theorem _root_.Millipede.Core.Noninterference.ShapeAgree.congr {a b : List Bool} {vs₁ vs₂ : List Val}
    (same : ∀ k : Nat, a[k]? = some true ↔ b[k]? = some true)
    (h : Noninterference.ShapeAgree a vs₁ vs₂) :
    Noninterference.ShapeAgree b vs₁ vs₂ :=
  fun k e₁ e₂ hk => h k e₁ e₂ ((same k).mpr hk)

theorem callLabel_ok {labels : Callee → Option FnLabels} {cells : List Cell} {pc : Bool}
    {callee : Callee} {sig : Sig} {args : List Atom} {value : Bool}
    (h : callLabel labels cells pc callee sig args = .ok value) :
    ∃ own ls, labels callee = some own ∧ argLabels cells sig.params args = .ok ls ∧
      ((∀ sym, callee = .fn sym → False) → (own.params.all (·.fixed) && own.result.fixed) = true) ∧
      slicesFit own.slices sig.params = true ∧
      flowsAll ls (own.params.map (·.at (instOf own.params ls))) = true ∧
      (pc = true → reachesWorld callee own = false) ∧
      writesOk pc sig.params args ls (finalLabels callee own sig.params (instOf own.params ls)) =
        .ok () ∧ value = own.result.at (instOf own.params ls) := by
  simp only [callLabel] at h
  rcases hown : labels callee with _ | own <;> simp only [hown] at h
  · cases h
  obtain ⟨ls, hls, h⟩ := ok_of_bind h
  repeat' split at h
  all_goals first
    | cases h; done
    | obtain ⟨u, hw, h⟩ := ok_of_bind h
      exact ⟨own, ls, rfl, hls, fun ne => by first | exact (ne _ rfl).elim | simp_all, by simp_all,
        by simp_all, fun e => by simp_all, hw,
        (Except.ok.inj h).symm⟩

theorem argLabels_getElem {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List Bool}, argLabels cells tys args = .ok ls →
      ∀ (i : Nat) (ty : Ty) (a : Atom), tys[i]? = some ty → args[i]? = some a →
        ∃ l, ls[i]? = some l ∧ argLabel cells ty a = .ok l
  | [], [], _, _, _, _, _, ht, _ => by simp at ht
  | ty :: tys, a :: as, ls, h, i, t, b, ht, hb => by
    simp only [argLabels] at h
    obtain ⟨l, hl, h⟩ := ok_of_bind h
    obtain ⟨rest, hrest, h⟩ := ok_of_bind h
    cases h
    cases i with
    | zero => simp at ht hb; subst ht hb; exact ⟨l, rfl, hl⟩
    | succ i => simpa using argLabels_getElem hrest i t b (by simpa using ht) (by simpa using hb)
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _ => by cases h

theorem isByRef_of_isExclusive {ty : Ty} (h : ty.isExclusive = true) : ty.isByRef = true := by
  cases ty <;> simp_all [Ty.isExclusive, Ty.isByRef]

/-- Under a secret program counter, the check lets a call write back only into secret cells. -/
theorem writesOk_secret :
    ∀ {tys : List Ty} {args : List Atom} {ls finals : List Bool},
      writesOk true tys args ls finals = .ok () →
      ∀ (i : Nat) (ty : Ty) (l : Bool), tys[i]? = some ty → ty.isExclusive = true →
        ls[i]? = some l → l = true
  | [], _, _, _, _, _, _, _, ht, _, _ => by simp at ht
  | ty :: tys, a :: as, l :: ls, finals, h, i, t, l', ht, ex, hl => by
    simp only [writesOk] at h
    have later : ∀ {finals}, writesOk true tys as ls finals = .ok () → ∀ i,
        (ty :: tys)[i + 1]? = some t → (l :: ls)[i + 1]? = some l' → l' = true := fun h i ht hl =>
      writesOk_secret h i t l' (by simpa using ht) ex (by simpa using hl)
    split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases i with
          | zero => simp at ht hl; subst ht hl; simp_all
          | succ i => exact later h i ht hl
      · cases h
    · cases i with
      | zero => simp at ht; subst ht; simp_all
      | succ i => exact later h i ht hl
  | _ :: _, [], _, _, h, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _ => by cases h

/-- The label `argLabel` gives a reference or slice variable is its cell's. -/
theorem argLabel_var {cells : List Cell} {ty : Ty} {idx : Nat} {l : Bool}
    (byRef : ty.isByRef = true) (hl : argLabel cells ty (.var idx) = .ok l) :
    ∃ c, cells[idx]? = some c ∧ c.ref = true ∧ c.secret = l ∧
      (l = true → Inline.isSlice ty = true → fixedSlice cells (.var idx) = true) := by
  simp only [argLabel, byRef, ite_true] at hl
  obtain ⟨l', hl', hl⟩ := ok_of_bind hl
  simp only [refLabel] at hl'
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl'
  · cases hl'
  cases hr : c.ref <;> simp only [hr, refuse, ite_true, ite_false, Bool.false_eq_true,
    reduceCtorEq, Except.ok.injEq] at hl'
  subst hl'
  split at hl
  · cases hl
  · rename_i fits
    cases hl
    exact ⟨c, rfl, hr, rfl, fun s sl => by simp_all⟩

/-- The value of an atom lies within each fixed array it views. -/
theorem Holds.atom_slice {cells : List Cell} {st : State} {width : Width} {a : Atom} {v : Val}
    (h : Holds cells st) (hv : a.eval width st.cells = some v) : SliceOk cells st v := by
  cases a with
  | var idx => exact h.slices idx v hv
  | lit ty n => simp only [Atom.eval] at hv; split at hv <;> cases hv; exact .free rfl
  | unit => cases hv; exact .free rfl

/-- An argument the check accepts for a parameter passed by reference holds a reference or slice
into a cell of the label it gives, and any other argument holds no reference. A reference points
below the top of a fixed array. -/
theorem Holds.arg {cells : List Cell} {st : State} {width : Width} {ty : Ty} {a : Atom} {l : Bool}
    {v : Val} (h : Holds cells st) (hl : argLabel cells ty a = .ok l)
    (hv : a.eval width st.cells = some v) :
    (ty.isByRef = true → ∃ path, v.target = some path ∧ LiesIn cells path l ∧
      ∀ p, v = .ref p → Deep cells p) ∧
      (ty.isByRef = false → refFree v = true) := by
  by_cases byRef : ty.isByRef = true
  · refine ⟨fun _ => ?_, fun e => by simp_all⟩
    cases a with
    | var idx =>
      obtain ⟨c, hc, ref, rfl, -⟩ := argLabel_var byRef hl
      obtain ⟨path, fx, points, lt, label, deep, -⟩ := h.copy hc ref hv
      refine ⟨path, points, ⟨lt, fx, label⟩, fun p e s lab => ?_⟩
      rw [e] at points; cases points
      rw [label] at lab; cases lab
      exact deep rfl e
    | _ => simp [argLabel, byRef, refuse] at hl
  · simp only [argLabel, byRef, Bool.false_eq_true, ite_false] at hl
    exact ⟨fun e => absurd e byRef, fun _ => h.atom_free hl hv⟩

/-- Each argument of a call the check accepts has a label, and points into a cell of that label
when its parameter is passed by reference, or holds no reference when it is not. -/
theorem Holds.args {cells : List Cell} {st : State} {width : Width} {tys : List Ty}
    {args : List Atom} {vals : List Val} {ls : List Bool} (h : Holds cells st)
    (hvals : args.mapM (Atom.eval width st.cells) = some vals) (hls : argLabels cells tys args = .ok ls)
    (i : Nat) (ty : Ty) (v : Val) (hty : tys[i]? = some ty) (hv : vals[i]? = some v) :
    ∃ a l, args[i]? = some a ∧ a.eval width st.cells = some v ∧ ls[i]? = some l ∧
      argLabel cells ty a = .ok l ∧
      (ty.isByRef = true → ∃ path, v.target = some path ∧ LiesIn cells path l ∧
        ∀ p, v = .ref p → Deep cells p) ∧
      (ty.isByRef = false → refFree v = true) := by
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
  obtain ⟨l, hl, hal⟩ := argLabels_getElem hls i ty a hty ha
  exact ⟨a, l, ha, hav, hl, hal, h.arg hal hav⟩

/-- The values a call passes hold no reference: a reference or slice argument points into a cell
that holds none, and any other argument holds none. -/
theorem Holds.passArgs {cells : List Cell} {st : State} {tys : List Ty} {vals passed : List Val}
    (h : Holds cells st)
    (args : ∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → vals[i]? = some v →
      (ty.isByRef = true → ∃ path secret, v.target = some path ∧ LiesIn cells path secret) ∧
        (ty.isByRef = false → refFree v = true))
    (pass : st.passArgs tys vals = some passed) : ∀ w ∈ passed, refFree w = true := by
  intro w hw
  obtain ⟨i, ty, v, hty, hv, hpass⟩ := passArgs_getElem? pass w hw
  obtain ⟨byRef, byVal⟩ := args i ty v hty hv
  unfold State.passArg at hpass
  split at hpass
  · obtain ⟨_, _, points, lies⟩ := byRef ‹_›
    cases points
    exact h.get_free lies hpass
  · obtain ⟨_, _, points, lies⟩ := byRef ‹_›
    cases points
    split at hpass <;> cases hpass
    have old := h.get_free lies ‹_›
    simp only [pointsBelow, allPointBelow_iff] at old ⊢
    exact fun x hx => old x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · cases hpass
  · cases hpass; exact byVal ‹_›

/-- Writing back the final value of an exclusive argument that points into a cell that holds no
reference keeps the store, and keeps the public cells when the cell is secret. A slice's final
value replaces the slice's elements, so an array the slice lies within keeps its length. -/
theorem Holds.writeArg {cells : List Cell} {st st' : State} {v final : Val} {path : Path}
    {secret : Bool} (h : Holds cells st) (points : v.target = some path)
    (lies : LiesIn cells path secret) (deep : ∀ p, v = .ref p → Deep cells p)
    (slice : SliceOk cells st v) (free : refFree final = true)
    (w : st.writeArg v final = some st') :
    Holds cells st' ∧ Shaped cells st st' ∧ (secret = true → Keeps cells st st') := by
  unfold State.writeArg at w
  split at w
  · cases points; exact h.set lies free (fun s e => .inl (deep _ rfl s e)) w
  · cases points
    rename_i start len new
    split at w <;> try cases w
    rename_i elems got
    split at w <;> try cases w
    rename_i fits
    refine h.set lies ?_ (fun s e => ?_) w
    · have old := h.get_free lies got
      simp only [pointsBelow, allPointBelow_iff, List.mem_append] at old free ⊢
      rintro x ((hx | hx) | hx)
      · exact old x (List.mem_of_mem_take hx)
      · exact free x hx
      · exact old x (List.mem_of_mem_drop hx)
    · by_cases sel : path.sel = []
      · refine .inr fun elems' got' => ⟨_, rfl, ?_⟩
        obtain ⟨elems₀, got₀, inside⟩ := slice path start len s rfl sel e
        rw [get_nil sel, got₀] at got; cases got
        rw [got₀] at got'; cases got'
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      · exact .inl sel
  · cases w

/-- **A write-back keeps the store**: writing back final values without references through
exclusive arguments that point into cells that hold none keeps the store, and keeps the public
cells when, under a secret program counter, every such cell is secret. -/
theorem Holds.writeBack {cells : List Cell} {pc : Bool} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State}, Holds cells st →
      (∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → ty.isExclusive = true →
        vals[i]? = some v →
        ∃ path secret, v.target = some path ∧ LiesIn cells path secret ∧
          (∀ p, v = .ref p → Deep cells p) ∧ (pc = true → secret = true)) →
      (∀ v ∈ vals, SliceOk cells st v) →
      (∀ f ∈ finals, refFree f = true) → st.writeBack tys vals finals = some st' →
      Holds cells st' ∧ Shaped cells st st' ∧ (pc = true → Keeps cells st st')
  | [], [], [], st, _, h, _, _, _, w => by
    cases w; exact ⟨h, Shaped.refl cells st, fun _ => Keeps.refl cells st⟩
  | ty :: tys, v :: vs, finals, st, st', h, args, slices, free, w => by
    simp only [State.writeBack] at w
    have later := fun i t u (ht : tys[i]? = some t) => args (i + 1) t u (by simpa using ht)
    split at w
    · split at w <;> try cases w
      split at w <;> try cases w
      rename_i final rest _ st₁ hw
      obtain ⟨path, secret, points, lies, deep, sec⟩ := args 0 ty v rfl ‹_› rfl
      have one := h.writeArg points lies deep (slices v (List.mem_cons_self ..))
        (free final (List.mem_cons_self ..)) hw
      have two := Holds.writeBack one.1 (fun i t u ht ex hu => later i t u ht ex (by simpa using hu))
        (fun u hu => (slices u (List.mem_cons_of_mem _ hu)).shaped one.2.1)
        (fun f hf => free f (List.mem_cons_of_mem _ hf)) w
      exact ⟨two.1, one.2.1.trans two.2.1, fun e => (one.2.2 (sec e)).trans (two.2.2 e)⟩
    · exact Holds.writeBack h (fun i t u ht ex hu => later i t u ht ex (by simpa using hu))
        (fun u hu => slices u (List.mem_cons_of_mem _ hu)) free w
  | [], [], _ :: _, _, _, _, _, _, _, w | [], _ :: _, _, _, _, _, _, _, _, w
  | _ :: _, [], _, _, _, _, _, _, _, w => by cases w

/-- **A call keeps the store**: a call the check accepts passes values without references, gets
back values without references, and writes them only into cells that hold none. Under a secret
program counter the check lets it write back only into secret cells and refuses a callee that may
reach the world, so the callee is a function whose labels say that it keeps the world. -/
theorem call_run {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) (callee : Callee) (sig : Sig) (args : List Atom) :
    RunOk scope ⟨width, env o, o⟩ (.call callee sig args) := by
  intro cells pc out st r h holds ev
  obtain ⟨value, hl, rfl⟩ := check_call h
  obtain ⟨own, ls, hown, hls, -, -, -, reach, writes, -⟩ := callLabel_ok hl
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i vals hvals
  split at ev <;> try cases ev
  rename_i passed hpassed
  split at ev <;> try cases ev
  rename_i result hcall
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  -- each argument points into a cell of its label, or holds no reference
  have each := holds.args hvals hls
  have passedFree := holds.passArgs (fun i ty v hty hv => by
    obtain ⟨-, l, -, -, -, -, byRef, byVal⟩ := each i ty v hty hv
    exact ⟨fun e => by obtain ⟨path, points, lies, -⟩ := byRef e; exact ⟨path, l, points, lies⟩,
      byVal⟩)
    hpassed
  -- what the callee gives back holds no reference
  have back : refFree result.result = true ∧ ∀ f ∈ result.finals, refFree f = true := by
    cases callee with
    | fn sym => exact envOk.refFree sym o passed st.world result passedFree hcall
    | externC _ | syscall _ => exact callExtern_refFree (by simpa only [Ctx.call] using hcall)
  have written := holds.writeBack (pc := pc) (fun i ty v hty ex hv => by
      obtain ⟨-, l, -, -, hl, -, byRef, -⟩ := each i ty v hty hv
      obtain ⟨path, points, lies, deep⟩ := byRef (isByRef_of_isExclusive ex)
      exact ⟨path, l, points, lies, deep, fun e => writesOk_secret (e ▸ writes) i ty l hty ex hl⟩)
    (fun v hv => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hi
      exact holds.atom_slice hav)
    back.2 hw
  refine ⟨⟨written.1.length, written.1.cell, written.1.slices⟩, back.1,
    fun e => ⟨(written.2.2 e).same, ?_⟩, nofun⟩
  -- under a secret program counter the callee is a function that keeps the world
  have quiet := reach e
  cases callee with
  | fn sym => exact envOk.keeps sym own o passed st.world result hown quiet hcall
  | externC _ | syscall _ => cases quiet

/-! ## Every term -/

mutual
/-- Every run of a term the check accepts keeps the store's labels, by structural induction on the
term. -/
theorem runs {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (e : Exp) → RunOk scope ⟨width, env o, o⟩ e
  | .atom a => atom_run _ _ a
  | .bin op ty a b => arith_run _ _ _ (.inl ⟨op, ty, a, b, rfl⟩)
  | .checked op ty a b => arith_run _ _ _ (.inr (.inl ⟨op, ty, a, b, rfl⟩))
  | .un op ty a => arith_run _ _ _ (.inr (.inr ⟨op, ty, a, rfl⟩))
  | .read p => read_run _ _ p
  | .borrow x p => ref_run _ _ _ (.inl ⟨x, p, rfl⟩)
  | .borrow2 p q => ref_run _ _ _ (.inr (.inl ⟨p, q, rfl⟩))
  | .slice x p lo hi => ref_run _ _ _ (.inr (.inr ⟨x, p, lo, hi, rfl⟩))
  | .len p => len_run _ _ p
  | .mk ty args => mk_run _ _ ty args
  | .ctor ty tag a => ctor_run _ _ ty tag a
  | .call callee sig args => call_run envOk width o callee sig args
  | .letIn _ bound body => letIn_run (runs envOk width o bound) (runs envOk width o body)
  | .assign _ rhs => assign_run (runs envOk width o rhs)
  | .seq first second => seq_run (runs envOk width o first) (runs envOk width o second)
  | .ite _ t f => ite_run (runs envOk width o t) (runs envOk width o f)
  | .matchEnum _ arms => matchEnum_run (armsRuns envOk width o arms)
  | .switch _ _ arms dflt => switch_run (armsRuns envOk width o arms) (runs envOk width o dflt)
  | .loop _ _ _ _ body => loop_run (runs envOk width o body)
  | .brk => exit_run _ _ _ (.inl rfl)
  | .cont => exit_run _ _ _ (.inr rfl)
  | .ret a => ret_run _ _ a
/-- Every run of an arm of a list the check accepts keeps the store's labels. -/
theorem armsRuns {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (arms : ExpList) → ArmsRunOk scope ⟨width, env o, o⟩ arms
  | .nil => fun _ _ _ _ _ _ _ _ ev => by cases ev
  | .cons e es => cons_run (runs envOk width o e) (armsRuns envOk width o es)
end

/-- **A run of a checked term keeps the store's labels**: in an environment whose functions meet
`EnvLabelled`, a run of a term that Core's label check accepts, from a store that holds what the
labels `cells` say, ends in a store that holds what they say and with a value without references.
Under a secret program counter it changes no public cell and no event, and it leaves its block
early only when the check's outcome says that it may. -/
theorem run {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    {width : Width} {o : Oracle} {e : Exp} {cells : List Cell} {pc : Bool} {out : Out} {st : State}
    {r : Outcome} (h : check scope cells pc e = .ok out) (holds : Holds cells st)
    (ev : e.eval ⟨width, env o, o⟩ st = some r) : Ran cells pc out st r :=
  runs envOk width o e cells pc out st r h holds ev

/-- A run of an arm of a list the check accepts keeps the store's labels, as `run` says of a
term. -/
theorem runArms {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    {width : Width} {o : Oracle} {arms : ExpList} {k : Nat} {cells : List Cell} {pc : Bool}
    {out : Out} {st : State} {r : Outcome} (h : checkArms scope cells pc arms = .ok out)
    (holds : Holds cells st) (ev : arms.evalArm ⟨width, env o, o⟩ k st = some r) :
    Ran cells pc out st r :=
  armsRuns envOk width o arms cells pc out k st r h holds ev

end Millipede.LabelSound
