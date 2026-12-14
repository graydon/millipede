module

public import Millipede.Compile.LabelSoundState
public import Millipede.Compile.BorrowSoundCall

/-!
# One run of a term the label check accepts

A run of a term that Core's label check accepts keeps the facts `Holds` states of its store, gives
back values without references, and under a secret program counter changes no public cell and no
event and leaves its block early only where the check says it may. `run` proves this by structural
induction over the term, one lemma per constructor, and `exit_result` proves that the check allows
an early exit under a secret program counter only when the function's result is secret.
-/

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow allPointBelow allPointBelow_iff get_refFree
  held_set_sublist held_of_refFree pointsBelow_of_held mapM_getElem? passArgs_getElem?
  callExtern_refFree)

/-! ## What the check gives -/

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
    (∃ target direct, refBound cells bound = some (.ok (target, direct)) ∧
      check scope (⟨target, true⟩ :: cells) pc body = .ok out) ∨
    (refBound cells bound = none ∧ ∃ b secret o, check scope cells pc bound = .ok b ∧
      check scope (⟨secret, false⟩ :: cells) (pc || b.exit) body = .ok o ∧
      out = .at pc o.value (b.exit || o.exit)) := by
  simp only [check] at h
  split at h
  · rename_i label hl
    obtain ⟨⟨target, direct⟩, hlabel, h⟩ := ok_of_bind h
    refine .inl ⟨target, direct, by rw [hl, hlabel], ?_⟩
    split at h
    · cases h
    · exact unbind_ok h
  · rename_i hl
    obtain ⟨b, hb, h⟩ := ok_of_bind h
    refine .inr ⟨hl, b, ?_⟩
    split at h <;> obtain ⟨o, ho, h⟩ := ok_of_bind h
    · exact ⟨true, o, hb, unbind_ok ho, (Except.ok.inj h).symm⟩
    · exact ⟨b.value, o, hb, unbind_ok ho, (Except.ok.inj h).symm⟩

theorem check_assign {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place} {rhs : Exp}
    {out : Out} (h : check scope cells pc (.assign p rhs) = .ok out) :
    ∃ r l, check scope cells pc rhs = .ok r ∧ placeLabel cells p = .ok l ∧
      (r.value = true → l.root = true) ∧ out = .at pc false r.exit := by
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
      checkArms scope (⟨pc || l.root || l.index, false⟩ :: cells) (pc || l.root || l.index) arms =
        .ok o ∧ out = .at pc (pc || l.root || l.index || o.value) o.exit := by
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
    ∃ inner o, (pc = true → inner = true) ∧
      check scope (⟨inner, false⟩ :: cells) inner body = .ok o ∧
      (out = .at pc false o.exit ∨ inner = false ∧
        ∃ o', check scope (⟨true, false⟩ :: cells) true body = .ok o' ∧ out = .at pc false o'.exit) := by
  simp only [check] at h
  obtain ⟨ll, hll, h⟩ := ok_of_bind h
  obtain ⟨lh, hlh, h⟩ := ok_of_bind h
  obtain ⟨o, ho, h⟩ := ok_of_bind h
  refine ⟨pc || ll || lh, o, fun e => by simp [e], unbind_ok ho, ?_⟩
  split at h
  · obtain ⟨o', ho', h⟩ := ok_of_bind h
    exact .inr ⟨by simp_all, o', unbind_ok ho', (Except.ok.inj h).symm⟩
  · exact .inl (Except.ok.inj h).symm

theorem check_call {scope : Scope} {cells : List Cell} {pc : Bool} {callee : Callee} {sig : Sig}
    {args : List Atom} {out : Out} (h : check scope cells pc (.call callee sig args) = .ok out) :
    ∃ value, callLabel scope.labels cells pc callee sig args = .ok value ∧
      out = .at pc value false := by
  simp only [check] at h
  obtain ⟨value, hv, h⟩ := ok_of_bind h
  exact ⟨value, hv, (Except.ok.inj h).symm⟩

theorem check_ret {scope : Scope} {cells : List Cell} {pc : Bool} {a : Atom} {out : Out}
    (h : check scope cells pc (.ret a) = .ok out) :
    ∃ la, atomLabel cells a = .ok la ∧ (pc = true → scope.result = true) ∧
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

theorem Bounded.at {scope : Scope} {pc value exit : Bool} (ok : exit = true → scope.result = true) :
    Bounded scope pc (.at pc value exit) :=
  ⟨fun e => by simp [Out.at, e], ok⟩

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
    rcases check_letIn h with ⟨target, -, -, hb⟩ | ⟨-, b, secret, o, hb, ho, rfl⟩
    · exact check_bounded scope body _ _ _ hb
    · exact Bounded.at fun e => by
        rcases Bool.or_eq_true_iff.mp e with e | e
        · exact (check_bounded scope bound _ _ _ hb).exit e
        · exact (check_bounded scope body _ _ _ ho).exit e
  | .assign _ rhs, _, _, _, h => by
    obtain ⟨r, -, hr, -, -, rfl⟩ := check_assign h
    exact Bounded.at (check_bounded scope rhs _ _ _ hr).exit
  | .seq first second, _, _, _, h => by
    obtain ⟨a, b, ha, hb, rfl⟩ := check_seq h
    exact Bounded.at fun e => by
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact (check_bounded scope first _ _ _ ha).exit e
      · exact (check_bounded scope second _ _ _ hb).exit e
  | .ite _ t f, _, _, _, h => by
    obtain ⟨_, ot, of, -, ht, hf, rfl⟩ := check_ite h
    exact Bounded.at fun e => by
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact (check_bounded scope t _ _ _ ht).exit e
      · exact (check_bounded scope f _ _ _ hf).exit e
  | .matchEnum _ arms, _, _, _, h => by
    obtain ⟨_, o, -, ho, rfl⟩ := check_matchEnum h
    exact Bounded.at (checkArms_bounded scope arms _ _ _ ho).exit
  | .switch _ _ arms dflt, _, _, _, h => by
    obtain ⟨_, oa, od, -, ha, hd, rfl⟩ := check_switch h
    exact Bounded.at fun e => by
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact (checkArms_bounded scope arms _ _ _ ha).exit e
      · exact (check_bounded scope dflt _ _ _ hd).exit e
  | .loop _ _ _ _ body, _, _, _, h => by
    obtain ⟨_, o, -, ho, rfl | ⟨-, o', ho', rfl⟩⟩ := check_loop h
    · exact Bounded.at (check_bounded scope body _ _ _ ho).exit
    · exact Bounded.at (check_bounded scope body _ _ _ ho').exit
  | .brk, _, _, _, h | .cont, _, _, _, h => by
    obtain ⟨ok, rfl⟩ := check_exit (by simp) h; exact Bounded.at ok
  | .ret _, _, _, _, h => by
    obtain ⟨_, -, ok, rfl⟩ := check_ret h; exact Bounded.at ok
/-- The check bounds the labels it gives the arms of a `match`, as `check_bounded` says of a
term. -/
theorem checkArms_bounded (scope : Scope) : ∀ (arms : ExpList) (cells : List Cell) (pc : Bool)
    (out : Out), checkArms scope cells pc arms = .ok out → Bounded scope pc out
  | .nil, _, _, _, h => by cases h; exact Bounded.at nofun
  | .cons e es, _, _, _, h => by
    obtain ⟨o, os, ho, hos, rfl⟩ := checkArms_cons h
    have one := check_bounded scope e _ _ _ ho
    have rest := checkArms_bounded scope es _ _ _ hos
    exact ⟨fun e => by simp [one.value e], fun e => by
      rcases Bool.or_eq_true_iff.mp e with e | e
      · exact one.exit e
      · exact rest.exit e⟩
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

theorem binOp_free {width : Width} {op : BinOp} {ty : Scalar} {a b : Nat} {v : Val}
    (h : op.apply width ty a b = some v) : refFree v = true := by
  cases op <;> simp only [BinOp.apply, Scalar.result] at h <;> (try split at h) <;> cases h <;> rfl

theorem checkedOp_free {width : Width} {op : CheckedOp} {ty : Scalar} {a b : Nat} {v : Val}
    (h : op.apply width ty a b = some v) : refFree v = true := by
  simp only [CheckedOp.apply] at h
  split at h
  · cases op <;> simp only [Option.some.injEq] at h <;> subst h <;> split <;> rfl
  · cases h

theorem unOp_free {width : Width} {op : UnOp} {ty : Scalar} {a : Nat} {v : Val}
    (h : op.apply width ty a = some v) : refFree v = true := by
  cases op <;> simp only [UnOp.apply] at h <;> (try split at h) <;> cases h <;> rfl

theorem atom_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.atom a) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨l, hl, -⟩ := ok_of_bind h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.atom_free hl hv)

theorem bin_run (scope : Scope) (ctx : Ctx) (op : BinOp) (ty : Scalar) (a b : Atom) :
    RunOk scope ctx (.bin op ty a b) := by
  intro cells pc out st r h holds ev
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (binOp_free hv)

theorem checked_run (scope : Scope) (ctx : Ctx) (op : CheckedOp) (ty : Scalar) (a b : Atom) :
    RunOk scope ctx (.checked op ty a b) := by
  intro cells pc out st r h holds ev
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (checkedOp_free hv)

theorem un_run (scope : Scope) (ctx : Ctx) (op : UnOp) (ty : Scalar) (a : Atom) :
    RunOk scope ctx (.un op ty a) := by
  intro cells pc out st r h holds ev
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (unOp_free hv)

theorem read_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.read p) := by
  intro cells pc out st r h holds ev
  simp only [check] at h
  obtain ⟨l, hl, -⟩ := ok_of_bind h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  rename_i path hpath
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.get_free (holds.resolve hl hpath).2 hv)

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
    (ref : (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨ ∃ x p lo hi, e = .slice x p lo hi) :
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

end Millipede.LabelSound
