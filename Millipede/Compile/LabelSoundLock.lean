module

public import Millipede.Compile.LabelSoundRun

/-!
# Two runs of a term the label check accepts

Two runs of a term that Core's label check accepts under a public program counter, from stores
that `Rel` relates and against oracles that agree on public calls, end in related stores. Their
signals agree unless the check's outcome says that the term may leave early under a secret
program counter: both finish normally, with the same value when the value is public, or both
leave by the same `break`, `continue` or `return`, with the same returned value when the result
is public. `lock` proves this by structural induction over the term, as `run` proves its facts
about one run.

Where a term branches on a secret, or goes on in one run after the other has left early, the
check has raised the program counter, so `run` confines what each run does there to secret cells
and `Rel.keeps` relates the ends. A call meets its callee's guarantee: a function's from
`EnvLabelled`, and an extern's from the hypothesis `ExternsNoninterfere`.
-/

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow mapM_getElem? passArgs_getElem? callExtern_refFree)

/-! ## Signals that agree -/

/-- Two runs' signals agree for an observer: they are of the same kind, with the same value when
`value`, the label of the term's value, is public, and the same returned value when the result is
public. This is a `Prop`. -/
def Agree (scope : Scope) (value : Bool) : Signal → Signal → Prop
  | .normal v₁, .normal v₂ => value = false → v₁ = v₂
  | .brk, .brk | .cont, .cont => True
  | .ret v₁, .ret v₂ => scope.result = false → v₁ = v₂
  | _, _ => False

theorem Agree.mono {scope : Scope} {v v' : Bool} {s₁ s₂ : Signal} (h : Agree scope v s₁ s₂)
    (le : v' = false → v = false) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree]

/-- Signals that agree leave early together. -/
theorem Agree.early {scope : Scope} {v : Bool} {s₁ s₂ : Signal} (h : Agree scope v s₁ s₂) :
    s₁.early = s₂.early := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Early signals that agree do so whatever the label of the value. -/
theorem Agree.of_early {scope : Scope} {v v' : Bool} {s₁ s₂ : Signal} (h : Agree scope v s₁ s₂)
    (early : s₁.early = true) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- What two runs of a term the check accepts under a public program counter, with outcome
`out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is a `Prop`. -/
structure Lock (scope : Scope) (cells : List Cell) (out : Out) (r₁ r₂ : Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : Rel scope.labels cells r₁.state r₂.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : out.exit = false → Agree scope out.value r₁.signal r₂.signal

theorem Lock.mono {scope : Scope} {cells : List Cell} {o out : Out} {r₁ r₂ : Outcome}
    (l : Lock scope cells o r₁ r₂) (exit : out.exit = false → o.exit = false)
    (value : out.value = false → o.value = false) : Lock scope cells out r₁ r₂ :=
  ⟨l.rel, fun e => (l.agree (exit e)).mono value⟩

theorem Lock.pop {scope : Scope} {cells : List Cell} {c : Cell} {out : Out} {r₁ r₂ : Outcome}
    (l : Lock scope (c :: cells) out r₁ r₂) : Lock scope cells out r₁.pop r₂.pop :=
  ⟨l.rel.pop, l.agree⟩

theorem Rel.keep₁ {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st : State}
    (rel : Rel labels cells st₁ st₂) (k : Keeps cells st₁ st) (h : Holds cells st) :
    Rel labels cells st st₂ :=
  rel.keeps k (Keeps.refl _ _) h rel.holds₂

theorem Rel.keep₂ {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st : State}
    (rel : Rel labels cells st₁ st₂) (k : Keeps cells st₂ st) (h : Holds cells st) :
    Rel labels cells st₁ st :=
  rel.keeps (Keeps.refl _ _) k rel.holds₁ h

/-- A run under a secret program counter whose outcome allows no early exit finishes normally. -/
theorem Ran.normal {cells : List Cell} {out : Out} {st : State} {r : Outcome}
    (ran : Ran cells true out st r) (exit : out.exit = false) : ∃ v, r.signal = .normal v := by
  cases h : r.signal with
  | normal v => exact ⟨v, rfl⟩
  | _ => have := ran.exit rfl (by simp [h, Signal.early]); simp_all

/-- **Two confined runs lock**: two runs from related stores, each confined under a secret
program counter, end in related stores, and both finish normally when the outcome allows no early
exit. -/
theorem lock_secret {scope : Scope} {cells : List Cell} {out : Out} {st₁ st₂ : State}
    {r₁ r₂ : Outcome} (rel : Rel scope.labels cells st₁ st₂) (ran₁ : Ran cells true out st₁ r₁)
    (ran₂ : Ran cells true out st₂ r₂)
    (value : out.value = false → ∀ v₁ v₂, r₁.signal = .normal v₁ → r₂.signal = .normal v₂ →
      v₁ = v₂) :
    Lock scope cells out r₁ r₂ := by
  refine ⟨rel.keeps (ran₁.keeps rfl) (ran₂.keeps rfl) ran₁.holds ran₂.holds, fun e => ?_⟩
  obtain ⟨v₁, h₁⟩ := ran₁.normal e
  obtain ⟨v₂, h₂⟩ := ran₂.normal e
  rw [h₁, h₂]
  exact fun hv => value hv v₁ v₂ h₁ h₂

/-! ## Places -/

theorem Rel.length {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    (rel : Rel labels cells st₁ st₂) : st₁.cells.length = st₂.cells.length :=
  rel.holds₁.length.trans rel.holds₂.length.symm

/-- Two related stores agree at a path into a public cell. -/
theorem Rel.get_same {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {path : Path} (rel : Rel labels cells st₁ st₂) (lies : LiesIn cells path false) :
    st₁.get path = st₂.get path := by
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  obtain ⟨lt, fx, cell⟩ := lies
  rw [get_eq (by omega : path.root < st₁.cells.length), get_eq (by omega : path.root < st₂.cells.length),
    l₁, l₂, rel.same _ _ cell rfl]

/-- Two related stores agree at a path that a place of public root resolves to. -/
theorem Rel.lies {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {p : Place} {l : PlaceLabel} {path : Path} (rel : Rel labels cells st₁ st₂)
    (hl : placeLabel cells p = .ok l) (root : l.root = false) (hp : p.resolve width st₁ = some path) :
    st₁.get path = st₂.get path :=
  rel.get_same (by have := (rel.holds₁.resolve hl hp).1; rwa [root] at this)

/-- Two related stores agree at the cell of a variable both runs see. -/
theorem Rel.var_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {idx : Nat} {c : Cell} (rel : Rel labels cells st₁ st₂) (hc : cells[idx]? = some c)
    (pub : c.seen = true) :
    idx < st₁.cells.length ∧ idx < st₂.cells.length ∧
      st₁.get ⟨st₁.cells.length - 1 - idx, []⟩ = st₂.get ⟨st₂.cells.length - 1 - idx, []⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  refine ⟨by omega, by omega, ?_⟩
  rw [get_var (by omega), get_var (by omega)]
  exact rel.same idx c hc pub

theorem viewPlace_of_placeLabel {cells : List Cell} {p : Place} {l : PlaceLabel}
    (h : placeLabel cells p = .ok l) : viewPlace cells p = .ok l := by
  cases p with
  | var idx =>
    simp only [placeLabel] at h
    simp only [viewPlace, viewLabel]
    split at h
    · repeat' split at h
      all_goals simp_all [refuse]
    · cases h
  | _ => exact h

/-- **Public places resolve alike**: two related stores resolve a place whose labels are public
to the same path, and agree on the value there. -/
theorem Rel.view_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} (rel : Rel labels cells st₁ st₂) :
    ∀ {p : Place} {l : PlaceLabel}, viewPlace cells p = .ok l → l.root = false → l.index = false →
      p.resolve width st₁ = p.resolve width st₂ ∧
        ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path
  | .var idx, l, hl, root, _ => by
    simp only [viewPlace, viewLabel] at hl
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
    · cases hl
    cases hl
    obtain ⟨lt₁, lt₂, same⟩ := rel.var_eq hc (seen_of_public root)
    refine ⟨by simp [Place.resolve, lt₂, rel.length], fun path hp => ?_⟩
    simp only [Place.resolve, lt₁, ite_true, Option.some.injEq] at hp
    subst hp; rw [same, rel.length]
  | .field base k, l, hl, root, index => by
    have hb : placeLabel cells base = .ok l := hl
    have ih := (rel.view_eq (width := width) (viewPlace_of_placeLabel hb) root index).1
    exact ⟨by simp only [Place.resolve, ih], fun _ hp => rel.lies (p := .field base k) hl root hp⟩
  | .index base i, l, hl, root, index => by
    obtain ⟨view, li, hview, hli, hroot, hindex⟩ := placeLabel_index hl
    have pub : view.index = false ∧ li = false := by simpa [index] using hindex.symm
    have ih := rel.view_eq (width := width) hview (hroot ▸ root) pub.1
    have hi := rel.atom_scalar (width := width) (ty := .usize) (pub.2 ▸ hli)
    refine ⟨?_, fun _ hp => rel.lies (p := .index base i) hl root hp⟩
    cases hr : base.resolve width st₂ <;> cases hn : i.evalScalar width st₂.cells .usize <;>
      simp only [Place.resolve, ih.1, hi, hr, hn]
    rw [ih.2 _ (by rw [ih.1]; exact hr)]
  | .deref (.var idx), l, hl, root, _ => by
    have hp : placeLabel cells (.deref (.var idx)) = .ok l := hl
    simp only [placeLabel, bind, Except.bind] at hp
    split at hp
    · cases hp
    rename_i lr hlr
    cases hp
    simp only [refLabel] at hlr
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hlr
    · cases hlr
    cases hcr : c.ref <;> simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true,
      reduceCtorEq, Except.ok.injEq] at hlr
    subst hlr
    obtain ⟨lt₁, lt₂, same⟩ := rel.var_eq hc (seen_of_public root)
    refine ⟨?_, fun _ hp => rel.lies (p := .deref (.var idx)) hl root hp⟩
    simp only [Place.resolve, lt₁, lt₂, ite_true, same]
  | .deref (.field ..), _, hl, _, _ | .deref (.index ..), _, hl, _, _
  | .deref (.deref ..), _, hl, _, _ => by cases hl

theorem Rel.resolve_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {p : Place} {l : PlaceLabel} (rel : Rel labels cells st₁ st₂)
    (hl : placeLabel cells p = .ok l) (root : l.root = false) (index : l.index = false) :
    p.resolve width st₁ = p.resolve width st₂ :=
  (rel.view_eq (viewPlace_of_placeLabel hl) root index).1

/-- Writing the same value at the same path into a public cell of two related stores keeps them
related. -/
theorem Rel.set_same {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st₁' st₂' : State}
    {path : Path} {v : Val} (rel : Rel labels cells st₁ st₂) (lies : LiesIn cells path false)
    (h₁ : Holds cells st₁') (h₂ : Holds cells st₂') (s₁ : st₁.set path v = some st₁')
    (s₂ : st₂.set path v = some st₂') : Rel labels cells st₁' st₂' := by
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  obtain ⟨lt, fx, label⟩ := lies
  have same := rel.same _ _ label rfl
  unfold State.set at s₁ s₂
  rw [cellAt_eq (by omega), l₁] at s₁
  rw [cellAt_eq (by omega), l₂] at s₂
  rw [same] at s₁
  split at s₂ <;> try cases s₂
  rename_i cell hcell
  rw [hcell] at s₁
  split at s₂ <;> cases s₂
  rename_i cell' hset
  simp only [hset, Option.some.injEq] at s₁
  subst s₁
  refine ⟨h₁, h₂, fun idx c hc pub => ?_, rel.world⟩
  by_cases e : cells.length - 1 - path.root = idx
  · subst e; simp [List.getElem?_set, l₁, l₂]
  · rw [List.getElem?_set_ne e, List.getElem?_set_ne e]; exact rel.same idx c hc pub

/-! ## Terms that only compute a value -/

/-- Two runs of a term that finishes at once lock when their values are equal where the value's
label is public. -/
theorem lock_value {scope : Scope} {cells : List Cell} {l : Bool} {st₁ st₂ : State} {v₁ v₂ : Val}
    (rel : Rel scope.labels cells st₁ st₂) (same : l = false → v₁ = v₂) :
    Lock scope cells (.at false l false) (.value v₁ st₁.tick) (.value v₂ st₂.tick) :=
  ⟨rel.tick, fun _ h => same (by simpa [Out.at] using h)⟩

/-- Every two runs of a term the check accepts under a public program counter, from related
stores and against oracles `o₁` and `o₂`, lock. This is a `Prop`. -/
def LockOk (scope : Scope) (env : Oracle → Env) (width : Width) (o₁ o₂ : Oracle) (e : Exp) : Prop :=
  ∀ (cells : List Cell) (out : Out) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    check scope cells false e = .ok out → Rel scope.labels cells st₁ st₂ →
    e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁ → e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂ →
    Lock scope cells out r₁ r₂

/-- Every two runs of the same arm of a list the check accepts under a public program counter
lock. This is a `Prop`. -/
def ArmsLockOk (scope : Scope) (env : Oracle → Env) (width : Width) (o₁ o₂ : Oracle)
    (arms : ExpList) : Prop :=
  ∀ (cells : List Cell) (out : Out) (k : Nat) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    checkArms scope cells false arms = .ok out → Rel scope.labels cells st₁ st₂ →
    arms.evalArm ⟨width, env o₁, o₁⟩ k st₁ = some r₁ →
    arms.evalArm ⟨width, env o₂, o₂⟩ k st₂ = some r₂ → Lock scope cells out r₁ r₂

variable {scope : Scope} {env : Oracle → Env} {width : Width} {o₁ o₂ : Oracle}

theorem atom_lock (a : Atom) : LockOk scope env width o₁ o₂ (.atom a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  simp only [check] at h
  obtain ⟨l, hl, h⟩ := ok_of_bind h
  cases h
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  exact lock_value rel fun e => by subst e; rw [rel.atom_eq hl] at hv₁; simp_all

theorem arith_lock (e : Exp)
    (arith : (∃ op ty a b, e = .bin op ty a b) ∨ (∃ op ty a b, e = .checked op ty a b) ∨
      ∃ op ty a, e = .un op ty a) : LockOk scope env width o₁ o₂ e := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  rcases arith with ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, rfl⟩ <;>
    simp only [check] at h <;> simp only [Exp.eval] at ev₁ ev₂
  case' inl | inr.inl =>
    obtain ⟨la, ha, h⟩ := ok_of_bind h
    obtain ⟨lb, hb, h⟩ := ok_of_bind h
    cases h
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value rel fun e => ?_
    simp only [Bool.or_eq_false_iff] at e
    obtain ⟨rfl, rfl⟩ := e
    simp_all [rel.atom_scalar ha, rel.atom_scalar hb]
  case inr.inr =>
    obtain ⟨la, ha, h⟩ := ok_of_bind h
    cases h
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value rel fun e => ?_
    subst e
    simp_all [rel.atom_scalar ha]

theorem read_lock (p : Place) : LockOk scope env width o₁ o₂ (.read p) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  simp only [check] at h
  obtain ⟨l, hl, h⟩ := ok_of_bind h
  cases h
  simp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value rel fun e => ?_
  simp only [Bool.or_eq_false_iff] at e
  rw [rel.lies hl e.1 hp₁] at hv₁
  rw [rel.resolve_eq hl e.1 e.2, hp₂, Option.some.injEq] at hp₁
  subst hp₁
  rw [hv₂, Option.some.injEq] at hv₁
  exact hv₁.symm

theorem len_lock (p : Place) : LockOk scope env width o₁ o₂ (.len p) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  simp only [check] at h
  obtain ⟨b, hb, h⟩ := ok_of_bind h
  cases h
  simp only [lenLabel] at hb
  obtain ⟨l, hl, hb⟩ := ok_of_bind hb
  cases hb
  simp only [Exp.eval] at ev₁ ev₂
  by_cases fixed : fixedSlice cells p = true
  · -- a fixed slice variable holds the same slice in both runs
    obtain ⟨idx, c, rfl, hc, ref, fx⟩ := fixedSlice_var fixed
    have same := rel.same idx c hc (by simp [Cell.seen, ref, fx])
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ : idx < st₁.cells.length := by have := rel.holds₁.length; omega
    have lt₂ : idx < st₂.cells.length := by have := rel.holds₂.length; omega
    simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂, ← same] at ev₁ ev₂
    rcases hw : st₁.cells[idx]? with _ | w <;> rw [hw] at ev₁ ev₂
    · cases ev₁
    cases w <;> simp only [Option.some.injEq, reduceCtorEq] at ev₁ ev₂ <;> subst ev₁ ev₂ <;>
      exact lock_value rel fun _ => rfl
  · split at ev₁ <;> try cases ev₁
    rename_i path₁ hp₁
    split at ev₂ <;> try cases ev₂
    rename_i path₂ hp₂
    by_cases e : (l.root || l.index) = false
    · simp only [Bool.or_eq_false_iff] at e
      have view := rel.view_eq (width := width) hl e.1 e.2
      have same := view.2 _ hp₁
      rw [view.1, hp₂, Option.some.injEq] at hp₁
      subst hp₁
      rw [same] at ev₁
      split at ev₂ <;> simp only [*, reduceCtorEq, Option.some.injEq] at ev₁ ev₂ <;>
        subst ev₁ ev₂ <;> exact lock_value rel fun _ => rfl
    · repeat' split at ev₁ <;> try cases ev₁
      all_goals repeat' split at ev₂ <;> try cases ev₂
      all_goals exact lock_value rel fun e' => absurd (by simpa [fixed] using e') e

theorem mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | x :: xs, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := ok_of_bind h
    obtain ⟨bs, hbs, h⟩ := ok_of_bind h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨z, hz, e⟩ := mapM_mem hbs y hy; exact ⟨z, by simp [hz], e⟩

theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (by simp),
      mapM_congr (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem mk_lock (ty : Ty) (args : List Atom) : LockOk scope env width o₁ o₂ (.mk ty args) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  simp only [check] at h
  obtain ⟨ls, hls, h⟩ := ok_of_bind h
  cases h
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value rel fun e => ?_
  rw [mapM_congr fun a ha => ?_, hv₂, Option.some.injEq] at hv₁
  · rw [hv₁]
  obtain ⟨l, hl, ha⟩ := mapM_mem hls a ha
  have : l = false := by
    cases l
    · rfl
    · have := List.any_eq_false.mp e true hl; simp at this
  exact rel.atom_eq (this ▸ ha)

theorem ctor_lock (ty : Ty) (tag : Nat) (a : Atom) : LockOk scope env width o₁ o₂ (.ctor ty tag a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  simp only [check] at h
  obtain ⟨l, hl, h⟩ := ok_of_bind h
  cases h
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  exact lock_value rel fun e => by subst e; rw [rel.atom_eq hl] at hv₁; simp_all

/-- A reference made outside a `let` is refused. -/
theorem ref_lock (e : Exp) (ref : (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨
    ∃ x p lo hi, e = .slice x p lo hi) : LockOk scope env width o₁ o₂ e := by
  intro cells out st₁ st₂ r₁ r₂ h
  rcases ref with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> cases h

theorem exit_lock (e : Exp) (leaves : e = .brk ∨ e = .cont) : LockOk scope env width o₁ o₂ e := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨-, rfl⟩ := check_exit leaves h
  rcases leaves with rfl | rfl <;> cases ev₁ <;> cases ev₂ <;> exact ⟨rel.tick, fun _ => trivial⟩

theorem ret_lock (a : Atom) : LockOk scope env width o₁ o₂ (.ret a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨l, hl, ok, rfl⟩ := check_ret h
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine ⟨rel.tick, fun _ pub => ?_⟩
  have : l = false := by cases l <;> simp_all
  subst this
  rw [rel.atom_eq hl, hv₂, Option.some.injEq] at hv₁
  exact hv₁.symm

/-! ## Terms that run a part first -/

/-- A run of a term that runs a part first and goes on only when the part finishes normally either
goes on from the part's normal end or ends with the part's early signal. -/
theorem eval_then {x : Option Outcome} {k : Val → State → Option Outcome} {r : Outcome}
    (ev : (match x with
      | some ⟨.normal v, st'⟩ => k v st'
      | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
      | none => none) = some r) :
    ∃ r', x = some r' ∧
      ((∃ v, r'.signal = .normal v ∧ k v r'.state = some r) ∨ (r'.signal.early = true ∧ r = r')) := by
  split at ev
  · exact ⟨_, rfl, .inl ⟨_, rfl, ev⟩⟩
  · rename_i signal st' ne
    cases ev
    refine ⟨_, rfl, .inr ⟨?_, rfl⟩⟩
    cases signal <;> simp_all [Signal.early]
  · cases ev

/-- Two runs that end at once stay related when each is confined under a secret program counter,
and their signals need not agree when the outcome allows an early exit. -/
theorem lock_keeps {cells : List Cell} {out : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome}
    (rel : Rel scope.labels cells st₁ st₂) (k₁ : Holds cells r₁.state ∧ Keeps cells st₁ r₁.state)
    (k₂ : Holds cells r₂.state ∧ Keeps cells st₂ r₂.state) (exit : out.exit = true) :
    Lock scope cells out r₁ r₂ :=
  ⟨rel.keeps k₁.2 k₂.2 k₁.1 k₂.1, fun e => by simp_all⟩

/-- **Two runs of a part and then the rest lock**: when the parts lock and the rests lock after
two normal ends, the wholes lock. A part that ends early in one run only may leave early under a
secret program counter, so the rest of the other run is confined, which `one₁` and `one₂` say. -/
theorem lock_then {cells : List Cell} {a out : Out} {x₁ x₂ r₁ r₂ : Outcome}
    {k₁ k₂ : Val → State → Option Outcome} (first : Lock scope cells a x₁ x₂)
    (exit : out.exit = false → a.exit = false)
    (both : ∀ v₁ v₂, x₁.signal = .normal v₁ → x₂.signal = .normal v₂ → k₁ v₁ x₁.state = some r₁ →
      k₂ v₂ x₂.state = some r₂ → Lock scope cells out r₁ r₂)
    (one₁ : a.exit = true → ∀ v, x₁.signal = .normal v → k₁ v x₁.state = some r₁ →
      Holds cells r₁.state ∧ Keeps cells x₁.state r₁.state)
    (one₂ : a.exit = true → ∀ v, x₂.signal = .normal v → k₂ v x₂.state = some r₂ →
      Holds cells r₂.state ∧ Keeps cells x₂.state r₂.state)
    (ev₁ : (∃ v, x₁.signal = .normal v ∧ k₁ v x₁.state = some r₁) ∨
      (x₁.signal.early = true ∧ r₁ = x₁))
    (ev₂ : (∃ v, x₂.signal = .normal v ∧ k₂ v x₂.state = some r₂) ∨
      (x₂.signal.early = true ∧ r₂ = x₂)) : Lock scope cells out r₁ r₂ := by
  -- a part that ends early in one run only may leave early under a secret program counter
  have split : x₁.signal.early ≠ x₂.signal.early → a.exit = true := fun ne => by
    cases ae : a.exit
    · exact absurd (first.agree ae).early ne
    · rfl
  rcases ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, rfl⟩ <;> rcases ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, rfl⟩
  · exact both v₁ v₂ s₁ s₂ k₁ k₂
  · have ae := split (by rw [s₁, e₂]; simp [Signal.early])
    exact ⟨first.rel.keep₁ (one₁ ae v₁ s₁ k₁).2 (one₁ ae v₁ s₁ k₁).1, fun e => by simp_all⟩
  · have ae := split (by rw [s₂, e₁]; simp [Signal.early])
    exact ⟨first.rel.keep₂ (one₂ ae v₂ s₂ k₂).2 (one₂ ae v₂ s₂ k₂).1, fun e => by simp_all⟩
  · exact ⟨first.rel, fun e => (first.agree (exit e)).of_early e₁⟩

theorem seq_lock (envOk : EnvLabelled scope.labels env) {first second : Exp}
    (okFirst : LockOk scope env width o₁ o₂ first) (okSecond : LockOk scope env width o₁ o₂ second) :
    LockOk scope env width o₁ o₂ (.seq first second) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨a, b, ha, hb, rfl⟩ := check_seq h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have first := okFirst _ _ _ _ _ _ ha rel.tick hx₁ hx₂
  -- after a part that may leave early under a secret program counter, the rest is confined
  have conf : a.exit = true → ∀ {o : Oracle} {x r : Outcome}, Holds cells x.state →
      second.eval ⟨width, env o, o⟩ x.state = some r →
      Holds cells r.state ∧ Keeps cells x.state r.state := fun ae _ _ _ h ev => by
    have ran := run envOk (by simpa [ae] using hb) h ev
    exact ⟨ran.holds, ran.keeps rfl⟩
  refine lock_then first (fun e => by simp_all [Out.at]) (fun v₁ v₂ _ _ k₁ k₂ => ?_)
    (fun ae _ _ k => conf ae first.rel.holds₁ k) (fun ae _ _ k => conf ae first.rel.holds₂ k) ev₁ ev₂
  cases ae : a.exit
  · exact (okSecond _ _ _ _ _ _ (by simpa [ae] using hb) first.rel k₁ k₂).mono
      (by simp_all [Out.at]) (by simp_all [Out.at])
  · exact lock_keeps first.rel (conf ae first.rel.holds₁ k₁) (conf ae first.rel.holds₂ k₂)
      (by simp [Out.at])

/-- What an assignment does once its right-hand side has finished with the value `v`: it writes
`v` at the place `p`. -/
abbrev assignRest (width : Width) (p : Place) (v : Val) (st : State) : Option Outcome :=
  match p.resolve width st with
  | some path => (st.set path v).map fun st'' => Outcome.value .unit st''
  | none => none

theorem assign_lock (envOk : EnvLabelled scope.labels env) {p : Place} {rhs : Exp}
    (okRhs : LockOk scope env width o₁ o₂ rhs) : LockOk scope env width o₁ o₂ (.assign p rhs) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨o, l, ho, hl, fits, rfl⟩ := check_assign h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have first := okRhs _ _ _ _ _ _ ho rel.tick hx₁ hx₂
  have free₁ := (run envOk ho rel.holds₁.tick hx₁).free
  have free₂ := (run envOk ho rel.holds₂.tick hx₂).free
  -- each run writes into the cell of label `l.root` that the place resolves to
  have write : ∀ {x r : Outcome} {v : Val}, Holds cells x.state → x.signal.free = true →
      x.signal = .normal v → assignRest width p v x.state = some r →
      ∃ path, p.resolve width x.state = some path ∧ x.state.set path v = some r.state ∧
        r.signal = .normal .unit ∧ refFree v = true ∧ Holds cells r.state ∧
        (l.root = true → Keeps cells x.state r.state) := by
    intro x r v h free sig ev
    unfold assignRest at ev
    split at ev <;> try cases ev
    rename_i path hp
    obtain ⟨st', hs, rfl⟩ := Option.map_eq_some_iff.mp ev
    have fv : refFree v = true := by simpa [sig, Signal.free] using free
    have w := h.setDeep (h.resolve hl hp) fv hs
    exact ⟨path, hp, hs, rfl, fv, w.1, w.2.2⟩
  -- an assignment after an early exit under a secret program counter writes a secret cell
  have secret : o.exit = true → l.root = true := fun e =>
    fits (by simp [(check_bounded scope rhs _ _ _ ho).exitValue e])
  refine lock_then (k₁ := assignRest width p) (k₂ := assignRest width p) first
    (fun e => by simp_all [Out.at]) (fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_) (fun ae v s k => ?_)
    (fun ae v s k => ?_) ev₁ ev₂
  · obtain ⟨path₁, hp₁, set₁, sig₁, fv, h₁, keep₁⟩ := write first.rel.holds₁ free₁ s₁ k₁
    obtain ⟨path₂, hp₂, set₂, sig₂, -, h₂, keep₂⟩ := write first.rel.holds₂ free₂ s₂ k₂
    refine ⟨?_, fun _ => by rw [sig₁, sig₂]; exact fun _ => rfl⟩
    cases root : l.root
    · -- a public place: both runs write the same value at the same path
      have pub : o.value = false ∧ l.index = false := by
        cases hv : o.value <;> cases hi : l.index <;> simp_all
      have ox : o.exit = false := by
        cases hx : o.exit
        · rfl
        · simp [(check_bounded scope rhs _ _ _ ho).exitValue hx] at pub
      have same : v₁ = v₂ := by have := first.agree ox; rw [s₁, s₂] at this; exact this pub.1
      subst same
      rw [first.rel.resolve_eq hl root pub.2, hp₂, Option.some.injEq] at hp₁
      subst hp₁
      exact first.rel.set_same (root ▸ (first.rel.holds₂.resolve hl hp₂).1) h₁ h₂ set₁ set₂
    · exact first.rel.keeps (keep₁ root) (keep₂ root) h₁ h₂
  · obtain ⟨-, -, -, -, -, h₁, keep₁⟩ := write first.rel.holds₁ free₁ s k
    exact ⟨h₁, keep₁ (secret ae)⟩
  · obtain ⟨-, -, -, -, -, h₂, keep₂⟩ := write first.rel.holds₂ free₂ s k
    exact ⟨h₂, keep₂ (secret ae)⟩

/-- The signal of a slice from what it reads: the path of its place, its bounds, and the value at
the path. This is data. -/
def sliceSignal (path : Option Path) (lo hi : Option Nat) (get : Path → Option Val) : Option Signal :=
  match path, lo, hi with
  | some path, some l, some h =>
    match get path with
    | some (.agg elems) => if l ≤ h ∧ h ≤ elems.length then some (.normal (.slice path l (h - l)))
      else none
    | some (.slice array start len) =>
      if l ≤ h ∧ h ≤ len then some (.normal (.slice array (start + l) (h - l))) else none
    | _ => none
  | _, _, _ => none

/-- The signal of a slice is `sliceSignal` of what it reads. -/
theorem slice_signal (ctx : Ctx) (st : State) (x : Bool) (p : Place) (lo hi : Atom) :
    ((Exp.slice x p lo hi).eval ctx st).map (·.signal) =
      sliceSignal (p.resolve ctx.width st) (lo.evalScalar ctx.width st.cells .usize)
        (hi.evalScalar ctx.width st.cells .usize) st.get := by
  simp only [Exp.eval, sliceSignal]
  rcases p.resolve ctx.width st with _ | path <;>
    rcases lo.evalScalar ctx.width st.cells .usize with _ | l <;>
    rcases hi.evalScalar ctx.width st.cells .usize with _ | h <;> dsimp only <;> try rfl
  rcases st.get path with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [apply_ite (Option.map (fun o : Outcome => o.signal)), Option.map_some,
      Option.map_none, Outcome.value]

theorem sliceSignal_congr {path : Path} {lo hi : Option Nat} {g₁ g₂ : Path → Option Val}
    (same : g₁ path = g₂ path) : sliceSignal (some path) lo hi g₁ = sliceSignal (some path) lo hi g₂ := by
  cases lo <;> cases hi <;> simp only [sliceSignal, same]

/-- Two related stores give a reference or slice that both runs see, of public label or fixed, that
a `let` binds the same value. -/
theorem Rel.refBound_eq_view {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {bound : Exp} {cell : Cell} {direct : Option Nat} {e₁ e₂ : Env}
    (rel : Rel labels cells st₁ st₂) (h : refBound cells bound = some (.ok (cell, direct)))
    (pub : cell.seen = true) (view : ∀ x p lo hi, bound = .slice x p lo hi → fixedArray cells p = false) :
    (bound.eval ⟨width, e₁, o₁⟩ st₁).map (·.signal) = (bound.eval ⟨width, e₂, o₂⟩ st₂).map (·.signal) := by
  cases bound
  case borrow x p =>
    obtain ⟨l, hl, h⟩ := ok_of_bind (Option.some.inj h)
    split at h <;> cases h
    rename_i fits
    have root : l.root = false := by simpa [Cell.seen] using pub
    simp only [Exp.eval, Option.map_map, rel.resolve_eq hl root (by simpa [root] using fits)]
    rfl
  case slice x p lo hi =>
    obtain ⟨l, hl, h⟩ := ok_of_bind (Option.some.inj h)
    obtain ⟨llo, hlo, h⟩ := ok_of_bind h
    obtain ⟨lhi, hhi, h⟩ := ok_of_bind h
    dsimp only at h
    split at h
    · cases h
    rename_i bounds
    split at h
    · cases h
    rename_i fits
    cases h
    have arr := view x p lo hi rfl
    -- the place resolves alike and holds the same there, and the bounds are public: a public
    -- place, or a fixed slice variable
    have alike : (p.resolve width st₁ = p.resolve width st₂ ∧
        ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path) ∧
        llo = false ∧ lhi = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at bounds
      cases root : l.root
      · simp only [root, Bool.not_false, Bool.and_true, Bool.not_eq_true] at fits
        exact ⟨rel.view_eq hl root fits, bounds.1, bounds.2⟩
      · have fixed : fixedSlice cells p = true := by
          simpa [Cell.seen, root, arr] using pub
        obtain ⟨elo, ehi⟩ := bounds
        obtain ⟨idx, c, rfl, hc, ref, fx⟩ := fixedSlice_var fixed
        obtain ⟨lt₁, lt₂, same⟩ := rel.var_eq hc (by simp [Cell.seen, ref, fx])
        refine ⟨⟨by simp [Place.resolve, lt₁, lt₂, rel.length], fun path hp => ?_⟩, elo, ehi⟩
        simp only [Place.resolve, lt₁, ite_true, Option.some.injEq] at hp
        subst hp; rw [same, rel.length]
    obtain ⟨view, elo, ehi⟩ := alike
    rw [slice_signal, slice_signal]
    dsimp only
    rw [view.1, rel.atom_scalar (elo ▸ hlo), rel.atom_scalar (ehi ▸ hhi)]
    cases hr : p.resolve width st₂ with
    | none => rfl
    | some path => exact sliceSignal_congr (view.2 path (by rw [view.1]; exact hr))
  case atom a =>
    cases a
    case lit | unit => simp only [refBound, reduceCtorEq] at h
    rename_i idx
    simp only [refBound] at h
    split at h <;> try cases h
    rename_i c hc
    split at h <;> cases h
    simp only [Exp.eval, Atom.eval, Option.map_map, rel.same idx _ hc pub]
    rfl
  case read p =>
    cases p
    case field | index | deref => simp only [refBound, reduceCtorEq] at h
    rename_i idx
    simp only [refBound] at h
    split at h <;> try cases h
    rename_i c hc
    split at h <;> cases h
    obtain ⟨lt₁, lt₂, same⟩ := rel.var_eq hc pub
    simp only [Exp.eval, Place.resolve, lt₁, lt₂, ite_true, Option.map_map, same]
    rfl
  all_goals simp only [refBound, reduceCtorEq] at h

/-- Two related stores give a reference or slice that both runs see, of public label or fixed, that
a `let` binds the same value, when both give one. A slice of a fixed array is cut at public bounds
from the array's own cell, whatever the array holds. -/
theorem Rel.refBound_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {bound : Exp} {cell : Cell} {direct : Option Nat} {e₁ e₂ : Env} {x₁ x₂ : Outcome}
    (rel : Rel labels cells st₁ st₂) (h : refBound cells bound = some (.ok (cell, direct)))
    (pub : cell.seen = true) (ev₁ : bound.eval ⟨width, e₁, o₁⟩ st₁ = some x₁)
    (ev₂ : bound.eval ⟨width, e₂, o₂⟩ st₂ = some x₂) : x₁.signal = x₂.signal := by
  by_cases arr : ∃ x p lo hi, bound = .slice x p lo hi ∧ fixedArray cells p = true
  · obtain ⟨x, p, lo, hi, rfl, arr⟩ := arr
    obtain ⟨l, hl, h⟩ := ok_of_bind (Option.some.inj h)
    obtain ⟨llo, hlo, h⟩ := ok_of_bind h
    obtain ⟨lhi, hhi, h⟩ := ok_of_bind h
    dsimp only at h
    split at h
    · cases h
    rename_i bounds
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at bounds
    obtain ⟨elo, ehi⟩ := bounds
    obtain ⟨idx, c, rfl, hc, ref, -⟩ := fixedArray_var arr
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have l₁ := rel.holds₁.length
    have l₂ := rel.holds₂.length
    have free : ∀ {st : State} {v : Val}, Holds cells st → st.cells[idx]? = some v →
        refFree v = true := fun h hv => (h.cell idx c _ hc hv).1 ref
    have lt₁ : idx < st₁.cells.length := by omega
    have lt₂ : idx < st₂.cells.length := by omega
    simp only [Exp.eval, Place.resolve, lt₁, lt₂, ite_true] at ev₁ ev₂
    rw [rel.atom_scalar (elo ▸ hlo), rel.atom_scalar (ehi ▸ hhi)] at ev₁
    rcases ea : lo.evalScalar width st₂.cells .usize with _ | a <;> rw [ea] at ev₁ ev₂
    · cases ev₂
    rcases eb : hi.evalScalar width st₂.cells .usize with _ | b <;> rw [eb] at ev₁ ev₂
    · cases ev₂
    simp only at ev₁ ev₂
    rw [get_var lt₁] at ev₁
    rw [get_var lt₂] at ev₂
    rcases g₁ : st₁.cells[idx]? with _ | v₁ <;> rw [g₁] at ev₁
    · cases ev₁
    rcases g₂ : st₂.cells[idx]? with _ | v₂ <;> rw [g₂] at ev₂
    · cases ev₂
    have f₁ := free rel.holds₁ g₁
    have f₂ := free rel.holds₂ g₂
    cases v₁ <;> simp [pointsBelow] at ev₁ f₁
    cases v₂ <;> simp [pointsBelow] at ev₂ f₂
    obtain ⟨-, rfl⟩ := ev₁
    obtain ⟨-, rfl⟩ := ev₂
    simp [Outcome.value, l₁, l₂]
  · have := rel.refBound_eq_view (width := width) (o₁ := o₁) (o₂ := o₂) (e₁ := e₁) (e₂ := e₂) h pub
      fun x p lo hi e => by
        cases a : fixedArray cells p
        · rfl
        · exact absurd ⟨x, p, lo, hi, e, a⟩ arr
    rw [ev₁, ev₂] at this
    simpa using this

theorem letIn_lock (envOk : EnvLabelled scope.labels env) {ty : Ty} {bound body : Exp}
    (okBound : LockOk scope env width o₁ o₂ bound) (okBody : LockOk scope env width o₁ o₂ body) :
    LockOk scope env width o₁ o₂ (.letIn ty bound body) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  rcases check_letIn h with ⟨cell, direct, hl, hb⟩ | ⟨-, b, secret, fx, o, hb, raised, ho, rfl⟩
  · -- a reference or slice, the same in both runs when it points into a public cell or is fixed
    obtain ⟨w₁, rfl, top₁, slice₁⟩ := refBound_run hl rel.holds₁.tick hx₁
    obtain ⟨w₂, rfl, top₂, slice₂⟩ := refBound_run hl rel.holds₂.tick hx₂
    have same : cell.seen = true → w₁ = w₂ := fun pub => by
      have := rel.tick.refBound_eq hl pub hx₁ hx₂
      simpa [Outcome.value] using this
    rcases ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, -⟩
    · rcases ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, -⟩
      · cases s₁; cases s₂
        obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
        obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
        exact (okBody _ _ _ _ _ _ hb (rel.tick.tick.push top₁ top₂ slice₁.tick slice₂.tick same)
          ey₁ ey₂).pop
      · simp [Outcome.value, Signal.early] at e₂
    · simp [Outcome.value, Signal.early] at e₁
  · -- any other value, which holds no reference
    have first := okBound _ _ _ _ _ _ hb rel.tick hx₁ hx₂
    have free₁ := (run envOk hb rel.holds₁.tick hx₁).free
    have free₂ := (run envOk hb rel.holds₂.tick hx₂).free
    have conf : b.exit = true → ∀ {o' : Oracle} {x : Outcome} {v : Val} {r : Outcome},
        Holds cells x.state → x.signal.free = true → x.signal = .normal v →
        (body.eval ⟨width, env o', o'⟩ (x.state.push v)).map Outcome.pop = some r →
        Holds cells r.state ∧ Keeps cells x.state r.state := fun be _ _ v _ h free sig k => by
      obtain ⟨r', ev, rfl⟩ := Option.map_eq_some_iff.mp k
      have ran := (run envOk (by simpa [be] using ho)
        (h.push (c := ⟨secret, false, fx⟩) ⟨fun _ => by simpa [sig, Signal.free] using free, nofun⟩
          (.free (by simpa [sig, Signal.free] using free))) ev).pop
      exact ⟨ran.holds, ran.keeps rfl⟩
    refine lock_then (k₁ := fun v st => (body.eval ⟨width, env o₁, o₁⟩ (st.push v)).map Outcome.pop)
      (k₂ := fun v st => (body.eval ⟨width, env o₂, o₂⟩ (st.push v)).map Outcome.pop) first
      (fun e => by simp_all [Out.at]) (fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_)
      (fun be _ s k => conf be first.rel.holds₁ free₁ s k)
      (fun be _ s k => conf be first.rel.holds₂ free₂ s k) ev₁ ev₂
    cases be : b.exit
    · obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
      have same : secret = false → v₁ = v₂ := fun pub => by
        have := first.agree be; rw [s₁, s₂] at this
        exact this (by cases hv : b.value <;> simp_all)
      have top : ∀ {x : Outcome} {v : Val}, x.signal.free = true → x.signal = .normal v →
          CellOk (⟨secret, false, fx⟩ :: cells) 0 ⟨secret, false, fx⟩ v := fun free sig =>
        ⟨fun _ => by simpa [sig, Signal.free] using free, nofun⟩
      have slice : ∀ {x : Outcome} {v : Val}, x.signal.free = true → x.signal = .normal v →
          SliceOk cells x.state v := fun free sig => .free (by simpa [sig, Signal.free] using free)
      exact (okBody _ _ _ _ _ _ (by simpa [be] using ho)
        (first.rel.push (top free₁ s₁) (top free₂ s₂) (slice free₁ s₁) (slice free₂ s₂)
          fun pub => same (by simpa [Cell.seen] using pub)) ey₁ ey₂).pop.mono
        (by simp_all [Out.at]) (by simp_all [Out.at])
    · exact lock_keeps first.rel (conf be first.rel.holds₁ free₁ s₁ k₁)
        (conf be first.rel.holds₂ free₂ s₂ k₂) (by simp [Out.at])

/-! ## Terms that branch -/

/-- **Two runs of a term on a secret lock**: a term that the check also accepts under a secret
program counter, with the same early exits, is confined in both runs. -/
theorem lock_raised (envOk : EnvLabelled scope.labels env) {cells : List Cell} {e : Exp}
    {out out' : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome} (rel : Rel scope.labels cells st₁ st₂)
    (h : check scope cells true e = .ok out') (exit : out'.exit = out.exit)
    (ev₁ : e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁) (ev₂ : e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂)
    (value : out.value = false → ∀ v₁ v₂, r₁.signal = .normal v₁ → r₂.signal = .normal v₂ →
      v₁ = v₂) : Lock scope cells out r₁ r₂ :=
  lock_secret rel ((run envOk h rel.holds₁ ev₁).sub (fun _ => Keeps.refl _ _) id fun _ x => exit ▸ x)
    ((run envOk h rel.holds₂ ev₂).sub (fun _ => Keeps.refl _ _) id fun _ x => exit ▸ x) value

theorem ite_lock (envOk : EnvLabelled scope.labels env) {c : Atom} {t f : Exp}
    (okThen : LockOk scope env width o₁ o₂ t) (okElse : LockOk scope env width o₁ o₂ f) :
    LockOk scope env width o₁ o₂ (.ite c t f) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨lc, ot, of, hc, ht, hf, hout⟩ := check_ite h
  cases lc
  · -- a public condition: both runs take the same branch
    simp only [Exp.eval] at ev₁ ev₂
    rw [rel.atom_scalar hc] at ev₁
    subst hout
    split at ev₂
    · rename_i hv
      simp only [hv] at ev₁
      exact (okThen _ _ _ _ _ _ (by simpa using ht) rel.tick ev₁ ev₂).mono
        (by simp_all [Out.at]) (by simp_all [Out.at])
    · rename_i hv
      simp only [hv] at ev₁
      exact (okElse _ _ _ _ _ _ (by simpa using hf) rel.tick ev₁ ev₂).mono
        (by simp_all [Out.at]) (by simp_all [Out.at])
    · cases ev₂
  · exact lock_raised envOk rel (by simp_all [check] <;> rfl) rfl ev₁ ev₂ (by simp [hout, Out.at])

theorem switch_lock (envOk : EnvLabelled scope.labels env) {a : Atom} {cases : List Nat}
    {arms : ExpList} {dflt : Exp} (okArms : ArmsLockOk scope env width o₁ o₂ arms)
    (okDflt : LockOk scope env width o₁ o₂ dflt) :
    LockOk scope env width o₁ o₂ (.switch a cases arms dflt) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨la, oa, od, ha, harms, hd, hout⟩ := check_switch h
  cases la
  · -- a public scrutinee: both runs take the same arm
    simp only [Exp.eval] at ev₁ ev₂
    rw [rel.atom_nat ha] at ev₁
    subst hout
    split at ev₂ <;> try cases ev₂
    rename_i n hn
    simp only [hn] at ev₁
    split at ev₂
    · rename_i k hk
      simp only [hk] at ev₁
      exact (okArms _ _ _ _ _ _ _ (by simpa using harms) rel.tick ev₁ ev₂).mono
        (by simp_all [Out.at]) (by simp_all [Out.at])
    · rename_i hk
      simp only [hk] at ev₁
      exact (okDflt _ _ _ _ _ _ (by simpa using hd) rel.tick ev₁ ev₂).mono
        (by simp_all [Out.at]) (by simp_all [Out.at])
  · exact lock_raised envOk rel (by simp_all [check] <;> rfl) rfl ev₁ ev₂ (by simp [hout, Out.at])

theorem matchEnum_lock (envOk : EnvLabelled scope.labels env) {p : Place} {arms : ExpList}
    (okArms : ArmsLockOk scope env width o₁ o₂ arms) :
    LockOk scope env width o₁ o₂ (.matchEnum p arms) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨l, o, hl, ho, hout⟩ := check_matchEnum h
  cases inner : (l.root || l.index)
  · -- a public place: both runs match the same constructor and payload
    simp only [Bool.or_eq_false_iff] at inner
    simp only [Exp.eval] at ev₁ ev₂
    have hr := rel.resolve_eq (width := width) hl inner.1 inner.2
    rw [hr] at ev₁
    subst hout
    split at ev₂ <;> try cases ev₂
    rename_i path hp
    simp only [hp] at ev₁
    rw [rel.lies hl inner.1 (hr ▸ hp)] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i tag payload got
    simp only [got] at ev₁
    obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    have free : refFree payload = true := by
      simpa [pointsBelow] using rel.holds₂.get_free (inner.1 ▸ (rel.holds₂.resolve hl hp).1) got
    have top : CellOk (⟨false, false, false⟩ :: cells) 0 ⟨false, false, false⟩ payload :=
      ⟨fun _ => free, nofun⟩
    exact (okArms _ _ _ _ _ _ _ (by simpa [inner] using ho)
      (rel.tick.push top top (.free free) (.free free) fun _ => rfl) ey₁ ey₂).pop.mono (by simp_all [Out.at]) (by simp_all [Out.at])
  · exact lock_raised envOk rel (by simp_all [check] <;> rfl) rfl ev₁ ev₂
      (by simp [hout, inner, Out.at])

theorem cons_lock {e : Exp} {es : ExpList} (okArm : LockOk scope env width o₁ o₂ e)
    (okRest : ArmsLockOk scope env width o₁ o₂ es) : ArmsLockOk scope env width o₁ o₂ (.cons e es) := by
  intro cells out k st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨o, os, ho, hos, rfl⟩ := checkArms_cons h
  cases k with
  | zero => exact (okArm _ _ _ _ _ _ ho rel ev₁ ev₂).mono (by simp_all) (by simp_all)
  | succ k => exact (okRest _ _ _ _ _ _ _ hos rel ev₁ ev₂).mono (by simp_all) (by simp_all)

/-! ## Loops -/

/-- Whether a loop goes on after an iteration that ends with a signal: after a normal end or
`continue`. -/
def _root_.Millipede.Core.Signal.goesOn : Signal → Bool
  | .normal _ | .cont => true
  | .brk | .ret _ => false

/-- The signal a loop leaves with after an iteration that stops it with a signal. -/
def _root_.Millipede.Core.Signal.leave : Signal → Signal
  | .brk => .normal .unit
  | s => s

/-- An iteration of a loop either goes on to the rest of the iterations or stops the loop. -/
theorem iterate_succ {body : Nat → State → Option Outcome} {count counter : Nat} {st : State}
    {r : Outcome} (ev : Exp.iterate body (count + 1) counter st = some r) :
    ∃ y, body counter st = some y ∧
      (y.signal.goesOn = true ∧ Exp.iterate body count (counter + 1) y.state = some r ∨
        y.signal.goesOn = false ∧ r = ⟨y.signal.leave, y.state⟩) := by
  simp only [Exp.iterate] at ev
  split at ev
  case' h_1 | h_2 => exact ⟨_, ‹_›, .inl ⟨rfl, ev⟩⟩
  case' h_3 | h_4 => cases ev; exact ⟨_, ‹_›, .inr ⟨rfl, rfl⟩⟩
  cases ev

/-- A loop finishes normally only with `()`. -/
theorem iterate_unit {body : Nat → State → Option Outcome} :
    ∀ {count counter : Nat} {st : State} {r : Outcome} {v : Val},
      Exp.iterate body count counter st = some r → r.signal = .normal v → v = .unit
  | 0, _, _, _, _, ev, sig => by cases ev; cases sig; rfl
  | _ + 1, _, _, _, _, ev, sig => by
    obtain ⟨y, -, ⟨-, it⟩ | ⟨stop, rfl⟩⟩ := iterate_succ ev
    · exact iterate_unit it sig
    · revert stop sig; cases y.signal <;> simp [Signal.goesOn, Signal.leave, eq_comm]

theorem loop_unit {ctx : Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {st : State}
    {r : Outcome} {v : Val} (ev : (Exp.loop ty lo hi limit body).eval ctx st = some r)
    (sig : r.signal = .normal v) : v = .unit := by
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact iterate_unit ev sig
  · cases ev

theorem Agree.goesOn {scope : Scope} {v : Bool} {s₁ s₂ : Signal} (h : Agree scope v s₁ s₂) :
    s₁.goesOn = s₂.goesOn := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn]

theorem Agree.leave {scope : Scope} {s₁ s₂ : Signal} (h : Agree scope true s₁ s₂)
    (stop : s₁.goesOn = false) : Agree scope false s₁.leave s₂.leave := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn, Signal.leave]

/-- **Two runs of the same iterations lock**: iterations of two loop bodies that lock, from
related stores, lock. An iteration that stops one loop only may leave early under a secret
program counter, which `x` says, and then the other loop's remaining iterations are confined. -/
theorem iterate_lock {cells : List Cell} {x : Bool} {oc : Out} {B₁ B₂ : Nat → State → Option Outcome}
    (step : ∀ i s₁ s₂ r₁ r₂, Rel scope.labels cells s₁ s₂ → B₁ i s₁ = some r₁ → B₂ i s₂ = some r₂ →
      Rel scope.labels cells r₁.state r₂.state ∧ (x = false → Agree scope true r₁.signal r₂.signal))
    (conf₁ : x = true → ∀ i s r, Holds cells s → B₁ i s = some r → Ran cells true oc s r)
    (conf₂ : x = true → ∀ i s r, Holds cells s → B₂ i s = some r → Ran cells true oc s r) :
    ∀ (count counter : Nat) (s₁ s₂ : State) (r₁ r₂ : Outcome), Rel scope.labels cells s₁ s₂ →
      Exp.iterate B₁ count counter s₁ = some r₁ → Exp.iterate B₂ count counter s₂ = some r₂ →
      Lock scope cells (.at false false x) r₁ r₂
  | 0, _, _, _, _, _, rel, ev₁, ev₂ => by cases ev₁; cases ev₂; exact ⟨rel, fun _ _ => rfl⟩
  | count + 1, counter, s₁, s₂, r₁, r₂, rel, ev₁, ev₂ => by
    obtain ⟨y₁, hy₁, e₁⟩ := iterate_succ ev₁
    obtain ⟨y₂, hy₂, e₂⟩ := iterate_succ ev₂
    obtain ⟨rel', ag⟩ := step _ _ _ _ _ rel hy₁ hy₂
    have rest : x = true → ∀ {B : Nat → State → Option Outcome} {y r : Outcome},
        (x = true → ∀ i s r, Holds cells s → B i s = some r → Ran cells true oc s r) →
        Holds cells y.state → Exp.iterate B count (counter + 1) y.state = some r →
        Holds cells r.state ∧ Keeps cells y.state r.state := fun xe _ _ _ conf h ev => by
      have ran := iterate_ran (conf xe) _ _ _ _ h ev
      exact ⟨ran.holds, ran.keeps rfl⟩
    rcases e₁ with ⟨g₁, it₁⟩ | ⟨g₁, rfl⟩ <;> rcases e₂ with ⟨g₂, it₂⟩ | ⟨g₂, rfl⟩
    · exact iterate_lock step conf₁ conf₂ count (counter + 1) _ _ _ _ rel' it₁ it₂
    all_goals cases xe : x
    all_goals try (have := (ag xe).goesOn; simp_all; done)
    · exact lock_keeps rel' (rest xe conf₁ rel'.holds₁ it₁) ⟨rel'.holds₂, Keeps.refl _ _⟩
        (by simp [Out.at])
    · exact lock_keeps rel' ⟨rel'.holds₁, Keeps.refl _ _⟩ (rest xe conf₂ rel'.holds₂ it₂)
        (by simp [Out.at])
    · exact ⟨rel', fun _ => ((ag xe).leave g₁).mono fun _ => rfl⟩
    · exact ⟨rel', fun e => by simp [Out.at] at e⟩

/-- How a loop runs its body, given the counter's value and the state. -/
abbrev loopBody (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) : Option Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

theorem loop_lock (envOk : EnvLabelled scope.labels env) {ty : Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (okBody : LockOk scope env width o₁ o₂ body) :
    LockOk scope env width o₁ o₂ (.loop ty lo hi limit body) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  obtain ⟨ll, lh, o, hll, hlh, ho, alt⟩ := check_loop h
  cases inner : (ll || lh)
  · -- public bounds: both runs make the same iterations
    simp only [Bool.or_eq_false_iff] at inner
    obtain ⟨rfl, rfl⟩ := inner
    simp only [Exp.eval] at ev₁ ev₂
    rw [rel.atom_scalar hll, rel.atom_scalar hlh] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i l u hl hu
    simp only [hl, hu] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i fits
    simp only [fits, ite_true] at ev₁
    -- one iteration, with the counter in one more public cell, locks
    have step : ∀ i s₁ s₂ r₁ r₂, Rel scope.labels cells s₁ s₂ →
        loopBody ⟨width, env o₁, o₁⟩ ty body i s₁ = some r₁ →
        loopBody ⟨width, env o₂, o₂⟩ ty body i s₂ = some r₂ → Lock scope cells o r₁ r₂ := by
      intro i s₁ s₂ r₁ r₂ rel k₁ k₂
      obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
      have top : CellOk (⟨false, false, false⟩ :: cells) 0 ⟨false, false, false⟩ (.scalar ty i) :=
        ⟨fun _ => rfl, nofun⟩
      exact (okBody _ _ _ _ _ _ (by simpa using ho)
        (rel.push top top (.free rfl) (.free rfl) fun _ => rfl) ey₁ ey₂).pop
    rcases alt with ⟨rfl, quiet⟩ | ⟨-, o', ho', rfl⟩
    · exact iterate_lock (oc := o)
        (fun i s₁ s₂ r₁ r₂ rel k₁ k₂ => ⟨(step i s₁ s₂ r₁ r₂ rel k₁ k₂).rel,
          fun e => ((step i s₁ s₂ r₁ r₂ rel k₁ k₂).agree e).mono nofun⟩)
        (fun e => by simp [quiet rfl] at e) (fun e => by simp [quiet rfl] at e) _ _ _ _ _ _
        rel.tick ev₁ ev₂
    · -- after an iteration that leaves early in one run only, the other run's are confined
      have conf : ∀ {o'' : Oracle} i s r, Holds cells s →
          loopBody ⟨width, env o'', o''⟩ ty body i s = some r → Ran cells true o' s r := by
        intro _ i s r h k
        obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.mp k
        exact (run envOk ho' (h.push (c := ⟨true, false, false⟩) ⟨fun _ => rfl, nofun⟩ (.free rfl))
          ey).pop
      refine iterate_lock (oc := o') (fun i s₁ s₂ r₁ r₂ rel k₁ k₂ =>
        ⟨(step i s₁ s₂ r₁ r₂ rel k₁ k₂).rel, fun e => ?_⟩) (fun _ => conf) (fun _ => conf)
        _ _ _ _ _ _ rel.tick ev₁ ev₂
      obtain ⟨v₁, h₁⟩ := (conf i s₁ r₁ rel.holds₁ k₁).normal e
      obtain ⟨v₂, h₂⟩ := (conf i s₂ r₂ rel.holds₂ k₂).normal e
      rw [h₁, h₂]
      exact nofun
  · -- secret bounds: both runs are confined
    have ho' : check scope (⟨true, false, false⟩ :: cells) true body = .ok o := by
      simpa [inner] using ho
    rcases alt with ⟨rfl, -⟩ | ⟨off, -⟩
    · exact lock_raised envOk rel (out' := .at true false o.exit)
        (by simp [check, hll, hlh, ho', unbind] <;> rfl) rfl ev₁ ev₂
        fun _ v₁ v₂ h₁ h₂ => by rw [loop_unit ev₁ h₁, loop_unit ev₂ h₂]
    · simp [inner] at off

/-! ## Calls -/

/-- The labels of a call of `callee`, whose labels are `own`, with parameter types `tys` at the
instantiation `inst`: its parameters', its final values' as `finalLabels` gives them, its
result's, and which parameters are slices. -/
def callLabels (callee : Callee) (own : FnLabels) (tys : List Ty) (inst : Nat → Bool) : CallLabels :=
  ⟨own.params.map (·.at inst), finalLabels callee own tys inst, own.result.at inst, own.slices⟩

/-- Every extern call noninterferes for the labels the check gives it, when the extern's labels
name no label variable, give each parameter a label and say which parameters are slices. Each
final value has the label of its parameter joined with the result's. This is a `Prop`. -/
def ExternsNoninterfere (width : Width) (labels : Callee → Option FnLabels) : Prop :=
  ∀ (name : ExternName) (sig : Sig) (own : FnLabels) (inst : Nat → Bool),
    labels (calleeOf name) = some own → (own.params.all (·.fixed) && own.result.fixed) = true →
    own.params.length = sig.params.length → slicesFit own.slices sig.params = true →
    Noninterferes labels (callLabels (calleeOf name) own sig.params inst)
      (fun o => (⟨width, fun _ _ _ => none, o⟩ : Ctx).callExtern name sig)

/-- A callee the check accepts noninterferes for the labels of the call: a function by
`EnvLabelled`, and an extern by `ExternsNoninterfere`. -/
theorem callee_noninterferes (envOk : EnvLabelled scope.labels env)
    (ext : ExternsNoninterfere width scope.labels) {callee : Callee} {own : FnLabels} {sig : Sig}
    (inst : Nat → Bool) (hown : scope.labels callee = some own)
    (fixed : (∀ sym, callee = .fn sym → False) →
      (own.params.all (·.fixed) && own.result.fixed) = true)
    (len : own.params.length = sig.params.length) (slices : slicesFit own.slices sig.params = true) :
    Noninterferes scope.labels (callLabels callee own sig.params inst)
      (fun o => (⟨width, env o, o⟩ : Ctx).call callee sig) := by
  cases callee with
  | fn sym => exact envOk.noninterferes sym own hown inst
  | externC sym => exact ext (.cfn sym) sig own inst hown (fixed nofun) len slices
  | syscall n => exact ext (.syscall n) sig own inst hown (fixed nofun) len slices

/-- What a callee gives back holds no reference. -/
theorem call_free (envOk : EnvLabelled scope.labels env) {o : Oracle} {callee : Callee} {sig : Sig}
    {passed : List Val} {w : World} {res : CallResult} (free : ∀ v ∈ passed, refFree v = true)
    (hc : (⟨width, env o, o⟩ : Ctx).call callee sig passed w = some res) :
    ∀ f ∈ res.finals, refFree f = true := by
  cases callee with
  | fn sym => exact (envOk.refFree sym o passed w res free hc).2
  | externC _ | syscall _ => exact (callExtern_refFree (by simpa only [Ctx.call] using hc)).2

theorem PublicAgree.head {l : Bool} {ls : List Bool} {v₁ v₂ : Val} {vs₁ vs₂ : List Val}
    (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) (pub : l = false) : v₁ = v₂ := by
  simpa using h.2 0 (by simp [pub])

theorem PublicAgree.tail {l : Bool} {ls : List Bool} {v₁ v₂ : Val} {vs₁ vs₂ : List Val}
    (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) : PublicAgree ls vs₁ vs₂ :=
  ⟨by simpa using h.1, fun k hk => by simpa using h.2 (k + 1) (by simpa using hk)⟩

theorem passArgs_at {st : State} : ∀ {tys : List Ty} {vals passed : List Val},
    st.passArgs tys vals = some passed → vals.length = tys.length ∧ passed.length = tys.length ∧
      ∀ (i : Nat) (ty : Ty) (v : Val), tys[i]? = some ty → vals[i]? = some v →
        passed[i]? = st.passArg ty v
  | [], [], _, h => by simp [State.passArgs] at h; subst h; simp
  | ty :: tys, v :: vs, passed, h => by
    simp only [State.passArgs] at h
    split at h <;> cases h
    rename_i here later hh hl
    obtain ⟨l₁, l₂, rest⟩ := passArgs_at hl
    refine ⟨by simp [l₁], by simp [l₂], fun i t u ht hu => ?_⟩
    cases i with
    | zero => simp at ht hu; subst ht hu; simp [hh]
    | succ i => simpa using rest i t u (by simpa using ht) (by simpa using hu)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

theorem argLabels_length {cells : List Cell} : ∀ {tys : List Ty} {args : List Atom} {ls : List Bool},
    argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by simp only [argLabels] at h; cases h; rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h
    obtain ⟨l, -, h⟩ := ok_of_bind h
    obtain ⟨rest, hrest, h⟩ := ok_of_bind h
    cases h
    simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

theorem flowsAll_getElem : ∀ {ls ps : List Bool} {k : Nat} {p : Bool}, flowsAll ls ps = true →
    ps[k]? = some p → ∃ l, ls[k]? = some l ∧ (!l || p) = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: ls, p :: ps, k, q, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero => simp at hp; subst hp; exact ⟨l, rfl, h.1⟩
    | succ k => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

theorem flowsAll_length : ∀ {ls ps : List Bool}, flowsAll ls ps = true → ls.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [flowsAll, Bool.and_eq_true] at h
    simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

/-- Two related runs give an argument of public label the same value. -/
theorem Rel.arg_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {ty : Ty} {a : Atom} (rel : Rel labels cells st₁ st₂) (h : argLabel cells ty a = .ok false) :
    a.eval width st₁.cells = a.eval width st₂.cells := by
  by_cases byRef : ty.isByRef = true
  · cases a with
    | var idx =>
      obtain ⟨c, hc, -, pub, -⟩ := argLabel_var byRef h
      exact rel.same idx c hc (seen_of_public pub)
    | _ => simp [argLabel, byRef, refuse] at h
  · simp only [argLabel, byRef, Bool.false_eq_true, ite_false] at h
    exact rel.atom_eq h

/-- Two related runs pass the same value for a reference or slice into a public cell. -/
theorem Rel.passArg_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {ty : Ty} {v : Val} {path : Path} (rel : Rel labels cells st₁ st₂) (points : v.target = some path)
    (lies : LiesIn cells path false) : st₁.passArg ty v = st₂.passArg ty v := by
  cases v <;> simp only [Val.target, Option.some.injEq, reduceCtorEq] at points <;> subst points <;>
    cases hb : ty.isByRef <;> simp [State.passArg, hb, rel.get_same lies]

/-- **Public arguments are passed alike**: two related runs pass the same value for each
parameter whose label is public, since each argument's label flows to its parameter's. -/
theorem Rel.passed_agree {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {tys : List Ty} {args : List Atom} {vals₁ vals₂ passed₁ passed₂ : List Val} {ls ps : List Bool}
    (rel : Rel labels cells st₁ st₂) (hls : argLabels cells tys args = .ok ls)
    (flows : flowsAll ls ps = true) (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs tys vals₁ = some passed₁) (hp₂ : st₂.passArgs tys vals₂ = some passed₂) :
    PublicAgree ps passed₁ passed₂ := by
  obtain ⟨len₁, plen₁, at₁⟩ := passArgs_at hp₁
  obtain ⟨len₂, plen₂, at₂⟩ := passArgs_at hp₂
  refine ⟨by rw [plen₁, plen₂], fun k hk => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem flows hk
  have lt : k < tys.length := by
    rw [← argLabels_length hls]; exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < vals₂.length by omega)
  obtain ⟨a, l', ha, ev₁, hl', hal, byRef, -⟩ := rel.holds₁.args hv₁ hls k _ _ hty h₁
  obtain ⟨a', -, ha', ev₂, -⟩ := rel.holds₂.args hv₂ hls k _ _ hty h₂
  rw [ha, Option.some.injEq] at ha'
  subst ha'
  rw [hl, Option.some.injEq] at hl'
  subst hl'
  obtain rfl : l = false := by simpa using fl
  rw [rel.arg_eq hal, ev₂, Option.some.injEq] at ev₁
  rw [at₁ k _ _ hty h₁, at₂ k _ _ hty h₂, ev₁]
  cases hb : tys[k].isByRef
  · simp [State.passArg, hb]
  · obtain ⟨path, points, lies, -⟩ := byRef hb
    exact rel.passArg_eq points lies

/-- **Slices are passed alike in length**: two related runs pass arrays of the same length for
each slice parameter. A slice of public elements is the same in both runs, and one of secret
elements is fixed, the same slice in both runs, and lies within its array in each. -/
theorem Rel.passed_shape {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {tys : List Ty} {args : List Atom} {vals₁ vals₂ passed₁ passed₂ : List Val} {ls : List Bool}
    (rel : Rel labels cells st₁ st₂) (hls : argLabels cells tys args = .ok ls)
    (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs tys vals₁ = some passed₁) (hp₂ : st₂.passArgs tys vals₂ = some passed₂) :
    ShapeAgree (tys.map Inline.isSlice) passed₁ passed₂ := by
  obtain ⟨len₁, -, at₁⟩ := passArgs_at hp₁
  obtain ⟨len₂, -, at₂⟩ := passArgs_at hp₂
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, tys[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk
    cases h : tys[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < tys.length := (List.getElem?_eq_some_iff.mp hty).1
  obtain ⟨v₁, h₁⟩ : ∃ v, vals₁[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v₂, h₂⟩ : ∃ v, vals₂[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, l, ha, ev₁, hl, hal, byRef, -⟩ := rel.holds₁.args hv₁ hls k ty v₁ hty h₁
  obtain ⟨a', -, ha', ev₂, -⟩ := rel.holds₂.args hv₂ hls k ty v₂ hty h₂
  rw [ha, Option.some.injEq] at ha'
  subst ha'
  rw [at₁ k ty v₁ hty h₁] at g₁
  rw [at₂ k ty v₂ hty h₂] at g₂
  cases a with
  | var idx =>
    obtain ⟨c, hc, ref, rfl, fixedArg⟩ := argLabel_var isRef hal
    simp only [Atom.eval] at ev₁ ev₂
    cases sec : c.secret
    · -- a slice into a public cell, passed alike
      rw [rel.same idx c hc (seen_of_public sec), ev₂, Option.some.injEq] at ev₁
      subst ev₁
      obtain ⟨path, points, lies, -⟩ := byRef isRef
      rw [rel.passArg_eq points (sec ▸ lies), g₂, Option.some.injEq, Val.agg.injEq] at g₁
      rw [g₁]
    · -- a fixed slice, the same in both runs, which lies within its array in each
      obtain ⟨idx', c', e, hc', cref, cfixed⟩ := fixedSlice_var (fixedArg sec sl)
      cases e
      rw [hc] at hc'
      cases hc'
      have same := rel.same idx c hc (by simp [Cell.seen, cref, cfixed])
      rw [same, ev₂, Option.some.injEq] at ev₁
      subst ev₁
      obtain ⟨path, fx, points, -, label, -, fixed⟩ := rel.holds₂.copy hc cref ev₂
      obtain ⟨rfl, sel, start, len, rfl⟩ := fixed cfixed
      have len_of : ∀ {st : State} {e : List Val}, Holds cells st →
          st.cells[idx]? = some (.slice path start len) →
          st.passArg ty (.slice path start len) = some (.agg e) → e.length = len := by
        intro st e h hv g
        obtain ⟨elems, got, inside⟩ := h.slices idx _ hv path start len _ rfl sel label
        simp only [State.passArg, isRef, get_nil sel, got, Option.some.injEq, Val.agg.injEq] at g
        subst g
        simp only [List.length_take, List.length_drop]
        omega
      rw [len_of rel.holds₁ (same.trans ev₂) g₁, len_of rel.holds₂ ev₂ g₂]
  | _ => simp [argLabel, isRef, refuse] at hal

/-- Writing back the same final value through the same reference or slice into a public cell of
two related stores keeps them related. -/
theorem Rel.writeArg_same {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ st₁' st₂' : State} {v final : Val} {path : Path} (rel : Rel labels cells st₁ st₂)
    (points : v.target = some path) (lies : LiesIn cells path false) (h₁ : Holds cells st₁')
    (h₂ : Holds cells st₂') (w₁ : st₁.writeArg v final = some st₁')
    (w₂ : st₂.writeArg v final = some st₂') : Rel labels cells st₁' st₂' := by
  cases v <;> simp only [Val.target, Option.some.injEq, reduceCtorEq] at points <;> subst points
  · exact rel.set_same lies h₁ h₂ w₁ w₂
  · cases final <;> simp only [State.writeArg, reduceCtorEq] at w₁ w₂
    rw [rel.get_same lies] at w₁
    split at w₂ <;> try cases w₂
    rename_i elems hg
    simp only [hg] at w₁
    split at w₂ <;> try cases w₂
    rename_i hlen
    simp only [hlen, ite_true] at w₁
    exact rel.set_same lies h₁ h₂ w₁ w₂

/-- **A write-back keeps two stores related**: the check lets a call write a final value of
secret label only into a secret cell, so two related runs write back the same public final value
through the same reference into each public cell. -/
theorem Rel.writeBack {labels : Callee → Option FnLabels} {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls fs : List Bool} {vals₁ vals₂ fin₁ fin₂ : List Val}
      {st₁ st₂ st₁' st₂' : State}, Rel labels cells st₁ st₂ → writesOk false tys args ls fs = .ok () →
      (∀ (i : Nat) (ty : Ty) (v₁ v₂ : Val), tys[i]? = some ty → ty.isExclusive = true →
        vals₁[i]? = some v₁ →
        vals₂[i]? = some v₂ → ∃ l p₁ p₂, ls[i]? = some l ∧ v₁.target = some p₁ ∧
          v₂.target = some p₂ ∧ LiesIn cells p₁ l ∧ LiesIn cells p₂ l ∧ (l = false → v₁ = v₂) ∧
          (∀ p, v₁ = .ref p → Deep cells p) ∧ (∀ p, v₂ = .ref p → Deep cells p)) →
      (∀ v ∈ vals₁, SliceOk cells st₁ v) → (∀ v ∈ vals₂, SliceOk cells st₂ v) →
      PublicAgree fs fin₁ fin₂ → (∀ f ∈ fin₁, refFree f = true) → (∀ f ∈ fin₂, refFree f = true) →
      st₁.writeBack tys vals₁ fin₁ = some st₁' → st₂.writeBack tys vals₂ fin₂ = some st₂' →
      Rel labels cells st₁' st₂'
  | [], _, _, _, vals₁, vals₂, fin₁, fin₂, st₁, st₂, st₁', st₂', rel, _, _, _, _, _, _, _, w₁, w₂ => by
    have e₁ : st₁' = st₁ := by
      cases vals₁ <;> cases fin₁ <;> simp [State.writeBack] at w₁; exact w₁.symm
    have e₂ : st₂' = st₂ := by
      cases vals₂ <;> cases fin₂ <;> simp [State.writeBack] at w₂; exact w₂.symm
    subst e₁ e₂
    exact rel
  | ty :: tys, args, ls, fs, vals₁, vals₂, fin₁, fin₂, st₁, st₂, st₁', st₂', rel, ok, each, sl₁, sl₂,
      agree, free₁, free₂, w₁, w₂ => by
    obtain ⟨v₁, vs₁, rfl⟩ : ∃ v vs, vals₁ = v :: vs := by
      cases vals₁ with
      | nil => simp [State.writeBack] at w₁
      | cons v vs => exact ⟨v, vs, rfl⟩
    obtain ⟨v₂, vs₂, rfl⟩ : ∃ v vs, vals₂ = v :: vs := by
      cases vals₂ with
      | nil => simp [State.writeBack] at w₂
      | cons v vs => exact ⟨v, vs, rfl⟩
    obtain ⟨a, as, l, ls, rfl, rfl⟩ : ∃ a as l ls', args = a :: as ∧ ls = l :: ls' := by
      cases args <;> cases ls <;> simp_all [writesOk, refuse]
    have later : ∀ (i : Nat) (t : Ty) (u₁ u₂ : Val), tys[i]? = some t → t.isExclusive = true →
        vs₁[i]? = some u₁ → vs₂[i]? = some u₂ → ∃ l p₁ p₂, ls[i]? = some l ∧
          u₁.target = some p₁ ∧ u₂.target = some p₂ ∧ LiesIn cells p₁ l ∧ LiesIn cells p₂ l ∧
          (l = false → u₁ = u₂) ∧ (∀ p, u₁ = .ref p → Deep cells p) ∧
          (∀ p, u₂ = .ref p → Deep cells p) := fun i => each (i + 1)
    simp only [State.writeBack] at w₁ w₂
    simp only [writesOk] at ok
    cases ex : ty.isExclusive
    · simp only [ex, Bool.false_eq_true, ite_false] at w₁ w₂ ok
      exact Rel.writeBack rel ok later (fun u hu => sl₁ u (by simp [hu]))
        (fun u hu => sl₂ u (by simp [hu])) agree free₁ free₂ w₁ w₂
    · simp only [ex, ite_true] at w₁ w₂ ok
      obtain ⟨f, fs, g₁, gs₁, g₂, gs₂, rfl, rfl, rfl⟩ :
          ∃ f fs' g₁ gs₁ g₂ gs₂, fs = f :: fs' ∧ fin₁ = g₁ :: gs₁ ∧ fin₂ = g₂ :: gs₂ := by
        cases fs <;> cases fin₁ <;> cases fin₂ <;> simp_all [refuse]
      simp only at ok w₁ w₂
      split at ok
      · split at ok <;> cases ok
      rename_i fits
      split at w₁ <;> try cases w₁
      rename_i s₁ wa₁
      split at w₂ <;> try cases w₂
      rename_i s₂ wa₂
      obtain ⟨l', p₁, p₂, hl, t₁, t₂, lies₁, lies₂, same, deep₁, deep₂⟩ :=
        each 0 ty v₁ v₂ rfl ex rfl rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have hw₁ := rel.holds₁.writeArg t₁ lies₁ deep₁ (sl₁ v₁ (by simp)) (free₁ g₁ (by simp)) wa₁
      have hw₂ := rel.holds₂.writeArg t₂ lies₂ deep₂ (sl₂ v₂ (by simp)) (free₂ g₂ (by simp)) wa₂
      have rel' : Rel labels cells s₁ s₂ := by
        cases l
        · rw [PublicAgree.head agree (by simpa using fits)] at wa₁
          cases same rfl
          exact rel.writeArg_same t₁ lies₁ hw₁.1 hw₂.1 wa₁ wa₂
        · exact rel.keeps (hw₁.2.2 rfl) (hw₂.2.2 rfl) hw₁.1 hw₂.1
      exact Rel.writeBack rel' ok later (fun u hu => (sl₁ u (by simp [hu])).shaped hw₁.2.1)
        (fun u hu => (sl₂ u (by simp [hu])).shaped hw₂.2.1) (PublicAgree.tail agree)
        (fun f hf => free₁ f (by simp [hf])) (fun f hf => free₂ f (by simp [hf])) w₁ w₂

theorem call_lock (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) (callee : Callee) (sig : Sig) (args : List Atom) :
    LockOk scope env width o₁ o₂ (.call callee sig args) := by
  intro cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂
  have held₁ := (run envOk h rel.holds₁ ev₁).holds
  have held₂ := (run envOk h rel.holds₂ ev₂).holds
  obtain ⟨value, hl, rfl⟩ := check_call h
  obtain ⟨own, ls, hown, hls, fixed, slices, flows, -, writes, rfl⟩ := callLabel_ok hl
  simp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i vals₁ hv₁
  split at ev₁ <;> try cases ev₁
  rename_i passed₁ hp₁
  split at ev₁ <;> try cases ev₁
  rename_i res₁ hc₁
  obtain ⟨s₁, hw₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  split at ev₂ <;> try cases ev₂
  rename_i vals₂ hv₂
  split at ev₂ <;> try cases ev₂
  rename_i passed₂ hp₂
  split at ev₂ <;> try cases ev₂
  rename_i res₂ hc₂
  obtain ⟨s₂, hw₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  have each₁ := rel.holds₁.args hv₁ hls
  have each₂ := rel.holds₂.args hv₂ hls
  have passedFree₁ := rel.holds₁.passArgs (fun i ty v hty hv => by
    obtain ⟨-, l, -, -, -, -, byRef, byVal⟩ := each₁ i ty v hty hv
    exact ⟨fun e => by obtain ⟨path, points, lies, -⟩ := byRef e; exact ⟨path, l, points, lies⟩,
      byVal⟩)
    hp₁
  have passedFree₂ := rel.holds₂.passArgs (fun i ty v hty hv => by
    obtain ⟨-, l, -, -, -, -, byRef, byVal⟩ := each₂ i ty v hty hv
    exact ⟨fun e => by obtain ⟨path, points, lies, -⟩ := byRef e; exact ⟨path, l, points, lies⟩,
      byVal⟩)
    hp₂
  obtain ⟨world, result, finals⟩ := callee_noninterferes envOk ext (sig := sig)
    (instOf own.params ls) hown fixed
    (by simpa [argLabels_length hls] using (flowsAll_length flows).symm) slices o₁ o₂ passed₁
    passed₂ st₁.world st₂.world res₁ res₂ agree rel.world
    (rel.passed_agree hls flows hv₁ hv₂ hp₁ hp₂) (ShapeAgree.congr (fun k => (slicesFit_iff slices k).symm)
      (rel.passed_shape hls hv₁ hv₂ hp₁ hp₂))
    passedFree₁ passedFree₂ hc₁ hc₂
  -- each exclusive argument points into a cell of its label, the same in both runs when public
  have rel' := rel.writeBack writes (fun i ty v₁ v₂ hty ex h₁ h₂ => by
      obtain ⟨a, l, ha, e₁, hl, hal, byRef, -⟩ := each₁ i ty v₁ hty h₁
      obtain ⟨a', l', ha', e₂, hl', -, byRef', -⟩ := each₂ i ty v₂ hty h₂
      rw [ha, Option.some.injEq] at ha'
      subst ha'
      rw [hl, Option.some.injEq] at hl'
      subst hl'
      obtain ⟨p₁, t₁, lies₁, deep₁⟩ := byRef (isByRef_of_isExclusive ex)
      obtain ⟨p₂, t₂, lies₂, deep₂⟩ := byRef' (isByRef_of_isExclusive ex)
      refine ⟨l, p₁, p₂, hl, t₁, t₂, lies₁, lies₂, fun pub => ?_, deep₁, deep₂⟩
      subst pub
      rw [rel.arg_eq hal, e₂, Option.some.injEq] at e₁
      exact e₁.symm)
    (fun v hv => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨a, -, hav⟩ := mapM_getElem? hv₁ i v hi
      exact rel.holds₁.atom_slice hav)
    (fun v hv => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨a, -, hav⟩ := mapM_getElem? hv₂ i v hi
      exact rel.holds₂.atom_slice hav)
    finals (call_free envOk passedFree₁ hc₁) (call_free envOk passedFree₂ hc₂) hw₁ hw₂
  exact ⟨⟨held₁, held₂, rel'.same, world⟩, fun _ pub => result (by simpa [callLabels, Out.at] using pub)⟩

/-! ## Every term -/

mutual
/-- Every two runs of a term the check accepts under a public program counter lock, by structural
induction on the term. -/
theorem locks (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) : (e : Exp) → LockOk scope env width o₁ o₂ e
  | .atom a => atom_lock a
  | .bin op ty a b => arith_lock _ (.inl ⟨op, ty, a, b, rfl⟩)
  | .checked op ty a b => arith_lock _ (.inr (.inl ⟨op, ty, a, b, rfl⟩))
  | .un op ty a => arith_lock _ (.inr (.inr ⟨op, ty, a, rfl⟩))
  | .read p => read_lock p
  | .borrow x p => ref_lock _ (.inl ⟨x, p, rfl⟩)
  | .borrow2 p q => ref_lock _ (.inr (.inl ⟨p, q, rfl⟩))
  | .slice x p lo hi => ref_lock _ (.inr (.inr ⟨x, p, lo, hi, rfl⟩))
  | .len p => len_lock p
  | .mk ty args => mk_lock ty args
  | .ctor ty tag a => ctor_lock ty tag a
  | .call callee sig args => call_lock envOk ext agree callee sig args
  | .letIn _ bound body =>
    letIn_lock envOk (locks envOk ext agree bound) (locks envOk ext agree body)
  | .assign _ rhs => assign_lock envOk (locks envOk ext agree rhs)
  | .seq first second => seq_lock envOk (locks envOk ext agree first) (locks envOk ext agree second)
  | .ite _ t f => ite_lock envOk (locks envOk ext agree t) (locks envOk ext agree f)
  | .matchEnum _ arms => matchEnum_lock envOk (armsLocks envOk ext agree arms)
  | .switch _ _ arms dflt =>
    switch_lock envOk (armsLocks envOk ext agree arms) (locks envOk ext agree dflt)
  | .loop _ _ _ _ body => loop_lock envOk (locks envOk ext agree body)
  | .brk => exit_lock _ (.inl rfl)
  | .cont => exit_lock _ (.inr rfl)
  | .ret a => ret_lock a
/-- Every two runs of the same arm of a list the check accepts lock. -/
theorem armsLocks (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) : (arms : ExpList) → ArmsLockOk scope env width o₁ o₂ arms
  | .nil => fun _ _ _ _ _ _ _ _ _ ev => by cases ev
  | .cons e es => cons_lock (locks envOk ext agree e) (armsLocks envOk ext agree es)
end

/-- **Two runs of a checked term lock**: in an environment whose functions meet `EnvLabelled`,
with externs that noninterfere and oracles that agree on public calls, two runs of a term that
Core's label check accepts under a public program counter, from related stores, end in related
stores. Their signals agree unless the term may leave early under a secret program counter: both
finish normally, with the same value when the value's label is public, or both leave by the same
`break`, `continue` or `return`, with the same returned value when the result is public. -/
theorem lock (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {e : Exp} {cells : List Cell} {out : Out}
    {st₁ st₂ : State} {r₁ r₂ : Outcome} (h : check scope cells false e = .ok out)
    (rel : Rel scope.labels cells st₁ st₂) (ev₁ : e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁)
    (ev₂ : e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂) : Lock scope cells out r₁ r₂ :=
  locks envOk ext agree e cells out st₁ st₂ r₁ r₂ h rel ev₁ ev₂

/-- Two runs of the same arm of a list the check accepts lock, as `lock` says of a term. -/
theorem lockArms (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {arms : ExpList} {k : Nat} {cells : List Cell}
    {out : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome} (h : checkArms scope cells false arms = .ok out)
    (rel : Rel scope.labels cells st₁ st₂) (ev₁ : arms.evalArm ⟨width, env o₁, o₁⟩ k st₁ = some r₁)
    (ev₂ : arms.evalArm ⟨width, env o₂, o₂⟩ k st₂ = some r₂) : Lock scope cells out r₁ r₂ :=
  armsLocks envOk ext agree arms cells out k st₁ st₂ r₁ r₂ h rel ev₁ ev₂

end Millipede.LabelSound
