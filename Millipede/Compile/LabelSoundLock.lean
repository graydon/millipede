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
and `Rel.keeps` relates the ends. A call meets its callee's guarantee: a function's from the
hypothesis for its call site's signature, and an extern's from `ExternsNoninterfere`.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok Visit visits visitArm visitIterate refFree pointsBelow
  mapM_getElem? passArgs_getElem? callExtern_refFree)
open Millipede.TypeSound (Typed)

/-! ## Signals that agree -/

/-- Two runs' signals agree for an observer: they are of the same kind, with the same value when
`value`, the label of the term's value, is public, and the same returned value when the result is
public. This is a `Prop`. -/
@[expose] public def Agree (scope : Scope) (value : LabelTree) : Signal → Signal → Prop
  | .normal v₁, .normal v₂ => ValAgree value v₁ v₂
  | .brk, .brk | .cont, .cont => True
  | .ret v₁, .ret v₂ => ValAgree scope.result v₁ v₂
  | _, _ => False

private theorem Agree.mono {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (le : ∀ v₁ v₂, ValAgree v v₁ v₂ → ValAgree v' v₁ v₂) :
    Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree]

/-- Signals that agree leave early together. -/
private theorem Agree.early {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) :
    s₁.early = s₂.early := by cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Early signals that agree do so whatever the label of the value. -/
private theorem Agree.of_early {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (early : s₁.early = true) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- What two runs of a term the check accepts under a public program counter, with outcome
`out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is a `Prop`. -/
public structure Lock (scope : Scope) (cells : List Cell) (out : Out) (r₁ r₂ : Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : Rel scope.labels cells r₁.state r₂.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : out.exit = false → Agree scope out.tree r₁.signal r₂.signal

private theorem Lock.mono {scope : Scope} {cells : List Cell} {o out : Out} {r₁ r₂ : Outcome}
    (l : Lock scope cells o r₁ r₂) (exit : out.exit = false → o.exit = false)
    (value : out.exit = false → ∀ v₁ v₂, ValAgree o.tree v₁ v₂ → ValAgree out.tree v₁ v₂) :
    Lock scope cells out r₁ r₂ :=
  ⟨l.rel, fun e => (l.agree (exit e)).mono (value e)⟩

private theorem Lock.mono_at {scope : Scope} {cells : List Cell} {o : Out} {r₁ r₂ : Outcome}
    {val : LabelTree} {exit : Bool} (l : Lock scope cells o r₁ r₂)
    (he : exit = false → o.exit = false)
    (hv : exit = false → ∀ v₁ v₂, ValAgree o.tree v₁ v₂ → ValAgree val v₁ v₂) :
    Lock scope cells (.at false val exit) r₁ r₂ :=
  l.mono (by simpa [Out.at] using he) fun e v₁ v₂ h => by
    have hex : exit = false := by simpa [Out.at] using e
    simpa [Out.at, hex, LabelTree.raise_false] using hv hex v₁ v₂ h

private theorem typed_seq_snd {ctx : Ctx} {a b : Exp} {st st' : State} {v : Val}
    (h : ∀ x ∈ visits ctx (.seq a b) st, Typed ctx x)
    (ev : a.eval ctx st.tick = some ⟨.normal v, st'⟩) : ∀ x ∈ visits ctx b st', Typed ctx x :=
  fun x m => by
  apply h x; dsimp only [visits]; rw [ev]; exact .tail _ (List.mem_append_right _ m)

private theorem typed_letIn_body {ctx : Ctx} {ty : Ty} {bound body : Exp} {st st' : State} {v : Val}
    (h : ∀ x ∈ visits ctx (.letIn ty bound body) st, Typed ctx x)
    (ev : bound.eval ctx st.tick = some ⟨.normal v, st'⟩) :
    ∀ x ∈ visits ctx body (st'.push v), Typed ctx x := fun x m => by
  apply h x; dsimp only [visits]; rw [ev]; exact .tail _ (List.mem_append_right _ m)

private theorem Rel.push_free {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {tree : LabelTree} {v₁ v₂ : Val} (rel : Rel labels cells st₁ st₂)
    (f₁ : refFree v₁ = true) (f₂ : refFree v₂ = true) (same : ValAgree tree v₁ v₂) :
    Rel labels (⟨tree, false⟩ :: cells) (st₁.push v₁) (st₂.push v₂) :=
  rel.push ⟨fun _ => f₁, nofun⟩ ⟨fun _ => f₂, nofun⟩ (fun r => by cases r) (fun _ => same)
    fun _ _ _ _ _ _ hv => by subst hv; simp [pointsBelow] at f₁

private theorem Lock.pop {scope : Scope} {cells : List Cell} {c : Cell} {out : Out} {r₁ r₂ : Outcome}
    (l : Lock scope (c :: cells) out r₁ r₂) : Lock scope cells out r₁.pop r₂.pop :=
  ⟨l.rel.pop, l.agree⟩

private theorem Rel.keep₁ {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st : State}
    (rel : Rel labels cells st₁ st₂) (k : Keeps cells st₁ st) (h : Holds cells st) :
    Rel labels cells st st₂ :=
  rel.keeps k (Keeps.refl _ _) h rel.holds₂

private theorem Rel.keep₂ {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ st : State}
    (rel : Rel labels cells st₁ st₂) (k : Keeps cells st₂ st) (h : Holds cells st) :
    Rel labels cells st₁ st :=
  rel.keeps (Keeps.refl _ _) k rel.holds₁ h

/-- A run under a secret program counter whose outcome allows no early exit finishes normally. -/
private theorem Ran.normal {cells : List Cell} {out : Out} {st : State} {r : Outcome}
    (ran : Ran cells true out st r) (exit : out.exit = false) : ∃ v, r.signal = .normal v := by
  cases h : r.signal with
  | normal v => exact ⟨v, rfl⟩
  | _ =>
    have := ran.exit rfl (by simp [h, Signal.early]); simp_all

/-- **Two confined runs lock**: two runs from related stores, each confined under a secret
program counter, end in related stores, and both finish normally when the outcome allows no early
exit. -/
private theorem lock_secret {scope : Scope} {cells : List Cell} {out : Out} {st₁ st₂ : State}
    {r₁ r₂ : Outcome} (rel : Rel scope.labels cells st₁ st₂) (ran₁ : Ran cells true out st₁ r₁)
    (ran₂ : Ran cells true out st₂ r₂)
    (value :
      out.exit = false → ∀ v₁ v₂,
        r₁.signal = .normal v₁ → r₂.signal = .normal v₂ → ValAgree out.tree v₁ v₂) :
    Lock scope cells out r₁ r₂ := by
  refine ⟨rel.keeps (ran₁.keeps rfl) (ran₂.keeps rfl) ran₁.holds ran₂.holds, fun e => ?_⟩
  obtain ⟨v₁, h₁⟩ := ran₁.normal e
  obtain ⟨v₂, h₂⟩ := ran₂.normal e
  rw [h₁, h₂]
  exact value e v₁ v₂ h₁ h₂

/-! ## Places -/

public theorem Rel.length {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    (rel : Rel labels cells st₁ st₂) : st₁.cells.length = st₂.cells.length :=
  rel.holds₁.length.trans rel.holds₂.length.symm

/-- Two related stores agree at a path into a cell according to its `LabelTree`. -/
private theorem Rel.get_agree {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {path : Path} {tree : LabelTree} {v₁ v₂ : Val}
    (rel : Rel labels cells st₁ st₂) (lies : LiesIn cells path tree)
    (g₁ : st₁.get path = some v₁) (g₂ : st₂.get path = some v₂) : ValAgree tree v₁ v₂ := by
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
  obtain ⟨tc, lt, cell, tref, rfl⟩ := lies
  rw [get_eq (by omega : path.root < st₁.cells.length), l₁] at g₁
  rw [get_eq (by omega : path.root < st₂.cells.length), l₂] at g₂
  rcases hc₁ : st₁.cells[cells.length - 1 - path.root]? with _ | c₁ <;> rw [hc₁] at g₁
  · cases g₁
  rcases hc₂ : st₂.cells[cells.length - 1 - path.root]? with _ | c₂ <;> rw [hc₂] at g₂
  · cases g₂
  exact ValAgree.atPath ((rel.same _ _ cell).2 tref c₁ c₂ hc₁ hc₂) g₁ g₂

/-- Two related stores agree at a path into a cell whose label tree has no secret part. -/
private theorem Rel.get_same {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {path : Path} {tree : LabelTree} (rel : Rel labels cells st₁ st₂)
    (lies : LiesIn cells path tree) (pub : tree.isSecret = false) :
    st₁.get path = st₂.get path := by
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
  obtain ⟨tc, lt, cell, tref, rfl⟩ := lies
  rw [get_eq (by omega : path.root < st₁.cells.length), l₁]
  rw [get_eq (by omega : path.root < st₂.cells.length), l₂]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, st₁.cells[cells.length - 1 - path.root]? = some c₁ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, st₂.cells[cells.length - 1 - path.root]? = some c₂ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hc₁, hc₂]
  exact ValAgree.get_eq_of_not_isSecret ((rel.same _ _ cell).2 tref c₁ c₂ hc₁ hc₂) pub

/-- Two related stores agree at a path that a place of public-tree root resolves to. -/
private theorem Rel.lies {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {p : Place} {l : PlaceLabel} {path : Path} (rel : Rel labels cells st₁ st₂)
    (hl : placeLabel cells p = .ok l) (pub : l.tree.isSecret = false)
    (hp : p.resolve width st₁ = some path) : st₁.get path = st₂.get path :=
  rel.get_same (rel.holds₁.resolve hl hp) pub

/-- Two related stores agree at a public variable's cell. -/
private theorem Rel.var_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {idx : Nat} {c : Cell} (rel : Rel labels cells st₁ st₂) (hc : cells[idx]? = some c)
    (pub : c.label.isSecret = false) :
    idx < st₁.cells.length ∧
      idx < st₂.cells.length ∧
      st₁.get ⟨st₁.cells.length - 1 - idx, []⟩ = st₂.get ⟨st₂.cells.length - 1 - idx, []⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
  refine ⟨by omega, by omega, ?_⟩
  rw [get_var (by omega), get_var (by omega)]
  cases hcr : c.ref with
  | true =>
    exact (rel.same idx c hc).1 hcr (LabelTree.not_allSecret_of_not_isSecret pub)
  | false =>
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, st₁.cells[idx]? = some v₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂, st₂.cells[idx]? = some v₂ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hv₁, hv₂, ValAgree.eq_of_not_isSecret pub ((rel.same idx c hc).2 hcr v₁ v₂ hv₁ hv₂)]

private theorem viewPlace_of_placeLabel {cells : List Cell} {p : Place} {l : PlaceLabel}
    (h : placeLabel cells p = .ok l) : viewPlace cells p = .ok l := by
  cases p with
  | var idx =>
    simp only [placeLabel] at h; simp only [viewPlace, viewLabel]
    split at h
    · repeat' split at h
      all_goals simp_all [refuse]
    · cases h
  | _ => exact h

/-- **Public places resolve alike**: two related stores resolve a place whose labels are not
all-secret and whose index is public to the same path, and agree at it according to `l.tree`. -/
private theorem Rel.view_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} (rel : Rel labels cells st₁ st₂) :
    ∀ {p : Place} {l : PlaceLabel},
      viewPlace cells p = .ok l →
        l.tree.allSecret = false →
        l.index = false →
        p.resolve width st₁ = p.resolve width st₂ ∧
          (l.tree.isSecret = false → ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path)
  | .var idx, l, hl, _, _ => by
    simp only [viewPlace, viewLabel] at hl
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl; · cases hl
    cases hl
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ : idx < st₁.cells.length := rel.holds₁.length ▸ lt
    have lt₂ : idx < st₂.cells.length := rel.holds₂.length ▸ lt
    refine ⟨by simp [Place.resolve, lt₂, rel.length], fun pub path hp => ?_⟩
    obtain ⟨_, _, same⟩ := rel.var_eq hc pub
    simp only [Place.resolve, lt₁, ite_true, Option.some.injEq] at hp; subst hp
    rw [same, rel.length]
  | .field base k, l, hl, nas, index => by
    obtain ⟨lb, hlb, hdone⟩ := bind_eq_ok (show placeLabel cells (.field base k) = .ok l from hl)
    cases hdone
    have nasB : lb.tree.allSecret = false := by
      cases h : lb.tree.allSecret
      · rfl
      · exfalso
        cases hlt : lb.tree <;> simp_all [LabelTree.field, LabelTree.allSecret]
    have ih := (rel.view_eq (width := width) (viewPlace_of_placeLabel hlb) nasB index).1
    exact ⟨by simp only [Place.resolve, ih], fun pub _ hp => rel.lies (p := .field base k) hl pub hp⟩
  | .index base i, l, hl, nas, index => by
    obtain ⟨view, li, s, hview, hli, hvtree, hltree, hindex⟩ := placeLabel_index hl
    have hs : s = false := by cases s <;> simp_all [LabelTree.allSecret]
    subst hs
    have pub : view.index = false ∧ li.isSecret = false := by simpa [index] using hindex.symm
    have nasV : view.tree.allSecret = false := by simp [hvtree, LabelTree.allSecret]
    have ih := rel.view_eq (width := width) hview nasV pub.1
    have hi := rel.atom_scalar (width := width) (ty := .usize) hli pub.2
    refine ⟨?_, fun pub' _ hp => rel.lies (p := .index base i) hl pub' hp⟩
    cases hr : base.resolve width st₂ <;> cases hn : i.evalScalar width st₂.cells .usize <;>
      simp only [Place.resolve, ih.1, hi, hr, hn]
    rw [ih.2 (by simp [hvtree, LabelTree.isSecret]) _ (by rw [ih.1]; exact hr)]
  | .deref (.var idx), l, hl, nas, _ => by
    obtain ⟨lr, hlr, hp⟩ := bind_eq_ok (show placeLabel cells (.deref (.var idx)) = .ok l from hl)
    cases hp; simp only [refLabel] at hlr
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hlr; · cases hlr
    cases hcr : c.ref <;>
      simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq,
        Except.ok.injEq] at hlr
    subst hlr
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ : idx < st₁.cells.length := rel.holds₁.length ▸ lt
    have lt₂ : idx < st₂.cells.length := rel.holds₂.length ▸ lt
    have same := (rel.same idx c hc).1 hcr nas
    exact
      ⟨by simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂, same],
        fun pub _ hp => rel.lies (p := .deref (.var idx)) hl pub hp⟩
  | .deref (.field ..), _, hl, _, _ | .deref (.index ..), _, hl, _, _ | .deref (.deref ..), _, hl,
    _, _ => by cases hl

private theorem Rel.resolve_eq {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {width : Width} {p : Place} {l : PlaceLabel} (rel : Rel labels cells st₁ st₂)
    (hl : placeLabel cells p = .ok l) (nas : l.tree.allSecret = false) (index : l.index = false) :
    p.resolve width st₁ = p.resolve width st₂ :=
  (rel.view_eq (viewPlace_of_placeLabel hl) nas index).1

/-- Writing values that agree at `tree` at the same path into two related stores keeps them
related. -/
private theorem Rel.set_agree {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ st₁' st₂' : State} {path : Path} {tree : LabelTree} {v₁ v₂ : Val}
    (rel : Rel labels cells st₁ st₂) (lies : LiesIn cells path tree) (hv : ValAgree tree v₁ v₂)
    (h₁ : Holds cells st₁') (h₂ : Holds cells st₂')
    (s₁ : st₁.set path v₁ = some st₁') (s₂ : st₂.set path v₂ = some st₂') :
    Rel labels cells st₁' st₂' := by
  have l₁ := rel.holds₁.length; have l₂ := rel.holds₂.length
  obtain ⟨tc, lt, label, tref, rfl⟩ := lies
  unfold State.set at s₁ s₂
  rw [cellAt_eq (by omega), l₁] at s₁; rw [cellAt_eq (by omega), l₂] at s₂
  rcases hc₁ : st₁.cells[cells.length - 1 - path.root]? with _ | c₁ <;> rw [hc₁] at s₁; · cases s₁
  rcases hc₂ : st₂.cells[cells.length - 1 - path.root]? with _ | c₂ <;> rw [hc₂] at s₂; · cases s₂
  dsimp only at s₁ s₂
  rcases hs₁ : c₁.set path.sel v₁ with _ | c₁' <;> rw [hs₁] at s₁; · cases s₁
  rcases hs₂ : c₂.set path.sel v₂ with _ | c₂' <;> rw [hs₂] at s₂; · cases s₂
  cases s₁; cases s₂
  refine ⟨h₁, h₂, fun idx c hc => ⟨fun r nas => ?_, fun nr w₁ w₂ hw₁ hw₂ => ?_⟩,
    fun idx a₁ a₂ sa₁ sa₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩ <;>
    by_cases e : cells.length - 1 - path.root = idx
  · subst e; rw [label] at hc; cases hc; exact absurd tref (by simp [r])
  · rw [List.getElem?_set_ne e, List.getElem?_set_ne e]; exact (rel.same idx c hc).1 r nas
  · subst e; rw [label] at hc; cases hc
    simp only [List.getElem?_set_self (show cells.length - 1 - path.root < st₁.cells.length by omega),
      List.getElem?_set_self (show cells.length - 1 - path.root < st₂.cells.length by omega),
      Option.some.injEq] at hw₁ hw₂
    subst hw₁ hw₂
    exact ValAgree.set_agree ((rel.same _ _ label).2 tref c₁ c₂ hc₁ hc₂) hv hs₁ hs₂
  · rw [List.getElem?_set_ne e] at hw₁ hw₂; exact (rel.same idx c hc).2 nr w₁ w₂ hw₁ hw₂
  · subst e; have := (h₁.cell _ _ _ label g₁).1 tref; simp [pointsBelow] at this
  · rw [List.getElem?_set_ne e] at g₁ g₂; exact rel.sliceLen idx a₁ a₂ sa₁ sa₂ n₁ n₂ g₁ g₂

/-! ## Terms that only compute a value -/

/-- Two runs of a term that finishes at once lock when their values agree at `l`. -/
private theorem lock_value {scope : Scope} {cells : List Cell} {l : LabelTree} {st₁ st₂ : State}
    {v₁ v₂ : Val} (rel : Rel scope.labels cells st₁ st₂) (same : ValAgree l v₁ v₂) :
    Lock scope cells (.at false l false) (.value v₁ st₁.tick) (.value v₂ st₂.tick) :=
  ⟨rel.tick, fun _ => by
    simpa [Out.at, LabelTree.raise_false, Agree, Outcome.value] using same⟩

/-- Every two runs of a term the check accepts under a public program counter, from related
stores, whose visits are typed and whose called functions noninterfere at each call site's
signature, lock against oracles `o₁` and `o₂`. This is a `Prop`. -/
private def LockOk (scope : Scope) (env : Oracle → Env) (width : Width) (o₁ o₂ : Oracle) (e : Exp) : Prop :=
  ∀ (cells : List Cell) (out : Out) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    check scope cells false e = .ok out →
      Rel scope.labels cells st₁ st₂ →
      (∀ x ∈ visits ⟨width, env o₁, o₁⟩ e st₁, Typed ⟨width, env o₁, o₁⟩ x) →
      (∀ x ∈ visits ⟨width, env o₂, o₂⟩ e st₂, Typed ⟨width, env o₂, o₂⟩ x) →
      (∀ sym sig,
        (sym, sig) ∈ Lower.callSites e →
          ∀ own inst,
            scope.labels (.fn sym) = some own →
              Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width) →
      e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁ →
      e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂ → Lock scope cells out r₁ r₂

/-- Every two runs of the same arm of a list the check accepts under a public program counter
lock. This is a `Prop`. -/
private def ArmsLockOk (scope : Scope) (env : Oracle → Env) (width : Width) (o₁ o₂ : Oracle)
    (arms : ExpList) : Prop :=
  ∀ (cells : List Cell) (out : Out) (k : Nat) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    checkArms scope cells false arms = .ok out →
      Rel scope.labels cells st₁ st₂ →
      (∀ x ∈ visitArm ⟨width, env o₁, o₁⟩ arms k st₁, Typed ⟨width, env o₁, o₁⟩ x) →
      (∀ x ∈ visitArm ⟨width, env o₂, o₂⟩ arms k st₂, Typed ⟨width, env o₂, o₂⟩ x) →
      (∀ sym sig,
        (sym, sig) ∈ Lower.callSites.armSites arms →
          ∀ own inst,
            scope.labels (.fn sym) = some own →
              Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width) →
      arms.evalArm ⟨width, env o₁, o₁⟩ k st₁ = some r₁ →
      arms.evalArm ⟨width, env o₂, o₂⟩ k st₂ = some r₂ → Lock scope cells out r₁ r₂

variable {scope : Scope} {env : Oracle → Env} {width : Width} {o₁ o₂ : Oracle}

private theorem atom_lock (a : Atom) : LockOk scope env width o₁ o₂ (.atom a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨l, hl, h⟩ :=
    bind_eq_ok
      (by
        simp only [check] at h; exact h)
  cases h
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  exact lock_value rel (rel.atom_agree hl hv₁ hv₂)

private theorem arith_lock (e : Exp)
    (arith :
      (∃ op ty a b, e = .bin op ty a b) ∨
        (∃ op ty a b, e = .checked op ty a b) ∨ ∃ op ty a, e = .un op ty a) :
    LockOk scope env width o₁ o₂ e := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  rcases arith with ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, rfl⟩ <;>
    simp only [check] at h <;>
    simp only [Exp.eval] at ev₁ ev₂
  case' inl | inr.inl =>
    obtain ⟨la, ha, h⟩ := bind_eq_ok h
    obtain ⟨lb, hb, h⟩ := bind_eq_ok h
    cases h
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value rel (fun e => ?_)
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp e
    simp_all [rel.atom_scalar ha h1, rel.atom_scalar hb h2]
  case inr.inr =>
    obtain ⟨la, ha, h⟩ := bind_eq_ok h
    cases h
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value rel (fun e => ?_); simp_all [rel.atom_scalar ha e]

private theorem read_lock (p : Place) : LockOk scope env width o₁ o₂ (.read p) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨l, hl, h⟩ :=
    bind_eq_ok
      (by
        simp only [check] at h; exact h)
  cases h
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁; split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value rel ?_
  cases hi : l.index with
  | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise _ rfl)
  | false =>
    cases nas : l.tree.allSecret with
    | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ nas)
    | false =>
      rw [LabelTree.raise_false]
      rw [rel.resolve_eq hl nas hi, hp₂, Option.some.injEq] at hp₁
      subst hp₁
      exact Rel.get_agree rel (rel.holds₂.resolve hl hp₂) hv₁ hv₂

private theorem len_lock (p : Place) : LockOk scope env width o₁ o₂ (.len p) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨b, hb, h⟩ :=
    bind_eq_ok
      (by
        simp only [check] at h; exact h)
  cases h
  obtain ⟨l, hl, hb⟩ :=
    bind_eq_ok
      (by
        dsimp only [lenLabel] at hb; exact hb)
  cases hb
  dsimp only [Exp.eval] at ev₁ ev₂
  by_cases refVar : isRefVar cells p = true
  · cases p with
    | var idx =>
      simp only [isRefVar] at refVar
      rcases hc : cells[idx]? with _ | c <;> rw [hc] at refVar; · cases refVar
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      have lt₁ : idx < st₁.cells.length := rel.holds₁.length ▸ lt
      have lt₂ : idx < st₂.cells.length := rel.holds₂.length ▸ lt
      simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
      rcases hw₁ : st₁.cells[idx]? with _ | w₁ <;> rw [hw₁] at ev₁; · cases ev₁
      rcases hw₂ : st₂.cells[idx]? with _ | w₂ <;> rw [hw₂] at ev₂; · cases ev₂
      obtain ⟨_, _, ht₁, -⟩ := (rel.holds₁.cell idx c w₁ hc hw₁).2 refVar
      obtain ⟨_, _, ht₂, -⟩ := (rel.holds₂.cell idx c w₂ hc hw₂).2 refVar
      cases w₁ with
      | slice a₁ s₁ n₁ =>
        cases w₂ with
        | slice a₂ s₂ n₂ =>
          simp only [Option.some.injEq] at ev₁ ev₂
          subst ev₁ ev₂; rw [rel.sliceLen idx _ _ _ _ _ _ hw₁ hw₂]
          exact lock_value rel (fun _ => rfl)
        | ref _ => cases ev₂
        | _ => cases ht₂
      | ref _ => cases ev₁
      | _ => cases ht₁
    | _ => simp [isRefVar] at refVar
  · split at ev₁ <;> try cases ev₁
    rename_i path₁ hp₁; split at ev₂ <;> try cases ev₂
    rename_i path₂ hp₂
    by_cases e : (l.tree.isSecret || l.index) = false
    · have ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
      have nas : l.tree.allSecret = false := LabelTree.not_allSecret_of_not_isSecret e1
      have view := rel.view_eq (width := width) hl nas e2
      have same := view.2 e1 _ hp₁
      rw [view.1, hp₂, Option.some.injEq] at hp₁; subst hp₁; rw [same] at ev₁
      split at ev₂ <;> simp only [*, reduceCtorEq, Option.some.injEq] at ev₁ ev₂ <;>
        subst ev₁ ev₂ <;>
        exact lock_value rel (fun _ => rfl)
    · repeat' split at ev₁ <;> try cases ev₁
      all_goals repeat' split at ev₂ <;> try cases ev₂
      all_goals exact lock_value rel (fun e' => absurd (by simpa [refVar] using e') e)

private theorem mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | _ :: _, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h; obtain ⟨_, hbs, h⟩ := bind_eq_ok h; cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨z, hz, e⟩ := mapM_mem hbs y hy; exact ⟨z, by simp [hz], e⟩

private theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: _, h => by
    simp only [List.mapM_cons, h x (by simp),
      mapM_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem mk_lock (ty : Ty) (args : List Atom) : LockOk scope env width o₁ o₂ (.mk ty args) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨ls, hls, h⟩ :=
    bind_eq_ok
      (by
        simp only [check] at h; exact h)
  cases h
  obtain ⟨vs₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨vs₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  have aux : ∀ {xs : List Atom} {ts : List LabelTree} {es₁ es₂ : List Val},
      xs.mapM (atomLabel cells) = .ok ts →
      xs.mapM (Atom.eval width st₁.cells) = some es₁ →
      xs.mapM (Atom.eval width st₂.cells) = some es₂ →
      ValAgreeList ts es₁ es₂ := by
    intro xs ts es₁ es₂ hts he₁ he₂
    induction xs generalizing ts es₁ es₂ with
    | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hts he₁ he₂
      subst hts he₁ he₂; rfl
    | cons a as ih =>
      simp only [List.mapM_cons] at hts he₁ he₂
      obtain ⟨t, ht, hts⟩ := bind_eq_ok hts
      obtain ⟨ts', hts', hdone⟩ := bind_eq_ok hts; cases hdone
      rcases ha₁ : a.eval width st₁.cells with _ | e₁ <;> rw [ha₁] at he₁; · cases he₁
      rcases ha₂ : a.eval width st₂.cells with _ | e₂ <;> rw [ha₂] at he₂; · cases he₂
      simp only [Option.bind_eq_bind, Option.bind_some] at he₁ he₂
      rcases hes₁ : as.mapM (Atom.eval width st₁.cells) with _ | es₁' <;> rw [hes₁] at he₁; · cases he₁
      rcases hes₂ : as.mapM (Atom.eval width st₂.cells) with _ | es₂' <;> rw [hes₂] at he₂; · cases he₂
      simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at he₁ he₂
      subst he₁ he₂
      exact ⟨rel.atom_agree ht ha₁ ha₂, ih hts' hes₁ hes₂⟩
  cases ty with
  | struct _ _ =>
    refine lock_value rel (fun _ => ?_)
    exact aux hls hv₁ hv₂
  | _ =>
    refine lock_value rel (fun e => ?_)
    rw [mapM_congr (fun a ha => ?_), hv₂, Option.some.injEq] at hv₁
    · rw [hv₁]
    obtain ⟨l, hl, ha⟩ := mapM_mem hls a ha
    have : l.isSecret = false := by
      cases hsec : l.isSecret
      · rfl
      · exfalso
        have : ls.any LabelTree.isSecret = true := List.any_eq_true.mpr ⟨l, hl, hsec⟩
        simp_all
    exact rel.atom_eq ha this

private theorem ctor_lock (ty : Ty) (tag : Nat) (a : Atom) :
    LockOk scope env width o₁ o₂ (.ctor ty tag a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨l, hl, h⟩ :=
    bind_eq_ok
      (by
        simp only [check] at h; exact h)
  cases h
  obtain ⟨_, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨_, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  exact
    lock_value rel fun e => by
      rw [rel.atom_eq hl e] at hv₁; simp_all

/-- A reference made outside a `let` is refused. -/
private theorem ref_lock (e : Exp)
    (ref :
      (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨ ∃ x p lo hi, e = .slice x p lo hi) :
    LockOk scope env width o₁ o₂ e := by
  intro _ _ _ _ _ _ h
  rcases ref with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    (simp only [check] at h; cases h)

private theorem exit_lock (e : Exp) (leaves : e = .brk ∨ e = .cont) : LockOk scope env width o₁ o₂ e := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨-, rfl⟩ := check_exit leaves h
  rcases leaves with rfl | rfl <;> cases ev₁ <;> cases ev₂ <;> exact ⟨rel.tick, fun _ => trivial⟩

private theorem ret_lock (a : Atom) : LockOk scope env width o₁ o₂ (.ret a) := by
  intro cells out st₁ st₂ r₁ r₂ h rel _ _ _ ev₁ ev₂
  obtain ⟨l, hl, le, rfl⟩ := check_ret h
  obtain ⟨_, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨_, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine ⟨rel.tick, fun _ => ?_⟩
  rw [LabelTree.raise_false] at le
  exact ValAgree.mono le (rel.atom_agree hl hv₁ hv₂)

/-! ## Terms that run a part first -/

/-- A run of a term that runs a part first and goes on only when the part finishes normally either
goes on from the part's normal end or ends with the part's early signal. -/
private theorem eval_then {x : Option Outcome} {k : Val → State → Option Outcome} {r : Outcome}
    (ev :
      (match x with
        | some ⟨.normal v, st'⟩ => k v st'
        | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
        | none => none) =
        some r) :
    ∃ r',
      x = some r' ∧
        ((∃ v, r'.signal = .normal v ∧ k v r'.state = some r) ∨
          (r'.signal.early = true ∧ r = r')) := by
  split at ev
  · exact ⟨_, rfl, .inl ⟨_, rfl, ev⟩⟩
  · rename_i signal _ _; cases ev
    exact ⟨_, rfl, .inr ⟨by cases signal <;> simp_all [Signal.early], rfl⟩⟩
  · cases ev

/-- Two runs that end at once stay related when each is confined under a secret program counter,
and their signals need not agree when the outcome allows an early exit. -/
private theorem lock_keeps {cells : List Cell} {out : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome}
    (rel : Rel scope.labels cells st₁ st₂) (k₁ : Holds cells r₁.state ∧ Keeps cells st₁ r₁.state)
    (k₂ : Holds cells r₂.state ∧ Keeps cells st₂ r₂.state) (exit : out.exit = true) :
    Lock scope cells out r₁ r₂ :=
  ⟨rel.keeps k₁.2 k₂.2 k₁.1 k₂.1, fun e => by simp_all⟩

/-- **Two runs of a part and then the rest lock**: when the parts lock and the rests lock after
two normal ends, the wholes lock. A part that ends early in one run only may leave early under a
secret program counter, so the rest of the other run is confined, which `one₁` and `one₂` say. -/
private theorem lock_then {cells : List Cell} {a out : Out} {x₁ x₂ r₁ r₂ : Outcome}
    {k₁ k₂ : Val → State → Option Outcome} (first : Lock scope cells a x₁ x₂)
    (exit : out.exit = false → a.exit = false)
    (both :
      ∀ v₁ v₂,
        x₁.signal = .normal v₁ →
          x₂.signal = .normal v₂ →
          k₁ v₁ x₁.state = some r₁ → k₂ v₂ x₂.state = some r₂ → Lock scope cells out r₁ r₂)
    (one₁ :
      a.exit = true →
        ∀ v,
          x₁.signal = .normal v →
            k₁ v x₁.state = some r₁ → Holds cells r₁.state ∧ Keeps cells x₁.state r₁.state)
    (one₂ :
      a.exit = true →
        ∀ v,
          x₂.signal = .normal v →
            k₂ v x₂.state = some r₂ → Holds cells r₂.state ∧ Keeps cells x₂.state r₂.state)
    (ev₁ :
      (∃ v, x₁.signal = .normal v ∧ k₁ v x₁.state = some r₁) ∨ (x₁.signal.early = true ∧ r₁ = x₁))
    (ev₂ :
      (∃ v, x₂.signal = .normal v ∧ k₂ v x₂.state = some r₂) ∨ (x₂.signal.early = true ∧ r₂ = x₂)) :
    Lock scope cells out r₁ r₂ := by
  -- a part that ends early in one run only may leave early under a secret program counter
  have split : x₁.signal.early ≠ x₂.signal.early → a.exit = true := fun ne => by
    cases ae : a.exit
    · exact absurd (first.agree ae).early ne
    · rfl
  rcases ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, rfl⟩ <;> rcases ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, rfl⟩
  · exact both v₁ v₂ s₁ s₂ k₁ k₂
  · have ae :=
      split
        (by
          rw [s₁, e₂]; simp [Signal.early])
    exact ⟨first.rel.keep₁ (one₁ ae v₁ s₁ k₁).2 (one₁ ae v₁ s₁ k₁).1, fun e => by simp_all⟩
  · have ae :=
      split
        (by
          rw [s₂, e₁]; simp [Signal.early])
    exact ⟨first.rel.keep₂ (one₂ ae v₂ s₂ k₂).2 (one₂ ae v₂ s₂ k₂).1, fun e => by simp_all⟩
  · exact ⟨first.rel, fun e => (first.agree (exit e)).of_early e₁⟩

private theorem seq_lock (envOk : EnvLabelled scope.labels env) {first second : Exp}
    (okFirst : LockOk scope env width o₁ o₂ first)
    (okSecond : LockOk scope env width o₁ o₂ second) :
    LockOk scope env width o₁ o₂ (.seq first second) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨a, b, ha, hb, rfl⟩ := check_seq h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have first :=
    okFirst _ _ _ _ _ _ ha rel.tick (fun x m => typed₁ x (.tail _ (List.mem_append_left _ m)))
      (fun x m => typed₂ x (.tail _ (List.mem_append_left _ m)))
      (fun sym sig m => calls sym sig (List.mem_append_left _ m)) hx₁ hx₂
  -- after a part that may leave early under a secret program counter, the rest is confined
  have conf :
    a.exit = true →
      ∀ {o : Oracle} {x r : Outcome},
        Holds cells x.state →
          second.eval ⟨width, env o, o⟩ x.state = some r →
          Holds cells r.state ∧ Keeps cells x.state r.state :=
    fun ae _ _ _ h ev => by
    have ran := run envOk (by simpa [ae] using hb) h ev
    exact ⟨ran.holds, ran.keeps rfl⟩
  refine
    lock_then first (fun e => (Bool.or_eq_false_iff.mp e).1) (fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_)
      (fun ae _ _ k => conf ae first.rel.holds₁ k) (fun ae _ _ k => conf ae first.rel.holds₂ k) ev₁
      ev₂
  cases ae : a.exit
  · exact
      (okSecond _ _ _ _ _ _ (by simpa [ae] using hb) first.rel
            (typed_seq_snd typed₁
              (by
                cases x₁; cases s₁; exact hx₁))
            (typed_seq_snd typed₂
              (by
                cases x₂; cases s₂; exact hx₂))
            (fun sym sig m => calls sym sig (List.mem_append_right _ m)) k₁ k₂).mono_at
        (fun e => (Bool.or_eq_false_iff.mp e).2) (fun _ _ _ h => h)
  · exact
      lock_keeps first.rel (conf ae first.rel.holds₁ k₁) (conf ae first.rel.holds₂ k₂)
        (by simp [Out.at])

/-- What an assignment does once its right-hand side has finished with the value `v`: it writes
`v` at the place `p`. -/
private abbrev assignRest (width : Width) (p : Place) (v : Val) (st : State) : Option Outcome :=
  match p.resolve width st with
  | some path => (st.set path v).map fun st'' => Outcome.value .unit st''
  | none => none

private theorem assign_lock (envOk : EnvLabelled scope.labels env) {p : Place} {rhs : Exp}
    (okRhs : LockOk scope env width o₁ o₂ rhs) : LockOk scope env width o₁ o₂ (.assign p rhs) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨o, l, ho, hl, fits, rfl⟩ := check_assign h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have first :=
    okRhs _ _ _ _ _ _ ho rel.tick (fun x m => typed₁ x (.tail _ m))
      (fun x m => typed₂ x (.tail _ m)) calls hx₁ hx₂
  have free₁ := (run envOk ho rel.holds₁.tick hx₁).free
  have free₂ := (run envOk ho rel.holds₂.tick hx₂).free
  -- each run writes into the cell of label `l.root` that the place resolves to
  have write :
    ∀ {x r : Outcome} {v : Val},
      Holds cells x.state →
        x.signal.free = true →
        x.signal = .normal v →
        assignRest width p v x.state = some r →
        ∃ path,
          p.resolve width x.state = some path ∧
            x.state.set path v = some r.state ∧
            r.signal = .normal .unit ∧
            Holds cells r.state ∧ (l.tree.allSecret = true → Keeps cells x.state r.state) := by
    intro x r v h free sig ev
    unfold assignRest at ev; split at ev <;> try cases ev
    rename_i path hp; obtain ⟨_, hs, rfl⟩ := Option.map_eq_some_iff.mp ev
    have w := h.set (h.resolve hl hp) (by simpa [sig, Signal.free] using free) hs
    exact ⟨path, hp, hs, rfl, w.1, w.2⟩
  have secret : o.exit = true → l.tree.allSecret = true := fun e =>
    LabelTree.allSecret_of_le
      (LabelTree.allSecret_raise_tree _ _ ((check_bounded scope rhs _ _ _ ho).exitValue e)) fits
  refine
    lock_then (k₁ := assignRest width p) (k₂ := assignRest width p) first
      (fun e => by simp_all [Out.at]) (fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_)
      (fun ae _ s k =>
        let ⟨_, _, _, _, h₁, k₁⟩ := write first.rel.holds₁ free₁ s k;
        ⟨h₁, k₁ (secret ae)⟩)
      (fun ae _ s k =>
        let ⟨_, _, _, _, h₂, k₂⟩ := write first.rel.holds₂ free₂ s k;
        ⟨h₂, k₂ (secret ae)⟩)
      ev₁ ev₂
  obtain ⟨path₁, hp₁, set₁, sig₁, h₁, keep₁⟩ := write first.rel.holds₁ free₁ s₁ k₁
  obtain ⟨path₂, hp₂, set₂, sig₂, h₂, keep₂⟩ := write first.rel.holds₂ free₂ s₂ k₂
  refine
    ⟨?_, fun _ => by
      rw [sig₁, sig₂]; exact fun _ => rfl⟩
  cases nas : l.tree.allSecret
  · have hidx : l.index = false := by
      cases hi : l.index
      · rfl
      · exfalso
        have := LabelTree.allSecret_of_le (LabelTree.allSecret_raise _ hi) fits
        rw [this] at nas; cases nas
    have hle : o.tree.le l.tree = true := by
      simpa [hidx, LabelTree.raise_false] using fits
    have ox : o.exit = false := by
      cases hx : o.exit
      · rfl
      · exact absurd (LabelTree.allSecret_of_le ((check_bounded scope rhs _ _ _ ho).exitValue hx) hle)
          (by simp [nas])
    have agreeV : ValAgree l.tree v₁ v₂ := by
      have := first.agree ox; rw [s₁, s₂] at this
      exact ValAgree.mono hle this
    rw [first.rel.resolve_eq hl nas hidx, hp₂, Option.some.injEq] at hp₁; subst hp₁
    exact first.rel.set_agree (first.rel.holds₂.resolve hl hp₂) agreeV h₁ h₂ set₁ set₂
  · exact first.rel.keeps (keep₁ nas) (keep₂ nas) h₁ h₂

/-- The signal of a slice from what it reads: the path of its place, its bounds, and the value at
the path. This is data. -/
private def sliceSignal (path : Option Path) (lo hi : Option Nat) (get : Path → Option Val) :
    Option Signal :=
  match path, lo, hi with
  | some path, some l, some h =>
    match get path with
    | some (.agg elems) =>
      if l ≤ h ∧ h ≤ elems.length then some (.normal (.slice path l (h - l))) else none
    | some (.slice array start len) =>
      if l ≤ h ∧ h ≤ len then some (.normal (.slice array (start + l) (h - l))) else none
    | _ => none
  | _, _, _ => none

/-- The signal of a slice is `sliceSignal` of what it reads. -/
private theorem slice_signal (ctx : Ctx) (st : State) (x : Bool) (p : Place) (lo hi : Atom) :
    ((Exp.slice x p lo hi).eval ctx st).map (·.signal) =
      sliceSignal (p.resolve ctx.width st) (lo.evalScalar ctx.width st.cells .usize)
        (hi.evalScalar ctx.width st.cells .usize) st.get := by
  simp only [Exp.eval, sliceSignal]
  rcases p.resolve ctx.width st with _ | path <;>
    rcases lo.evalScalar ctx.width st.cells .usize with _ | l <;>
    rcases hi.evalScalar ctx.width st.cells .usize with _ | h <;>
    dsimp only <;>
    try rfl
  rcases st.get path with _ | (_ | _ | _ | _ | _ | _) <;>
    simp only [apply_ite (Option.map (fun o : Outcome => o.signal)), Option.map_some,
      Option.map_none, Outcome.value]

private theorem sliceSignal_congr {path : Path} {lo hi : Option Nat} {g₁ g₂ : Path → Option Val}
    (same : g₁ path = g₂ path) :
    sliceSignal (some path) lo hi g₁ = sliceSignal (some path) lo hi g₂ := by
  cases lo <;> cases hi <;> simp only [sliceSignal, same]

private theorem refBound_slice_ok {cells : List Cell} {x : Bool} {p : Place} {lo hi : Atom}
    {cell : Cell} {direct : Option (Nat × List Nat)}
    (h : refBound cells (.slice x p lo hi) = some (.ok (cell, direct))) :
    ∃ l,
      viewPlace cells p = .ok l ∧
        (∃ llo, atomLabel cells lo = .ok llo ∧ llo.isSecret = false) ∧
        (∃ lhi, atomLabel cells hi = .ok lhi ∧ lhi.isSecret = false) ∧
        (l.tree.allSecret = false → l.index = false) ∧
        (∃ s, l.tree = .leaf s) ∧ cell = ⟨l.tree, true⟩ := by
  obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
  obtain ⟨llo, hlo, h⟩ := bind_eq_ok h; obtain ⟨lhi, hhi, h⟩ := bind_eq_ok h
  dsimp only at h; split at h
  · cases h
  rename_i nb
  have hb : llo.isSecret = false ∧ lhi.isSecret = false := by
    cases h1 : llo.isSecret <;> cases h2 : lhi.isSecret <;> simp_all
  cases ht : l.tree with
  | node _ _ => simp [ht, refuse] at h
  | leaf s =>
    simp only [ht] at h
    split at h <;> cases h
    exact ⟨l, hl, ⟨llo, hlo, hb.1⟩, ⟨lhi, hhi, hb.2⟩,
      fun nas => by cases h' : l.index <;> simp_all [LabelTree.allSecret], ⟨s, ht⟩, ht ▸ rfl⟩

private theorem refBound_var_cell {cells : List Cell} {idx : Nat} {cell : Cell}
    {direct : Option (Nat × List Nat)} (h : refBound cells (.atom (.var idx)) = some (.ok (cell, direct))) :
    cells[idx]? = some cell ∧ cell.ref = true := by
  dsimp only [refBound] at h; split at h <;> try cases h
  split at h <;> cases h; exact ⟨‹_›, ‹_›⟩

/-- Two related stores give a reference or slice whose label is not all-secret the same value. -/
private theorem Rel.refBound_eq_view {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)} {e₁ e₂ : Env}
    (rel : Rel labels cells st₁ st₂) (h : refBound cells bound = some (.ok (cell, direct)))
    (nas : cell.label.allSecret = false) :
    (bound.eval ⟨width, e₁, o₁⟩ st₁).map (·.signal) =
      (bound.eval ⟨width, e₂, o₂⟩ st₂).map (·.signal) := by
  match bound with
  | .borrow _ p =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h <;> cases h
    have fits : l.tree.allSecret = false → l.index = false := by
      cases h' : l.index <;> simp_all
    simp only [Exp.eval, Option.map_map, rel.resolve_eq hl nas (fits nas)]; rfl
  | .slice _ p lo hi =>
    obtain ⟨l, hl, ⟨llo, hlo, hlo0⟩, ⟨lhi, hhi, hhi0⟩, fits, ⟨s, hleaf⟩, rfl⟩ := refBound_slice_ok h
    have hs : s = false := by cases s <;> simp_all [LabelTree.allSecret]
    subst hs
    have view := rel.view_eq (width := width) hl nas (fits nas)
    rw [slice_signal, slice_signal]; dsimp only
    rw [view.1, rel.atom_scalar hlo hlo0, rel.atom_scalar hhi hhi0]
    cases hr : p.resolve width st₂
    · rfl
    · exact sliceSignal_congr (view.2 (by simp [hleaf, LabelTree.isSecret]) _ (view.1 ▸ hr))
  | .atom (.var idx) =>
    obtain ⟨hc, hr⟩ := refBound_var_cell h
    simp only [Exp.eval, Atom.eval, Option.map_map, (rel.same idx _ hc).1 hr nas]; rfl
  | .read (.var idx) =>
    obtain ⟨hc, hr⟩ := refBound_var_cell h
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ : idx < st₁.cells.length := rel.holds₁.length ▸ lt
    have lt₂ : idx < st₂.cells.length := rel.holds₂.length ▸ lt
    have same := (rel.same idx _ hc).1 hr nas
    simp only [Exp.eval, Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂,
      Option.map_map, same]; rfl
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..) |
    .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

/-- When `refBound` gives a slice, both runs give slices of the same length, even of a secret
target: a cut slice takes public bounds, and a copy of a slice variable reads the variable's own
cell. -/
private theorem Rel.refBound_sliceLen {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {bound : Exp} {cell : Cell} {direct : Option (Nat × List Nat)}
    {e₁ e₂ : Env} {w₁ w₂ : Val} {st₁' st₂' : State} (rel : Rel labels cells st₁ st₂)
    (h : refBound cells bound = some (.ok (cell, direct)))
    (ev₁ : bound.eval ⟨width, e₁, o₁⟩ st₁ = some (.value w₁ st₁'))
    (ev₂ : bound.eval ⟨width, e₂, o₂⟩ st₂ = some (.value w₂ st₂')) :
    ∀ a₁ a₂ s₁ s₂ n₁ n₂, w₁ = .slice a₁ s₁ n₁ → w₂ = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro a₁ a₂ s₁ s₂ n₁ n₂ hw₁ hw₂; subst hw₁ hw₂
  match bound with
  | .borrow .. =>
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ev₁; cases e
  | .slice _ p lo hi =>
    obtain ⟨_, _, ⟨llo, hlo, hlo0⟩, ⟨lhi, hhi, hhi0⟩, -⟩ := refBound_slice_ok h
    have hsig := congrArg (Option.map (·.signal)) ev₁
    have hsig' := congrArg (Option.map (·.signal)) ev₂
    rw [slice_signal] at hsig hsig'; dsimp only at hsig hsig'
    rw [rel.atom_scalar hlo hlo0, rel.atom_scalar hhi hhi0] at hsig
    cases hr₁ : p.resolve width st₁ <;> rw [hr₁] at hsig; · cases hsig
    cases hr₂ : p.resolve width st₂ <;> rw [hr₂] at hsig'; · cases hsig'
    cases ha : lo.evalScalar width st₂.cells .usize <;> rw [ha] at hsig hsig'; · cases hsig'
    cases hb : hi.evalScalar width st₂.cells .usize <;> rw [hb] at hsig hsig'; · cases hsig'
    dsimp only [sliceSignal] at hsig hsig'
    split at hsig <;> try cases hsig
    all_goals split at hsig <;> cases hsig
    all_goals split at hsig' <;> try cases hsig'
    all_goals split at hsig' <;> cases hsig'; rfl
  | .atom (.var idx) =>
    obtain ⟨-, -⟩ := refBound_var_cell h
    obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁;
    obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
    cases e₁; cases e₂; exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
  | .read (.var idx) =>
    obtain ⟨-, -⟩ := refBound_var_cell h
    simp only [Exp.eval] at ev₁ ev₂
    split at ev₁ <;> try cases ev₁
    rename_i path₁ hp₁
    split at ev₂ <;> try cases ev₂
    rename_i path₂ hp₂
    simp only [Place.resolve] at hp₁ hp₂
    split at hp₁ <;> cases hp₁
    split at hp₂ <;> cases hp₂
    obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
    cases e₁; cases e₂; rw [get_var ‹_›] at hv₁; rw [get_var ‹_›] at hv₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..) |
    .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

private theorem refBound_ref {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)}
    (h : refBound cells bound = some (.ok (cell, direct))) : cell.ref = true := by
  match bound with
  | .borrow _ p =>
    obtain ⟨l, _, h⟩ := bind_eq_ok (Option.some.inj h); split at h <;> cases h; rfl
  | .slice _ p lo hi =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := refBound_slice_ok h; rfl
  | .atom (.var idx) => exact (refBound_var_cell h).2
  | .read (.var idx) => exact (refBound_var_cell h).2
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..) |
    .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

private theorem letIn_lock (envOk : EnvLabelled scope.labels env) {ty : Ty} {bound body : Exp}
    (okBound : LockOk scope env width o₁ o₂ bound) (okBody : LockOk scope env width o₁ o₂ body) :
    LockOk scope env width o₁ o₂ (.letIn ty bound body) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  rcases check_letIn h with ⟨cell, direct, hl, hb⟩ | ⟨-, b, targetTree, o, hb, raised, ho, rfl⟩
  · obtain ⟨w₁, rfl, top₁⟩ := refBound_run hl rel.holds₁.tick hx₁
    obtain ⟨w₂, rfl, top₂⟩ := refBound_run hl rel.holds₂.tick hx₂
    have sameRef : cell.ref = true → cell.label.allSecret = false → w₁ = w₂ := fun _ nas => by
      have h' :=
        rel.tick.refBound_eq_view (width := width) (o₁ := o₁) (o₂ := o₂) (e₁ := env o₁) (e₂ :=
          env o₂) hl nas
      rw [hx₁, hx₂] at h'; simpa [Outcome.value] using h'
    have sameVal : cell.ref = false → ValAgree cell.label w₁ w₂ := fun nr =>
      absurd (refBound_ref hl) (by simp [nr])
    rcases ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, -⟩
    · rcases ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, -⟩
      · cases s₁; cases s₂
        obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
        obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
        exact
          (okBody _ _ _ _ _ _ hb
              (rel.tick.tick.push top₁ top₂ sameRef sameVal (rel.tick.refBound_sliceLen hl hx₁ hx₂))
              (typed_letIn_body typed₁ hx₁) (typed_letIn_body typed₂ hx₂)
              (fun sym sig m => calls sym sig (List.mem_append_right _ m)) ey₁ ey₂).pop
      · simp [Outcome.value, Signal.early] at e₂
    · simp [Outcome.value, Signal.early] at e₁
  · have first :=
      okBound _ _ _ _ _ _ hb rel.tick (fun x m => typed₁ x (.tail _ (List.mem_append_left _ m)))
        (fun x m => typed₂ x (.tail _ (List.mem_append_left _ m)))
        (fun sym sig m => calls sym sig (List.mem_append_left _ m)) hx₁ hx₂
    have free₁ := (run envOk hb rel.holds₁.tick hx₁).free
    have free₂ := (run envOk hb rel.holds₂.tick hx₂).free
    have conf :
      b.exit = true →
        ∀ {o' : Oracle} {x : Outcome} {v : Val} {r : Outcome},
          Holds cells x.state →
            x.signal.free = true →
            x.signal = .normal v →
            (body.eval ⟨width, env o', o'⟩ (x.state.push v)).map Outcome.pop = some r →
            Holds cells r.state ∧ Keeps cells x.state r.state :=
      fun be _ _ v _ h free sig k => by
      obtain ⟨r', ev, rfl⟩ := Option.map_eq_some_iff.mp k
      have ran :=
        (run envOk (by simpa [be] using ho)
            (h.push (c := ⟨targetTree, false⟩) ⟨fun _ => by simpa [sig, Signal.free] using free, nofun⟩)
            ev).pop
      exact ⟨ran.holds, ran.keeps rfl⟩
    refine
      lock_then (k₁ := fun v st => (body.eval ⟨width, env o₁, o₁⟩ (st.push v)).map Outcome.pop)
        (k₂ := fun v st => (body.eval ⟨width, env o₂, o₂⟩ (st.push v)).map Outcome.pop) first
        (by simp_all [Out.at]) (fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_)
        (fun be _ s k => conf be first.rel.holds₁ free₁ s k)
        (fun be _ s k => conf be first.rel.holds₂ free₂ s k) ev₁ ev₂
    cases be : b.exit
    · obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
      have same : ValAgree targetTree v₁ v₂ := by
        have h' := first.agree be; rw [s₁, s₂] at h'
        exact raised v₁ v₂ h'
      exact
        (okBody _ _ _ _ _ _ (by simpa [be] using ho)
              (first.rel.push_free (by simpa [s₁, Signal.free] using free₁)
                (by simpa [s₂, Signal.free] using free₂) same)
              (typed_letIn_body typed₁
                (by
                  cases x₁; cases s₁; exact hx₁))
              (typed_letIn_body typed₂
                (by
                  cases x₂; cases s₂; exact hx₂))
              (fun sym sig m => calls sym sig (List.mem_append_right _ m)) ey₁ ey₂).pop.mono_at
          (fun e => (Bool.or_eq_false_iff.mp e).2) (fun _ _ _ h => h)
    · exact
        lock_keeps first.rel (conf be first.rel.holds₁ free₁ s₁ k₁)
          (conf be first.rel.holds₂ free₂ s₂ k₂) (by simp [Out.at])

/-! ## Terms that branch -/

/-- **Two runs of a term on a secret lock**: a term that the check also accepts under a secret
program counter, with the same early exits, is confined in both runs. -/
private theorem lock_raised (envOk : EnvLabelled scope.labels env) {cells : List Cell} {e : Exp}
    {out out' : Out} {st₁ st₂ : State} {r₁ r₂ : Outcome} (rel : Rel scope.labels cells st₁ st₂)
    (h : check scope cells true e = .ok out') (exit : out'.exit = out.exit)
    (ev₁ : e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁)
    (ev₂ : e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂)
    (value :
      out.exit = false → ∀ v₁ v₂,
        r₁.signal = .normal v₁ → r₂.signal = .normal v₂ → ValAgree out.tree v₁ v₂) :
    Lock scope cells out r₁ r₂ :=
  lock_secret rel
    ((run envOk h rel.holds₁ ev₁).sub (fun _ => Keeps.refl _ _) id fun _ x => exit ▸ x)
    ((run envOk h rel.holds₂ ev₂).sub (fun _ => Keeps.refl _ _) id fun _ x => exit ▸ x) value

private theorem ite_lock (envOk : EnvLabelled scope.labels env) {c : Atom} {t f : Exp}
    (okThen : LockOk scope env width o₁ o₂ t) (okElse : LockOk scope env width o₁ o₂ f) :
    LockOk scope env width o₁ o₂ (.ite c t f) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨lct, ot, of, hc, ht, hf, hout⟩ := check_ite h
  cases hsec : lct.isSecret
  · -- a public condition: both runs take the same branch
    simp only [Exp.eval] at ev₁ ev₂; have sc := rel.atom_scalar (width := width) (ty := .bool) hc hsec
    rw [sc] at ev₁; subst hout; split at ev₂ <;> try cases ev₂
    · rename_i hv; simp only [hv, hsec] at ev₁ ht
      exact
        (okThen _ _ _ _ _ _ (by simpa [hsec] using ht) rel.tick
              (fun _ m =>
                typed₁ _
                  (by
                    dsimp only [visits]; rw [sc, hv]; exact .tail _ m))
              (fun _ m =>
                typed₂ _
                  (by
                    dsimp only [visits]; rw [hv]; exact .tail _ m))
              (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ev₁ ev₂).mono_at
          (fun e => (Bool.or_eq_false_iff.mp e).1)
          (fun _ v₁ v₂ h => by
            rw [hsec, LabelTree.raise_false]
            exact ValAgree.mono (LabelTree.le_join_left ot.tree of.tree) h)
    · rename_i hv; simp only [hv, hsec] at ev₁ hf
      exact
        (okElse _ _ _ _ _ _ (by simpa [hsec] using hf) rel.tick
              (fun _ m =>
                typed₁ _
                  (by
                    dsimp only [visits]; rw [sc, hv]; exact .tail _ m))
              (fun _ m =>
                typed₂ _
                  (by
                    dsimp only [visits]; rw [hv]; exact .tail _ m))
              (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ev₁ ev₂).mono_at
          (fun e => (Bool.or_eq_false_iff.mp e).2)
          (fun _ v₁ v₂ h => by
            rw [hsec, LabelTree.raise_false]
            exact ValAgree.mono (LabelTree.le_join_right ot.tree of.tree) h)
  · simp only [Bool.false_or, hsec] at ht hf; subst hout
    exact
      lock_raised envOk rel (out' := .at true ((ot.tree.join of.tree).raise true) (ot.exit || of.exit))
        (by
          simp only [check, hc, hsec, Bool.true_or, ht, hf, bind, Except.bind, pure, Except.pure])
        rfl ev₁ ev₂ (fun _ _ _ _ _ =>
          ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ hsec)))

private theorem switch_lock (envOk : EnvLabelled scope.labels env) {a : Atom} {cases : List Nat}
    {arms : ExpList} {dflt : Exp} (okArms : ArmsLockOk scope env width o₁ o₂ arms)
    (okDflt : LockOk scope env width o₁ o₂ dflt) :
    LockOk scope env width o₁ o₂ (.switch a cases arms dflt) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨lat, oa, od, ha, harms, hd, hout⟩ := check_switch h
  cases hsec : lat.isSecret
  · -- a public scrutinee: both runs take the same arm
    simp only [Exp.eval] at ev₁ ev₂; have sc := rel.atom_nat (width := width) ha hsec
    rw [sc] at ev₁; subst hout; split at ev₂ <;> try cases ev₂
    rename_i n hn; simp only [hn] at ev₁; split at ev₂
    · rename_i k hk; simp only [hk, hsec] at ev₁ harms
      exact
        (okArms _ _ _ _ _ _ _ (by simpa [hsec] using harms) rel.tick
              (fun _ m =>
                typed₁ _
                  (by
                    dsimp only [visits]; rw [sc, hn]; dsimp only; rw [hk]; exact .tail _ m))
              (fun _ m =>
                typed₂ _
                  (by
                    dsimp only [visits]; rw [hn]; dsimp only; rw [hk]; exact .tail _ m))
              (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ev₁ ev₂).mono_at
          (fun e => (Bool.or_eq_false_iff.mp e).1)
          (fun _ v₁ v₂ h => by
            rw [hsec, LabelTree.raise_false]
            exact ValAgree.mono (LabelTree.le_join_left oa.tree od.tree) h)
    · rename_i hk; simp only [hk, hsec] at ev₁ hd
      exact
        (okDflt _ _ _ _ _ _ (by simpa [hsec] using hd) rel.tick
              (fun _ m =>
                typed₁ _
                  (by
                    dsimp only [visits]; rw [sc, hn]; dsimp only; rw [hk]; exact .tail _ m))
              (fun _ m =>
                typed₂ _
                  (by
                    dsimp only [visits]; rw [hn]; dsimp only; rw [hk]; exact .tail _ m))
              (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ev₁ ev₂).mono_at
          (fun e => (Bool.or_eq_false_iff.mp e).2)
          (fun _ v₁ v₂ h => by
            rw [hsec, LabelTree.raise_false]
            exact ValAgree.mono (LabelTree.le_join_right oa.tree od.tree) h)
  · simp only [Bool.false_or, hsec] at harms hd; subst hout
    exact
      lock_raised envOk rel (out' := .at true ((oa.tree.join od.tree).raise true) (oa.exit || od.exit))
        (by
          simp only [check, ha, hsec, Bool.true_or, harms, hd, bind, Except.bind, pure, Except.pure])
        rfl ev₁ ev₂ (fun _ _ _ _ _ =>
          ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ hsec)))

private theorem matchEnum_lock (envOk : EnvLabelled scope.labels env) {p : Place} {arms : ExpList}
    (okArms : ArmsLockOk scope env width o₁ o₂ arms) :
    LockOk scope env width o₁ o₂ (.matchEnum p arms) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨l, o, hl, ho, hout⟩ := check_matchEnum h
  cases inner : (l.tree.isSecret || l.index)
  · simp only [Bool.or_eq_false_iff] at inner; simp only [Exp.eval] at ev₁ ev₂
    have nas : l.tree.allSecret = false := LabelTree.not_allSecret_of_not_isSecret inner.1
    have hr := rel.resolve_eq (width := width) hl nas inner.2; rw [hr] at ev₁; subst hout
    split at ev₂ <;> try cases ev₂
    rename_i path hp; simp only [hp] at ev₁; have hp₁ : p.resolve width st₁ = some path := hr ▸ hp
    have hget := rel.lies hl inner.1 hp₁; rw [hget] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i tag payload got; simp only [got] at ev₁
    obtain ⟨y₁, ey₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨y₂, ey₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    have free : refFree payload = true := by
      simpa [pointsBelow] using rel.holds₂.get_free (rel.holds₂.resolve hl hp) got
    exact
      (okArms _ _ _ _ _ _ _ (by simpa [inner] using ho)
            (rel.tick.push_free free free (ValAgree.refl _ _))
            (fun _ m =>
              typed₁ _
                (by
                  dsimp only [visits]; rw [hp₁]; dsimp only; rw [hget, got]; exact .tail _ m))
            (fun _ m =>
              typed₂ _
                (by
                  dsimp only [visits]; rw [hp]; dsimp only; rw [got]; exact .tail _ m))
            calls ey₁ ey₂).pop.mono_at
        id (fun _ v₁ v₂ h => by
          simpa [inner.1, inner.2, LabelTree.raise_false] using h)
  · simp only [Bool.false_or, inner] at ho; subst hout
    exact
      lock_raised envOk rel (out' := .at true (o.tree.raise true) o.exit)
        (by
          simp only [check, hl, Bool.true_or, ho, unbind, bind, Except.bind, pure, Except.pure])
        rfl ev₁ ev₂ (fun _ _ _ _ _ =>
          ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ inner)))

private theorem cons_lock {e : Exp} {es : ExpList} (okArm : LockOk scope env width o₁ o₂ e)
    (okRest : ArmsLockOk scope env width o₁ o₂ es) :
    ArmsLockOk scope env width o₁ o₂ (.cons e es) := by
  intro cells out k st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨o, os, ho, hos, rfl⟩ := checkArms_cons h
  cases k with
  | zero =>
    exact
      (okArm _ _ _ _ _ _ ho rel typed₁ typed₂ (fun s g m => calls s g (List.mem_append_left _ m))
            ev₁ ev₂).mono
        (by simp_all) (fun _ _ _ h => ValAgree.mono (LabelTree.le_join_left o.tree os.tree) h)
  | succ k =>
    exact
      (okRest _ _ _ _ _ _ _ hos rel typed₁ typed₂
            (fun s g m => calls s g (List.mem_append_right _ m)) ev₁ ev₂).mono
        (by simp_all) (fun _ _ _ h => ValAgree.mono (LabelTree.le_join_right o.tree os.tree) h)

/-! ## Loops -/

/-- Whether a loop goes on after an iteration that ends with a signal: after a normal end or
`continue`. -/
private def _root_.Millipede.Core.Signal.goesOn : Signal → Bool
  | .normal _ | .cont => true
  | .brk | .ret _ => false

/-- The signal a loop leaves with after an iteration that stops it with a signal. -/
private def _root_.Millipede.Core.Signal.leave : Signal → Signal
  | .brk => .normal .unit
  | s => s

/-- An iteration of a loop either goes on to the rest of the iterations or stops the loop. -/
private theorem iterate_succ {body : Nat → State → Option Outcome} {count counter : Nat} {st : State}
    {r : Outcome} (ev : Exp.iterate body (count + 1) counter st = some r) :
    ∃ y,
      body counter st = some y ∧
        (y.signal.goesOn = true ∧ Exp.iterate body count (counter + 1) y.state = some r ∨
          y.signal.goesOn = false ∧ r = ⟨y.signal.leave, y.state⟩) := by
  simp only [Exp.iterate] at ev
  split at ev
  case' h_1 | h_2 => exact ⟨_, ‹_›, .inl ⟨rfl, ev⟩⟩
  case' h_3 | h_4 =>
    cases ev; exact ⟨_, ‹_›, .inr ⟨rfl, rfl⟩⟩
  cases ev

/-- A loop finishes normally only with `()`. -/
private theorem iterate_unit {body : Nat → State → Option Outcome} :
    ∀ {count counter : Nat} {st : State} {r : Outcome} {v : Val},
      Exp.iterate body count counter st = some r → r.signal = .normal v → v = .unit
  | 0, _, _, _, _, ev, sig => by
    cases ev; cases sig; rfl
  | _ + 1, _, _, _, _, ev, sig => by
    obtain ⟨y, -, ⟨-, it⟩ | ⟨stop, rfl⟩⟩ := iterate_succ ev
    · exact iterate_unit it sig
    · revert stop sig; cases y.signal <;> simp [Signal.goesOn, Signal.leave, eq_comm]

private theorem loop_unit {ctx : Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {st : State}
    {r : Outcome} {v : Val} (ev : (Exp.loop ty lo hi limit body).eval ctx st = some r)
    (sig : r.signal = .normal v) : v = .unit := by
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact iterate_unit ev sig
  · cases ev

private theorem Agree.goesOn {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal} (h : Agree scope v s₁ s₂) :
    s₁.goesOn = s₂.goesOn := by cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn]

private theorem Agree.leave {scope : Scope} {s₁ s₂ : Signal} (h : Agree scope (.leaf true) s₁ s₂)
    (stop : s₁.goesOn = false) : Agree scope (.leaf false) s₁.leave s₂.leave := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn, Signal.leave]
  exact ValAgree.refl _ _

private theorem visitIterate_tail {α : Type} {V : Nat → State → List α} {P : α → Prop}
    {B : Nat → State → Option Outcome} {count counter : Nat} {s : State} {y : Outcome}
    (h : ∀ v ∈ visitIterate V B (count + 1) counter s, P v) (hb : B counter s = some y)
    (go : y.signal.goesOn = true) : ∀ v ∈ visitIterate V B count (counter + 1) y.state, P v :=
  fun v mv => by
  apply h v
  obtain ⟨sig, st'⟩ := y
  cases sig <;> simp_all [Signal.goesOn, visitIterate]

/-- **Two runs of the same iterations lock**: iterations of two loop bodies that lock, from
related stores, lock. An iteration that stops one loop only may leave early under a secret
program counter, which `x` says, and then the other loop's remaining iterations are confined. -/
private theorem iterate_lock {cells : List Cell} {x : Bool} {oc : Out} {V₁ V₂ : Nat → State → List Visit}
    {P₁ P₂ : Visit → Prop} {B₁ B₂ : Nat → State → Option Outcome}
    (step :
      ∀ i s₁ s₂ r₁ r₂,
        Rel scope.labels cells s₁ s₂ →
          (∀ v ∈ V₁ i s₁, P₁ v) →
          (∀ v ∈ V₂ i s₂, P₂ v) →
          B₁ i s₁ = some r₁ →
          B₂ i s₂ = some r₂ →
          Rel scope.labels cells r₁.state r₂.state ∧
            (x = false → Agree scope (.leaf true) r₁.signal r₂.signal))
    (conf₁ : x = true → ∀ i s r, Holds cells s → B₁ i s = some r → Ran cells true oc s r)
    (conf₂ : x = true → ∀ i s r, Holds cells s → B₂ i s = some r → Ran cells true oc s r) :
    ∀ (count counter : Nat) (s₁ s₂ : State) (r₁ r₂ : Outcome),
      Rel scope.labels cells s₁ s₂ →
        (∀ v ∈ visitIterate V₁ B₁ count counter s₁, P₁ v) →
        (∀ v ∈ visitIterate V₂ B₂ count counter s₂, P₂ v) →
        Exp.iterate B₁ count counter s₁ = some r₁ →
        Exp.iterate B₂ count counter s₂ = some r₂ → Lock scope cells (.at false (.leaf false) x) r₁ r₂
  | 0, _, _, _, _, _, rel, _, _, ev₁, ev₂ => by
    cases ev₁; cases ev₂
    exact ⟨rel, fun _ => by simp only [Out.at, Agree]; exact ValAgree.refl _ _⟩
  | count + 1, counter, s₁, s₂, r₁, r₂, rel, p₁, p₂, ev₁, ev₂ => by
    obtain ⟨y₁, hy₁, e₁⟩ := iterate_succ ev₁; obtain ⟨y₂, hy₂, e₂⟩ := iterate_succ ev₂
    obtain ⟨rel', ag⟩ :=
      step _ _ _ _ _ rel (fun v mv => p₁ v (by simp [visitIterate, mv]))
        (fun v mv => p₂ v (by simp [visitIterate, mv])) hy₁ hy₂
    have rest :
      x = true →
        ∀ {B : Nat → State → Option Outcome} {y r : Outcome},
          (x = true → ∀ i s r, Holds cells s → B i s = some r → Ran cells true oc s r) →
            Holds cells y.state →
            Exp.iterate B count (counter + 1) y.state = some r →
            Holds cells r.state ∧ Keeps cells y.state r.state :=
      fun xe _ _ _ conf h ev =>
      let ran := iterate_ran (conf xe) _ _ _ _ h ev;
      ⟨ran.holds, ran.keeps rfl⟩
    rcases e₁ with ⟨g₁, it₁⟩ | ⟨g₁, rfl⟩ <;> rcases e₂ with ⟨g₂, it₂⟩ | ⟨g₂, rfl⟩
    · exact
        iterate_lock step conf₁ conf₂ count (counter + 1) _ _ _ _ rel' (visitIterate_tail p₁ hy₁ g₁)
          (visitIterate_tail p₂ hy₂ g₂) it₁ it₂
    all_goals cases xe : x
    all_goals try (have := (ag xe).goesOn; simp_all; done)
    · exact
        lock_keeps rel' (rest xe conf₁ rel'.holds₁ it₁) ⟨rel'.holds₂, Keeps.refl _ _⟩
          (by simp [Out.at])
    · exact
        lock_keeps rel' ⟨rel'.holds₁, Keeps.refl _ _⟩ (rest xe conf₂ rel'.holds₂ it₂)
          (by simp [Out.at])
    · exact ⟨rel', fun _ => by simpa [Out.at, xe, LabelTree.raise_false, Agree] using (ag xe).leave g₁⟩
    · exact ⟨rel', fun e => by simp [Out.at] at e⟩

/-- How a loop runs its body, given the counter's value and the state. -/
private abbrev loopBody (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) : Option Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

private theorem loop_lock (envOk : EnvLabelled scope.labels env) {ty : Scalar} {lo hi : Atom} {limit : Nat}
    {body : Exp} (okBody : LockOk scope env width o₁ o₂ body) :
    LockOk scope env width o₁ o₂ (.loop ty lo hi limit body) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  obtain ⟨llo, lhi, o, hll, hlh, ho, alt⟩ := check_loop h
  cases inner : (llo.isSecret || lhi.isSecret)
  · obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp inner
    simp only [Exp.eval] at ev₁ ev₂
    have scl := rel.atom_scalar (width := width) (ty := ty) hll hlo
    have sch := rel.atom_scalar (width := width) (ty := ty) hlh hhi
    rw [scl, sch] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i l u hl hu; simp only [hl, hu] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i fits; simp only [fits, ite_true] at ev₁
    have step :
      ∀ i s₁ s₂ r₁ r₂,
        Rel scope.labels cells s₁ s₂ →
          (∀ v ∈ visits ⟨width, env o₁, o₁⟩ body (s₁.push (.scalar ty i)),
            Typed ⟨width, env o₁, o₁⟩ v) →
          (∀ v ∈ visits ⟨width, env o₂, o₂⟩ body (s₂.push (.scalar ty i)),
            Typed ⟨width, env o₂, o₂⟩ v) →
          loopBody ⟨width, env o₁, o₁⟩ ty body i s₁ = some r₁ →
          loopBody ⟨width, env o₂, o₂⟩ ty body i s₂ = some r₂ → Lock scope cells o r₁ r₂ :=
      fun i _ _ _ _ rel v₁ v₂ k₁ k₂ => by
      obtain ⟨_, ey₁, rfl⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨_, ey₂, rfl⟩ := Option.map_eq_some_iff.mp k₂
      exact
        (okBody _ _ _ _ _ _ (by simpa [inner] using ho) (rel.push_free rfl rfl (ValAgree.refl _ _))
            v₁ v₂ calls ey₁ ey₂).pop
    have vis₁ :
      ∀
        v ∈
          visitIterate (fun i s => visits ⟨width, env o₁, o₁⟩ body (s.push (.scalar ty i)))
            (loopBody ⟨width, env o₁, o₁⟩ ty body) (u - l) l st₁.tick,
        Typed ⟨width, env o₁, o₁⟩ v :=
      fun v mv =>
      typed₁ v
        (by
          dsimp only [visits]; rw [scl, hl, sch, hu]; simp only [fits, ite_true]; exact .tail _ mv)
    have vis₂ :
      ∀
        v ∈
          visitIterate (fun i s => visits ⟨width, env o₂, o₂⟩ body (s.push (.scalar ty i)))
            (loopBody ⟨width, env o₂, o₂⟩ ty body) (u - l) l st₂.tick,
        Typed ⟨width, env o₂, o₂⟩ v :=
      fun v mv =>
      typed₂ v
        (by
          dsimp only [visits]; rw [hl, hu]; simp only [fits, ite_true]; exact .tail _ mv)
    rcases alt with ⟨rfl, quiet⟩ | ⟨-, o', ho', rfl⟩
    · exact
        iterate_lock (oc := o)
          (fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ =>
            ⟨(step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).rel, fun e =>
              ((step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).agree e).mono
                (fun _ _ _ => ValAgree.of_allSecret rfl)⟩)
          (fun e => by simp [quiet inner] at e) (fun e => by simp [quiet inner] at e) _ _ _ _ _ _
          rel.tick vis₁ vis₂ ev₁ ev₂
    · have conf :
        ∀ {o'' : Oracle} i s r,
          Holds cells s →
            loopBody ⟨width, env o'', o''⟩ ty body i s = some r → Ran cells true o' s r :=
        fun _ _ _ h k => by
        obtain ⟨_, ey, rfl⟩ := Option.map_eq_some_iff.mp k
        exact (run envOk ho' (h.push (c := ⟨.leaf true, false⟩) ⟨fun _ => rfl, nofun⟩) ey).pop
      refine
        iterate_lock (oc := o')
          (fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ =>
            ⟨(step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).rel, fun e => ?_⟩)
          (fun _ => conf) (fun _ => conf) _ _ _ _ _ _ rel.tick vis₁ vis₂ ev₁ ev₂
      obtain ⟨_, h₁⟩ := (conf i s₁ r₁ rel.holds₁ k₁).normal e
      obtain ⟨_, h₂⟩ := (conf i s₂ r₂ rel.holds₂ k₂).normal e
      rw [h₁, h₂]; exact ValAgree.of_allSecret rfl
  · have ho' : check scope (⟨.leaf true, false⟩ :: cells) true body = .ok o := by
      simpa [inner] using ho
    rcases alt with ⟨rfl, -⟩ | ⟨off, -⟩
    · exact
        lock_raised envOk rel (out' := .at true (.leaf false) o.exit)
          (by
            simp only [check, hll, hlh, Bool.true_or, ho', unbind, bind, Except.bind,
              pure, Except.pure, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false])
          rfl ev₁ ev₂ fun _ v₁ v₂ h₁ h₂ => by
            rw [loop_unit ev₁ h₁, loop_unit ev₂ h₂]; exact ValAgree.refl _ _
    · simp [inner] at off

/-! ## Calls -/

/-- The labels of a call of `callee`, whose labels are `own`, with parameter types `tys` at the
instantiation `inst`: its parameters', its final values' as `finalLabels` gives them, its
result's, and which parameters are slices. -/
@[expose] public def callLabels (callee : Callee) (own : FnLabels) (tys : List Ty) (inst : Nat → Bool) :
    CallLabels :=
  ⟨own.paramTreesList.map (·.at inst), finalLabels callee own tys inst, own.resTree.at inst, own.slices⟩

/-- Every extern call noninterferes for the labels the check gives it, when the extern's labels
name no label variable, give each parameter a label and say which parameters are slices. Each
final value has the label of its parameter joined with the result's. This is a `Prop`. -/
@[expose] public def ExternsNoninterfere (width : Width) (labels : Callee → Option FnLabels) : Prop :=
  ∀ (name : ExternName) (sig : Sig) (own : FnLabels) (inst : Nat → Bool),
    labels (calleeOf name) = some own →
      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
        (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
        (own.resTree == .leaf own.result)) = true →
      own.paramTreesList.length = sig.params.length →
      slicesFit own.slices sig.params = true →
      Noninterferes labels sig.params (callLabels (calleeOf name) own sig.params inst)
        (fun o => (⟨width, fun _ _ _ => none, o⟩ : Ctx).callExtern name sig) width

/-- A callee the check accepts noninterferes for the labels of the call: a function by the
hypothesis for its call site, and an extern by `ExternsNoninterfere`. -/
private theorem callee_noninterferes (ext : ExternsNoninterfere width scope.labels) {callee : Callee}
    {own : FnLabels} {sig : Sig} (inst : Nat → Bool) (hown : scope.labels callee = some own)
    (fnOk :
      ∀ sym,
        callee = .fn sym →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width)
    (fixed :
      (∀ sym, callee = .fn sym → False) →
        (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
          (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
          (own.resTree == .leaf own.result)) = true)
    (len : own.paramTreesList.length = sig.params.length)
    (slices : slicesFit own.slices sig.params = true) :
    Noninterferes scope.labels sig.params (callLabels callee own sig.params inst)
      (fun o => (⟨width, env o, o⟩ : Ctx).call callee sig) width := by
  cases callee with
  | fn sym => exact fnOk sym rfl
  | externC sym => exact ext (.cfn sym) sig own inst hown (fixed nofun) len slices
  | syscall n => exact ext (.syscall n) sig own inst hown (fixed nofun) len slices

/-- What a callee gives back holds no reference. -/
private theorem call_free (envOk : EnvLabelled scope.labels env) {o : Oracle} {callee : Callee} {sig : Sig}
    {passed : List Val} {w : World} {res : CallResult} (free : ∀ v ∈ passed, refFree v = true)
    (hc : (⟨width, env o, o⟩ : Ctx).call callee sig passed w = some res) :
    ∀ f ∈ res.finals, refFree f = true := by
  cases callee with
  | fn sym => exact (envOk.refFree sym o passed w res free hc).2
  | externC _
  | syscall _ => exact (callExtern_refFree (by simpa only [Ctx.call] using hc)).2

public theorem PublicAgree.head {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) :
    ValAgree l v₁ v₂ :=
  h.2 0 l rfl v₁ v₂ rfl rfl

public theorem PublicAgree.tail {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) :
    PublicAgree ls vs₁ vs₂ :=
  ⟨by simpa using h.1, fun k t ht v₁ v₂ h₁ h₂ =>
    h.2 (k + 1) t (by simpa using ht) v₁ v₂ (by simpa using h₁) (by simpa using h₂)⟩

private theorem passArgs_at {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed →
        vals.length = tys.length ∧
          passed.length = tys.length ∧
          ∀ (i : Nat) (ty : Ty) (v : Val),
            tys[i]? = some ty → vals[i]? = some v → passed[i]? = st.passArg ty v
  | [], [], _, h => by
    simp [State.passArgs] at h; subst h; simp
  | _ :: _, _ :: _, _, h => by
    simp only [State.passArgs] at h; split at h <;> cases h
    rename_i _ _ hh hl; obtain ⟨l₁, l₂, rest⟩ := passArgs_at hl
    refine ⟨by simp [l₁], by simp [l₂], fun i t u ht hu => ?_⟩
    cases i with
    | zero =>
      simp at ht hu; subst ht hu; simp [hh]
    | succ i => simpa using rest i t u (by simpa using ht) (by simpa using hu)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

private theorem argLabels_length {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by
    simp only [argLabels] at h; cases h; rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h; obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h; cases h; simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem flowsAll_getElem :
    ∀ {ls ps : List LabelTree} {k : Nat} {p : LabelTree},
      flowsAll ls ps = true → ps[k]? = some p → ∃ l, ls[k]? = some l ∧ LabelTree.le l p = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: _, p :: _, k, _, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp at hp; subst hp; exact ⟨l, rfl, h.1⟩
    | succ _ => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

private theorem flowsAll_length :
    ∀ {ls ps : List LabelTree}, flowsAll ls ps = true → ls.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [flowsAll, Bool.and_eq_true] at h; simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

/-- Two related runs give an argument whose label is not all-secret (when by-ref) or has no
secret part (when by-val) the same value. -/
private theorem Rel.arg_eq_of_not_allSecret {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {ty : Ty} {a : Atom} {l : LabelTree} (rel : Rel labels cells st₁ st₂)
    (h : argLabel cells ty a = .ok l) (byRef : ty.isByRef = true) (nas : l.allSecret = false) :
    a.eval width st₁.cells = a.eval width st₂.cells := by
  cases a with
  | var idx =>
    obtain ⟨c, hc, ref, rfl⟩ := argLabel_var byRef h
    exact (rel.same idx c hc).1 ref nas
  | _ => simp [argLabel, byRef, refuse] at h

private theorem Rel.args_same {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {tys : List Ty} {args : List Atom} {vals₁ vals₂ : List Val}
    {ls : List LabelTree}
    (rel : Rel labels cells st₁ st₂) (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hls : argLabels cells tys args = .ok ls) {i : Nat} {ty : Ty} {v₁ v₂ : Val}
    (hty : tys[i]? = some ty) (h₁ : vals₁[i]? = some v₁) (h₂ : vals₂[i]? = some v₂) :
    ∃ a l,
      args[i]? = some a ∧
        a.eval width st₁.cells = some v₁ ∧
        a.eval width st₂.cells = some v₂ ∧
        ls[i]? = some l ∧
        argLabel cells ty a = .ok l ∧
        (ty.isByRef = true →
          ∃ p₁ p₂,
            v₁.target = some p₁ ∧ v₂.target = some p₂ ∧ LiesIn cells p₁ l ∧ LiesIn cells p₂ l) ∧
        (ty.isByRef = true → l.allSecret = false → v₁ = v₂) ∧
        (ty.isByRef = false → ValAgree l v₁ v₂) := by
  obtain ⟨a, l, ha, e₁, hl, hal, r₁, _⟩ := rel.holds₁.args hv₁ hls i ty v₁ hty h₁
  obtain ⟨a', l', ha', e₂, hl', -, r₂, _⟩ := rel.holds₂.args hv₂ hls i ty v₂ hty h₂
  rw [ha, Option.some.injEq] at ha'; subst ha'; rw [hl, Option.some.injEq] at hl'; subst hl'
  exact
    ⟨a, l, ha, e₁, e₂, hl, hal, fun hr =>
      let ⟨p₁, tc₁, t₁, lt₁, lb₁, tr₁, tl₁⟩ := r₁ hr
      let ⟨p₂, tc₂, t₂, lt₂, lb₂, tr₂, tl₂⟩ := r₂ hr
      ⟨p₁, p₂, t₁, t₂, ⟨tc₁, lt₁, lb₁, tr₁, tl₁⟩, ⟨tc₂, lt₂, lb₂, tr₂, tl₂⟩⟩,
      fun hr nas => by
      rw [rel.arg_eq_of_not_allSecret hal hr nas, e₂, Option.some.injEq] at e₁; exact e₁.symm,
      fun nref => by
      simp only [argLabel, nref, Bool.false_eq_true, ite_false] at hal
      exact rel.atom_agree hal e₁ e₂⟩

/-- An argument whose evaluated value is a slice must have a `.leaf` label tree when checked by
`argLabel` and typed at the call site. -/
private theorem argLabel_slice_leaf {ctx : Ctx} {callee : Callee} {sig : Sig}
    {args : List Atom} {st : State} {vals : List Val} {cells : List Cell}
    {k : Nat} {ty : Ty} {a : Atom} {l : LabelTree} {v : Val} {a' : Path} {s' n' : Nat}
    (typed : Typed ctx ⟨.call callee sig args, st⟩)
    (hv : args.mapM (Atom.eval ctx.width st.cells) = some vals)
    (hty : sig.params[k]? = some ty) (hval : vals[k]? = some v) (hs : v = .slice a' s' n')
    (byRef : ty.isByRef = true) (hal : argLabel cells ty a = .ok l) : ∃ b, l = .leaf b := by
  cases a with
  | var idx =>
    simp only [argLabel, byRef, ite_true] at hal
    obtain ⟨l₀, _, hal'⟩ := bind_eq_ok hal
    cases ty with
    | slice _ _ =>
      cases l₀ with
      | leaf b => cases hal'; exact ⟨b, rfl⟩
      | node _ _ => simp only [refuse] at hal'; cases hal'
    | ref ex target => exact absurd (hs ▸ hval) (typed.call_not_ref_of_slice hv hty)
    | _ => simp [Ty.isByRef] at byRef
  | _ => simp only [argLabel, byRef, ite_true, refuse] at hal; cases hal

/-- Two related runs pass values that agree at `tree` for a reference or slice into a cell of
label `tree` (where a slice must have a `.leaf` label). -/
private theorem Rel.passArg_agree {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ : State} {ty : Ty} {v : Val} {path : Path} {tree : LabelTree}
    (rel : Rel labels cells st₁ st₂) (byRef : ty.isByRef = true) (points : v.target = some path)
    (lies : LiesIn cells path tree) (sliceLeaf : ∀ a s n, v = .slice a s n → ∃ b, tree = .leaf b) :
    ∀ w₁ w₂, st₁.passArg ty v = some w₁ → st₂.passArg ty v = some w₂ → ValAgree tree w₁ w₂ := by
  intro w₁ w₂ p₁ p₂
  cases v with
  | ref p =>
    simp only [Val.target, Option.some.injEq] at points; subst points
    simp only [State.passArg, byRef] at p₁ p₂
    exact rel.get_agree lies p₁ p₂
  | slice a s n =>
    simp only [Val.target, Option.some.injEq] at points; subst points
    obtain ⟨b, rfl⟩ := sliceLeaf a s n rfl
    cases b with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      simp only [State.passArg, byRef] at p₁ p₂
      rcases hg₁ : st₁.get a with _ | v₁ <;> rw [hg₁] at p₁ <;> try cases p₁
      cases v₁ <;> simp at p₁
      rcases hg₂ : st₂.get a with _ | v₂ <;> rw [hg₂] at p₂ <;> try cases p₂
      cases v₂ <;> simp at p₂
      have heq := rel.get_same lies rfl
      rw [hg₁, hg₂, Option.some.injEq, Val.agg.injEq] at heq
      subst heq; cases p₁; cases p₂; exact ValAgree.refl _ _
  | _ => simp [Val.target] at points

/-- **Public arguments are passed alike**: two related runs pass values that agree at each
parameter's label tree, since each argument's label tree flows to its parameter's. -/
private theorem Rel.passed_agree {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {callee : Callee} {sig : Sig} {args : List Atom} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {ls ps : List LabelTree} {ctx₂ : Ctx} (typed₂ : Typed ctx₂ ⟨.call callee sig args, st₂⟩)
    (hwidth₂ : ctx₂.width = width)
    (rel : Rel labels cells st₁ st₂) (hls : argLabels cells sig.params args = .ok ls)
    (flows : flowsAll ls ps = true) (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁) (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂) :
    PublicAgree ps passed₁ passed₂ := by
  obtain ⟨len₁, plen₁, at₁⟩ := passArgs_at hp₁; obtain ⟨len₂, plen₂, at₂⟩ := passArgs_at hp₂
  refine ⟨by rw [plen₁, plen₂], fun k t hk w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem flows hk
  have lt : k < sig.params.length := by
    rw [← argLabels_length hls]; exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < vals₂.length by omega)
  obtain ⟨a, l', ha, _, _, hl', hal, byRef, sameRef, sameVal⟩ :=
    rel.args_same hv₁ hv₂ hls hty h₁ h₂
  rw [hl, Option.some.injEq] at hl'; subst hl'
  rw [at₁ k _ _ hty h₁] at hw₁; rw [at₂ k _ _ hty h₂] at hw₂
  cases nas : t.allSecret
  · cases hb : sig.params[k].isByRef
    · simp only [State.passArg, hb] at hw₁ hw₂
      cases hw₁; cases hw₂
      exact ValAgree.mono fl (sameVal hb)
    · have nasL : l.allSecret = false := by
        cases h : l.allSecret
        · rfl
        · exfalso; have := LabelTree.allSecret_of_le h fl; rw [this] at nas; cases nas
      obtain ⟨p₁, p₂, t₁, t₂, lies₁, -⟩ := byRef hb
      rw [sameRef hb nasL] at t₁ hw₁
      exact ValAgree.mono fl
        (rel.passArg_agree hb t₁ lies₁
          (fun a' s' n' hs => argLabel_slice_leaf typed₂ (hwidth₂ ▸ hv₂) hty h₂ hs hb hal)
          w₁ w₂ hw₁ hw₂)
  · exact ValAgree.of_allSecret nas

/-- **Slices are passed alike in length**: two related runs pass arrays of the same length for
each slice parameter, because `Rel` gives every slice variable the same length in both runs and
each run's typed visit keeps the slice within its array. -/
private theorem Rel.passed_shape {labels : Callee → Option FnLabels} {cells : List Cell} {st₁ st₂ : State}
    {callee : Callee} {sig : Sig} {args : List Atom} {vals₁ vals₂ passed₁ passed₂ : List Val}
    {ls : List LabelTree} {ctx₁ ctx₂ : Ctx} (typed₁ : Typed ctx₁ ⟨.call callee sig args, st₁⟩)
    (typed₂ : Typed ctx₂ ⟨.call callee sig args, st₂⟩) (rel : Rel labels cells st₁ st₂)
    (hls : argLabels cells sig.params args = .ok ls)
    (hv₁ : args.mapM (Atom.eval width st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval width st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂) :
    ShapeAgree (sig.params.map Inline.isSlice) passed₁ passed₂ := by
  obtain ⟨len₁, -, at₁⟩ := passArgs_at hp₁; obtain ⟨len₂, -, at₂⟩ := passArgs_at hp₂
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, sig.params[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk; cases h : sig.params[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < sig.params.length := (List.getElem?_eq_some_iff.mp hty).1
  obtain ⟨v₁, h₁⟩ : ∃ v, vals₁[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v₂, h₂⟩ : ∃ v, vals₂[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a, _, ha, ev₁, ev₂, _, hal, -⟩ := rel.args_same hv₁ hv₂ hls hty h₁ h₂
  rw [at₁ k ty v₁ hty h₁] at g₁; rw [at₂ k ty v₂ hty h₂] at g₂
  cases a with
  | var idx =>
    simp only [Atom.eval] at ev₁ ev₂
    obtain ⟨a₁, s₁, n₁, rfl⟩ := typed₁.call_slice hty sl ha ev₁;
    obtain ⟨a₂, s₂, n₂, rfl⟩ := typed₂.call_slice hty sl ha ev₂
    have eqLen := rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ ev₁ ev₂
    obtain ⟨_, got₁, _⟩ := typed₁.within idx a₁ s₁ n₁ ev₁;
    obtain ⟨_, got₂, _⟩ := typed₂.within idx a₂ s₂ n₂ ev₂
    simp only [State.passArg, isRef, got₁, Option.some.injEq, Val.agg.injEq] at g₁
    simp only [State.passArg, isRef, got₂, Option.some.injEq, Val.agg.injEq] at g₂
    subst g₁ g₂; simp only [List.length_take, List.length_drop]; omega
  | _ => simp [argLabel, isRef, refuse] at hal

/-- Writing back final values that agree at `tree` through the same reference or slice into
two related stores keeps them related. -/
private theorem Rel.writeArg_agree {labels : Callee → Option FnLabels} {cells : List Cell}
    {st₁ st₂ st₁' st₂' : State} {v g₁ g₂ : Val} {path : Path} {tree : LabelTree}
    (rel : Rel labels cells st₁ st₂) (points : v.target = some path) (lies : LiesIn cells path tree)
    (agree : ValAgree tree g₁ g₂)
    (slicePub : ∀ a s n, v = .slice a s n → tree.isSecret = false ∧ g₁ = g₂)
    (h₁ : Holds cells st₁') (h₂ : Holds cells st₂')
    (w₁ : st₁.writeArg v g₁ = some st₁') (w₂ : st₂.writeArg v g₂ = some st₂') :
    Rel labels cells st₁' st₂' := by
  cases v with
  | ref p =>
    simp only [Val.target, Option.some.injEq] at points; subst points
    exact rel.set_agree lies agree h₁ h₂ w₁ w₂
  | slice a s n =>
    simp only [Val.target, Option.some.injEq] at points; subst points
    obtain ⟨nas, heq⟩ := slicePub a s n rfl
    subst heq
    cases g₁ <;> simp only [State.writeArg, reduceCtorEq] at w₁ w₂
    rw [rel.get_same lies nas] at w₁
    split at w₂ <;> try cases w₂
    rename_i _ hg; simp only [hg] at w₁
    split at w₂ <;> try cases w₂
    rename_i hlen; simp only [hlen, ite_true] at w₁
    exact rel.set_agree lies (ValAgree.refl _ _) h₁ h₂ w₁ w₂
  | _ => simp [Val.target] at points

/-- **A write-back keeps two stores related**: the check lets a call write a final value of
secret label only into a secret cell, so two related runs write back agreeing final values
through the same reference into each non-all-secret cell. -/
private theorem Rel.writeBack {labels : Callee → Option FnLabels} {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls fs : List LabelTree}
      {vals₁ vals₂ fin₁ fin₂ : List Val} {st₁ st₂ st₁' st₂' : State},
      Rel labels cells st₁ st₂ →
        writesOk false tys args ls fs = .ok () →
        (∀ (i : Nat) (ty : Ty) (v₁ v₂ : Val),
          tys[i]? = some ty →
            ty.isExclusive = true →
            vals₁[i]? = some v₁ →
            vals₂[i]? = some v₂ →
            ∃ l p₁ p₂,
              ls[i]? = some l ∧
                v₁.target = some p₁ ∧
                v₂.target = some p₂ ∧
                LiesIn cells p₁ l ∧ LiesIn cells p₂ l ∧
                (l.allSecret = false → v₁ = v₂) ∧
                (∀ a s n, v₁ = .slice a s n → ∃ b, l = .leaf b)) →
        PublicAgree fs fin₁ fin₂ →
        (∀ f ∈ fin₁, refFree f = true) →
        (∀ f ∈ fin₂, refFree f = true) →
        st₁.writeBack tys vals₁ fin₁ = some st₁' →
        st₂.writeBack tys vals₂ fin₂ = some st₂' → Rel labels cells st₁' st₂'
  | [], _, _, _, vals₁, vals₂, fin₁, fin₂, _, _, _, _, rel, _, _, _, _, _, w₁, w₂ => by
    cases vals₁ <;> cases fin₁ <;> simp [State.writeBack] at w₁
    cases vals₂ <;> cases fin₂ <;> simp [State.writeBack] at w₂; subst w₁ w₂; exact rel
  | ty :: tys, args, ls, fs, vals₁, vals₂, fin₁, fin₂, st₁, st₂, st₁', st₂', rel, ok, each, agree,
    free₁, free₂, w₁, w₂ => by
    rcases vals₁ with _ | ⟨v₁, vs₁⟩; · cases w₁
    rcases vals₂ with _ | ⟨v₂, vs₂⟩; · cases w₂
    rcases args with _ | ⟨_, as⟩; · simp [writesOk, refuse] at ok
    rcases ls with _ | ⟨l, ls⟩; · simp [writesOk, refuse] at ok
    have later := fun i => each (i + 1)
    dsimp only [State.writeBack] at w₁ w₂; dsimp only [writesOk] at ok
    cases ex : ty.isExclusive
    · simp only [ex, Bool.false_eq_true, ite_false] at w₁ w₂ ok
      exact Rel.writeBack rel ok later agree free₁ free₂ w₁ w₂
    · simp only [ex, ite_true] at w₁ w₂ ok
      rcases fs with _ | ⟨f, fs⟩; · cases ok
      rcases fin₁ with _ | ⟨g₁, gs₁⟩; · simp at w₁
      rcases fin₂ with _ | ⟨g₂, gs₂⟩; · simp at w₂
      dsimp only at ok w₁ w₂
      split at ok; · split at ok <;> cases ok
      rename_i fits
      split at w₁ <;> try cases w₁
      rename_i s₁ wa₁
      split at w₂ <;> try cases w₂
      rename_i s₂ wa₂
      obtain ⟨l', p₁, p₂, hl, t₁, t₂, lies₁, lies₂, same, sliceLeaf⟩ :=
        each 0 ty v₁ v₂ rfl ex rfl rfl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl; subst hl
      have hw₁ := rel.holds₁.writeArg t₁ lies₁ (free₁ g₁ (by simp)) wa₁
      have hw₂ := rel.holds₂.writeArg t₂ lies₂ (free₂ g₂ (by simp)) wa₂
      have rel' : Rel labels cells s₁ s₂ := by
        cases nas : l.allSecret
        · have hle : LabelTree.le f l = true := by
            simpa [LabelTree.raise_false] using fits
          have agreeG : ValAgree l g₁ g₂ := ValAgree.mono hle (PublicAgree.head agree)
          cases same nas
          have slicePub : ∀ a s n, v₁ = .slice a s n → l.isSecret = false ∧ g₁ = g₂ :=
            fun a s n hs => by
            obtain ⟨b, hb⟩ := sliceLeaf a s n hs
            subst hb
            have hb0 : b = false := by cases b <;> simp_all [LabelTree.allSecret]
            subst hb0; exact ⟨rfl, agreeG rfl⟩
          exact rel.writeArg_agree t₁ lies₁ agreeG slicePub hw₁.1 hw₂.1 wa₁ wa₂
        · exact rel.keeps (hw₁.2 nas) (hw₂.2 nas) hw₁.1 hw₂.1
      exact
        Rel.writeBack rel' ok later (PublicAgree.tail agree) (fun f hf => free₁ f (by simp [hf]))
          (fun f hf => free₂ f (by simp [hf])) w₁ w₂

private theorem evalCall_some {ctx : Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {st : State} {r : Outcome} (ev : (Exp.call callee sig args).eval ctx st = some r) :
    ∃ vals passed res st',
      args.mapM (Atom.eval ctx.width st.cells) = some vals ∧
        st.passArgs sig.params vals = some passed ∧
        ctx.call callee sig passed st.world = some res ∧
        st.writeBack sig.params vals res.finals = some st' ∧
        r =
          .value res.result { cells := st'.cells, world := res.world, steps := st.steps + 1 } := by
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev;
  exact ⟨_, _, _, st', ‹_›, ‹_›, ‹_›, hw, rfl⟩

private theorem call_lock (envOk : EnvLabelled scope.labels env)
    (ext : ExternsNoninterfere width scope.labels) (agree : OraclesAgree scope.labels o₁ o₂)
    (callee : Callee) (sig : Sig) (args : List Atom) :
    LockOk scope env width o₁ o₂ (.call callee sig args) := by
  intro cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂
  have t₁ := typed₁ ⟨.call callee sig args, st₁⟩ (.head _);
  have t₂ := typed₂ ⟨.call callee sig args, st₂⟩ (.head _)
  have held₁ := (run envOk h rel.holds₁ ev₁).holds; have held₂ := (run envOk h rel.holds₂ ev₂).holds
  obtain ⟨value, hl, rfl⟩ := check_call h
  obtain ⟨own, ls, hown, hls, fixed, slices, flows, -, writes, rfl⟩ := callLabel_ok hl
  obtain ⟨vals₁, passed₁, res₁, s₁, hv₁, hp₁, hc₁, hw₁, rfl⟩ := evalCall_some ev₁
  obtain ⟨vals₂, passed₂, res₂, s₂, hv₂, hp₂, hc₂, hw₂, rfl⟩ := evalCall_some ev₂
  have fit₁ := t₁.passed hv₁ hp₁; have fit₂ := t₂.passed hv₂ hp₂
  obtain ⟨world, result, finals⟩ :=
    callee_noninterferes ext (sig := sig) (instOf own.paramTreesList ls) hown
      (fun sym e => by
        subst e; exact calls sym sig (.head _) own _ hown)
      fixed (by simpa [argLabels_length hls] using (flowsAll_length flows).symm) slices o₁ o₂
      passed₁ passed₂ st₁.world st₂.world res₁ res₂ agree rel.world
      (rel.passed_agree t₂ rfl hls flows hv₁ hv₂ hp₁ hp₂)
      (ShapeAgree.congr (fun k => (slicesFit_iff slices k).symm)
        (rel.passed_shape t₁ t₂ hls hv₁ hv₂ hp₁ hp₂))
      fit₁ fit₂ hc₁ hc₂
  have rel' :=
    rel.writeBack writes
      (fun i ty v₁ v₂ hty ex h₁ h₂ => by
        obtain ⟨a, l, ha, _, _, hl, hal, byRef, sameRef, _⟩ :=
          rel.args_same hv₁ hv₂ hls hty h₁ h₂
        obtain ⟨p₁, p₂, vt₁, vt₂, lies₁, lies₂⟩ := byRef (isByRef_of_isExclusive ex)
        refine ⟨l, p₁, p₂, hl, vt₁, vt₂, lies₁, lies₂, sameRef (isByRef_of_isExclusive ex), ?_⟩
        intro a' s' n' hs
        exact argLabel_slice_leaf t₁ hv₁ hty h₁ hs (isByRef_of_isExclusive ex) hal)
      finals (call_free envOk (fit₁.mem fun _ _ f => f.refFree) hc₁)
      (call_free envOk (fit₂.mem fun _ _ f => f.refFree) hc₂) hw₁ hw₂
  exact
    ⟨⟨held₁, held₂, rel'.same, rel'.sliceLen, world⟩, fun _ => by
      simp only [Outcome.value, Out.at, Bool.or_self, LabelTree.raise_false, Agree]
      exact result⟩

/-! ## Every term -/

mutual
/-- Every two runs of a term the check accepts under a public program counter lock, by structural
induction on the term. -/
private theorem locks (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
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
private theorem armsLocks (envOk : EnvLabelled scope.labels env)
    (ext : ExternsNoninterfere width scope.labels) (agree : OraclesAgree scope.labels o₁ o₂) :
    (arms : ExpList) → ArmsLockOk scope env width o₁ o₂ arms
  | .nil => fun _ _ _ _ _ _ _ _ _ _ _ _ ev => by cases ev
  | .cons e es => cons_lock (locks envOk ext agree e) (armsLocks envOk ext agree es)
end

/-- **Two runs of a checked term lock**: in an environment whose functions meet `EnvLabelled`,
with externs that noninterfere and oracles that agree on public calls, two runs of a term that
Core's label check accepts under a public program counter, from related stores, whose visits are
typed and whose called functions noninterfere at each call site's signature, end in related stores.
Their signals agree unless the term may leave early under a secret program counter: both finish
normally, with the same value when the value's label is public, or both leave by the same `break`,
`continue` or `return`, with the same returned value when the result is public. -/
public theorem lock (envOk : EnvLabelled scope.labels env) (ext : ExternsNoninterfere width scope.labels)
    (agree : OraclesAgree scope.labels o₁ o₂) {e : Exp} {cells : List Cell} {out : Out}
    {st₁ st₂ : State} {r₁ r₂ : Outcome} (h : check scope cells false e = .ok out)
    (rel : Rel scope.labels cells st₁ st₂)
    (typed₁ : ∀ x ∈ visits ⟨width, env o₁, o₁⟩ e st₁, Typed ⟨width, env o₁, o₁⟩ x)
    (typed₂ : ∀ x ∈ visits ⟨width, env o₂, o₂⟩ e st₂, Typed ⟨width, env o₂, o₂⟩ x)
    (calls :
      ∀ sym sig,
        (sym, sig) ∈ Lower.callSites e →
          ∀ own inst,
            scope.labels (.fn sym) = some own →
              Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width)
    (ev₁ : e.eval ⟨width, env o₁, o₁⟩ st₁ = some r₁)
    (ev₂ : e.eval ⟨width, env o₂, o₂⟩ st₂ = some r₂) : Lock scope cells out r₁ r₂ :=
  locks envOk ext agree e cells out st₁ st₂ r₁ r₂ h rel typed₁ typed₂ calls ev₁ ev₂

end Millipede.LabelSound
