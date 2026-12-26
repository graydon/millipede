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

namespace Millipede.Core

/-! ## The facts survive a term that keeps them -/

private theorem FieldFact.sizeOf_lt_of_mem :
    ∀ {fs : List FieldFact} {f : FieldFact}, f ∈ fs → sizeOf f < sizeOf (FieldFact.fields fs)
  | _ :: _, _, .head _ => by simp; omega
  | _ :: _, _, .tail _ h => by
    have := FieldFact.sizeOf_lt_of_mem h
    simp at this ⊢; omega

/-- Whether a value satisfies a `FieldFact` as `ok` reads each leaf bound. -/
@[expose] public def FieldOk (ok : SizeLin → Val → Prop) : FieldFact → Val → Prop
  | .leaf (some b), v => ok b v
  | .leaf none, _ => True
  | .fields fs, .agg vs =>
    ∀ (k : Nat) (_ : k < fs.length) (w : Val), vs[k]? = some w → FieldOk ok fs[k] w
  | .fields _, _ => True
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem ‹_›)

attribute [local simp] FieldOk

/-- The cells hold what the `FieldFacts` say, as `ok` reads each leaf bound. -/
@[expose] public def FieldFactsHold (ok : SizeLin → Val → Prop) (ff : FieldFacts)
    (cells : List Val) : Prop :=
  ∀ (i : Nat) (f : FieldFact) (v : Val), ff[i]? = some f → cells[i]? = some v → FieldOk ok f v

private theorem FactsHold.toField {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) : FieldFactsHold ok (facts.map FieldFact.leaf) cells := by
  intro i f v hf hv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨o, ho, rfl⟩ := hf
  cases o with
  | none => simp [FieldOk]
  | some b => simpa [FieldOk] using holds i b v ho hv

private theorem FieldFactsHold.toFacts {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FieldFactsHold ok (facts.map FieldFact.leaf) cells) : FactsHold ok facts cells := by
  intro i b v hb hv
  simpa [FieldOk] using holds i (.leaf (some b)) v (by simp [hb]) hv

public theorem FactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) : FactsHold ok [] cells :=
  fun _ _ _ h => by simp at h

private theorem FieldFactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FieldFactsHold ok [] cells :=
  fun _ _ _ h => by simp at h

/-- A new cell of which nothing is known keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push_none {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok ff cells) (v : Val) :
    FieldFactsHold ok (.leaf none :: ff) (v :: cells) := fun i f w known found => by
  cases i with
  | zero => cases known; simp [FieldOk]
  | succ i => exact holds i f w known found

/-- A new cell satisfying its `FieldFact` keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} {f : FieldFact} {v : Val} (holds : FieldFactsHold ok ff cells)
    (here : FieldOk ok f v) : FieldFactsHold ok (f :: ff) (v :: cells) :=
  fun i f' w known found => by
  cases i with
  | zero => cases known; cases found; exact here
  | succ i => exact holds i f' w known found

/-- Removing the innermost cell keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.tail {ok : SizeLin → Val → Prop} {f : FieldFact} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok (f :: ff) cells) :
    FieldFactsHold ok ff cells.tail := fun i f' w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) f' w known found

/-- A new cell of which nothing is known keeps the facts of the cells below it. -/
public theorem FactsHold.push_none {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) (v : Val) : FactsHold ok (none :: facts) (v :: cells) :=
  fun i k w known found => by
  cases i with
  | zero => cases known
  | succ i => exact holds i k w known found

/-- A new cell no larger than what its fact says keeps the facts. -/
public theorem FactsHold.push {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    {fact : Option SizeLin} {v : Val} (holds : FactsHold ok facts cells)
    (here : ∀ b, fact = some b → ok b v) : FactsHold ok (fact :: facts) (v :: cells) :=
  fun i k w known found => by
  cases i with
  | zero =>
    cases known; cases found; exact here k rfl
  | succ i => exact holds i k w known found

/-- Removing the innermost cell keeps the facts of the cells below it. -/
public theorem FactsHold.tail {ok : SizeLin → Val → Prop} {fact : Option SizeLin} {facts : Facts}
    {cells : List Val} (holds : FactsHold ok (fact :: facts) cells) :
    FactsHold ok facts cells.tail := fun i k w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) k w known found

/-- The facts that hold after a term hold of every store of which the facts hold. -/
private theorem FieldFactsHold.after {ok : SizeLin → Val → Prop} {safe : SafeRefs}
    {ff : FieldFacts} {cells : List Val} (holds : FieldFactsHold ok ff cells) (e : Exp) :
    FieldFactsHold ok (FieldFacts.after safe ff e) cells := by
  unfold FieldFacts.after
  split <;> first | exact holds | exact FieldFactsHold.nil ok cells

/-- Writing a part of a value keeps the value's size. -/
public theorem Val.set_cons_size {v v' new : Val} {k : Nat} {rest : List Nat}
    (h : v.set (k :: rest) new = some v') : v'.size = v.size := by
  cases v <;> simp only [Val.set, reduceCtorEq] at h; (repeat' split at h) <;> cases h;
  simp only [Val.size, List.length_set]

/-- Writing a part of a value keeps what `ok` says of it. This is a `Prop`. -/
@[expose] public def PartsKeep (ok : SizeLin → Val → Prop) : Prop :=
  ∀ (b : SizeLin) (v v' new : Val) (k : Nat) (rest : List Nat),
    v.set (k :: rest) new = some v' → ok b v → ok b v'

/-- Writing a part of a value keeps its size. -/
private theorem sizeOk_set {sizes : List Nat} : PartsKeep (SizeOk sizes) := fun _ _ _ _ _ _ changed ok => by
  simp only [SizeOk, Val.set_cons_size changed]; exact ok

/-- Writing a part of a value preserves `FieldOk` when `keepsAt` allows the selector. -/
private theorem FieldOk.set {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) :
    ∀ (f : FieldFact) (sel : List Nat) (v v' new : Val),
      f.keepsAt sel = true → v.set sel new = some v' → FieldOk ok f v → FieldOk ok f v'
  | .leaf none, _, _, _, _, _, _, _ => by simp [FieldOk]
  | .leaf (some _), [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .leaf (some b), k :: rest, v, v', new, _, hset, hok => by
    simpa [FieldOk] using okSet b v v' new k rest hset (by simpa [FieldOk] using hok)
  | .fields _, [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .fields fs, k :: rest, v, v', new, keeps, hset, hok => by
    cases v <;> simp only [Val.set, reduceCtorEq] at hset
    rename_i elems
    split at hset <;> try contradiction
    next hk =>
      split at hset <;> try contradiction
      next w' hw' =>
        cases hset
        simp only [FieldOk] at hok ⊢
        intro k' hk' w hw
        simp only [List.getElem?_set] at hw
        split at hw
        · rename_i heq
          subst heq
          split at hw <;> cases hw
          simp only [FieldFact.keepsAt] at keeps
          have hget : fs.getD k (.leaf none) = fs[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
          rw [hget] at keeps
          exact FieldOk.set okSet fs[k] rest _ w' new keeps hw' (hok k hk' _ ‹_›)
        · exact hok k' hk' w hw
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem hk')

/-- A value is safe to pass exclusively when it is a reference or slice whose target either is a
non-empty selector while all facts are leaves, or points within `n` to a place whose `FieldFact`
keeps that selector and whose root is not marked in `safe`. -/
private def SafePath (safe : SafeRefs) (ff : FieldFacts) (n : Nat) (path : Path) : Prop :=
  (path.sel ≠ [] ∧ ff.all (·.isLeaf) = true) ∨
    (path.root < n ∧ (ff.getD (n - 1 - path.root) (.leaf none)).keepsAt path.sel = true ∧
      (path.sel = [] → safe.getD (n - 1 - path.root) false = false))

private def SafeRef (safe : SafeRefs) (ff : FieldFacts) (n : Nat) (v : Val) : Prop :=
  (∃ path, v = .ref path ∧ SafePath safe ff n path) ∨
  (∃ array start len, v = .slice array start len ∧ SafePath safe ff n array)

/-- Every variable marked in `safe` holds a `SafeRef`. -/
private def SafeRefsHold (safe : SafeRefs) (ff : FieldFacts) (cells : List Val) : Prop :=
  ∀ (j : Nat) (v : Val), safe.getD j false = true → cells[j]? = some v →
    SafeRef safe ff cells.length v

private theorem SafePath.push {safe : SafeRefs} {ff : FieldFacts} {n : Nat} {path : Path}
    (s₀ : Bool) (b₀ : Option SizeLin) (h : SafePath safe ff n path) :
    SafePath (s₀ :: safe) (.leaf b₀ :: ff) (n + 1) path := by
  rcases h with ⟨hsel, hleaf⟩ | ⟨hlt, hk, hns⟩
  · exact .inl ⟨hsel, by rw [List.all_cons, FieldFact.isLeaf, hleaf]; rfl⟩
  · have hidx : n + 1 - 1 - path.root = (n - 1 - path.root) + 1 := by omega
    refine .inr ⟨by omega, ?_, ?_⟩ <;> simp only [hidx, List.getD_cons_succ]
    · exact hk
    · exact hns

private theorem SafeRef.push {safe : SafeRefs} {ff : FieldFacts} {n : Nat} {v : Val}
    (s₀ : Bool) (b₀ : Option SizeLin) (h : SafeRef safe ff n v) :
    SafeRef (s₀ :: safe) (.leaf b₀ :: ff) (n + 1) v := by
  rcases h with ⟨path, rfl, hp⟩ | ⟨array, start, len, rfl, ha⟩
  · exact .inl ⟨path, rfl, hp.push s₀ b₀⟩
  · exact .inr ⟨array, start, len, rfl, ha.push s₀ b₀⟩

private theorem SafeRefsHold.push {safe : SafeRefs} {ff : FieldFacts} {cells : List Val}
    {s₀ : Bool} {b₀ : Option SizeLin} {v₀ : Val} (holds : SafeRefsHold safe ff cells)
    (here : s₀ = true → SafeRef safe ff cells.length v₀) :
    SafeRefsHold (s₀ :: safe) (.leaf b₀ :: ff) (v₀ :: cells) := by
  intro j v hj hv
  cases j with
  | zero =>
    cases hv
    simp only [List.getD_cons_zero] at hj
    exact (here hj).push s₀ b₀
  | succ j =>
    simp only [List.getD_cons_succ] at hj
    simp only [List.getElem?_cons_succ] at hv
    exact (holds j v hj hv).push s₀ b₀

/-- Writing a place preserves `FieldFactsHold` and every `safe` cell when `keepsAt` allows
the path and any root replacement is not a `safe` cell. -/
private theorem FieldFactsHold.set {ok : SizeLin → Val → Prop} {safe : SafeRefs}
    {ff : FieldFacts} {st st' : State} {path : Path} {v : Val}
    (okSet : PartsKeep ok) (holds : FieldFactsHold ok ff st.cells)
    (sHolds : SafeRefsHold safe ff st.cells) (written : st.set path v = some st')
    (allowed : SafePath safe ff st.cells.length path) :
    FieldFactsHold ok ff st'.cells ∧ st'.cells.length = st.cells.length ∧
      ∀ j, safe.getD j false = true → st'.cells[j]? = st.cells[j]? := by
  unfold State.set State.cellAt at written
  (split at written <;> try contradiction); rename_i inBounds
  (split at written <;> try contradiction); rename_i cell' changed
  cases written
  split at inBounds <;> try contradiction
  refine ⟨?_, List.length_set, ?_⟩
  · intro i f w known at'
    simp only [List.getElem?_set] at at'
    split at at'
    · rename_i same; subst same
      split at at' <;> try contradiction
      cases at'
      rcases allowed with ⟨hsel, hleaf⟩ | ⟨_, hk, _⟩
      · obtain ⟨hilen, hfeq⟩ := List.getElem?_eq_some_iff.mp known
        have hmem : f ∈ ff := hfeq ▸ List.getElem_mem hilen
        have hfl : f.isLeaf = true := List.all_eq_true.mp hleaf f hmem
        cases f with
        | fields _ => cases hfl
        | leaf b =>
          obtain ⟨k', rest, hsel'⟩ := List.exists_cons_of_ne_nil hsel
          rw [hsel'] at changed
          exact FieldOk.set okSet (.leaf b) (k' :: rest) _ cell' v (by cases b <;> rfl) changed
            (holds _ _ _ known inBounds)
      · have hget : ff.getD (st.cells.length - 1 - path.root) (.leaf none) = f := by
          simp [List.getD_eq_getElem?_getD, known]
        rw [hget] at hk
        exact FieldOk.set okSet f path.sel _ cell' v hk changed (holds _ f _ known inBounds)
    · exact holds i f w known at'
  · intro j hj
    simp only [List.getElem?_set]
    split
    · rename_i same
      have hidx : st.cells.length - 1 - path.root = j := by omega
      cases hsel : path.sel with
      | nil =>
        rcases allowed with ⟨hne, _⟩ | ⟨_, _, hns⟩
        · exact absurd hsel hne
        · rw [hidx] at hns; rw [hns hsel] at hj; cases hj
      | cons k rest =>
        rw [hsel] at changed
        rw [hidx] at inBounds
        rcases sHolds j _ hj inBounds with ⟨p, hp, _⟩ | ⟨a, s, l, ha, _⟩
        · rw [hp] at changed; simp only [Val.set, reduceCtorEq] at changed
        · rw [ha] at changed; simp only [Val.set, reduceCtorEq] at changed
    · rfl

private theorem placeRootSel?_resolve {width : Width} {st : State} :
    ∀ {p : Place} {i : Nat} {sel : List Nat} {path : Path},
      placeRootSel? p = some (i, sel) → p.resolve width st = some path →
        i < st.cells.length ∧ path = ⟨st.cells.length - 1 - i, sel⟩
  | .var j, i, sel, path, hrs, resolved => by
    cases hrs
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    exact ⟨‹_›, rfl⟩
  | .field base k, i, sel, path, hrs, resolved => by
    simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
    obtain ⟨⟨i', sel'⟩, hrs', heq⟩ := hrs
    cases heq
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs' ‹_›
    exact ⟨hlt, rfl⟩
  | .index _ _, _, _, _, hrs, _ | .deref _, _, _, _, hrs, _ => by cases hrs

/-- A place that `placeKeepsField` allows resolves to a `SafePath`. -/
private theorem placeKeepsField_resolve {width : Width} {st : State} {safe : SafeRefs}
    {ff : FieldFacts} {p : Place} {path : Path}
    (keeps : placeKeepsField safe ff p = true) (resolved : p.resolve width st = some path) :
    SafePath safe ff st.cells.length path := by
  cases p with
  | var i =>
    simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    simp only [placeKeepsField, Bool.and_eq_true, Bool.not_eq_true'] at keeps
    refine .inr ⟨by dsimp; omega, ?_, ?_⟩ <;> dsimp only
    · rw [show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]; exact keeps.1
    · intro _; rw [show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]; exact keeps.2
  | field base k =>
    simp only [placeKeepsField] at keeps
    split at keeps
    · rename_i hleaf
      simp only [Place.resolve] at resolved
      split at resolved <;> cases resolved
      exact .inl ⟨by simp, hleaf⟩
    · split at keeps <;> try contradiction
      rename_i i sel hrs
      obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs resolved
      refine .inr ⟨by dsimp; omega, ?_, fun h => ?_⟩
      · rwa [show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
      · simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
        obtain ⟨⟨_, _⟩, _, heq⟩ := hrs
        cases heq
        simp at h
  | index _ _ =>
    simp only [placeKeepsField] at keeps
    simp only [Place.resolve] at resolved
    (repeat' split at resolved) <;> cases resolved
    all_goals exact .inl ⟨List.append_ne_nil_of_right_ne_nil _ nofun, keeps⟩
  | deref _ => cases keeps

/-- Iterating a loop body that keeps an invariant of the state keeps it. -/
private theorem Exp.iterate_invariant {body : Nat → State → Option Outcome} {P : State → Prop}
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      P st → Exp.iterate body count counter st = some out → P out.state
  | 0, _, _, _, holds, h => by
    cases h; exact holds
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h; split at h <;> try contradiction
    all_goals have first := keeps _ _ _ holds ‹_›
    all_goals
      first
      | (cases h; exact first)
      | exact Exp.iterate_invariant keeps count (counter + 1) _ out first h

/-- Writing back the finals of a call that passes nothing exclusive keeps the state. -/
private theorem State.writeBack_shared {st st' : State} :
    ∀ {tys : List Ty} {vals finals : List Val},
      (∀ ty ∈ tys, ty.isExclusive = false) → st.writeBack tys vals finals = some st' → st' = st
  | [], [], [], _, h => by
    cases h; rfl
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | ty :: tys, _ :: _, _, shared, h => by
    simp only [State.writeBack, shared ty (List.mem_cons_self ..), Bool.false_eq_true,
      ↓reduceIte] at h
    exact State.writeBack_shared (fun t m => shared t (List.mem_cons_of_mem _ m)) h

private theorem eval_leaf {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (nonStep :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (ran : e.eval ctx st = some out) :
    out.state.cells = st.cells ∧ out.state.steps ≤ st.steps + 1 := by
  cases e <;> try exact False.elim nonStep
  all_goals simp only [Exp.eval] at ran
  all_goals
    try
      (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran; simp only [State.tick, Outcome.value];
       exact ⟨trivial, Nat.le_refl _⟩)
  all_goals try (cases ran; simp only [State.tick]; exact ⟨trivial, Nat.le_refl _⟩)
  all_goals repeat' split at ran
  all_goals
    first
    |
      (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran; simp only [State.tick, Outcome.value];
       exact ⟨trivial, Nat.le_refl _⟩)
    | (cases ran; simp only [State.tick, Outcome.value]; exact ⟨trivial, Nat.le_refl _⟩)
    | cases ran

private theorem SafeRefsHold.preserved {safe : SafeRefs} {ff : FieldFacts} {c₁ c₂ : List Val}
    (sHolds : SafeRefsHold safe ff c₁) (hlen : c₂.length = c₁.length)
    (hsame : ∀ j, safe.getD j false = true → c₂[j]? = c₁[j]?) :
    SafeRefsHold safe ff c₂ := by
  intro j v hj hv
  rw [hsame j hj] at hv
  rw [hlen]
  exact sHolds j v hj hv

private theorem letSafe_holds {ctx : Ctx} {safe : SafeRefs} {ff : FieldFacts} {bound : Exp}
    {st st' : State} {v : Val} (sHolds : SafeRefsHold safe ff st.cells)
    (hlen : st'.cells.length = st.cells.length)
    (keeps : letSafe safe ff bound = true)
    (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    SafeRef safe ff st'.cells.length v := by
  cases bound with
  | atom a =>
    cases a with
    | var j =>
      simp only [letSafe] at keeps
      simp only [Exp.eval, Atom.eval, Option.map_eq_some_iff] at ran
      obtain ⟨w, hw, heq⟩ := ran
      cases heq
      rw [hlen]
      exact sHolds j v keeps hw
    | lit _ _ | unit => cases keeps
  | borrow _ p =>
    simp only [letSafe] at keeps
    simp only [Exp.eval, Option.map_eq_some_iff] at ran
    obtain ⟨path, hres, heq⟩ := ran
    cases heq
    rw [hlen]
    exact .inl ⟨path, rfl, placeKeepsField_resolve keeps hres⟩
  | slice _ p lo hi =>
    cases p with
    | var j =>
      simp only [letSafe] at keeps
      simp only [Exp.eval, Place.resolve, State.get, State.cellAt] at ran
      (repeat' split at ran) <;> try contradiction
      · cases ran
        rename_i h _ _ _ elems hget _
        split at h <;> cases h
        split at hget <;> try contradiction
        next cell hcell =>
          simp only [Val.get] at hget
          cases hget
          split at hcell <;> try contradiction
          have hcell' : st.cells[j]? = some (Val.agg elems) := by
            simpa [show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega] using hcell
          rcases sHolds j _ keeps hcell' with ⟨p, hp, _⟩ | ⟨a, s, l, ha, _⟩
          · cases hp
          · cases ha
      · cases ran
        rename_i h _ _ _ array start len hget _
        split at h <;> cases h
        split at hget <;> try contradiction
        next cell hcell =>
          simp only [Val.get] at hget
          cases hget
          split at hcell <;> try contradiction
          have hcell' : st.cells[j]? = some (Val.slice array start len) := by
            simpa [show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega] using hcell
          rcases sHolds j _ keeps hcell' with ⟨p, hp, _⟩ | ⟨a, s, l, ha, hsa⟩
          · cases hp
          · cases ha; rw [hlen]; exact .inr ⟨array, _, _, rfl, hsa⟩
    | _ => cases keeps
  | _ => cases keeps

private def SafeArgs (safe : SafeRefs) (ff : FieldFacts) (n : Nat) : List Ty → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs => (ty.isExclusive = true → SafeRef safe ff n v) ∧ SafeArgs safe ff n tys vs
  | _, _ => False

private theorem passArgs_length {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed → vals.length = tys.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h
  | ty :: tys, v :: vs, _, h => by
    simp only [State.passArgs] at h
    split at h <;> try contradiction
    simp only [List.length_cons, passArgs_length ‹_›]

private theorem safeArgs_of_callKeeps {width : Width} {safe : SafeRefs} {ff : FieldFacts}
    {cells : List Val} (sHolds : SafeRefsHold safe ff cells) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      callKeeps safe tys args = true →
      args.mapM (Atom.eval width cells) = some vals →
      vals.length = tys.length →
      SafeArgs safe ff cells.length tys vals
  | [], [], [], _, _, _ => trivial
  | [], _ :: _, [], _, _, _ => trivial
  | _ :: _, [], [], _, _, hlen | [], _ :: _, _ :: _, _, _, hlen => by cases hlen
  | _ :: _, [], _ :: _, _, h, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | ty :: tys, a :: as, v :: vs, ck, hmap, hlen => by
    simp only [callKeeps, Bool.and_eq_true] at ck
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hmap
    obtain ⟨v', hv', vs', hvs', heqv⟩ := hmap
    cases heqv
    refine ⟨fun hexcl => ?_, safeArgs_of_callKeeps sHolds ck.2 hvs' (by simp at hlen; exact hlen)⟩
    have hck := ck.1
    simp only [hexcl, Bool.not_true, Bool.false_or] at hck
    cases a with
    | var j => exact sHolds j v hck hv'
    | lit _ _ | unit => cases hck

/-- Writing back the finals of a call whose exclusive arguments satisfy `SafeArgs` preserves
`FieldFactsHold`, `cells.length`, and every `safe` cell. -/
private theorem State.writeBack_safe {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {safe : SafeRefs} {ff : FieldFacts} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      SafeArgs safe ff st.cells.length tys vals →
      FieldFactsHold ok ff st.cells → SafeRefsHold safe ff st.cells →
      st.writeBack tys vals finals = some st' →
        FieldFactsHold ok ff st'.cells ∧ st'.cells.length = st.cells.length ∧
          ∀ j, safe.getD j false = true → st'.cells[j]? = st.cells[j]?
  | [], [], [], st, st', _, holds, _, h => by
    cases h; exact ⟨holds, rfl, fun _ _ => rfl⟩
  | [], [], _ :: _, _, _, _, _, _, h | [], _ :: _, _, _, _, _, _, _, h |
    _ :: _, [], _, _, _, _, _, _, h => by cases h
  | ty :: tys, v :: vs, finals, st, st', ⟨hsa, hsaRest⟩, holds, sHolds, h => by
    simp only [State.writeBack] at h
    split at h
    · rename_i hexcl
      cases finals with
      | nil => cases h
      | cons final rest =>
        dsimp only at h
        cases hwa : st.writeArg v final with
        | none => simp [hwa] at h
        | some st1 =>
          rw [hwa] at h
          have ⟨holds1, len1, same1⟩ :
              FieldFactsHold ok ff st1.cells ∧ st1.cells.length = st.cells.length ∧
                ∀ k, safe.getD k false = true → st1.cells[k]? = st.cells[k]? := by
            unfold State.writeArg at hwa
            rcases hsa hexcl with ⟨path, rfl, hp⟩ | ⟨array, start, len, rfl, ha⟩
            · exact FieldFactsHold.set okSet holds sHolds hwa hp
            · cases final <;> simp only [reduceCtorEq] at hwa
              split at hwa <;> try contradiction
              split at hwa <;> try contradiction
              exact FieldFactsHold.set okSet holds sHolds hwa ha
          have sHolds1 := sHolds.preserved len1 same1
          have hsaRest1 : SafeArgs safe ff st1.cells.length tys vs := by simpa [len1] using hsaRest
          have ⟨holds2, len2, same2⟩ := State.writeBack_safe okSet hsaRest1 holds1 sHolds1 h
          exact ⟨holds2, by rw [len2, len1], fun k hk => by rw [same2 k hk, same1 k hk]⟩
    · exact State.writeBack_safe okSet hsaRest holds sHolds h

mutual
/-- **A term that keeps the field facts keeps them**: the cells it leaves are those it started
with, each unchanged, changed in a part allowed by `keepsAt`, or unknown, and every `safe` cell
is unchanged. -/
private theorem Exp.eval_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (e : Exp) (safe : SafeRefs) (ff : FieldFacts) (st : State) (out : Outcome),
      e.keepsField safe ff = true →
        FieldFactsHold ok ff st.cells → SafeRefsHold safe ff st.cells →
        e.eval ctx st = some out →
          FieldFactsHold ok ff out.state.cells ∧ out.state.cells.length = st.cells.length ∧
            ∀ j, safe.getD j false = true → out.state.cells[j]? = st.cells[j]?
  | .call _ sig args, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    ((repeat' split at h) <;> try contradiction)
    obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa [Outcome.value] using
      State.writeBack_safe okSet (safeArgs_of_callKeeps sHolds keeps ‹_› (passArgs_length ‹_›))
        holds sHolds written
  | .letIn _ bound body, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st1 ranB
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨holds1, len1, same1⟩ :=
        Exp.eval_keepsField_facts ctx okSet bound safe ff st.tick _ keeps.1 holds sHolds ranB
      have sHolds1 := sHolds.preserved len1 same1
      have hSafe0 : letSafe safe ff bound = true → SafeRef safe ff st1.cells.length v := fun ls =>
        letSafe_holds (st := st.tick) sHolds len1 ls ranB
      have ⟨holds2, len2, same2⟩ :=
        Exp.eval_keepsField_facts ctx okSet body (letSafe safe ff bound :: safe) (.leaf none :: ff)
          (st1.push v) o keeps.2 (holds1.push_none v) (sHolds1.push (b₀ := none) hSafe0) ranBody
      refine ⟨holds2.tail,
        (by
          cases hc : o.state.cells with
          | nil => simp [hc, State.push] at len2
          | cons _ cs => simpa [Outcome.pop, State.pop, hc, State.push, State.tick, len1] using len2),
        fun j hj => ?_⟩
      have hsj := same2 (j + 1) (by rw [List.getD_cons_succ]; exact hj)
      cases hc : o.state.cells with
      | nil => simp [hc, State.push] at len2
      | cons _ cs =>
        simp only [Outcome.pop, State.pop, hc, List.tail_cons]
        simp only [hc, State.push, List.getElem?_cons_succ] at hsj
        rw [hsj]; exact same1 j hj
    · cases h
      exact Exp.eval_keepsField_facts ctx okSet bound safe ff st.tick _ keeps.1 holds sHolds ‹_›
  | .assign p rhs, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have ⟨holds1, len1, same1⟩ :=
        Exp.eval_keepsField_facts ctx okSet rhs safe ff st.tick _ keeps.2 holds sHolds ran
      (split at h <;> try contradiction); rename_i resolved
      obtain ⟨_, written, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨holds2, len2, same2⟩ :=
        FieldFactsHold.set okSet holds1 (sHolds.preserved len1 same1) written
          (placeKeepsField_resolve keeps.1 resolved)
      exact ⟨holds2, by simp [Outcome.value, len2, len1, State.tick],
        fun j hj => by simp [Outcome.value, same2 j hj, same1 j hj, State.tick]⟩
    · cases h
      exact Exp.eval_keepsField_facts ctx okSet rhs safe ff st.tick _ keeps.2 holds sHolds ‹_›
  | .seq a b, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have ⟨holds1, len1, same1⟩ :=
        Exp.eval_keepsField_facts ctx okSet a safe ff st.tick _ keeps.1 holds sHolds ran
      have ⟨holds2, len2, same2⟩ :=
        Exp.eval_keepsField_facts ctx okSet b safe ff _ _ keeps.2 holds1
          (sHolds.preserved len1 same1) h
      exact ⟨holds2, by rw [len2, len1]; rfl, fun j hj => by rw [same2 j hj, same1 j hj]; rfl⟩
    · cases h
      exact Exp.eval_keepsField_facts ctx okSet a safe ff st.tick _ keeps.1 holds sHolds ‹_›
  | .ite _ a b, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact Exp.eval_keepsField_facts ctx okSet a safe ff st.tick _ keeps.1 holds sHolds h
    · exact Exp.eval_keepsField_facts ctx okSet b safe ff st.tick _ keeps.2 holds sHolds h
  | .matchEnum _ arms, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨holds1, len1, same1⟩ :=
      ExpList.evalArm_keepsField_facts ctx okSet arms (false :: safe) (.leaf none :: ff) _ _ _
        keeps (holds.push_none _) (sHolds.push (s₀ := false) (b₀ := none) (fun h => by cases h)) ran
    refine ⟨holds1.tail,
      (by
        cases hc : ‹Outcome›.state.cells with
        | nil => simp [hc, State.push] at len1
        | cons _ cs => simpa [Outcome.pop, State.pop, hc, State.push, State.tick] using len1),
      fun j hj => ?_⟩
    have hsj := same1 (j + 1) (by simpa [List.getD_cons_succ] using hj)
    cases hc : ‹Outcome›.state.cells with
    | nil => simp [hc, State.push] at len1
    | cons _ cs =>
      simp only [hc, State.push, List.getElem?_cons_succ] at hsj
      simpa [Outcome.pop, State.pop, hc, State.tick] using hsj
  | .switch _ _ arms dflt, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact ExpList.evalArm_keepsField_facts ctx okSet arms safe ff _ st.tick _ keeps.1 holds sHolds h
    · exact Exp.eval_keepsField_facts ctx okSet dflt safe ff st.tick _ keeps.2 holds sHolds h
  | .loop _ _ _ _ body, safe, ff, st, out, keeps, holds, sHolds, h => by
    simp only [Exp.keepsField] at keeps; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    exact
      Exp.iterate_invariant
        (P := fun s =>
          FieldFactsHold ok ff s.cells ∧ s.cells.length = st.cells.length ∧
            ∀ j, safe.getD j false = true → s.cells[j]? = st.cells[j]?)
        (fun i s o ⟨invH, invL, invS⟩ ran => by
          obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
          have sHoldsS := sHolds.preserved invL invS
          have ⟨h1, l1, s1⟩ :=
            Exp.eval_keepsField_facts ctx okSet body (false :: safe) (.leaf none :: ff) _ _ keeps
              (invH.push_none _)
              (sHoldsS.push (s₀ := false) (b₀ := none) (fun h => by cases h)) ranBody
          refine ⟨h1.tail,
            (by
              cases hc : ‹Outcome›.state.cells with
              | nil => simp [hc, State.push] at l1
              | cons _ cs => simpa [Outcome.pop, State.pop, hc, State.push, invL] using l1),
            fun j hj => ?_⟩
          have hsj := s1 (j + 1) (by rw [List.getD_cons_succ]; exact hj)
          cases hc : ‹Outcome›.state.cells with
          | nil => simp [hc, State.push] at l1
          | cons _ cs =>
            simp only [Outcome.pop, State.pop, hc, List.tail_cons]
            simp only [hc, State.push, List.getElem?_cons_succ] at hsj
            rw [hsj]; exact invS j hj
          )
        _ _ st.tick _ ⟨holds, rfl, fun _ _ => rfl⟩ h
  | .atom _, _, _, _, _, _, holds, _, h | .bin .., _, _, _, _, _, holds, _, h |
    .checked .., _, _, _, _, _, holds, _, h | .un .., _, _, _, _, _, holds, _, h |
    .read _, _, _, _, _, _, holds, _, h | .borrow .., _, _, _, _, _, holds, _, h |
    .borrow2 .., _, _, _, _, _, holds, _, h | .slice .., _, _, _, _, _, holds, _, h |
    .len _, _, _, _, _, _, holds, _, h | .mk .., _, _, _, _, _, holds, _, h |
    .ctor .., _, _, _, _, _, holds, _, h | .brk, _, _, _, _, _, holds, _, h |
    .cont, _, _, _, _, _, holds, _, h | .ret _, _, _, _, _, _, holds, _, h => by
    have heq := (eval_leaf (by trivial) h).1
    exact ⟨by rwa [heq], by rw [heq], fun _ _ => by rw [heq]⟩
/-- Evaluating an arm keeps the field facts. -/
private theorem ExpList.evalArm_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (arms : ExpList) (safe : SafeRefs) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      arms.keepsField safe ff = true →
        FieldFactsHold ok ff st.cells → SafeRefsHold safe ff st.cells →
        arms.evalArm ctx k st = some out →
          FieldFactsHold ok ff out.state.cells ∧ out.state.cells.length = st.cells.length ∧
            ∀ j, safe.getD j false = true → out.state.cells[j]? = st.cells[j]?
  | .nil, _, _, _, _, _, _, _, _, h => by cases h
  | .cons arm _, _, _, 0, _, _, keeps, holds, sHolds, h =>
    Exp.eval_keepsField_facts ctx okSet arm _ _ _ _ (Bool.and_eq_true _ _ |>.mp keeps).1
      holds sHolds h
  | .cons _ rest, _, _, k + 1, _, _, keeps, holds, sHolds, h =>
    ExpList.evalArm_keepsField_facts ctx okSet rest _ _ k _ _
      (Bool.and_eq_true _ _ |>.mp keeps).2 holds sHolds h
end

/-- **A term that keeps the facts keeps them**: the cells it leaves are those it started with,
each either unchanged, changed in a part, which keeps its size, or unknown. -/
public theorem Exp.eval_keeps_facts (ctx : Ctx) {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    (e : Exp) (facts : Facts) (st : State) (out : Outcome)
    (keeps : e.keeps facts = true) (holds : FactsHold ok facts st.cells)
    (ran : e.eval ctx st = some out) : FactsHold ok facts out.state.cells :=
  (Exp.eval_keepsField_facts ctx okSet e [] (facts.map FieldFact.leaf) st out keeps
    holds.toField (fun _ _ hj => by simp at hj) ran).1.toFacts

private theorem FieldFactsHold.after_eval {ctx : Ctx} {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) {e : Exp} {safe : SafeRefs} {ff : FieldFacts} {st : State}
    {out : Outcome} (holds : FieldFactsHold ok ff st.cells)
    (sHolds : SafeRefsHold safe ff st.cells) (ran : e.eval ctx st = some out) :
    FieldFactsHold ok (FieldFacts.after safe ff e) out.state.cells := by
  unfold FieldFacts.after
  split
  · exact (Exp.eval_keepsField_facts ctx okSet e safe ff st out ‹_› holds sHolds ran).1
  · exact FieldFactsHold.nil _ _

private theorem FactsHold.after_eval {ctx : Ctx} {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {e : Exp} {facts : Facts} {st : State} {out : Outcome} (holds : FactsHold ok facts st.cells)
    (ran : e.eval ctx st = some out) : FactsHold ok (Facts.after facts e) out.state.cells := by
  unfold Facts.after
  split
  · exact Exp.eval_keeps_facts ctx okSet e facts st out ‹_› holds ran
  · exact FactsHold.nil _ _

/-! ## The steps of a run -/

/-- **A loop runs at most `n` iterations** when it has at most `n` to run, or when every iteration
that goes on to the next has a counter below `stop` and `n` reaches one past it. Each iteration
from a state of which `P` holds takes at most `per` steps, and one that goes on leaves `P`
holding. -/
private theorem Exp.iterate_steps_le {body : Nat → State → Option Outcome} {P : State → Prop}
    {per stop : Nat} :
    ∀ (count counter n : Nat) (st : State) (out : Outcome),
      (∀ i s o,
          counter ≤ i →
            i < counter + count →
            P s →
            body i s = some o →
            o.state.steps ≤ s.steps + per ∧
              (o.signal = .cont ∨ (∃ v, o.signal = .normal v) → P o.state ∧ i < stop)) →
        (count ≤ n ∨ (stop + 1 ≤ counter + n ∧ 0 < n)) →
        P st → Exp.iterate body count counter st = some out → out.state.steps ≤ st.steps + n * per
  | 0, _, n, st, out, _, _, _, h => by
    cases h; exact Nat.le_add_right _ _
  | count + 1, counter, n, st, out, step, enough, holds, h => by
    have one : 0 < n := by omega
    have perLe : per ≤ n * per := Nat.le_mul_of_pos_left per one
    have : (n - 1) * per + per = n * per := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
    (simp only [Exp.iterate] at h; split at h <;> try contradiction) <;>
      first
      |
        (have le := (step counter st _ (by omega) (by omega) holds ‹_›).1; cases h;
         dsimp only at le ⊢; omega)
      | ( obtain ⟨le, going⟩ := step counter st _ (by omega) (by omega) holds ‹_›
          obtain ⟨holds', _⟩ :=
            going
              (by
                first
                | exact .inr ⟨_, rfl⟩
                | exact .inl rfl)
          have restLe :=
            Exp.iterate_steps_le count (counter + 1) (n - 1) _ out
              (fun i s o lo hi => step i s o (by omega) (by omega)) (by omega) holds' h
          dsimp only at le restLe; omega)

/-- A variable is a scalar of a type exactly when its cell holds a scalar of that type. -/
private theorem Atom.evalScalar_var {width : Width} {cells : List Val} {ty : Scalar} {i n : Nat} :
    Atom.evalScalar width cells ty (.var i) = some n ↔ cells[i]? = some (.scalar ty n) := by
  cases h : cells[i]? with
  | none => simp only [Atom.evalScalar, Atom.eval, h, reduceCtorEq]
  | some v =>
    cases v <;>
      simp only [Atom.evalScalar, Atom.eval, h, reduceCtorEq, Option.some.injEq,
        Val.scalar.injEq] <;>
      simp [eq_comm]

/-- A body that starts with `guardTerm` and goes on to the next iteration found its counter below
the snapshot. -/
private theorem guard_continues {ctx : Ctx} {ty : Scalar} {snapshot : Nat} {rest : Exp} {st : State}
    {o : Outcome} (unsigned : ty.signed = false)
    (ran : (Exp.seq (guardTerm ty snapshot) rest).eval ctx st = some o)
    (going : o.signal = .cont ∨ ∃ v, o.signal = .normal v) :
    ∃ snap i,
      st.cells[snapshot + 1]? = some (.scalar ty snap) ∧
        st.cells[0]? = some (.scalar ty i) ∧ i < snap := by
  cases snap : Atom.evalScalar ctx.width st.cells ty (.var (snapshot + 1)) <;>
    cases counter : Atom.evalScalar ctx.width st.cells ty (.var 0) <;>
    simp only [Exp.eval, guardTerm, State.tick, State.push, snap, counter, reduceCtorEq] at ran
  rename_i a b
  refine
    ⟨a, b, Atom.evalScalar_var.mp snap, Atom.evalScalar_var.mp counter,
      Nat.lt_of_not_le fun le => ?_⟩
  simp only [BinOp.apply, unsigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinOp.applyNat,
    Val.bool, Atom.evalScalar, Atom.eval, le] at ran
  obtain ⟨_, rfl⟩ := ran; rcases going with h | ⟨_, h⟩ <;> cases h

/-- A body that `guardSnapshot?` recognises starts with `guardTerm`. -/
private theorem guardSnapshot?_eq {body : Exp} {snapshot : Nat} (h : guardSnapshot? body = some snapshot) :
    ∃ ty rest, ty.signed = false ∧ body = .seq (guardTerm ty snapshot) rest := by
  unfold guardSnapshot? at h; (split at h <;> try contradiction); rename_i ty _ _
  (split at h <;> try contradiction); rename_i hc; cases h
  exact
    ⟨ty, _, by
      cases ty <;>
        first
        | rfl
        | (simp only [Scalar.signed] at hc; exact absurd trivial hc),
      rfl⟩

/-- A fact read with a default of none is the fact at that index. -/
public theorem Facts.getD_some {facts : Facts} {j : Nat} {k : SizeLin} (h : facts.getD j none = some k) :
    facts[j]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases found : facts[j]? with
  | none => simp only [found, Option.getD_none, reduceCtorEq] at h
  | some x =>
    simp only [found, Option.getD_some] at h; exact congrArg some h

/-- An atom's value is no larger than what `atomFact` says of it. -/
public theorem atomFact_sound {width : Width} {sizes : List Nat} {facts : Facts} {cells : List Val}
    {a : Atom} {v : Val} {b : SizeLin} (holds : FactsHold (SizeOk sizes) facts cells)
    (known : atomFact facts a = some b) (found : a.eval width cells = some v) :
    v.size ≤ b.eval sizes := by
  cases a with
  | var j => exact holds j b v (Facts.getD_some known) found
  | lit _ _ =>
    cases known; simp only [Atom.eval] at found; split at found <;> cases found;
    simp only [Val.size, SizeLin.eval_ofNat, Nat.le_refl]
  | unit => cases known

/-- Resolving a variable `j` with a fact in `facts` reads its cell and bounds its size. -/
private theorem resolve_var_size {ctx : Ctx} {sizes : List Nat} {facts : Facts} {st : State} {j : Nat}
    {k : SizeLin} {path : Path} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (fact : facts[j]? = some (some k)) (resolved : (Place.var j).resolve ctx.width st = some path) :
    ∃ cell, st.get path = some cell ∧ cell.size ≤ k.eval sizes := by
  simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
  have found := List.getElem?_eq_getElem ‹_›;
  refine ⟨st.cells[j], ?_, holds j k st.cells[j] fact found⟩
  simp only [State.get, State.cellAt, Val.get,
    show st.cells.length - 1 - j < st.cells.length by omega, ↓reduceIte,
    show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega, found]

private theorem length_mapM_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by
    cases h; rfl
  | _ :: _, _, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, hr, rfl⟩ := h; simp [length_mapM_eq hr]

private theorem atomFact_evalScalar {width : Width} {sizes : List Nat} {facts : Facts}
    {cells : List Val} {a : Atom} {ty : Scalar} {n : Nat} {k : SizeLin}
    (holds : FactsHold (SizeOk sizes) facts cells) (known : atomFact facts a = some k)
    (found : a.evalScalar width cells ty = some n) : n ≤ k.eval sizes := by
  simp only [Atom.evalScalar] at found; split at found <;> (try split at found) <;> cases found
  have hsz := atomFact_sound holds known (v := .scalar _ n) ‹_›
  simp only [Val.size] at hsz; exact hsz

/-- The value a variable is bound to is no larger than what `factOf` says of it. -/
public theorem factOf_sound {ctx : Ctx} {sizes : List Nat} {facts : Facts} {bound : Exp} {st st' : State}
    {v : Val} {k : SizeLin} (holds : FactsHold (SizeOk sizes) facts st.cells)
    (known : factOf facts bound = some k) (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    v.size ≤ k.eval sizes := by
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran; cases same;
    exact atomFact_sound holds known found
  | len p =>
    cases p with
    | var _ =>
      simp only [Exp.eval] at ran; split at ran <;> try contradiction
      obtain ⟨cell, get, sizeLe⟩ := resolve_var_size holds (Facts.getD_some known) ‹_›
      simp only [get] at ran; cases cell <;> simp only [reduceCtorEq] at ran
      all_goals cases ran; simp only [Val.size] at sizeLe ⊢; exact sizeLe
    | _ => simp only [factOf, reduceCtorEq] at known
  | slice _ p lo hi =>
    simp only [factOf, sliceFact, sliceBoundOf] at known; simp only [Exp.eval] at ran;
    split at ran <;> try contradiction
    rename_i path l h hres _ hiIs
    have byAtom a (ha : atomFact facts hi = some a) : v.size ≤ a.eval sizes := by
      have upper := atomFact_evalScalar holds ha hiIs
      (split at ran <;> try contradiction) <;>
        (split at ran <;> cases ran; simp only [Val.size]; omega)
    have byPlace b (hb : placeFact facts p = some b) : v.size ≤ b.eval sizes := by
      cases p with
      | var _ =>
        simp only [placeFact] at hb
        obtain ⟨cell, get, sizeLe⟩ := resolve_var_size holds (Facts.getD_some hb) hres
        simp only [get] at ran;
        cases cell <;> simp only [reduceCtorEq] at ran <;>
          ((split at ran <;> cases ran); simp only [Val.size] at sizeLe ⊢; omega)
      | _ => cases hb
    cases ha : atomFact facts hi <;> cases hb : placeFact facts p <;>
      simp only [ha, hb, Option.some.injEq, reduceCtorEq] at known <;>
      (try split at known) <;>
      cases known <;>
      first
      | exact byPlace _ hb
      | exact byAtom _ ha
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      cases known; obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap, Nat.le_refl]
    | _ => cases known
  | letIn _ bound body =>
    simp only [factOf] at known; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v₁ st1 hb; obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran; cases o2;
      cases popEq
      have holds' :
        FactsHold (SizeOk sizes) (letFact facts bound body :: Facts.after facts bound)
          (st1.push v₁).cells :=
        (FactsHold.after_eval sizeOk_set (st := st.tick) holds hb).push
          fun b (hbFact : letFact facts bound body = some b) =>
          factOf_sound (st := st.tick) holds
            (by
              unfold letFact at hbFact;
              split at hbFact <;>
                first
                | exact hbFact
                | cases hbFact)
            hb
      exact factOf_sound holds' known ranBody
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | seq first second =>
    simp only [factOf] at known; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · exact factOf_sound (FactsHold.after_eval sizeOk_set (st := st.tick) holds ‹_›) known ran
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | ite c th el =>
    simp only [factOf] at known
    cases hth : factOf facts th <;> cases hel : factOf facts el <;>
      simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
    subst known; rename_i a b; have joinLe := SizeLin.le_eval_join a b sizes
    simp only [Exp.eval] at ran;
    (split at ran <;> try cases ran) <;>
      first
      | (have := factOf_sound (st := st.tick) holds hth ran; omega)
      | (have := factOf_sound (st := st.tick) holds hel ran; omega)
  | _ => simp only [factOf, reduceCtorEq] at known
private theorem joinList_length :
    ∀ {as bs : List FieldFact} {k : Nat},
      k < (FieldFact.joinList as bs).length → k < as.length ∧ k < bs.length
  | [], _, _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, [], _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, _ :: _, 0, _ => by simp
  | _ :: as, _ :: bs, k + 1, hk => by
    simp only [FieldFact.joinList, List.length_cons] at hk
    have := joinList_length (as := as) (bs := bs) (k := k) (by omega)
    exact ⟨by simp; omega, by simp; omega⟩

private theorem joinList_getElem :
    ∀ {as bs : List FieldFact} {k : Nat} (hk : k < (FieldFact.joinList as bs).length),
      (FieldFact.joinList as bs)[k] =
      (FieldFact.join (as[k]'(joinList_length hk).1) (bs[k]'(joinList_length hk).2))
  | [], _, _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, [], _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, _ :: _, 0, _ => rfl
  | _ :: as, _ :: bs, k + 1, hk =>
    joinList_getElem (as := as) (bs := bs) (k := k) (by simpa [FieldFact.joinList] using hk)

private theorem FieldOk.join_left {sizes : List Nat} :
    ∀ (a b : FieldFact) (v : Val), FieldOk (SizeOk sizes) a v → FieldOk (SizeOk sizes) (a.join b) v
  | .leaf (some x), .leaf (some y), v, h => by
    simp only [FieldFact.join, FieldOk] at h ⊢
    exact Nat.le_trans h (SizeLin.le_eval_join x y sizes).1
  | .leaf none, b, _, _ => by cases b <;> simp [FieldFact.join]
  | .leaf (some _), .leaf none, _, _ => by simp [FieldFact.join]
  | .leaf b, .fields fs, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields _, .leaf b, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields as, .fields bs, .agg vs, h => by
    simp only [FieldFact.join, FieldOk] at h ⊢
    intro k hk w hw
    rw [joinList_getElem hk]
    have hk1 := (joinList_length hk).1
    have hmem : as[k] ∈ as := List.getElem_mem hk1
    exact FieldOk.join_left as[k] (bs[k]'(joinList_length hk).2) w (h k hk1 w hw)
  | .fields _, .fields _, .scalar .., _ | .fields _, .fields _, .unit, _ |
    .fields _, .fields _, .enum .., _ | .fields _, .fields _, .ref _, _ |
    .fields _, .fields _, .slice .., _ => by simp [FieldFact.join]
termination_by a => sizeOf a
decreasing_by exact FieldFact.sizeOf_lt_of_mem hmem

private theorem FieldOk.join_right {sizes : List Nat} :
    ∀ (a b : FieldFact) (v : Val), FieldOk (SizeOk sizes) b v → FieldOk (SizeOk sizes) (a.join b) v
  | .leaf (some x), .leaf (some y), v, h => by
    simp only [FieldFact.join, FieldOk] at h ⊢
    exact Nat.le_trans h (SizeLin.le_eval_join x y sizes).2
  | .leaf none, b, _, _ => by cases b <;> simp [FieldFact.join]
  | .leaf (some _), .leaf none, _, _ => by simp [FieldFact.join]
  | .leaf b, .fields fs, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields _, .leaf b, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields as, .fields bs, .agg vs, h => by
    simp only [FieldFact.join, FieldOk] at h ⊢
    intro k hk w hw
    rw [joinList_getElem hk]
    have hk1 := (joinList_length hk).1
    have hmem : as[k] ∈ as := List.getElem_mem hk1
    exact FieldOk.join_right as[k] (bs[k]'(joinList_length hk).2) w
      (h k (joinList_length hk).2 w hw)
  | .fields _, .fields _, .scalar .., _ | .fields _, .fields _, .unit, _ |
    .fields _, .fields _, .enum .., _ | .fields _, .fields _, .ref _, _ |
    .fields _, .fields _, .slice .., _ => by simp [FieldFact.join]
termination_by a => sizeOf a
decreasing_by exact FieldFact.sizeOf_lt_of_mem hmem

private theorem atomFieldFact_sound {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} {a : Atom} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff cells) (found : a.eval width cells = some v) :
    FieldOk (SizeOk sizes) (atomFieldFact ff a) v := by
  cases a with
  | var j =>
    simp only [atomFieldFact, List.getD_eq_getElem?_getD]
    cases hfj : ff[j]? with
    | none => simp
    | some f => exact holds j f v hfj found
  | lit _ _ =>
    simp only [Atom.eval] at found; split at found <;> cases found
    simp only [atomFieldFact, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, Nat.le_refl]
  | unit => simp [atomFieldFact]

private theorem FieldOk.proj {ok : SizeLin → Val → Prop} :
    ∀ (f : FieldFact) (k : Nat) (v w : Val),
      FieldOk ok f v → v.get [k] = some w → FieldOk ok (f.proj k) w
  | .leaf _, _, _, _, _, _ => by simp [FieldFact.proj]
  | .fields fs, k, v, w, hok, hget => by
    cases v <;> simp only [Val.get, reduceCtorEq] at hget
    rename_i elems
    split at hget <;> try contradiction
    rename_i hk
    cases hget
    simp only [FieldFact.proj, List.getD_eq_getElem?_getD]
    cases hfk : fs[k]? with
    | none => change FieldOk ok (.leaf none) w; rw [FieldOk.eq_def]; trivial
    | some fk =>
      have hklt : k < fs.length := (List.getElem?_eq_some_iff.mp hfk).1
      have hfeq : fs[k] = fk := by
        have := List.getElem?_eq_getElem hklt
        rw [hfk] at this; exact Option.some.inj this.symm
      rw [← hfeq]
      simp only [FieldOk] at hok
      exact hok k hklt w hk

private theorem Val.get_snoc_inv {v w : Val} {sel : List Nat} {k : Nat}
    (h : v.get (sel ++ [k]) = some w) : ∃ mid, v.get sel = some mid ∧ mid.get [k] = some w := by
  induction sel generalizing v with
  | nil => exact ⟨v, rfl, h⟩
  | cons s rest ih =>
    cases v <;> simp only [List.cons_append, Val.get, reduceCtorEq] at h
    split at h <;> try contradiction
    rename_i hs
    obtain ⟨mid, hm1, hm2⟩ := ih h
    exact ⟨mid, by simp [Val.get, hs, hm1], hm2⟩

private theorem placeFieldFact_sound {ctx : Ctx} {sizes : List Nat} {ff : FieldFacts}
    {st : State} :
    ∀ {p : Place} {path : Path} {v : Val},
      FieldFactsHold (SizeOk sizes) ff st.cells →
      p.resolve ctx.width st = some path → st.get path = some v →
      FieldOk (SizeOk sizes) (placeFieldFact ff p) v
  | .var j, path, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved; split at resolved <;> cases resolved
    simp only [State.get] at hget
    split at hget <;> try contradiction
    next cell hcell =>
      simp only [Val.get] at hget; cases hget
      simp only [State.cellAt] at hcell; split at hcell <;> try contradiction
      have hcell' : st.cells[j]? = some v := by
        simpa [show st.cells.length - 1 - (st.cells.length - 1 - j) = j by omega] using hcell
      simp only [placeFieldFact, List.getD_eq_getElem?_getD]
      cases hfj : ff[j]? with
      | none => simp
      | some f => exact holds j f v hfj hcell'
  | .field base k, path, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    rename_i bp hbp
    simp only [State.get, State.cellAt] at hget
    split at hget <;> try contradiction
    next cell hcell =>
      obtain ⟨mid, hmid, hvk⟩ := Val.get_snoc_inv hget
      have hgetMid : st.get bp = some mid := by
        simp only [State.get, State.cellAt, hcell, hmid]
      exact FieldOk.proj (placeFieldFact ff base) k mid v
        (placeFieldFact_sound holds hbp hgetMid) hvk
  | .index _ _, _, _, _, _, _ | .deref _, _, _, _, _, _ => by simp [placeFieldFact]

private theorem atomFieldFact_evalScalar {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} {a : Atom} {ty : Scalar} {n : Nat} {k : SizeLin}
    (holds : FieldFactsHold (SizeOk sizes) ff cells)
    (known : (atomFieldFact ff a).bound? = some k)
    (found : a.evalScalar width cells ty = some n) : n ≤ k.eval sizes := by
  simp only [Atom.evalScalar] at found; split at found <;> (try split at found) <;> cases found
  have hok := atomFieldFact_sound holds ‹_›
  cases haf : atomFieldFact ff a with
  | leaf ob =>
    rw [haf] at known hok
    cases ob with
    | none => cases known
    | some b => cases known; simpa [FieldOk, SizeOk, Val.size] using hok
  | fields _ => rw [haf] at known; cases known

private theorem fieldFactOf_sound {ctx : Ctx} {sizes : List Nat} {safe : SafeRefs}
    {ff : FieldFacts} {bound : Exp} {st st' : State} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (sHolds : SafeRefsHold safe ff st.cells)
    (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    FieldOk (SizeOk sizes) (fieldFactOf safe ff bound) v := by
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran; cases same
    exact atomFieldFact_sound holds found
  | read p =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    obtain ⟨w, hget, same⟩ := Option.map_eq_some_iff.mp ran; cases same
    exact placeFieldFact_sound holds ‹_› hget
  | len p =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    next path hres =>
      cases hget : st.get path with
      | none => simp [hget] at ran
      | some cell =>
        rw [hget] at ran
        have hok := placeFieldFact_sound holds hres hget
        cases cell <;> simp at ran
        all_goals
          cases ran
          cases hpf : placeFieldFact ff p with
          | fields _ => simp [fieldFactOf, hpf, FieldFact.bound?]
          | leaf ob =>
            cases ob with
            | none => simp [fieldFactOf, hpf, FieldFact.bound?]
            | some b =>
              rw [hpf] at hok
              simpa [fieldFactOf, hpf, FieldFact.bound?, FieldOk, SizeOk, Val.size] using hok
  | slice _ p lo hi =>
    simp only [Exp.eval] at ran; split at ran <;> try contradiction
    rename_i path l h hres _ hiIs
    simp only [fieldFactOf]
    have byAtom a (ha : (atomFieldFact ff hi).bound? = some a) : FieldOk (SizeOk sizes) (.leaf (some a)) v := by
      have upper := atomFieldFact_evalScalar holds ha hiIs
      (split at ran <;> try contradiction) <;>
        (split at ran <;> cases ran; simp only [FieldOk, SizeOk, Val.size]; omega)
    have byPlace b (hb : (placeFieldFact ff p).bound? = some b) : FieldOk (SizeOk sizes) (.leaf (some b)) v := by
      (split at ran <;> try contradiction) <;>
        (rename_i hget;
         have hok := placeFieldFact_sound holds hres hget;
         cases hpf : placeFieldFact ff p with
         | fields _ => rw [hpf] at hb; cases hb
         | leaf ob =>
           rw [hpf] at hb hok
           cases ob with
           | none => cases hb
           | some b' =>
             cases hb
             (split at ran <;> cases ran); simp only [FieldOk, SizeOk, Val.size] at hok ⊢; omega)
    simp only [sliceBoundOf]
    cases ha : (atomFieldFact ff hi).bound? <;> cases hb : (placeFieldFact ff p).bound? <;>
      simp only [] <;> (try split) <;>
      first
      | exact byPlace _ hb
      | exact byAtom _ ha
      | exact (by simp)
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      simp only [Exp.eval] at ran
      obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [fieldFactOf, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap,
        Nat.le_refl]
    | struct _ _ =>
      simp only [Exp.eval] at ran
      obtain ⟨vs, hmap, same⟩ := Option.map_eq_some_iff.mp ran; cases same
      simp only [fieldFactOf, FieldOk]
      intro k hk w hw
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      have harg : ∀ {xs : List Atom} {vs : List Val} {k : Nat},
          xs.mapM (Atom.eval ctx.width st.cells) = some vs → vs[k]? = some w →
            ∃ a, xs[k]? = some a ∧ a.eval ctx.width st.cells = some w := by
        intro xs
        induction xs with
        | nil => intro vs k hm hw; simp at hm; cases hm; cases hw
        | cons a as ih =>
          intro vs k hm hw
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
          obtain ⟨v0, hv0, vs', hvs', rfl⟩ := hm
          cases k with
          | zero => cases hw; exact ⟨a, rfl, hv0⟩
          | succ k => exact ih hvs' hw
      obtain ⟨a, ha, hwa⟩ := harg hmap hw
      have hakeq : args[k] = a := by
        have := List.getElem?_eq_getElem hk
        rw [this] at ha; exact Option.some.inj ha
      rw [hakeq]
      exact atomFieldFact_sound holds hwa
    | _ => simp only [fieldFactOf, FieldOk]
  | letIn _ bound body =>
    simp only [fieldFactOf] at *; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v₁ st1 hb
      obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran; cases o2; cases popEq
      have hbf := fieldFactOf_sound (st := st.tick) holds sHolds hb
      have holds1 : FieldFactsHold (SizeOk sizes) (FieldFacts.after safe ff bound) st1.cells :=
        FieldFactsHold.after_eval sizeOk_set (st := st.tick) holds sHolds hb
      have sHolds1 : SafeRefsHold (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st1.cells := by
        unfold SafeRefs.after FieldFacts.after
        split
        · have ⟨_, len1, same1⟩ := Exp.eval_keepsField_facts ctx sizeOk_set bound safe ff st.tick _ ‹_› holds sHolds hb
          exact sHolds.preserved len1 same1
        · intro j v hj; simp at hj
      have hSafe0 : letSafe safe ff bound = true → SafeRef (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st1.cells.length v₁ := by
        intro ls
        have hkb : bound.keepsField safe ff = true := by
          cases bound with
          | borrow _ _ | slice _ _ _ _ | atom _ => rfl
          | _ => cases ls
        simp only [SafeRefs.after, FieldFacts.after, hkb, ↓reduceIte]
        have ⟨_, len1, _⟩ := Exp.eval_keepsField_facts ctx sizeOk_set bound safe ff st.tick _ hkb holds sHolds hb
        exact letSafe_holds (st := st.tick) sHolds len1 ls hb
      have holds' :
          FieldFactsHold (SizeOk sizes)
            ((if body.keepsField
                (if (fieldFactOf safe ff bound).isLeaf then
                  letSafe safe ff bound :: SafeRefs.after safe ff bound
                else [])
                [fieldFactOf safe ff bound] then
              fieldFactOf safe ff bound
            else .leaf none) :: FieldFacts.after safe ff bound)
            (st1.push v₁).cells :=
        holds1.push (by
          by_cases hk : body.keepsField
              (if (fieldFactOf safe ff bound).isLeaf then
                letSafe safe ff bound :: SafeRefs.after safe ff bound
              else [])
              [fieldFactOf safe ff bound] = true
          · simp [hk, hbf]
          · simp [hk, FieldOk])
      have sHolds' :
          SafeRefsHold
            (if (fieldFactOf safe ff bound).isLeaf then
              letSafe safe ff bound :: SafeRefs.after safe ff bound
            else [])
            ((if body.keepsField
                (if (fieldFactOf safe ff bound).isLeaf then
                  letSafe safe ff bound :: SafeRefs.after safe ff bound
                else [])
                [fieldFactOf safe ff bound] then
              fieldFactOf safe ff bound
            else .leaf none) :: FieldFacts.after safe ff bound)
            (st1.push v₁).cells := by
        split
        · rename_i hleaf
          have hPushPath : ∀ {w}, SafeRef (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st1.cells.length w →
              SafeRef (letSafe safe ff bound :: SafeRefs.after safe ff bound)
                ((if body.keepsField (letSafe safe ff bound :: SafeRefs.after safe ff bound)
                    [fieldFactOf safe ff bound] then
                  fieldFactOf safe ff bound
                else .leaf none) :: FieldFacts.after safe ff bound) (v₁ :: st1.cells).length w := by
            intro w hw
            have hsp : ∀ p, SafePath (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st1.cells.length p →
                SafePath (letSafe safe ff bound :: SafeRefs.after safe ff bound)
                  ((if body.keepsField (letSafe safe ff bound :: SafeRefs.after safe ff bound)
                      [fieldFactOf safe ff bound] then
                    fieldFactOf safe ff bound
                  else .leaf none) :: FieldFacts.after safe ff bound) (st1.cells.length + 1) p := by
              intro p hp
              rcases hp with ⟨hsel, hll⟩ | ⟨hlt, hk, hns⟩
              · refine .inl ⟨hsel, ?_⟩
                rw [List.all_cons, hll]
                split <;> simp [hleaf] <;> rfl
              · refine .inr ⟨by omega, ?_, ?_⟩
                · have hidx : st1.cells.length + 1 - 1 - p.root = (st1.cells.length - 1 - p.root) + 1 := by omega
                  simp only [hidx, List.getD_cons_succ]; exact hk
                · have hidx : st1.cells.length + 1 - 1 - p.root = (st1.cells.length - 1 - p.root) + 1 := by omega
                  simp only [hidx, List.getD_cons_succ]; exact hns
            rcases hw with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
            · exact .inl ⟨p, rfl, hsp p hp⟩
            · exact .inr ⟨a, s, l, rfl, hsp a ha⟩
          intro j v hj hv
          cases j with
          | zero =>
            cases hv; simp only [List.getD_cons_zero] at hj
            exact hPushPath (hSafe0 hj)
          | succ j =>
            simp only [List.getD_cons_succ] at hj
            simp only [State.push, List.getElem?_cons_succ] at hv
            exact hPushPath (sHolds1 j v hj hv)
        · intro j v hj; simp at hj
      exact fieldFactOf_sound holds' sHolds' ranBody
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | seq first second =>
    simp only [fieldFactOf]; simp only [Exp.eval] at ran; split at ran <;> try contradiction
    · rename_i v1 st1 hf
      have holds1 := FieldFactsHold.after_eval sizeOk_set (st := st.tick) holds sHolds hf
      have sHolds1 : SafeRefsHold (SafeRefs.after safe ff first) (FieldFacts.after safe ff first) st1.cells := by
        unfold SafeRefs.after FieldFacts.after
        split
        · have ⟨_, len1, same1⟩ := Exp.eval_keepsField_facts ctx sizeOk_set first safe ff st.tick _ ‹_› holds sHolds hf
          exact sHolds.preserved len1 same1
        · intro j v hj; simp at hj
      exact fieldFactOf_sound holds1 sHolds1 ran
    · rename_i notNorm _; cases ran; exact absurd rfl (notNorm _)
  | ite c th el =>
    simp only [fieldFactOf]; simp only [Exp.eval] at ran
    (split at ran <;> try cases ran)
    · exact FieldOk.join_left _ _ _ (fieldFactOf_sound (st := st.tick) holds sHolds ran)
    · exact FieldOk.join_right _ _ _ (fieldFactOf_sound (st := st.tick) holds sHolds ran)
  | _ => simp only [fieldFactOf, FieldOk]

private theorem holds_letInField {ctx : Ctx} {sizes : List Nat} {safe : SafeRefs}
    {ff : FieldFacts} {bound body : Exp} {st st' : State} {v : Val}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (sHolds : SafeRefsHold safe ff st.cells)
    (ran : bound.eval ctx st.tick = some ⟨.normal v, st'⟩) :
    FieldFactsHold (SizeOk sizes) (letFieldFact safe ff bound body :: FieldFacts.after safe ff bound)
        (st'.push v).cells ∧
      SafeRefsHold
        (if (letFieldFact safe ff bound body).isLeaf then
          letSafe safe ff bound :: SafeRefs.after safe ff bound
        else [])
        (letFieldFact safe ff bound body :: FieldFacts.after safe ff bound)
        (st'.push v).cells := by
  have holds1 := FieldFactsHold.after_eval sizeOk_set (st := st.tick) holds sHolds ran
  have hbf := fieldFactOf_sound (st := st.tick) holds sHolds ran
  have hlfOk : FieldOk (SizeOk sizes) (letFieldFact safe ff bound body) v := by
    unfold letFieldFact
    dsimp only
    by_cases hk : body.keepsField
        (if (fieldFactOf safe ff bound).isLeaf then
          letSafe safe ff bound :: SafeRefs.after safe ff bound
        else [])
        [fieldFactOf safe ff bound] = true
    · simp [hk, hbf]
    · simp [hk]; try (rw [FieldOk.eq_def]; trivial)
  refine ⟨holds1.push hlfOk, ?_⟩
  split
  · rename_i hleaf
    have sHolds1 : SafeRefsHold (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st'.cells := by
      unfold SafeRefs.after FieldFacts.after
      split
      · have ⟨_, len1, same1⟩ := Exp.eval_keepsField_facts ctx sizeOk_set bound safe ff st.tick _ ‹_› holds sHolds ran
        exact sHolds.preserved len1 same1
      · intro j w hj; simp at hj
    have hSafe0 : letSafe safe ff bound = true → SafeRef (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st'.cells.length v := by
      intro ls
      have hkb : bound.keepsField safe ff = true := by
        cases bound with
        | borrow _ _ | slice _ _ _ _ | atom _ => rfl
        | _ => cases ls
      simp only [SafeRefs.after, FieldFacts.after, hkb, ↓reduceIte]
      have ⟨_, len1, _⟩ := Exp.eval_keepsField_facts ctx sizeOk_set bound safe ff st.tick _ hkb holds sHolds ran
      exact letSafe_holds (st := st.tick) sHolds len1 ls ran
    have hPushPath : ∀ {w}, SafeRef (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st'.cells.length w →
        SafeRef (letSafe safe ff bound :: SafeRefs.after safe ff bound)
          (letFieldFact safe ff bound body :: FieldFacts.after safe ff bound) (v :: st'.cells).length w := by
      intro w hw
      have hsp : ∀ p, SafePath (SafeRefs.after safe ff bound) (FieldFacts.after safe ff bound) st'.cells.length p →
          SafePath (letSafe safe ff bound :: SafeRefs.after safe ff bound)
            (letFieldFact safe ff bound body :: FieldFacts.after safe ff bound) (st'.cells.length + 1) p := by
        intro p hp
        rcases hp with ⟨hsel, hll⟩ | ⟨hlt, hk, hns⟩
        · exact .inl ⟨hsel, by rw [List.all_cons, hleaf, hll]; rfl⟩
        · refine .inr ⟨by omega, ?_, ?_⟩
          · have hidx : st'.cells.length + 1 - 1 - p.root = (st'.cells.length - 1 - p.root) + 1 := by omega
            simp only [hidx, List.getD_cons_succ]; exact hk
          · have hidx : st'.cells.length + 1 - 1 - p.root = (st'.cells.length - 1 - p.root) + 1 := by omega
            simp only [hidx, List.getD_cons_succ]; exact hns
      rcases hw with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
      · exact .inl ⟨p, rfl, hsp p hp⟩
      · exact .inr ⟨a, s, l, rfl, hsp a ha⟩
    intro j w hj hw
    cases j with
    | zero =>
      cases hw; simp only [List.getD_cons_zero] at hj
      exact hPushPath (hSafe0 hj)
    | succ j =>
      simp only [List.getD_cons_succ] at hj
      simp only [State.push, List.getElem?_cons_succ] at hw
      exact hPushPath (sHolds1 j w hj hw)
  · intro j w hj; simp at hj

private theorem onlyFieldFact_hold {sizes : List Nat} {ff : FieldFacts} {cells : List Val}
    {snapshot : Nat} {b : SizeLin} (holds : FieldFactsHold (SizeOk sizes) ff cells)
    (hb : (ff.getD snapshot (.leaf none)).bound? = some b) :
    FieldFactsHold (SizeOk sizes) (onlyFieldFact snapshot b) cells := by
  intro i f v hf hv
  simp only [onlyFieldFact] at hf
  by_cases hi : i < snapshot
  · rw [List.getElem?_append_left (by simp [hi])] at hf
    simp only [List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at hf
    cases hf; simp
  · have heq : i = snapshot := by
      have hlen : i < snapshot + 1 := by
        have := (List.getElem?_eq_some_iff.mp hf).1
        simp only [List.length_append, List.length_replicate, List.length_singleton] at this
        omega
      omega
    subst heq
    rw [List.getElem?_append_right (by simp)] at hf
    simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hf
    cases hf
    simp only [List.getD_eq_getElem?_getD] at hb
    cases hfs : ff[i]? with
    | none => rw [hfs] at hb; simp [FieldFact.bound?] at hb
    | some f' =>
      rw [hfs] at hb
      cases f' with
      | fields _ => simp [FieldFact.bound?] at hb
      | leaf ob =>
        cases ob with
        | none => simp [FieldFact.bound?] at hb
        | some b' =>
          simp only [Option.getD_some, FieldFact.bound?, Option.some.injEq] at hb
          cases hb
          exact holds i (.leaf (some b)) v hfs hv

private theorem safeRefsHold_onlyFieldFact {safe : SafeRefs} {ff : FieldFacts} {cells : List Val}
    {snapshot : Nat} {b : SizeLin} (sHolds : SafeRefsHold safe ff cells)
    (hb : (ff.getD snapshot (.leaf none)).bound? = some b) :
    SafeRefsHold safe (onlyFieldFact snapshot b) cells := by
  intro j v hj hv
  have hsr := sHolds j v hj hv
  have hkeeps (p : Path) (hp : SafePath safe ff cells.length p) :
      SafePath safe (onlyFieldFact snapshot b) cells.length p := by
    have hleaf : (onlyFieldFact snapshot b).all (·.isLeaf) = true := by
      simp [onlyFieldFact, FieldFact.isLeaf]
    rcases hp with ⟨hsel, _⟩ | ⟨hlt, hk, hns⟩
    · exact .inl ⟨hsel, hleaf⟩
    · cases hsel' : p.sel with
      | cons _ _ => exact .inl ⟨by simp [hsel'], hleaf⟩
      | nil =>
        refine .inr ⟨hlt, ?_, fun _ => hns hsel'⟩
        simp only [onlyFieldFact, List.getD_eq_getElem?_getD]
        by_cases heq : cells.length - 1 - p.root = snapshot
        · rw [heq, List.getElem?_append_right (by simp)]
          simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
          simp only [List.getD_eq_getElem?_getD] at hb
          cases hfs : ff[snapshot]? with
          | none => rw [hfs] at hb; simp [FieldFact.bound?] at hb
          | some f' =>
            rw [hfs] at hb
            cases f' with
            | fields _ => simp [FieldFact.bound?] at hb
            | leaf ob =>
              cases ob with
              | none => simp [FieldFact.bound?] at hb
              | some b' =>
                rw [hsel', heq, List.getD_eq_getElem?_getD, hfs] at hk
                simp [FieldFact.keepsAt] at hk
        · by_cases hlt' : cells.length - 1 - p.root < snapshot
          · rw [List.getElem?_append_left (by simp [hlt'])]
            simp [hlt', FieldFact.keepsAt]
          · rw [List.getElem?_append_right (by simp; omega)]
            have hne : cells.length - 1 - p.root - snapshot ≠ 0 := by omega
            cases hsub : cells.length - 1 - p.root - snapshot with
            | zero => exact absurd hsub hne
            | succ k => simp [hsub, hsel', FieldFact.keepsAt]
  rcases hsr with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
  · exact .inl ⟨p, rfl, hkeeps p hp⟩
  · exact .inr ⟨a, s, l, rfl, hkeeps a ha⟩

/-- **A loop's steps stay within `loopBoundOf`.** -/
private theorem loop_steps_sizedField {ctx : Ctx} {sizes : List Nat} {safe : SafeRefs}
    {ff : FieldFacts} {ty : Scalar} {hi : Atom} {limit : Nat} {body : Exp} {st : State}
    {out : Outcome} {l h : Nat}
    (holds : FieldFactsHold (SizeOk sizes) ff st.cells)
    (sHolds : SafeRefsHold safe ff st.cells)
    (hiIs : hi.evalScalar ctx.width st.cells ty = some h) (fits : h - l ≤ limit)
    (bodyLe :
      ∀ s o,
        FieldFactsHold (SizeOk sizes) (FieldFacts.after (false :: safe) (.leaf none :: ff) body)
            s.cells →
          SafeRefsHold (SafeRefs.after (false :: safe) (.leaf none :: ff) body)
            (FieldFacts.after (false :: safe) (.leaf none :: ff) body) s.cells →
          body.eval ctx s = some o →
          o.state.steps ≤
            s.steps +
              (body.sizedField (SafeRefs.after (false :: safe) (.leaf none :: ff) body)
                (FieldFacts.after (false :: safe) (.leaf none :: ff) body)).eval sizes)
    (ran :
      Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) (h - l) l
          st.tick =
        some out) :
    out.state.steps ≤
      st.steps +
        (loopBoundOf
            (match hi with | .var j => (ff.getD j (.leaf none)).bound? | _ => none)
            (guardedBoundField safe ff body) limit
            (body.sizedField (SafeRefs.after (false :: safe) (.leaf none :: ff) body)
              (FieldFacts.after (false :: safe) (.leaf none :: ff) body))).eval
          sizes := by
  generalize bodyBound :
    body.sizedField (SafeRefs.after (false :: safe) (.leaf none :: ff) body)
      (FieldFacts.after (false :: safe) (.leaf none :: ff) body) = B at bodyLe ⊢
  let P : State → Prop := fun s =>
    (body.keepsField (false :: safe) (.leaf none :: ff) = true →
      FieldFactsHold (SizeOk sizes) ff s.cells ∧ SafeRefsHold safe ff s.cells) ∧
    (∀ snapshot b, (ff.getD snapshot (.leaf none)).bound? = some b →
      body.keepsField (false :: safe) (.leaf none :: onlyFieldFact snapshot b) = true →
      FieldFactsHold (SizeOk sizes) (onlyFieldFact snapshot b) s.cells ∧
        SafeRefsHold safe (onlyFieldFact snapshot b) s.cells)
  have once (i : Nat) (s : State) (o : Outcome) (inv : P s)
    (ranOnce : (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some o) :
    o.state.steps ≤ s.steps + B.eval sizes ∧ P o.state := by
    obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
    have bodyFacts :
      FieldFactsHold (SizeOk sizes) (FieldFacts.after (false :: safe) (.leaf none :: ff) body)
        (s.push (.scalar ty i)).cells := by
      unfold FieldFacts.after
      split
      · exact (inv.1 ‹_›).1.push_none _
      · exact FieldFactsHold.nil _ _
    have bodySafe :
      SafeRefsHold (SafeRefs.after (false :: safe) (.leaf none :: ff) body)
        (FieldFacts.after (false :: safe) (.leaf none :: ff) body) (s.push (.scalar ty i)).cells := by
      unfold SafeRefs.after FieldFacts.after
      split
      · exact (inv.1 ‹_›).2.push (s₀ := false) (b₀ := none) (fun h => by cases h)
      · intro j v hj; simp at hj
    have hle := bodyLe _ _ bodyFacts bodySafe ranBody
    simp only [Outcome.pop, State.pop, State.push] at hle ⊢
    refine ⟨hle, ⟨fun keeps => ?_, fun snapshot b hb keeps => ?_⟩⟩
    · have ⟨h1, l1, s1⟩ :=
        Exp.eval_keepsField_facts ctx sizeOk_set body (false :: safe) (.leaf none :: ff) _ _ keeps
          ((inv.1 keeps).1.push_none _)
          ((inv.1 keeps).2.push (s₀ := false) (b₀ := none) (fun h => by cases h))
          ranBody
      refine ⟨h1.tail, ?_⟩
      intro j v hj hv
      have hsj := s1 (j + 1) (by simpa [List.getD_cons_succ] using hj)
      cases hc : ‹Outcome›.state.cells with
      | nil => simp [hc, State.push] at l1
      | cons _ cs =>
        simp only [hc, List.tail_cons] at hv l1
        simp only [hc, State.push, List.getElem?_cons_succ] at hsj
        rw [hsj] at hv
        have hlen : cs.length = s.cells.length := by simpa [State.push] using l1
        simpa [Outcome.pop, State.pop, hc, hlen] using (inv.1 keeps).2 j v hj hv
    · have ⟨h1, l1, s1⟩ :=
        Exp.eval_keepsField_facts ctx sizeOk_set body (false :: safe)
          (.leaf none :: onlyFieldFact snapshot b) _ _ keeps ((inv.2 snapshot b hb keeps).1.push_none _)
          ((inv.2 snapshot b hb keeps).2.push (s₀ := false) (b₀ := none) (fun h => by cases h)) ranBody
      refine ⟨h1.tail, ?_⟩
      intro j v hj hv
      have hsj := s1 (j + 1) (by simpa [List.getD_cons_succ] using hj)
      cases hc : ‹Outcome›.state.cells with
      | nil => simp [hc, State.push] at l1
      | cons _ cs =>
        simp only [hc, List.tail_cons] at hv l1
        simp only [hc, State.push, List.getElem?_cons_succ] at hsj
        rw [hsj] at hv
        have hlen : cs.length = s.cells.length := by simpa [State.push] using l1
        simpa [Outcome.pop, State.pop, hc, hlen] using (inv.2 snapshot b hb keeps).2 j v hj hv
  have initP : P st.tick :=
    ⟨fun _ => ⟨holds, sHolds⟩, fun snapshot b hb _ =>
      ⟨onlyFieldFact_hold holds hb, safeRefsHold_onlyFieldFact sHolds hb⟩⟩
  have counted (n : Nat) (le : h - l ≤ n) : out.state.steps ≤ st.steps + 1 + n * B.eval sizes :=
    Exp.iterate_steps_le (P := P) (stop := l + (h - l)) (h - l) l n st.tick out
      (fun i s o _ hi' inv ranOnce =>
        let ⟨le, keeps⟩ := once i s o inv ranOnce
        ⟨le, fun _ => ⟨keeps, hi'⟩⟩)
      (.inl le) initP ran
  have byKnown k (isConst : B.isConst = true)
      (known : (match hi with | .var j => (ff.getD j (.leaf none)).bound? | _ => none) = some k) :
      out.state.steps ≤ st.steps + (SizeLin.plus 1 (.scale B.const k)).eval sizes := by
    cases hi with
    | var j =>
      simp only [List.getD_eq_getElem?_getD] at known
      have hsz : h ≤ k.eval sizes := by
        cases hfj : ff[j]? with
        | none => rw [hfj] at known; simp [FieldFact.bound?] at known
        | some f =>
          rw [hfj] at known
          cases f with
          | fields _ => simp [FieldFact.bound?] at known
          | leaf ob =>
            cases ob with
            | none => simp [FieldFact.bound?] at known
            | some b' =>
              simp only [Option.getD_some, FieldFact.bound?, Option.some.injEq] at known
              cases known
              have := holds j (.leaf (some k)) _ hfj (Atom.evalScalar_var.mp hiIs)
              simpa [FieldOk, SizeOk, Val.size] using this
      have run := counted _ (Nat.le_trans (Nat.sub_le h l) hsz)
      have := Nat.mul_le_mul_right B.const hsz
      rw [SizeLin.eval_isConst isConst] at run; simp only [SizeLin.eval_plus, SizeLin.eval_scale]
      rw [Nat.mul_comm]; omega
    | _ => cases known
  have byGuard k (isConst : B.isConst = true) (guarded : guardedBoundField safe ff body = some k) :
      out.state.steps ≤ st.steps + (SizeLin.plus (1 + B.const) (.scale B.const k)).eval sizes := by
    simp only [guardedBoundField, Option.bind_eq_some_iff] at guarded
    obtain ⟨snapshot, isGuard, b, hb, guarded⟩ := guarded
    split at guarded <;> try contradiction
    cases guarded
    rename_i keeps
    obtain ⟨_, _, unsigned, rfl⟩ := guardSnapshot?_eq isGuard
    have stopped :=
      Exp.iterate_steps_le (P := P) (stop := k.eval sizes) (h - l) l (k.eval sizes + 1) st.tick out
        (fun i s o _ _ inv ranOnce => by
          obtain ⟨le, inv'⟩ := once i s o inv ranOnce; refine ⟨le, fun going => ⟨inv', ?_⟩⟩
          obtain ⟨_, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
          obtain ⟨snap, i', isSnap, isCounter, _⟩ := guard_continues unsigned ranBody going
          simp only [State.push, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.some.injEq, Val.scalar.injEq] at isSnap isCounter
          obtain ⟨-, rfl⟩ := isCounter
          have hsnap := (inv.2 snapshot k hb keeps).1 snapshot (.leaf (some k)) _
            (by simp [onlyFieldFact]) isSnap
          simp only [FieldOk, SizeOk, Val.size] at hsnap; omega)
        (.inr ⟨by omega, by omega⟩) initP ran
    simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst isConst, Nat.add_mul,
      Nat.one_mul, State.tick] at stopped ⊢
    rw [Nat.mul_comm B.const]; omega
  unfold loopBoundOf
  split
  · exact byKnown _ ‹_› ‹_›
  · exact byGuard _ ‹_› ‹_›
  · have := counted limit fits; have := Nat.mul_le_mul_right (B.eval sizes) fits
    simp only [SizeLin.eval_plus, SizeLin.eval_scale] at this ⊢; omega

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- **The steps of a run stay within `Exp.sizedField`**. -/
private theorem Exp.eval_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (e : Exp) (safe : SafeRefs) (ff : FieldFacts) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        SafeRefsHold safe ff st.cells →
        e.eval ctx st = some out → out.state.steps ≤ st.steps + (e.sizedField safe ff).eval sizes
  | .letIn _ bound body, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sizedField ctx sizes bound safe ff st.tick _ holds sHolds ran
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have ⟨hH, hS⟩ := holds_letInField (body := body) holds sHolds ran
      have second := Exp.eval_steps_sizedField ctx sizes body _ _ (st'.push v) o hH hS ranBody
      simp only [State.tick, State.push, Outcome.pop, State.pop] at first second ⊢; omega
    · have first := Exp.eval_steps_sizedField ctx sizes bound safe ff st.tick _ holds sHolds ‹_›
      cases h; simp only [State.tick] at first ⊢; omega
  | .assign p rhs, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v st' ran
      have first := Exp.eval_steps_sizedField ctx sizes rhs safe ff st.tick _ holds sHolds ran
      split at h <;> try contradiction
      obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
      have same : st''.steps = st'.steps := by
        unfold State.set at written; (repeat' split at written) <;> cases written; rfl
      simp only [State.tick, Outcome.value] at first ⊢; omega
    · have first := Exp.eval_steps_sizedField ctx sizes rhs safe ff st.tick _ holds sHolds ‹_›
      cases h; simp only [State.tick] at first ⊢; omega
  | .seq first second, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]; simp only [Exp.eval] at h
    split at h <;> try contradiction
    · rename_i v1 st1 hf
      have one := Exp.eval_steps_sizedField ctx sizes first safe ff st.tick _ holds sHolds hf
      have holds1 := FieldFactsHold.after_eval sizeOk_set (st := st.tick) holds sHolds hf
      have sHolds1 : SafeRefsHold (SafeRefs.after safe ff first) (FieldFacts.after safe ff first) st1.cells := by
        unfold SafeRefs.after FieldFacts.after
        split
        · have ⟨_, len1, same1⟩ := Exp.eval_keepsField_facts ctx sizeOk_set first safe ff st.tick _ ‹_› holds sHolds hf
          exact sHolds.preserved len1 same1
        · intro j v hj; simp at hj
      have two := Exp.eval_steps_sizedField ctx sizes second _ _ st1 out holds1 sHolds1 h
      simp only [State.tick] at one two ⊢; omega
    · have one := Exp.eval_steps_sizedField ctx sizes first safe ff st.tick _ holds sHolds ‹_›
      cases h; simp only [State.tick] at one ⊢; omega
  | .ite cond a b, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (a.sizedField safe ff) (b.sizedField safe ff) sizes
    simp only [Exp.eval] at h; split at h <;> try contradiction
    · have ha := Exp.eval_steps_sizedField ctx sizes a safe ff st.tick _ holds sHolds h
      simp only [State.tick] at ha ⊢; omega
    · have hb := Exp.eval_steps_sizedField ctx sizes b safe ff st.tick _ holds sHolds h
      simp only [State.tick] at hb ⊢; omega
  | .matchEnum scrut arms, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]; simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    have ha := ExpList.evalArm_steps_sizedField ctx sizes arms _ _ _ _ _
      (holds.push_none _) (sHolds.push (s₀ := false) (b₀ := none) (fun h => by cases h)) ran
    simp only [State.tick, State.push, Outcome.pop, State.pop] at ha ⊢; omega
  | .switch scrut cases arms dflt, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField, SizeLin.eval_plus]
    have := SizeLin.le_eval_join (arms.sizedField safe ff) (dflt.sizedField safe ff) sizes
    simp only [Exp.eval] at h; (repeat' split at h) <;> try contradiction
    · have ha := ExpList.evalArm_steps_sizedField ctx sizes arms safe ff _ st.tick _ holds sHolds h
      simp only [State.tick] at ha ⊢; omega
    · have hd := Exp.eval_steps_sizedField ctx sizes dflt safe ff st.tick _ holds sHolds h
      simp only [State.tick] at hd ⊢; omega
  | .loop ty lo hi limit body, safe, ff, st, out, holds, sHolds, h => by
    simp only [Exp.sizedField]; simp only [Exp.eval] at h; ((repeat' split at h) <;> try contradiction)
    rename_i hiIs fits
    exact
      loop_steps_sizedField holds sHolds hiIs fits
        (fun s o inv sInv ran => Exp.eval_steps_sizedField ctx sizes body _ _ s o inv sInv ran) h
  | .call .., _, _, st, out, _, _, h => by
    simp only [Exp.sizedField, SizeLin.eval_ofNat]; simp only [Exp.eval] at h; repeat' split at h
    all_goals
      first
      | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp)
      | (cases h; simp)
      | cases h
  | .atom _, _, _, _, _, _, _, h | .bin .., _, _, _, _, _, _, h |
    .checked .., _, _, _, _, _, _, h | .un .., _, _, _, _, _, _, h |
    .read _, _, _, _, _, _, _, h | .borrow .., _, _, _, _, _, _, h |
    .borrow2 .., _, _, _, _, _, _, h | .slice .., _, _, _, _, _, _, h |
    .len _, _, _, _, _, _, _, h | .mk .., _, _, _, _, _, _, h |
    .ctor .., _, _, _, _, _, _, h | .brk, _, _, _, _, _, _, h |
    .cont, _, _, _, _, _, _, h | .ret _, _, _, _, _, _, _, h => by
    simp only [Exp.sizedField, SizeLin.eval_ofNat]; exact (eval_leaf (by trivial) h).2
/-- The steps of a run of an arm stay within the largest bound of the arms. -/
private theorem ExpList.evalArm_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (arms : ExpList) (safe : SafeRefs) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        SafeRefsHold safe ff st.cells →
        arms.evalArm ctx k st = some out →
        out.state.steps ≤ st.steps + (arms.sizedField safe ff).eval sizes
  | .nil, _, _, _, _, _, _, _, h => by cases h
  | .cons arm rest, safe, ff, 0, st, out, holds, sHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField safe ff) (rest.sizedField safe ff) sizes
    have := Exp.eval_steps_sizedField ctx sizes arm safe ff st out holds sHolds h
    simp only [ExpList.sizedField]; omega
  | .cons arm rest, safe, ff, k + 1, st, out, holds, sHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField safe ff) (rest.sizedField safe ff) sizes
    have := ExpList.evalArm_steps_sizedField ctx sizes rest safe ff k st out holds sHolds h
    simp only [ExpList.sizedField]; omega
end

/-! ## A function's body from its entry cells -/

/-- The cell of each parameter at a call's entry is no larger than its argument: a slice
parameter's cell is a slice of the whole array passed, and any other parameter's cell is a
reference or the argument itself. -/
public theorem entryCells_params :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        en.params.length = vals.length ∧
          ∀ (k : Nat) (p v : Val), en.params[k]? = some p → vals[k]? = some v → p.size ≤ v.size
  | [], [], _, _, h => by
    cases h; exact ⟨rfl, fun _ _ _ hp => by cases hp⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: tys, v :: vals, _, en, h => by
    have mk {n : Nat} {p : Val} (tg : List Val → List Val) (hp : p.size ≤ v.size)
      (hm :
        (entryCells tys vals n).map
            (fun l => { params := p :: l.params, targets := tg l.targets }) =
          some en) :
      en.params.length = (v :: vals).length ∧
        ∀ (k : Nat) (p' v' : Val),
          en.params[k]? = some p' → (v :: vals)[k]? = some v' → p'.size ≤ v'.size := by
      obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp hm
      obtain ⟨len, sizes⟩ := entryCells_params tys vals n rest found
      refine ⟨by simp only [List.length_cons, len], fun k p' v' atP atV => ?_⟩
      cases k with
      | zero =>
        cases atP; cases atV; exact hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at atP atV; exact sizes k p' v' atP atV
    simp only [entryCells] at h; split at h <;> try cases h
    · exact
        mk (v :: ·)
          (by
            simp only [Val.size]; omega)
          h
    · exact
        mk (.agg _ :: ·)
          (by
            simp only [Val.size]; omega)
          h
    · exact mk id (Nat.le_refl _) h

/-- A call's entry cells exist only for as many arguments as parameters. -/
public theorem entryCells_length :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en → tys.length = vals.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: tys, _ :: vals, _, _, h => by
    simp only [entryCells] at h; split at h <;> try contradiction
    all_goals obtain ⟨_, found, -⟩ := Option.map_eq_some_iff.mp h
    all_goals simp only [List.length_cons, entryCells_length tys vals _ _ found]

/-- The facts of `entryFacts` hold of a call's entry cells. -/
private theorem entryFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    FactsHold (SizeOk (vals.map Val.size)) (entryFacts vals.length)
      (en.params.reverse ++ en.targets.reverse) := by
  obtain ⟨len, sizes⟩ := entryCells_params tys vals 0 en entry; intro i k w known found
  obtain ⟨inRange, isK⟩ := List.getElem?_eq_some_iff.mp known
  simp only [entryFacts, List.length_map, List.length_reverse, List.length_range] at inRange
  simp only [entryFacts, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, Option.some.injEq] at isK
  subst isK;
  rw [List.getElem?_append_left
      (by
        simp [len]; omega),
    List.getElem?_reverse
      (by
        simp [len]; omega)] at found
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  simpa [SizeOk, SizeLin.eval_single, List.getD_eq_getElem?_getD, atV] using
    sizes _ w v
      (by
        rw [len] at found; exact found)
      atV

private theorem entryCells_byRef :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        ∀ (k : Nat) (ty : Ty) (p : Val),
          tys[k]? = some ty → ty.isByRef = true → en.params[k]? = some p →
            (∃ root, p = .ref ⟨root, []⟩ ∧ next ≤ root ∧ root < next + en.targets.length) ∨
            (∃ root len, p = .slice ⟨root, []⟩ 0 len ∧ next ≤ root ∧ root < next + en.targets.length)
  | [], [], _, _, h, _, _, _, hty, _, _ => by cases hty
  | [], _ :: _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _, _ => by cases h
  | ty0 :: tys, v0 :: vals, next, en, h, k, ty, p, hty, hbr, hp => by
    simp only [entryCells] at h
    split at h <;> try contradiction
    · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        cases hty; cases hp
        exact .inl ⟨next, rfl, Nat.le_refl _, by simp⟩
      | succ k =>
        obtain ⟨root, rfl, hlo, hhi⟩ | ⟨root, len, rfl, hlo, hhi⟩ :=
          entryCells_byRef tys vals (next + 1) rest hrest k ty p hty hbr hp
        · exact .inl ⟨root, rfl, by omega, by simp; omega⟩
        · exact .inr ⟨root, len, rfl, by omega, by simp; omega⟩
    · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        cases hty; cases hp
        exact .inr ⟨next, _, rfl, Nat.le_refl _, by simp⟩
      | succ k =>
        obtain ⟨root, rfl, hlo, hhi⟩ | ⟨root, len, rfl, hlo, hhi⟩ :=
          entryCells_byRef tys vals (next + 1) rest hrest k ty p hty hbr hp
        · exact .inl ⟨root, rfl, by omega, by simp; omega⟩
        · exact .inr ⟨root, len, rfl, by omega, by simp; omega⟩
    · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        cases hty
        cases ty0 <;> simp_all [Ty.isByRef]
      | succ k =>
        exact entryCells_byRef tys vals next rest hrest k ty p hty hbr hp

private theorem entrySafeRefs_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    SafeRefsHold (entrySafeRefs tys) ((entryFacts vals.length).map FieldFact.leaf)
      (en.params.reverse ++ en.targets.reverse) := by
  have hlen := (entryCells_params tys vals 0 en entry).1
  have htlen := entryCells_length tys vals 0 en entry
  intro j v hj hv
  simp only [entrySafeRefs, List.getD_eq_getElem?_getD] at hj
  cases hjt : (tys.reverse.map (·.isByRef))[j]? with
  | none => rw [hjt] at hj; simp at hj
  | some b =>
    rw [hjt] at hj; simp only [Option.getD_some] at hj; subst hj
    obtain ⟨jlt, hjty⟩ := List.getElem?_eq_some_iff.mp hjt
    simp only [List.length_map, List.length_reverse] at jlt
    simp only [List.getElem_map, List.getElem_reverse] at hjty
    have hidx : tys.length - 1 - j < en.params.length := by omega
    rw [List.getElem?_append_left (by simp [hlen]; omega),
      List.getElem?_reverse (by simp [hlen]; omega)] at hv
    simp only [hlen, ← htlen] at hv
    have hty : tys[tys.length - 1 - j]? = some tys[tys.length - 1 - j] :=
      List.getElem?_eq_getElem (by omega)
    rcases entryCells_byRef tys vals 0 en entry (tys.length - 1 - j) _ v hty hjty hv with
      ⟨root, rfl, _, hhi⟩ | ⟨root, len, rfl, _, hhi⟩
    · refine .inl ⟨⟨root, []⟩, rfl, .inr ⟨by simp; omega, ?_, ?_⟩⟩
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [entryFacts, hlen]; omega)]
        rfl
      · intro _
        rw [entrySafeRefs, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hlen, htlen]; omega)]
        rfl
    · refine .inr ⟨⟨root, []⟩, 0, len, rfl, .inr ⟨by simp; omega, ?_, ?_⟩⟩
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [entryFacts, hlen]; omega)]
        rfl
      · intro _
        rw [entrySafeRefs, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hlen, htlen]; omega)]
        rfl

/-- **The steps of a function's body stay within `Fn.sized`** at the sizes of its arguments, from
its entry cells, by `Exp.eval_steps_sizedField` from `entryFacts` and `entrySafeRefs`. -/
public theorem Fn.steps_le_sized {ctx : Ctx} {f : Fn} {vals : List Val} {en : EntryCells} {world : World}
    {out : Outcome} (entry : entryCells f.sig.params vals 0 = some en)
    (ran :
      f.body.eval ctx { cells := en.params.reverse ++ en.targets.reverse, world, steps := 0 } =
        some out) :
    out.state.steps ≤ f.sized.eval (vals.map Val.size) := by
  simpa [Fn.sized, entryCells_length _ _ _ _ entry] using
    Exp.eval_steps_sizedField ctx (vals.map Val.size) f.body (entrySafeRefs f.sig.params)
      ((entryFacts vals.length).map FieldFact.leaf) _ out (entryFacts_hold entry).toField
      (by simpa [entryCells_length _ _ _ _ entry] using entrySafeRefs_hold entry) ran

end Millipede.Core
