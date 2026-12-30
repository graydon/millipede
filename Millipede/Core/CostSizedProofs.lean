module

public import Millipede.Core.CostSized

/-!
# The steps of a run stay within the bound in the sizes of the arguments

`Exp.eval_keeps_facts` proves that a term passing `Exp.keeps` preserves leaf `Facts`, via
`Exp.eval_keepsField_facts` which preserves `FieldFacts` and `RefInfos` across safe assignments
and exclusive calls. `Exp.eval_steps_sizedField` proves that the steps of every run of a term stay
within `Exp.sizedField`, with `Exp.iterate_steps_le` and `loop_steps_sizedField` counting loop
iterations bounded by the facts. `Fn.steps_le_sized` applies it to a function's body from its entry
cells, whose facts `entryFacts_hold` and `entryRefInfos_hold` give.
-/

namespace Millipede.Core

/-! ## The facts survive a term that keeps them -/

private theorem FieldFact.sizeOf_lt_of_mem :
    ∀ {fs : List FieldFact} {f : FieldFact}, f ∈ fs → sizeOf f < sizeOf (FieldFact.fields fs)
  | _ :: _, _, .head _ => by
    simp
    omega
  | _ :: _, _, .tail _ h => by
    have := FieldFact.sizeOf_lt_of_mem h
    simp at this ⊢
    omega

/-- Whether a value satisfies a `FieldFact` as `ok` reads each leaf bound. -/
@[expose]
public def FieldOk (ok : SizeLin → Val → Prop) : FieldFact → Val → Prop
  | .leaf (some b), v => ok b v
  | .leaf none, _ => True
  | .fields fs, .agg vs =>
    ∀ (k : Nat) (_ : k < fs.length) (w : Val), vs[k]? = some w → FieldOk ok fs[k] w
  | .fields _, _ => True
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem ‹_›)

attribute [local simp] FieldOk

/-- The cells hold what the `FieldFacts` say, as `ok` reads each leaf bound. -/
@[expose]
public def FieldFactsHold (ok : SizeLin → Val → Prop) (ff : FieldFacts) (cells : List Val) : Prop :=
  ∀ (i : Nat) (f : FieldFact) (v : Val), ff[i]? = some f → cells[i]? = some v → FieldOk ok f v

/-- Writing a part of a value keeps what `ok` says of it. This is a `Prop`. -/
@[expose]
public def PartsKeep (ok : SizeLin → Val → Prop) : Prop :=
  ∀ (b : SizeLin) (v v' new : Val) (k : Nat) (rest : List Nat),
    v.set (k :: rest) new = some v' → ok b v → ok b v'

/-- An evaluation context and runtime state paired with leaf size facts, part-write preservation,
and evidence that the facts hold. This is a mix: `ctx`, `ok`, `facts`, and `state` are data, and
`okSet` and `holds` are proof. -/
public structure TrackedRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- predicate interpreting each leaf size bound -/
  ok : SizeLin → Val → Prop
  /-- part-write preservation for `ok` -/
  okSet : PartsKeep ok
  /-- leaf size facts for each variable cell, innermost first -/
  facts : Facts
  /-- runtime evaluation state -/
  state : State
  /-- every known fact holds of its variable cell -/
  holds : FactsHold ok facts state.cells

/-- A cell list paired with word width, leaf size facts under `SizeOk`, and evidence that they
hold. This is a mix: `width`, `sizes`, `facts`, and `cells` are data, and `holds` is proof. -/
public structure SizedCells where
  /-- target word width for atom evaluation -/
  width : Width
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- leaf size facts for each variable cell, innermost first -/
  facts : Facts
  /-- runtime variable cells, innermost first -/
  cells : List Val
  /-- every known fact holds of its variable cell under `SizeOk` -/
  holds : FactsHold (SizeOk sizes) facts cells

/-- An evaluation context and runtime state paired with leaf size facts under `SizeOk`. This is a
mix: `ctx`, `sizes`, `facts`, and `state` are data, and `holds` is proof. -/
public structure SizedRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- leaf size facts for each variable cell, innermost first -/
  facts : Facts
  /-- runtime evaluation state -/
  state : State
  /-- every known fact holds of its variable cell under `SizeOk` -/
  holds : FactsHold (SizeOk sizes) facts state.cells

/-- A normal evaluation result value paired with the resulting state. This is data. -/
public structure NormalResult where
  /-- the value produced by normal evaluation -/
  val : Val
  /-- the state after evaluation -/
  after : State

/-- A leaf size fact paired with the runtime value stored in a new cell. This is data. -/
public structure CellFact where
  /-- optional size bound tracked for the new cell -/
  fact : Option SizeLin
  /-- runtime value pushed into the cell -/
  val : Val

/-- A field-level fact paired with the runtime value stored in a new cell. This is data. -/
private structure FieldCell where
  /-- field-level fact tracked for the new cell -/
  fact : FieldFact
  /-- runtime value pushed into the cell -/
  val : Val

/-- Leaf `FactsHold` lifts to `FieldFactsHold` by wrapping each entry in `FieldFact.leaf`. -/
private theorem FactsHold.toField {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) : FieldFactsHold ok (facts.map FieldFact.leaf) cells := by
  intro i f v hf hv
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hf
  obtain ⟨o, ho, rfl⟩ := hf
  cases o with
  | none => simp [FieldOk]
  | some b => simpa [FieldOk] using holds i b v ho hv

/-- Flat `Facts` hold whenever the lifted leaf `FieldFacts` hold. -/
private theorem FieldFactsHold.toFacts {ok : SizeLin → Val → Prop} {facts : Facts}
    {cells : List Val} (holds : FieldFactsHold ok (facts.map FieldFact.leaf) cells) :
    FactsHold ok facts cells := by
  intro i b v hb hv
  simpa [FieldOk] using holds i (.leaf (some b)) v (by simp [hb]) hv

/-- The empty list of facts holds of any store cells. -/
public theorem FactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FactsHold ok [] cells := fun _ _ _ h => by simp at h

/-- The empty list of field facts holds of any store cells. -/
private theorem FieldFactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FieldFactsHold ok [] cells := fun _ _ _ h => by simp at h

/-- A new cell satisfying its `FieldFact` keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push {ok : SizeLin → Val → Prop} {ff : FieldFacts} {cells : List Val}
    (holds : FieldFactsHold ok ff cells) {cell : FieldCell} (hv : FieldOk ok cell.fact cell.val) :
    FieldFactsHold ok (cell.fact :: ff) (cell.val :: cells) := fun i f' w known found => by
  obtain ⟨f, v⟩ := cell
  cases i with
  | zero =>
    cases known
    cases found
    exact hv
  | succ i => exact holds i f' w known found

/-- Pushing a cell with no known field fact keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push_none {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok ff cells) (v : Val) :
    FieldFactsHold ok (.leaf none :: ff) (v :: cells) :=
  holds.push (cell := ⟨.leaf none, v⟩) (by simp [FieldOk])

/-- Removing the innermost cell keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.tail {ok : SizeLin → Val → Prop} {f : FieldFact} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok (f :: ff) cells) :
    FieldFactsHold ok ff cells.tail := fun i f' w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) f' w known found

/-- A new cell no larger than what its fact says keeps the facts. -/
public theorem FactsHold.push {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) {cell : CellFact}
    (hv : ∀ b, cell.fact = some b → ok b cell.val) :
    FactsHold ok (cell.fact :: facts) (cell.val :: cells) := fun i k w known found => by
  obtain ⟨fact, v⟩ := cell
  cases i with
  | zero =>
    cases known
    cases found
    exact hv k rfl
  | succ i => exact holds i k w known found

/-- A new cell of which nothing is known keeps the facts of the cells below it. -/
public theorem FactsHold.push_none {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) (v : Val) : FactsHold ok (none :: facts) (v :: cells) :=
  holds.push (cell := ⟨none, v⟩) (fun _ h => by cases h)

/-- Removing the innermost cell keeps the facts of the cells below it. -/
public theorem FactsHold.tail {ok : SizeLin → Val → Prop} {fact : Option SizeLin} {facts : Facts}
    {cells : List Val} (holds : FactsHold ok (fact :: facts) cells) :
    FactsHold ok facts cells.tail := fun i k w known found => by
  cases cells with
  | nil => cases found
  | cons _ _ => exact holds (i + 1) k w known found

/-- Writing a part of a value keeps the value's size. -/
public theorem Val.set_cons_size {v v' new : Val} {k : Nat} {rest : List Nat}
    (h : v.set (k :: rest) new = some v') : v'.size = v.size := by
  cases v <;> simp only [Val.set, reduceCtorEq] at h
  (repeat' split at h) <;> cases h
  simp only [Val.size, List.length_set]

/-- Writing a part of a value keeps its size. -/
private theorem sizeOk_set {sizes : List Nat} : PartsKeep (SizeOk sizes) :=
  fun _ v v' new k rest changed ok => by
  simp only [SizeOk, Val.set_cons_size changed]
  exact ok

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
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
            rfl
          rw [hget] at keeps
          exact FieldOk.set okSet fs[k] rest _ w' new keeps hw' (hok k hk' _ ‹_›)
        · exact hok k' hk' w hw
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem hk')

private theorem FieldFact.keepsAt_snoc (k : Nat) :
    ∀ (sel : List Nat) (f : FieldFact), f.keepsAt sel = true → f.keepsAt (sel ++ [k]) = true
  | [], .leaf none, _ => rfl
  | [], .leaf (some _), h => by simp [FieldFact.keepsAt] at h
  | [], .fields _, h => by simp [FieldFact.keepsAt] at h
  | _ :: _, .leaf none, _ => rfl
  | _ :: _, .leaf (some _), _ => rfl
  | j :: rest, .fields fs, h => by
    simp only [List.cons_append, FieldFact.keepsAt] at h ⊢
    exact FieldFact.keepsAt_snoc k rest (fs.getD j (.leaf none)) h

private theorem Val.set_cons_agg {elems : List Val} {v' new : Val} {k : Nat} {rest : List Nat}
    (h : (Val.agg elems).set (k :: rest) new = some v') : ∃ elems', v' = .agg elems' := by
  simp only [Val.set] at h
  (repeat' split at h) <;> cases h
  exact ⟨_, rfl⟩

/-- The static tracking environment of reference classifications and per-field size bounds. This
is data. -/
private structure TrackEnv where
  /-- reference and local-array classifications for each cell -/
  info : RefInfos
  /-- per-field size bounds for each cell -/
  ff : FieldFacts

/-- The value predicate together with a static tracking environment. This is data. -/
private structure FieldEnv where
  /-- predicate interpreting each leaf size bound -/
  ok : SizeLin → Val → Prop
  /-- static tracking environment of reference tags and field bounds -/
  env : TrackEnv

/-- A safe path for a write: when `anyVal` is true, arbitrary values may be written (`.assign`
or `.ref` write-back); when `anyVal` is false, only `.agg` values may be written (`.slice`
write-back). Survives pushing any `FieldFact` (including `.fields`). -/
private def SafePath (anyVal : Bool) (info : RefInfos) (ff : FieldFacts) (n : Nat) (path : Path) :
    Prop :=
  path.root < n ∧
    (ff.getD (n - 1 - path.root) (.leaf none)).keepsAt path.sel = true ∧
    (anyVal = true → path.sel = [] → info.getD (n - 1 - path.root) .unknown = .unknown) ∧
    info.getD (n - 1 - path.root) .unknown ≠ .safeRef

/-- Whether a write of `v` at `path` preserves `ff` and `info`. -/
private def CanWrite (info : RefInfos) (ff : FieldFacts) (n : Nat) (path : Path) (v : Val) : Prop :=
  (∃ anyVal, SafePath anyVal info ff n path ∧ (anyVal = false → ∃ elems, v = .agg elems)) ∨
    (path.sel ≠ [] ∧ ff.all (·.isLeaf) = true)

/-- What `RefInfo` asserts of a cell's value. -/
private def RefInfoOk (info : RefInfos) (ff : FieldFacts) (n : Nat) : RefInfo → Val → Prop
  | .unknown, _ => True
  | .safeRef, v =>
    (∃ path, v = .ref path ∧ SafePath true info ff n path) ∨
      (∃ array start len, v = .slice array start len ∧ SafePath false info ff n array)
  | .localArr, v => ∃ elems, v = .agg elems

/-- Every cell satisfies its `RefInfo` assertion. -/
private def RefInfoHold (info : RefInfos) (ff : FieldFacts) (cells : List Val) : Prop :=
  ∀ (j : Nat) (v : Val),
    cells[j]? = some v → RefInfoOk info ff cells.length (info.getD j .unknown) v

/-- `ff'` asserts at most what `ff` asserts (each entry is `.leaf none` or matches `ff`). -/
private def FieldFactsLe (ff' ff : FieldFacts) : Prop :=
  ∀ (i : Nat) (f' : FieldFact), ff'[i]? = some f' → f' = FieldFact.leaf none ∨ ff[i]? = some f'

/-- `info'` asserts at most what `info` asserts (each entry is `.unknown` or matches `info`). -/
private def RefInfosLe (info' info : RefInfos) : Prop :=
  ∀ i, info'.getD i .unknown = .unknown ∨ info'.getD i .unknown = info.getD i .unknown

/-- One tracking environment asserts at most what another asserts. This is proof-only evidence. -/
private structure TrackEnv.Le (weak strong : TrackEnv) : Prop where
  /-- reference classifications in `weak` are at most as strong as in `strong` -/
  refs : RefInfosLe weak.info strong.info
  /-- field facts in `weak` are at most as strong as in `strong` -/
  facts : FieldFactsLe weak.ff strong.ff

private theorem FieldFactsHold.mono {ok : SizeLin → Val → Prop} {ff' ff : FieldFacts}
    {cells : List Val} (hle : FieldFactsLe ff' ff) (holds : FieldFactsHold ok ff cells) :
    FieldFactsHold ok ff' cells := fun i f' v hf' hv => by
  rcases hle i f' hf' with rfl | hff
  · simp
  · exact holds i f' v hff hv

private theorem keepsAt_mono {ff' ff : FieldFacts} {i : Nat} {sel : List Nat}
    (hff : FieldFactsLe ff' ff) (hk : (ff.getD i (.leaf none)).keepsAt sel = true) :
    (ff'.getD i (.leaf none)).keepsAt sel = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : ff'[i]? with
  | none => simp [FieldFact.keepsAt]
  | some f' =>
    rcases hff i f' hget with rfl | h0
    · simp [FieldFact.keepsAt]
    · simpa [List.getD_eq_getElem?_getD, h0] using hk

/-- A safe path stays safe in any weaker tracking environment. -/
private theorem SafePath.mono {anyVal : Bool} {env' env : TrackEnv} {n : Nat} {path : Path}
    (hle : env'.Le env) (h : SafePath anyVal env.info env.ff n path) :
    SafePath anyVal env'.info env'.ff n path :=
  ⟨h.1, keepsAt_mono hle.facts h.2.1, fun ha hs =>
    (hle.refs _).elim id fun heq => heq.trans (h.2.2.1 ha hs),
    (hle.refs _).elim
      (fun hu => by
        rw [hu]
        decide)
      fun heq => by
      rw [heq]
      exact h.2.2.2⟩

/-- Reference tags continue to hold in any weaker tracking environment. -/
private theorem RefInfoHold.mono {env' env : TrackEnv} {cells : List Val} (hle : env'.Le env)
    (holds : RefInfoHold env.info env.ff cells) : RefInfoHold env'.info env'.ff cells :=
  fun j v hv => by
  rcases hle.refs j with hu | heq
  · rw [hu]
    trivial
  · rw [heq]
    have h := holds j v hv
    cases hget : env.info.getD j .unknown <;> rw [hget] at h
    · trivial
    · rcases h with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
      · exact .inl ⟨p, rfl, hp.mono hle⟩
      · exact .inr ⟨a, s, l, rfl, ha.mono hle⟩
    · exact h

/-- Appending a field selector to a safe path produces a safe path for arbitrary writes. -/
private theorem SafePath.extend {anyVal : Bool} {env : TrackEnv} {n : Nat} {path : Path} (k : Nat)
    (h : SafePath anyVal env.info env.ff n path) :
    SafePath true env.info env.ff n { path with sel := path.sel ++ [k] } :=
  ⟨h.1, FieldFact.keepsAt_snoc k _ _ h.2.1, fun _ hs => by simp at hs, h.2.2.2⟩

/-- A reference classification and field fact pushed together onto a `TrackEnv`. This is data. -/
private structure TrackEntry where
  /-- reference tag for the pushed cell -/
  info : RefInfo
  /-- field fact for the pushed cell -/
  fact : FieldFact

/-- Pushing a fresh cell onto the store keeps every existing safe path safe. -/
private theorem SafePath.push {anyVal : Bool} {env : TrackEnv} {n : Nat} {path : Path}
    (entry : TrackEntry) (h : SafePath anyVal env.info env.ff n path) :
    SafePath anyVal (entry.info :: env.info) (entry.fact :: env.ff) (n + 1) path := by
  have hlt := h.1
  have hidx : n + 1 - 1 - path.root = (n - 1 - path.root) + 1 := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> simp only [hidx, List.getD_cons_succ]
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Pushing a fresh cell onto the store preserves `RefInfoOk` for existing values. -/
private theorem RefInfoOk.push {env : TrackEnv} {n : Nat} (entry : TrackEntry) {r : RefInfo}
    {v : Val} (h : RefInfoOk env.info env.ff n r v) :
    RefInfoOk (entry.info :: env.info) (entry.fact :: env.ff) (n + 1) r v := by
  cases r with
  | unknown => trivial
  | safeRef =>
    rcases h with ⟨p, rfl, hp⟩ | ⟨a, s, l, rfl, ha⟩
    · exact .inl ⟨p, rfl, hp.push entry⟩
    · exact .inr ⟨a, s, l, rfl, ha.push entry⟩
  | localArr => exact h

/-- Pushing a cell whose value satisfies `entry.info` extends `RefInfoHold` to the new store. -/
private theorem RefInfoHold.push {env : TrackEnv} {cells : List Val} (entry : TrackEntry) {v₀ : Val}
    (holds : RefInfoHold env.info env.ff cells)
    (h₀ : RefInfoOk env.info env.ff cells.length entry.info v₀) :
    RefInfoHold (entry.info :: env.info) (entry.fact :: env.ff) (v₀ :: cells) := fun j v hv => by
  cases j with
  | zero =>
    cases hv
    exact h₀.push entry
  | succ j => exact (holds j v hv).push entry

/-- Pushing an unclassified cell extends `RefInfoHold` to the new store. -/
private theorem RefInfoHold.push_none {info : RefInfos} {ff : FieldFacts} {cells : List Val}
    {v₀ : Val} (holds : RefInfoHold info ff cells) :
    RefInfoHold (.unknown :: info) (.leaf none :: ff) (v₀ :: cells) :=
  RefInfoHold.push (env := ⟨info, ff⟩) ⟨.unknown, .leaf none⟩ holds trivial

/-- A state transition preserves `FieldFactsHold ok ff`, cell count, `RefInfoHold`, and every
`.safeRef` cell. This is proof-only evidence. -/
private structure StatePreserved (ok : SizeLin → Val → Prop) (info : RefInfos) (ff : FieldFacts)
    (before after : State) : Prop where
  /-- the field facts still hold of the resulting cells -/
  facts : FieldFactsHold ok ff after.cells
  /-- the number of cells is unchanged -/
  len : after.cells.length = before.cells.length
  /-- the reference and array shape facts still hold -/
  refs : RefInfoHold info ff after.cells
  /-- every `.safeRef` cell is unchanged -/
  safeEq : ∀ j, info.getD j .unknown = .safeRef → after.cells[j]? = before.cells[j]?

/-- Any state satisfying `holds` and `rHolds` preserves the tracking environment to itself. -/
private theorem StatePreserved.refl {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st : State} (holds : FieldFactsHold ok ff st.cells) (rHolds : RefInfoHold info ff st.cells) :
    StatePreserved ok info ff st st :=
  ⟨holds, rfl, rHolds, fun _ _ => rfl⟩

/-- `StatePreserved` composes across sequential state transitions. -/
private theorem StatePreserved.trans {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st₁ st₂ st₃ : State} (p₁ : StatePreserved ok info ff st₁ st₂)
    (p₂ : StatePreserved ok info ff st₂ st₃) : StatePreserved ok info ff st₁ st₃ :=
  ⟨p₂.facts, p₂.len.trans p₁.len, p₂.refs, fun j hj => (p₂.safeEq j hj).trans (p₁.safeEq j hj)⟩

/-- Incrementing the step counter before an evaluation does not affect `StatePreserved`. -/
private theorem StatePreserved.tick {ok : SizeLin → Val → Prop} {info : RefInfos} {ff : FieldFacts}
    {st₁ st₂ : State} (p : StatePreserved ok info ff st₁.tick st₂) :
    StatePreserved ok info ff st₁ st₂ :=
  ⟨p.facts, p.len, p.refs, p.safeEq⟩

/-- Popping a temporary cell after an evaluation that preserves the extended environment preserves
the outer environment. -/
private theorem StatePreserved.pop {fe : FieldEnv} {r₀ : RefInfo} {ev : EvalRun} {v : Val}
    (rHolds : RefInfoHold fe.env.info fe.env.ff ev.st.cells)
    (pres :
      StatePreserved fe.ok (r₀ :: fe.env.info) (.leaf none :: fe.env.ff) (ev.st.push v)
        ev.out.state) :
    StatePreserved fe.ok fe.env.info fe.env.ff ev.st ev.out.pop.state := by
  have hlen := pres.len
  have hlen' : ev.out.pop.state.cells.length = ev.st.cells.length := by
    simp [Outcome.pop, State.pop, State.push] at hlen ⊢
    omega
  have hsafe :
    ∀ j, fe.env.info.getD j .unknown = .safeRef → ev.out.pop.state.cells[j]? = ev.st.cells[j]? := by
    intro j hj
    cases hc : ev.out.state.cells with
    | nil => simp [hc, State.push] at hlen
    | cons _ _ =>
      have h' := pres.safeEq (j + 1) (by simpa [List.getD_cons_succ] using hj)
      simpa [Outcome.pop, State.pop, hc, State.push] using h'
  refine ⟨pres.facts.tail, hlen', fun j w hw => ?_, hsafe⟩
  cases hri : fe.env.info.getD j .unknown with
  | unknown => trivial
  | safeRef =>
    rw [hsafe j hri] at hw
    rw [hlen']
    have hok := rHolds j w hw
    rw [hri] at hok
    exact hok
  | localArr =>
    cases hc : ev.out.state.cells with
    | nil => simp [Outcome.pop, State.pop, hc] at hw
    | cons _
      _ =>
      have h' := pres.refs (j + 1) w (by simpa [Outcome.pop, State.pop, hc] using hw)
      rw [List.getD_cons_succ, hri] at h'
      exact h'

/-- Hypotheses for a single allowed `State.set` step. This is a mix: `path`, `val`, `cell`, and
`cell'` are data, and the remaining fields are proof. -/
private structure SetStep (fe : FieldEnv) (st : State) where
  /-- the target path being written -/
  path : Path
  /-- the value being written -/
  val : Val
  /-- the original cell value at `path.root` -/
  cell : Val
  /-- the updated cell value after writing `val` at `path.sel` -/
  cell' : Val
  /-- `path.root` lies within `st.cells` -/
  inRange : path.root < st.cells.length
  /-- the cell at `path.root` holds `cell` -/
  atCell : st.cells[st.cells.length - 1 - path.root]? = some cell
  /-- updating `cell` along `path.sel` produces `cell'` -/
  changed : cell.set path.sel val = some cell'
  /-- the field facts hold before the write -/
  holds : FieldFactsHold fe.ok fe.env.ff st.cells
  /-- the reference tags hold before the write -/
  rHolds : RefInfoHold fe.env.info fe.env.ff st.cells
  /-- the write is permitted by `CanWrite` -/
  allowed : CanWrite fe.env.info fe.env.ff st.cells.length path val

/-- An allowed write leaves every `.safeRef` cell unchanged. -/
private theorem SetStep.safeEq {fe : FieldEnv} {st : State} (step : SetStep fe st) (j : Nat)
    (hj : fe.env.info.getD j .unknown = .safeRef) :
    (st.cells.set (st.cells.length - 1 - step.path.root) step.cell')[j]? = st.cells[j]? := by
  simp only [List.getElem?_set]
  split
  · rename_i same
    have hidx : st.cells.length - 1 - step.path.root = j := by omega
    rcases step.allowed with ⟨_, ⟨_, _, _, hns⟩, _⟩ | ⟨hne, _⟩
    · rw [hidx] at hns
      exact absurd hj hns
    · obtain ⟨k', rest, hsel'⟩ := List.exists_cons_of_ne_nil hne
      have hchanged := step.changed
      rw [hsel'] at hchanged
      have hat := step.atCell
      rw [hidx] at hat
      have hrj := step.rHolds j _ hat
      rw [hj] at hrj
      rcases hrj with ⟨_, hp, _⟩ | ⟨_, _, _, hp, _⟩ <;>
        ( rw [hp] at hchanged
          simp only [Val.set, reduceCtorEq] at hchanged)
  · rfl

/-- An allowed write preserves `FieldFactsHold`. -/
private theorem SetStep.facts {fe : FieldEnv} {st : State} (okSet : PartsKeep fe.ok)
    (step : SetStep fe st) :
    FieldFactsHold fe.ok fe.env.ff
      (st.cells.set (st.cells.length - 1 - step.path.root) step.cell') := by
  intro i f w known at'
  simp only [List.getElem?_set] at at'
  split at at'
  · rename_i same
    subst same
    split at at' <;> try contradiction
    cases at'
    rcases step.allowed with ⟨_, ⟨_, hk, _, _⟩, _⟩ | ⟨hsel, hleaf⟩
    · have hget : fe.env.ff.getD (st.cells.length - 1 - step.path.root) (.leaf none) = f := by
        simp [List.getD_eq_getElem?_getD, known]
      rw [hget] at hk
      exact
        FieldOk.set okSet f step.path.sel _ step.cell' step.val hk step.changed
          (step.holds _ f _ known step.atCell)
    · obtain ⟨hilen, hfeq⟩ := List.getElem?_eq_some_iff.mp known
      have hmem : f ∈ fe.env.ff := by
        rw [← hfeq]
        exact List.getElem_mem hilen
      have hfl : f.isLeaf = true := List.all_eq_true.mp hleaf f hmem
      cases f with
      | fields _ => cases hfl
      | leaf b =>
        obtain ⟨k', rest, hsel'⟩ := List.exists_cons_of_ne_nil hsel
        have hchanged := step.changed
        rw [hsel'] at hchanged
        exact
          FieldOk.set okSet (.leaf b) (k' :: rest) _ step.cell' step.val (by cases b <;> rfl)
            hchanged (step.holds _ _ _ known step.atCell)
  · exact step.holds i f w known at'

/-- An allowed write preserves `RefInfoHold`. -/
private theorem SetStep.refs {fe : FieldEnv} {st : State} (step : SetStep fe st) :
    RefInfoHold fe.env.info fe.env.ff
      (st.cells.set (st.cells.length - 1 - step.path.root) step.cell') := by
  intro j w hw
  cases hri : fe.env.info.getD j .unknown with
  | unknown => trivial
  | safeRef =>
    rw [step.safeEq j hri] at hw
    rw [List.length_set]
    have hok := step.rHolds j w hw
    rw [hri] at hok
    exact hok
  | localArr =>
    simp only [List.getElem?_set] at hw
    split at hw
    · rename_i same
      split at hw <;> try contradiction
      cases hw
      have hidx : st.cells.length - 1 - step.path.root = j := by omega
      have hat := step.atCell
      rw [hidx] at hat
      have hloc := step.rHolds j _ hat
      rw [hri] at hloc
      obtain ⟨elems, heq⟩ := hloc
      have hchanged := step.changed
      rw [heq] at hchanged
      cases hsel : step.path.sel with
      | cons k' rest =>
        rw [hsel] at hchanged
        exact Val.set_cons_agg hchanged
      | nil =>
        rw [hsel] at hchanged
        simp only [Val.set, Option.some.injEq] at hchanged
        rw [← hchanged]
        rcases step.allowed with ⟨anyVal, ⟨_, _, hnil, _⟩, hagg⟩ | ⟨hne, _⟩
        · cases anyVal
          · exact hagg rfl
          · rw [hidx] at hnil
            rw [hnil rfl hsel] at hri
            cases hri
        · exact absurd hsel hne
    · rw [List.length_set]
      have hok := step.rHolds j w hw
      rw [hri] at hok
      exact hok

/-- Preconditions for `FieldFactsHold.set`. This is proof-only evidence. -/
private structure SetPreservedPre (fe : FieldEnv) (st st' : State) (path : Path) (v : Val) :
    Prop where
  /-- the field facts hold before the write -/
  holds : FieldFactsHold fe.ok fe.env.ff st.cells
  /-- the reference tags hold before the write -/
  rHolds : RefInfoHold fe.env.info fe.env.ff st.cells
  /-- writing `v` at `path` yields `st'` -/
  written : st.set path v = some st'
  /-- the write is permitted by `CanWrite` -/
  allowed : CanWrite fe.env.info fe.env.ff st.cells.length path v

/-- Writing a value allowed by `CanWrite` preserves `FieldFactsHold`, cell count, `RefInfoHold`,
and every `.safeRef` cell. -/
private theorem FieldFactsHold.set {fe : FieldEnv} (okSet : PartsKeep fe.ok) {st st' : State}
    {path : Path} {v : Val} (pre : SetPreservedPre fe st st' path v) :
    StatePreserved fe.ok fe.env.info fe.env.ff st st' := by
  have written := pre.written
  unfold State.set State.cellAt at written
  split at written <;> try contradiction
  rename_i cell inBounds
  split at written <;> try contradiction
  rename_i cell' changed
  cases written
  split at inBounds <;> try contradiction
  rename_i inRange
  let step : SetStep fe st :=
    ⟨path, v, cell, cell', inRange, inBounds, changed, pre.holds, pre.rHolds, pre.allowed⟩
  exact ⟨step.facts okSet, List.length_set, step.refs, step.safeEq⟩

/-- A cell list paired with its tracking environment and `RefInfoHold` witness. This is a mix:
`env` and `cells` are data, and `rHolds` is proof. -/
private structure RefCells where
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime variable cells -/
  cells : List Val
  /-- reference classifications hold of `cells` -/
  rHolds : RefInfoHold env.info env.ff cells

/-- A `.safeRef` cell holding a `.ref` value points to a safe path. -/
private theorem RefInfoHold.get_ref (rc : RefCells) {i : Nat} {path : Path}
    (atCell : rc.cells[i]? = some (.ref path)) (isSafe : rc.env.info.getD i .unknown = .safeRef) :
    SafePath true rc.env.info rc.env.ff rc.cells.length path := by
  have hok := rc.rHolds i _ atCell
  rw [isSafe] at hok
  rcases hok with ⟨_, heq, hp⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq
  exact hp

/-- A `.safeRef` cell holding a `.slice` value points to a safe array path. -/
private theorem RefInfoHold.get_slice (rc : RefCells) {i start len : Nat} {arr : Path}
    (atCell : rc.cells[i]? = some (.slice arr start len))
    (isSafe : rc.env.info.getD i .unknown = .safeRef) :
    SafePath false rc.env.info rc.env.ff rc.cells.length arr := by
  have hok := rc.rHolds i _ atCell
  rw [isSafe] at hok
  rcases hok with ⟨_, heq, _⟩ | ⟨_, _, _, heq, ha⟩ <;> cases heq
  exact ha

/-- A cell holding an aggregate value is never tagged `.safeRef`. -/
private theorem RefInfoHold.get_agg {env : TrackEnv} {cells : List Val} {i : Nat} {elems : List Val}
    (rHolds : RefInfoHold env.info env.ff cells) (hc : cells[i]? = some (.agg elems)) :
    env.info.getD i .unknown ≠ .safeRef := by
  intro hri
  have h := rHolds i _ hc
  rw [hri] at h
  rcases h with ⟨_, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;> cases heq

/-- A cell holding a slice value is never tagged `.localArr`. -/
private theorem RefInfoHold.get_slice_not_local {env : TrackEnv} {cells : List Val}
    {i start len : Nat} {arr : Path} (rHolds : RefInfoHold env.info env.ff cells)
    (hc : cells[i]? = some (.slice arr start len)) : env.info.getD i .unknown ≠ .localArr := by
  intro hri
  have h := rHolds i _ hc
  rw [hri] at h
  obtain ⟨_, heq⟩ := h
  cases heq

private theorem placeRootSel?_resolve {width : Width} {st : State} :
    ∀ {p : Place} {i : Nat} {sel : List Nat} {path : Path},
      placeRootSel? p = some (i, sel) →
        p.resolve width st = some path → i < st.cells.length ∧ path = ⟨st.cells.length - 1 - i, sel⟩
  | .var j, i, sel, path, hrs, resolved => by
    cases hrs
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    exact ⟨‹_›, rfl⟩
  | .field base k, i, sel, path, hrs, resolved => by
    simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
    obtain ⟨rootSel, hrs', heq⟩ := hrs
    cases heq
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs' ‹_›
    exact ⟨hlt, rfl⟩
  | .index _ _, _, _, _, hrs, _ | .deref _, _, _, _, hrs, _ => by cases hrs

private theorem state_get_var {st : State} {i : Nat} {v : Val} (hlt : i < st.cells.length)
    (hget : st.get ⟨st.cells.length - 1 - i, []⟩ = some v) : st.cells[i]? = some v := by
  simp only [State.get, State.cellAt] at hget
  rw [ite_eq_left (by omega),
    show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega] at hget
  cases hc : st.cells[i]? with
  | none => simp [hc] at hget
  | some w =>
    simp [hc, Val.get] at hget
    subst hget
    rfl

/-- A width, state, tracking environment, and `RefInfoHold` witness for place resolution. This is
a mix: `width`, `st`, and `env` are data, and `rHolds` is proof. -/
private structure PlaceRefState where
  /-- word width -/
  width : Width
  /-- runtime state -/
  st : State
  /-- static tracking environment -/
  env : TrackEnv
  /-- reference classifications hold of `st.cells` -/
  rHolds : RefInfoHold env.info env.ff st.cells

/-- Resolving a clean indexed variable place yields a safe path. -/
private theorem placeCleanSafe_resolve_index (ps : PlaceRefState) {i : Nat} {idxAtom : Atom}
    {path : Path} (keeps : placeCleanSafe ps.env.info ps.env.ff (.index (.var i) idxAtom) = true)
    (resolved : (Place.index (.var i) idxAtom).resolve ps.width ps.st = some path) :
    SafePath true ps.env.info ps.env.ff ps.st.cells.length path := by
  simp only [Place.resolve] at resolved
  split at resolved <;> try contradiction
  next bp idx hbp _ =>
    split at hbp <;> cases hbp
    split at resolved <;> try contradiction
    · split at resolved <;> cases resolved
      next hget
        _ =>
        have hns := RefInfoHold.get_agg (env := ps.env) ps.rHolds (state_get_var ‹_› hget)
        simp only [placeCleanSafe] at keeps
        cases hri : ps.env.info.getD i .unknown <;> rw [hri] at keeps
        · cases keeps
        · exact absurd hri hns
        · have hinv : ps.st.cells.length - 1 - (ps.st.cells.length - 1 - i) = i := by omega
          refine
            ⟨by
              dsimp
              omega, ?_, fun _ h => by simp at h, by
              dsimp
              rw [hinv, hri]
              decide⟩
          dsimp only
          rw [hinv]
          cases hf : ps.env.ff.getD i (.leaf none) with
          | leaf ob => cases ob <;> rfl
          | fields _ =>
            rw [hf] at keeps
            cases keeps
    · split at resolved <;> cases resolved
      next hget
        _ =>
        have hnl :=
          RefInfoHold.get_slice_not_local (env := ps.env) ps.rHolds (state_get_var ‹_› hget)
        simp only [placeCleanSafe] at keeps
        cases hri : ps.env.info.getD i .unknown <;> rw [hri] at keeps
        · cases keeps
        · exact
            (RefInfoHold.get_slice ⟨ps.env, ps.st.cells, ps.rHolds⟩ (state_get_var ‹_› hget)
                  hri).extend
              _
        · exact absurd hri hnl

/-- A place that `placeCleanSafe` allows resolves to a `SafePath true`. -/
private theorem placeCleanSafe_resolve {width : Width} {st : State} {env : TrackEnv}
    (rHolds : RefInfoHold env.info env.ff st.cells) :
    ∀ {p : Place} {path : Path},
      placeCleanSafe env.info env.ff p = true →
        p.resolve width st = some path → SafePath true env.info env.ff st.cells.length path
  | .var i, path, keeps, resolved => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    simp only [placeCleanSafe, Bool.and_eq_true, beq_iff_eq] at keeps
    have hinv : st.cells.length - 1 - (st.cells.length - 1 - i) = i := by omega
    refine
      ⟨by
        dsimp
        omega, by
        dsimp
        rw [hinv]
        exact keeps.1, fun _ _ => by
        dsimp
        rw [hinv]
        exact keeps.2, by
        dsimp
        rw [hinv, keeps.2]
        decide⟩
  | .field base k, path, keeps, resolved => by
    simp only [placeCleanSafe, Bool.or_eq_true] at keeps
    rcases keeps with hbase | hroot
    · simp only [Place.resolve] at resolved
      split at resolved <;> cases resolved
      exact (placeCleanSafe_resolve rHolds hbase ‹_›).extend k
    · split at hroot <;> try contradiction
      rename_i i sel hrs
      simp only [Bool.and_eq_true, bne_iff_ne] at hroot
      obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs resolved
      have hinv : st.cells.length - 1 - (st.cells.length - 1 - i) = i := by omega
      have hne : sel ≠ [] := by
        simp only [placeRootSel?, Option.map_eq_some_iff] at hrs
        obtain ⟨rootSel, _, heq⟩ := hrs
        cases heq
        simp
      exact
        ⟨by
          dsimp
          omega, by simpa [hinv] using hroot.1, fun _ hs => absurd hs hne, by
          simpa [hinv] using hroot.2⟩
  | .index (.var i) idxAtom, path, keeps, resolved =>
    placeCleanSafe_resolve_index ⟨width, st, env, rHolds⟩ keeps resolved
  | .deref (.var i), path, keeps, resolved => by
    simp only [placeCleanSafe, beq_iff_eq] at keeps
    simp only [Place.resolve] at resolved
    split at resolved <;> try contradiction
    next bp hbp =>
      split at hbp <;> cases hbp
      split at resolved <;> try contradiction
      next hget =>
        cases resolved
        exact RefInfoHold.get_ref ⟨env, st.cells, rHolds⟩ (state_get_var ‹_› hget) keeps
  | .index (.field _ _) _, _, keeps, _ | .index (.index _ _) _, _, keeps, _ | .index (.deref _) _,
    _, keeps, _ | .deref (.field _ _), _, keeps, _ | .deref (.index _ _), _, keeps, _ |
    .deref (.deref _), _, keeps, _ => by cases keeps

/-- A place that `placeKeepsField` allows resolves to a `CanWrite` path. -/
private theorem placeKeepsField_resolve (ps : PlaceRefState) {p : Place} {path : Path}
    (keeps : placeKeepsField ps.env.info ps.env.ff p = true)
    (resolved : p.resolve ps.width ps.st = some path) (v : Val) :
    CanWrite ps.env.info ps.env.ff ps.st.cells.length path v := by
  rcases Bool.or_eq_true _ _ |>.mp keeps with hc | he
  · exact .inl ⟨true, placeCleanSafe_resolve ps.rHolds hc resolved, by simp⟩
  · cases p with
    | field _ _ =>
      simp only [Place.resolve] at resolved
      split at resolved <;> cases resolved
      exact .inr ⟨by simp, he⟩
    | index _ _ =>
      simp only [Place.resolve] at resolved
      (repeat' split at resolved) <;> cases resolved
      all_goals exact .inr ⟨List.append_ne_nil_of_right_ne_nil _ nofun, he⟩
    | var _
    | deref _ => cases he

/-- Iterating a loop body that keeps an invariant of the state keeps it. -/
private theorem Exp.iterate_invariant {body : Nat → State → Option Outcome} {P : State → Prop}
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      P st → Exp.iterate body count counter st = some out → P out.state
  | 0, _, _, _, holds, h => by
    cases h
    exact holds
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals have first := keeps _ _ _ holds ‹_›
    all_goals
      first
      | ( cases h
          exact first)
      | exact Exp.iterate_invariant keeps count (counter + 1) _ out first h

/-- An evaluation context, tracking environment, state, and `RefInfoHold` witness. This is a mix:
`ctx`, `env`, and `st` are data, and `rHolds` is proof. -/
private structure RefEvalState where
  /-- evaluation context -/
  ctx : Ctx
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime state -/
  st : State
  /-- reference classifications hold of `st.cells` -/
  rHolds : RefInfoHold env.info env.ff st.cells

/-- The fields of an `Exp.slice` node grouped for slice soundness proofs. This is data. -/
private structure SliceArgs where
  /-- whether the slice is exclusive -/
  excl : Bool
  /-- base place being sliced -/
  place : Place
  /-- lower-bound atom -/
  lo : Atom
  /-- upper-bound atom -/
  hi : Atom

/-- Slicing a place yields a value satisfying `letRefInfo`. -/
private theorem letRefInfo_holds_slice (rs : RefEvalState) {node : SliceArgs} {res : NormalResult}
    (hlen : res.after.cells.length = rs.st.cells.length)
    (ran :
      (Exp.slice node.excl node.place node.lo node.hi).eval rs.ctx rs.st =
        some ⟨.normal res.val, res.after⟩) :
    RefInfoOk rs.env.info rs.env.ff res.after.cells.length
      (letRefInfo rs.env.info rs.env.ff (.slice node.excl node.place node.lo node.hi)) res.val := by
  obtain ⟨v, st'⟩ := res
  cases hp : node.place with
  | var varIdx =>
    rw [hp] at ran
    simp only [letRefInfo]
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    next path _ _ hres _ _ =>
      simp only [Place.resolve] at hres
      split at hres <;> cases hres
      split at ran <;> try contradiction
      · split at ran <;> cases ran
        next hget
          _ =>
          have hns := RefInfoHold.get_agg (env := rs.env) rs.rHolds (state_get_var ‹_› hget)
          cases hri : rs.env.info.getD varIdx .unknown
          · exact trivial
          · exact absurd hri hns
          · dsimp only
            split
            · rename_i hka
              have hinv : rs.st.cells.length - 1 - (rs.st.cells.length - 1 - varIdx) = varIdx := by
                omega
              rw [hlen]
              refine .inr ⟨_, _, _, rfl, ⟨?_, ?_, fun h => Bool.noConfusion h, ?_⟩⟩
              · dsimp
                omega
              · dsimp
                rw [hinv]
                exact hka
              · dsimp
                rw [hinv, hri]
                decide
            · exact trivial
      · split at ran <;> cases ran
        next hget
          _ =>
          have hnl :=
            RefInfoHold.get_slice_not_local (env := rs.env) rs.rHolds (state_get_var ‹_› hget)
          cases hri : rs.env.info.getD varIdx .unknown
          · exact trivial
          · exact
              .inr
                ⟨_, _, _, rfl, by
                  simpa [hlen] using
                    RefInfoHold.get_slice ⟨rs.env, rs.st.cells, rs.rHolds⟩ (state_get_var ‹_› hget)
                      hri⟩
          · exact absurd hri hnl
  | field _ _
  | index _ _
  | deref _ => trivial

/-- A normally evaluating bound expression satisfies its computed `letRefInfo` tag. -/
private theorem letRefInfo_holds (rs : RefEvalState) {bound : Exp} {res : NormalResult}
    (hlen : res.after.cells.length = rs.st.cells.length)
    (ran : bound.eval rs.ctx rs.st = some ⟨.normal res.val, res.after⟩) :
    RefInfoOk rs.env.info rs.env.ff res.after.cells.length (letRefInfo rs.env.info rs.env.ff bound)
      res.val := by
  obtain ⟨v, st'⟩ := res
  cases bound with
  | atom a =>
    cases a with
    | var j =>
      simp only [letRefInfo]
      obtain ⟨w, hw, heq⟩ := Option.map_eq_some_iff.mp ran
      cases heq
      rw [hlen]
      exact rs.rHolds j v hw
    | lit _ _
    | unit => trivial
  | borrow _ p =>
    simp only [letRefInfo]
    obtain ⟨path, hres, heq⟩ := Option.map_eq_some_iff.mp ran
    cases heq
    rw [hlen]
    split
    · exact .inl ⟨path, rfl, placeCleanSafe_resolve rs.rHolds ‹_› hres⟩
    · trivial
  | slice excl p lo hi =>
    exact letRefInfo_holds_slice rs (node := ⟨excl, p, lo, hi⟩) (res := ⟨v, st'⟩) hlen ran
  | mk ty _ =>
    cases ty with
    | arr _ _ =>
      obtain ⟨vs, _, heq⟩ := Option.map_eq_some_iff.mp ran
      cases heq
      exact ⟨vs, rfl⟩
    | _ => trivial
  | _ => trivial

private def SafeArgs (info : RefInfos) (ff : FieldFacts) (n : Nat) : List Ty → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs =>
    (ty.isExclusive = true → RefInfoOk info ff n .safeRef v) ∧ SafeArgs info ff n tys vs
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

private theorem safeArgs_of_callKeeps {width : Width} {info : RefInfos} {ff : FieldFacts}
    {cells : List Val} (rHolds : RefInfoHold info ff cells) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      callKeeps info tys args = true →
        args.mapM (Atom.eval width cells) = some vals →
        vals.length = tys.length → SafeArgs info ff cells.length tys vals
  | [], [], [], _, _, _ | [], _ :: _, [], _, _, _ => trivial
  | _ :: _, [], [], _, _, hlen | [], _ :: _, _ :: _, _, _, hlen => by cases hlen
  | _ :: _, [], _ :: _, _, h, _ | [], [], _ :: _, _, h, _ => by simp at h
  | ty :: tys, a :: as, v :: vs, ck, hmap, hlen => by
    simp only [callKeeps, Bool.and_eq_true] at ck
    simp only [List.mapM_cons, bind, Option.bind] at hmap
    cases hv' : a.eval width cells with
    | none => simp [hv'] at hmap
    | some v' =>
      simp only [hv'] at hmap
      cases hvs' : as.mapM (Atom.eval width cells) with
      | none => simp [hvs'] at hmap
      | some vs' =>
        simp only [hvs', pure, Option.some.injEq, List.cons.injEq] at hmap
        obtain ⟨rfl, rfl⟩ := hmap
        refine
          ⟨fun hexcl => ?_,
            safeArgs_of_callKeeps rHolds ck.2 hvs'
              (by
                simp at hlen
                exact hlen)⟩
        have hck := ck.1
        simp only [hexcl, Bool.not_true, Bool.false_or] at hck
        cases a with
        | var j =>
          simp only [beq_iff_eq] at hck
          have hr := rHolds j v' hv'
          rw [hck] at hr
          exact hr
        | lit _ _
        | unit => cases hck

/-- Writing back the finals of a call whose exclusive arguments satisfy `SafeArgs` preserves
`FieldFactsHold`, `cells.length`, `RefInfoHold`, and `.safeRef` cells. -/
private theorem State.writeBack_safe {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {info : RefInfos} {ff : FieldFacts} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      SafeArgs info ff st.cells.length tys vals →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        st.writeBack tys vals finals = some st' → StatePreserved ok info ff st st'
  | [], [], [], _, _, _, holds, rHolds, h => by
    cases h
    exact .refl holds rHolds
  | [], [], _ :: _, _, _, _, _, _, h | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _,
    _, h => by cases h
  | ty :: tys, v :: vs, finals, st, st', ⟨hsa, hsaRest⟩, holds, rHolds, h => by
    simp only [State.writeBack] at h
    split at h
    · rename_i hexcl
      cases finals with
      | nil => cases h
      | cons final rest =>
        dsimp only at h
        split at h <;> try contradiction
        rename_i st1 hwa
        have p1 : StatePreserved ok info ff st st1 := by
          unfold State.writeArg at hwa
          rcases hsa hexcl with ⟨path, rfl, hp⟩ | ⟨array, start, len, rfl, ha⟩
          · exact
              FieldFactsHold.set (fe := ⟨ok, ⟨info, ff⟩⟩) okSet
                ⟨holds, rHolds, hwa, .inl ⟨true, hp, by simp⟩⟩
          · cases final <;> simp only [reduceCtorEq] at hwa
            (repeat' split at hwa) <;> try contradiction
            exact
              FieldFactsHold.set (fe := ⟨ok, ⟨info, ff⟩⟩) okSet
                ⟨holds, rHolds, hwa, .inl ⟨false, ha, fun _ => ⟨_, rfl⟩⟩⟩
        exact
          p1.trans (State.writeBack_safe okSet (by simpa [p1.len] using hsaRest) p1.facts p1.refs h)
    · exact State.writeBack_safe okSet hsaRest holds rHolds h

/-- A tracking state for `Exp.eval_keepsField_facts` helper lemmas. This is a mix: `ctx`, `fe`,
and `st` are data, and the remaining fields are proof. -/
private structure FieldKeepState where
  /-- evaluation context -/
  ctx : Ctx
  /-- value predicate and static tracking environment -/
  fe : FieldEnv
  /-- part-write preservation for `fe.ok` -/
  okSet : PartsKeep fe.ok
  /-- runtime state before evaluation -/
  st : State
  /-- field facts hold of `st.cells` -/
  holds : FieldFactsHold fe.ok fe.env.ff st.cells
  /-- reference tags hold of `st.cells` -/
  rHolds : RefInfoHold fe.env.info fe.env.ff st.cells

/-- Evidence that an expression `e` passes `keepsField` and evaluates from `ks.st` to `out`. This
is proof-only evidence. -/
private structure KeepsRun (ks : FieldKeepState) (e : Exp) (out : Outcome) : Prop where
  /-- `e` passes `keepsField` in `ks.fe.env` -/
  keeps : e.keepsField ks.fe.env.info ks.fe.env.ff = true
  /-- evaluating `e` from `ks.st` produces `out` -/
  ran : e.eval ks.ctx ks.st = some out

/-- A `letIn` expression that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_letIn (ks : FieldKeepState) {node : LetArgs} {out : Outcome}
    (ihBound :
      ∀ o,
        node.bound.keepsField ks.fe.env.info ks.fe.env.ff = true →
          node.bound.eval ks.ctx ks.st.tick = some o →
          StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st.tick o.state)
    (ihBody :
      ∀ (info' : RefInfos) (ff' : FieldFacts) (s : State) (o : Outcome),
        node.body.keepsField info' ff' = true →
          FieldFactsHold ks.fe.ok ff' s.cells →
          RefInfoHold info' ff' s.cells →
          node.body.eval ks.ctx s = some o → StatePreserved ks.fe.ok info' ff' s o.state)
    (step : KeepsRun ks (.letIn node.ty node.bound node.body) out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  have keeps := step.keeps
  have ran := step.ran
  simp only [Exp.keepsField, Bool.and_eq_true] at keeps
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  · rename_i v st1 ranB
    obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
    have p1 := (ihBound _ keeps.1 ranB).tick
    have hR0 :=
      letRefInfo_holds ⟨ks.ctx, ks.fe.env, ks.st.tick, ks.rHolds⟩ (res := ⟨v, st1⟩) p1.len ranB
    have p2 :=
      ihBody (letRefInfo ks.fe.env.info ks.fe.env.ff node.bound :: ks.fe.env.info)
        (.leaf none :: ks.fe.env.ff) (st1.push v) o keeps.2 (p1.facts.push_none v)
        (RefInfoHold.push (env := ks.fe.env)
          ⟨letRefInfo ks.fe.env.info ks.fe.env.ff node.bound, .leaf none⟩ p1.refs hR0)
        ranBody
    exact p1.trans (StatePreserved.pop (fe := ks.fe) (ev := ⟨st1, o⟩) p1.refs p2)
  · cases ran
    exact (ihBound _ keeps.1 ‹_›).tick

/-- An assignment that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_assign (ks : FieldKeepState) {node : AssignArgs} {out : Outcome}
    (ihRhs :
      ∀ o,
        node.rhs.keepsField ks.fe.env.info ks.fe.env.ff = true →
          node.rhs.eval ks.ctx ks.st.tick = some o →
          StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st.tick o.state)
    (step : KeepsRun ks (.assign node.place node.rhs) out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  have keeps := step.keeps
  have ran := step.ran
  simp only [Exp.keepsField, Bool.and_eq_true] at keeps
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  · rename_i v st' ranRhs
    have p1 := (ihRhs _ keeps.2 ranRhs).tick
    split at ran <;> try contradiction
    rename_i resolved
    obtain ⟨_, written, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact
      p1.trans
        (FieldFactsHold.set (fe := ks.fe) ks.okSet
          ⟨p1.facts, p1.refs, written,
            placeKeepsField_resolve ⟨ks.ctx.width, st', ks.fe.env, p1.refs⟩ keeps.1 resolved v⟩)
  · cases ran
    exact (ihRhs _ keeps.2 ‹_›).tick

/-- A loop expression that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_loop (ks : FieldKeepState) {lp : LoopArgs} {out : Outcome}
    (ihBody :
      ∀ (s : State) (o : Outcome),
        lp.body.keepsField (.unknown :: ks.fe.env.info) (.leaf none :: ks.fe.env.ff) = true →
          FieldFactsHold ks.fe.ok (.leaf none :: ks.fe.env.ff) s.cells →
          RefInfoHold (.unknown :: ks.fe.env.info) (.leaf none :: ks.fe.env.ff) s.cells →
          lp.body.eval ks.ctx s = some o →
          StatePreserved ks.fe.ok (.unknown :: ks.fe.env.info) (.leaf none :: ks.fe.env.ff) s
            o.state)
    (step : KeepsRun ks (.loop lp.ty lp.lo lp.hi lp.limit lp.body) out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  have keeps := step.keeps
  have ran := step.ran
  simp only [Exp.keepsField] at keeps
  simp only [Exp.eval] at ran
  (repeat' split at ran) <;> try contradiction
  exact
    (Exp.iterate_invariant (P := fun s =>
        StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st.tick s)
        (fun i s o inv ranIter => by
          obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranIter
          have pBody :=
            ihBody (s.push (.scalar lp.ty i)) o' keeps (inv.facts.push_none _) inv.refs.push_none
              ranBody
          exact inv.trans (StatePreserved.pop (fe := ks.fe) (ev := ⟨s, o'⟩) inv.refs pBody))
        _ _ ks.st.tick out (.refl ks.holds ks.rHolds) ran).tick

/-- A call expression that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_call (ks : FieldKeepState) {call : CallArgs} {out : Outcome}
    (keeps :
      (Exp.call call.callee call.sig call.args).keepsField ks.fe.env.info ks.fe.env.ff = true)
    (ran : (Exp.call call.callee call.sig call.args).eval ks.ctx ks.st = some out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  simp only [Exp.keepsField] at keeps
  simp only [Exp.eval] at ran
  (repeat' split at ran) <;> try contradiction
  obtain ⟨st', written, rfl⟩ := Option.map_eq_some_iff.mp ran
  have p :=
    State.writeBack_safe ks.okSet (safeArgs_of_callKeeps ks.rHolds keeps ‹_› (passArgs_length ‹_›))
      ks.holds ks.rHolds written
  exact ⟨p.facts, p.len, p.refs, p.safeEq⟩

/-- A sequence expression that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_seq (ks : FieldKeepState) {node : SeqArgs} {out : Outcome}
    (ihFirst :
      ∀ o,
        node.first.keepsField ks.fe.env.info ks.fe.env.ff = true →
          node.first.eval ks.ctx ks.st.tick = some o →
          StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st.tick o.state)
    (ihSecond :
      ∀ s o,
        node.second.keepsField ks.fe.env.info ks.fe.env.ff = true →
          FieldFactsHold ks.fe.ok ks.fe.env.ff s.cells →
          RefInfoHold ks.fe.env.info ks.fe.env.ff s.cells →
          node.second.eval ks.ctx s = some o →
          StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff s o.state)
    (step : KeepsRun ks (.seq node.first node.second) out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  have keeps := step.keeps
  have ran := step.ran
  simp only [Exp.keepsField, Bool.and_eq_true] at keeps
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  · rename_i v st' ranFirst
    have p1 := (ihFirst _ keeps.1 ranFirst).tick
    exact p1.trans (ihSecond _ _ keeps.2 p1.facts p1.refs ran)
  · cases ran
    exact (ihFirst _ keeps.1 ‹_›).tick

/-- A `matchEnum` expression that passes `keepsField` preserves field facts and reference tags. -/
private theorem Exp.eval_keepsField_matchEnum (ks : FieldKeepState) {scrut : Place} {arms : ExpList}
    {out : Outcome}
    (ihArms :
      ∀ k payload o,
        arms.keepsField (.unknown :: ks.fe.env.info) (.leaf none :: ks.fe.env.ff) = true →
          arms.evalArm ks.ctx k (ks.st.tick.push payload) = some o →
          StatePreserved ks.fe.ok (.unknown :: ks.fe.env.info) (.leaf none :: ks.fe.env.ff)
            (ks.st.tick.push payload) o.state)
    (step : KeepsRun ks (.matchEnum scrut arms) out) :
    StatePreserved ks.fe.ok ks.fe.env.info ks.fe.env.ff ks.st out.state := by
  have keeps := step.keeps
  have ran := step.ran
  simp only [Exp.keepsField] at keeps
  simp only [Exp.eval] at ran
  (repeat' split at ran) <;> try contradiction
  obtain ⟨o', ranArm, rfl⟩ := Option.map_eq_some_iff.mp ran
  have pArm := ihArms _ _ o' keeps ranArm
  exact (StatePreserved.pop (fe := ks.fe) (ev := ⟨ks.st.tick, o'⟩) ks.rHolds pArm).tick

mutual
/-- A term that keeps the field facts keeps them: the cells it leaves satisfy `ff`, keep their
length, satisfy `info`, and leave every `.safeRef` cell unchanged. -/
private theorem Exp.eval_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      e.keepsField info ff = true →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        e.eval ctx st = some out → StatePreserved ok info ff st out.state
  | .call callee sig args, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_call ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩ (call :=
      ⟨callee, sig, args⟩) keeps h
  | .letIn ty bound body, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_letIn ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩ (node :=
      ⟨ty, bound, body⟩)
      (fun o hk ranB =>
        Exp.eval_keepsField_facts ctx okSet bound info ff st.tick o hk holds rHolds ranB)
      (fun info' ff' s o hk hH hR ranBody =>
        Exp.eval_keepsField_facts ctx okSet body info' ff' s o hk hH hR ranBody)
      ⟨keeps, h⟩
  | .assign p rhs, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_assign ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩ (node := ⟨p, rhs⟩)
      (fun o hk ranRhs =>
        Exp.eval_keepsField_facts ctx okSet rhs info ff st.tick o hk holds rHolds ranRhs)
      ⟨keeps, h⟩
  | .seq a b, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_seq ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩ (node := ⟨a, b⟩)
      (fun o hk ranA =>
        Exp.eval_keepsField_facts ctx okSet a info ff st.tick o hk holds rHolds ranA)
      (fun s o hk hH hR ranB => Exp.eval_keepsField_facts ctx okSet b info ff s o hk hH hR ranB)
      ⟨keeps, h⟩
  | .ite _ a b, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    split at h <;> try contradiction
    · exact (Exp.eval_keepsField_facts ctx okSet a info ff st.tick _ keeps.1 holds rHolds h).tick
    · exact (Exp.eval_keepsField_facts ctx okSet b info ff st.tick _ keeps.2 holds rHolds h).tick
  | .matchEnum _ arms, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_matchEnum ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩
      (fun k payload o hk ranArm =>
        ExpList.evalArm_keepsField_facts ctx okSet arms (.unknown :: info) (.leaf none :: ff) k
          (st.tick.push payload) o hk (holds.push_none _) rHolds.push_none ranArm)
      ⟨keeps, h⟩
  | .switch _ _ arms dflt, info, ff, st, out, keeps, holds, rHolds, h => by
    simp only [Exp.keepsField, Bool.and_eq_true] at keeps
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    · exact
        (ExpList.evalArm_keepsField_facts ctx okSet arms info ff _ st.tick _ keeps.1 holds rHolds
            h).tick
    · exact (Exp.eval_keepsField_facts ctx okSet dflt info ff st.tick _ keeps.2 holds rHolds h).tick
  | .loop ty lo hi limit body, info, ff, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_loop ⟨ctx, ⟨ok, ⟨info, ff⟩⟩, okSet, st, holds, rHolds⟩ (lp :=
      ⟨ty, lo, hi, limit, body⟩)
      (fun s o hk hH hR ranBody =>
        Exp.eval_keepsField_facts ctx okSet body (.unknown :: info) (.leaf none :: ff) s o hk hH hR
          ranBody)
      ⟨keeps, h⟩
  | .atom _, info, ff, st, out, _, holds, rHolds, h | .bin .., info, ff, st, out, _, holds, rHolds,
    h | .checked .., info, ff, st, out, _, holds, rHolds, h | .un .., info, ff, st, out, _, holds,
    rHolds, h | .read _, info, ff, st, out, _, holds, rHolds, h | .borrow .., info, ff, st, out, _,
    holds, rHolds, h | .borrow2 .., info, ff, st, out, _, holds, rHolds, h | .slice .., info, ff,
    st, out, _, holds, rHolds, h | .len _, info, ff, st, out, _, holds, rHolds, h | .mk .., info,
    ff, st, out, _, holds, rHolds, h | .ctor .., info, ff, st, out, _, holds, rHolds, h | .brk,
    info, ff, st, out, _, holds, rHolds, h | .cont, info, ff, st, out, _, holds, rHolds, h | .ret _,
    info, ff, st, out, _, holds, rHolds, h => by
    have heq := (Exp.eval_leaf (by trivial) h).1
    exact ⟨by rwa [heq], by rw [heq], by rwa [heq], fun _ _ => by rw [heq]⟩
/-- Evaluating an arm keeps the field facts. -/
private theorem ExpList.evalArm_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (arms : ExpList) (info : RefInfos) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      arms.keepsField info ff = true →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        arms.evalArm ctx k st = some out → StatePreserved ok info ff st out.state
  | .nil, _, _, _, _, _, _, _, _, h => by cases h
  | .cons arm _, info, ff, 0, st, out, keeps, holds, rHolds, h =>
    Exp.eval_keepsField_facts ctx okSet arm info ff st out (Bool.and_eq_true _ _ |>.mp keeps).1
      holds rHolds h
  | .cons _ rest, info, ff, k + 1, st, out, keeps, holds, rHolds, h =>
    ExpList.evalArm_keepsField_facts ctx okSet rest info ff k st out
      (Bool.and_eq_true _ _ |>.mp keeps).2 holds rHolds h
end

/-- A term that keeps the facts keeps them: the cells it leaves are those it started with, each
either unchanged, changed in a part, which keeps its size, or unknown. -/
public theorem Exp.eval_keeps_facts (tr : TrackedRun) {e : Exp} {out : Outcome}
    (keeps : e.keeps tr.facts = true) (ran : e.eval tr.ctx tr.state = some out) :
    FactsHold tr.ok tr.facts out.state.cells :=
  (Exp.eval_keepsField_facts tr.ctx tr.okSet e [] (tr.facts.map FieldFact.leaf) tr.state out keeps
      tr.holds.toField (fun _ _ _ => trivial) ran).facts.toFacts

/-- The facts returned by `Facts.after` hold of the cells produced by evaluating `e`. -/
public theorem FactsHold.after_eval (tr : TrackedRun) {e : Exp} {out : Outcome}
    (ran : e.eval tr.ctx tr.state = some out) :
    FactsHold tr.ok (Facts.after tr.facts e) out.state.cells := by
  unfold Facts.after
  split
  · exact Exp.eval_keeps_facts tr ‹_› ran
  · exact FactsHold.nil _ _

/-- The pair `p = afterPair info ff e` preserves or drops `info`, weakens `ff`, keeps `ff.length`
when `info` survives, and either passes `e.keepsField` or clears both lists. This is proof-only
evidence. -/
private structure AfterPairSpec (info : RefInfos) (ff : FieldFacts) (e : Exp)
    (p : RefInfos × FieldFacts) : Prop where
  /-- the returned reference tags equal `info` or are dropped to `[]` -/
  infoEq : p.1 = info ∨ p.1 = []
  /-- the returned field facts are at most as strong as `ff` -/
  ffLe : FieldFactsLe p.2 ff
  /-- when reference tags survive, the field-fact list keeps its length -/
  lenEq : p.1 = [] ∨ p.2.length = ff.length
  /-- either `e` keeps the returned pair or the pair is completely cleared -/
  keepsOrNil : e.keepsField p.1 p.2 = true ∨ p = ([], [])

private theorem afterPair_spec (info : RefInfos) (ff : FieldFacts) (e : Exp) :
    AfterPairSpec info ff e (afterPair info ff e) := by
  unfold afterPair
  split
  · exact ⟨.inl rfl, fun _ _ h => .inr h, .inr rfl, .inl ‹_›⟩
  · dsimp only
    let ff' :=
      ff.mapIdx fun k fk =>
        if fk.isNone then .leaf none
        else if e.keepsField info (List.replicate k (.leaf none) ++ [fk]) then fk else .leaf none
    have hffLe : FieldFactsLe ff' ff := fun i f' hf' => by
      simp only [ff', List.getElem?_mapIdx] at hf'
      cases hget : ff[i]? with
      | none => simp [hget] at hf'
      | some fk =>
        simp only [hget, Option.map_some, Option.some.injEq] at hf'
        subst hf'
        split
        · exact .inl rfl
        · split
          · exact .inr rfl
          · exact .inl rfl
    by_cases h1 : e.keepsField info ff' = true
    · rw [ite_eq_left h1]
      exact ⟨.inl rfl, hffLe, .inr (by simp), .inl h1⟩
    · rw [ite_eq_right h1]
      by_cases h2 : e.keepsField [] ff' = true
      · rw [ite_eq_left h2]
        exact ⟨.inr rfl, hffLe, .inl rfl, .inl h2⟩
      · rw [ite_eq_right h2]
        exact ⟨.inr rfl, fun _ _ h => by simp at h, .inl rfl, .inr rfl⟩

/-- A runtime state together with `FieldFactsHold` and `RefInfoHold` evidence. This is a mix:
`fe` and `st` are data, and `holds` and `rHolds` are proof. -/
private structure FieldState where
  /-- value predicate and static tracking environment -/
  fe : FieldEnv
  /-- runtime evaluation state -/
  st : State
  /-- field facts hold of `st.cells` -/
  holds : FieldFactsHold fe.ok fe.env.ff st.cells
  /-- reference tags hold of `st.cells` -/
  rHolds : RefInfoHold fe.env.info fe.env.ff st.cells

/-- The field facts and reference tags returned by `afterPair` hold after evaluating `e`. -/
private theorem afterPair_eval {ctx : Ctx} (fs : FieldState) (okSet : PartsKeep fs.fe.ok) {e : Exp}
    {out : Outcome} (ran : e.eval ctx fs.st = some out) :
    FieldFactsHold fs.fe.ok (afterPair fs.fe.env.info fs.fe.env.ff e).2 out.state.cells ∧
      RefInfoHold (afterPair fs.fe.env.info fs.fe.env.ff e).1
        (afterPair fs.fe.env.info fs.fe.env.ff e).2 out.state.cells := by
  have spec := afterPair_spec fs.fe.env.info fs.fe.env.ff e
  rcases spec.keepsOrNil with hk | hnil
  · have hriLe : RefInfosLe (afterPair fs.fe.env.info fs.fe.env.ff e).1 fs.fe.env.info :=
      spec.infoEq.elim (fun h _ => .inr (by rw [h]))
        (fun h _ =>
          .inl
            (by
              rw [h]
              rfl))
    have hle :
      TrackEnv.Le
        ⟨(afterPair fs.fe.env.info fs.fe.env.ff e).1, (afterPair fs.fe.env.info fs.fe.env.ff e).2⟩
        fs.fe.env :=
      ⟨hriLe, spec.ffLe⟩
    have p :=
      Exp.eval_keepsField_facts ctx okSet e _ _ fs.st out hk (fs.holds.mono spec.ffLe)
        (fs.rHolds.mono hle) ran
    exact ⟨p.facts, p.refs⟩
  · rw [hnil]
    exact ⟨FieldFactsHold.nil _ _, fun _ _ _ => trivial⟩

/-! ## The steps of a run -/

/-- A loop runs at most `n` iterations when it has at most `n` to run, or when every iteration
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
    cases h
    exact Nat.le_add_right _ _
  | count + 1, counter, n, st, out, step, enough, holds, h => by
    have one : 0 < n := by omega
    have perLe : per ≤ n * per := Nat.le_mul_of_pos_left per one
    have : (n - 1) * per + per = n * per := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel one]
    simp only [Exp.iterate] at h
    split at h <;> try contradiction
    all_goals
      first
      | ( have le := (step counter st _ (by omega) (by omega) holds ‹_›).1
          cases h
          dsimp only at le ⊢
          omega)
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
          dsimp only at le restLe
          omega)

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

/-- Inputs to a guarded loop-body run. This is data. -/
private structure GuardRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- scalar type of the loop counter and snapshot -/
  ty : Scalar
  /-- variable index of the snapshot before pushing the counter -/
  snapshot : Nat
  /-- remainder of the loop body after the guard -/
  rest : Exp
  /-- state at the start of the iteration -/
  st : State
  /-- outcome of the iteration -/
  out : Outcome

/-- A guarded iteration that continues past its snapshot comparison has both the snapshot cell and
the counter cell holding scalars of type `ty` with `counter < snap`. This is proof-only
evidence. -/
private structure GuardHit (ty : Scalar) (snapshot : Nat) (cells : List Val) (snap counter : Nat) :
    Prop where
  /-- the snapshot variable holds `snap` -/
  atSnap : cells[snapshot + 1]? = some (.scalar ty snap)
  /-- the counter variable holds `counter` -/
  atCounter : cells[0]? = some (.scalar ty counter)
  /-- the counter is strictly below the snapshot -/
  lt : counter < snap

/-- A body that starts with `guardTerm` and goes on to the next iteration found its counter below
the snapshot. -/
private theorem guard_continues (g : GuardRun) (unsigned : g.ty.signed = false)
    (ran : (Exp.seq (guardTerm g.ty g.snapshot) g.rest).eval g.ctx g.st = some g.out)
    (going : g.out.signal = .cont ∨ ∃ v, g.out.signal = .normal v) :
    ∃ snap i, GuardHit g.ty g.snapshot g.st.cells snap i := by
  cases snap : Atom.evalScalar g.ctx.width g.st.cells g.ty (.var (g.snapshot + 1)) <;>
    cases counter : Atom.evalScalar g.ctx.width g.st.cells g.ty (.var 0) <;>
    simp only [Exp.eval, guardTerm, State.tick, State.push, snap, counter, reduceCtorEq] at ran
  rename_i a b
  refine
    ⟨a, b, Atom.evalScalar_var.mp snap, Atom.evalScalar_var.mp counter,
      Nat.lt_of_not_le fun le => ?_⟩
  simp only [BinOp.apply, unsigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinOp.applyNat,
    Val.bool, Atom.evalScalar, Atom.eval, le, Outcome.value, Outcome.pop, Option.map_some,
    List.getElem?_cons_zero, decide_true, Option.some.injEq] at ran
  rw [← ran] at going
  rcases going with h | ⟨_, h⟩ <;> cases h

/-- A decomposed guarded loop body recognised by `guardSnapshot?`. This is a mix: `ty` and `rest`
are data, and `unsigned` and `eq` are proof. -/
private structure GuardedBody (body : Exp) (snapshot : Nat) where
  /-- scalar type of the guard comparison -/
  ty : Scalar
  /-- body after the leading guard -/
  rest : Exp
  /-- the scalar type is unsigned -/
  unsigned : ty.signed = false
  /-- `body` begins with `guardTerm ty snapshot` -/
  eq : body = .seq (guardTerm ty snapshot) rest

/-- A body that `guardSnapshot?` recognises starts with `guardTerm`. -/
private theorem guardSnapshot?_eq {body : Exp} {snapshot : Nat}
    (h : guardSnapshot? body = some snapshot) : Nonempty (GuardedBody body snapshot) := by
  unfold guardSnapshot? at h
  split at h <;> try contradiction
  rename_i ty _ _
  split at h <;> try contradiction
  rename_i hc
  cases h
  refine ⟨⟨ty, _, ?_, rfl⟩⟩
  cases ty <;>
    first
    | rfl
    | ( simp only [Scalar.signed] at hc
        exact absurd trivial hc)

/-- A fact read with a default of none is the fact at that index. -/
public theorem Facts.getD_some {facts : Facts} {j : Nat} {k : SizeLin}
    (h : facts.getD j none = some k) : facts[j]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases found : facts[j]? with
  | none => simp only [found, Option.getD_none, reduceCtorEq] at h
  | some x =>
    simp only [found, Option.getD_some] at h
    exact congrArg some h

/-- An atom's value is no larger than what `atomFact` says of it. -/
public theorem atomFact_sound (sc : SizedCells) {a : Atom} {v : Val} {b : SizeLin}
    (known : atomFact sc.facts a = some b) (found : a.eval sc.width sc.cells = some v) :
    v.size ≤ b.eval sc.sizes := by
  cases a with
  | var j => exact sc.holds j b v (Facts.getD_some known) found
  | lit _ _ =>
    cases known
    simp only [Atom.eval] at found
    split at found <;> cases found
    simp only [Val.size, SizeLin.eval_ofNat, Nat.le_refl]
  | unit => cases known

/-- Resolving a variable `j` with a fact in `facts` reads its cell and bounds its size. -/
private theorem resolve_var_size (run : SizedRun) {j : Nat} {k : SizeLin} {path : Path}
    (fact : run.facts[j]? = some (some k))
    (resolved : (Place.var j).resolve run.ctx.width run.state = some path) :
    ∃ cell, run.state.get path = some cell ∧ cell.size ≤ k.eval run.sizes := by
  simp only [Place.resolve] at resolved
  split at resolved <;> cases resolved
  have found := List.getElem?_eq_getElem ‹_›
  refine ⟨run.state.cells[j], ?_, run.holds j k run.state.cells[j] fact found⟩
  simp only [State.get, State.cellAt, Val.get,
    show run.state.cells.length - 1 - j < run.state.cells.length by omega, ↓reduceIte,
    show run.state.cells.length - 1 - (run.state.cells.length - 1 - j) = j by omega, found]

private theorem length_mapM_eq {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], _, h => by
    cases h
    rfl
  | x :: xs, _, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx] at h
      cases hys : xs.mapM f with
      | none => simp [hys] at h
      | some ys' =>
        simp only [hys, pure, Option.some.injEq] at h
        subst h
        simp [length_mapM_eq hys]

/-- A scalar atom, its expected scalar type, and the numeric value read from it. This is data. -/
private structure ScalarAtomEval where
  /-- atom being evaluated -/
  atom : Atom
  /-- scalar type expected -/
  ty : Scalar
  /-- numeric value read from the atom -/
  num : Nat

/-- A scalar atom evaluation respects any bound given by `atomFact`. -/
private theorem atomFact_evalScalar (sc : SizedCells) {ev : ScalarAtomEval} {k : SizeLin}
    (known : atomFact sc.facts ev.atom = some k)
    (found : ev.atom.evalScalar sc.width sc.cells ev.ty = some ev.num) :
    ev.num ≤ k.eval sc.sizes := by
  simp only [Atom.evalScalar] at found
  split at found <;> (try split at found) <;> cases found
  have hsz := atomFact_sound sc (v := .scalar _ ev.num) known ‹_›
  simp only [Val.size] at hsz
  exact hsz

/-- Inputs to `sliceBoundOf_sound`. This is data. -/
private structure SliceStep where
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- runtime state before slicing -/
  st : State
  /-- resolved path of the sliced base -/
  path : Path
  /-- start index of the slice -/
  lo : Nat
  /-- end index of the slice -/
  hi : Nat
  /-- resulting slice value and state -/
  res : NormalResult

/-- Preconditions for `sliceBoundOf_sound`. This is proof-only evidence. -/
private structure SliceBoundPre (s : SliceStep) (aBound bBound : Option SizeLin) (k : SizeLin) :
    Prop where
  /-- any upper-index atom bound bounds `s.hi` -/
  byAtom : ∀ a, aBound = some a → s.hi ≤ a.eval s.sizes
  /-- any base-place bound bounds the sliced container's size -/
  byPlace : ∀ b, bBound = some b → ∃ cell, s.st.get s.path = some cell ∧ cell.size ≤ b.eval s.sizes
  /-- evaluating the slice step produces `s.res` -/
  hslice :
    (match s.st.get s.path with
      | some (.agg elems) =>
        if s.lo ≤ s.hi ∧ s.hi ≤ elems.length then
          some (Outcome.value (.slice s.path s.lo (s.hi - s.lo)) s.st.tick)
        else none
      | some (.slice array start len) =>
        if s.lo ≤ s.hi ∧ s.hi ≤ len then
          some (Outcome.value (.slice array (start + s.lo) (s.hi - s.lo)) s.st.tick)
        else none
      | _ => none) =
      some ⟨.normal s.res.val, s.res.after⟩
  /-- `sliceBoundOf` chooses bound `k` -/
  hk : sliceBoundOf aBound bBound = some k

/-- Any bound selected by `sliceBoundOf` bounds the resulting slice length. -/
private theorem sliceBoundOf_sound {s : SliceStep} {aBound bBound : Option SizeLin} {k : SizeLin}
    (pre : SliceBoundPre s aBound bBound k) : s.res.val.size ≤ k.eval s.sizes := by
  have hslice := pre.hslice
  have hk := pre.hk
  have atomOk a (ha : aBound = some a) : s.res.val.size ≤ a.eval s.sizes := by
    have := pre.byAtom a ha
    split at hslice <;> try contradiction
    · split at hslice <;> try contradiction
      simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq] at hslice
      rw [← hslice.1]
      simp only [Val.size]
      omega
    · split at hslice <;> try contradiction
      simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq] at hslice
      rw [← hslice.1]
      simp only [Val.size]
      omega
  have placeOk b (hb : bBound = some b) : s.res.val.size ≤ b.eval s.sizes := by
    obtain ⟨cell, hget, hsz⟩ := pre.byPlace b hb
    rw [hget] at hslice
    cases cell <;> simp only [reduceCtorEq] at hslice
    · split at hslice <;> try contradiction
      simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq] at hslice
      rw [← hslice.1]
      simp only [Val.size] at hsz ⊢
      omega
    · split at hslice <;> try contradiction
      simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq] at hslice
      rw [← hslice.1]
      simp only [Val.size] at hsz ⊢
      omega
  simp only [sliceBoundOf] at hk
  cases ha : aBound <;> cases hb : bBound <;>
    simp only [ha, hb, Option.some.injEq, reduceCtorEq] at hk <;>
    (try split at hk) <;>
    cases hk <;>
    first
    | exact placeOk _ hb
    | exact atomOk _ ha

/-- Evidence that `e` has static fact `k` in `run.facts` and evaluates normally to `res`. This is
proof-only evidence. -/
private structure BoundRun (run : SizedRun) (e : Exp) (res : NormalResult) (k : SizeLin) :
    Prop where
  /-- `factOf` assigns size bound `k` to `e` -/
  known : factOf run.facts e = some k
  /-- evaluating `e` from `run.state` produces `res` -/
  ran : e.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩

/-- A `letIn` expression evaluates to a value within the size bound given by `factOf`. -/
private theorem factOf_sound_letIn (run : SizedRun) {node : LetArgs} {res : NormalResult}
    {k : SizeLin}
    (ih :
      ∀ (run' : SizedRun) (e : Exp) (res' : NormalResult) (k' : SizeLin),
        (e = node.bound ∨ e = node.body) →
          factOf run'.facts e = some k' →
          e.eval run'.ctx run'.state = some ⟨.normal res'.val, res'.after⟩ →
          res'.val.size ≤ k'.eval run'.sizes)
    (br : BoundRun run (.letIn node.ty node.bound node.body) res k) :
    res.val.size ≤ k.eval run.sizes := by
  obtain ⟨v, st'⟩ := res
  have known := br.known
  have ran := br.ran
  simp only [factOf] at known
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  · rename_i v₁ st1 hb
    obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨sig2, st2⟩ := o2
    simp only [Outcome.pop, Outcome.mk.injEq] at popEq
    cases popEq.1
    have hAfter :=
      FactsHold.after_eval
        ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩ hb
    have hPush :=
      hAfter.push (cell := ⟨letFact run.facts node.bound node.body, v₁⟩)
        (fun b (hbFact : letFact run.facts node.bound node.body = some b) =>
          ih ⟨run.ctx, run.sizes, run.facts, run.state.tick, run.holds⟩ node.bound ⟨v₁, st1⟩ b
            (.inl rfl)
            (by
              unfold letFact at hbFact
              split at hbFact <;>
                first
                | exact hbFact
                | cases hbFact)
            hb)
    exact
      ih ⟨run.ctx, run.sizes, _, st1.push v₁, hPush⟩ node.body ⟨v, st2⟩ k (.inr rfl) known ranBody
  · rename_i notNorm _
    cases ran
    exact absurd rfl (notNorm _)

/-- A conditional expression evaluates to a value within the joined size bound of its branches. -/
private theorem factOf_sound_ite (run : SizedRun) {node : IteArgs} {res : NormalResult}
    {k : SizeLin}
    (ih :
      ∀ (e : Exp) (k' : SizeLin),
        (e = node.thenBranch ∨ e = node.elseBranch) →
          factOf run.facts e = some k' →
          e.eval run.ctx run.state.tick = some ⟨.normal res.val, res.after⟩ →
          res.val.size ≤ k'.eval run.sizes)
    (br : BoundRun run (.ite node.cond node.thenBranch node.elseBranch) res k) :
    res.val.size ≤ k.eval run.sizes := by
  have known := br.known
  have ran := br.ran
  simp only [factOf] at known
  cases hth : factOf run.facts node.thenBranch <;> cases hel : factOf run.facts node.elseBranch <;>
    simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
  subst known
  rename_i a b
  have joinLe := SizeLin.le_eval_join a b run.sizes
  simp only [Exp.eval] at ran
  split at ran <;> try cases ran
  · have := ih node.thenBranch a (.inl rfl) hth ran
    omega
  · have := ih node.elseBranch b (.inr rfl) hel ran
    omega

/-- A slice expression evaluates to a slice within the size bound given by `factOf`. -/
private theorem factOf_sound_slice (run : SizedRun) {node : SliceArgs} {res : NormalResult}
    {k : SizeLin} (known : factOf run.facts (.slice node.excl node.place node.lo node.hi) = some k)
    (ran :
      (Exp.slice node.excl node.place node.lo node.hi).eval run.ctx run.state =
        some ⟨.normal res.val, res.after⟩) :
    res.val.size ≤ k.eval run.sizes := by
  let sc : SizedCells := ⟨run.ctx.width, run.sizes, run.facts, run.state.cells, run.holds⟩
  simp only [factOf, sliceFact] at known
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  rename_i path l hiVal hres _ hiIs
  exact
    sliceBoundOf_sound (s := ⟨run.sizes, run.state, path, l, hiVal, res⟩)
      ⟨fun _ ha => atomFact_evalScalar sc (ev := ⟨node.hi, .usize, hiVal⟩) ha hiIs, fun b hb => by
        cases hp : node.place with
        | var _ =>
          rw [hp] at hb hres
          exact resolve_var_size run (Facts.getD_some hb) hres
        | _ =>
          rw [hp] at hb
          simp [placeFact] at hb,
        ran, known⟩

/-- The value a variable is bound to is no larger than what `factOf` says of it. -/
public theorem factOf_sound (run : SizedRun) {bound : Exp} {res : NormalResult} {k : SizeLin}
    (known : factOf run.facts bound = some k)
    (ran : bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩) :
    res.val.size ≤ k.eval run.sizes := by
  obtain ⟨v, st'⟩ := res
  let sc : SizedCells := ⟨run.ctx.width, run.sizes, run.facts, run.state.cells, run.holds⟩
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact atomFact_sound sc known found
  | len p =>
    cases p with
    | var _ =>
      simp only [Exp.eval] at ran
      split at ran <;> try contradiction
      obtain ⟨cell, get, sizeLe⟩ := resolve_var_size run (Facts.getD_some known) ‹_›
      simp only [get] at ran
      cases cell <;> simp only [reduceCtorEq] at ran
      all_goals
        cases ran
        simp only [Val.size] at sizeLe ⊢
        exact sizeLe
    | _ => simp only [factOf, reduceCtorEq] at known
  | slice excl p lo hi =>
    exact factOf_sound_slice run (node := ⟨excl, p, lo, hi⟩) (res := ⟨v, st'⟩) known ran
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      cases known
      obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      simp only [Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap, Nat.le_refl]
    | _ => cases known
  | letIn ty bound body =>
    exact
      factOf_sound_letIn run (node := ⟨ty, bound, body⟩)
        (fun run' e res' k' he hk hr => by
          rcases he with rfl | rfl
          · exact factOf_sound run' hk hr
          · exact factOf_sound run' hk hr)
        ⟨known, ran⟩
  | seq first second =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · have hAfter :=
        FactsHold.after_eval
          ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩ ‹_›
      exact factOf_sound ⟨run.ctx, run.sizes, _, _, hAfter⟩ (res := ⟨v, st'⟩) known ran
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | ite c th el =>
    exact
      factOf_sound_ite run (node := ⟨c, th, el⟩) (res := ⟨v, st'⟩)
        (fun e k' he hk hr => by
          rcases he with rfl | rfl
          · exact factOf_sound { run with state := run.state.tick } hk hr
          · exact factOf_sound { run with state := run.state.tick } hk hr)
        ⟨known, ran⟩
  | _ => simp only [factOf, reduceCtorEq] at known

private theorem joinList_at :
    ∀ {as bs : List FieldFact} {k : Nat} (hk : k < (FieldFact.joinList as bs).length),
      ∃ (ha : k < as.length) (hb : k < bs.length), (FieldFact.joinList as bs)[k] = as[k].join bs[k]
  | [], _, _, hk | _ :: _, [], _, hk => by simp [FieldFact.joinList] at hk
  | _ :: _, _ :: _, 0, _ => ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
  | _ :: as, _ :: bs, k + 1, hk => by
    obtain ⟨ha, hb, heq⟩ :=
      joinList_at (as := as) (bs := bs) (k := k) (by simpa [FieldFact.joinList] using hk)
    exact ⟨Nat.succ_lt_succ ha, Nat.succ_lt_succ hb, heq⟩

private theorem FieldOk.join_side {sizes : List Nat} (left : Bool) :
    ∀ (a b : FieldFact) (v : Val),
      FieldOk (SizeOk sizes) (if left then a else b) v → FieldOk (SizeOk sizes) (a.join b) v
  | .leaf (some x), .leaf (some y), v, h => by
    simp only [FieldFact.join, FieldOk]
    cases left
    · exact Nat.le_trans (by simpa [FieldOk] using h) (SizeLin.le_eval_join x y sizes).2
    · exact Nat.le_trans (by simpa [FieldOk] using h) (SizeLin.le_eval_join x y sizes).1
  | .leaf none, b, _, _ => by cases b <;> simp [FieldFact.join]
  | .leaf (some _), .leaf none, _, _ | .leaf (some _), .fields _, _, _ => by simp [FieldFact.join]
  | .fields _, .leaf b, _, _ => by cases b <;> simp [FieldFact.join]
  | .fields as, .fields bs, .agg vs, h => by
    simp only [FieldFact.join, FieldOk]
    intro k hk w hw
    obtain ⟨ha, hb, heq⟩ := joinList_at hk
    rw [heq]
    have hmem : as[k] ∈ as := List.getElem_mem ha
    cases left
    · exact
        FieldOk.join_side false _ _ w
          (by
            simp at h
            exact h k hb w hw)
    · exact
        FieldOk.join_side true _ _ w
          (by
            simp at h
            exact h k ha w hw)
  | .fields _, .fields _, .scalar .., _ | .fields _, .fields _, .unit, _ | .fields _, .fields _,
    .enum .., _ | .fields _, .fields _, .ref _, _ | .fields _, .fields _, .slice .., _ => by
    simp [FieldFact.join]
termination_by a => sizeOf a
decreasing_by all_goals exact FieldFact.sizeOf_lt_of_mem hmem

/-- A cell list paired with word width, per-field size bounds under `SizeOk`, and evidence that
they hold. This is a mix: `width`, `sizes`, `ff`, and `cells` are data, and `holds` is proof. -/
private structure SizedFieldCells where
  /-- target word width for atom evaluation -/
  width : Width
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- per-field size bounds for each cell -/
  ff : FieldFacts
  /-- runtime variable cells -/
  cells : List Val
  /-- the field facts hold of `cells` under `SizeOk` -/
  holds : FieldFactsHold (SizeOk sizes) ff cells

/-- An atom evaluates to a value satisfying its `atomFieldFact`. -/
private theorem atomFieldFact_sound (sc : SizedFieldCells) {a : Atom} {v : Val}
    (found : a.eval sc.width sc.cells = some v) :
    FieldOk (SizeOk sc.sizes) (atomFieldFact sc.ff a) v := by
  cases a with
  | var j =>
    simp only [atomFieldFact, List.getD_eq_getElem?_getD]
    cases hfj : sc.ff[j]? with
    | none => simp
    | some f => exact sc.holds j f v hfj found
  | lit _ _ =>
    simp only [Atom.eval] at found
    split at found <;> cases found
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
    | none =>
      change FieldOk ok (.leaf none) w
      rw [FieldOk.eq_def]
      trivial
    | some fk =>
      have hklt : k < fs.length := (List.getElem?_eq_some_iff.mp hfk).1
      have hfeq : fs[k] = fk := by
        have := List.getElem?_eq_getElem hklt
        rw [hfk] at this
        exact Option.some.inj this.symm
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

/-- Reading a resolved place yields a value satisfying its `placeFieldFact`. -/
private theorem placeFieldFact_sound {ctx : Ctx} {sizes : List Nat} {ff : FieldFacts} {st : State} :
    ∀ {p : Place} {path : Path} {v : Val},
      FieldFactsHold (SizeOk sizes) ff st.cells →
        p.resolve ctx.width st = some path →
        st.get path = some v → FieldOk (SizeOk sizes) (placeFieldFact ff p) v
  | .var j, path, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    simp only [State.get] at hget
    split at hget <;> try contradiction
    next cell hcell =>
      simp only [Val.get] at hget
      cases hget
      simp only [State.cellAt] at hcell
      split at hcell <;> try contradiction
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
      have hgetMid : st.get bp = some mid := by simp only [State.get, State.cellAt, hcell, hmid]
      exact
        FieldOk.proj (placeFieldFact ff base) k mid v (placeFieldFact_sound holds hbp hgetMid) hvk
  | .index _ _, _, _, _, _, _ | .deref _, _, _, _, _, _ => by simp [placeFieldFact]

private theorem FieldOk.of_bound? {sizes : List Nat} {f : FieldFact} {v : Val} {b : SizeLin}
    (hok : FieldOk (SizeOk sizes) f v) (hb : f.bound? = some b) : v.size ≤ b.eval sizes := by
  cases f with
  | leaf ob =>
    cases ob <;> cases hb
    simpa [FieldOk, SizeOk] using hok
  | fields _ => cases hb

/-- A scalar atom evaluation respects any bound carried by its `atomFieldFact`. -/
private theorem atomFieldFact_evalScalar (sc : SizedFieldCells) {ev : ScalarAtomEval} {k : SizeLin}
    (known : (atomFieldFact sc.ff ev.atom).bound? = some k)
    (found : ev.atom.evalScalar sc.width sc.cells ev.ty = some ev.num) :
    ev.num ≤ k.eval sc.sizes := by
  simp only [Atom.evalScalar] at found
  split at found <;> (try split at found) <;> cases found
  exact FieldOk.of_bound? (v := .scalar _ ev.num) (atomFieldFact_sound sc ‹_›) known

/-- An evaluation context, sizes, tracking environment, state, and holding proofs for field-fact
soundness. This is a mix: `ctx`, `sizes`, `env`, and `st` are data, and `holds` and `rHolds` are
proof. -/
private structure SizedFieldRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime evaluation state -/
  st : State
  /-- field facts hold of `st.cells` under `SizeOk` -/
  holds : FieldFactsHold (SizeOk sizes) env.ff st.cells
  /-- reference tags hold of `st.cells` -/
  rHolds : RefInfoHold env.info env.ff st.cells

/-- The `letRefInfo` tag computed for `bound` stays valid in the post-`bound` `afterPair`
environment. -/
private theorem letRefInfo_afterPair (run : SizedFieldRun) {bound : Exp} {res : NormalResult}
    (ran : bound.eval run.ctx run.st.tick = some ⟨.normal res.val, res.after⟩) :
    RefInfoOk (afterPair run.env.info run.env.ff bound).1
      (afterPair run.env.info run.env.ff bound).2 res.after.cells.length
      (letRefInfo run.env.info run.env.ff bound) res.val := by
  cases hri : letRefInfo run.env.info run.env.ff bound with
  | unknown => trivial
  | safeRef
  | localArr =>
    have hleaf : bound.keepsField run.env.info run.env.ff = true := by
      cases bound with
      | borrow _ _
      | slice _ _ _ hi => rfl
      | atom _
      | mk _ _ => rfl
      | _ => simp [letRefInfo] at hri
    have hap : afterPair run.env.info run.env.ff bound = (run.env.info, run.env.ff) := by
      simp [afterPair, hleaf]
    rw [hap, ← hri]
    have p :=
      Exp.eval_keepsField_facts run.ctx sizeOk_set bound run.env.info run.env.ff run.st.tick _ hleaf
        run.holds run.rHolds ran
    exact letRefInfo_holds ⟨run.ctx, run.env, run.st.tick, run.rHolds⟩ p.len ran

private theorem mapM_getElem? {α β : Type} {f : α → Option β} {w : β} :
    ∀ {xs : List α} {vs : List β} {k : Nat},
      xs.mapM f = some vs → vs[k]? = some w → ∃ a, xs[k]? = some a ∧ f a = some w
  | [], _, _, hm, hw => by
    simp at hm
    cases hm
    cases hw
  | a :: as, _, k, hm, hw => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hv0 : f a with
    | none => simp [hv0] at hm
    | some v0 =>
      simp only [hv0] at hm
      cases hvs' : as.mapM f with
      | none => simp [hvs'] at hm
      | some vs' =>
        simp only [hvs', pure, Option.some.injEq] at hm
        subst hm
        cases k with
        | zero =>
          cases hw
          exact ⟨a, rfl, hv0⟩
        | succ k => exact mapM_getElem? (xs := as) hvs' hw

private theorem sliceBoundOf_nat_ok {sizes : List Nat} {ty : Scalar} {val : Nat}
    {lBound rBound : Option SizeLin} (hL : ∀ lb, lBound = some lb → val ≤ lb.eval sizes)
    (hR : ∀ rb, rBound = some rb → val ≤ rb.eval sizes) :
    FieldOk (SizeOk sizes) (.leaf (sliceBoundOf lBound rBound)) (.scalar ty val) := by
  cases hlb : lBound <;> cases hrb : rBound <;> simp only [sliceBoundOf, FieldOk, SizeOk, Val.size]
  · exact hR _ hrb
  · exact hL _ hlb
  · split
    · exact hR _ hrb
    · exact hL _ hlb

/-- Operation and operand bounds for binary arithmetic fact soundness. This is data. -/
private structure BinOperands where
  /-- target word width -/
  width : Width
  /-- binary operation -/
  op : BinOp
  /-- scalar type of operands -/
  ty : Scalar
  /-- left operand value -/
  lhs : Nat
  /-- right operand value -/
  rhs : Nat
  /-- optional bound on the left operand -/
  lBound : Option SizeLin
  /-- optional bound on the right operand -/
  rBound : Option SizeLin

/-- Evidence that `BinOperands` bounds hold at `sizes`. This is proof-only evidence. -/
private structure BinOperands.Ok (sizes : List Nat) (ops : BinOperands) : Prop where
  /-- the left operand satisfies its optional bound -/
  left : ∀ lb, ops.lBound = some lb → ops.lhs ≤ lb.eval sizes
  /-- the right operand satisfies its optional bound -/
  right : ∀ rb, ops.rBound = some rb → ops.rhs ≤ rb.eval sizes

/-- A value bounded by the product of two bounded operands satisfies the `binFact` multiplication
bound. -/
private theorem mulBound_ok {sizes : List Nat} {ty : Scalar} {val : Nat} {ops : BinOperands}
    (hle : val ≤ ops.lhs * ops.rhs) (hOps : ops.Ok sizes) :
    FieldOk (SizeOk sizes) (.leaf (binFact .mul .u64 ops.lBound ops.rBound)) (.scalar ty val) := by
  dsimp only [binFact, Scalar.signed]
  cases hl : ops.lBound <;> cases hr : ops.rBound <;> try simp
  rename_i lb rb
  have ha := hOps.left lb hl
  have hb := hOps.right rb hr
  split
  · rename_i hc
    rw [SizeLin.eval_isConst hc] at ha
    simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale]
    exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
  · split
    · rename_i hc
      rw [SizeLin.eval_isConst hc] at hb
      simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale, Nat.mul_comm rb.const]
      exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
    · simp

/-- Applying a binary operation to bounded operands yields a value satisfying `binFact`. -/
private theorem binFact_sound {sizes : List Nat} {ops : BinOperands} {v : Val} (hOps : ops.Ok sizes)
    (happ : ops.op.apply ops.width ops.ty ops.lhs ops.rhs = some v) :
    FieldOk (SizeOk sizes) (.leaf (binFact ops.op ops.ty ops.lBound ops.rBound)) v := by
  unfold binFact
  split
  · simp
  · have hu : ops.ty.signed = false := by cases hs : ops.ty.signed <;> simp_all
    rw [BinOp.apply_of_nat (by simp [hu])] at happ
    have scalarResult {ok : Bool} {val : Nat} (hr : ops.ty.result ok val = some v) :
      ok = true ∧ v = .scalar ops.ty val := by
      unfold Scalar.result at hr
      split at hr <;> cases hr
      exact ⟨‹_›, rfl⟩
    cases hop : ops.op with
    | sub
    | div
    | shr =>
      rw [hop] at happ
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases hl : ops.lBound <;> simp only [FieldOk, SizeOk, Val.size]
      have ha := hOps.left _ hl
      first
      | omega
      | exact Nat.le_trans (Nat.div_le_self ops.lhs ops.rhs) ha
      |
        simpa [Nat.shiftRight_eq_div_pow] using
          Nat.le_trans (Nat.div_le_self ops.lhs (2 ^ ops.rhs)) ha
    | mod =>
      rw [hop] at happ
      obtain ⟨hok, rfl⟩ := scalarResult happ
      have hb0 : 0 < ops.rhs := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hok
        omega
      exact
        sliceBoundOf_nat_ok (fun _ hm => Nat.le_trans (Nat.mod_le ops.lhs ops.rhs) (hOps.left _ hm))
          (fun _ hm => Nat.le_trans (Nat.le_of_lt (Nat.mod_lt ops.lhs hb0)) (hOps.right _ hm))
    | band =>
      rw [hop] at happ
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact
        sliceBoundOf_nat_ok (fun _ hm => Nat.le_trans Nat.and_le_left (hOps.left _ hm))
          (fun _ hm => Nat.le_trans Nat.and_le_right (hOps.right _ hm))
    | add
    | addW =>
      rw [hop] at happ
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases hl : ops.lBound <;> cases hr : ops.rBound <;>
        simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_add]
      have := hOps.left _ hl
      have := hOps.right _ hr
      have := Nat.mod_le (ops.lhs + ops.rhs) (ops.ty.size ops.width)
      omega
    | mul =>
      rw [hop] at happ
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact mulBound_ok (Nat.le_refl _) hOps
    | mulW =>
      rw [hop] at happ
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact mulBound_ok (Nat.mod_le _ _) hOps
    | _ => simp

/-- Inputs for unary arithmetic fact soundness. This is data. -/
private structure UnOperand where
  /-- unary operation -/
  op : UnOp
  /-- input scalar type -/
  ty : Scalar
  /-- input scalar number -/
  arg : Nat
  /-- optional bound on the input -/
  bound : Option SizeLin

/-- Applying a unary operation to a bounded operand yields a value satisfying `unFact`. -/
private theorem unFact_sound {width : Width} {sizes : List Nat} {u : UnOperand} {v : Val}
    (hA : ∀ ab, u.bound = some ab → u.arg ≤ ab.eval sizes)
    (happ : u.op.apply width u.ty u.arg = some v) :
    FieldOk (SizeOk sizes) (.leaf (unFact u.op u.ty u.bound)) v := by
  cases hop : u.op with
  | toU64
  | toU8
  | toUsize =>
    rw [hop] at happ
    simp only [UnOp.apply] at happ
    try (split at happ <;> try contradiction)
    cases happ
    cases hb : u.bound <;> simp [unFact, Val.u64, Val.u8, Val.usize]
    exact hA _ hb
  | toU8W =>
    rw [hop] at happ
    cases happ
    have hlt := Nat.mod_lt u.arg (by decide : 0 < 256)
    cases hb : u.bound <;> simp only [unFact]
    · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]
      omega
    · split
      · simp only [FieldOk, SizeOk, Val.size, Val.u8]
        exact Nat.le_trans (Nat.mod_le u.arg 256) (hA _ hb)
      · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]
        omega
  | conv target =>
    rw [hop] at happ
    simp only [unFact]
    split
    · rename_i huns
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at huns
      simp only [UnOp.apply] at happ
      split at happ <;> cases happ
      cases hb : u.bound
      · simp
      · simp only [FieldOk, SizeOk, Val.size, Scalar.ofInt, Scalar.toInt, huns.1, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        have hmod :
          (u.arg : Int) % (target.size width : Nat) =
            ((u.arg % target.size width : Nat) : Int) := by
          omega
        rw [hmod, Int.toNat_natCast]
        exact Nat.le_trans (Nat.mod_le u.arg (target.size width)) (hA _ hb)
    · simp
  | _ => simp [unFact]

private theorem keepBoundFact_sound {ok : SizeLin → Val → Prop} {s1 : RefInfos} {body : Exp}
    {bf : FieldFact} {v : Val} (hok : FieldOk ok bf v) :
    FieldOk ok (keepBoundFact s1 body bf) v := by
  unfold keepBoundFact
  split
  · exact hok
  · cases bf with
    | leaf _ => simp
    | fields fs =>
      dsimp only
      split <;> try simp
      split <;> try simp
      cases v with
      | agg vs =>
        simp only [FieldOk] at hok ⊢
        intro k hk w hw
        simp only [List.length_mapIdx] at hk
        simp only [List.getElem_mapIdx]
        split
        · simp
        · split
          · exact hok k hk w hw
          · simp
      | _ => simp

/-- A slice expression evaluates to a slice satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_slice (run : SizedFieldRun) {excl : Bool} {p : Place}
    {lo hi : Atom} {res : NormalResult}
    (ran : (Exp.slice excl p lo hi).eval run.ctx run.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff (.slice excl p lo hi))
      res.val := by
  let sc : SizedFieldCells := ⟨run.ctx.width, run.sizes, run.env.ff, run.st.cells, run.holds⟩
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  rename_i path l h hres _ hiIs
  simp only [fieldFactOf]
  cases hs :
    sliceBoundOf (atomFieldFact run.env.ff hi).bound? (placeFieldFact run.env.ff p).bound? with
  | none => simp
  | some k =>
    simpa [FieldOk, SizeOk] using
      sliceBoundOf_sound (s := ⟨run.sizes, run.st, path, l, h, res⟩)
        ⟨fun _ ha => atomFieldFact_evalScalar sc (ev := ⟨hi, .usize, h⟩) ha hiIs, fun b hb => by
          cases hget : run.st.get path with
          | none =>
            simp only [hget] at ran
            cases ran
          | some cell =>
            exact ⟨cell, rfl, FieldOk.of_bound? (placeFieldFact_sound run.holds hres hget) hb⟩,
          ran, hs⟩

/-- An aggregate constructor evaluates to a value satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_mk (run : SizedFieldRun) {ty : Ty} {args : List Atom}
    {res : NormalResult}
    (ran : (Exp.mk ty args).eval run.ctx run.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff (.mk ty args)) res.val := by
  obtain ⟨v, st'⟩ := res
  let sc : SizedFieldCells := ⟨run.ctx.width, run.sizes, run.env.ff, run.st.cells, run.holds⟩
  cases ty with
  | arr _ _ =>
    obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    simp only [fieldFactOf, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, length_mapM_eq hmap,
      Nat.le_refl]
  | struct _ _ =>
    obtain ⟨vs, hmap, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    simp only [fieldFactOf, FieldOk]
    intro k hk w hw
    simp only [List.length_map] at hk
    obtain ⟨a, ha, hwa⟩ := mapM_getElem? hmap hw
    have hakeq : args[k] = a := by simpa [List.getElem?_eq_getElem hk] using ha
    simp only [List.getElem_map, hakeq]
    exact atomFieldFact_sound sc hwa
  | _ => simp only [fieldFactOf, FieldOk]

/-- A length expression evaluates to a scalar satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_len (run : SizedFieldRun) {p : Place} {res : NormalResult}
    (ran : (Exp.len p).eval run.ctx run.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff (.len p)) res.val := by
  obtain ⟨v, st'⟩ := res
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  next path hres =>
    cases hget : run.st.get path with
    | none => simp [hget] at ran
    | some cell =>
      rw [hget] at ran
      have hok := placeFieldFact_sound run.holds hres hget
      cases cell <;> simp at ran
      all_goals
        cases ran
        simp only [fieldFactOf]
        cases hb : (placeFieldFact run.env.ff p).bound? with
        | none => simp
        | some b => simpa [FieldOk, SizeOk, Val.size] using FieldOk.of_bound? hok hb

/-- A `letIn` expression evaluates to a value satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_letIn (run : SizedFieldRun) {node : LetArgs} {res : NormalResult}
    (ih :
      ∀ (run' : SizedFieldRun) (e : Exp) (res' : NormalResult),
        (e = node.bound ∨ e = node.body) →
          e.eval run'.ctx run'.st = some ⟨.normal res'.val, res'.after⟩ →
          FieldOk (SizeOk run'.sizes) (fieldFactOf run'.env.info run'.env.ff e) res'.val)
    (ran :
      (Exp.letIn node.ty node.bound node.body).eval run.ctx run.st =
        some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes)
      (fieldFactOf run.env.info run.env.ff (.letIn node.ty node.bound node.body)) res.val := by
  obtain ⟨v, st'⟩ := res
  let fsTick : FieldState := ⟨⟨SizeOk run.sizes, run.env⟩, run.st.tick, run.holds, run.rHolds⟩
  simp only [fieldFactOf]
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  · rename_i v₁ st1 hb
    obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran
    obtain ⟨sig2, st2⟩ := o2
    simp only [Outcome.pop, Outcome.mk.injEq] at popEq
    cases popEq.1
    have ⟨hff1, hri1⟩ := afterPair_eval fsTick sizeOk_set hb
    have hbf := ih { run with st := run.st.tick } node.bound ⟨v₁, st1⟩ (.inl rfl) hb
    let boundFact :=
      keepBoundFact
        (letRefInfo run.env.info run.env.ff node.bound ::
          (afterPair run.env.info run.env.ff node.bound).1)
        node.body (fieldFactOf run.env.info run.env.ff node.bound)
    have hff' :=
      hff1.push (cell := ⟨boundFact, v₁⟩)
        (keepBoundFact_sound (s1 :=
          letRefInfo run.env.info run.env.ff node.bound ::
            (afterPair run.env.info run.env.ff node.bound).1)
          (body := node.body) hbf)
    have hri' :=
      RefInfoHold.push (env :=
        ⟨(afterPair run.env.info run.env.ff node.bound).1,
          (afterPair run.env.info run.env.ff node.bound).2⟩)
        ⟨letRefInfo run.env.info run.env.ff node.bound, boundFact⟩ hri1
        (letRefInfo_afterPair run (res := ⟨v₁, st1⟩) hb)
    exact
      ih ⟨run.ctx, run.sizes, ⟨_, _⟩, st1.push v₁, hff', hri'⟩ node.body ⟨v, st2⟩ (.inr rfl) ranBody
  · rename_i notNorm _
    cases ran
    exact absurd rfl (notNorm _)

/-- A binary operation expression evaluates to a value satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_bin (run : SizedFieldRun) {node : BinArgs} {res : NormalResult}
    (ran :
      (Exp.bin node.op node.ty node.lhs node.rhs).eval run.ctx run.st =
        some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes)
      (fieldFactOf run.env.info run.env.ff (.bin node.op node.ty node.lhs node.rhs)) res.val := by
  obtain ⟨v, st'⟩ := res
  let sc : SizedFieldCells := ⟨run.ctx.width, run.sizes, run.env.ff, run.st.cells, run.holds⟩
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  obtain ⟨w, happ, heq⟩ := Option.map_eq_some_iff.mp ran
  cases heq
  exact
    binFact_sound (ops :=
      ⟨run.ctx.width, node.op, node.ty, _, _, (atomFieldFact run.env.ff node.lhs).bound?,
        (atomFieldFact run.env.ff node.rhs).bound?⟩)
      ⟨fun _ hb => atomFieldFact_evalScalar sc (ev := ⟨node.lhs, node.ty, _⟩) hb ‹_›, fun _ hb =>
        atomFieldFact_evalScalar sc (ev := ⟨node.rhs, node.ty, _⟩) hb ‹_›⟩
      happ

/-- A unary operation expression evaluates to a value satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_un (run : SizedFieldRun) {op : UnOp} {ty : Scalar} {arg : Atom}
    {res : NormalResult}
    (ran : (Exp.un op ty arg).eval run.ctx run.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff (.un op ty arg)) res.val := by
  obtain ⟨v, st'⟩ := res
  let sc : SizedFieldCells := ⟨run.ctx.width, run.sizes, run.env.ff, run.st.cells, run.holds⟩
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  obtain ⟨w, happ, heq⟩ := Option.map_eq_some_iff.mp ran
  cases heq
  exact
    unFact_sound (u := ⟨op, ty, _, (atomFieldFact run.env.ff arg).bound?⟩)
      (fun _ hb => atomFieldFact_evalScalar sc (ev := ⟨arg, ty, _⟩) hb ‹_›) happ

/-- Any normally evaluating expression yields a value satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound (run : SizedFieldRun) {bound : Exp} {res : NormalResult}
    (ran : bound.eval run.ctx run.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff bound) res.val := by
  obtain ⟨v, st'⟩ := res
  let sc : SizedFieldCells := ⟨run.ctx.width, run.sizes, run.env.ff, run.st.cells, run.holds⟩
  let fsTick : FieldState := ⟨⟨SizeOk run.sizes, run.env⟩, run.st.tick, run.holds, run.rHolds⟩
  cases bound with
  | atom a =>
    obtain ⟨w, found, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact atomFieldFact_sound sc found
  | bin op ty lhs rhs => exact fieldFactOf_sound_bin run (node := ⟨op, ty, lhs, rhs⟩) ran
  | un op ty arg => exact fieldFactOf_sound_un run ran
  | read p =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    obtain ⟨w, hget, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact placeFieldFact_sound run.holds ‹_› hget
  | len p => exact fieldFactOf_sound_len run ran
  | slice excl p lo hi => exact fieldFactOf_sound_slice run ran
  | mk ty args => exact fieldFactOf_sound_mk run ran
  | letIn ty bound body =>
    exact
      fieldFactOf_sound_letIn run (node := ⟨ty, bound, body⟩)
        (fun run' e res' he hr => by
          rcases he with rfl | rfl
          · exact fieldFactOf_sound run' hr
          · exact fieldFactOf_sound run' hr)
        ran
  | seq first second =>
    simp only [fieldFactOf]
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · rename_i v1 st1 hf
      have ⟨hff1, hri1⟩ := afterPair_eval fsTick sizeOk_set hf
      exact fieldFactOf_sound ⟨run.ctx, run.sizes, ⟨_, _⟩, st1, hff1, hri1⟩ (res := ⟨v, st'⟩) ran
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | ite c th el =>
    simp only [fieldFactOf]
    simp only [Exp.eval] at ran
    split at ran <;> try cases ran
    · exact
        FieldOk.join_side true _ _ _
          (fieldFactOf_sound { run with st := run.st.tick } (res := ⟨v, st'⟩) ran)
    · exact
        FieldOk.join_side false _ _ _
          (fieldFactOf_sound { run with st := run.st.tick } (res := ⟨v, st'⟩) ran)
  | _ => simp only [fieldFactOf, FieldOk]

/-- Pushing the normal result of `bound` preserves both `FieldFactsHold` and `RefInfoHold` for
the body of a `letIn` expression. -/
private theorem holds_letInField (run : SizedFieldRun) {bound body : Exp} {res : NormalResult}
    (ran : bound.eval run.ctx run.st.tick = some ⟨.normal res.val, res.after⟩) :
    FieldFactsHold (SizeOk run.sizes)
        (letFieldFact run.env.info run.env.ff bound body ::
          (afterPair run.env.info run.env.ff bound).2)
        (res.after.push res.val).cells ∧
      RefInfoHold
        (letRefInfo run.env.info run.env.ff bound :: (afterPair run.env.info run.env.ff bound).1)
        (letFieldFact run.env.info run.env.ff bound body ::
          (afterPair run.env.info run.env.ff bound).2)
        (res.after.push res.val).cells := by
  let fsTick : FieldState := ⟨⟨SizeOk run.sizes, run.env⟩, run.st.tick, run.holds, run.rHolds⟩
  have ⟨hff1, hri1⟩ := afterPair_eval fsTick sizeOk_set ran
  exact
    ⟨hff1.push (cell := ⟨letFieldFact run.env.info run.env.ff bound body, res.val⟩)
        (keepBoundFact_sound (fieldFactOf_sound { run with st := run.st.tick } ran)),
      RefInfoHold.push (env :=
        ⟨(afterPair run.env.info run.env.ff bound).1, (afterPair run.env.info run.env.ff bound).2⟩)
        ⟨letRefInfo run.env.info run.env.ff bound, letFieldFact run.env.info run.env.ff bound body⟩
        hri1 (letRefInfo_afterPair run ran)⟩

private theorem FieldFact.bound?_eq_some {ff : FieldFacts} {j : Nat} {b : SizeLin}
    (h : (ff.getD j (.leaf none)).bound? = some b) : ff[j]? = some (.leaf (some b)) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hf : ff[j]? with
  | none => simp [hf, FieldFact.bound?] at h
  | some f =>
    rw [hf] at h
    cases f with
    | fields _ => simp [FieldFact.bound?] at h
    | leaf ob =>
      cases ob <;> simp [FieldFact.bound?] at h
      cases h
      rfl

private theorem FieldFactsLe.of_onlyFieldFact {ff : FieldFacts} {snapshot : Nat} {b : SizeLin}
    (hb : (ff.getD snapshot (.leaf none)).bound? = some b) :
    FieldFactsLe (onlyFieldFact snapshot b) ff := fun i f hf => by
  simp only [onlyFieldFact] at hf
  by_cases hi : i < snapshot
  · rw [List.getElem?_append_left (by simp [hi]), List.getElem?_replicate] at hf
    simp only [hi, ↓reduceIte, Option.some.injEq] at hf
    exact .inl hf.symm
  · have hlen := (List.getElem?_eq_some_iff.mp hf).1
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    have : i = snapshot := by omega
    subst this
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hf
    cases hf
    exact .inr (FieldFact.bound?_eq_some hb)

/-- Inputs for `loopBoundOf_le`. This is data. -/
private structure LoopBoundInput where
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- optional bound on the upper loop atom -/
  hiBound : Option SizeLin
  /-- optional guard-derived iteration bound -/
  guarded : Option SizeLin
  /-- static loop iteration limit -/
  limit : Nat
  /-- step bound per loop body iteration -/
  bodyBound : SizeLin
  /-- state before the loop -/
  st : State
  /-- outcome of the loop -/
  out : Outcome
  /-- runtime lower bound -/
  lo : Nat
  /-- runtime upper bound -/
  hi : Nat

/-- Preconditions for `loopBoundOf_le`. This is proof-only evidence. -/
private structure LoopBoundPre (inp : LoopBoundInput) : Prop where
  /-- any iteration count upper bound `n ≥ hi - lo` bounds the loop's steps -/
  counted :
    ∀ n,
      inp.hi - inp.lo ≤ n →
        inp.out.state.steps ≤ inp.st.steps + 1 + n * inp.bodyBound.eval inp.sizes
  /-- any `hiBound` bounds `inp.hi` -/
  hiVal : ∀ k, inp.hiBound = some k → inp.hi ≤ k.eval inp.sizes
  /-- any guard bound `k` bounds the loop to at most `k + 1` iterations -/
  byGuard :
    ∀ k,
      inp.guarded = some k →
        inp.out.state.steps ≤
          inp.st.steps + 1 + (k.eval inp.sizes + 1) * inp.bodyBound.eval inp.sizes
  /-- the iteration count fits the static limit -/
  fits : inp.hi - inp.lo ≤ inp.limit

/-- A loop's step count stays within `loopBoundOf` given counted, variable-bound, guarded, and
static-limit bounds. -/
private theorem loopBoundOf_le (inp : LoopBoundInput) (pre : LoopBoundPre inp) :
    inp.out.state.steps ≤
      inp.st.steps +
        (loopBoundOf inp.hiBound inp.guarded inp.limit inp.bodyBound).eval inp.sizes := by
  have byLimit :
    inp.out.state.steps ≤
      inp.st.steps + (SizeLin.plus 1 (.scale inp.limit inp.bodyBound)).eval inp.sizes := by
    have := pre.counted inp.limit pre.fits
    simp only [SizeLin.eval_plus, SizeLin.eval_scale]
    omega
  unfold loopBoundOf
  cases hbc : inp.bodyBound.isConst <;> cases hhi : inp.hiBound
  · cases hgd : inp.guarded
    · exact byLimit
    · rename_i k
      dsimp only
      split
      · rename_i hc
        have stopped := pre.byGuard k hgd
        rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp hc).1] at stopped
        simp only [SizeLin.eval_plus, SizeLin.eval_scale]
        omega
      · exact byLimit
  · rename_i k
    dsimp only
    split
    · rename_i hc
      have hsz := pre.hiVal k hhi
      rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp hc).1] at hsz
      have := pre.counted k.const (Nat.le_trans (Nat.sub_le inp.hi inp.lo) hsz)
      simp only [SizeLin.eval_plus, SizeLin.eval_scale]
      omega
    · exact byLimit
  · cases hgd : inp.guarded
    · exact byLimit
    · rename_i k
      have stopped := pre.byGuard k hgd
      simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst hbc, Nat.add_mul,
        Nat.one_mul] at stopped ⊢
      rw [Nat.mul_comm inp.bodyBound.const]
      omega
  · rename_i k
    have := pre.counted _ (Nat.le_trans (Nat.sub_le inp.hi inp.lo) (pre.hiVal k hhi))
    rw [SizeLin.eval_isConst hbc] at this
    simp only [SizeLin.eval_plus, SizeLin.eval_scale]
    rw [Nat.mul_comm]
    omega

/-- Inputs for `loop_steps_sizedField`. This is a mix: `run` holds data and holding proofs, and
the remaining fields are loop data. -/
private structure SizedLoopInput where
  /-- evaluation context, sizes, tracking environment, state, and holding proofs -/
  run : SizedFieldRun
  /-- scalar type of the loop counter -/
  ty : Scalar
  /-- upper-bound atom of the loop -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp
  /-- outcome of the loop -/
  out : Outcome
  /-- runtime lower bound -/
  loVal : Nat
  /-- runtime upper bound -/
  hiVal : Nat

/-- The loop invariant maintained across iterations of `loop_steps_sizedField`, requiring that both
the `afterPair` tail facts and any guarded snapshot bound survive every iteration. -/
private def LoopInv (inp : SizedLoopInput) (p : RefInfos × FieldFacts) (s : State) : Prop :=
  FieldFactsHold (SizeOk inp.run.sizes) p.2.tail s.cells ∧
    RefInfoHold p.1.tail p.2.tail s.cells ∧
    ∀ snapshot b,
      (inp.run.env.ff.getD snapshot (.leaf none)).bound? = some b →
        inp.body.keepsField (.unknown :: inp.run.env.info)
            (.leaf none :: onlyFieldFact snapshot b) =
          true →
        FieldFactsHold (SizeOk inp.run.sizes) (onlyFieldFact snapshot b) s.cells ∧
          RefInfoHold inp.run.env.info (onlyFieldFact snapshot b) s.cells

/-- Facts holding on entry to and exit from one loop body evaluation. This is proof-only
evidence. -/
private structure LoopStepFacts (inp : SizedLoopInput) (p : RefInfos × FieldFacts) (i : Nat)
    (s : State) (o' : Outcome) : Prop where
  /-- field facts hold after pushing the loop counter -/
  bodyFacts : FieldFactsHold (SizeOk inp.run.sizes) p.2 (s.push (.scalar inp.ty i)).cells
  /-- reference tags hold after pushing the loop counter -/
  bodyRefs : RefInfoHold p.1 p.2 (s.push (.scalar inp.ty i)).cells
  /-- tail field facts hold after popping the loop counter -/
  afterFacts : FieldFactsHold (SizeOk inp.run.sizes) p.2.tail o'.pop.state.cells
  /-- tail reference tags hold after popping the loop counter -/
  afterRefs : RefInfoHold p.1.tail p.2.tail o'.pop.state.cells

/-- Preconditions for `loop_step_pair`. This is proof-only evidence. -/
private structure LoopStepPre (inp : SizedLoopInput) (p : RefInfos × FieldFacts) (i : Nat)
    (s : State) (o' : Outcome) : Prop where
  /-- `p` is the `afterPair` environment for the loop body -/
  hp : p = afterPair (.unknown :: inp.run.env.info) (.leaf none :: inp.run.env.ff) inp.body
  /-- the loop invariant holds of `s` -/
  inv : LoopInv inp p s
  /-- evaluating the loop body after pushing `i` yields `o'` -/
  ranBody : inp.body.eval inp.run.ctx (s.push (.scalar inp.ty i)) = some o'

/-- One loop body run preserves the `afterPair` field facts and reference tags across pushing and
popping the loop counter. -/
private theorem loop_step_pair (inp : SizedLoopInput) {p : RefInfos × FieldFacts} {i : Nat}
    {s : State} {o' : Outcome} (pre : LoopStepPre inp p i s o') : LoopStepFacts inp p i s o' := by
  obtain ⟨p1, p2⟩ := p
  have hp := pre.hp
  have inv := pre.inv
  have ranBody := pre.ranBody
  have spec := afterPair_spec (.unknown :: inp.run.env.info) (.leaf none :: inp.run.env.ff) inp.body
  rw [← hp] at spec
  cases p2 with
  | nil =>
    have hp1 : p1 = [] := spec.lenEq.elim id fun eq => by simp at eq
    subst hp1
    exact
      ⟨FieldFactsHold.nil _ _, fun _ _ _ => trivial, FieldFactsHold.nil _ _, fun _ _ _ => trivial⟩
  | cons f0
    ff1 =>
    have hf0 : f0 = .leaf none :=
      (spec.ffLe 0 f0 (by simp)).elim id fun eq => by
        cases eq
        rfl
    subst hf0
    have hff1 : FieldFactsHold (SizeOk inp.run.sizes) ff1 s.cells := inv.1
    have hri1 : RefInfoHold p1.tail ff1 s.cells := inv.2.1
    have hinfoEq : p1 = .unknown :: inp.run.env.info ∨ p1 = [] := spec.infoEq
    have hriE : RefInfoHold p1 (.leaf none :: ff1) (s.push (.scalar inp.ty i)).cells := by
      rcases hinfoEq with h1 | h1 <;> rw [h1]
      · exact RefInfoHold.push_none (by simpa [h1] using hri1)
      · exact fun _ _ _ => trivial
    have hkb : inp.body.keepsField p1 (.leaf none :: ff1) = true := by
      rcases spec.keepsOrNil with hk | hnil
      · exact hk
      · cases hnil
    have pr :=
      Exp.eval_keepsField_facts inp.run.ctx sizeOk_set inp.body p1 (.leaf none :: ff1) _ _ hkb
        (hff1.push_none _) hriE ranBody
    refine ⟨hff1.push_none _, hriE, pr.facts.tail, ?_⟩
    rcases hinfoEq with h1 | h1
    · have pr' :
        StatePreserved (SizeOk inp.run.sizes) (.unknown :: inp.run.env.info) (.leaf none :: ff1)
          (s.push (.scalar inp.ty i)) o'.state := by
        simpa [h1] using pr
      have hri1' : RefInfoHold inp.run.env.info ff1 s.cells := by simpa [h1] using hri1
      have popped :=
        StatePreserved.pop (fe := ⟨SizeOk inp.run.sizes, ⟨inp.run.env.info, ff1⟩⟩) (ev := ⟨s, o'⟩)
          hri1' pr'
      simpa [h1] using popped.refs
    · rw [h1]
      exact fun _ _ _ => trivial

/-- Counter index, entry state, and outcome for one loop iteration. This is data. -/
private structure LoopIter where
  /-- loop counter value for the iteration -/
  idx : Nat
  /-- state at the start of the iteration -/
  st : State
  /-- outcome produced by the iteration -/
  out : Outcome

/-- Preconditions for `loop_step_once`. This is proof-only evidence. -/
private structure LoopOncePre (inp : SizedLoopInput) (p : RefInfos × FieldFacts) (it : LoopIter) :
    Prop where
  /-- `p` is the `afterPair` environment for the loop body -/
  hp : p = afterPair (.unknown :: inp.run.env.info) (.leaf none :: inp.run.env.ff) inp.body
  /-- the loop body respects its `sizedField` step bound -/
  bodyLe :
    ∀ s o,
      FieldFactsHold (SizeOk inp.run.sizes) p.2 s.cells →
        RefInfoHold p.1 p.2 s.cells →
        inp.body.eval inp.run.ctx s = some o →
        o.state.steps ≤ s.steps + (inp.body.sizedField p.1 p.2).eval inp.run.sizes
  /-- the loop invariant holds at `it.st` -/
  inv : LoopInv inp p it.st
  /-- running the loop body and popping produces `it.out` -/
  ranOnce :
    (inp.body.eval inp.run.ctx (it.st.push (.scalar inp.ty it.idx))).map Outcome.pop = some it.out

/-- One loop iteration from a state satisfying `LoopInv` preserves `LoopInv` and advances steps by
at most the body bound. -/
private theorem loop_step_once (inp : SizedLoopInput) {p : RefInfos × FieldFacts} (it : LoopIter)
    (pre : LoopOncePre inp p it) :
    it.out.state.steps ≤ it.st.steps + (inp.body.sizedField p.1 p.2).eval inp.run.sizes ∧
      LoopInv inp p it.out.state := by
  obtain ⟨o', ranBody, hpop⟩ := Option.map_eq_some_iff.mp pre.ranOnce
  rw [← hpop]
  have hPair := loop_step_pair inp ⟨pre.hp, pre.inv, ranBody⟩
  have hle := pre.bodyLe _ _ hPair.bodyFacts hPair.bodyRefs ranBody
  simp only [Outcome.pop, State.pop, State.push] at hle ⊢
  refine ⟨hle, hPair.afterFacts, hPair.afterRefs, fun snapshot b hb keeps => ?_⟩
  have ⟨hff', hri'⟩ := pre.inv.2.2 snapshot b hb keeps
  have prBody :=
    Exp.eval_keepsField_facts inp.run.ctx sizeOk_set inp.body (.unknown :: inp.run.env.info)
      (.leaf none :: onlyFieldFact snapshot b) _ _ keeps (hff'.push_none _) hri'.push_none ranBody
  have pr :=
    StatePreserved.pop (fe := ⟨SizeOk inp.run.sizes, ⟨inp.run.env.info, onlyFieldFact snapshot b⟩⟩)
      (ev := ⟨it.st, o'⟩) hri' prBody
  exact ⟨pr.facts, pr.refs⟩

/-- Preconditions for `loop_guarded_steps`. This is proof-only evidence. -/
private structure GuardedLoopPre (inp : SizedLoopInput) (p : RefInfos × FieldFacts) (k : SizeLin) :
    Prop where
  /-- the loop invariant holds after the initial loop tick -/
  initP : LoopInv inp p inp.run.st.tick
  /-- every iteration preserves `LoopInv` and respects the body step bound -/
  once :
    ∀ (i : Nat) (s : State) (o : Outcome),
      LoopInv inp p s →
        (inp.body.eval inp.run.ctx (s.push (.scalar inp.ty i))).map Outcome.pop = some o →
        o.state.steps ≤ s.steps + (inp.body.sizedField p.1 p.2).eval inp.run.sizes ∧
          LoopInv inp p o.state
  /-- `guardedBoundField` derives the guard bound `k` -/
  guarded : guardedBoundField inp.run.env.info inp.run.env.ff inp.body = some k
  /-- iterating the loop body yields `inp.out` -/
  ran :
    Exp.iterate (fun i s => (inp.body.eval inp.run.ctx (s.push (.scalar inp.ty i))).map Outcome.pop)
        (inp.hiVal - inp.loVal) inp.loVal inp.run.st.tick =
      some inp.out

/-- A guarded loop stops after at most `k + 1` iterations when `guardedBoundField` yields `k`. -/
private theorem loop_guarded_steps (inp : SizedLoopInput) {p : RefInfos × FieldFacts} {k : SizeLin}
    (pre : GuardedLoopPre inp p k) :
    inp.out.state.steps ≤
      inp.run.st.steps + 1 +
        (k.eval inp.run.sizes + 1) * (inp.body.sizedField p.1 p.2).eval inp.run.sizes := by
  have guarded := pre.guarded
  simp only [guardedBoundField] at guarded
  cases isGuard : guardSnapshot? inp.body with
  | none => simp [isGuard] at guarded
  | some snapshot =>
    simp only [isGuard, Option.bind_some] at guarded
    cases hb : (inp.run.env.ff.getD snapshot (.leaf none)).bound? with
    | none => simp only [hb, Option.bind_none, reduceCtorEq] at guarded
    | some b =>
      simp only [hb, Option.bind_some] at guarded
      split at guarded <;> try contradiction
      cases guarded
      rename_i keeps
      obtain ⟨gb⟩ := guardSnapshot?_eq isGuard
      refine
        Exp.iterate_steps_le (P := LoopInv inp p) (stop := k.eval inp.run.sizes)
          (inp.hiVal - inp.loVal) inp.loVal (k.eval inp.run.sizes + 1) inp.run.st.tick inp.out
          (fun i s o _ _ inv ranOnce => by
            obtain ⟨le, inv'⟩ := pre.once i s o inv ranOnce
            refine ⟨le, fun going => ⟨inv', ?_⟩⟩
            obtain ⟨oBody, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
            have ranSeq :
              (Exp.seq (guardTerm gb.ty snapshot) gb.rest).eval inp.run.ctx
                  (s.push (.scalar inp.ty i)) =
                some oBody := by
              rw [← gb.eq]
              exact ranBody
            obtain ⟨snap, i', hit⟩ :=
              guard_continues
                ⟨inp.run.ctx, gb.ty, snapshot, gb.rest, s.push (.scalar inp.ty i), oBody⟩
                gb.unsigned ranSeq going
            have isSnap := hit.atSnap
            have isCounter := hit.atCounter
            have hlt := hit.lt
            simp only [State.push, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq, Val.scalar.injEq] at isSnap isCounter
            obtain ⟨-, rfl⟩ := isCounter
            have hsnap :=
              (inv.2.2 snapshot k hb keeps).1 snapshot (.leaf (some k)) _ (by simp [onlyFieldFact])
                isSnap
            simp only [FieldOk, SizeOk, Val.size] at hsnap
            omega)
          (.inr ⟨by omega, by omega⟩) pre.initP pre.ran

/-- Preconditions for `loop_steps_sizedField`. This is proof-only evidence. -/
private structure SizedLoopPre (inp : SizedLoopInput) (p : RefInfos × FieldFacts) : Prop where
  /-- `p` is the `afterPair` environment for the loop body -/
  hp : p = afterPair (.unknown :: inp.run.env.info) (.leaf none :: inp.run.env.ff) inp.body
  /-- the upper bound atom evaluates to `inp.hiVal` -/
  hiIs : inp.hi.evalScalar inp.run.ctx.width inp.run.st.cells inp.ty = some inp.hiVal
  /-- the iteration count fits the static limit -/
  fits : inp.hiVal - inp.loVal ≤ inp.limit
  /-- the loop body respects its `sizedField` bound -/
  bodyLe :
    ∀ s o,
      FieldFactsHold (SizeOk inp.run.sizes) p.2 s.cells →
        RefInfoHold p.1 p.2 s.cells →
        inp.body.eval inp.run.ctx s = some o →
        o.state.steps ≤ s.steps + (inp.body.sizedField p.1 p.2).eval inp.run.sizes
  /-- iterating the loop body yields `inp.out` -/
  ran :
    Exp.iterate (fun i s => (inp.body.eval inp.run.ctx (s.push (.scalar inp.ty i))).map Outcome.pop)
        (inp.hiVal - inp.loVal) inp.loVal inp.run.st.tick =
      some inp.out

/-- A loop's steps stay within `loopBoundOf`. -/
private theorem loop_steps_sizedField (inp : SizedLoopInput) {p : RefInfos × FieldFacts}
    (pre : SizedLoopPre inp p) :
    inp.out.state.steps ≤
      inp.run.st.steps +
        (loopBoundOf
              (match inp.hi with
              | .var j => (inp.run.env.ff.getD j (.leaf none)).bound?
              | _ => none)
              (guardedBoundField inp.run.env.info inp.run.env.ff inp.body) inp.limit
              (inp.body.sizedField p.1 p.2)).eval
          inp.run.sizes := by
  have spec := afterPair_spec (.unknown :: inp.run.env.info) (.leaf none :: inp.run.env.ff) inp.body
  have hffSpec := spec.ffLe
  have hinfoSpec := spec.infoEq
  rw [← pre.hp] at hffSpec hinfoSpec
  have once i s o inv ranOnce := loop_step_once inp ⟨i, s, o⟩ ⟨pre.hp, pre.bodyLe, inv, ranOnce⟩
  have hffTail : FieldFactsLe p.2.tail inp.run.env.ff := by
    cases hp2 : p.2 with
    | nil => exact fun _ _ h => by cases h
    | cons _ _ =>
      exact fun i f' hf' => by simpa [hp2] using hffSpec (i + 1) f' (by simpa [hp2] using hf')
  have hriTail : RefInfosLe p.1.tail inp.run.env.info :=
    hinfoSpec.elim
      (fun h _ =>
        .inr
          (by
            rw [h]
            rfl))
      (fun h _ =>
        .inl
          (by
            rw [h]
            rfl))
  have initP : LoopInv inp p inp.run.st.tick :=
    ⟨inp.run.holds.mono hffTail,
      inp.run.rHolds.mono (env' := ⟨p.1.tail, p.2.tail⟩) (env := inp.run.env) ⟨hriTail, hffTail⟩,
      fun snapshot b hb _ =>
      ⟨inp.run.holds.mono (FieldFactsLe.of_onlyFieldFact hb),
        inp.run.rHolds.mono (env' := ⟨inp.run.env.info, onlyFieldFact snapshot b⟩) (env :=
          inp.run.env) ⟨fun _ => .inr rfl, FieldFactsLe.of_onlyFieldFact hb⟩⟩⟩
  refine
    loopBoundOf_le
      ⟨inp.run.sizes,
        match inp.hi with
        | .var j => (inp.run.env.ff.getD j (.leaf none)).bound?
        | _ => none,
        guardedBoundField inp.run.env.info inp.run.env.ff inp.body, inp.limit,
        inp.body.sizedField p.1 p.2, inp.run.st, inp.out, inp.loVal, inp.hiVal⟩
      ⟨fun n le =>
        Exp.iterate_steps_le (P := LoopInv inp p) (stop := inp.loVal + (inp.hiVal - inp.loVal))
          (inp.hiVal - inp.loVal) inp.loVal n inp.run.st.tick inp.out
          (fun i s o _ hi' inv ranOnce =>
            let ⟨le', keeps⟩ := once i s o inv ranOnce
            ⟨le', fun _ => ⟨keeps, hi'⟩⟩)
          (.inl le) initP pre.ran,
        (fun k known => by
          cases hhi : inp.hi with
          | var j =>
            rw [hhi] at known
            have hIs := pre.hiIs
            rw [hhi] at hIs
            exact
              FieldOk.of_bound?
                (inp.run.holds j _ _ (FieldFact.bound?_eq_some known) (Atom.evalScalar_var.mp hIs))
                rfl
          | lit _ _
          | unit =>
            rw [hhi] at known
            cases known),
        fun k guarded => loop_guarded_steps inp ⟨initP, once, guarded, pre.ran⟩, pre.fits⟩

/-- A `letIn` expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_letIn (run : SizedFieldRun) {node : LetArgs}
    {out : Outcome}
    (ihBound :
      ∀ o,
        node.bound.eval run.ctx run.st.tick = some o →
          o.state.steps ≤
            run.st.tick.steps + (node.bound.sizedField run.env.info run.env.ff).eval run.sizes)
    (ihBody :
      ∀ (info' : RefInfos) (ff' : FieldFacts) (s : State) (o : Outcome),
        FieldFactsHold (SizeOk run.sizes) ff' s.cells →
          RefInfoHold info' ff' s.cells →
          node.body.eval run.ctx s = some o →
          o.state.steps ≤ s.steps + (node.body.sizedField info' ff').eval run.sizes)
    (h : (Exp.letIn node.ty node.bound node.body).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.letIn node.ty node.bound node.body).sizedField run.env.info run.env.ff).eval
          run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · rename_i v st' ran
    have first := ihBound _ ran
    obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
    have ⟨hH, hR⟩ := holds_letInField run (body := node.body) (res := ⟨v, st'⟩) ran
    have second := ihBody _ _ (st'.push v) o hH hR ranBody
    simp only [Outcome.pop, State.pop, State.push, State.tick] at first second ⊢
    omega
  · have first := ihBound _ ‹_›
    cases h
    simp only [State.tick] at first ⊢
    omega

/-- An assignment expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_assign (run : SizedFieldRun) {node : AssignArgs}
    {out : Outcome}
    (ihRhs :
      ∀ o,
        node.rhs.eval run.ctx run.st.tick = some o →
          o.state.steps ≤
            run.st.tick.steps + (node.rhs.sizedField run.env.info run.env.ff).eval run.sizes)
    (h : (Exp.assign node.place node.rhs).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.assign node.place node.rhs).sizedField run.env.info run.env.ff).eval run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus]
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · rename_i v st' ran
    have first := ihRhs _ ran
    split at h <;> try contradiction
    obtain ⟨st'', written, rfl⟩ := Option.map_eq_some_iff.mp h
    have same := State.set_steps written
    simp [State.tick, Outcome.value] at first ⊢
    omega
  · have first := ihRhs _ ‹_›
    cases h
    simp [State.tick] at first ⊢
    omega

/-- A sequence expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_seq (run : SizedFieldRun) {first second : Exp}
    {out : Outcome}
    (ihFirst :
      ∀ o,
        first.eval run.ctx run.st.tick = some o →
          o.state.steps ≤
            run.st.tick.steps + (first.sizedField run.env.info run.env.ff).eval run.sizes)
    (ihSecond :
      ∀ (info' : RefInfos) (ff' : FieldFacts) (s : State) (o : Outcome),
        FieldFactsHold (SizeOk run.sizes) ff' s.cells →
          RefInfoHold info' ff' s.cells →
          second.eval run.ctx s = some o →
          o.state.steps ≤ s.steps + (second.sizedField info' ff').eval run.sizes)
    (h : (Exp.seq first second).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.seq first second).sizedField run.env.info run.env.ff).eval run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add]
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · rename_i v1 st1 hf
    have one := ihFirst _ hf
    have ⟨hff1, hri1⟩ :=
      afterPair_eval ⟨⟨SizeOk run.sizes, run.env⟩, run.st.tick, run.holds, run.rHolds⟩ sizeOk_set hf
    have two := ihSecond _ _ st1 out hff1 hri1 h
    simp [State.tick] at one two ⊢
    omega
  · have one := ihFirst _ ‹_›
    cases h
    simp [State.tick] at one ⊢
    omega

/-- A conditional expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_ite (run : SizedFieldRun) {node : IteArgs} {out : Outcome}
    (ih :
      ∀ e o,
        (e = node.thenBranch ∨ e = node.elseBranch) →
          e.eval run.ctx run.st.tick = some o →
          o.state.steps ≤ run.st.tick.steps + (e.sizedField run.env.info run.env.ff).eval run.sizes)
    (h : (Exp.ite node.cond node.thenBranch node.elseBranch).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.ite node.cond node.thenBranch node.elseBranch).sizedField run.env.info
              run.env.ff).eval
          run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus]
  have :=
    SizeLin.le_eval_join (node.thenBranch.sizedField run.env.info run.env.ff)
      (node.elseBranch.sizedField run.env.info run.env.ff) run.sizes
  simp only [Exp.eval] at h
  split at h <;> try contradiction
  · have ha := ih node.thenBranch out (.inl rfl) h
    simp [State.tick] at ha ⊢
    omega
  · have hb := ih node.elseBranch out (.inr rfl) h
    simp [State.tick] at hb ⊢
    omega

/-- A `matchEnum` expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_matchEnum (run : SizedFieldRun) {scrut : Place}
    {arms : ExpList} {out : Outcome}
    (ih :
      ∀ tag payload o,
        arms.evalArm run.ctx tag (run.st.tick.push payload) = some o →
          o.state.steps ≤
            (run.st.tick.push payload).steps +
              (arms.sizedField (.unknown :: run.env.info) (.leaf none :: run.env.ff)).eval
                run.sizes)
    (h : (Exp.matchEnum scrut arms).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.matchEnum scrut arms).sizedField run.env.info run.env.ff).eval run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus]
  simp only [Exp.eval] at h
  cases hres : scrut.resolve run.ctx.width run.st with
  | none => simp [hres] at h
  | some path =>
    simp only [hres] at h
    cases hget : run.st.get path with
    | none => simp [hget] at h
    | some v =>
      cases v with
      | enum tag payload =>
        simp only [hget] at h
        obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
        have ha := ih tag payload o ran
        simp [Outcome.pop, State.pop, State.push, State.tick] at ha ⊢
        omega
      | _ => simp [hget] at h

/-- A switch expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_switch (run : SizedFieldRun) {node : SwitchArgs}
    {out : Outcome}
    (ihArms :
      ∀ k o,
        node.arms.evalArm run.ctx k run.st.tick = some o →
          o.state.steps ≤
            run.st.tick.steps + (node.arms.sizedField run.env.info run.env.ff).eval run.sizes)
    (ihDflt :
      ∀ o,
        node.dflt.eval run.ctx run.st.tick = some o →
          o.state.steps ≤
            run.st.tick.steps + (node.dflt.sizedField run.env.info run.env.ff).eval run.sizes)
    (h : (Exp.switch node.scrut node.cases node.arms node.dflt).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.switch node.scrut node.cases node.arms node.dflt).sizedField run.env.info
              run.env.ff).eval
          run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_plus]
  have :=
    SizeLin.le_eval_join (node.arms.sizedField run.env.info run.env.ff)
      (node.dflt.sizedField run.env.info run.env.ff) run.sizes
  simp only [Exp.eval] at h
  (repeat' split at h) <;> try contradiction
  · have ha := ihArms _ out h
    simp [State.tick] at ha ⊢
    omega
  · have hd := ihDflt out h
    simp [State.tick] at hd ⊢
    omega

/-- A call expression advances steps by at most its `sizedField` bound. -/
private theorem Exp.eval_steps_sizedField_call (run : SizedFieldRun) {callee : Callee} {sig : Sig}
    {args : List Atom} {out : Outcome}
    (h : (Exp.call callee sig args).eval run.ctx run.st = some out) :
    out.state.steps ≤
      run.st.steps +
        ((Exp.call callee sig args).sizedField run.env.info run.env.ff).eval run.sizes := by
  simp only [Exp.sizedField, SizeLin.eval_ofNat]
  simp only [Exp.eval] at h
  repeat' split at h
  all_goals
    first
    | ( obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [Outcome.value])
    | ( cases h
        simp [Outcome.value])
    | cases h

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
mutual
/-- The steps of a run stay within `Exp.sizedField`. -/
private theorem Exp.eval_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        RefInfoHold info ff st.cells →
        e.eval ctx st = some out → out.state.steps ≤ st.steps + (e.sizedField info ff).eval sizes
  | .letIn ty bound body, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_letIn ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ (node :=
      ⟨ty, bound, body⟩)
      (fun o ran => Exp.eval_steps_sizedField ctx sizes bound info ff st.tick o holds rHolds ran)
      (fun info' ff' s o hH hR ran =>
        Exp.eval_steps_sizedField ctx sizes body info' ff' s o hH hR ran)
      h
  | .assign p rhs, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_assign ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ (node := ⟨p, rhs⟩)
      (fun o ran => Exp.eval_steps_sizedField ctx sizes rhs info ff st.tick o holds rHolds ran) h
  | .seq first second, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_seq ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩
      (fun o ran => Exp.eval_steps_sizedField ctx sizes first info ff st.tick o holds rHolds ran)
      (fun info' ff' s o hH hR ran =>
        Exp.eval_steps_sizedField ctx sizes second info' ff' s o hH hR ran)
      h
  | .ite cond a b, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_ite ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ (node := ⟨cond, a, b⟩)
      (fun _ o he ran => by
        rcases he with rfl | rfl
        · exact Exp.eval_steps_sizedField ctx sizes _ info ff st.tick o holds rHolds ran
        · exact Exp.eval_steps_sizedField ctx sizes _ info ff st.tick o holds rHolds ran)
      h
  | .matchEnum scrut arms, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_matchEnum ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩
      (fun tag payload o ran =>
        ExpList.evalArm_steps_sizedField ctx sizes arms (.unknown :: info) (.leaf none :: ff) tag
          (st.tick.push payload) o (holds.push_none _) rHolds.push_none ran)
      h
  | .switch scrut cases arms dflt, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_switch ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ (node :=
      ⟨scrut, cases, arms, dflt⟩)
      (fun k o ran =>
        ExpList.evalArm_steps_sizedField ctx sizes arms info ff k st.tick o holds rHolds ran)
      (fun o ran => Exp.eval_steps_sizedField ctx sizes dflt info ff st.tick o holds rHolds ran) h
  | .loop ty lo hi limit body, info, ff, st, out, holds, rHolds, h => by
    simp only [Exp.sizedField]
    simp only [Exp.eval] at h
    (repeat' split at h) <;> try contradiction
    rename_i loVal hiVal _ hiIs fits
    exact
      loop_steps_sizedField
        ⟨⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩, ty, hi, limit, body, out, loVal, hiVal⟩
        ⟨rfl, hiIs, fits, fun s o inv rInv ran =>
          Exp.eval_steps_sizedField ctx sizes body _ _ s o inv rInv ran, h⟩
  | .call _ _ _, info, ff, st, out, holds, rHolds, h =>
    Exp.eval_steps_sizedField_call ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ h
  | .atom _, info, ff, st, out, _, _, h | .bin .., info, ff, st, out, _, _, h | .checked .., info,
    ff, st, out, _, _, h | .un .., info, ff, st, out, _, _, h | .read _, info, ff, st, out, _, _,
    h | .borrow .., info, ff, st, out, _, _, h | .borrow2 .., info, ff, st, out, _, _, h |
    .slice .., info, ff, st, out, _, _, h | .len _, info, ff, st, out, _, _, h | .mk .., info, ff,
    st, out, _, _, h | .ctor .., info, ff, st, out, _, _, h | .brk, info, ff, st, out, _, _, h |
    .cont, info, ff, st, out, _, _, h | .ret _, info, ff, st, out, _, _, h => by
    simp only [Exp.sizedField, SizeLin.eval_ofNat]
    exact (Exp.eval_leaf (by trivial) h).2.2
/-- The steps of a run of an arm stay within the largest bound of the arms. -/
private theorem ExpList.evalArm_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (arms : ExpList) (info : RefInfos) (ff : FieldFacts) (k : Nat) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        RefInfoHold info ff st.cells →
        arms.evalArm ctx k st = some out →
        out.state.steps ≤ st.steps + (arms.sizedField info ff).eval sizes
  | .nil, _, _, _, _, _, _, _, h => by cases h
  | .cons arm rest, info, ff, 0, st, out, holds, rHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes
    have := Exp.eval_steps_sizedField ctx sizes arm info ff st out holds rHolds h
    simp only [ExpList.sizedField]
    omega
  | .cons arm rest, info, ff, k + 1, st, out, holds, rHolds, h => by
    have := SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes
    have := ExpList.evalArm_steps_sizedField ctx sizes rest info ff k st out holds rHolds h
    simp only [ExpList.sizedField]
    omega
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
    cases h
    exact ⟨rfl, fun _ _ _ hp => by cases hp⟩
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
        cases atP
        cases atV
        exact hp
      | succ k =>
        simp only [List.getElem?_cons_succ] at atP atV
        exact sizes k p' v' atP atV
    simp only [entryCells] at h
    split at h <;> try cases h
    · exact
        mk (v :: ·)
          (by
            simp only [Val.size]
            omega)
          h
    · exact
        mk (.agg _ :: ·)
          (by
            simp only [Val.size]
            omega)
          h
    · exact mk id (Nat.le_refl _) h

/-- A call's entry cells exist only for as many arguments as parameters. -/
public theorem entryCells_length :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en → tys.length = vals.length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: tys, _ :: vals, _, _, h => by
    simp only [entryCells] at h
    split at h <;> try contradiction
    all_goals obtain ⟨_, found, -⟩ := Option.map_eq_some_iff.mp h
    all_goals simp only [List.length_cons, entryCells_length tys vals _ _ found]

/-- The facts of `entryFacts` hold of a call's entry cells. -/
private theorem entryFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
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
  rw [List.getElem?_append_left
      (by
        simp [len]
        omega),
    List.getElem?_reverse
      (by
        simp [len]
        omega)] at found
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  simpa [SizeOk, SizeLin.eval_single, List.getD_eq_getElem?_getD, atV] using
    sizes _ w v
      (by
        rw [len] at found
        exact found)
      atV

/-- A by-reference parameter's entry cell points to a target cell root in `[next, next + targetLen)`
as either a reference or a slice. This is proof-only evidence. -/
private structure EntryRefTarget (next targetLen : Nat) (p : Val) (root : Nat) : Prop where
  /-- the target root is at least `next` -/
  geNext : next ≤ root
  /-- the target root lies below `next + targetLen` -/
  ltEnd : root < next + targetLen
  /-- the entry cell value is a reference or slice pointing at `root` -/
  shape : p = .ref ⟨root, []⟩ ∨ ∃ len, p = .slice ⟨root, []⟩ 0 len

private theorem entryCells_byRef :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        ∀ (k : Nat) (ty : Ty) (p : Val),
          tys[k]? = some ty →
            ty.isByRef = true →
            en.params[k]? = some p → ∃ root, EntryRefTarget next en.targets.length p root
  | [], [], _, _, _, _, _, _, hty, _, _ => by cases hty
  | [], _ :: _, _, _, h, _, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _, _ => by cases h
  | ty0 :: tys, v0 :: vals, next, en, h, k, ty, p, hty, hbr, hp => by
    simp only [entryCells] at h
    split at h <;> try contradiction
    all_goals
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        cases hty
        cases hp
        first
        | exact ⟨next, Nat.le_refl _, by simp, .inl rfl⟩
        | exact ⟨next, Nat.le_refl _, by simp, .inr ⟨_, rfl⟩⟩
        | (cases ty0 <;> simp_all [Ty.isByRef])
      | succ k =>
        first
        | exact entryCells_byRef tys vals next rest hrest k ty p hty hbr hp
        | ( obtain ⟨root, hit⟩ := entryCells_byRef tys vals (next + 1) rest hrest k ty p hty hbr hp
            have hlo := hit.geNext
            have hhi := hit.ltEnd
            exact
              ⟨root, by omega, by
                simp
                omega, hit.shape⟩)

private theorem entryRefInfos_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    RefInfoHold (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
      (en.params.reverse ++ en.targets.reverse) := by
  have hlen := (entryCells_params tys vals 0 en entry).1
  have htlen := entryCells_length tys vals 0 en entry
  intro j v hv
  simp only [entryRefInfos, List.getD_eq_getElem?_getD]
  cases hjt : (tys.reverse.map fun ty => if ty.isByRef then RefInfo.safeRef else .unknown)[j]? with
  | none => trivial
  | some r =>
    obtain ⟨jlt, hjty⟩ := List.getElem?_eq_some_iff.mp hjt
    simp only [List.length_map, List.length_reverse] at jlt
    simp only [List.getElem_map, List.getElem_reverse] at hjty
    split at hjty
    · rename_i hbr
      subst hjty
      rw [List.getElem?_append_left
          (by
            simp [hlen]
            omega),
        List.getElem?_reverse
          (by
            simp [hlen]
            omega)] at hv
      simp only [hlen, ← htlen] at hv
      obtain ⟨root, hit⟩ :=
        entryCells_byRef tys vals 0 en entry (tys.length - 1 - j) _ v
          (List.getElem?_eq_getElem (by omega)) hbr hv
      have hhi := hit.ltEnd
      have hnoneF :
        ((entryFacts vals.length).map
              FieldFact.leaf)[(en.params.reverse ++ en.targets.reverse).length - 1 - root]? =
          none :=
        List.getElem?_eq_none
          (by
            simp [entryFacts, hlen]
            omega)
      have hnoneR :
        (entryRefInfos tys)[(en.params.reverse ++ en.targets.reverse).length - 1 - root]? = none :=
        List.getElem?_eq_none
          (by
            simp [entryRefInfos, hlen, htlen]
            omega)
      have hs (anyVal : Bool) :
        SafePath anyVal (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
          (en.params.reverse ++ en.targets.reverse).length ⟨root, []⟩ :=
        ⟨by
          simp
          omega, by
          dsimp
          rw [List.getD_eq_getElem?_getD, hnoneF]
          rfl, fun _ _ => by
          dsimp
          rw [List.getD_eq_getElem?_getD, hnoneR]
          rfl, by
          dsimp
          rw [List.getD_eq_getElem?_getD, hnoneR]
          decide⟩
      rcases hit.shape with rfl | ⟨len, rfl⟩
      · exact .inl ⟨⟨root, []⟩, rfl, hs true⟩
      · exact .inr ⟨⟨root, []⟩, 0, len, rfl, hs false⟩
    · subst hjty
      trivial

/-- A function call's context, function, arguments, entry cells, world, and body outcome. This is
data. -/
public structure FnEntryRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- function being evaluated -/
  fn : Fn
  /-- argument values passed at entry -/
  vals : List Val
  /-- entry cells allocated for the parameters and targets -/
  entry : EntryCells
  /-- world state at entry -/
  world : World
  /-- outcome produced by evaluating the body -/
  out : Outcome

/-- The steps of a function's body stay within `Fn.sized` at the sizes of its arguments, from
its entry cells, by `Exp.eval_steps_sizedField` from `entryFacts` and `entryRefInfos`. -/
public theorem Fn.steps_le_sized (run : FnEntryRun)
    (entry : entryCells run.fn.sig.params run.vals 0 = some run.entry)
    (ran :
      run.fn.body.eval run.ctx
          { cells := run.entry.params.reverse ++ run.entry.targets.reverse, world := run.world,
            steps := 0 } =
        some run.out) :
    run.out.state.steps ≤ run.fn.sized.eval (run.vals.map Val.size) := by
  have hlen := entryCells_length run.fn.sig.params run.vals 0 run.entry entry
  simpa [Fn.sized, hlen] using
    Exp.eval_steps_sizedField run.ctx (run.vals.map Val.size) run.fn.body
      (entryRefInfos run.fn.sig.params) ((entryFacts run.vals.length).map FieldFact.leaf) _ run.out
      (entryFacts_hold entry).toField (by simpa [hlen] using entryRefInfos_hold entry) ran

end Millipede.Core
