module

public import Millipede.Core.CostSized
import Millipede.Core.SemProofs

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

private theorem safeArgs_of_callKeeps {width : Width} {info : RefInfos} {ff : FieldFacts}
    {cells : List Val} (rHolds : RefInfoHold info ff cells) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      callKeeps info tys args = true →
        args.mapM (Atom.eval width cells) = some vals →
        vals.length = tys.length →
        ∀ ty v,
          (ty, v) ∈ tys.zip vals → ty.isExclusive = true → RefInfoOk info ff cells.length .safeRef v
  | [], _, _, _, _, _, _, _, hmem, _ | _, _, [], _, _, _, _, _, hmem, _ => by simp at hmem
  | _ :: _, [], _ :: _, _, hmap, _, _, _, _, _ => by simp at hmap
  | ty0 :: tys, a :: as, v0 :: vs, ck, hmap, hlen, ty, v, hmem, hexcl => by
    simp only [callKeeps, Bool.and_eq_true] at ck
    obtain ⟨hv0, hvs⟩ := mapM_option_cons_inv.mp hmap
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · have hck := ck.1
      simp only [hexcl, Bool.not_true, Bool.false_or] at hck
      cases a with
      | var j =>
        simp only [beq_iff_eq] at hck
        have hr := rHolds j v hv0
        rw [hck] at hr
        exact hr
      | lit _ _
      | unit => cases hck
    · exact safeArgs_of_callKeeps rHolds ck.2 hvs (Nat.succ.inj hlen) ty v hrest hexcl

/-- Writing back the finals of a call whose exclusive arguments satisfy `RefInfoOk .safeRef`
preserves `FieldFactsHold`, `cells.length`, `RefInfoHold`, and `.safeRef` cells. -/
private theorem State.writeBack_safe {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {info : RefInfos} {ff : FieldFacts} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      (∀ ty v,
          (ty, v) ∈ tys.zip vals →
            ty.isExclusive = true → RefInfoOk info ff st.cells.length .safeRef v) →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        st.writeBack tys vals finals = some st' → StatePreserved ok info ff st st' := by
  intro tys vals finals st st' hsa holds rHolds hw
  refine
    State.writeBack_fold_inv (P := fun s => StatePreserved ok info ff st s) (ArgOk := fun ty v s =>
      ty.isExclusive = true → RefInfoOk info ff s.cells.length .safeRef v) ?_ (.refl holds rHolds)
      hsa hw
  intro s s' ty v final hexcl pres harg hwa
  have p1 : StatePreserved ok info ff s s' := by
    unfold State.writeArg at hwa
    rcases harg hexcl with ⟨path, rfl, hp⟩ | ⟨array, start, len, rfl, ha⟩
    · exact
        FieldFactsHold.set (fe := ⟨ok, ⟨info, ff⟩⟩) okSet
          ⟨pres.facts, pres.refs, hwa, .inl ⟨true, hp, by simp⟩⟩
    · cases final <;> simp only [reduceCtorEq] at hwa
      (repeat' split at hwa) <;> try contradiction
      exact
        FieldFactsHold.set (fe := ⟨ok, ⟨info, ff⟩⟩) okSet
          ⟨pres.facts, pres.refs, hwa, .inl ⟨false, ha, fun _ => ⟨_, rfl⟩⟩⟩
  exact ⟨pres.trans p1, fun _ _ h hEx => by simpa [p1.len] using h hEx⟩

/-- Popping a temporary cell after a sub-term that preserves the extended tracking environment
preserves the outer tracking environment. -/
private theorem StatePreserved.popWith {ok : SizeLin → Val → Prop} {info : RefInfos}
    {ff : FieldFacts} :
    ∀ {r₀ : RefInfo} {st : State} {o : Outcome} {v : Val},
      StatePreserved ok (r₀ :: info) (.leaf none :: ff) (st.push v) o.state →
        RefInfoHold info ff st.cells → StatePreserved ok info ff st o.pop.state :=
  fun pres rHolds => StatePreserved.pop (fe := ⟨ok, ⟨info, ff⟩⟩) (ev := ⟨_, _⟩) rHolds pres

/-- Loop iteration preserves `StatePreserved` across a `keepsField` loop body. -/
private theorem eval_keepsField_loop {ctx : Ctx} {ok : SizeLin → Val → Prop} {info : RefInfos}
    {ff : FieldFacts} :
    ∀ {ty : Scalar} {body : Exp} {count counter : Nat} {st : State} {out : Outcome},
      body.keepsField (.unknown :: info) (.leaf none :: ff) = true →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        (∀ {s o},
          body.eval ctx s = some o →
            body.keepsField (.unknown :: info) (.leaf none :: ff) = true →
            FieldFactsHold ok (.leaf none :: ff) s.cells →
            RefInfoHold (.unknown :: info) (.leaf none :: ff) s.cells →
            StatePreserved ok (.unknown :: info) (.leaf none :: ff) s o.state) →
        Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) count
            counter st.tick =
          some out →
        StatePreserved ok info ff st out.state := by
  intro ty body count counter st out keeps holds rHolds ih hIter
  refine
    (Exp.iterate_inv (IterateSpec.ofState (P := fun s => StatePreserved ok info ff st.tick s) ?_)
        (st := st.tick) (.refl holds rHolds) hIter).tick
  intro i s o inv ranIter
  obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranIter
  exact inv.trans ((ih ranBody keeps (inv.facts.push_none _) inv.refs.push_none).popWith inv.refs)

/-- Assigning to a `placeKeepsField` place after preserving the tracking environment leaves
`StatePreserved` intact. -/
private theorem eval_keepsField_assign {ctx : Ctx} {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) {info : RefInfos} {ff : FieldFacts} :
    ∀ {place : Place} {st st1 st2 : State} {v : Val} {path : Path},
      placeKeepsField info ff place = true →
        StatePreserved ok info ff st st1 →
        place.resolve ctx.width st1 = some path →
        st1.set path v = some st2 → StatePreserved ok info ff st st2 := by
  intro place st st1 st2 v path hpk p1 hRes hSet
  exact
    p1.trans
      (FieldFactsHold.set (fe := ⟨ok, ⟨info, ff⟩⟩) okSet
        ⟨p1.facts, p1.refs, hSet,
          placeKeepsField_resolve ⟨ctx.width, st1, ⟨info, ff⟩, p1.refs⟩ hpk hRes v⟩)

/-- A term that keeps the field facts keeps them: the cells it leaves satisfy `ff`, keep their
length, satisfy `info`, and leave every `.safeRef` cell unchanged. -/
private theorem Exp.eval_keepsField_facts (ctx : Ctx) {ok : SizeLin → Val → Prop}
    (okSet : PartsKeep ok) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      e.keepsField info ff = true →
        FieldFactsHold ok ff st.cells →
        RefInfoHold info ff st.cells →
        e.eval ctx st = some out → StatePreserved ok info ff st out.state := by
  intro e info ff st out keeps holds rHolds ran
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ info ff,
        e.keepsField info ff = true →
          FieldFactsHold ok ff st.cells →
          RefInfoHold info ff st.cells → StatePreserved ok info ff st out.state)
      { leaf := fun hLeaf h info ff _ holds rHolds => by
          have heq := (Exp.eval_leaf hLeaf h).1
          exact ⟨by rwa [heq], by rw [heq], by rwa [heq], fun _ _ => by rw [heq]⟩
        call := fun hv hp _ hw info ff keeps holds rHolds =>
          let p :=
            State.writeBack_safe okSet
              (safeArgs_of_callKeeps rHolds keeps hv (State.passArgs_length hp).1) holds rHolds hw
          ⟨p.facts, p.len, p.refs, p.safeEq⟩
        letIn := by
          intro ty bound body st v st1 o ihB ihBody hB hBody info ff keeps holds rHolds
          have hk := Bool.and_eq_true _ _ |>.mp keeps
          have p1 := (ihB hB info ff hk.1 holds rHolds).tick
          have hR0 :=
            letRefInfo_holds ⟨ctx, ⟨info, ff⟩, st.tick, rHolds⟩ (res := ⟨v, st1⟩) p1.len hB
          have p2 :=
            ihBody hBody _ _ hk.2 (p1.facts.push_none v)
              (RefInfoHold.push (env := ⟨info, ff⟩) ⟨_, .leaf none⟩ p1.refs hR0)
          exact p1.trans (p2.popWith p1.refs)
        letInEarly := fun ihB hB _ info ff keeps holds rHolds =>
          (ihB hB info ff (Bool.and_eq_true _ _ |>.mp keeps).1 holds rHolds).tick
        assign := fun ihR hR hRes hSet info ff keeps holds rHolds =>
          have hk := Bool.and_eq_true _ _ |>.mp keeps
          eval_keepsField_assign okSet hk.1 (ihR hR info ff hk.2 holds rHolds).tick hRes hSet
        assignEarly := fun ihR hR _ info ff keeps holds rHolds =>
          (ihR hR info ff (Bool.and_eq_true _ _ |>.mp keeps).2 holds rHolds).tick
        seq := fun ih1 ih2 h1 h2 info ff keeps holds rHolds =>
          have hk := Bool.and_eq_true _ _ |>.mp keeps
          have p1 := (ih1 h1 info ff hk.1 holds rHolds).tick
          p1.trans (ih2 h2 info ff hk.2 p1.facts p1.refs)
        seqEarly := fun ih1 h1 _ info ff keeps holds rHolds =>
          (ih1 h1 info ff (Bool.and_eq_true _ _ |>.mp keeps).1 holds rHolds).tick
        iteTrue := fun ih _ hA info ff keeps holds rHolds =>
          (ih hA info ff (Bool.and_eq_true _ _ |>.mp keeps).1 holds rHolds).tick
        iteFalse := fun ih _ hB info ff keeps holds rHolds =>
          (ih hB info ff (Bool.and_eq_true _ _ |>.mp keeps).2 holds rHolds).tick
        matchEnum := fun ih _ _ hat hArm info ff keeps holds rHolds => by
          have hk := ExpList.all_of_armAt (fs := ExpList.keepsField _ _) (fun _ _ => rfl) hat keeps
          exact ((ih hArm _ _ hk (holds.push_none _) rHolds.push_none).popWith rHolds).tick
        switchCase := fun ih _ _ hat hArm info ff keeps holds rHolds =>
          have hk :=
            ExpList.all_of_armAt (fs := ExpList.keepsField info ff) (fun _ _ => rfl) hat
              (Bool.and_eq_true _ _ |>.mp keeps).1
          (ih hArm info ff hk holds rHolds).tick
        switchDefault := fun ih _ _ hD info ff keeps holds rHolds =>
          (ih hD info ff (Bool.and_eq_true _ _ |>.mp keeps).2 holds rHolds).tick
        loop := fun ih _ _ _ hIter info ff keeps holds rHolds =>
          eval_keepsField_loop keeps holds rHolds (fun ran hk hH hR => ih ran _ _ hk hH hR) hIter }
      e st out ran info ff keeps holds rHolds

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

/-- Loop-invariant state maintained by `Exp.iterate_steps_le`. This is proof-only evidence. -/
private structure IterStepInv (P : State → Prop) (per stop counter count budget rem c : Nat)
    (s : State) : Prop where
  /-- current counter is at least the initial counter -/
  geStart : counter ≤ c
  /-- remaining iterations stay within the initial range -/
  inRange : c + rem ≤ counter + count
  /-- the user loop invariant holds of `s` -/
  holds : P s
  /-- a remaining step budget `k` covers either `rem` iterations or reaching `stop + 1` -/
  budget : ∃ k, (rem ≤ k ∨ (stop + 1 ≤ c + k ∧ 0 < k)) ∧ s.steps + k * per ≤ budget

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
        P st →
        Exp.iterate body count counter st = some out → out.state.steps ≤ st.steps + n * per := by
  intro count counter n st out step enough holds ran
  have stepBound {rem c s o}
    (hi : IterStepInv P per stop counter count (st.steps + n * per) (rem + 1) c s)
    (hb : body c s = some o) : o.state.steps ≤ st.steps + n * per := by
    obtain ⟨k, hk, hsteps⟩ := hi.budget
    have hge := hi.geStart
    have hlt := hi.inRange
    have hpos : 0 < k := by omega
    have hle := (step c s o hge (by omega) hi.holds hb).1
    have hmul : per ≤ k * per := Nat.le_mul_of_pos_left per hpos
    omega
  refine
    Exp.iterate_inv (inv := IterStepInv P per stop counter count (st.steps + n * per)) (post :=
      fun o => o.state.steps ≤ st.steps + n * per)
      { done := fun hi => by
          obtain ⟨k, _, hsteps⟩ := hi.budget
          dsimp only
          omega
        cont := fun {rem c s o} hi hb hgo => by
          obtain ⟨k, hk, hsteps⟩ := hi.budget
          have hge := hi.geStart
          have hlt := hi.inRange
          obtain ⟨hle, hgoing⟩ := step c s o hge (by omega) hi.holds hb
          obtain ⟨hP', hltStop⟩ := hgoing hgo
          have hpos : 0 < k := by omega
          have hkmul : (k - 1) * per + per = k * per := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
          exact ⟨by omega, by omega, hP', k - 1, by omega, by omega⟩
        brk := fun hi hb => (stepBound hi hb :)
        ret := fun hi hb => (stepBound hi hb :) }
      ⟨Nat.le_refl _, by omega, holds, n, enough, Nat.le_refl _⟩ ran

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

/-- A scalar atom, its expected scalar type, and the numeric value read from it. This is data. -/
private structure ScalarAtomEval where
  /-- atom being evaluated -/
  atom : Atom
  /-- scalar type expected -/
  ty : Scalar
  /-- numeric value read from the atom -/
  num : Nat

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
    simp only [fieldFactOf, FieldOk, SizeOk, Val.size, SizeLin.eval_ofNat, mapM_option_length hmap,
      Nat.le_refl]
  | struct _ _ =>
    obtain ⟨vs, hmap, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    simp only [fieldFactOf, FieldOk]
    intro k hk w hw
    simp only [List.length_map] at hk
    obtain ⟨a, ha, hwa⟩ := mapM_option_getElem? hmap hw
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

/-- Pushing a normally evaluated `bound` value that satisfies `fieldFactOf` preserves both
`FieldFactsHold` and `RefInfoHold` for the body of a `letIn` expression. -/
private theorem holds_letInField_of (run : SizedFieldRun) {bound body : Exp} {res : NormalResult}
    (ran : bound.eval run.ctx run.st.tick = some ⟨.normal res.val, res.after⟩)
    (hbf : FieldOk (SizeOk run.sizes) (fieldFactOf run.env.info run.env.ff bound) res.val) :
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
        (keepBoundFact_sound hbf),
      RefInfoHold.push (env :=
        ⟨(afterPair run.env.info run.env.ff bound).1, (afterPair run.env.info run.env.ff bound).2⟩)
        ⟨letRefInfo run.env.info run.env.ff bound, letFieldFact run.env.info run.env.ff bound body⟩
        hri1 (letRefInfo_afterPair run ran)⟩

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
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · rename_i v₁ st1 hb
      obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran
      cases o2 with
      | mk sig2 st2 =>
        simp only [Outcome.pop, Outcome.mk.injEq] at popEq
        cases popEq.1
        have hbf := fieldFactOf_sound { run with st := run.st.tick } (res := ⟨v₁, st1⟩) hb
        have ⟨hff', hri'⟩ := holds_letInField_of run (body := body) (res := ⟨v₁, st1⟩) hb hbf
        exact
          fieldFactOf_sound ⟨run.ctx, run.sizes, ⟨_, _⟩, st1.push v₁, hff', hri'⟩ (res := ⟨v, st2⟩)
            ranBody
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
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
        (res.after.push res.val).cells :=
  holds_letInField_of run ran (fieldFactOf_sound { run with st := run.st.tick } ran)

/-- Embedding flat `Facts` into `FieldFacts` preserves `atomFact`. -/
private theorem atomFieldFact_map_leaf (facts : Facts) :
    ∀ a : Atom, atomFieldFact (facts.map FieldFact.leaf) a = .leaf (atomFact facts a)
  | .var j => by
    simp only [atomFieldFact, atomFact, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases facts[j]? <;> rfl
  | .lit _ _ => rfl
  | .unit => rfl

/-- Every place lookup in a leaf-embedded `FieldFacts` produces a leaf `FieldFact`. -/
private theorem placeFieldFact_map_leaf_isLeaf (facts : Facts) :
    ∀ p : Place, (placeFieldFact (facts.map FieldFact.leaf) p).isLeaf = true
  | .var i => by
    simp only [placeFieldFact, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases facts[i]? <;> rfl
  | .field base _ => by
    have ih := placeFieldFact_map_leaf_isLeaf facts base
    cases hb : placeFieldFact (facts.map FieldFact.leaf) base with
    | leaf _ => simp [placeFieldFact, hb, FieldFact.proj, FieldFact.isLeaf]
    | fields _ =>
      rw [hb] at ih
      cases ih
  | .index _ _ | .deref _ => rfl

/-- Embedding flat `Facts` into `FieldFacts` preserves `placeFact` at the root bound. -/
private theorem placeFieldFact_map_leaf (facts : Facts) :
    ∀ p : Place, (placeFieldFact (facts.map FieldFact.leaf) p).bound? = placeFact facts p
  | .var j => by
    simp only [placeFieldFact, placeFact, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases facts[j]? <;> rfl
  | .field base k => by
    have hleaf := placeFieldFact_map_leaf_isLeaf facts base
    cases hb : placeFieldFact (facts.map FieldFact.leaf) base with
    | leaf _ => simp [placeFieldFact, hb, FieldFact.proj, FieldFact.bound?, placeFact]
    | fields _ =>
      rw [hb] at hleaf
      cases hleaf
  | .index _ _ | .deref _ => rfl

/-- An atom's value is no larger than what `atomFact` says of it. -/
public theorem atomFact_sound (sc : SizedCells) {a : Atom} {v : Val} {b : SizeLin}
    (known : atomFact sc.facts a = some b) (found : a.eval sc.width sc.cells = some v) :
    v.size ≤ b.eval sc.sizes := by
  have hok :=
    atomFieldFact_sound
      ⟨sc.width, sc.sizes, sc.facts.map FieldFact.leaf, sc.cells, sc.holds.toField⟩ found
  rw [atomFieldFact_map_leaf, known] at hok
  simpa [FieldOk, SizeOk] using hok

/-- Leaf terms with a `factOf` bound evaluate to values within that bound, via the leaf embedding
into `fieldFactOf_sound`. -/
private theorem factOf_sound_leaf (run : SizedRun) :
    ∀ {bound : Exp} {res : NormalResult} {k : SizeLin},
      (match bound with
        | .atom _ | .len (.var _) | .slice .. | .mk (.arr _ _) _ => True
        | _ => False) →
        factOf run.facts bound = some k →
        bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩ →
        res.val.size ≤ k.eval run.sizes := by
  intro bound res k isLeaf known ran
  let runF : SizedFieldRun :=
    ⟨run.ctx, run.sizes, ⟨[], run.facts.map FieldFact.leaf⟩, run.state, run.holds.toField,
      fun _ _ _ => trivial⟩
  have hok := fieldFactOf_sound runF ran
  cases bound with
  | atom _ =>
    simp only [fieldFactOf, runF, atomFieldFact_map_leaf] at hok
    exact FieldOk.of_bound? hok known
  | len p =>
    cases p with
    | var _ =>
      simp only [fieldFactOf, runF, placeFieldFact_map_leaf] at hok
      exact FieldOk.of_bound? hok known
    | _ => exact False.elim isLeaf
  | slice _ p _
    hi =>
    simp only [fieldFactOf, runF, atomFieldFact_map_leaf, placeFieldFact_map_leaf] at hok
    exact FieldOk.of_bound? hok known
  | mk ty _ =>
    cases ty with
    | arr _ _ =>
      cases known
      exact FieldOk.of_bound? hok rfl
    | _ => exact False.elim isLeaf
  | _ => exact False.elim isLeaf

/-- Any fact kept by `letFact` comes from `factOf`. -/
private theorem letFact_eq_some {facts : Facts} {bound body : Exp} {k : SizeLin}
    (h : letFact facts bound body = some k) : factOf facts bound = some k := by
  unfold letFact at h
  split at h <;>
    first
    | exact h
    | cases h

/-- The value a variable is bound to is no larger than what `factOf` says of it, proved via the
leaf embedding into `fieldFactOf_sound`. -/
public theorem factOf_sound (run : SizedRun) {bound : Exp} {res : NormalResult} {k : SizeLin}
    (known : factOf run.facts bound = some k)
    (ran : bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩) :
    res.val.size ≤ k.eval run.sizes := by
  match bound with
  | .atom _ | .len (.var _) | .slice .. | .mk (.arr _ _) _ =>
    exact factOf_sound_leaf run trivial known ran
  | .letIn _ b body =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · rename_i v₁ st1 hb
      obtain ⟨o2, ranBody, popEq⟩ := Option.map_eq_some_iff.mp ran
      cases o2 with
      | mk sig2 st2 =>
        simp only [Outcome.pop, Outcome.mk.injEq] at popEq
        cases popEq.1
        have hAfter :=
          FactsHold.after_eval
            ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩ hb
        have hPush :=
          hAfter.push (cell := ⟨letFact run.facts b body, v₁⟩) fun _ hbFact =>
            factOf_sound { run with state := run.state.tick } (res := ⟨v₁, st1⟩)
              (letFact_eq_some hbFact) hb
        exact
          factOf_sound ⟨run.ctx, run.sizes, _, st1.push v₁, hPush⟩ (res := ⟨res.val, st2⟩) known
            ranBody
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | .seq first second =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · have hAfter :=
        FactsHold.after_eval
          ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩ ‹_›
      exact factOf_sound ⟨run.ctx, run.sizes, _, _, hAfter⟩ known ran
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | .ite _ th el =>
    simp only [factOf] at known
    cases hth : factOf run.facts th <;> cases hel : factOf run.facts el <;>
      simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
    subst known
    rename_i a b
    have joinLe := SizeLin.le_eval_join a b run.sizes
    simp only [Exp.eval] at ran
    split at ran <;> try cases ran
    · have hbr := factOf_sound { run with state := run.state.tick } hth ran
      dsimp only at hbr
      omega
    · have hbr := factOf_sound { run with state := run.state.tick } hel ran
      dsimp only at hbr
      omega
  | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .len (.field ..) |
    .len (.index ..) | .len (.deref _) | .mk .unit _ | .mk (.scalar _) _ | .mk (.struct ..) _ |
    .mk (.enum ..) _ | .mk (.ref ..) _ | .mk (.slice ..) _ | .ctor .. | .call .. | .assign .. |
    .matchEnum .. | .switch .. | .loop .. | .brk | .cont | .ret _ => simp [factOf] at known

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

/-- Any indexed arm's `sizedField` bound is bounded by the arm list's joined `sizedField`
bound. -/
private theorem ExpList.sizedField_le_of_armAt {info : RefInfos} {ff : FieldFacts}
    {sizes : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      arms.armAt k = some arm →
        (arm.sizedField info ff).eval sizes ≤ (arms.sizedField info ff).eval sizes
  | .nil, _, _, hat => by cases hat
  | .cons arm rest, 0, _, hat => by
    cases hat
    exact (SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes).1
  | .cons arm rest, k + 1, _, hat =>
    Nat.le_trans (ExpList.sizedField_le_of_armAt (arms := rest) hat)
      (SizeLin.le_eval_join (arm.sizedField info ff) (rest.sizedField info ff) sizes).2

/-- Two sequential step bounds compose under `SizeLin.plus 1 (.add a b)`. -/
private theorem steps_add_le {sizes : List Nat} {a b : SizeLin} {s0 s1 s2 : Nat}
    (h1 : s1 ≤ s0 + 1 + a.eval sizes) (h2 : s2 ≤ s1 + b.eval sizes) :
    s2 ≤ s0 + (SizeLin.plus 1 (.add a b)).eval sizes := by
  simp only [SizeLin.eval_plus, SizeLin.eval_add]
  omega

/-- A single ticked step bound stays within `SizeLin.plus 1 (.add a b)` on early exit. -/
private theorem steps_add_early {sizes : List Nat} {a b : SizeLin} {s0 s1 : Nat}
    (h1 : s1 ≤ s0 + 1 + a.eval sizes) : s1 ≤ s0 + (SizeLin.plus 1 (.add a b)).eval sizes := by
  simp only [SizeLin.eval_plus, SizeLin.eval_add]
  omega

/-- A ticked branch step bound stays within `SizeLin.plus 1 (.join a b)` for either branch. -/
private theorem steps_join_le {sizes : List Nat} {a b : SizeLin} {s0 s1 : Nat} (left : Bool)
    (h : s1 ≤ s0 + 1 + (if left then a else b).eval sizes) :
    s1 ≤ s0 + (SizeLin.plus 1 (.join a b)).eval sizes := by
  have hJoin := SizeLin.le_eval_join a b sizes
  simp only [SizeLin.eval_plus]
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega

/-- A ticked sub-expression step bound stays within `SizeLin.plus 1 a`. -/
private theorem steps_plus_le {sizes : List Nat} {a : SizeLin} {s0 s1 : Nat}
    (h : s1 ≤ s0 + 1 + a.eval sizes) : s1 ≤ s0 + (SizeLin.plus 1 a).eval sizes := by
  simp only [SizeLin.eval_plus]
  omega

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value in
/-- The steps of a run stay within `Exp.sizedField`. -/
private theorem Exp.eval_steps_sizedField (ctx : Ctx) (sizes : List Nat) :
    ∀ (e : Exp) (info : RefInfos) (ff : FieldFacts) (st : State) (out : Outcome),
      FieldFactsHold (SizeOk sizes) ff st.cells →
        RefInfoHold info ff st.cells →
        e.eval ctx st = some out →
        out.state.steps ≤ st.steps + (e.sizedField info ff).eval sizes := by
  intro e info ff st out holds rHolds ran
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ info ff,
        FieldFactsHold (SizeOk sizes) ff st.cells →
          RefInfoHold info ff st.cells →
          out.state.steps ≤ st.steps + (e.sizedField info ff).eval sizes)
      { leaf := by
          intro e st out hLeaf h info ff holds rHolds
          have hStep := (Exp.eval_leaf hLeaf h).2.2
          cases e <;>
            first
            | exact False.elim hLeaf
            | simpa [Exp.sizedField] using hStep
        call := by
          intro callee sig args st vals passed r st' hv hp hc hw info ff holds rHolds
          simp [Exp.sizedField, SizeLin.eval_ofNat, Outcome.value]
        letIn := by
          intro ty bound body st v st1 o ihB ihBody hB hBody info ff holds rHolds
          have ⟨hH, hR⟩ :=
            holds_letInField ⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩ (body := body) (res :=
              ⟨v, st1⟩) hB
          exact steps_add_le (ihB hB info ff holds rHolds) (ihBody hBody _ _ hH hR)
        letInEarly := fun ihB hB _ info ff holds rHolds =>
          steps_add_early (ihB hB info ff holds rHolds)
        assign := fun ihR hR _ hSet info ff holds rHolds => by
          simpa [Exp.sizedField, Outcome.value, State.set_steps hSet] using
            steps_plus_le (ihR hR info ff holds rHolds)
        assignEarly := fun ihR hR _ info ff holds rHolds =>
          steps_plus_le (ihR hR info ff holds rHolds)
        seq := by
          intro first second st v st1 out ih1 ih2 h1 h2 info ff holds rHolds
          have ⟨hff1, hri1⟩ :=
            afterPair_eval ⟨⟨SizeOk sizes, ⟨info, ff⟩⟩, st.tick, holds, rHolds⟩ sizeOk_set h1
          exact steps_add_le (ih1 h1 info ff holds rHolds) (ih2 h2 _ _ hff1 hri1)
        seqEarly := fun ih1 h1 _ info ff holds rHolds =>
          steps_add_early (ih1 h1 info ff holds rHolds)
        iteTrue := fun ih _ hA info ff holds rHolds =>
          steps_join_le true (ih hA info ff holds rHolds)
        iteFalse := fun ih _ hB info ff holds rHolds =>
          steps_join_le false (ih hB info ff holds rHolds)
        matchEnum := fun ih _ _ hat hArm info ff holds rHolds =>
          steps_plus_le
            (Nat.le_trans (ih hArm _ _ (holds.push_none _) rHolds.push_none)
              (Nat.add_le_add_left (ExpList.sizedField_le_of_armAt hat) _))
        switchCase := fun ih _ _ hat hArm info ff holds rHolds =>
          steps_join_le true
            (Nat.le_trans (ih hArm info ff holds rHolds)
              (Nat.add_le_add_left (ExpList.sizedField_le_of_armAt hat) _))
        switchDefault := fun ih _ _ hD info ff holds rHolds =>
          steps_join_le false (ih hD info ff holds rHolds)
        loop := by
          intro ty lo hi limit body st loVal hiVal out ih hLo hHi hFits hIter info ff holds rHolds
          exact
            loop_steps_sizedField
              ⟨⟨ctx, sizes, ⟨info, ff⟩, st, holds, rHolds⟩, ty, hi, limit, body, out, loVal, hiVal⟩
              ⟨rfl, hHi, hFits, fun s o inv rInv ran => ih ran _ _ inv rInv, hIter⟩ }
      e st out ran info ff holds rHolds

/-! ## A function's body from its entry cells -/

/-- A call's entry cells exist only for as many arguments as parameters. -/
public theorem entryCells_length :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en → tys.length = vals.length :=
  fun _tys _vals _next _en h => (entryCells_spec h).valsLen.symm

/-- The cell of each parameter at a call's entry is no larger than its argument: a slice
parameter's cell is a slice of the whole array passed, and any other parameter's cell is a
reference or the argument itself. -/
public theorem entryCells_params :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        en.params.length = vals.length ∧
          ∀ (k : Nat) (p v : Val),
            en.params[k]? = some p → vals[k]? = some v → p.size ≤ v.size := by
  intro tys vals next en h
  have spec := entryCells_spec h
  refine ⟨spec.paramsLen.trans spec.valsLen.symm, fun k p v hp hv => ?_⟩
  have hlt : k < tys.length := by
    have hltV := (List.getElem?_eq_some_iff.mp hv).1
    have hlen := spec.valsLen
    omega
  have hty : tys[k]? = some tys[k] := List.getElem?_eq_getElem hlt
  cases hty0 : tys[k] with
  | ref e t =>
    rw [hty0] at hty
    obtain ⟨_, rfl, _⟩ := spec.atRef hty hv hp
    simp [Val.size]
  | slice e elem =>
    rw [hty0] at hty
    obtain ⟨_, hs⟩ := spec.atSlice hty hv hp
    obtain ⟨_, rfl, rfl⟩ := hs.shape
    simp [Val.size]
  | _ =>
    have hnb : tys[k].isByRef = false := by simp [hty0, Ty.isByRef]
    rw [spec.atVal hty hnb hv hp]
    exact Nat.le_refl _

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

/-- Any target-cell root in `en.targets` is a `SafePath` relative to `entryRefInfos` and
`entryFacts`. -/
private theorem entryTarget_safePath {tys : List Ty} {vals : List Val} {en : EntryCells}
    (hlen : en.params.length = vals.length) (htlen : tys.length = vals.length) :
    ∀ (anyVal : Bool) {root : Nat},
      root < en.targets.length →
        SafePath anyVal (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
          (en.params.reverse ++ en.targets.reverse).length ⟨root, []⟩ := by
  intro anyVal root hhi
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
  exact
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

private theorem entryRefInfos_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    RefInfoHold (entryRefInfos tys) ((entryFacts vals.length).map FieldFact.leaf)
      (en.params.reverse ++ en.targets.reverse) := by
  have spec := entryCells_spec entry
  have hlen : en.params.length = vals.length := spec.paramsLen.trans spec.valsLen.symm
  have htlen : tys.length = vals.length := spec.valsLen.symm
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
      have hty := List.getElem?_eq_getElem (l := tys) (i := tys.length - 1 - j) (by omega)
      have hvVal := List.getElem?_eq_getElem (l := vals) (i := tys.length - 1 - j) (by omega)
      cases htk : tys[tys.length - 1 - j] with
      | ref e t =>
        rw [htk] at hty
        obtain ⟨root, rfl, ht⟩ := spec.atRef hty hvVal hv
        exact .inl ⟨⟨root, []⟩, rfl, entryTarget_safePath hlen htlen true (by simpa using ht.ltEnd)⟩
      | slice e elem =>
        rw [htk] at hty
        obtain ⟨root, hs⟩ := spec.atSlice hty hvVal hv
        obtain ⟨_, _, rfl⟩ := hs.shape
        exact
          .inr
            ⟨⟨root, []⟩, 0, _, rfl,
              entryTarget_safePath hlen htlen false (by simpa using hs.target.ltEnd)⟩
      | _ => simp [htk, Ty.isByRef] at hbr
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
