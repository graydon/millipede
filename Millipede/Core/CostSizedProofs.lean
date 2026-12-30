module

public import Millipede.Core.CostSized
import Millipede.Core.SemProofs

/-!
# The steps of a run stay within the bound in the sizes of the arguments

A single joint writer-monoid Hoare induction `Exp.eval_costHoare` over `Exp.eval_hoare` establishes
both fact preservation (`keepsField`) and, under `SizeOk sizes`, step bounds (`sizedField`) and
normal-value field-fact soundness (`fieldFactOf`).

- `Exp.eval_keeps_facts` projects leaf-fact preservation for `Exp.keeps` via the leaf embedding
  `Facts ↪ FieldFacts`.
- `atomFact_sound` proves atom size soundness directly by case analysis, and `factOf_sound` proves
  leaf-fact soundness recursively via `factOf_leaf_sound`, `fieldFactOf_sound_leaf`,
  `fieldFactOf_sound_slice`, and `FactsHold.after_eval`.
- `Fn.steps_le_sized` applies `Exp.eval_costHoare` to a function's body from its entry cells, whose
  facts `entryFacts_hold` and `entryRefInfos_hold` establish.
-/

namespace Millipede.Core

/-! ## Field facts and leaf-fact embeddings -/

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

/-- Leaf `FactsHold` lifts to `FieldFactsHold` by wrapping each entry in `FieldFact.leaf`. -/
private theorem FactsHold.toField {ok : SizeLin → Val → Prop} {facts : Facts} {cells : List Val}
    (holds : FactsHold ok facts cells) : FieldFactsHold ok (facts.map FieldFact.leaf) cells := by
  intro i f v hf hv
  obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp (by simpa using hf)
  cases o with
  | none => simp
  | some b => simpa using holds i b v ho hv

/-- Flat `Facts` hold whenever the lifted leaf `FieldFacts` hold. -/
private theorem FieldFactsHold.toFacts {ok : SizeLin → Val → Prop} {facts : Facts}
    {cells : List Val} (holds : FieldFactsHold ok (facts.map FieldFact.leaf) cells) :
    FactsHold ok facts cells := fun i b v hb hv => by
  simpa using holds i (.leaf (some b)) v (by simp [hb]) hv

/-- The empty list of facts holds of any store cells. -/
public theorem FactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FactsHold ok [] cells := fun _ _ _ h => by simp at h

/-- The empty list of field facts holds of any store cells. -/
private theorem FieldFactsHold.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    FieldFactsHold ok [] cells := fun _ _ _ h => by simp at h

/-- A new cell satisfying its `FieldFact` keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push {ok : SizeLin → Val → Prop} {ff : FieldFacts} {cells : List Val}
    (holds : FieldFactsHold ok ff cells) :
    ∀ {f : FieldFact} {v : Val}, FieldOk ok f v → FieldFactsHold ok (f :: ff) (v :: cells)
  | _, _, hv, 0, _, _, rfl, rfl => hv
  | _, _, _, _ + 1, _, _, known, found => holds _ _ _ known found

/-- Pushing a cell with no known field fact keeps the `FieldFacts` of the cells below it. -/
private theorem FieldFactsHold.push_none {ok : SizeLin → Val → Prop} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold ok ff cells) (v : Val) :
    FieldFactsHold ok (.leaf none :: ff) (v :: cells) :=
  holds.push (f := .leaf none) (by simp)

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
  fun _ v v' new k rest changed ok => by simpa [SizeOk, Val.set_cons_size changed] using ok

/-- Writing a part of a value preserves `FieldOk` when `keepsAt` allows the selector. -/
private theorem FieldOk.set {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) :
    ∀ {f : FieldFact} {sel : List Nat} {v v' new : Val},
      f.keepsAt sel = true → v.set sel new = some v' → FieldOk ok f v → FieldOk ok f v'
  | .leaf none, _, _, _, _, _, _, _ => by simp
  | .leaf (some _), [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .leaf (some b), k :: rest, v, v', new, _, hset, hok => by
    simpa using okSet b v v' new k rest hset (by simpa using hok)
  | .fields _, [], _, _, _, keeps, _, _ => by simp [FieldFact.keepsAt] at keeps
  | .fields fs, k :: rest, v, v', new, keeps, hset, hok => by
    cases v <;> simp only [Val.set, reduceCtorEq] at hset
    (repeat' split at hset) <;> try contradiction
    cases hset
    simp only [FieldOk] at hok ⊢
    intro k' hk' w hw
    simp only [List.getElem?_set] at hw
    split at hw
    · subst ‹k = k'›
      split at hw <;> cases hw
      have hget : fs.getD k (.leaf none) = fs[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
      simp only [FieldFact.keepsAt, hget] at keeps
      exact FieldOk.set okSet keeps ‹_› (hok k hk' _ ‹_›)
    · exact hok k' hk' w hw
termination_by f => sizeOf f
decreasing_by exact FieldFact.sizeOf_lt_of_mem (List.getElem_mem hk')

private theorem FieldFact.keepsAt_snoc (k : Nat) :
    ∀ {sel : List Nat} {f : FieldFact}, f.keepsAt sel = true → f.keepsAt (sel ++ [k]) = true
  | [], .leaf none, _ | _ :: _, .leaf none, _ | _ :: _, .leaf (some _), _ => rfl
  | [], .leaf (some _), h | [], .fields _, h => by simp [FieldFact.keepsAt] at h
  | j :: rest, .fields fs, h => FieldFact.keepsAt_snoc k (f := fs.getD j (.leaf none)) h

private theorem Val.set_cons_agg {elems : List Val} {v' new : Val} {k : Nat} {rest : List Nat}
    (h : (Val.agg elems).set (k :: rest) new = some v') : ∃ elems', v' = .agg elems' := by
  simp only [Val.set] at h
  (repeat' split at h) <;> cases h
  exact ⟨_, rfl⟩

/-! ## Tracking environment, safe paths, and write preservation -/

/-- The static tracking environment of reference classifications and per-field size bounds. This
is data. -/
private structure TrackEnv where
  /-- reference and local-array classifications for each cell -/
  info : RefInfos
  /-- per-field size bounds for each cell -/
  ff : FieldFacts

namespace TrackEnv

/-- Push a reference classification and field fact onto the tracking environment. -/
private abbrev push (env : TrackEnv) (r : RefInfo) (f : FieldFact) : TrackEnv :=
  ⟨r :: env.info, f :: env.ff⟩

/-- Push an unclassified cell onto the tracking environment. -/
private abbrev pushNone (env : TrackEnv) : TrackEnv :=
  env.push .unknown (.leaf none)

/-- Drop the innermost cell from the tracking environment. -/
private abbrev tail (env : TrackEnv) : TrackEnv :=
  ⟨env.info.tail, env.ff.tail⟩

/-- The surviving tracking environment after evaluating `e`. -/
private abbrev after (env : TrackEnv) (e : Exp) : TrackEnv :=
  let p := afterPair env.info env.ff e
  ⟨p.1, p.2⟩

/-- The tracking environment for the body of `letIn _ bound body`. -/
private abbrev letEnv (env : TrackEnv) (bound body : Exp) : TrackEnv :=
  (env.after bound).push (letRefInfo env.info env.ff bound)
    (letFieldFact env.info env.ff bound body)

end TrackEnv

/-- A safe path for a write: when `anyVal` is true, arbitrary values may be written (`.assign`
or `.ref` write-back); when `anyVal` is false, only `.agg` values may be written (`.slice`
write-back). Survives pushing any `FieldFact` (including `.fields`). This is proof-only
evidence. -/
private structure SafePath (anyVal : Bool) (env : TrackEnv) (n : Nat) (path : Path) : Prop where
  /-- the target root cell exists in the store -/
  inRange : path.root < n
  /-- writing at `path.sel` preserves the root cell's `FieldFact` -/
  keepsAt : (env.ff.getD (n - 1 - path.root) (.leaf none)).keepsAt path.sel = true
  /-- whole-cell arbitrary writes only target `.unknown` cells -/
  wholeUnknown :
    anyVal = true → path.sel = [] → env.info.getD (n - 1 - path.root) .unknown = .unknown
  /-- the target cell is never tagged `.safeRef` -/
  notSafeRef : env.info.getD (n - 1 - path.root) .unknown ≠ .safeRef

/-- Construct a `SafePath` for variable index `i` (cell root `n - 1 - i`) directly from facts
indexed by `i`. -/
private theorem SafePath.of_var {anyVal : Bool} {env : TrackEnv} {n i : Nat} {sel : List Nat} :
    i < n →
      (env.ff.getD i (.leaf none)).keepsAt sel = true →
      (anyVal = true → sel = [] → env.info.getD i .unknown = .unknown) →
      env.info.getD i .unknown ≠ .safeRef → SafePath anyVal env n ⟨n - 1 - i, sel⟩ := by
  intro hi hk hw hns
  have hinv : n - 1 - (n - 1 - i) = i := by omega
  exact
    ⟨by grind, by simpa [hinv] using hk, fun ha hs => by simpa [hinv] using hw ha hs, by
      simpa [hinv] using hns⟩

/-- Whether a write of `v` at `path` preserves `env`. -/
private def CanWrite (env : TrackEnv) (n : Nat) (path : Path) (v : Val) : Prop :=
  (∃ anyVal, SafePath anyVal env n path ∧ (anyVal = false → ∃ elems, v = .agg elems)) ∨
    (path.sel ≠ [] ∧ env.ff.all (·.isLeaf) = true)

/-- A runtime value held by a `.safeRef` cell: either a reference to a write-safe path or a slice
whose backing array is a slice-safe path. This is proof-only evidence. -/
private inductive SafeRefVal (env : TrackEnv) (n : Nat) : Val → Prop where
  /-- a reference to a path safe for arbitrary writes -/
  | ref {path : Path} (safe : SafePath true env n path) : SafeRefVal env n (.ref path)
  /-- a slice whose backing array path is safe for aggregate writes -/
  |
  slice {array : Path} {start len : Nat} (safe : SafePath false env n array) :
    SafeRefVal env n (.slice array start len)

/-- What `RefInfo` asserts of a cell's value. -/
private def RefInfoOk (env : TrackEnv) (n : Nat) : RefInfo → Val → Prop
  | .unknown, _ => True
  | .safeRef, v => SafeRefVal env n v
  | .localArr, v => ∃ elems, v = .agg elems

/-- Every cell satisfies its `RefInfo` assertion. -/
private def RefInfoHold (env : TrackEnv) (cells : List Val) : Prop :=
  ∀ (j : Nat) (v : Val),
    cells[j]? = some v → RefInfoOk env cells.length (env.info.getD j .unknown) v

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

/-- Both `FieldFactsHold` and `RefInfoHold` hold for `env` on `cells`. This is proof-only
evidence. -/
private structure EnvHolds (ok : SizeLin → Val → Prop) (env : TrackEnv) (cells : List Val) :
    Prop where
  /-- field facts hold of `cells` -/
  facts : FieldFactsHold ok env.ff cells
  /-- reference and local-array classifications hold of `cells` -/
  refs : RefInfoHold env cells

private theorem FieldFactsHold.mono {ok : SizeLin → Val → Prop} {ff' ff : FieldFacts}
    {cells : List Val} (hle : FieldFactsLe ff' ff) (holds : FieldFactsHold ok ff cells) :
    FieldFactsHold ok ff' cells := fun i f' v hf' hv =>
  (hle i f' hf').elim (fun h => by simp [h]) (fun h => holds i f' v h hv)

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
    (hle : env'.Le env) (h : SafePath anyVal env n path) : SafePath anyVal env' n path :=
  ⟨h.inRange, keepsAt_mono hle.facts h.keepsAt, fun ha hs =>
    (hle.refs _).elim id fun heq => heq.trans (h.wholeUnknown ha hs),
    (hle.refs _).elim
      (fun hu => by
        rw [hu]
        decide)
      (fun heq => by
        rw [heq]
        exact h.notSafeRef)⟩

/-- Reference tags continue to hold in any weaker tracking environment. -/
private theorem RefInfoHold.mono {env' env : TrackEnv} {cells : List Val} (hle : env'.Le env)
    (holds : RefInfoHold env cells) : RefInfoHold env' cells := fun j v hv => by
  rcases hle.refs j with hu | heq
  · rw [hu]
    trivial
  · rw [heq]
    have h := holds j v hv
    cases hget : env.info.getD j .unknown <;> rw [hget] at h
    · trivial
    · cases h with
      | ref hp => exact .ref (hp.mono hle)
      | slice ha => exact .slice (ha.mono hle)
    · exact h

/-- The empty tracking environment holds of any cell list. -/
private theorem EnvHolds.nil (ok : SizeLin → Val → Prop) (cells : List Val) :
    EnvHolds ok ⟨[], []⟩ cells :=
  ⟨FieldFactsHold.nil ok cells, fun _ _ _ => trivial⟩

/-- Any tracking environment weaker than a holding environment still holds. -/
private theorem EnvHolds.mono {ok : SizeLin → Val → Prop} {env' env : TrackEnv} {cells : List Val}
    (hle : env'.Le env) (h : EnvHolds ok env cells) : EnvHolds ok env' cells :=
  ⟨h.facts.mono hle.facts, h.refs.mono hle⟩

/-- Appending a field selector to a safe path produces a safe path for arbitrary writes. -/
private theorem SafePath.extend {anyVal : Bool} {env : TrackEnv} {n : Nat} {path : Path} (k : Nat)
    (h : SafePath anyVal env n path) : SafePath true env n { path with sel := path.sel ++ [k] } :=
  ⟨h.inRange, FieldFact.keepsAt_snoc k h.keepsAt, fun _ hs => by simp at hs, h.notSafeRef⟩

/-- Pushing a fresh cell onto the store keeps every existing safe path safe. -/
private theorem SafePath.push {anyVal : Bool} {env : TrackEnv} {n : Nat} {path : Path}
    (h : SafePath anyVal env n path) :
    ∀ (r : RefInfo) (f : FieldFact), SafePath anyVal (env.push r f) (n + 1) path := fun r f => by
  have hlt := h.inRange
  have hidx : n + 1 - 1 - path.root = (n - 1 - path.root) + 1 := by omega
  refine ⟨by omega, ?_, ?_, ?_⟩ <;> simp only [hidx, List.getD_cons_succ]
  · exact h.keepsAt
  · exact h.wholeUnknown
  · exact h.notSafeRef

/-- Pushing a fresh cell onto the store preserves `RefInfoOk` for existing values. -/
private theorem RefInfoOk.push {env : TrackEnv} {n : Nat} {r : RefInfo} {v : Val}
    (h : RefInfoOk env n r v) :
    ∀ (r₀ : RefInfo) (f₀ : FieldFact), RefInfoOk (env.push r₀ f₀) (n + 1) r v := fun r₀ f₀ => by
  cases r with
  | unknown => trivial
  | safeRef =>
    cases h with
    | ref hp => exact .ref (hp.push r₀ f₀)
    | slice ha => exact .slice (ha.push r₀ f₀)
  | localArr => exact h

/-- Pushing a cell that satisfies its field fact and reference tag preserves `EnvHolds`. -/
private theorem EnvHolds.push {ok : SizeLin → Val → Prop} {env : TrackEnv} {cells : List Val}
    (h : EnvHolds ok env cells) :
    ∀ {r₀ : RefInfo} {f₀ : FieldFact} {v₀ : Val},
      FieldOk ok f₀ v₀ →
        RefInfoOk env cells.length r₀ v₀ → EnvHolds ok (env.push r₀ f₀) (v₀ :: cells) :=
  fun hf hr =>
  ⟨h.facts.push hf, fun j v hv => by
    cases j with
    | zero =>
      cases hv
      exact hr.push _ _
    | succ j => exact (h.refs j v hv).push _ _⟩

/-- Pushing an unclassified cell preserves `EnvHolds`. -/
private theorem EnvHolds.pushNone {ok : SizeLin → Val → Prop} {env : TrackEnv} {cells : List Val}
    (h : EnvHolds ok env cells) (v₀ : Val) : EnvHolds ok env.pushNone (v₀ :: cells) :=
  h.push (by simp) trivial

/-- A state transition preserves `EnvHolds ok env`, cell count, and every `.safeRef` cell. This is
proof-only evidence. -/
private structure StatePreserved (ok : SizeLin → Val → Prop) (env : TrackEnv)
    (before after : State) : Prop where
  /-- the tracking environment still holds of the resulting cells -/
  holds : EnvHolds ok env after.cells
  /-- the number of cells is unchanged -/
  len : after.cells.length = before.cells.length
  /-- every `.safeRef` cell is unchanged -/
  safeEq : ∀ j, env.info.getD j .unknown = .safeRef → after.cells[j]? = before.cells[j]?

/-- Any state satisfying `holds` and `rHolds` preserves the tracking environment to itself. -/
private theorem StatePreserved.refl {ok : SizeLin → Val → Prop} {env : TrackEnv} {st : State}
    (h : EnvHolds ok env st.cells) : StatePreserved ok env st st :=
  ⟨h, rfl, fun _ _ => rfl⟩

/-- `StatePreserved` composes across sequential state transitions. -/
private theorem StatePreserved.trans {ok : SizeLin → Val → Prop} {env : TrackEnv}
    {st₁ st₂ st₃ : State} (p₁ : StatePreserved ok env st₁ st₂)
    (p₂ : StatePreserved ok env st₂ st₃) : StatePreserved ok env st₁ st₃ :=
  ⟨p₂.holds, p₂.len.trans p₁.len, fun j hj => (p₂.safeEq j hj).trans (p₁.safeEq j hj)⟩

/-- Incrementing the step counter before an evaluation does not affect `StatePreserved`. -/
private theorem StatePreserved.tick {ok : SizeLin → Val → Prop} {env : TrackEnv} {st₁ st₂ : State}
    (p : StatePreserved ok env st₁.tick st₂) : StatePreserved ok env st₁ st₂ :=
  ⟨p.holds, p.len, p.safeEq⟩

/-- Popping a temporary cell after an evaluation that preserves the extended environment preserves
the outer environment. -/
private theorem StatePreserved.pop {ok : SizeLin → Val → Prop} {env : TrackEnv} {st : State}
    (rHolds : RefInfoHold env st.cells) :
    ∀ {r₀ : RefInfo} {o : Outcome} {v : Val},
      StatePreserved ok (env.push r₀ (.leaf none)) (st.push v) o.state →
        StatePreserved ok env st o.pop.state := by
  intro r₀ o v pres
  have hlen := pres.len
  cases hc : o.state.cells with
  | nil => simp [hc, State.push] at hlen
  | cons _
    cs =>
    have hlen' : o.pop.state.cells.length = st.cells.length := by
      simpa [Outcome.pop, State.pop, State.push, hc] using hlen
    have hsafe : ∀ j, env.info.getD j .unknown = .safeRef → o.pop.state.cells[j]? = st.cells[j]? :=
      fun j hj => by
      simpa [Outcome.pop, State.pop, hc, State.push] using
        pres.safeEq (j + 1) (by simpa [List.getD_cons_succ] using hj)
    refine ⟨⟨pres.holds.facts.tail, fun j w hw => ?_⟩, hlen', hsafe⟩
    cases hri : env.info.getD j .unknown with
    | unknown => trivial
    | safeRef =>
      rw [hsafe j hri] at hw
      have hok := rHolds j w hw
      rw [hri] at hok
      simpa [hlen'] using hok
    | localArr =>
      have h' := pres.holds.refs (j + 1) w (by simpa [Outcome.pop, State.pop, hc] using hw)
      rw [TrackEnv.push, List.getD_cons_succ, hri] at h'
      exact h'

/-- A single in-bounds cell update permitted by `CanWrite`. This is a mix: `path`, `val`, `cell`,
and `cell'` are data, and `atCell`, `changed`, and `allowed` are proof. -/
private structure CellWrite (env : TrackEnv) (st : State) where
  /-- target path being updated -/
  path : Path
  /-- value written at `path` -/
  val : Val
  /-- existing cell value at `path.root` -/
  cell : Val
  /-- updated cell value after writing `val` at `path.sel` -/
  cell' : Val
  /-- `cell` is the current cell at `path.root` -/
  atCell : st.cells[st.cells.length - 1 - path.root]? = some cell
  /-- updating `cell` at `path.sel` with `val` yields `cell'` -/
  changed : cell.set path.sel val = some cell'
  /-- the write is permitted by `env` -/
  allowed : CanWrite env st.cells.length path val

/-- An allowed cell update preserves `FieldFactsHold`. -/
private theorem set_preserves_facts {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {env : TrackEnv} {st : State} (holds : FieldFactsHold ok env.ff st.cells)
    (cw : CellWrite env st) :
    FieldFactsHold ok env.ff (st.cells.set (st.cells.length - 1 - cw.path.root) cw.cell') := by
  intro i f w known at'
  simp only [List.getElem?_set] at at'
  split at at'
  · subst ‹_ = i›
    split at at' <;> cases at'
    rcases cw.allowed with ⟨_, hp, _⟩ | ⟨hsel, hleaf⟩
    · exact
        FieldOk.set okSet (by simpa [List.getD_eq_getElem?_getD, known] using hp.keepsAt) cw.changed
          (holds _ f _ known cw.atCell)
    · obtain ⟨hilen, hfeq⟩ := List.getElem?_eq_some_iff.mp known
      have hfl := List.all_eq_true.mp hleaf f (by simpa [hfeq] using List.getElem_mem hilen)
      cases f with
      | fields _ => cases hfl
      | leaf b =>
        obtain ⟨_, _, hsel'⟩ := List.exists_cons_of_ne_nil hsel
        have hch := cw.changed
        rw [hsel'] at hch
        exact FieldOk.set okSet (by cases b <;> rfl) hch (holds _ _ _ known cw.atCell)
  · exact holds i f w known at'

/-- An allowed cell update preserves `.safeRef` cells and `RefInfoHold`. -/
private theorem set_preserves_refs {env : TrackEnv} {st : State} (rHolds : RefInfoHold env st.cells)
    (cw : CellWrite env st) :
    RefInfoHold env (st.cells.set (st.cells.length - 1 - cw.path.root) cw.cell') ∧
      ∀ j,
        env.info.getD j .unknown = .safeRef →
          (st.cells.set (st.cells.length - 1 - cw.path.root) cw.cell')[j]? = st.cells[j]? := by
  cases cw with
  | mk path val cell cell' atCell changed
    allowed =>
    have hsafe :
      ∀ j,
        env.info.getD j .unknown = .safeRef →
          (st.cells.set (st.cells.length - 1 - path.root) cell')[j]? = st.cells[j]? := by
      intro j hj
      simp only [List.getElem?_set]
      split
      · have hidx : st.cells.length - 1 - path.root = j := by omega
        rcases allowed with ⟨_, hp, _⟩ | ⟨hne, _⟩
        · exact absurd hj (by simpa [hidx] using hp.notSafeRef)
        · obtain ⟨_, _, hsel'⟩ := List.exists_cons_of_ne_nil hne
          have hrj := rHolds j _ (by simpa [hidx] using atCell)
          rw [hj] at hrj
          cases hrj <;> simp [hsel', Val.set] at changed
      · rfl
    refine ⟨fun j w hw => ?_, hsafe⟩
    cases hri : env.info.getD j .unknown with
    | unknown => trivial
    | safeRef =>
      rw [hsafe j hri] at hw
      have hok := rHolds j w hw
      rw [hri] at hok
      simpa [List.length_set] using hok
    | localArr =>
      simp only [List.getElem?_set] at hw
      split at hw
      · split at hw <;> cases hw
        have hidx : st.cells.length - 1 - path.root = j := by omega
        have hloc := rHolds j _ (by simpa [hidx] using atCell)
        rw [hri] at hloc
        obtain ⟨_, heq⟩ := hloc
        rw [heq] at changed
        cases hsel : path.sel with
        | cons _ _ => exact Val.set_cons_agg (by rwa [hsel] at changed)
        | nil =>
          rw [hsel] at changed
          cases changed
          rcases allowed with ⟨anyVal, hp, hagg⟩ | ⟨hne, _⟩
          · cases anyVal
            · exact hagg rfl
            · have hnil := hp.wholeUnknown rfl hsel
              rw [hidx, hri] at hnil
              cases hnil
          · exact absurd hsel hne
      · have hok := rHolds j w hw
        rw [hri] at hok
        simpa [List.length_set] using hok

/-- Writing a value allowed by `CanWrite` preserves `EnvHolds`, cell count, and every `.safeRef`
cell. -/
private theorem EnvHolds.set {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) {env : TrackEnv}
    {st : State} (hEnv : EnvHolds ok env st.cells) :
    ∀ {st' : State} {path : Path} {v : Val},
      st.set path v = some st' →
        CanWrite env st.cells.length path v → StatePreserved ok env st st' := by
  intro st' path v written allowed
  unfold State.set State.cellAt at written
  split at written <;> try contradiction
  rename_i cell inBounds
  split at written <;> try contradiction
  rename_i cell' changed
  cases written
  split at inBounds <;> try contradiction
  let cw : CellWrite env st := ⟨path, v, cell, cell', inBounds, changed, allowed⟩
  have ⟨hrefs, hsafe⟩ := set_preserves_refs hEnv.refs cw
  exact ⟨⟨set_preserves_facts okSet hEnv.facts cw, hrefs⟩, List.length_set, hsafe⟩

/-! ## Place safety, `letRefInfo`, and call write-back -/

/-- A `.safeRef` cell holding a `.ref` value points to a safe path. -/
private theorem RefInfoHold.get_ref {env : TrackEnv} {cells : List Val}
    (rHolds : RefInfoHold env cells) :
    ∀ {i : Nat} {path : Path},
      cells[i]? = some (.ref path) →
        env.info.getD i .unknown = .safeRef → SafePath true env cells.length path :=
  fun atCell isSafe => by
  have hok := rHolds _ _ atCell
  rw [isSafe] at hok
  cases hok
  assumption

/-- A `.safeRef` cell holding a `.slice` value points to a safe array path. -/
private theorem RefInfoHold.get_slice {env : TrackEnv} {cells : List Val}
    (rHolds : RefInfoHold env cells) :
    ∀ {i start len : Nat} {arr : Path},
      cells[i]? = some (.slice arr start len) →
        env.info.getD i .unknown = .safeRef → SafePath false env cells.length arr :=
  fun atCell isSafe => by
  have hok := rHolds _ _ atCell
  rw [isSafe] at hok
  cases hok
  assumption

/-- A cell holding an aggregate value is never tagged `.safeRef`. -/
private theorem RefInfoHold.get_agg {env : TrackEnv} {cells : List Val} {i : Nat} {elems : List Val}
    (rHolds : RefInfoHold env cells) (hc : cells[i]? = some (.agg elems)) :
    env.info.getD i .unknown ≠ .safeRef := fun hri => by
  have h := rHolds i _ hc
  rw [hri] at h
  cases h

/-- A cell holding a slice value is never tagged `.localArr`. -/
private theorem RefInfoHold.get_slice_not_local {env : TrackEnv} {cells : List Val}
    {i start len : Nat} {arr : Path} (rHolds : RefInfoHold env cells)
    (hc : cells[i]? = some (.slice arr start len)) : env.info.getD i .unknown ≠ .localArr :=
  fun hri => by
  have h := rHolds i _ hc
  rw [hri] at h
  obtain ⟨_, heq⟩ := h
  cases heq

private theorem placeRootSel?_resolve {width : Width} {st : State} :
    ∀ {p : Place} {i : Nat} {sel : List Nat} {path : Path},
      placeRootSel? p = some (i, sel) →
        p.resolve width st = some path → i < st.cells.length ∧ path = ⟨st.cells.length - 1 - i, sel⟩
  | .var j, _, _, _, hrs, resolved => by
    cases hrs
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    exact ⟨‹_›, rfl⟩
  | .field base k, _, _, _, hrs, resolved => by
    obtain ⟨rootSel, hrs', heq⟩ := Option.map_eq_some_iff.mp hrs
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

/-- Resolving a clean indexed variable place yields a safe path. -/
private theorem placeCleanSafe_resolve_index {width : Width} {st : State} {env : TrackEnv}
    (rHolds : RefInfoHold env st.cells) :
    ∀ {i : Nat} {idxAtom : Atom} {path : Path},
      placeCleanSafe env.info env.ff (.index (.var i) idxAtom) = true →
        (Place.index (.var i) idxAtom).resolve width st = some path →
        SafePath true env st.cells.length path := by
  intro i idxAtom path keeps resolved
  simp only [Place.resolve] at resolved
  split at resolved <;> try contradiction
  next bp idx hbp _ =>
    split at hbp <;> cases hbp
    split at resolved <;> try contradiction
    · split at resolved <;> cases resolved
      next hget _ =>
        simp only [placeCleanSafe] at keeps
        cases hri : env.info.getD i .unknown <;> rw [hri] at keeps
        · cases keeps
        · exact absurd hri (rHolds.get_agg (state_get_var ‹_› hget))
        · refine SafePath.of_var ‹_› ?_ (fun _ h => by cases h) (fun h => nomatch hri.symm.trans h)
          cases hf : env.ff.getD i (.leaf none) with
          | leaf ob => cases ob <;> rfl
          | fields _ =>
            rw [hf] at keeps
            cases keeps
    · split at resolved <;> cases resolved
      next hget _ =>
        simp only [placeCleanSafe] at keeps
        cases hri : env.info.getD i .unknown <;> rw [hri] at keeps
        · cases keeps
        · exact (rHolds.get_slice (state_get_var ‹_› hget) hri).extend _
        · exact absurd hri (rHolds.get_slice_not_local (state_get_var ‹_› hget))

/-- A place that `placeCleanSafe` allows resolves to a `SafePath true`. -/
private theorem placeCleanSafe_resolve {width : Width} {st : State} {env : TrackEnv}
    (rHolds : RefInfoHold env st.cells) :
    ∀ {p : Place} {path : Path},
      placeCleanSafe env.info env.ff p = true →
        p.resolve width st = some path → SafePath true env st.cells.length path
  | .var i, _, keeps, resolved => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    simp only [placeCleanSafe, Bool.and_eq_true, beq_iff_eq] at keeps
    exact SafePath.of_var ‹_› keeps.1 (fun _ _ => keeps.2) (fun h => nomatch keeps.2.symm.trans h)
  | .field base k, _, keeps, resolved => by
    simp only [placeCleanSafe, Bool.or_eq_true] at keeps
    rcases keeps with hbase | hroot
    · simp only [Place.resolve] at resolved
      split at resolved <;> cases resolved
      exact (placeCleanSafe_resolve rHolds hbase ‹_›).extend k
    · split at hroot <;> try contradiction
      rename_i i sel hrs
      simp only [Bool.and_eq_true, bne_iff_ne] at hroot
      obtain ⟨hlt, rfl⟩ := placeRootSel?_resolve hrs resolved
      obtain ⟨_, _, heq⟩ := Option.map_eq_some_iff.mp hrs
      cases heq
      exact SafePath.of_var hlt hroot.1 (fun _ hs => by simp at hs) hroot.2
  | .index (.var i) _, _, keeps, resolved => placeCleanSafe_resolve_index rHolds keeps resolved
  | .deref (.var i), _, keeps, resolved => by
    simp only [placeCleanSafe, beq_iff_eq] at keeps
    simp only [Place.resolve] at resolved
    split at resolved <;> try contradiction
    next bp hbp =>
      split at hbp <;> cases hbp
      split at resolved <;> cases resolved
      exact rHolds.get_ref (state_get_var ‹_› ‹_›) keeps
  | .index (.field ..) _, _, keeps, _ | .index (.index ..) _, _, keeps, _ | .index (.deref _) _, _,
    keeps, _ | .deref (.field ..), _, keeps, _ | .deref (.index ..), _, keeps, _ |
    .deref (.deref _), _, keeps, _ => by cases keeps

/-- A place that `placeKeepsField` allows resolves to a `CanWrite` path. -/
private theorem placeKeepsField_resolve {width : Width} {st : State} {env : TrackEnv}
    (rHolds : RefInfoHold env st.cells) :
    ∀ {p : Place} {path : Path},
      placeKeepsField env.info env.ff p = true →
        p.resolve width st = some path → ∀ v : Val, CanWrite env st.cells.length path v := by
  intro p path keeps resolved v
  rcases Bool.or_eq_true _ _ |>.mp keeps with hc | he
  · exact .inl ⟨true, placeCleanSafe_resolve rHolds hc resolved, by simp⟩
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

/-- Arguments of a slice expression `Exp.slice excl place lo hi`. This is data. -/
private structure SliceArgs where
  /-- whether the slice is exclusive -/
  excl : Bool
  /-- base place being sliced -/
  place : Place
  /-- lower bound atom -/
  lo : Atom
  /-- upper bound atom -/
  hi : Atom

/-- Evaluation context, tracking environment, and runtime state satisfying `RefInfoHold`. This is a
mix: `ctx`, `env`, and `st` are data, and `rHolds` is proof. -/
private structure RefState where
  /-- evaluation context -/
  ctx : Ctx
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime evaluation state -/
  st : State
  /-- reference tags hold of `st.cells` -/
  rHolds : RefInfoHold env st.cells

/-- Slicing a place yields a value satisfying `letRefInfo`. -/
private theorem letRefInfo_holds_slice (rs : RefState) {sl : SliceArgs} {res : NormalResult}
    (hlen : res.after.cells.length = rs.st.cells.length)
    (ran :
      (Exp.slice sl.excl sl.place sl.lo sl.hi).eval rs.ctx rs.st =
        some ⟨.normal res.val, res.after⟩) :
    RefInfoOk rs.env res.after.cells.length
      (letRefInfo rs.env.info rs.env.ff (.slice sl.excl sl.place sl.lo sl.hi)) res.val := by
  obtain ⟨val, st'⟩ := res
  cases hp : sl.place with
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
        next hget _ =>
          cases hri : rs.env.info.getD varIdx .unknown
          · exact trivial
          · exact absurd hri (rs.rHolds.get_agg (state_get_var ‹_› hget))
          · dsimp only
            split <;> try exact trivial
            rw [hlen]
            exact
              .slice
                (SafePath.of_var ‹_› ‹_› (fun h => by cases h) (fun h => nomatch hri.symm.trans h))
      · split at ran <;> cases ran
        next hget _ =>
          cases hri : rs.env.info.getD varIdx .unknown
          · exact trivial
          · exact .slice (by simpa [hlen] using rs.rHolds.get_slice (state_get_var ‹_› hget) hri)
          · exact absurd hri (rs.rHolds.get_slice_not_local (state_get_var ‹_› hget))
  | _ => trivial

/-- A normally evaluating bound expression satisfies its computed `letRefInfo` tag. -/
private theorem letRefInfo_holds {ctx : Ctx} {env : TrackEnv} {st : State}
    (rHolds : RefInfoHold env st.cells) :
    ∀ {st' : State} {bound : Exp} {v : Val},
      st'.cells.length = st.cells.length →
        bound.eval ctx st = some ⟨.normal v, st'⟩ →
        RefInfoOk env st'.cells.length (letRefInfo env.info env.ff bound) v := by
  intro st' bound v hlen ran
  cases bound with
  | atom a =>
    cases a with
    | var j =>
      obtain ⟨_, hw, heq⟩ := Option.map_eq_some_iff.mp ran
      cases heq
      rw [hlen]
      exact rHolds j v hw
    | lit _ _
    | unit => trivial
  | borrow _ p =>
    obtain ⟨path, hres, heq⟩ := Option.map_eq_some_iff.mp ran
    cases heq
    simp only [letRefInfo]
    rw [hlen]
    split
    · exact .ref (placeCleanSafe_resolve rHolds ‹_› hres)
    · trivial
  | slice excl p lo hi =>
    exact
      letRefInfo_holds_slice ⟨ctx, env, st, rHolds⟩ (sl := ⟨excl, p, lo, hi⟩) (res := ⟨v, st'⟩) hlen
        ran
  | mk ty _ =>
    cases ty with
    | arr _ _ =>
      obtain ⟨vs, _, heq⟩ := Option.map_eq_some_iff.mp ran
      cases heq
      exact ⟨vs, rfl⟩
    | _ => trivial
  | _ => trivial

/-- Evaluated call arguments accepted by `callKeeps`. This is a mix: `tys`, `args`, and `vals` are
data, and `keeps` and `evaluated` are proof. -/
private structure KeptCallArgs (width : Width) (env : TrackEnv) (cells : List Val) where
  /-- parameter types of the callee -/
  tys : List Ty
  /-- argument atoms at the call site -/
  args : List Atom
  /-- evaluated argument values -/
  vals : List Val
  /-- exclusive parameters receive `.safeRef` variables -/
  keeps : callKeeps env.info tys args = true
  /-- `args` evaluate to `vals` in `cells` -/
  evaluated : args.mapM (Atom.eval width cells) = some vals

/-- Every exclusive argument of a call accepted by `callKeeps` satisfies `RefInfoOk .safeRef`. -/
private theorem safeArgs_of_callKeeps {width : Width} {env : TrackEnv} {cells : List Val}
    (rHolds : RefInfoHold env cells) (ca : KeptCallArgs width env cells) :
    ∀ {ty v},
      (ty, v) ∈ ca.tys.zip ca.vals →
        ty.isExclusive = true → RefInfoOk env cells.length .safeRef v := by
  cases ca with
  | mk tys args vals ck hmap =>
    induction tys generalizing args vals with
    | nil =>
      intro _ _ hmem
      simp at hmem
    | cons ty0 tys ih =>
      cases vals with
      | nil =>
        intro _ _ hmem
        simp at hmem
      | cons v0 vs =>
        cases args with
        | nil => simp at hmap
        | cons a as =>
          intro ty v hmem hexcl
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
            | _ => cases hck
          · exact ih as vs ck.2 hvs hrest hexcl

/-- Writing back the finals of a call whose exclusive arguments satisfy `RefInfoOk .safeRef`
preserves `EnvHolds`, `cells.length`, and `.safeRef` cells. -/
private theorem State.writeBack_safe {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok)
    {env : TrackEnv} {st : State} (hEnv : EnvHolds ok env st.cells) :
    ∀ {tys : List Ty} {vals finals : List Val} {st' : State},
      (∀ ty v,
          (ty, v) ∈ tys.zip vals →
            ty.isExclusive = true → RefInfoOk env st.cells.length .safeRef v) →
        st.writeBack tys vals finals = some st' → StatePreserved ok env st st' := by
  intro tys vals finals st' hsa hw
  refine
    State.writeBack_fold_inv (P := fun s => StatePreserved ok env st s) (ArgOk := fun ty v s =>
      ty.isExclusive = true → RefInfoOk env s.cells.length .safeRef v) ?_ (.refl hEnv) hsa hw
  intro s s' ty v final hexcl pres harg hwa
  have p1 : StatePreserved ok env s s' := by
    unfold State.writeArg at hwa
    cases harg hexcl with
    | ref hp => exact pres.holds.set okSet hwa (.inl ⟨true, hp, by simp⟩)
    | slice ha =>
      cases final <;> simp only [reduceCtorEq] at hwa
      (repeat' split at hwa) <;> try contradiction
      exact pres.holds.set okSet hwa (.inl ⟨false, ha, fun _ => ⟨_, rfl⟩⟩)
  exact ⟨pres.trans p1, fun _ _ h hEx => by simpa [p1.len] using h hEx⟩

/-! ## `afterPair` and `fieldFactOf` leaf soundness -/

/-- Specification of `p = env.after e`: it keeps or drops `info`, weakens `ff`, keeps `ff.length`
when `info` survives, and either passes `e.keepsField` or clears both lists. This is proof-only
evidence. -/
private structure AfterPairSpec (env : TrackEnv) (e : Exp) (p : TrackEnv) : Prop where
  /-- the surviving reference tags equal `env.info` or are dropped to `[]` -/
  infoEq : p.info = env.info ∨ p.info = []
  /-- the surviving field facts are at most as strong as `env.ff` -/
  ffLe : FieldFactsLe p.ff env.ff
  /-- when reference tags survive, the field-fact list keeps its length -/
  lenEq : p.info = [] ∨ p.ff.length = env.ff.length
  /-- either `e` keeps the surviving environment or both lists are cleared -/
  keepsOrNil : e.keepsField p.info p.ff = true ∨ p = ⟨[], []⟩

private theorem afterPair_spec (env : TrackEnv) (e : Exp) : AfterPairSpec env e (env.after e) := by
  dsimp only [TrackEnv.after, afterPair]
  split
  · exact ⟨.inl rfl, fun _ _ h => .inr h, .inr rfl, .inl ‹_›⟩
  · let ff' :=
      env.ff.mapIdx fun k fk =>
        if fk.isNone then .leaf none
        else
          if e.keepsField env.info (List.replicate k (.leaf none) ++ [fk]) then fk else .leaf none
    have hffLe : FieldFactsLe ff' env.ff := fun i f' hf' => by
      simp only [ff', List.getElem?_mapIdx] at hf'
      cases hget : env.ff[i]? with
      | none => simp [hget] at hf'
      | some fk =>
        simp only [hget, Option.map_some, Option.some.injEq] at hf'
        subst hf'
        split <;> try exact .inl rfl
        split <;>
          first
          | exact .inr rfl
          | exact .inl rfl
    split
    · exact ⟨.inl rfl, hffLe, .inr (List.length_mapIdx ..), .inl ‹_›⟩
    · split
      · exact ⟨.inr rfl, hffLe, .inl rfl, .inl ‹_›⟩
      · exact ⟨.inr rfl, fun _ _ h => by simp at h, .inl rfl, .inr rfl⟩

/-- The surviving environment `p` is at most as strong as `env`. -/
private theorem AfterPairSpec.le {env p : TrackEnv} {e : Exp} (spec : AfterPairSpec env e p) :
    p.Le env :=
  ⟨spec.infoEq.elim (fun h _ => .inr (by rw [h]))
      (fun h _ =>
        .inl
          (by
            rw [h]
            rfl)),
    spec.ffLe⟩

/-- A fact read with a default of none is the fact at that index. -/
public theorem Facts.getD_some {facts : Facts} {j : Nat} {k : SizeLin}
    (h : facts.getD j none = some k) : facts[j]? = some (some k) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases found : facts[j]? with
  | none => simp [found] at h
  | some x =>
    simp only [found, Option.getD_some] at h
    exact congrArg some h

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
    ∀ {a b : FieldFact} {v : Val},
      FieldOk (SizeOk sizes) (if left then a else b) v → FieldOk (SizeOk sizes) (a.join b) v
  | .leaf (some x), .leaf (some y), v, h => by
    simp only [FieldFact.join, FieldOk]
    cases left
    · exact Nat.le_trans (by simpa using h) (SizeLin.le_eval_join x y sizes).2
    · exact Nat.le_trans (by simpa using h) (SizeLin.le_eval_join x y sizes).1
  | .leaf none, b, _, _ | .fields _, .leaf b, _, _ => by cases b <;> simp [FieldFact.join]
  | .leaf (some _), .leaf none, _, _ | .leaf (some _), .fields _, _, _ => by simp [FieldFact.join]
  | .fields as, .fields bs, .agg vs, h => by
    simp only [FieldFact.join, FieldOk]
    intro k hk w hw
    obtain ⟨ha, hb, heq⟩ := joinList_at hk
    rw [heq]
    have hmem : as[k] ∈ as := List.getElem_mem ha
    cases left
    · simp only [Bool.false_eq_true, ↓reduceIte, FieldOk] at h
      exact FieldOk.join_side false (h k hb w hw)
    · simp only [↓reduceIte, FieldOk] at h
      exact FieldOk.join_side true (h k ha w hw)
  | .fields _, .fields _, .scalar .., _ | .fields _, .fields _, .unit, _ | .fields _, .fields _,
    .enum .., _ | .fields _, .fields _, .ref _, _ | .fields _, .fields _, .slice .., _ => by
    simp [FieldFact.join]
termination_by a => sizeOf a
decreasing_by all_goals exact FieldFact.sizeOf_lt_of_mem hmem

/-- An atom evaluates to a value satisfying its `atomFieldFact`. -/
private theorem atomFieldFact_sound {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold (SizeOk sizes) ff cells) :
    ∀ {a : Atom} {v : Val},
      a.eval width cells = some v → FieldOk (SizeOk sizes) (atomFieldFact ff a) v := by
  intro a v found
  cases a with
  | var j =>
    simp only [atomFieldFact, List.getD_eq_getElem?_getD]
    cases hfj : ff[j]? with
    | none => simp
    | some f => exact holds j f v hfj found
  | lit _ _ =>
    simp only [Atom.eval] at found
    split at found <;> cases found
    simp [atomFieldFact, SizeOk, Val.size]
  | unit => simp [atomFieldFact]

private theorem FieldOk.proj {ok : SizeLin → Val → Prop} :
    ∀ {f : FieldFact} {k : Nat} {v w : Val},
      FieldOk ok f v → v.get [k] = some w → FieldOk ok (f.proj k) w
  | .leaf _, _, _, _, _, _ => by simp [FieldFact.proj]
  | .fields fs, k, v, w, hok, hget => by
    cases v <;> simp only [Val.get, reduceCtorEq] at hget
    split at hget <;> cases hget
    simp only [FieldFact.proj, List.getD_eq_getElem?_getD]
    cases hfk : fs[k]? with
    | none =>
      change FieldOk ok (.leaf none) w
      simp
    | some fk =>
      obtain ⟨hklt, rfl⟩ := List.getElem?_eq_some_iff.mp hfk
      simp only [FieldOk] at hok
      exact hok k hklt w ‹_›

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
private theorem placeFieldFact_sound {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {st : State} :
    ∀ {p : Place} {path : Path} {v : Val},
      FieldFactsHold (SizeOk sizes) ff st.cells →
        p.resolve width st = some path →
        st.get path = some v → FieldOk (SizeOk sizes) (placeFieldFact ff p) v
  | .var j, _, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    have hcell' := state_get_var ‹_› hget
    simp only [placeFieldFact, List.getD_eq_getElem?_getD]
    cases hfj : ff[j]? with
    | none => simp
    | some f => exact holds j f v hfj hcell'
  | .field base k, _, v, holds, resolved, hget => by
    simp only [Place.resolve] at resolved
    split at resolved <;> cases resolved
    rename_i bp hbp
    simp only [State.get, State.cellAt] at hget
    split at hget <;> try contradiction
    rename_i hcell
    obtain ⟨mid, hmid, hvk⟩ := Val.get_snoc_inv hget
    exact
      FieldOk.proj (placeFieldFact_sound holds hbp (by simp [State.get, State.cellAt, hcell, hmid]))
        hvk
  | .index _ _, _, _, _, _, _ | .deref _, _, _, _, _, _ => by simp [placeFieldFact]

private theorem FieldOk.of_bound? {sizes : List Nat} {f : FieldFact} {v : Val} {b : SizeLin}
    (hok : FieldOk (SizeOk sizes) f v) (hb : f.bound? = some b) : v.size ≤ b.eval sizes := by
  cases f with
  | leaf ob =>
    cases ob <;> cases hb
    simpa [SizeOk] using hok
  | fields _ => cases hb

/-- A scalar atom evaluation respects any bound carried by its `atomFieldFact`. -/
private theorem atomFieldFact_evalScalar {width : Width} {sizes : List Nat} {ff : FieldFacts}
    {cells : List Val} (holds : FieldFactsHold (SizeOk sizes) ff cells) :
    ∀ {a : Atom} {ty : Scalar} {num : Nat} {k : SizeLin},
      (atomFieldFact ff a).bound? = some k →
        a.evalScalar width cells ty = some num → num ≤ k.eval sizes := by
  intro a ty num k known found
  simp only [Atom.evalScalar] at found
  split at found <;> (try split at found) <;> cases found
  exact FieldOk.of_bound? (v := .scalar _ num) (atomFieldFact_sound holds ‹_›) known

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

/-- A value bounded by the product of two bounded operands satisfies the `binFact` multiplication
bound. -/
private theorem mulBound_ok {sizes : List Nat} {ty : Scalar} {val lhs rhs : Nat}
    {lBound rBound : Option SizeLin} :
    val ≤ lhs * rhs →
      (∀ lb, lBound = some lb → lhs ≤ lb.eval sizes) →
      (∀ rb, rBound = some rb → rhs ≤ rb.eval sizes) →
      FieldOk (SizeOk sizes) (.leaf (binFact .mul .u64 lBound rBound)) (.scalar ty val) := by
  intro hle hL hR
  dsimp only [binFact, Scalar.signed]
  cases hl : lBound <;> cases hr : rBound <;> try simp
  rename_i lb rb
  have ha := hL lb hl
  have hb := hR rb hr
  split
  · rw [SizeLin.eval_isConst ‹_›] at ha
    simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale]
    exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
  · split
    · rw [SizeLin.eval_isConst ‹_›] at hb
      simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_scale, Nat.mul_comm rb.const]
      exact Nat.le_trans hle (Nat.mul_le_mul ha hb)
    · simp

/-- Applying a binary operation to bounded operands yields a value satisfying `binFact`. -/
private theorem binFact_sound {width : Width} {sizes : List Nat} {op : BinOp} {ty : Scalar} :
    ∀ {lhs rhs : Nat} {lBound rBound : Option SizeLin} {v : Val},
      (∀ lb, lBound = some lb → lhs ≤ lb.eval sizes) →
        (∀ rb, rBound = some rb → rhs ≤ rb.eval sizes) →
        op.apply width ty lhs rhs = some v →
        FieldOk (SizeOk sizes) (.leaf (binFact op ty lBound rBound)) v := by
  intro lhs rhs lBound rBound v hL hR happ
  unfold binFact
  split
  · simp
  · rw [BinOp.apply_of_nat (by grind)] at happ
    have scalarResult {ok : Bool} {val : Nat} (hr : ty.result ok val = some v) :
      ok = true ∧ v = .scalar ty val := by
      unfold Scalar.result at hr
      split at hr <;> cases hr
      exact ⟨‹_›, rfl⟩
    cases op with
    | sub
    | div
    | shr =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases hl : lBound <;> simp only [FieldOk, SizeOk, Val.size]
      have ha := hL _ hl
      first
      | omega
      | exact Nat.le_trans (Nat.div_le_self lhs rhs) ha
      | simpa [Nat.shiftRight_eq_div_pow] using Nat.le_trans (Nat.div_le_self lhs (2 ^ rhs)) ha
    | mod =>
      obtain ⟨hok, rfl⟩ := scalarResult happ
      have hb0 : 0 < rhs := by grind
      exact
        sliceBoundOf_nat_ok (fun _ hm => Nat.le_trans (Nat.mod_le lhs rhs) (hL _ hm))
          (fun _ hm => Nat.le_trans (Nat.le_of_lt (Nat.mod_lt lhs hb0)) (hR _ hm))
    | band =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact
        sliceBoundOf_nat_ok (fun _ hm => Nat.le_trans Nat.and_le_left (hL _ hm))
          (fun _ hm => Nat.le_trans Nat.and_le_right (hR _ hm))
    | add
    | addW =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      cases hl : lBound <;> cases hr : rBound <;>
        simp only [FieldOk, SizeOk, Val.size, SizeLin.eval_add]
      have := hL _ hl
      have := hR _ hr
      have := Nat.mod_le (lhs + rhs) (ty.size width)
      omega
    | mul =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact mulBound_ok (Nat.le_refl _) hL hR
    | mulW =>
      obtain ⟨_, rfl⟩ := scalarResult happ
      exact mulBound_ok (Nat.mod_le _ _) hL hR
    | _ => simp

/-- Applying a unary operation to a bounded operand yields a value satisfying `unFact`. -/
private theorem unFact_sound {width : Width} {sizes : List Nat} {op : UnOp} {ty : Scalar} :
    ∀ {arg : Nat} {bound : Option SizeLin} {v : Val},
      (∀ ab, bound = some ab → arg ≤ ab.eval sizes) →
        op.apply width ty arg = some v → FieldOk (SizeOk sizes) (.leaf (unFact op ty bound)) v := by
  intro arg bound v hA happ
  cases op with
  | toU64
  | toU8
  | toUsize =>
    simp only [UnOp.apply] at happ
    try (split at happ <;> try contradiction)
    cases happ
    cases hb : bound <;> simp [unFact, Val.u64, Val.u8, Val.usize]
    exact hA _ hb
  | toU8W =>
    cases happ
    have hlt := Nat.mod_lt arg (by decide : 0 < 256)
    cases hb : bound <;> simp only [unFact]
    · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]
      omega
    · split
      · simpa [Val.u8, SizeOk, Val.size] using Nat.le_trans (Nat.mod_le arg 256) (hA _ hb)
      · simp only [FieldOk, SizeOk, Val.size, Val.u8, SizeLin.eval_ofNat]
        omega
  | conv target =>
    simp only [unFact]
    split
    · rename_i huns
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at huns
      simp only [UnOp.apply] at happ
      split at happ <;> cases happ
      cases hb : bound
      · simp
      · simp only [FieldOk, SizeOk, Val.size, Scalar.ofInt, Scalar.toInt, huns.1, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        rw [show (arg : Int) % (target.size width : Nat) = ((arg % target.size width : Nat) : Int)
            by omega,
          Int.toNat_natCast]
        exact Nat.le_trans (Nat.mod_le arg (target.size width)) (hA _ hb)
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
      (repeat' split) <;> try simp
      cases v with
      | agg vs =>
        simp only [FieldOk] at hok ⊢
        intro k hk w hw
        simp only [List.length_mapIdx] at hk
        simp only [List.getElem_mapIdx]
        (repeat' split) <;>
          first
          | exact hok k hk w hw
          | simp
      | _ => simp

/-- Evaluation context, argument sizes, tracking environment, and state satisfying
`FieldFactsHold`. This is a mix: `ctx`, `sizes`, `env`, and `st` are data, and `holds` is
proof. -/
private structure FieldRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime evaluation state -/
  st : State
  /-- field facts hold of `st.cells` under `SizeOk sizes` -/
  holds : FieldFactsHold (SizeOk sizes) env.ff st.cells

/-- A slice expression evaluates to a slice satisfying its `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_slice (fr : FieldRun) {sl : SliceArgs} {res : NormalResult}
    (ran :
      (Exp.slice sl.excl sl.place sl.lo sl.hi).eval fr.ctx fr.st =
        some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk fr.sizes)
      (fieldFactOf fr.env.info fr.env.ff (.slice sl.excl sl.place sl.lo sl.hi)) res.val := by
  simp only [Exp.eval] at ran
  split at ran <;> try contradiction
  rename_i path l h hres _ hiIs
  cases hget : fr.st.get path with
  | none => simp [hget] at ran
  | some
    cell =>
    have ⟨hLeHi, hLeCell⟩ : res.val.size ≤ h ∧ res.val.size ≤ cell.size := by
      rw [hget] at ran
      cases cell <;> simp only [reduceCtorEq] at ran <;> (split at ran <;> try contradiction) <;>
        ( simp only [Outcome.value, Option.some.injEq, Outcome.mk.injEq, Signal.normal.injEq] at ran
          rw [← ran.1]
          simp only [Val.size]
          omega)
    have hPlace := placeFieldFact_sound fr.holds hres hget
    simp only [fieldFactOf, sliceBoundOf]
    cases ha : (atomFieldFact fr.env.ff sl.hi).bound? <;>
      cases hb : (placeFieldFact fr.env.ff sl.place).bound? <;>
      simp only [FieldOk, SizeOk]
    · exact Nat.le_trans hLeCell (FieldOk.of_bound? hPlace hb)
    · exact Nat.le_trans hLeHi (atomFieldFact_evalScalar fr.holds ha hiIs)
    · split
      · exact Nat.le_trans hLeCell (FieldOk.of_bound? hPlace hb)
      · exact Nat.le_trans hLeHi (atomFieldFact_evalScalar fr.holds ha hiIs)

/-- Leaf expressions producing a normal value satisfy their `fieldFactOf` fact. -/
private theorem fieldFactOf_sound_leaf (fr : FieldRun) {e : Exp} {res : NormalResult}
    (hLeaf :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (ran : e.eval fr.ctx fr.st = some ⟨.normal res.val, res.after⟩) :
    FieldOk (SizeOk fr.sizes) (fieldFactOf fr.env.info fr.env.ff e) res.val := by
  obtain ⟨v, st'⟩ := res
  cases e with
  | atom _ =>
    obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact atomFieldFact_sound fr.holds found
  | bin op ty lhs rhs =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    obtain ⟨_, happ, heq⟩ := Option.map_eq_some_iff.mp ran
    cases heq
    exact
      binFact_sound (fun _ hb => atomFieldFact_evalScalar fr.holds hb ‹_›)
        (fun _ hb => atomFieldFact_evalScalar fr.holds hb ‹_›) happ
  | un op ty arg =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    obtain ⟨_, happ, heq⟩ := Option.map_eq_some_iff.mp ran
    cases heq
    exact unFact_sound (fun _ hb => atomFieldFact_evalScalar fr.holds hb ‹_›) happ
  | read _ =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    obtain ⟨_, hget, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact placeFieldFact_sound fr.holds ‹_› hget
  | len p =>
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    next path hres =>
      cases hget : fr.st.get path with
      | none => simp [hget] at ran
      | some cell =>
        have hok := placeFieldFact_sound fr.holds hres hget
        rw [hget] at ran
        cases cell <;> simp at ran <;> cases ran <;>
          cases hb : (placeFieldFact fr.env.ff p).bound? <;>
          simp only [fieldFactOf, hb, FieldOk, SizeOk, Val.size]
        all_goals exact FieldOk.of_bound? hok hb
  | slice excl p lo hi =>
    exact fieldFactOf_sound_slice fr (sl := ⟨excl, p, lo, hi⟩) (res := ⟨v, st'⟩) ran
  | mk ty args =>
    obtain ⟨_, hmap, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    cases ty with
    | arr _ _ => simp [fieldFactOf, SizeOk, Val.size, mapM_option_length hmap]
    | struct _ _ =>
      simp only [fieldFactOf, FieldOk]
      intro k hk w hw
      obtain ⟨a, ha, hwa⟩ := mapM_option_getElem? hmap hw
      simp only [List.length_map] at hk
      simpa [List.getElem_map,
        (by simpa [List.getElem?_eq_getElem hk] using ha : args[k] = a)] using
        atomFieldFact_sound fr.holds hwa
    | _ => simp [fieldFactOf]
  | _ =>
    first
    | exact False.elim hLeaf
    | simp [fieldFactOf]

/-! ## Loop step-bound helpers -/

/-- A loop runs at most `n` iterations when it has at most `n` to run, or when every iteration
that goes on to the next has a counter below `stop` and `n` reaches one past it. -/
private theorem Exp.iterate_steps_le {body : Nat → State → Option Outcome} {P : State → Prop}
    {per stop : Nat} :
    ∀ {count counter n : Nat} {st : State} {out : Outcome},
      (∀ i s o,
          counter ≤ i →
            i < counter + count →
            P s →
            body i s = some o →
            o.state.steps ≤ s.steps + per ∧
              (o.signal = .cont ∨ (∃ v, o.signal = .normal v) → P o.state ∧ i < stop)) →
        (count ≤ n ∨ (stop + 1 ≤ counter + n ∧ 0 < n)) →
        P st → Exp.iterate body count counter st = some out → out.state.steps ≤ st.steps + n * per
  | 0, _, _, _, _, _, _, _, ran => by
    cases ran
    exact Nat.le_add_right _ _
  | count + 1, counter, n, st, out, step, enough, holds, ran => by
    cases hb : body counter st with
    | none => simp [Exp.iterate, hb] at ran
    | some o =>
      obtain ⟨hle, hgoing⟩ := step counter st o (Nat.le_refl _) (by omega) holds hb
      have hpos : 0 < n := by omega
      have hmul : per ≤ n * per := Nat.le_mul_of_pos_left per hpos
      obtain ⟨sig, st'⟩ := o
      simp only [Exp.iterate, hb] at ran
      cases sig with
      | brk
      | ret _ =>
        cases ran
        dsimp only at hle ⊢
        omega
      | cont
      | normal _ =>
        obtain ⟨hP', hltStop⟩ := hgoing (by simp)
        have ih :=
          Exp.iterate_steps_le (n := n - 1) (fun i s o h1 h2 => step i s o (by omega) (by omega))
            (by omega) hP' ran
        have : (n - 1) * per + per = n * per := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
        dsimp only at hle ih
        omega

/-- A variable is a scalar of a type exactly when its cell holds a scalar of that type. -/
private theorem Atom.evalScalar_var {width : Width} {cells : List Val} {ty : Scalar} {i n : Nat} :
    Atom.evalScalar width cells ty (.var i) = some n ↔ cells[i]? = some (.scalar ty n) := by
  cases h : cells[i]? with
  | none => simp [Atom.evalScalar, Atom.eval, h]
  | some v => cases v <;> simp [Atom.evalScalar, Atom.eval, h, eq_comm]

/-- A guarded iteration that continues past its snapshot comparison has both the snapshot cell and
the counter cell holding scalars of the same type with `counter < snap`. This is proof-only
evidence. -/
private structure GuardHit (snapshot : Nat) (cells : List Val) (snap counter : Nat) : Prop where
  /-- both the snapshot cell and the counter cell hold scalars of some type `ty` -/
  cells :
    ∃ ty, cells[snapshot + 1]? = some (.scalar ty snap) ∧ cells[0]? = some (.scalar ty counter)
  /-- the counter is strictly below the snapshot -/
  lt : counter < snap

/-- A body recognised by `guardSnapshot?` that goes on to the next iteration found its counter
below the snapshot. -/
private theorem guard_continues {ctx : Ctx} {body : Exp} {snapshot : Nat} :
    ∀ {st : State} {out : Outcome},
      guardSnapshot? body = some snapshot →
        body.eval ctx st = some out →
        (out.signal = .cont ∨ ∃ v, out.signal = .normal v) →
        ∃ snap i, GuardHit snapshot st.cells snap i := by
  intro st out hGuard ran going
  unfold guardSnapshot? at hGuard
  split at hGuard <;> try contradiction
  rename_i ty _ _
  split at hGuard <;> try contradiction
  cases hGuard
  have unsigned : ty.signed = false := by cases ty <;> simp_all [Scalar.signed]
  cases snap : Atom.evalScalar ctx.width st.cells ty (.var (snapshot + 1)) <;>
    cases counter : Atom.evalScalar ctx.width st.cells ty (.var 0) <;>
    simp only [Exp.eval, State.tick, State.push, snap, counter, reduceCtorEq] at ran
  rename_i a b
  refine
    ⟨a, b, ⟨ty, Atom.evalScalar_var.mp snap, Atom.evalScalar_var.mp counter⟩,
      Nat.lt_of_not_le fun le => ?_⟩
  simp only [BinOp.apply, unsigned, Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinOp.applyNat,
    Val.bool, Atom.evalScalar, Atom.eval, le, Outcome.value, Outcome.pop, Option.map_some,
    List.getElem?_cons_zero, decide_true, Option.some.injEq] at ran
  rw [← ran] at going
  rcases going with h | ⟨_, h⟩ <;> cases h

private theorem FieldFact.bound?_eq_some {ff : FieldFacts} {j : Nat} {b : SizeLin}
    (h : (ff.getD j (.leaf none)).bound? = some b) : ff[j]? = some (.leaf (some b)) := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hf : ff[j]? with
  | none => simp [hf, FieldFact.bound?] at h
  | some f =>
    cases f with
    | fields _ => simp [hf, FieldFact.bound?] at h
    | leaf ob =>
      cases ob <;> simp [hf, FieldFact.bound?] at h
      simp [h]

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

/-- A loop's step count stays within `loopBoundOf` given counted, variable-bound, guarded, and
static-limit bounds. -/
private theorem loopBoundOf_le {sizes : List Nat} {hiBound guarded : Option SizeLin}
    {limit lo hi s0 s1 : Nat} {bodyBound : SizeLin} :
    hi - lo ≤ limit →
      (∀ n, hi - lo ≤ n → s1 ≤ s0 + 1 + n * bodyBound.eval sizes) →
      (∀ k, hiBound = some k → hi ≤ k.eval sizes) →
      (∀ k, guarded = some k → s1 ≤ s0 + 1 + (k.eval sizes + 1) * bodyBound.eval sizes) →
      s1 ≤ s0 + (loopBoundOf hiBound guarded limit bodyBound).eval sizes := by
  intro fits counted hiVal byGuard
  have byLimit : s1 ≤ s0 + (SizeLin.plus 1 (.scale limit bodyBound)).eval sizes := by
    have := counted limit fits
    simp only [SizeLin.eval_plus, SizeLin.eval_scale]
    omega
  unfold loopBoundOf
  cases hbc : bodyBound.isConst <;> cases hhi : hiBound
  · cases hgd : guarded
    · exact byLimit
    · rename_i k
      dsimp only
      split
      · have stopped := byGuard k hgd
        rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp ‹_›).1] at stopped
        simp only [SizeLin.eval_plus, SizeLin.eval_scale]
        omega
      · exact byLimit
  · rename_i k
    dsimp only
    split
    · have hsz := hiVal k hhi
      rw [SizeLin.eval_isConst (Bool.and_eq_true _ _ |>.mp ‹_›).1] at hsz
      have := counted k.const (Nat.le_trans (Nat.sub_le hi lo) hsz)
      simp only [SizeLin.eval_plus, SizeLin.eval_scale]
      omega
    · exact byLimit
  · cases hgd : guarded
    · exact byLimit
    · rename_i k
      have stopped := byGuard k hgd
      simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst hbc, Nat.add_mul,
        Nat.one_mul, Nat.mul_comm bodyBound.const] at stopped ⊢
      omega
  · rename_i k
    have := counted _ (Nat.le_trans (Nat.sub_le hi lo) (hiVal k hhi))
    simp only [SizeLin.eval_plus, SizeLin.eval_scale, SizeLin.eval_isConst hbc,
      Nat.mul_comm bodyBound.const] at this ⊢
    omega

/-! ## Joint Writer-Monoid Hoare Theorem -/

/-- Joint writer-monoid Hoare postcondition for evaluating `e` from `st` to `out` under tracking
environment `env` and leaf predicate `ok`: conditional preservation under `keepsField`, plus (when
`ok = SizeOk sizes`) both the `sizedField` step bound and `fieldFactOf` normal-result soundness.
This is proof-only evidence. -/
private structure CostPost (ok : SizeLin → Val → Prop) (env : TrackEnv) (e : Exp) (st : State)
    (out : Outcome) : Prop where
  /-- when `e.keepsField` succeeds, field facts, cell length, and reference tags are preserved -/
  keeps : e.keepsField env.info env.ff = true → StatePreserved ok env st out.state
  /-- when `ok = SizeOk sizes`, steps stay within `sizedField` and normal results satisfy
  `fieldFactOf` -/
  sized :
    ∀ sizes,
      ok = SizeOk sizes →
        out.state.steps ≤ st.steps + (e.sizedField env.info env.ff).eval sizes ∧
          (∀ v, out.signal = .normal v → FieldOk (SizeOk sizes) (fieldFactOf env.info env.ff e) v)

/-- Any indexed arm's `sizedField` bound is bounded by the arm list's joined `sizedField` bound. -/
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

/-- The surviving `afterPair` environment holds after evaluating `e`, derived directly from its
Hoare induction hypothesis. -/
private theorem afterPair_of_ih {ok : SizeLin → Val → Prop} {env : TrackEnv} {e : Exp} :
    ∀ {st : State} {out : Outcome},
      (∀ env', EnvHolds ok env' st.cells → CostPost ok env' e st out) →
        EnvHolds ok env st.cells → EnvHolds ok (env.after e) out.state.cells := by
  intro st out ih hEnv
  have spec := afterPair_spec env e
  rcases spec.keepsOrNil with hk | hnil
  · exact ((ih (env.after e) (hEnv.mono spec.le)).keeps hk).holds
  · rw [hnil]
    exact EnvHolds.nil ok _

/-- Pushing the normal result of `bound` satisfies `env.letEnv bound body`, derived directly from
`bound`'s Hoare induction hypothesis. -/
private theorem letIn_env_of_ih {ctx : Ctx} {sizes : List Nat} {env : TrackEnv} {bound body : Exp} :
    ∀ {st st1 : State} {v : Val},
      (∀ env',
          EnvHolds (SizeOk sizes) env' st.tick.cells →
            CostPost (SizeOk sizes) env' bound st.tick ⟨.normal v, st1⟩) →
        EnvHolds (SizeOk sizes) env st.cells →
        bound.eval ctx st.tick = some ⟨.normal v, st1⟩ →
        EnvHolds (SizeOk sizes) (env.letEnv bound body) (st1.push v).cells := by
  intro st st1 v ihB hEnv hB
  have hAfter := afterPair_of_ih ihB hEnv
  have hbf := ((ihB env hEnv).sized sizes rfl).2 v rfl
  have hRef :
    RefInfoOk (env.after bound) st1.cells.length (letRefInfo env.info env.ff bound) v := by
    cases hri : letRefInfo env.info env.ff bound with
    | unknown => trivial
    | safeRef
    | localArr =>
      have hleaf : bound.keepsField env.info env.ff = true := by
        cases bound <;>
          first
          | rfl
          | simp [letRefInfo] at hri
      have hap : env.after bound = env := by simp [TrackEnv.after, afterPair, hleaf]
      rw [hap, ← hri]
      exact letRefInfo_holds (st := st.tick) hEnv.refs ((ihB env hEnv).keeps hleaf).len hB
  exact hAfter.push (keepBoundFact_sound hbf) hRef

/-- Static and runtime context for one loop evaluation in `Exp.eval_costHoare`. This is a mix:
the loop parameters and runtime bounds are data, and `holds`, `hiEval`, and `fits` are proof. -/
private structure LoopCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- argument sizes at function entry -/
  sizes : List Nat
  /-- tracking environment before the loop -/
  env : TrackEnv
  /-- runtime state before the loop -/
  st : State
  /-- scalar type of the loop counter -/
  ty : Scalar
  /-- upper-bound atom of the loop -/
  hi : Atom
  /-- static iteration limit -/
  limit : Nat
  /-- loop body expression -/
  body : Exp
  /-- runtime lower bound -/
  loVal : Nat
  /-- runtime upper bound -/
  hiVal : Nat
  /-- the tracking environment holds before the loop -/
  holds : EnvHolds (SizeOk sizes) env st.cells
  /-- the upper-bound atom evaluates to `hiVal` -/
  hiEval : hi.evalScalar ctx.width st.cells ty = some hiVal
  /-- the iteration count stays within `limit` -/
  fits : hiVal - loVal ≤ limit

/-- The surviving tracking environment inside the body of `lc`. -/
private abbrev LoopCtx.post (lc : LoopCtx) : TrackEnv :=
  lc.env.pushNone.after lc.body

/-- One iteration step of `lc`, pushing the counter, evaluating the body, and popping. -/
private def LoopCtx.step (lc : LoopCtx) (i : Nat) (s : State) : Option Outcome :=
  (lc.body.eval lc.ctx (s.push (.scalar lc.ty i))).map Outcome.pop

/-- The Hoare induction hypothesis for the body of `lc`. -/
private def LoopCtx.BodyIH (lc : LoopCtx) : Prop :=
  ∀ {s o},
    lc.body.eval lc.ctx s = some o →
      ∀ env', EnvHolds (SizeOk lc.sizes) env' s.cells → CostPost (SizeOk lc.sizes) env' lc.body s o

/-- The loop invariant maintained across iterations of `lc`, requiring that both the `afterPair`
tail environment and any guarded snapshot bound survive every iteration. -/
private def LoopInv (lc : LoopCtx) (s : State) : Prop :=
  EnvHolds (SizeOk lc.sizes) lc.post.tail s.cells ∧
    ∀ snapshot b,
      (lc.env.ff.getD snapshot (.leaf none)).bound? = some b →
        lc.body.keepsField (.unknown :: lc.env.info) (.leaf none :: onlyFieldFact snapshot b) =
          true →
        EnvHolds (SizeOk lc.sizes) ⟨lc.env.info, onlyFieldFact snapshot b⟩ s.cells

/-- One loop body run preserves the `afterPair` tracking environment across pushing and popping
the loop counter. -/
private theorem loop_step_post (lc : LoopCtx) (ih : lc.BodyIH) :
    ∀ {i : Nat} {s : State} {o' : Outcome},
      EnvHolds (SizeOk lc.sizes) lc.post.tail s.cells →
        lc.body.eval lc.ctx (s.push (.scalar lc.ty i)) = some o' →
        EnvHolds (SizeOk lc.sizes) lc.post (s.push (.scalar lc.ty i)).cells ∧
          EnvHolds (SizeOk lc.sizes) lc.post.tail o'.pop.state.cells := by
  intro i s o' inv ranBody
  have spec := afterPair_spec lc.env.pushNone lc.body
  have hInfo := spec.infoEq
  have hffLe := spec.ffLe
  have hLen := spec.lenEq
  have hKeeps := spec.keepsOrNil
  clear spec
  dsimp only [LoopCtx.post, TrackEnv.after, TrackEnv.pushNone, TrackEnv.push, TrackEnv.tail] at *
  generalize afterPair (.unknown :: lc.env.info) (.leaf none :: lc.env.ff) lc.body = p at *
  obtain ⟨p1, p2⟩ := p
  cases p2 with
  | nil =>
    have hp1 : p1 = [] := hLen.elim id fun eq => by simp at eq
    subst hp1
    exact ⟨EnvHolds.nil _ _, EnvHolds.nil _ _⟩
  | cons f0
    ff1 =>
    have hf0 : f0 = .leaf none := (hffLe 0 f0 rfl).elim id fun eq => (Option.some.inj eq).symm
    subst hf0
    have hkb := hKeeps.elim id fun hnil => by cases hnil
    rcases hInfo with rfl | rfl
    · have hBody :
        EnvHolds (SizeOk lc.sizes) ⟨.unknown :: lc.env.info, .leaf none :: ff1⟩
          (s.push (.scalar lc.ty i)).cells :=
        EnvHolds.pushNone (env := ⟨lc.env.info, ff1⟩) inv _
      have pr := (ih ranBody _ hBody).keeps hkb
      exact ⟨hBody, (pr.pop (env := ⟨lc.env.info, ff1⟩) inv.refs).holds⟩
    · have hBody :
        EnvHolds (SizeOk lc.sizes) ⟨[], .leaf none :: ff1⟩ (s.push (.scalar lc.ty i)).cells :=
        ⟨inv.facts.push_none _, fun _ _ _ => trivial⟩
      exact ⟨hBody, ((ih ranBody _ hBody).keeps hkb).holds.facts.tail, fun _ _ _ => trivial⟩

/-- One loop iteration from a state satisfying `LoopInv` preserves `LoopInv` and advances steps by
at most the body bound. -/
private theorem loop_step_once (lc : LoopCtx) (ih : lc.BodyIH) :
    ∀ {i : Nat} {s : State} {o : Outcome},
      LoopInv lc s →
        lc.step i s = some o →
        o.state.steps ≤ s.steps + (lc.body.sizedField lc.post.info lc.post.ff).eval lc.sizes ∧
          LoopInv lc o.state := by
  intro i s o inv ranOnce
  obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
  have hPost := loop_step_post lc ih inv.1 ranBody
  have hle := ((ih ranBody lc.post hPost.1).sized lc.sizes rfl).1
  simp only [Outcome.pop, State.pop, State.push] at hle ⊢
  refine ⟨hle, hPost.2, fun snapshot b hb keeps => ?_⟩
  have hSnap := inv.2 snapshot b hb keeps
  exact
    ((ih ranBody (⟨lc.env.info, onlyFieldFact snapshot b⟩ : TrackEnv).pushNone
                (hSnap.pushNone _)).keeps
            keeps).pop
        hSnap.refs |>.holds

/-- A guarded loop stops after at most `k + 1` iterations when `guardedBoundField` yields `k`. -/
private theorem loop_guarded_steps {lc : LoopCtx} (ih : lc.BodyIH) :
    ∀ {out : Outcome} {k : SizeLin},
      LoopInv lc lc.st.tick →
        guardedBoundField lc.env.info lc.env.ff lc.body = some k →
        Exp.iterate lc.step (lc.hiVal - lc.loVal) lc.loVal lc.st.tick = some out →
        out.state.steps ≤
          lc.st.steps + 1 +
            (k.eval lc.sizes + 1) * (lc.body.sizedField lc.post.info lc.post.ff).eval lc.sizes := by
  intro out k initP guarded ran
  obtain ⟨snapshot, isGuard, hRest⟩ := Option.bind_eq_some_iff.mp guarded
  obtain ⟨b, hb, hGuard⟩ := Option.bind_eq_some_iff.mp hRest
  split at hGuard <;> cases hGuard
  rename_i keeps
  refine
    Exp.iterate_steps_le (P := LoopInv lc) (stop := k.eval lc.sizes)
      (fun i s o _ _ inv ranOnce => by
        obtain ⟨le, inv'⟩ := loop_step_once lc ih inv ranOnce
        refine ⟨le, fun going => ⟨inv', ?_⟩⟩
        obtain ⟨oBody, ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
        obtain ⟨snap, i', hit⟩ := guard_continues isGuard ranBody going
        obtain ⟨_, isSnap, isCounter⟩ := hit.cells
        have hlt := hit.lt
        simp only [State.push, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Val.scalar.injEq] at isSnap isCounter
        obtain ⟨-, rfl⟩ := isCounter
        have hsnap :=
          (inv.2 snapshot k hb keeps).facts snapshot (.leaf (some k)) _ (by simp [onlyFieldFact])
            isSnap
        simp only [FieldOk, SizeOk, Val.size] at hsnap
        omega)
      (.inr ⟨by omega, by omega⟩) initP ran

/-- A loop's steps stay within `loopBoundOf` under its `sizedField` environment. -/
private theorem loop_steps_sizedField {lc : LoopCtx} (ih : lc.BodyIH) :
    ∀ {out : Outcome},
      Exp.iterate lc.step (lc.hiVal - lc.loVal) lc.loVal lc.st.tick = some out →
        out.state.steps ≤
          lc.st.steps +
            (loopBoundOf
                  (match lc.hi with
                  | .var j => (lc.env.ff.getD j (.leaf none)).bound?
                  | _ => none)
                  (guardedBoundField lc.env.info lc.env.ff lc.body) lc.limit
                  (lc.body.sizedField lc.post.info lc.post.ff)).eval
              lc.sizes := by
  intro out ran
  have spec := afterPair_spec lc.env.pushNone lc.body
  have hTailLe : lc.post.tail.Le lc.env := by
    have hinfo := spec.infoEq
    have hff := spec.ffLe
    dsimp only [TrackEnv.Le, LoopCtx.post, TrackEnv.after, TrackEnv.pushNone, TrackEnv.push,
      TrackEnv.tail] at hinfo hff ⊢
    refine ⟨hinfo.elim (fun h _ => .inr (by simp [h])) (fun h _ => .inl (by simp [h])), ?_⟩
    cases hp2 : (afterPair (.unknown :: lc.env.info) (.leaf none :: lc.env.ff) lc.body).2 with
    | nil => exact fun _ _ h => by simp at h
    | cons _ _ =>
      exact fun i f' hf' => by simpa [hp2] using hff (i + 1) f' (by simpa [hp2] using hf')
  have initP : LoopInv lc lc.st.tick :=
    ⟨lc.holds.mono hTailLe, fun snapshot b hb _ =>
      lc.holds.mono (env' := ⟨lc.env.info, onlyFieldFact snapshot b⟩) (env := lc.env)
        ⟨fun _ => .inr rfl, FieldFactsLe.of_onlyFieldFact hb⟩⟩
  refine
    loopBoundOf_le lc.fits
      (fun n le =>
        Exp.iterate_steps_le (P := LoopInv lc) (stop := lc.loVal + (lc.hiVal - lc.loVal))
          (fun i s o _ hi' inv ranOnce =>
            let ⟨le', keeps⟩ := loop_step_once lc ih inv ranOnce
            ⟨le', fun _ => ⟨keeps, hi'⟩⟩)
          (.inl le) initP ran)
      (fun k known => by
        have hHi := lc.hiEval
        cases hhi : lc.hi with
        | var j =>
          rw [hhi] at known hHi
          exact
            FieldOk.of_bound?
              (lc.holds.facts j _ _ (FieldFact.bound?_eq_some known) (Atom.evalScalar_var.mp hHi))
              rfl
        | _ => simp [hhi] at known)
      (fun k guarded => loop_guarded_steps ih initP guarded ran)

/-- Shared evaluation context, leaf predicate, tracking environment, and state satisfying
`EnvHolds` for `CostPost` combinators. This is a mix: `ctx`, `ok`, `env`, and `st` are data, and
`holds` is proof. -/
private structure CostCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- predicate interpreting each leaf size bound -/
  ok : SizeLin → Val → Prop
  /-- static tracking environment -/
  env : TrackEnv
  /-- runtime state before evaluation -/
  st : State
  /-- the tracking environment holds of `st.cells` -/
  holds : EnvHolds ok env st.cells

/-- Parameters and bound-expression evaluation for `CostPost.letIn`. This is a mix: `ty`,
`bound`, `body`, and `res` are data, and `evalB` is proof. -/
private structure LetStep (c : CostCtx) where
  /-- declared type of the `let`-bound variable -/
  ty : Ty
  /-- bound expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- normal result of evaluating `bound` -/
  res : NormalResult
  /-- `bound` evaluates normally from `c.st.tick` to `res` -/
  evalB : bound.eval c.ctx c.st.tick = some ⟨.normal res.val, res.after⟩

/-- Loop parameters, runtime bounds, and iteration result for `CostPost.loop`. This is a mix:
`lp`, `loVal`, `hiVal`, and `out` are data, and `hiEval`, `fits`, and `iter` are proof. -/
private structure LoopStep (c : CostCtx) where
  /-- static loop expression arguments -/
  lp : LoopArgs
  /-- runtime lower bound -/
  loVal : Nat
  /-- runtime upper bound -/
  hiVal : Nat
  /-- outcome produced by iterating the loop -/
  out : Outcome
  /-- the upper-bound atom evaluates to `hiVal` -/
  hiEval : lp.hi.evalScalar c.ctx.width c.st.cells lp.ty = some hiVal
  /-- the iteration count stays within `lp.limit` -/
  fits : hiVal - loVal ≤ lp.limit
  /-- iterating the body yields `out` -/
  iter :
    Exp.iterate (fun i s => (lp.body.eval c.ctx (s.push (.scalar lp.ty i))).map Outcome.pop)
        (hiVal - loVal) loVal c.st.tick =
      some out

/-- Place resolution and write evidence for `CostPost.assign`. This is a mix: `place`, `rhs`,
`res`, `path`, and `st2` are data, and `resolved` and `written` are proof. -/
private structure AssignStep (c : CostCtx) where
  /-- target place of the assignment -/
  place : Place
  /-- right-hand side expression -/
  rhs : Exp
  /-- normal result of evaluating `rhs` -/
  res : NormalResult
  /-- resolved path of `place` in `res.after` -/
  path : Path
  /-- state produced by writing `res.val` to `path` -/
  st2 : State
  /-- `place` resolves to `path` -/
  resolved : place.resolve c.ctx.width res.after = some path
  /-- writing `res.val` at `path` yields `st2` -/
  written : res.after.set path res.val = some st2

/-- Matched arm evidence for `CostPost.matchEnum`. This is a mix: `scrut`, `arms`, `tag`,
`payload`, and `arm` are data, and `atArm` is proof. -/
private structure MatchStep where
  /-- scrutinee place -/
  scrut : Place
  /-- match arms -/
  arms : ExpList
  /-- matched variant tag -/
  tag : Nat
  /-- payload value extracted from the enum -/
  payload : Val
  /-- arm expression at index `tag` -/
  arm : Exp
  /-- `arm` is the `tag`-th arm of `arms` -/
  atArm : arms.armAt tag = some arm

/-- Matched case evidence for `CostPost.switchCase`. This is a mix: `scrut`, `cases`, `arms`,
`dflt`, `k`, and `arm` are data, and `atArm` is proof. -/
private structure SwitchStep where
  /-- scrutinee atom -/
  scrut : Atom
  /-- case values -/
  cases : List Nat
  /-- case arm expressions -/
  arms : ExpList
  /-- default arm expression -/
  dflt : Exp
  /-- matched arm index -/
  k : Nat
  /-- arm expression at index `k` -/
  arm : Exp
  /-- `arm` is the `k`-th arm of `arms` -/
  atArm : arms.armAt k = some arm

/-- Combinator for early-exit or ticked sub-expressions in `Exp.eval_costHoare`. -/
private theorem CostPost.ofTick {ok : SizeLin → Val → Prop} {env : TrackEnv} {sub e : Exp} :
    ∀ {st : State} {out : Outcome},
      CostPost ok env sub st.tick out →
        (e.keepsField env.info env.ff = true → sub.keepsField env.info env.ff = true) →
        (∀ sizes,
          (sub.sizedField env.info env.ff).eval sizes + 1 ≤
            (e.sizedField env.info env.ff).eval sizes) →
        (∀ {sizes v},
          ok = SizeOk sizes →
            out.signal = .normal v →
            FieldOk (SizeOk sizes) (fieldFactOf env.info env.ff sub) v →
            FieldOk (SizeOk sizes) (fieldFactOf env.info env.ff e) v) →
        CostPost ok env e st out := by
  intro st out hSub hk hStep hFact
  refine ⟨fun keeps => (hSub.keeps (hk keeps)).tick, fun sizes hok => ?_⟩
  have ⟨hs, hf⟩ := hSub.sized sizes hok
  have hle := hStep sizes
  simp only [State.tick] at hs
  exact ⟨by omega, fun v hNorm => hFact hok hNorm (hf v hNorm)⟩

/-- Combinator for normal `letIn` in `Exp.eval_costHoare`. -/
private theorem CostPost.letIn (c : CostCtx) (step : LetStep c) {o : Outcome}
    (ihB :
      ∀ env',
        EnvHolds c.ok env' c.st.tick.cells →
          CostPost c.ok env' step.bound c.st.tick ⟨.normal step.res.val, step.res.after⟩)
    (ihBody :
      ∀ env',
        EnvHolds c.ok env' (step.res.after.push step.res.val).cells →
          CostPost c.ok env' step.body (step.res.after.push step.res.val) o) :
    CostPost c.ok c.env (.letIn step.ty step.bound step.body) c.st o.pop := by
  refine ⟨fun keeps => ?_, fun sizes hok => ?_⟩
  · have hk := Bool.and_eq_true _ _ |>.mp keeps
    have p1 := ((ihB c.env c.holds).keeps hk.1).tick
    have hR0 := letRefInfo_holds (st := c.st.tick) c.holds.refs p1.len step.evalB
    have p2 := (ihBody (c.env.push _ (.leaf none)) (p1.holds.push (by simp) hR0)).keeps hk.2
    exact p1.trans (p2.pop p1.holds.refs)
  · cases c with
    | mk ctx ok env st hEnv =>
      subst hok
      have hPush := letIn_env_of_ih (body := step.body) ihB hEnv step.evalB
      have h1 := ((ihB env hEnv).sized sizes rfl).1
      have ⟨h2, hFact⟩ := (ihBody (env.letEnv step.bound step.body) hPush).sized sizes rfl
      simp only [Outcome.pop, State.pop, State.push, State.tick, Exp.sizedField, SizeLin.eval_plus,
        SizeLin.eval_add] at h1 h2 ⊢
      exact ⟨by omega, fun v' hNorm => by simpa [fieldFactOf, letFieldFact] using hFact v' hNorm⟩

/-- Combinator for normal `seq` in `Exp.eval_costHoare`. -/
private theorem CostPost.seq (c : CostCtx) {first second : Exp} {res : NormalResult} {out : Outcome}
    (ih1 :
      ∀ env',
        EnvHolds c.ok env' c.st.tick.cells →
          CostPost c.ok env' first c.st.tick ⟨.normal res.val, res.after⟩)
    (ih2 : ∀ env', EnvHolds c.ok env' res.after.cells → CostPost c.ok env' second res.after out) :
    CostPost c.ok c.env (.seq first second) c.st out := by
  refine ⟨fun keeps => ?_, fun sizes hok => ?_⟩
  · have hk := Bool.and_eq_true _ _ |>.mp keeps
    have p1 := ((ih1 c.env c.holds).keeps hk.1).tick
    exact p1.trans ((ih2 c.env p1.holds).keeps hk.2)
  · cases c with
    | mk ctx ok env st hEnv =>
      subst hok
      have hAfter := afterPair_of_ih ih1 hEnv
      have h1 := ((ih1 env hEnv).sized sizes rfl).1
      have ⟨h2, hFact⟩ := (ih2 (env.after first) hAfter).sized sizes rfl
      simp only [State.tick, Exp.sizedField, SizeLin.eval_plus, SizeLin.eval_add] at h1 h2 ⊢
      exact ⟨by omega, fun v' hNorm => by simpa [fieldFactOf] using hFact v' hNorm⟩

/-- Combinator for loops in `Exp.eval_costHoare`. -/
private theorem CostPost.loop (c : CostCtx) (step : LoopStep c)
    (ih :
      ∀ {s o},
        step.lp.body.eval c.ctx s = some o →
          ∀ env', EnvHolds c.ok env' s.cells → CostPost c.ok env' step.lp.body s o) :
    CostPost c.ok c.env (.loop step.lp.ty step.lp.lo step.lp.hi step.lp.limit step.lp.body) c.st
      step.out := by
  refine ⟨fun keeps => ?_, fun sizes hok => ?_⟩
  · refine
      (Exp.iterate_inv
          (IterateSpec.ofState (P := fun s => StatePreserved c.ok c.env c.st.tick s) ?_) (st :=
          c.st.tick) (.refl c.holds) step.iter).tick
    intro i s o inv ranIter
    obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranIter
    exact
      inv.trans
        (((ih ranBody c.env.pushNone (inv.holds.pushNone _)).keeps keeps).pop inv.holds.refs)
  · cases c with
    | mk ctx ok env st hEnv =>
      subst hok
      exact
        ⟨loop_steps_sizedField (lc :=
            ⟨ctx, sizes, env, st, step.lp.ty, step.lp.hi, step.lp.limit, step.lp.body, step.loVal,
              step.hiVal, hEnv, step.hiEval, step.fits⟩)
            ih step.iter,
          fun _ _ => by simp [fieldFactOf]⟩

/-- Combinator for leaf expressions in `Exp.eval_costHoare`. -/
private theorem CostPost.leaf (c : CostCtx) {e : Exp} {out : Outcome}
    (hLeaf :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (h : e.eval c.ctx c.st = some out) : CostPost c.ok c.env e c.st out := by
  have heq := (Exp.eval_leaf hLeaf h).1
  refine
    ⟨fun _ => ⟨by simpa [heq] using c.holds, by rw [heq], fun _ _ => by rw [heq]⟩, fun sizes hok =>
      ?_⟩
  cases c with
  | mk ctx ok env st hEnv =>
    subst hok
    refine ⟨?_, fun v hNorm => ?_⟩
    · cases e <;>
        first
        | exact False.elim hLeaf
        | simpa [Exp.sizedField, SizeLin.eval_ofNat] using (Exp.eval_leaf hLeaf h).2.2
    · obtain ⟨sig, st'⟩ := out
      cases hNorm
      exact fieldFactOf_sound_leaf ⟨ctx, sizes, env, st, hEnv.facts⟩ (res := ⟨v, st'⟩) hLeaf h

/-- Combinator for normal assignments in `Exp.eval_costHoare`. -/
private theorem CostPost.assign (c : CostCtx) (okSet : PartsKeep c.ok) (step : AssignStep c)
    (hR : CostPost c.ok c.env step.rhs c.st.tick ⟨.normal step.res.val, step.res.after⟩) :
    CostPost c.ok c.env (.assign step.place step.rhs) c.st (.value .unit step.st2) := by
  refine ⟨fun keeps => ?_, fun sizes hok => ?_⟩
  · have hk := Bool.and_eq_true _ _ |>.mp keeps
    have p1 := (hR.keeps hk.2).tick
    exact
      p1.trans
        (p1.holds.set okSet step.written
          (placeKeepsField_resolve p1.holds.refs hk.1 step.resolved _))
  · cases c with
    | mk ctx ok env st hEnv =>
      subst hok
      have h1 := (hR.sized sizes rfl).1
      simp only [State.tick, Exp.sizedField, SizeLin.eval_plus, Outcome.value,
        State.set_steps step.written] at h1 ⊢
      exact ⟨by omega, fun _ _ => by simp [fieldFactOf]⟩

/-- Combinator for enum matching in `Exp.eval_costHoare`. -/
private theorem CostPost.matchEnum (c : CostCtx) (step : MatchStep) {o : Outcome}
    (hArm : CostPost c.ok c.env.pushNone step.arm (c.st.tick.push step.payload) o) :
    CostPost c.ok c.env (.matchEnum step.scrut step.arms) c.st o.pop := by
  refine ⟨fun keeps => ?_, fun sizes hok => ?_⟩
  · have hk := ExpList.all_of_armAt (fs := ExpList.keepsField _ _) (fun _ _ => rfl) step.atArm keeps
    exact ((hArm.keeps hk).pop (st := c.st.tick) c.holds.refs).tick
  · cases c with
    | mk ctx ok env st hEnv =>
      subst hok
      have hs := (hArm.sized sizes rfl).1
      have hle :=
        ExpList.sizedField_le_of_armAt (info := .unknown :: env.info) (ff := .leaf none :: env.ff)
          (sizes := sizes) step.atArm
      simp only [Outcome.pop, State.pop, State.push, State.tick, Exp.sizedField,
        SizeLin.eval_plus] at hs ⊢
      exact ⟨by omega, fun _ _ => by simp [fieldFactOf]⟩

/-- Combinator for a matched switch arm in `Exp.eval_costHoare`. -/
private theorem CostPost.switchCase (c : CostCtx) (step : SwitchStep) {out : Outcome}
    (hArm : CostPost c.ok c.env step.arm c.st.tick out) :
    CostPost c.ok c.env (.switch step.scrut step.cases step.arms step.dflt) c.st out :=
  hArm.ofTick
    (fun k' =>
      ExpList.all_of_armAt (fs := ExpList.keepsField _ _) (fun _ _ => rfl) step.atArm
        (Bool.and_eq_true _ _ |>.mp k').1)
    (fun s => by
      have h1 :=
        ExpList.sizedField_le_of_armAt (info := c.env.info) (ff := c.env.ff) (sizes := s) step.atArm
      have h2 :=
        SizeLin.le_eval_join (step.arms.sizedField c.env.info c.env.ff)
          (step.dflt.sizedField c.env.info c.env.ff) s
      simp only [Exp.sizedField, SizeLin.eval_plus]
      omega)
    (fun _ _ _ => by simp [fieldFactOf])

attribute [local simp] Outcome.pop State.pop State.push State.tick Outcome.value Exp.sizedField
    SizeLin.eval_plus SizeLin.eval_add SizeLin.eval_ofNat in
/-- Joint writer-monoid Hoare theorem over `Exp.eval`: a single structural induction establishes
both conditional preservation (`keepsField`), step bounds (`sizedField`), and normal-value field
facts (`fieldFactOf`). -/
private theorem Exp.eval_costHoare (ctx : Ctx) {ok : SizeLin → Val → Prop} (okSet : PartsKeep ok) :
    ∀ {e : Exp} {st : State} {out : Outcome},
      e.eval ctx st = some out →
        ∀ env : TrackEnv, EnvHolds ok env st.cells → CostPost ok env e st out := by
  intro e st out ran
  have addLeft {a b : SizeLin} {s : List Nat} :
    a.eval s + 1 ≤ (SizeLin.plus 1 (.add a b)).eval s := by
    simp
    omega
  have joinSide {a b : SizeLin} {s : List Nat} (left : Bool) :
    (if left then a else b).eval s + 1 ≤ (SizeLin.plus 1 (.join a b)).eval s := by
    have := SizeLin.le_eval_join a b s
    cases left <;> simp <;> omega
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ env : TrackEnv, EnvHolds ok env st.cells → CostPost ok env e st out)
      { leaf := fun hLeaf h env hEnv => CostPost.leaf ⟨ctx, ok, env, _, hEnv⟩ hLeaf h
        call := fun hv _ _ hw env hEnv =>
          ⟨fun keeps =>
              let p :=
              State.writeBack_safe okSet hEnv
                (fun _ _ => safeArgs_of_callKeeps hEnv.refs ⟨_, _, _, keeps, hv⟩) hw
              ⟨p.holds, p.len, p.safeEq⟩,
            fun _ _ => ⟨by simp, fun _ _ => by simp [fieldFactOf]⟩⟩
        letIn := fun {ty bound body st' v st1 _} ihB ihBody hB hBody env hEnv =>
          CostPost.letIn ⟨ctx, ok, env, st', hEnv⟩ ⟨ty, bound, body, ⟨v, st1⟩, hB⟩
            (fun e' h' => ihB hB e' h') (fun e' h' => ihBody hBody e' h')
        letInEarly := fun ihB hB notNorm env hEnv =>
          (ihB hB env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).1)
            (fun _ => by simpa using addLeft) (fun _ h _ => absurd h (notNorm _))
        assign := fun {place rhs st' v st1 path st2} ihR hR hRes hSet env hEnv =>
          CostPost.assign ⟨ctx, ok, env, st', hEnv⟩ okSet
            ⟨place, rhs, ⟨v, st1⟩, path, st2, hRes, hSet⟩ (ihR hR env hEnv)
        assignEarly := fun ihR hR notNorm env hEnv =>
          (ihR hR env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).2)
            (fun _ => by simp [Nat.add_comm]) (fun _ h _ => absurd h (notNorm _))
        seq := fun {first second st' v st1 _} ih1 ih2 h1 h2 env hEnv =>
          CostPost.seq ⟨ctx, ok, env, st', hEnv⟩ (res := ⟨v, st1⟩) (fun e' h' => ih1 h1 e' h')
            (fun e' h' => ih2 h2 e' h')
        seqEarly := fun ih1 h1 notNorm env hEnv =>
          (ih1 h1 env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).1)
            (fun _ => by simpa using addLeft) (fun _ h _ => absurd h (notNorm _))
        iteTrue := fun ih _ hA env hEnv =>
          (ih hA env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).1)
            (fun _ => by simpa using joinSide true) (fun _ _ hf => FieldOk.join_side true hf)
        iteFalse := fun ih _ hB env hEnv =>
          (ih hB env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).2)
            (fun _ => by simpa using joinSide false) (fun _ _ hf => FieldOk.join_side false hf)
        matchEnum := fun {scrut arms st' _ tag payload arm _} ih _ _ hat hArm env hEnv =>
          CostPost.matchEnum ⟨ctx, ok, env, st', hEnv⟩ ⟨scrut, arms, tag, payload, arm, hat⟩
            (ih hArm env.pushNone (hEnv.pushNone _))
        switchCase := fun {scrut cases arms dflt st' _ k arm _} ih _ _ hat hArm env hEnv =>
          CostPost.switchCase ⟨ctx, ok, env, st', hEnv⟩ ⟨scrut, cases, arms, dflt, k, arm, hat⟩
            (ih hArm env hEnv)
        switchDefault := fun ih _ _ hD env hEnv =>
          (ih hD env hEnv).ofTick (fun k => (Bool.and_eq_true _ _ |>.mp k).2)
            (fun _ => by simpa using joinSide false) (fun _ _ _ => by simp [fieldFactOf])
        loop := fun {ty lo hi limit body st' loVal hiVal out'} ih _ hHi hFits hIter env hEnv =>
          CostPost.loop ⟨ctx, ok, env, st', hEnv⟩
            ⟨⟨ty, lo, hi, limit, body⟩, loVal, hiVal, out', hHi, hFits, hIter⟩ ih }
      e st out ran

/-! ## Leaf-fact projections and Galois bridge -/

/-- A term that keeps the facts keeps them: the cells it leaves are those it started with, each
either unchanged, changed in a part, which keeps its size, or unknown. -/
public theorem Exp.eval_keeps_facts (tr : TrackedRun) {e : Exp} {out : Outcome}
    (keeps : e.keeps tr.facts = true) (ran : e.eval tr.ctx tr.state = some out) :
    FactsHold tr.ok tr.facts out.state.cells :=
  ((Exp.eval_costHoare tr.ctx tr.okSet ran ⟨[], tr.facts.map FieldFact.leaf⟩
          ⟨tr.holds.toField, fun _ _ _ => trivial⟩).keeps
      keeps).holds.facts.toFacts

/-- The facts returned by `Facts.after` hold of the cells produced by evaluating `e`. -/
public theorem FactsHold.after_eval (tr : TrackedRun) {e : Exp} {out : Outcome}
    (ran : e.eval tr.ctx tr.state = some out) :
    FactsHold tr.ok (Facts.after tr.facts e) out.state.cells := by
  unfold Facts.after
  split
  · exact Exp.eval_keeps_facts tr ‹_› ran
  · exact FactsHold.nil _ _

/-- An atom's value is no larger than what `atomFact` says of it. -/
public theorem atomFact_sound (sc : SizedCells) {a : Atom} {v : Val} {b : SizeLin}
    (known : atomFact sc.facts a = some b) (found : a.eval sc.width sc.cells = some v) :
    v.size ≤ b.eval sc.sizes := by
  cases a with
  | var j => exact sc.holds j b v (Facts.getD_some known) found
  | lit _ _ =>
    simp only [Atom.eval] at found
    split at found <;> cases found
    cases known
    simp [Val.size]
  | unit => cases known

/-- Embedding flat `Facts` into `FieldFacts` preserves `placeFact` at the root bound. -/
private theorem placeFieldFact_map_leaf (facts : Facts) :
    ∀ p : Place,
      (placeFieldFact (facts.map FieldFact.leaf) p).isLeaf = true ∧
        (placeFieldFact (facts.map FieldFact.leaf) p).bound? = placeFact facts p
  | .var j => by
    simp only [placeFieldFact, placeFact, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases facts[j]? <;> simp [FieldFact.isLeaf, FieldFact.bound?]
  | .field base _ => by
    have hleaf := (placeFieldFact_map_leaf facts base).1
    cases hb : placeFieldFact (facts.map FieldFact.leaf) base with
    | leaf _ =>
      simp [placeFieldFact, hb, FieldFact.proj, FieldFact.isLeaf, FieldFact.bound?, placeFact]
    | fields _ => simp [hb, FieldFact.isLeaf] at hleaf
  | .index _ _ | .deref _ => ⟨rfl, rfl⟩

/-- Leaf cases of `factOf_sound`, projected from `fieldFactOf_sound_leaf` and
`fieldFactOf_sound_slice`. -/
private theorem factOf_leaf_sound (run : SizedRun) {bound : Exp} {res : NormalResult} {k : SizeLin}
    (known : factOf run.facts bound = some k)
    (ran : bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩) :
    match bound with
    | .letIn .. | .seq .. | .ite .. => True
    | _ => res.val.size ≤ k.eval run.sizes := by
  have hA (a : Atom) :
    (atomFieldFact (run.facts.map FieldFact.leaf) a).bound? = atomFact run.facts a := by
    cases a with
    | var j =>
      simp only [atomFieldFact, atomFact, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases run.facts[j]? <;> rfl
    | lit _ _
    | unit => rfl
  let fr : FieldRun :=
    ⟨run.ctx, run.sizes, ⟨[], run.facts.map FieldFact.leaf⟩, run.state, run.holds.toField⟩
  cases bound with
  | atom a =>
    have hLeafOk := fieldFactOf_sound_leaf fr trivial ran
    exact FieldOk.of_bound? hLeafOk (by simpa [fr, fieldFactOf, hA, factOf] using known)
  | len p =>
    cases p <;> try simp [factOf] at known
    have hLeafOk := fieldFactOf_sound_leaf fr trivial ran
    simp only [fr, fieldFactOf, (placeFieldFact_map_leaf run.facts _).2] at hLeafOk
    exact FieldOk.of_bound? hLeafOk (by simpa [placeFact, FieldFact.bound?] using known)
  | slice excl p lo
    hi =>
    have hLeafOk := fieldFactOf_sound_slice fr (sl := ⟨excl, p, lo, hi⟩) ran
    simp only [fr, fieldFactOf, hA, (placeFieldFact_map_leaf run.facts p).2] at hLeafOk
    exact FieldOk.of_bound? hLeafOk known
  | mk ty _ =>
    cases ty <;> try simp [factOf] at known
    have hLeafOk := fieldFactOf_sound_leaf fr trivial ran
    cases known
    exact FieldOk.of_bound? hLeafOk rfl
  | letIn _ _ _
  | seq _ _
  | ite _ _ _ => trivial
  | _ => simp [factOf] at known

/-- The value a variable is bound to is no larger than what `factOf` says of it. -/
public theorem factOf_sound (run : SizedRun) {bound : Exp} {res : NormalResult} {k : SizeLin}
    (known : factOf run.facts bound = some k)
    (ran : bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩) :
    res.val.size ≤ k.eval run.sizes := by
  obtain ⟨val, after⟩ := res
  cases bound with
  | letIn _ b body =>
    simp only [Exp.eval] at ran
    cases hb : b.eval run.ctx run.state.tick with
    | none => simp [hb] at ran
    | some o =>
      obtain ⟨sig, st1⟩ := o
      cases sig <;> simp only [hb, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq] at ran <;>
        try cases ran.1
      rename_i v1
      obtain ⟨o2, hBody, hPop⟩ := Option.map_eq_some_iff.mp ran
      cases o2 with
      | mk sig2 st2 =>
        cases hPop
        have hPush :=
          (FactsHold.after_eval
                ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩
                hb).push
            (cell := ⟨letFact run.facts b body, v1⟩) fun _ hlf => by
            unfold letFact at hlf
            split at hlf <;> try contradiction
            exact factOf_sound { run with state := run.state.tick } (res := ⟨v1, st1⟩) hlf hb
        exact
          factOf_sound ⟨run.ctx, run.sizes, _, st1.push v1, hPush⟩ (res := ⟨val, st2⟩)
            (by simpa [factOf, letFact] using known) hBody
  | seq first second =>
    simp only [Exp.eval] at ran
    cases h1 : first.eval run.ctx run.state.tick with
    | none => simp [h1] at ran
    | some o =>
      obtain ⟨sig, st1⟩ := o
      cases sig <;> simp only [h1, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq] at ran <;>
        try cases ran.1
      exact
        factOf_sound
          ⟨run.ctx, run.sizes, _, st1,
            FactsHold.after_eval
              ⟨run.ctx, SizeOk run.sizes, sizeOk_set, run.facts, run.state.tick, run.holds⟩ h1⟩
          (res := ⟨val, after⟩) known ran
  | ite _ th el =>
    simp only [factOf] at known
    cases hth : factOf run.facts th <;> cases hel : factOf run.facts el <;>
      simp only [hth, hel, Option.some.injEq, reduceCtorEq] at known
    subst known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · exact
        Nat.le_trans
          (factOf_sound { run with state := run.state.tick } (res := ⟨val, after⟩) hth ran)
          (SizeLin.le_eval_join ..).1
    · exact
        Nat.le_trans
          (factOf_sound { run with state := run.state.tick } (res := ⟨val, after⟩) hel ran)
          (SizeLin.le_eval_join ..).2
  | _ => exact factOf_leaf_sound run known ran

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
    have := (List.getElem?_eq_some_iff.mp hv).1
    have := spec.valsLen
    omega
  have hty := List.getElem?_eq_getElem hlt
  cases hty0 : tys[k] with
  | ref _ _ =>
    obtain ⟨_, rfl, _⟩ := spec.atRef (by simpa [hty0] using hty) hv hp
    simp [Val.size]
  | slice _ _ =>
    obtain ⟨_, hs⟩ := spec.atSlice (by simpa [hty0] using hty) hv hp
    obtain ⟨_, rfl, rfl⟩ := hs.shape
    simp [Val.size]
  | _ =>
    rw [spec.atVal hty (by simp [hty0, Ty.isByRef]) hv hp]
    exact Nat.le_refl _

/-- The facts of `entryFacts` hold of a call's entry cells. -/
private theorem entryFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    FactsHold (SizeOk (vals.map Val.size)) (entryFacts vals.length)
      (en.params.reverse ++ en.targets.reverse) := by
  obtain ⟨len, sizes⟩ := entryCells_params tys vals 0 en entry
  intro i k w known found
  obtain ⟨inRange, isK⟩ := List.getElem?_eq_some_iff.mp known
  simp only [entryFacts, List.length_map, List.length_reverse, List.length_range, List.getElem_map,
    List.getElem_reverse, List.getElem_range, Option.some.injEq] at inRange isK
  subst isK
  have hltRev : i < en.params.reverse.length := by simp [len, inRange]
  rw [List.getElem?_append_left hltRev, List.getElem?_reverse (by simpa using hltRev), len] at found
  have atV := List.getElem?_eq_getElem (l := vals) (i := vals.length - 1 - i) (by omega)
  simpa [SizeOk, List.getD_eq_getElem?_getD, atV] using sizes _ w _ found atV

/-- Any target-cell root in `en.targets` is a `SafePath` relative to `entryRefInfos` and
`entryFacts`. -/
private theorem entryTarget_safePath {tys : List Ty} {vals : List Val} {en : EntryCells}
    (hlen : en.params.length = vals.length) (htlen : tys.length = vals.length) :
    ∀ (anyVal : Bool) {root : Nat},
      root < en.targets.length →
        SafePath anyVal ⟨entryRefInfos tys, (entryFacts vals.length).map FieldFact.leaf⟩
          (en.params.reverse ++ en.targets.reverse).length ⟨root, []⟩ := by
  intro anyVal root hhi
  have hnoneF :
    ((entryFacts vals.length).map
          FieldFact.leaf)[(en.params.reverse ++ en.targets.reverse).length - 1 - root]? =
      none :=
    List.getElem?_eq_none (by grind [entryFacts])
  have hnoneR :
    (entryRefInfos tys)[(en.params.reverse ++ en.targets.reverse).length - 1 - root]? = none :=
    List.getElem?_eq_none (by grind [entryRefInfos])
  exact
    ⟨by grind, by
      simp only [List.getD_eq_getElem?_getD, hnoneF, Option.getD_none, FieldFact.keepsAt],
      fun _ _ => by simp only [List.getD_eq_getElem?_getD, hnoneR, Option.getD_none], fun h =>
      nomatch
        (by simpa only [List.getD_eq_getElem?_getD, hnoneR, Option.getD_none] using h :
          RefInfo.unknown = .safeRef)⟩

private theorem entryRefInfos_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) :
    RefInfoHold ⟨entryRefInfos tys, (entryFacts vals.length).map FieldFact.leaf⟩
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
    split at hjty <;> subst hjty <;> try exact trivial
    have hltRev : j < en.params.reverse.length := by simp [hlen, ← htlen, jlt]
    rw [List.getElem?_append_left hltRev, List.getElem?_reverse (by simpa using hltRev), hlen, ←
      htlen] at hv
    have hty := List.getElem?_eq_getElem (l := tys) (i := tys.length - 1 - j) (by omega)
    have hvVal := List.getElem?_eq_getElem (l := vals) (i := tys.length - 1 - j) (by omega)
    cases htk : tys[tys.length - 1 - j] with
    | ref _ _ =>
      obtain ⟨root, rfl, ht⟩ := spec.atRef (by simpa [htk] using hty) hvVal hv
      exact .ref (entryTarget_safePath hlen htlen true (by simpa using ht.ltEnd))
    | slice _ _ =>
      obtain ⟨root, hs⟩ := spec.atSlice (by simpa [htk] using hty) hvVal hv
      obtain ⟨_, _, rfl⟩ := hs.shape
      exact .slice (entryTarget_safePath hlen htlen false (by simpa using hs.target.ltEnd))
    | _ => simp [htk, Ty.isByRef] at *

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
its entry cells, by `Exp.eval_costHoare` from `entryFacts` and `entryRefInfos`. -/
public theorem Fn.steps_le_sized (run : FnEntryRun)
    (entry : entryCells run.fn.sig.params run.vals 0 = some run.entry)
    (ran :
      run.fn.body.eval run.ctx
          { cells := run.entry.params.reverse ++ run.entry.targets.reverse, world := run.world,
            steps := 0 } =
        some run.out) :
    run.out.state.steps ≤ run.fn.sized.eval (run.vals.map Val.size) := by
  have hlen := entryCells_length run.fn.sig.params run.vals 0 run.entry entry
  have hPost :=
    Exp.eval_costHoare run.ctx sizeOk_set ran
      ⟨entryRefInfos run.fn.sig.params, (entryFacts run.vals.length).map FieldFact.leaf⟩
      ⟨(entryFacts_hold entry).toField, entryRefInfos_hold entry⟩
  simpa [Fn.sized, hlen] using (hPost.sized (run.vals.map Val.size) rfl).1

end Millipede.Core
