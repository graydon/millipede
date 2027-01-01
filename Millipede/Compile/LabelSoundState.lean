module

public import Millipede.Compile.LabelSound
public import Millipede.Compile.BorrowSoundPlace
public import Millipede.Core.SemSteps

/-!
# Relational information-flow stores, product calculus, and place optics

The proof of `Millipede.LabelSound.Statement` follows runs of a function's body one term at a time
while maintaining invariants on stores against the labels the check assigns to cells.

`Holds` is a single-run store invariant: non-reference cells hold reference-free values, and
reference or slice cells point into older non-reference cells with matching sub-tree labels. `Rel`
relates two stores whose public cells agree, whose slice cells have equal lengths, and whose worlds
agree on public events. `LensInv` captures fixed-length array and reference tracking, and `RelMode`
factors the mode-indexed store relation as the product `Rel ∩ LensInvOpt` so any transition keeping
reference cells (`RefsKept`) and aggregate lengths (`AggLenKept`) preserves `LensInv`
automatically. `Keeps` expresses single-run confinement under a secret program counter.

The `PlaceView` optic lemmas (`Holds.resolve`, `Rel.view_eq`, `Rel.resolve_eq`, `Rel.lies`,
`Rel.get_agree`, `Rel.set_agree`) connect `placeLabel` and `viewPlace` to store resolution, reads,
and writes across `LabelSoundRun`, `LabelSoundLock`, and `CtSound`.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree pointsBelow get_refFree bind_eq_ok)

/-! ## Pairs and store preservation predicates -/

/-- A pair of values from two related runs. This is data. -/
public structure Pair (α : Type) where
  /-- the value from the first run -/
  left : α
  /-- the value from the second run -/
  right : α

/-- Applies `f` to both sides of a `Pair`. -/
public abbrev Pair.map {α β : Type} (f : α → β) (p : Pair α) : Pair β :=
  ⟨f p.left, f p.right⟩

/-- Advances the step clock of both stores in a pair. -/
public abbrev Pair.tick (p : Pair State) : Pair State :=
  p.map State.tick

/-- Pushes a pair of values onto a pair of stores. -/
public abbrev Pair.push (sp : Pair State) (vp : Pair Val) : Pair State :=
  ⟨sp.left.push vp.left, sp.right.push vp.right⟩

/-- Pops the top cell of both outcomes in a pair. -/
public abbrev Pair.popOut (p : Pair Outcome) : Pair Outcome :=
  p.map Outcome.pop

/-- Projects the resulting stores of an outcome pair. -/
public abbrev Pair.states (p : Pair Outcome) : Pair State :=
  p.map Outcome.state

/-- Every aggregate cell in `st'` was already an aggregate of the same length in `st`. This is a
`Prop`. -/
@[expose]
public def AggLenKept (st st' : State) : Prop :=
  ∀ (idx : Nat) (es' : List Val),
    st'.cells[idx]? = some (.agg es') →
      ∃ es, st.cells[idx]? = some (.agg es) ∧ es'.length = es.length

/-- Aggregate lengths are preserved from a store to itself. -/
public theorem AggLenKept.refl (st : State) : AggLenKept st st := fun _ _ h => ⟨_, h, rfl⟩

/-- Aggregate-length preservation is transitive across store transitions. -/
public theorem AggLenKept.trans {s₁ s₂ s₃ : State} (h₁ : AggLenKept s₁ s₂) (h₂ : AggLenKept s₂ s₃) :
    AggLenKept s₁ s₃ := by
  intro idx es' h
  obtain ⟨es₂, h₂', l₂⟩ := h₂ idx es' h
  obtain ⟨es₁, h₁', l₁⟩ := h₁ idx es₂ h₂'
  exact ⟨es₁, h₁', l₂.trans l₁⟩

/-- Popping the pushed top cell preserves `AggLenKept` for the remaining cells. -/
public theorem AggLenKept.of_pop {st st' : State} {v : Val} (h : AggLenKept (st.push v) st') :
    AggLenKept st st'.pop := by
  intro idx es' h2
  simp only [State.pop, List.getElem?_tail] at h2
  obtain ⟨es, h1, hlen⟩ := h (idx + 1) es' h2
  exact ⟨es, by simpa [State.push] using h1, hlen⟩

/-- Every reference cell in `cells` keeps its exact value from `st` to `st'`. This is a `Prop`. -/
@[expose]
public def RefsKept (cells : List Cell) (st st' : State) : Prop :=
  ∀ (idx : Nat) (c : Cell), cells[idx]? = some c → c.ref = true → st'.cells[idx]? = st.cells[idx]?

/-- Reference-cell preservation is reflexive. -/
public theorem RefsKept.refl (cells : List Cell) (st : State) : RefsKept cells st st := by
  intro idx c hc hr
  rfl

/-- Reference-cell preservation is transitive across store transitions. -/
public theorem RefsKept.trans {cells : List Cell} {s₁ s₂ s₃ : State} (h₁ : RefsKept cells s₁ s₂)
    (h₂ : RefsKept cells s₂ s₃) : RefsKept cells s₁ s₃ := fun idx c hc hr =>
  (h₂ idx c hc hr).trans (h₁ idx c hc hr)

/-! ## What cells hold -/

/-- The path a reference or slice points along. -/
@[expose]
public def _root_.Millipede.Core.Val.target : Val → Option Path
  | .ref path => some path
  | .slice path _ _ => some path
  | _ => none

/-- A target path and its target cell entry in `cells`. This is data. -/
public structure RefTarget where
  /-- the target path pointed to by the reference or slice -/
  path : Path
  /-- the target cell entry in `cells` -/
  cell : Cell

/-- Evidence that a reference or slice cell at index `idx` points into an older non-reference cell
whose sub-tree at `target.path.sel` equals `label`. This is proof-only evidence. -/
public structure RefTargetOk (cells : List Cell) (idx : Nat) (label : LabelTree) (v : Val)
    (target : RefTarget) : Prop where
  /-- the value points to `target.path` -/
  points : v.target = some target.path
  /-- `target.path.root` names an older cell below `idx` -/
  below : target.path.root + idx + 1 < cells.length
  /-- the target cell in `cells` is `target.cell` -/
  cell : cells[cells.length - 1 - target.path.root]? = some target.cell
  /-- the target cell holds no reference -/
  noRef : target.cell.ref = false
  /-- the sub-tree of `target.cell` at `target.path.sel` matches `label` -/
  labelEq : target.cell.label.atPath target.path.sel = label

/-- What the cell with index `idx`, whose label is `cell`, holds, among cells of labels `cells`,
innermost first: a value without references, or a reference or slice into an older cell that holds
no reference and whose sub-tree at `target.path.sel` is `cell.label`. This is a `Prop`. -/
@[expose]
public def CellOk (cells : List Cell) (idx : Nat) (cell : Cell) (v : Val) : Prop :=
  (cell.ref = false → refFree v = true) ∧
    (cell.ref = true → ∃ target : RefTarget, RefTargetOk cells idx cell.label v target)

/-- A store holds what the labels `cells` say of each of its cells. This is a `Prop`. -/
public structure Holds (cells : List Cell) (st : State) : Prop where
  /-- the store has a cell for each label -/
  length : st.cells.length = cells.length
  /-- each cell holds what its label says -/
  cell : ∀ idx c v, cells[idx]? = some c → st.cells[idx]? = some v → CellOk cells idx c v

/-- A function label map paired with the active cell labels, innermost first. This is data. -/
public structure RelEnv where
  /-- the function label environment -/
  labels : Callee → Option FnLabels
  /-- the cell labels, innermost first -/
  cells : List Cell

/-- The environment obtained by pushing one cell onto `env`. -/
public abbrev RelEnv.push (env : RelEnv) (c : Cell) : RelEnv :=
  ⟨env.labels, c :: env.cells⟩

/-- The stores of two runs hold what the labels `env.cells` say, agree on the public parts of cells
and on the length of every slice held by a cell, and their worlds agree on public events. This is
a `Prop`. -/
public structure Rel (env : RelEnv) (st₁ st₂ : State) : Prop where
  /-- the first store holds -/
  holds₁ : Holds env.cells st₁
  /-- the second store holds -/
  holds₂ : Holds env.cells st₂
  /-- the public parts of cells agree -/
  same :
    ∀ (idx : Nat) (c : Cell),
      env.cells[idx]? = some c →
        (c.ref = true → c.label.allSecret = false → st₁.cells[idx]? = st₂.cells[idx]?) ∧
          (c.ref = false →
            ∀ v₁ v₂, st₁.cells[idx]? = some v₁ → st₂.cells[idx]? = some v₂ → ValAgree c.label v₁ v₂)
  /-- every cell holding a slice holds one of the same length in both runs -/
  sliceLen :
    ∀ (idx : Nat) (a₁ a₂ : Path) (s₁ s₂ n₁ n₂ : Nat),
      st₁.cells[idx]? = some (.slice a₁ s₁ n₁) → st₂.cells[idx]? = some (.slice a₂ s₂ n₂) → n₁ = n₂
  /-- the worlds agree on public events -/
  world : publicTrace env.labels st₁.world = publicTrace env.labels st₂.world

/-- A function label map paired with cell labels and fixed-length flags, innermost first. This is
data. -/
public structure LensEnv where
  /-- the function label environment -/
  labels : Callee → Option FnLabels
  /-- the cell labels, innermost first -/
  cells : List Cell
  /-- the fixed-length flags, innermost first -/
  lens : List Bool

/-- Pure fixed-length array and reference tracking invariant on two stores, factored cleanly from
`Rel` so any transition preserving reference cells and aggregate lengths preserves it
automatically. This is proof-only evidence. -/
public structure LensInv (cells : List Cell) (lens : List Bool) (st₁ st₂ : State) : Prop where
  /-- every non-reference cell with a fixed length holds arrays of equal length -/
  arrLen :
    ∀ (idx : Nat) (c : Cell) (es₁ es₂ : List Val),
      cells[idx]? = some c →
        lens[idx]? = some true →
        c.ref = false →
        st₁.cells[idx]? = some (.agg es₁) →
        st₂.cells[idx]? = some (.agg es₂) → es₁.length = es₂.length
  /-- every reference cell with a fixed length holds the same reference path -/
  refLen :
    ∀ (idx : Nat) (c : Cell) (p₁ p₂ : Path),
      cells[idx]? = some c →
        lens[idx]? = some true →
        c.ref = true → st₁.cells[idx]? = some (.ref p₁) → st₂.cells[idx]? = some (.ref p₂) → p₁ = p₂
  /-- every reference cell with a fixed length points to the root of a fixed-length target cell -/
  refTarget :
    ∀ (idx : Nat) (c : Cell) (p : Path),
      cells[idx]? = some c →
        lens[idx]? = some true →
        c.ref = true →
        (st₁.cells[idx]? = some (.ref p) ∨ st₂.cells[idx]? = some (.ref p)) →
        p.root < cells.length ∧ p.sel = [] ∧ lens[cells.length - 1 - p.root]? = some true

/-- Labels, active cells, and optional fixed-length tracking mode for `RelMode`. This is data. -/
public structure ModeEnv where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the optional fixed-length flags, innermost first -/
  mode : Option (List Bool)

/-- Drops the fixed-length mode from `me` to form a plain `RelEnv`. -/
public abbrev ModeEnv.toRel (me : ModeEnv) : RelEnv :=
  ⟨me.labels, me.cells⟩

/-- Adds a new cell and fixed-length flag onto `me`. -/
public abbrev ModeEnv.push (me : ModeEnv) (c : Cell) (b : Bool) : ModeEnv :=
  ⟨me.labels, c :: me.cells, pushMode me.mode b⟩

/-- Optional fixed-length invariant indexed by `mode`. This is a `Prop`. -/
@[expose]
public def LensInvOpt (cells : List Cell) : Option (List Bool) → State → State → Prop
  | none, _, _ => True
  | some lens, st₁, st₂ => LensInv cells lens st₁ st₂

/-- Product store relation `Rel ∩ LensInvOpt` parameterized by checking mode `me.mode`. This is a
`Prop`. -/
@[expose]
public def RelMode (me : ModeEnv) (st₁ st₂ : State) : Prop :=
  Rel me.toRel st₁ st₂ ∧ LensInvOpt me.cells me.mode st₁ st₂

/-- A store relation extended with fixed-length tracking `env.lens`: the product `Rel ∩ LensInv`
instantiated from `RelMode`. This is a `Prop`. -/
public abbrev RelLens (env : LensEnv) (st₁ st₂ : State) : Prop :=
  RelMode ⟨env.labels, env.cells, some env.lens⟩ st₁ st₂

/-- A run from `st` to `st'` changed no public part of a value cell, no cell holding a reference
or slice, and no event. This is a `Prop`. -/
public structure Keeps (cells : List Cell) (st st' : State) : Prop where
  /-- the store keeps its length -/
  length : st'.cells.length = st.cells.length
  /-- the public parts of value cells and the cells holding a reference or slice are as they were -/
  same :
    ∀ (idx : Nat) (c : Cell),
      cells[idx]? = some c →
        (c.ref = true → st'.cells[idx]? = st.cells[idx]?) ∧
          (c.ref = false →
            ∀ v v', st.cells[idx]? = some v → st'.cells[idx]? = some v' → ValAgree c.label v v')
  /-- the world is as it was -/
  world : st'.world = st.world

/-- A confined transition keeps every reference cell unchanged. -/
private theorem Keeps.refsKept {cells : List Cell} {st st' : State} (k : Keeps cells st st') :
    RefsKept cells st st' := fun idx c hc hr => (k.same idx c hc).1 hr

/-- Evidence that a store transition keeps reference cells and aggregate lengths. This is proof-only
evidence. -/
public structure KeptStep (cells : List Cell) (st st' : State) : Prop where
  /-- every reference cell keeps its exact value -/
  refs : RefsKept cells st st'
  /-- every aggregate cell keeps its length -/
  agg : AggLenKept st st'

/-- Evidence for a single-run confined step that preserves `Holds` and aggregate lengths. This is
proof-only evidence. -/
public structure ConfStep (cells : List Cell) (st st' : State) : Prop where
  /-- the transition preserves public cells, reference cells, and the world -/
  keeps : Keeps cells st st'
  /-- the resulting store satisfies `Holds` -/
  holds : Holds cells st'
  /-- aggregate cell lengths are preserved -/
  agg : AggLenKept st st'

/-- Any `LensInv` is preserved automatically by transitions satisfying `KeptStep` on both stores. -/
private theorem LensInv.of_kept {cells : List Cell} {lens : List Bool} {sp sp' : Pair State}
    (inv : LensInv cells lens sp.left sp.right) (k₁ : KeptStep cells sp.left sp'.left)
    (k₂ : KeptStep cells sp.right sp'.right) : LensInv cells lens sp'.left sp'.right := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx c es₁' es₂' hc hl nr g₁' g₂'
    obtain ⟨es₁, g₁, h1⟩ := k₁.agg idx es₁' g₁'
    obtain ⟨es₂, g₂, h2⟩ := k₂.agg idx es₂' g₂'
    have heq := inv.arrLen idx c es₁ es₂ hc hl nr g₁ g₂
    omega
  · intro idx c p₁ p₂ hc hl hr g₁' g₂'
    rw [k₁.refs idx c hc hr] at g₁'
    rw [k₂.refs idx c hc hr] at g₂'
    exact inv.refLen idx c p₁ p₂ hc hl hr g₁' g₂'
  · intro idx c p hc hl hr gor'
    exact
      inv.refTarget idx c p hc hl hr
        (gor'.elim (fun h => .inl (by rwa [← k₁.refs idx c hc hr]))
          (fun h => .inr (by rwa [← k₂.refs idx c hc hr])))

/-- `LensInvOpt` is preserved automatically by transitions satisfying `KeptStep` on both stores. -/
private theorem LensInvOpt.of_kept {cells : List Cell} {mode : Option (List Bool)}
    {sp sp' : Pair State} (inv : LensInvOpt cells mode sp.left sp.right)
    (k₁ : KeptStep cells sp.left sp'.left) (k₂ : KeptStep cells sp.right sp'.right) :
    LensInvOpt cells mode sp'.left sp'.right := by
  cases mode with
  | none => trivial
  | some _ => exact LensInv.of_kept inv k₁ k₂

/-! ## `ValAgree` and `LabelTree` lemmas -/

mutual
public theorem ValAgree.refl : ∀ (t : LabelTree) (v : Val), ValAgree t v v
  | .leaf _, _ => fun _ => rfl
  | .node _ fs, v => fun _ => by
    cases v with
    | agg es => exact ValAgreeList.refl fs es
    | _ => rfl
public theorem ValAgreeList.refl : ∀ (fs : List LabelTree) (es : List Val), ValAgreeList fs es es
  | [], _ | _ :: _, [] => rfl
  | f :: fs, e :: es => ⟨ValAgree.refl f e, ValAgreeList.refl fs es⟩
end

mutual
public theorem ValAgree.symm : ∀ {t : LabelTree} {v₁ v₂ : Val}, ValAgree t v₁ v₂ → ValAgree t v₂ v₁
  | .leaf _, _, _, h => fun s => (h s).symm
  | .node _ _, v₁, v₂, h => fun hall => by
    have h' := h hall
    cases v₁ <;> cases v₂
    all_goals try exact ValAgreeList.symm h'
    all_goals exact h'.symm
public theorem ValAgreeList.symm :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val}, ValAgreeList fs es₁ es₂ → ValAgreeList fs es₂ es₁
  | [], _, _, h | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.symm
  | _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨ValAgree.symm h1, ValAgreeList.symm h2⟩
end

mutual
public theorem ValAgree.trans :
    ∀ {t : LabelTree} {v₁ v₂ v₃ : Val}, ValAgree t v₁ v₂ → ValAgree t v₂ v₃ → ValAgree t v₁ v₃
  | .leaf _, _, _, _, h₁, h₂ => fun s => (h₁ s).trans (h₂ s)
  | .node _ _, v₁, v₂, v₃, h₁, h₂ => fun hall => by
    have ha := h₁ hall
    have hb := h₂ hall
    cases v₁ <;> cases v₂ <;> cases v₃
    all_goals try exact ValAgreeList.trans ha hb
    all_goals try exact ha.trans hb
    all_goals try cases ha
    all_goals cases hb
public theorem ValAgreeList.trans :
    ∀ {fs : List LabelTree} {es₁ es₂ es₃ : List Val},
      ValAgreeList fs es₁ es₂ → ValAgreeList fs es₂ es₃ → ValAgreeList fs es₁ es₃
  | [], _, _, _, h₁, h₂ => h₁.trans h₂
  | _ :: _, [], _, _, h₁, h₂ => by
    cases h₁
    exact h₂
  | _ :: _, _ :: _, [], _, h₁, _ => by cases h₁
  | _ :: _, _ :: _, _ :: _, [], _, h₂ => by cases h₂
  | _ :: _, _ :: _, _ :: _, _ :: _, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨ValAgree.trans a1 b1, ValAgreeList.trans a2 b2⟩
end

public theorem ValAgree.of_allSecret :
    ∀ {t : LabelTree} {v₁ v₂ : Val}, t.allSecret = true → ValAgree t v₁ v₂
  | .leaf true, _, _, _ => nofun
  | .node _ _, _, _, ht => fun h => by simp [ht] at h

public theorem LabelTree.not_allSecret_of_not_isSecret :
    ∀ {t : LabelTree}, t.isSecret = false → t.allSecret = false
  | .leaf false, _ | .node false [], _ => rfl
  | .node false (f :: _), ht => by
    simp only [LabelTree.isSecret, LabelTree.anySecretList, Bool.false_or,
      Bool.or_eq_false_iff] at ht
    simp [LabelTree.allSecret, LabelTree.allSecretList,
      LabelTree.not_allSecret_of_not_isSecret ht.1]

/-- A label tree whose leaves are all secret has `isSecret = true`. -/
private theorem isSecret_of_allSecret : ∀ {t : LabelTree}, t.allSecret = true → t.isSecret = true
  | .leaf true, _ | .node true _, _ => rfl
  | .node false (_ :: _), ht => by
    simp only [LabelTree.allSecret, LabelTree.allSecretList, Bool.false_or, Bool.and_eq_true] at ht
    simp [LabelTree.isSecret, LabelTree.anySecretList, isSecret_of_allSecret ht.2.1]

mutual
public theorem ValAgree.eq_of_not_isSecret :
    ∀ {t : LabelTree} {v₁ v₂ : Val}, t.isSecret = false → ValAgree t v₁ v₂ → v₁ = v₂
  | .leaf false, _, _, _, h => h rfl
  | .node false _, v₁, v₂, ht, h => by
    have h' := h (LabelTree.not_allSecret_of_not_isSecret ht)
    cases v₁ with
    | agg _ =>
      cases v₂ with
      | agg _ =>
        exact
          congrArg Val.agg
            (ValAgreeList.eq_of_not_isSecret (by simpa [LabelTree.isSecret] using ht) h')
      | _ => exact h'
    | _ => cases v₂ <;> exact h'
public theorem ValAgreeList.eq_of_not_isSecret :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val},
      LabelTree.anySecretList fs = false → ValAgreeList fs es₁ es₂ → es₁ = es₂
  | [], _, _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => h
  | f :: fs, e₁ :: es₁, e₂ :: es₂, ht, ⟨h1, h2⟩ => by
    simp only [LabelTree.anySecretList, Bool.or_eq_false_iff] at ht
    rw [ValAgree.eq_of_not_isSecret ht.1 h1, ValAgreeList.eq_of_not_isSecret ht.2 h2]
end

public theorem LabelTree.allSecret_of_le :
    ∀ {a b : LabelTree}, a.allSecret = true → LabelTree.le a b = true → b.allSecret = true
  | .leaf true, .leaf true, _, _ | .node _ _, .leaf true, _, _ => rfl
  | .leaf true, .node _ _, _, hle => by simpa [LabelTree.le] using hle
  | .node _ _, .leaf false, ha, hle => by
    simp only [LabelTree.le, Bool.false_or] at hle
    have := isSecret_of_allSecret ha
    simp_all
  | .node _ _, .node _ _, ha, hle => by
    simp only [LabelTree.le, ha, Bool.not_true, Bool.false_and, Bool.or_false] at hle
    exact hle

/-- A list of label trees accepted by `leList xs []` contains no secret leaf. -/
private theorem anySecretList_of_leList_nil :
    ∀ {xs : List LabelTree}, LabelTree.leList xs [] = true → LabelTree.anySecretList xs = false
  | [], _ => rfl
  | _ :: xs, hle => by
    simp only [LabelTree.leList, Bool.and_eq_true, Bool.not_eq_true'] at hle
    simp [LabelTree.anySecretList, hle.1, anySecretList_of_leList_nil hle.2]

mutual
/-- Value agreement is monotone with respect to `LabelTree.le`. -/
public theorem ValAgree.mono :
    ∀ {a b : LabelTree} {v₁ v₂ : Val}, LabelTree.le a b = true → ValAgree a v₁ v₂ → ValAgree b v₁ v₂
  | .leaf false, b, _, _, _, h => by
    rw [h rfl]
    exact ValAgree.refl b _
  | .leaf true, _, _, _, le, _ => ValAgree.of_allSecret (LabelTree.allSecret_of_le rfl le)
  | .node _ _, .leaf false, _, _, le, h => fun _ =>
    ValAgree.eq_of_not_isSecret (by simpa [LabelTree.le] using le) h
  | .node _ _, .leaf true, _, _, _, _ => nofun
  | .node _ _, .node _ _, v₁, v₂, le, h => fun hall => by
    simp only [LabelTree.le, hall, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at le
    have h' := h le.1.1
    cases v₁ with
    | agg _ =>
      cases v₂ with
      | agg _ => exact ValAgreeList.mono le.2 h'
      | _ => exact h'
    | _ => exact h'
public theorem ValAgreeList.mono :
    ∀ {xs ys : List LabelTree} {es₁ es₂ : List Val},
      LabelTree.leList xs ys = true → ValAgreeList xs es₁ es₂ → ValAgreeList ys es₁ es₂
  | [], [], _, _, _, h | _ :: _, _ :: _, [], _, _, h | _ :: _, _ :: _, _ :: _, [], _, h => h
  | [], _ :: _, _, _, _, h => by
    cases h
    exact ValAgreeList.refl _ _
  | _ :: _, [], _, _, hle, h => ValAgreeList.eq_of_not_isSecret (anySecretList_of_leList_nil hle) h
  | _ :: _, _ :: _, _ :: _, _ :: _, hle, ⟨h1, h2⟩ => by
    simp only [LabelTree.leList, Bool.and_eq_true] at hle
    exact ⟨ValAgree.mono hle.1 h1, ValAgreeList.mono hle.2 h2⟩
end

/-- Raising a label tree by `true` yields an all-secret tree. -/
public theorem LabelTree.allSecret_raise (t : LabelTree) {pc : Bool} (hpc : pc = true) :
    (t.raise pc).allSecret = true := by
  subst hpc
  cases t <;> simp [LabelTree.raise, LabelTree.allSecret]

/-- Raising a label tree by `false` leaves it unchanged. -/
public theorem LabelTree.raise_false (t : LabelTree) : t.raise false = t := by
  cases t <;> simp [LabelTree.raise]

public theorem LabelTree.allSecret_raise_tree (t : LabelTree) (pc : Bool)
    (ht : t.allSecret = true) : (t.raise pc).allSecret = true := by
  cases pc
  · simpa [LabelTree.raise_false] using ht
  · exact LabelTree.allSecret_raise t rfl

/-- Joining an all-secret tree on the left yields an all-secret tree. -/
public theorem LabelTree.allSecret_join_left :
    ∀ {a b : LabelTree}, a.allSecret = true → (a.join b).allSecret = true
  | .leaf true, .leaf s, _ => by cases s <;> rfl
  | .leaf true, .node _ _, _ | .node _ _, .leaf true, _ => rfl
  | .node _ _, .leaf false, ha => by simpa [LabelTree.join] using ha
  | .node _ _, .node _ _, ha => by
    simp only [LabelTree.join, ha, Bool.true_or, ite_true]
    rfl

public theorem LabelTree.allSecret_join_right :
    ∀ {a b : LabelTree}, b.allSecret = true → (a.join b).allSecret = true
  | .leaf false, b, hb => by cases b <;> exact hb
  | .leaf true, .leaf s, _ => by cases s <;> rfl
  | .leaf true, .node _ _, _ | .node _ _, .leaf true, _ => rfl
  | .node _ _, .node _ _, hb => by
    simp only [LabelTree.join, hb, Bool.or_true, ite_true]
    rfl

mutual
public theorem LabelTree.le_refl : ∀ (t : LabelTree), t.le t = true
  | .leaf x => by cases x <;> rfl
  | .node x xs => by
    cases hall : LabelTree.allSecret (.node x xs)
    · have hx : x = false := by cases x <;> simp_all [LabelTree.allSecret]
      simp [LabelTree.le, hx, LabelTree.leList_refl xs]
    · simp [LabelTree.le, hall]
public theorem LabelTree.leList_refl : ∀ (xs : List LabelTree), LabelTree.leList xs xs = true
  | [] => rfl
  | x :: xs => by simp [LabelTree.leList, LabelTree.le_refl x, LabelTree.leList_refl xs]
end

mutual
public theorem LabelTree.le_join_left : ∀ (a b : LabelTree), a.le (a.join b) = true
  | .leaf false, b => by cases b <;> rfl
  | .leaf true, .leaf s => by cases s <;> rfl
  | .leaf true, .node _ _ | .node _ _, .leaf true => rfl
  | .node x _, .leaf false => by cases x <;> simp [LabelTree.join, LabelTree.le_refl]
  | .node x xs, .node y ys => by
    cases h1 : LabelTree.allSecret (.node x xs) <;> cases h2 : LabelTree.allSecret (.node y ys)
    · have hx : x = false := by cases x <;> simp_all [LabelTree.allSecret]
      subst hx
      rw [LabelTree.join]
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ite_false]
      rw [LabelTree.le]
      simp [h1, LabelTree.leList_join_left xs ys]
    all_goals
      rw [LabelTree.join]
      simp only [h1, h2, Bool.or_true, Bool.true_or, ite_true]
      rfl
public theorem LabelTree.leList_join_left :
    ∀ (xs ys : List LabelTree), LabelTree.leList xs (LabelTree.joinList xs ys) = true
  | [], _ => rfl
  | x :: xs, [] => by simp [LabelTree.joinList, LabelTree.leList_refl (x :: xs)]
  | x :: xs, y :: ys => by
    simp [LabelTree.joinList, LabelTree.leList, LabelTree.le_join_left x y,
      LabelTree.leList_join_left xs ys]
end

mutual
public theorem LabelTree.le_join_right : ∀ (a b : LabelTree), b.le (a.join b) = true
  | .leaf false, b => by cases b <;> simp [LabelTree.join, LabelTree.le_refl]
  | .leaf true, .leaf s => by cases s <;> rfl
  | .leaf true, .node _ _ => by simp [LabelTree.join, LabelTree.le]
  | .node s fs, .leaf false => by
    cases hall : LabelTree.allSecret (.node s fs) <;> simp [LabelTree.join, LabelTree.le, hall]
  | .node _ _, .leaf true => rfl
  | .node x xs, .node y ys => by
    cases h1 : LabelTree.allSecret (.node x xs) <;> cases h2 : LabelTree.allSecret (.node y ys)
    · have hy : y = false := by cases y <;> simp_all [LabelTree.allSecret]
      subst hy
      rw [LabelTree.join]
      simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ite_false]
      rw [LabelTree.le]
      simp [h2, LabelTree.leList_join_right xs ys]
    all_goals
      rw [LabelTree.join]
      simp only [h1, h2, Bool.or_true, Bool.true_or, ite_true]
      rfl
public theorem LabelTree.leList_join_right :
    ∀ (xs ys : List LabelTree), LabelTree.leList ys (LabelTree.joinList xs ys) = true
  | [], ys => by cases ys <;> simp [LabelTree.joinList, LabelTree.leList_refl]
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp [LabelTree.joinList, LabelTree.leList, LabelTree.le_join_right x y,
      LabelTree.leList_join_right xs ys]
end

mutual
public theorem LabelTree.le_raiseAt :
    ∀ (t : LabelTree) (sel : List Nat) (need : LabelTree), t.le (t.raiseAt sel need) = true
  | t, [], need => by
    rw [show t.raiseAt [] need = t.join need by cases t <;> rfl]
    exact LabelTree.le_join_left t need
  | .leaf false, _ :: _, _ | .leaf true, _ :: _, _ => by simp [LabelTree.raiseAt, LabelTree.le]
  | .node s fs, k :: ks, need => by
    cases hall : LabelTree.allSecret (.node s fs)
    · have hs : s = false := by cases s <;> simp_all [LabelTree.allSecret]
      subst hs
      rw [LabelTree.raiseAt]
      simp only [hall, Bool.false_eq_true, ite_false]
      rw [LabelTree.le]
      simp [hall, LabelTree.leList_raiseAtList fs k ks need]
    · rw [LabelTree.raiseAt]
      simp only [hall, ite_true]
      rfl
public theorem LabelTree.leList_raiseAtList :
    ∀ (fs : List LabelTree) (k : Nat) (ks : List Nat) (need : LabelTree),
      LabelTree.leList fs (LabelTree.raiseAtList fs k ks need) = true
  | [], _, _, _ => rfl
  | f :: fs, 0, ks, need => by
    simp [LabelTree.raiseAtList, LabelTree.updateAt, LabelTree.leList,
      LabelTree.le_raiseAt f ks need, LabelTree.leList_refl fs]
  | f :: fs, k + 1, ks, need => by
    simpa [LabelTree.raiseAtList, LabelTree.updateAt, LabelTree.leList, LabelTree.le_refl f] using
      LabelTree.leList_raiseAtList fs k ks need
end

/-- Element-wise value agreement yields agreement at matching list indices. -/
private theorem ValAgreeList.getElem :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {x₁ x₂ : Val},
      ValAgreeList fs es₁ es₂ →
        es₁[k]? = some x₁ → es₂[k]? = some x₂ → ValAgree (fs[k]?.getD (.leaf false)) x₁ x₂
  | [], _, _, _, _, _, h, h₁, h₂ => by
    cases h
    rw [h₁] at h₂
    cases h₂
    exact ValAgree.refl _ _
  | _ :: _, [], es₂, _, _, _, h, h₁, _ => by cases es₂ <;> simp at h₁ h
  | _ :: _, es₁, [], _, _, _, h, _, h₂ => by cases es₁ <;> simp at h₂ h
  | _ :: _, _ :: _, _ :: _, 0, _, _, ⟨h1, _⟩, h₁, h₂ => by
    simp at h₁ h₂
    subst h₁ h₂
    exact h1
  | _ :: _, _ :: _, _ :: _, k + 1, _, _, ⟨_, h2⟩, h₁, h₂ => by
    simp only [List.getElem?_cons_succ] at h₁ h₂ ⊢
    exact ValAgreeList.getElem h2 h₁ h₂

/-- Two aggregates that agree at `t` agree on field `index` at `t.field index`. -/
private theorem ValAgree.field {t : LabelTree} {index : Nat} {es : Pair (List Val)} {val : Pair Val}
    (h : ValAgree t (.agg es.left) (.agg es.right))
    (hs : es.left[index]? = some val.left ∧ es.right[index]? = some val.right) :
    ValAgree (t.field index) val.left val.right := by
  cases t with
  | leaf s =>
    cases s with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      have he : es.left = es.right := Val.agg.inj (h rfl)
      have h₂ := hs.2
      rw [← he, hs.1, Option.some.injEq] at h₂
      rw [h₂]
      exact ValAgree.refl _ _
  | node s fs =>
    cases hall : LabelTree.allSecret (.node s fs) with
    | true =>
      simp only [LabelTree.field, hall, ite_true]
      exact ValAgree.of_allSecret rfl
    | false =>
      simp only [LabelTree.field, hall, List.getD_eq_getElem?_getD]
      exact ValAgreeList.getElem (h hall) hs.1 hs.2

/-- Selecting a path inside an all-secret label tree yields an all-secret tree. -/
private theorem allSecret_atPath :
    ∀ (sel : List Nat) (t : LabelTree), t.allSecret = true → (t.atPath sel).allSecret = true
  | [], _, ht => ht
  | _ :: ks, .leaf true, _ => allSecret_atPath ks (.leaf true) rfl
  | _ :: ks, .node _ _, ht => by
    simp only [LabelTree.atPath, LabelTree.field, ht, ite_true]
    exact allSecret_atPath ks (.leaf true) rfl

/-- Selecting any path inside a public leaf yields `.leaf false`. -/
private theorem atPath_leaf_false :
    ∀ (sel : List Nat), LabelTree.atPath (.leaf false) sel = .leaf false
  | [] => rfl
  | _ :: ks => atPath_leaf_false ks

/-- Value agreement at a tree yields agreement at any selected sub-path. -/
public theorem ValAgree.atPath :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ x₁ x₂ : Val},
      ValAgree t v₁ v₂ → v₁.get sel = some x₁ → v₂.get sel = some x₂ → ValAgree (t.atPath sel) x₁ x₂
  | _, [], _, _, _, _, h, h₁, h₂ => by
    simp only [Val.get, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact h
  | t, k :: ks, v₁, v₂, _, _, h, h₁, h₂ => by
    cases v₁ <;> try (simp [Val.get] at h₁)
    cases v₂ <;> try (simp [Val.get] at h₂)
    rename_i es₁ es₂
    cases he1 : es₁[k]? <;> rw [he1] at h₁ <;> try cases h₁
    cases he2 : es₂[k]? <;> rw [he2] at h₂ <;> try cases h₂
    exact
      ValAgree.atPath (t := t.field k)
        (ValAgree.field (es := ⟨es₁, es₂⟩) (val := ⟨_, _⟩) h ⟨he1, he2⟩) h₁ h₂

/-- Matching list elements with a public sub-path select identical sub-values. -/
private theorem ValAgreeList.get_eq_of_not_isSecret :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {ks : List Nat},
      ValAgreeList fs es₁ es₂ →
        ((fs[k]?.getD (.leaf false)).atPath ks).isSecret = false →
        (Val.agg es₁).get (k :: ks) = (Val.agg es₂).get (k :: ks)
  | [], _, _, _, _, h, _ => by
    cases h
    rfl
  | _ :: _, [], [], _, _, _, _ => rfl
  | _ :: _, [], _ :: _, _, _, h, _ | _ :: _, _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, _ :: _, 0, _, ⟨h1, _⟩, hsec => by
    simpa only [Val.get, List.getElem?_cons_zero] using
      ValAgree.get_eq_of_not_isSecret h1 (by simpa using hsec)
  | _ :: _, _ :: _, _ :: _, k + 1, _, ⟨_, h2⟩, hsec => by
    simp only [List.getElem?_cons_succ] at hsec
    simpa only [Val.get, List.getElem?_cons_succ] using ValAgreeList.get_eq_of_not_isSecret h2 hsec
where ValAgree.get_eq_of_not_isSecret :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ : Val},
      ValAgree t v₁ v₂ → (t.atPath sel).isSecret = false → v₁.get sel = v₂.get sel
    | _, [], _, _, h, hsec => by rw [ValAgree.eq_of_not_isSecret hsec h]
    | t, k :: ks, v₁, v₂, h, hsec => by
      cases hall : t.allSecret with
      | true =>
        exact absurd (isSecret_of_allSecret (allSecret_atPath (k :: ks) t hall)) (by simp [hsec])
      | false =>
        cases t with
        | leaf s =>
          cases s
          · rw [h rfl]
          · simp [LabelTree.allSecret] at hall
        | node _ fs =>
          have h' := h hall
          cases v₁ with
          | agg _ =>
            cases v₂ with
            | agg _ =>
              exact
                ValAgreeList.get_eq_of_not_isSecret h'
                  (by
                    simpa [LabelTree.atPath, LabelTree.field, hall,
                      List.getD_eq_getElem?_getD] using hsec)
            | _ => cases h'
          | _ =>
            cases v₂ with
            | agg _ => cases h'
            | _ => rfl

public theorem ValAgree.get_eq_of_not_isSecret :
    ∀ {t : LabelTree} {sel : List Nat} {v₁ v₂ : Val},
      ValAgree t v₁ v₂ → (t.atPath sel).isSecret = false → v₁.get sel = v₂.get sel :=
  ValAgreeList.get_eq_of_not_isSecret.ValAgree.get_eq_of_not_isSecret

/-- Setting an element of a list to its existing value leaves the list unchanged. -/
private theorem list_set_eq_self {α : Type} :
    ∀ {l : List α} {k : Nat} {x : α}, l[k]? = some x → l.set k x = l
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp at h
    subst h
    rfl
  | _ :: _, k + 1, _, h => by simp [List.set, list_set_eq_self (by simpa using h)]

/-- Updating one list element with an agreeing replacement preserves `ValAgreeList`. -/
private theorem ValAgreeList.set_one :
    ∀ {fs : List LabelTree} {es : List Val} {k : Nat} {el sub : Val},
      es[k]? = some el →
        ValAgree (fs[k]?.getD (.leaf false)) el sub → ValAgreeList fs es (es.set k sub)
  | [], _, _, _, _, hx, hsub => by
    simp only [List.getElem?_nil, Option.getD_none] at hsub
    rw [hsub rfl] at hx
    exact (list_set_eq_self hx).symm
  | _ :: _, [], _, _, _, hx, _ => by simp at hx
  | _ :: fs, _ :: es, 0, _, _, hx, hsub => by
    simp at hx
    subst hx
    exact ⟨hsub, ValAgreeList.refl fs es⟩
  | f :: _, e :: _, _ + 1, _, _, hx, hsub => ⟨ValAgree.refl f e, ValAgreeList.set_one hx hsub⟩

public theorem ValAgree.set_secret :
    ∀ {t : LabelTree} {sel : List Nat} {oldV newV val : Val},
      (t.atPath sel).allSecret = true → oldV.set sel val = some newV → ValAgree t oldV newV
  | _, [], _, _, _, ht, _ => ValAgree.of_allSecret ht
  | t, k :: ks, oldV, newV, val, ht, hset => by
    cases oldV <;> try (simp [Val.set] at hset)
    rename_i es
    rcases hget : es[k]? with _ | elem <;> simp only [hget] at hset <;> try cases hset
    rcases hsub : elem.set ks val with _ | newElem <;> simp only [hsub] at hset <;> try cases hset
    cases hall : t.allSecret with
    | true => exact ValAgree.of_allSecret hall
    | false =>
      cases t with
      | leaf s => cases s <;> simp_all [atPath_leaf_false, LabelTree.allSecret]
      | node _ fs =>
        intro _
        have ht' : ((fs[k]?.getD (.leaf false)).atPath ks).allSecret = true := by
          simpa [LabelTree.atPath, LabelTree.field, hall, List.getD_eq_getElem?_getD] using ht
        exact ValAgreeList.set_one hget (ValAgree.set_secret ht' hsub)

/-- Updating matching list elements with agreeing values preserves `ValAgreeList`. -/
private theorem ValAgreeList.set_two :
    ∀ {fs : List LabelTree} {es₁ es₂ : List Val} {k : Nat} {el₁ el₂ sub₁ sub₂ : Val},
      ValAgreeList fs es₁ es₂ →
        es₁[k]? = some el₁ →
        es₂[k]? = some el₂ →
        ValAgree (fs[k]?.getD (.leaf false)) sub₁ sub₂ →
        ValAgreeList fs (es₁.set k sub₁) (es₂.set k sub₂)
  | [], _, _, _, _, _, _, _, h, _, _, hsub => by
    cases h
    simp only [List.getElem?_nil, Option.getD_none] at hsub
    rw [hsub rfl]
    rfl
  | _ :: _, [], es₂, _, _, _, _, _, h, hx₁, _, _ => by cases es₂ <;> simp at hx₁ h
  | _ :: _, es₁, [], _, _, _, _, _, h, _, hx₂, _ => by cases es₁ <;> simp at hx₂ h
  | _ :: _, _ :: _, _ :: _, 0, _, _, _, _, ⟨_, h2⟩, _, _, hsub => ⟨hsub, h2⟩
  | _ :: _, _ :: _, _ :: _, k + 1, _, _, _, _, ⟨h1, h2⟩, hx₁, hx₂, hsub =>
    ⟨h1, ValAgreeList.set_two h2 (by simpa using hx₁) (by simpa using hx₂) hsub⟩

/-- Updating two agreeing values along a path with agreeing values preserves `ValAgree`. -/
public theorem ValAgree.set_agree :
    ∀ {t : LabelTree} {sel : List Nat} {old₁ old₂ new₁ new₂ val₁ val₂ : Val},
      ValAgree t old₁ old₂ →
        ValAgree (t.atPath sel) val₁ val₂ →
        old₁.set sel val₁ = some new₁ → old₂.set sel val₂ = some new₂ → ValAgree t new₁ new₂
  | _, [], _, _, _, _, _, _, _, hval, hs1, hs2 => by
    simp only [Val.set, Option.some.injEq] at hs1 hs2
    subst hs1 hs2
    exact hval
  | t, k :: ks, old₁, old₂, _, _, val₁, val₂, hold, hval, hs1, hs2 => by
    cases old₁ <;> try (simp [Val.set] at hs1)
    cases old₂ <;> try (simp [Val.set] at hs2)
    rename_i es₁ es₂
    cases hall : t.allSecret with
    | true => exact ValAgree.of_allSecret hall
    | false =>
      rcases hg1 : es₁[k]? with _ | el1 <;> simp only [hg1] at hs1 <;> try cases hs1
      rcases hsub1 : el1.set ks val₁ with _ | ne1 <;> simp only [hsub1] at hs1 <;> try cases hs1
      rcases hg2 : es₂[k]? with _ | el2 <;> simp only [hg2] at hs2 <;> try cases hs2
      rcases hsub2 : el2.set ks val₂ with _ | ne2 <;> simp only [hsub2] at hs2 <;> try cases hs2
      cases t with
      | leaf s =>
        cases s
        · cases (hold rfl)
          have hval' : ValAgree (.leaf false) val₁ val₂ := by rwa [atPath_leaf_false] at hval
          rw [hval' rfl] at hsub1
          rw [hg1] at hg2
          cases hg2
          rw [hsub1] at hsub2
          cases hsub2
          exact ValAgree.refl _ _
        · simp [LabelTree.allSecret] at hall
      | node _ fs =>
        intro _
        have hval' : ValAgree ((fs[k]?.getD (.leaf false)).atPath ks) val₁ val₂ := by
          simpa [LabelTree.atPath, LabelTree.field, hall, List.getD_eq_getElem?_getD] using hval
        exact
          ValAgreeList.set_two (hold hall) hg1 hg2
            (ValAgree.set_agree (ValAgreeList.getElem (hold hall) hg1 hg2) hval' hsub1 hsub2)

/-! ## `Keeps` and `Rel` confinement -/

/-- `Keeps` is reflexive on any store. -/
public theorem Keeps.refl (cells : List Cell) (st : State) : Keeps cells st st :=
  ⟨rfl, fun _ c _ =>
    ⟨fun _ => rfl, fun _ _ _ h₁ h₂ => by
      rw [h₁] at h₂
      cases h₂
      exact ValAgree.refl c.label _⟩,
    rfl⟩

public theorem Keeps.trans {cells : List Cell} {a b c : State} (ab : Keeps cells a b)
    (bc : Keeps cells b c) : Keeps cells a c :=
  ⟨bc.length.trans ab.length, fun idx cell h =>
    ⟨fun r => ((bc.same idx cell h).1 r).trans ((ab.same idx cell h).1 r), fun nr v₁ v₃ h₁ h₃ => by
      have hlt : idx < b.cells.length := by
        rw [ab.length]
        exact (List.getElem?_eq_some_iff.mp h₁).1
      obtain ⟨v₂, hv₂⟩ : ∃ v₂, b.cells[idx]? = some v₂ :=
        ⟨b.cells[idx], List.getElem?_eq_getElem hlt⟩
      exact
        ValAgree.trans ((ab.same idx cell h).2 nr v₁ v₂ h₁ hv₂)
          ((bc.same idx cell h).2 nr v₂ v₃ hv₂ h₃)⟩,
    bc.world.trans ab.world⟩

/-- Two related stores, each changed by a run that keeps the public parts of value cells, the
reference cells and the world, stay related when the changed stores hold. -/
public theorem Rel.keeps {env : RelEnv} {st₁ st₂ st₁' st₂' : State} (rel : Rel env st₁ st₂) :
    Keeps env.cells st₁ st₁' →
      Keeps env.cells st₂ st₂' →
      Holds env.cells st₁' → Holds env.cells st₂' → Rel env st₁' st₂' := by
  intro keeps₁ keeps₂ holds₁ holds₂
  refine
    ⟨holds₁, holds₂, fun idx c hc => ⟨fun r nas => ?_, fun nr v₁' v₂' hv₁' hv₂' => ?_⟩,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, by rw [keeps₁.world, keeps₂.world, rel.world]⟩
  · rw [(keeps₁.same idx c hc).1 r, (keeps₂.same idx c hc).1 r]
    exact (rel.same idx c hc).1 r nas
  · have hlt := (List.getElem?_eq_some_iff.mp hc).1
    have h₁ := List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hlt rel.holds₁.length.symm)
    have h₂ := List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq hlt rel.holds₂.length.symm)
    exact
      ValAgree.trans (ValAgree.symm ((keeps₁.same idx c hc).2 nr _ v₁' h₁ hv₁'))
        (ValAgree.trans ((rel.same idx c hc).2 nr _ _ h₁ h₂)
          ((keeps₂.same idx c hc).2 nr _ v₂' h₂ hv₂'))
  · have lt : idx < env.cells.length :=
      Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp g₁).1 holds₁.length
    have hc := List.getElem?_eq_getElem lt
    have ref : env.cells[idx].ref = true := by
      cases r : env.cells[idx].ref
      · exact absurd ((holds₁.cell idx _ _ hc g₁).1 r) (by simp [pointsBelow])
      · rfl
    rw [(keeps₁.same idx _ hc).1 ref] at g₁
    rw [(keeps₂.same idx _ hc).1 ref] at g₂
    exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- A cell's index from its level, in a store of `n` cells. -/
private theorem index_of_level {n root : Nat} (lt : root < n) : n - 1 - (n - 1 - root) = root := by
  omega

/-! ## Ticks, pushes, pops, and `RelMode` product operations -/

/-- Pushing a value prepends it to the store's cell list. -/
@[simp]
private theorem push_cells (st : State) (v : Val) : (st.push v).cells = v :: st.cells :=
  rfl

/-- Pushing a value leaves the store's world unchanged. -/
@[simp]
private theorem push_world (st : State) (v : Val) : (st.push v).world = st.world :=
  rfl

/-- Popping removes the head of the store's cell list. -/
@[simp]
private theorem pop_cells (st : State) : st.pop.cells = st.cells.tail :=
  rfl

/-- Popping leaves the store's world unchanged. -/
@[simp]
private theorem pop_world (st : State) : st.pop.world = st.world :=
  rfl

/-- Advancing the store tick preserves `Holds`. -/
public theorem Holds.tick {cells : List Cell} {st : State} (h : Holds cells st) :
    Holds cells st.tick :=
  ⟨h.length, h.cell⟩

/-- Advancing both store ticks preserves `Rel`. -/
public theorem Rel.tick {env : RelEnv} {st₁ st₂ : State} (rel : Rel env st₁ st₂) :
    Rel env st₁.tick st₂.tick :=
  ⟨rel.holds₁.tick, rel.holds₂.tick, rel.same, rel.sliceLen, rel.world⟩

/-- The label of an older cell, by level, under one more, younger cell. -/
public theorem level_push {α : Type} {cells : List α} {c : α} {root : Nat}
    (lt : root < cells.length) :
    (c :: cells)[(c :: cells).length - 1 - root]? = cells[cells.length - 1 - root]? := by
  have hidx : (c :: cells).length - 1 - root = (cells.length - 1 - root) + 1 := by
    simp
    omega
  rw [hidx]
  simp

/-- What a cell holds stays so under one more, younger cell. -/
public theorem CellOk.push {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk cells idx c v) : CellOk (new :: cells) (idx + 1) c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨target, rt⟩ := ok.2 r
  have hbelow := rt.below
  refine ⟨target, ⟨rt.points, ?_, ?_, rt.noRef, rt.labelEq⟩⟩
  · simp
    omega
  · rw [level_push (by omega)]
    exact rt.cell

/-- What a cell holds stays so once the youngest cell is gone. -/
public theorem CellOk.pop {cells : List Cell} {idx : Nat} {c new : Cell} {v : Val}
    (ok : CellOk (new :: cells) (idx + 1) c v) : CellOk cells idx c v := by
  refine ⟨ok.1, fun r => ?_⟩
  obtain ⟨target, rt⟩ := ok.2 r
  have hlt := rt.below
  simp only [List.length_cons] at hlt
  have hcell := rt.cell
  rw [level_push (by omega)] at hcell
  exact ⟨target, ⟨rt.points, by omega, hcell, rt.noRef, rt.labelEq⟩⟩

public theorem Holds.push {cells : List Cell} {st : State} {c : Cell} {v : Val} (h : Holds cells st)
    (top : CellOk (c :: cells) 0 c v) : Holds (c :: cells) (st.push v) := by
  refine ⟨by simp [h.length], fun idx c' v' hc hv => ?_⟩
  cases idx with
  | zero =>
    simp at hc hv
    subst hc hv
    exact top
  | succ idx => exact (h.cell idx c' v' hc hv).push

/-- Lookup in `st.pop.cells` corresponds to index `idx + 1` in `st.cells`. -/
private theorem pop_getElem?_eq {st : State} {idx : Nat} {v : Val}
    (hv : st.pop.cells[idx]? = some v) : st.cells[idx + 1]? = some v := by
  simp only [pop_cells] at hv
  rw [← hv]
  cases st.cells <;> simp

public theorem Holds.pop {cells : List Cell} {st : State} {c : Cell} (h : Holds (c :: cells) st) :
    Holds cells st.pop :=
  ⟨by simp [h.length], fun idx c' v' hc hv =>
    (h.cell (idx + 1) c' v' (by simpa using hc) (pop_getElem?_eq hv)).pop⟩

/-- Data for pushing a cell label and pair of values onto two related stores. This is data. -/
public structure CellPush where
  /-- the label of the new cell -/
  cell : Cell
  /-- the value pushed onto the first store -/
  val₁ : Val
  /-- the value pushed onto the second store -/
  val₂ : Val

/-- Premises for preserving `Rel` across pushing `p`. This is proof-only evidence. -/
public structure RelPushOk (cells : List Cell) (p : CellPush) : Prop where
  /-- the first pushed value satisfies `CellOk` -/
  top₁ : CellOk (p.cell :: cells) 0 p.cell p.val₁
  /-- the second pushed value satisfies `CellOk` -/
  top₂ : CellOk (p.cell :: cells) 0 p.cell p.val₂
  /-- non-all-secret reference cells hold equal values -/
  sameRef : p.cell.ref = true → p.cell.label.allSecret = false → p.val₁ = p.val₂
  /-- non-reference cells agree at `p.cell.label` -/
  sameVal : p.cell.ref = false → ValAgree p.cell.label p.val₁ p.val₂
  /-- slice values have equal lengths -/
  sliceLen : ∀ a₁ a₂ s₁ s₂ n₁ n₂, p.val₁ = .slice a₁ s₁ n₁ → p.val₂ = .slice a₂ s₂ n₂ → n₁ = n₂

/-- Pushing a pair of values satisfying `RelPushOk` preserves `Rel`. -/
public theorem Rel.push {env : RelEnv} {st₁ st₂ : State} {p : CellPush} (rel : Rel env st₁ st₂)
    (ok : RelPushOk env.cells p) : Rel (env.push p.cell) (st₁.push p.val₁) (st₂.push p.val₂) := by
  refine
    ⟨rel.holds₁.push ok.top₁, rel.holds₂.push ok.top₂, fun idx c' hc => ?_,
      fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩
  · cases idx with
    | zero =>
      cases hc
      exact
        ⟨fun r nas => by simp [ok.sameRef r nas], fun nr _ _ hw₁ hw₂ => by
          cases hw₁
          cases hw₂
          exact ok.sameVal nr⟩
    | succ idx => exact rel.same idx c' hc
  · cases idx with
    | zero => exact ok.sliceLen a₁ a₂ s₁ s₂ n₁ n₂ (Option.some.inj g₁) (Option.some.inj g₂)
    | succ idx => exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂

/-- Popping the top cell preserves `Rel`. -/
public theorem Rel.pop {env : RelEnv} {st₁ st₂ : State} {c : Cell}
    (rel : Rel (env.push c) st₁ st₂) : Rel env st₁.pop st₂.pop := by
  refine
    ⟨rel.holds₁.pop, rel.holds₂.pop, fun idx c' hc => ?_, fun idx a₁ a₂ s₁ s₂ n₁ n₂ g₁ g₂ => ?_,
      rel.world⟩
  · have := rel.same (idx + 1) c' hc
    refine
      ⟨fun r nas => ?_, fun nr v₁ v₂ hv₁ hv₂ =>
        this.2 nr v₁ v₂ (pop_getElem?_eq hv₁) (pop_getElem?_eq hv₂)⟩
    have h1 := this.1 r nas
    rcases hst₁ : st₁.cells with _ | _ <;> rcases hst₂ : st₂.cells with _ | _ <;>
      simp_all [pop_cells]
  · exact rel.sliceLen (idx + 1) a₁ a₂ s₁ s₂ n₁ n₂ (pop_getElem?_eq g₁) (pop_getElem?_eq g₂)

/-- Data for pushing two reference-free values with a label tree onto plain `Rel`. This is
data. -/
public structure ValPush where
  /-- the label tree of the pushed value cell -/
  tree : LabelTree
  /-- the value pushed onto the first store -/
  val₁ : Val
  /-- the value pushed onto the second store -/
  val₂ : Val

/-- Premises for pushing two reference-free values `p` onto plain `Rel`. This is proof-only
evidence. -/
public structure FreeValOk (p : ValPush) : Prop where
  /-- the first pushed value holds no reference -/
  free₁ : refFree p.val₁ = true
  /-- the second pushed value holds no reference -/
  free₂ : refFree p.val₂ = true
  /-- the two pushed values agree at `p.tree` -/
  agree : ValAgree p.tree p.val₁ p.val₂

/-- Pushing two reference-free values that agree at `p.tree` preserves plain `Rel`. -/
public theorem Rel.push_free {env : RelEnv} {st₁ st₂ : State} {p : ValPush} (rel : Rel env st₁ st₂)
    (ok : FreeValOk p) : Rel (env.push ⟨p.tree, false⟩) (st₁.push p.val₁) (st₂.push p.val₂) :=
  rel.push (p := ⟨⟨p.tree, false⟩, p.val₁, p.val₂⟩)
    ⟨⟨fun _ => ok.free₁, nofun⟩, ⟨fun _ => ok.free₂, nofun⟩, nofun, fun _ => ok.agree,
      fun a₁ a₂ s₁ s₂ n₁ n₂ hv _ => by
      have hf := ok.free₁
      dsimp only at hv
      rw [hv] at hf
      simp [pointsBelow] at hf⟩

/-- Premises for pushing a cell onto `LensInv`. This is proof-only evidence. -/
public structure LensPushOk (cells : List Cell) (lens : List Bool) (p : CellPush) (b : Bool) :
    Prop where
  /-- a fixed-length non-reference cell holds arrays of equal length -/
  arrLen :
    b = true →
      p.cell.ref = false →
      ∀ es₁ es₂, p.val₁ = .agg es₁ → p.val₂ = .agg es₂ → es₁.length = es₂.length
  /-- a fixed-length reference cell holds equal target paths -/
  refSame : b = true → p.cell.ref = true → ∀ p₁ p₂, p.val₁ = .ref p₁ → p.val₂ = .ref p₂ → p₁ = p₂
  /-- a fixed-length reference cell points to the root of a fixed-length target cell -/
  refTgt :
    b = true →
      p.cell.ref = true →
      ∀ q,
        (p.val₁ = .ref q ∨ p.val₂ = .ref q) →
          q.root < cells.length ∧ q.sel = [] ∧ lens[cells.length - 1 - q.root]? = some true

/-- Pushing a cell satisfying `LensPushOk` preserves `LensInv`. -/
private theorem LensInv.push {cells : List Cell} {lens : List Bool} {sp : Pair State} {p : CellPush}
    (inv : LensInv cells lens sp.left sp.right) :
    ∀ {b : Bool},
      LensPushOk cells lens p b →
        LensInv (p.cell :: cells) (b :: lens) (sp.left.push p.val₁) (sp.right.push p.val₂) := by
  intro b ok
  refine
    ⟨fun idx c' es₁ es₂ hc hl nr g₁ g₂ => ?_, fun idx c' p₁ p₂ hc hl hr g₁ g₂ => ?_,
      fun idx c' q hc hl hr gor => ?_⟩
  · cases idx with
    | zero =>
      cases hc
      cases hl
      exact ok.arrLen rfl nr es₁ es₂ (Option.some.inj g₁) (Option.some.inj g₂)
    | succ idx => exact inv.arrLen idx c' es₁ es₂ hc hl nr g₁ g₂
  · cases idx with
    | zero =>
      cases hc
      cases hl
      exact ok.refSame rfl hr p₁ p₂ (Option.some.inj g₁) (Option.some.inj g₂)
    | succ idx => exact inv.refLen idx c' p₁ p₂ hc hl hr g₁ g₂
  · have hstep :
      q.root < cells.length ∧ q.sel = [] ∧ lens[cells.length - 1 - q.root]? = some true := by
      cases idx with
      | zero =>
        cases hc
        cases hl
        exact ok.refTgt rfl hr q (gor.imp Option.some.inj Option.some.inj)
      | succ idx => exact inv.refTarget idx c' q hc hl hr gor
    have hidx : (p.cell :: cells).length - 1 - q.root = (cells.length - 1 - q.root) + 1 := by
      simp
      omega
    exact
      ⟨Nat.lt_succ_of_lt hstep.1, hstep.2.1, by
        rw [hidx]
        exact hstep.2.2⟩

/-- Popping the top cell preserves `LensInv` given `Holds` on both stores. -/
private theorem LensInv.pop {cells : List Cell} {lens : List Bool} {sp : Pair State} :
    ∀ {c : Cell} {b : Bool},
      LensInv (c :: cells) (b :: lens) sp.left sp.right →
        Holds (c :: cells) sp.left ∧ Holds (c :: cells) sp.right →
        LensInv cells lens sp.left.pop sp.right.pop := by
  intro c b inv holds
  refine
    ⟨fun idx c' es₁ es₂ hc hl nr g₁ g₂ =>
      inv.arrLen (idx + 1) c' es₁ es₂ hc hl nr (pop_getElem?_eq g₁) (pop_getElem?_eq g₂),
      fun idx c' p₁ p₂ hc hl hr g₁ g₂ =>
      inv.refLen (idx + 1) c' p₁ p₂ hc hl hr (pop_getElem?_eq g₁) (pop_getElem?_eq g₂),
      fun idx c' p hc hl hr gor => ?_⟩
  have gor' := gor.imp pop_getElem?_eq pop_getElem?_eq
  obtain ⟨_, hsel, htgt⟩ := inv.refTarget (idx + 1) c' p hc hl hr gor'
  have hlt' : p.root < cells.length := by
    obtain ⟨_, rt⟩ :=
      gor'.elim (fun h => (holds.1.cell (idx + 1) c' (.ref p) hc h).2 hr)
        (fun h => (holds.2.cell (idx + 1) c' (.ref p) hc h).2 hr)
    have hbelow := rt.below
    rw [← Option.some.inj rt.points] at hbelow
    simp only [List.length_cons] at hbelow
    omega
  rw [show (c :: cells).length - 1 - p.root = (cells.length - 1 - p.root) + 1
      by
      simp only [List.length_cons]
      omega] at htgt
  exact ⟨hlt', hsel, htgt⟩

/-- Projects the underlying plain `Rel` from `RelMode`. -/
public theorem RelMode.rel {me : ModeEnv} {st₁ st₂ : State} (r : RelMode me st₁ st₂) :
    Rel me.toRel st₁ st₂ :=
  r.1

/-- Converts `RelMode` under fixed-length mode `some lens` to `RelLens`. -/
public theorem RelMode.toLens {me : ModeEnv} {lens : List Bool} {st₁ st₂ : State}
    (r : RelMode me st₁ st₂) (hm : me.mode = some lens) :
    RelLens ⟨me.labels, me.cells, lens⟩ st₁ st₂ := by
  rcases me with ⟨labels, cells, mode⟩
  dsimp only at hm
  subst hm
  exact r

/-- Stepping the clock of both stores preserves `RelMode`. -/
public theorem RelMode.tick {me : ModeEnv} {st₁ st₂ : State} (r : RelMode me st₁ st₂) :
    RelMode me st₁.tick st₂.tick :=
  ⟨r.1.tick, by
    rcases me with ⟨labels, cells, _ | lens⟩
    · trivial
    · exact ⟨r.2.arrLen, r.2.refLen, r.2.refTarget⟩⟩

/-- Popping the top cell from both stores preserves `RelMode`. -/
public theorem RelMode.pop {me : ModeEnv} {c : Cell} {b : Bool} {st₁ st₂ : State}
    (r : RelMode (me.push c b) st₁ st₂) : RelMode me st₁.pop st₂.pop := by
  rcases me with ⟨labels, cells, mode⟩
  refine ⟨r.1.pop, ?_⟩
  cases mode with
  | none => trivial
  | some lens => exact LensInv.pop (sp := ⟨st₁, st₂⟩) r.2 ⟨r.1.holds₁, r.1.holds₂⟩

/-- Pushing two reference-free values preserves `RelMode`. -/
public theorem RelMode.push_free {me : ModeEnv} {st₁ st₂ : State} (r : RelMode me st₁ st₂) :
    ∀ {tree : LabelTree} {fixedLen : Bool} {vp : Pair Val},
      refFree vp.left = true →
        refFree vp.right = true →
        ValAgree tree vp.left vp.right →
        (me.mode.isSome = true →
          fixedLen = true →
          ∀ es₁ es₂, vp.left = .agg es₁ → vp.right = .agg es₂ → es₁.length = es₂.length) →
        RelMode (me.push ⟨tree, false⟩ fixedLen) (st₁.push vp.left) (st₂.push vp.right) := by
  intro tree fixedLen vp f₁ f₂ agree arrLen
  rcases me with ⟨labels, cells, mode⟩
  refine ⟨r.1.push_free (p := ⟨tree, vp.left, vp.right⟩) ⟨f₁, f₂, agree⟩, ?_⟩
  cases mode with
  | none => trivial
  | some lens =>
    exact
      LensInv.push (sp := ⟨st₁, st₂⟩) (p := ⟨⟨tree, false⟩, vp.left, vp.right⟩) r.2
        ⟨fun hb _ => arrLen rfl hb, nofun, nofun⟩

/-- Pushing a general cell preserves `RelMode`. -/
public theorem RelMode.push {me : ModeEnv} {sp : Pair State} {p : CellPush}
    (r : RelMode me sp.left sp.right) (base : RelPushOk me.cells p) :
    ∀ {b : Bool},
      (∀ lens, me.mode = some lens → LensPushOk me.cells lens p b) →
        RelMode (me.push p.cell b) (sp.left.push p.val₁) (sp.right.push p.val₂) := by
  intro b onLens
  rcases me with ⟨labels, cells, mode⟩
  refine ⟨r.1.push base, ?_⟩
  cases mode with
  | none => trivial
  | some lens => exact LensInv.push (sp := sp) r.2 (onLens lens rfl)

/-- Lifts a plain `Rel` on updated stores back into `RelMode` via automatic `LensInvOpt`
preservation across `KeptStep`. -/
public theorem RelMode.lift {me : ModeEnv} {sp sp' : Pair State} (r : RelMode me sp.left sp.right)
    (rel' : Rel me.toRel sp'.left sp'.right) (k₁ : KeptStep me.cells sp.left sp'.left)
    (k₂ : KeptStep me.cells sp.right sp'.right) : RelMode me sp'.left sp'.right :=
  ⟨rel', LensInvOpt.of_kept r.2 k₁ k₂⟩

/-- Preserves `RelMode` across two confined transitions `ConfStep`. -/
public theorem RelMode.confined {me : ModeEnv} {sp sp' : Pair State}
    (r : RelMode me sp.left sp.right) (c₁ : ConfStep me.cells sp.left sp'.left)
    (c₂ : ConfStep me.cells sp.right sp'.right) : RelMode me sp'.left sp'.right :=
  r.lift (r.1.keeps c₁.keeps c₂.keeps c₁.holds c₂.holds) ⟨c₁.keeps.refsKept, c₁.agg⟩
    ⟨c₂.keeps.refsKept, c₂.agg⟩

/-- Preserves `RelMode` when only the first store takes a confined transition. -/
public theorem RelMode.keep₁ {me : ModeEnv} {st₁ st₂ st : State} (r : RelMode me st₁ st₂)
    (c₁ : ConfStep me.cells st₁ st) : RelMode me st st₂ :=
  r.confined (sp := ⟨st₁, st₂⟩) (sp' := ⟨st, st₂⟩) c₁ ⟨Keeps.refl _ _, r.1.holds₂, .refl _⟩

/-- Preserves `RelMode` when only the second store takes a confined transition. -/
public theorem RelMode.keep₂ {me : ModeEnv} {st₁ st₂ st : State} (r : RelMode me st₁ st₂)
    (c₂ : ConfStep me.cells st₂ st) : RelMode me st₁ st :=
  r.confined (sp := ⟨st₁, st₂⟩) (sp' := ⟨st₁, st⟩) ⟨Keeps.refl _ _, r.1.holds₁, .refl _⟩ c₂

/-- Popping a store that kept public cells above a pushed cell keeps the enclosing store's public
cells. -/
public theorem Keeps.push {cells : List Cell} {st st' : State} {c : Cell} {v : Val}
    (k : Keeps (c :: cells) (st.push v) st') : Keeps cells st st'.pop := by
  refine
    ⟨by
      have := k.length
      simp at this ⊢
      omega, fun idx c' hc => ?_, by simpa using k.world⟩
  have := k.same (idx + 1) c' (by simpa using hc)
  refine
    ⟨fun r => ?_, fun nr w w' hw hw' => this.2 nr w w' (by simpa using hw) (pop_getElem?_eq hw')⟩
  have h1 := this.1 r
  simp only [pop_cells]
  rcases hst' : st'.cells with _ | ⟨_, _⟩ <;> simp_all

/-! ## Atoms -/

/-- Unpacking `atomLabel` on a variable produces a plain value cell with label `l`. -/
private theorem atomLabel_var {cells : List Cell} {idx : Nat} {l : LabelTree}
    (h : atomLabel cells (.var idx) = .ok l) : cells[idx]? = some ⟨l, false⟩ := by
  simp only [atomLabel] at h
  rcases hc : cells[idx]? with _ | ⟨t, r⟩ <;> rw [hc] at h
  · cases h
  · cases r <;>
      simp only [refuse, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
        Except.ok.injEq] at h
    subst h
    rfl

/-- An atom together with its target word width and checked label tree. This is data. -/
public structure AtomQuery where
  /-- the target word width -/
  width : Width
  /-- the atom being evaluated -/
  atom : Atom
  /-- the checked label tree of `atom` -/
  label : LabelTree

/-- Evidence that `q.atom` checks at an all-public label tree `q.label` in `cells`. This is
proof-only evidence. -/
public structure PublicAtom (cells : List Cell) (q : AtomQuery) : Prop where
  /-- `atomLabel` accepts `q.atom` at `q.label` -/
  checked : atomLabel cells q.atom = .ok q.label
  /-- `q.label` contains no secret leaf -/
  isPublic : q.label.isSecret = false

/-- The value of an atom the check accepts holds no reference. -/
public theorem Holds.atom_free {cells : List Cell} {st : State} {q : AtomQuery}
    (h : Holds cells st) :
    ∀ {v : Val},
      atomLabel cells q.atom = .ok q.label →
        q.atom.eval q.width st.cells = some v → refFree v = true := by
  intro v hl hv
  rcases q with ⟨width, a, l⟩
  cases a with
  | var idx => exact (h.cell idx ⟨l, false⟩ v (atomLabel_var hl) hv).1 rfl
  | lit _ _ =>
    simp only [Atom.eval] at hv
    split at hv <;> cases hv
    rfl
  | unit =>
    cases hv
    rfl

/-- Two related runs give an atom values that agree at its label tree. -/
public theorem Rel.atom_agree {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery}
    (rel : Rel env st₁ st₂) :
    ∀ {v₁ v₂ : Val},
      atomLabel env.cells q.atom = .ok q.label →
        q.atom.eval q.width st₁.cells = some v₁ →
        q.atom.eval q.width st₂.cells = some v₂ → ValAgree q.label v₁ v₂ := by
  intro v₁ v₂ hl hv₁ hv₂
  rcases q with ⟨width, a, l⟩
  cases a with
  | var idx => exact (rel.same idx ⟨l, false⟩ (atomLabel_var hl)).2 rfl v₁ v₂ hv₁ hv₂
  | lit _ _ =>
    simp only [Atom.eval] at hv₁ hv₂
    split at hv₁ <;> cases hv₁
    split at hv₂ <;> cases hv₂
    · exact ValAgree.refl _ _
    · contradiction
  | unit =>
    cases hv₁
    cases hv₂
    exact ValAgree.refl _ _

/-- Two related runs give an atom whose label tree is all-public the same value. -/
public theorem Rel.atom_eq {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} (rel : Rel env st₁ st₂)
    (ok : PublicAtom env.cells q) :
    q.atom.eval q.width st₁.cells = q.atom.eval q.width st₂.cells := by
  rcases q with ⟨width, a, l⟩
  have hl := ok.checked
  have pub := ok.isPublic
  cases a with
  | var idx =>
    have hc := atomLabel_var hl
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have hlt₁ := Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm
    have hlt₂ := Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm
    have heq :=
      ValAgree.eq_of_not_isSecret pub
        ((rel.same idx ⟨l, false⟩ hc).2 rfl _ _ (List.getElem?_eq_getElem hlt₁)
          (List.getElem?_eq_getElem hlt₂))
    simp only [Atom.eval, List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, heq]
  | lit _ _
  | unit => rfl

/-- Two related runs give a public atom the same scalar evaluation. -/
public theorem Rel.atom_scalar {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} {ty : Scalar}
    (rel : Rel env st₁ st₂) (ok : PublicAtom env.cells q) :
    q.atom.evalScalar q.width st₁.cells ty = q.atom.evalScalar q.width st₂.cells ty := by
  simp only [Atom.evalScalar, rel.atom_eq ok]

/-- Two related runs give a public atom the same natural-number evaluation. -/
public theorem Rel.atom_nat {env : RelEnv} {st₁ st₂ : State} {q : AtomQuery} (rel : Rel env st₁ st₂)
    (ok : PublicAtom env.cells q) :
    q.atom.evalNat q.width st₁.cells = q.atom.evalNat q.width st₂.cells := by
  simp only [Atom.evalNat, rel.atom_eq ok]

/-! ## `PlaceView` optic: resolution, reads, and writes -/

public theorem cellAt_eq {st : State} {root : Nat} (lt : root < st.cells.length) :
    st.cellAt root = st.cells[st.cells.length - 1 - root]? := by simp [State.cellAt, lt]

public theorem get_eq {st : State} {path : Path} (lt : path.root < st.cells.length) :
    st.get path = (st.cells[st.cells.length - 1 - path.root]?).bind (·.get path.sel) := by
  rw [Borrow.NoAlias.State.get_eq, cellAt_eq lt]

public theorem get_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.get ⟨st.cells.length - 1 - idx, []⟩ = st.cells[idx]? := by
  rw [get_eq (show st.cells.length - 1 - idx < st.cells.length by omega)]
  simp only [index_of_level lt]
  cases st.cells[idx]? <;> rfl

/-- A succeeding `State.get` implies its path root lies within `st.cells`. -/
private theorem get_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

/-- Evidence that `path` lies in the specific non-reference cell `targetCell` of `cells`, with
sub-tree `tree` at `path.sel`. This is proof-only evidence. -/
public structure LiesInAt (cells : List Cell) (path : Path) (tree : LabelTree) (targetCell : Cell) :
    Prop where
  /-- the path's root cell level is within `cells` -/
  rootLt : path.root < cells.length
  /-- the cell at level `path.root` is `targetCell` -/
  cell : cells[cells.length - 1 - path.root]? = some targetCell
  /-- `targetCell` holds no reference -/
  noRef : targetCell.ref = false
  /-- the sub-tree of `targetCell` at `path.sel` equals `tree` -/
  labelEq : targetCell.label.atPath path.sel = tree

/-- The cell a path lies in: its target cell holds no reference and its sub-tree at `path.sel` is
`tree`. -/
public abbrev LiesIn (cells : List Cell) (path : Path) (tree : LabelTree) : Prop :=
  ∃ targetCell, LiesInAt cells path tree targetCell

/-- A valid reference target satisfies `LiesIn`. -/
public theorem RefTargetOk.liesIn {cells : List Cell} {idx : Nat} {label : LabelTree} {v : Val}
    {target : RefTarget} (rt : RefTargetOk cells idx label v target) :
    LiesIn cells target.path label := by
  have hbelow := rt.below
  exact ⟨target.cell, ⟨by omega, rt.cell, rt.noRef, rt.labelEq⟩⟩

/-- A path paired with its label tree and read value. This is data. -/
public structure PathRead where
  /-- the store path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree
  /-- the value read at `path` -/
  val : Val

/-- The value at a path into a cell without references holds none. -/
public theorem Holds.get_free {cells : List Cell} {st : State} {pr : PathRead} (h : Holds cells st)
    (lies : LiesIn cells pr.path pr.tree) (got : st.get pr.path = some pr.val) :
    refFree pr.val = true := by
  obtain ⟨_, at_⟩ := lies
  rw [get_eq (get_lt got), h.length] at got
  rcases hc : st.cells[cells.length - 1 - pr.path.root]? with _ | c <;> rw [hc] at got
  · cases got
  · exact get_refFree ((h.cell _ _ c at_.cell hc).1 at_.noRef) got

/-- A variable seen as an array lies in its own cell when it holds an array, and a slice in it
points into a cell of its label. -/
public theorem Holds.resolve_view {cells : List Cell} {st : State} (h : Holds cells st) :
    ∀ {idx : Nat} {l : PlaceLabel} {v : Val},
      viewLabel cells idx = .ok l →
        idx < st.cells.length →
        st.get ⟨st.cells.length - 1 - idx, []⟩ = some v →
        (∀ elems, v = .agg elems → LiesIn cells ⟨st.cells.length - 1 - idx, []⟩ l.tree) ∧
          (∀ array start len, v = .slice array start len → LiesIn cells array l.tree) := by
  intro idx l v hl lt got
  rw [get_var lt] at got
  simp only [viewLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl <;> try cases hl
  have cellOk := h.cell idx c v hc got
  have lt' : idx < cells.length := Nat.lt_of_lt_of_eq lt h.length
  constructor
  · rintro elems rfl
    cases hr : c.ref
    · refine
        ⟨c,
          ⟨by
            have := h.length
            dsimp only
            omega, ?_, hr, rfl⟩⟩
      show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
      rw [h.length, index_of_level lt', hc]
    · obtain ⟨_, rt⟩ := cellOk.2 hr
      cases rt.points
  · rintro array start len rfl
    cases hr : c.ref
    · exact absurd (cellOk.1 hr) (by simp [pointsBelow])
    · obtain ⟨_, rt⟩ := cellOk.2 hr
      rw [Option.some.inj rt.points]
      exact rt.liesIn

/-- Unpacked label components for an indexed place `.index base i`. This is data. -/
public structure IndexPlaceInfo where
  /-- the view label of the base place -/
  view : PlaceLabel
  /-- the label tree of the index atom -/
  idxLabel : LabelTree
  /-- the leaf secrecy bit of the element label -/
  secret : Bool

/-- Evidence that `placeLabel` accepted `.index base i` with components `info`. This is proof-only
evidence. -/
public structure IndexPlaceLabelOk (cells : List Cell) (base : Place) (i : Atom) (l : PlaceLabel)
    (info : IndexPlaceInfo) : Prop where
  /-- `viewPlace` accepts `base` with `info.view` -/
  viewOk : viewPlace cells base = .ok info.view
  /-- `atomLabel` accepts `i` with `info.idxLabel` -/
  idxOk : atomLabel cells i = .ok info.idxLabel
  /-- the base view has leaf tree `.leaf info.secret` -/
  viewTree : info.view.tree = .leaf info.secret
  /-- the resulting label has leaf tree `.leaf info.secret` -/
  labelTree : l.tree = .leaf info.secret
  /-- the resulting index taint combines the base index taint and `info.idxLabel.isSecret` -/
  indexEq : l.index = (info.view.index || info.idxLabel.isSecret)

/-- Unpacking `placeLabel` on an indexed place yields its base view, index label, and element
secrecy bit. -/
public theorem placeLabel_index {cells : List Cell} {base : Place} {i : Atom} {l : PlaceLabel}
    (hl : placeLabel cells (.index base i) = .ok l) :
    ∃ info : IndexPlaceInfo, IndexPlaceLabelOk cells base i l info := by
  have e :
    placeLabel cells (.index base i) =
      (do
        let index ← atomLabel cells i
        let view ← viewPlace cells base
        match view.tree with
        | .leaf _ =>
          return { view with index := view.index || index.isSecret }
        | .node _ _ =>
          refuse "an array or slice cannot have a per-field struct label") := by
    cases base <;> rfl
  rw [e] at hl
  obtain ⟨li, hi, hl⟩ := bind_eq_ok hl
  obtain ⟨view, hv, hl⟩ := bind_eq_ok hl
  cases ht : view.tree <;> simp only [ht, refuse, pure, Except.pure] at hl
  · cases hl
    exact ⟨⟨view, li, _⟩, ⟨hv, hi, ht, rfl, rfl⟩⟩
  · cases hl

/-- Appending a single field index to a path composes `LabelTree.atPath` with `LabelTree.field`. -/
private theorem atPath_append (t : LabelTree) (sel : List Nat) (k : Nat) :
    t.atPath (sel ++ [k]) = (t.atPath sel).field k := by
  induction sel generalizing t with
  | nil => rfl
  | cons _ _ ih => simp [LabelTree.atPath, ih]

/-- A place paired with its word width, checked label, and resolved path. This is data. -/
public structure PlaceQuery where
  /-- the target word width -/
  width : Width
  /-- the place being resolved -/
  place : Place
  /-- the checked place label -/
  label : PlaceLabel
  /-- the resolved store path -/
  path : Path

/-- Evidence that `q.place` checks at `q.label` in `cells` and resolves to `q.path` in `st`. This
is proof-only evidence. -/
public structure PlaceResolveOk (cells : List Cell) (st : State) (q : PlaceQuery) : Prop where
  /-- `placeLabel` accepts `q.place` with `q.label` -/
  checked : placeLabel cells q.place = .ok q.label
  /-- `q.place` resolves to `q.path` in `st` -/
  resolved : q.place.resolve q.width st = some q.path

/-- Resolving an indexed place `.index base idx` yields `LiesIn` given the induction hypothesis on
`base`. -/
private theorem Holds.resolve_index {cells : List Cell} {st : State} {q : PlaceQuery}
    (h : Holds cells st) (ok : PlaceResolveOk cells st q) :
    ∀ {base : Place} {idx : Atom},
      q.place = .index base idx →
        (∀ {lb pb},
          placeLabel cells base = .ok lb →
            base.resolve q.width st = some pb → LiesIn cells pb lb.tree) →
        LiesIn cells q.path q.label.tree := by
  intro base idx eq ih
  have hl := ok.checked
  have hr := ok.resolved
  rw [eq] at hl hr
  obtain ⟨info, idxOk⟩ := placeLabel_index hl
  rw [idxOk.labelTree]
  simp only [Place.resolve] at hr
  split at hr <;> try simp only [reduceCtorEq] at hr
  rename_i bp _ hbp _
  have views :
    ∀ v,
      st.get bp = some v →
        (∀ elems, v = .agg elems → LiesIn cells bp (.leaf info.secret)) ∧
          (∀ array start len,
            v = .slice array start len → LiesIn cells array (.leaf info.secret)) := by
    intro v got
    cases hbase : base with
    | var i =>
      rw [hbase] at hbp
      have hvo := idxOk.viewOk
      rw [hbase] at hvo
      simp only [Place.resolve] at hbp
      split at hbp <;> cases hbp
      simpa [idxOk.viewTree] using h.resolve_view hvo ‹_› got
    | _ =>
      have hvo := idxOk.viewOk
      rw [hbase] at hvo
      have lies := ih (by rwa [hbase]) hbp
      refine ⟨fun _ _ => by rwa [← idxOk.viewTree], fun _ _ _ hv => ?_⟩
      have hfree := h.get_free (pr := ⟨bp, info.view.tree, v⟩) lies got
      subst hv
      simp [pointsBelow] at hfree
  split at hr
  · rename_i hget
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr]
    obtain ⟨tc, at_⟩ := (views _ hget).1 _ rfl
    exact
      ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq, LabelTree.field]⟩⟩
  · rename_i hget
    split at hr <;> try simp only [reduceCtorEq] at hr
    rw [← Option.some.inj hr]
    obtain ⟨tc, at_⟩ := (views _ hget).2 _ _ _ rfl
    exact
      ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq, LabelTree.field]⟩⟩
  · simp only [reduceCtorEq] at hr

/-- Resolving a dereference place `.deref (.var idx)` yields `LiesIn`. -/
private theorem Holds.resolve_deref {cells : List Cell} {st : State} {q : PlaceQuery}
    (h : Holds cells st) (ok : PlaceResolveOk cells st q) :
    ∀ {idx : Nat}, q.place = .deref (.var idx) → LiesIn cells q.path q.label.tree := by
  intro idx eq
  have hl := ok.checked
  have hr := ok.resolved
  rw [eq] at hl hr
  obtain ⟨lr, hlr, hlab⟩ := bind_eq_ok hl
  rw [← Except.ok.inj hlab]
  simp only [refLabel] at hlr
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hlr <;> try cases hlr
  cases hcr : c.ref <;>
    simp only [hcr, refuse, ite_true, ite_false, reduceCtorEq, Except.ok.injEq] at hlr
  subst hlr
  simp only [Place.resolve] at hr
  split at hr <;> try simp only [reduceCtorEq] at hr
  rename_i lt
  split at lt <;> cases lt
  split at hr <;> try simp only [reduceCtorEq] at hr
  rename_i _ hget
  rw [get_var ‹_›] at hget
  obtain ⟨_, rt⟩ := (h.cell idx c _ hc hget).2 hcr
  rw [← Option.some.inj hr, Option.some.inj rt.points]
  exact rt.liesIn

/-- A place the check accepts resolves into a cell that holds no reference and whose sub-tree at
`path.sel` is the place's label tree. -/
public theorem Holds.resolve {cells : List Cell} {st : State} {q : PlaceQuery} (h : Holds cells st)
    (ok : PlaceResolveOk cells st q) : LiesIn cells q.path q.label.tree := by
  match hp : q.place with
  | .var idx =>
    have hl := ok.checked
    have hr := ok.resolved
    rw [hp] at hl hr
    simp only [placeLabel] at hl
    rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl <;> try cases hl
    cases hcr : c.ref <;>
      simp only [hcr, refuse, ite_true, ite_false, reduceCtorEq, Except.ok.injEq] at hl
    simp only [Place.resolve] at hr
    split at hr <;> try simp only [reduceCtorEq] at hr
    have lt' := Nat.lt_of_lt_of_eq ‹idx < st.cells.length› h.length
    rw [← Option.some.inj hr, ← hl]
    refine
      ⟨c,
        ⟨by
          have := h.length
          dsimp only
          omega, ?_, hcr, rfl⟩⟩
    show cells[cells.length - 1 - (st.cells.length - 1 - idx)]? = _
    rw [h.length, index_of_level lt', hc]
  | .field base k =>
    have hl := ok.checked
    have hr := ok.resolved
    rw [hp] at hl hr
    obtain ⟨lb, hb, hdone⟩ := bind_eq_ok hl
    rw [← Except.ok.inj hdone]
    simp only [Place.resolve] at hr
    split at hr <;> try cases hr
    rename_i bp hbp
    rw [← Option.some.inj hr]
    obtain ⟨tc, at_⟩ := h.resolve (q := ⟨q.width, base, lb, bp⟩) ⟨hb, hbp⟩
    exact ⟨tc, ⟨at_.rootLt, at_.cell, at_.noRef, by simp [atPath_append, at_.labelEq]⟩⟩
  | .index base i =>
    exact h.resolve_index ok hp fun hb hr' => h.resolve (q := ⟨q.width, base, _, _⟩) ⟨hb, hr'⟩
  | .deref (.var idx) => exact h.resolve_deref ok hp
  | .deref (.field ..) | .deref (.index ..) |
    .deref (.deref ..) =>
    have hl := ok.checked
    rw [hp] at hl
    cases hl
termination_by sizeOf q.place
decreasing_by
  · simp [hp]
    omega
  · simp [hp]
    omega

/-- Two stores related by `Rel` have the same number of cells. -/
public theorem Rel.length {env : RelEnv} {st₁ st₂ : State} (rel : Rel env st₁ st₂) :
    st₁.cells.length = st₂.cells.length :=
  rel.holds₁.length.trans rel.holds₂.length.symm

/-- A store path paired with its label tree. This is data. -/
public structure PathTree where
  /-- the store path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree

/-- Two related stores agree at a path into a cell according to its `LabelTree`. -/
public theorem Rel.get_agree {env : RelEnv} {sp : Pair State} {pt : PathTree}
    (rel : Rel env sp.left sp.right) (lies : LiesIn env.cells pt.path pt.tree) :
    ∀ {vp : Pair Val},
      sp.left.get pt.path = some vp.left ∧ sp.right.get pt.path = some vp.right →
        ValAgree pt.tree vp.left vp.right := by
  intro vp ⟨g₁, g₂⟩
  obtain ⟨_, at_⟩ := lies
  rw [get_eq (Nat.lt_of_lt_of_eq at_.rootLt rel.holds₁.length.symm), rel.holds₁.length] at g₁
  rw [get_eq (Nat.lt_of_lt_of_eq at_.rootLt rel.holds₂.length.symm), rel.holds₂.length] at g₂
  rcases hc₁ : sp.left.cells[env.cells.length - 1 - pt.path.root]? with _ | c₁ <;> rw [hc₁] at g₁
  · cases g₁
  rcases hc₂ : sp.right.cells[env.cells.length - 1 - pt.path.root]? with _ | c₂ <;> rw [hc₂] at g₂
  · cases g₂
  rw [← at_.labelEq]
  exact ValAgree.atPath ((rel.same _ _ at_.cell).2 at_.noRef c₁ c₂ hc₁ hc₂) g₁ g₂

/-- Two related stores agree at a path into a cell whose label tree has no secret part. -/
public theorem Rel.get_same {env : RelEnv} {st₁ st₂ : State} {pt : PathTree} (rel : Rel env st₁ st₂)
    (lies : LiesIn env.cells pt.path pt.tree) (pub : pt.tree.isSecret = false) :
    st₁.get pt.path = st₂.get pt.path := by
  obtain ⟨tc, at_⟩ := lies
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  have lt := at_.rootLt
  rw [get_eq (by omega : pt.path.root < st₁.cells.length), l₁,
    get_eq (by omega : pt.path.root < st₂.cells.length), l₂]
  have hc₁ :=
    List.getElem?_eq_getElem (show env.cells.length - 1 - pt.path.root < st₁.cells.length by omega)
  have hc₂ :=
    List.getElem?_eq_getElem (show env.cells.length - 1 - pt.path.root < st₂.cells.length by omega)
  rw [hc₁, hc₂]
  exact
    ValAgree.get_eq_of_not_isSecret ((rel.same _ _ at_.cell).2 at_.noRef _ _ hc₁ hc₂)
      (by rwa [at_.labelEq])

/-- Two related stores agree at a path that a place of public-tree root resolves to. -/
public theorem Rel.lies {env : RelEnv} {st₁ st₂ : State} {q : PlaceQuery} (rel : Rel env st₁ st₂)
    (ok : PlaceResolveOk env.cells st₁ q) (pub : q.label.tree.isSecret = false) :
    st₁.get q.path = st₂.get q.path :=
  rel.get_same (pt := ⟨q.path, q.label.tree⟩) (rel.holds₁.resolve ok) pub

/-- Any place accepted by `placeLabel` is also accepted by `viewPlace` with the same label. -/
private theorem viewPlace_of_placeLabel {cells : List Cell} {p : Place} {l : PlaceLabel}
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

/-- Variable case of `Rel.view_eq`. -/
private theorem Rel.view_eq_var {env : RelEnv} {sp : Pair State} {width : Width}
    (rel : Rel env sp.left sp.right) :
    ∀ {idx : Nat} {l : PlaceLabel},
      viewPlace env.cells (.var idx) = .ok l →
        (Place.var idx).resolve width sp.left = (Place.var idx).resolve width sp.right ∧
          (l.tree.isSecret = false →
            ∀ path,
              (Place.var idx).resolve width sp.left = some path →
                sp.left.get path = sp.right.get path) := by
  intro idx l hl
  simp only [viewPlace, viewLabel] at hl
  rcases hc : env.cells[idx]? with _ | c <;> rw [hc] at hl <;> try cases hl
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ := Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm
  have lt₂ := Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm
  refine ⟨by simp [Place.resolve, lt₂, rel.length], fun pub path hp => ?_⟩
  simp only [Place.resolve, lt₁, ite_true, Option.some.injEq] at hp
  subst hp
  rw [get_var lt₁, rel.length, get_var lt₂]
  cases hcr : c.ref with
  | true => exact (rel.same idx c hc).1 hcr (LabelTree.not_allSecret_of_not_isSecret pub)
  | false =>
    have hv₁ := List.getElem?_eq_getElem lt₁
    have hv₂ := List.getElem?_eq_getElem lt₂
    rw [hv₁, hv₂, ValAgree.eq_of_not_isSecret pub ((rel.same idx c hc).2 hcr _ _ hv₁ hv₂)]

/-- Dereference-of-variable case of `Rel.view_eq`. -/
private theorem Rel.view_eq_deref {env : RelEnv} {sp : Pair State} {width : Width}
    (rel : Rel env sp.left sp.right) :
    ∀ {idx : Nat} {l : PlaceLabel},
      viewPlace env.cells (.deref (.var idx)) = .ok l →
        l.tree.allSecret = false →
        (Place.deref (.var idx)).resolve width sp.left =
            (Place.deref (.var idx)).resolve width sp.right ∧
          (l.tree.isSecret = false →
            ∀ path,
              (Place.deref (.var idx)).resolve width sp.left = some path →
                sp.left.get path = sp.right.get path) := by
  intro idx l hl nas
  have hpl : placeLabel env.cells (.deref (.var idx)) = .ok l := hl
  obtain ⟨lr, hlr, hp⟩ := bind_eq_ok hpl
  cases hp
  simp only [refLabel] at hlr
  rcases hc : env.cells[idx]? with _ | c <;> rw [hc] at hlr <;> try cases hlr
  cases hcr : c.ref <;>
    simp only [hcr, refuse, ite_true, ite_false, reduceCtorEq, Except.ok.injEq] at hlr
  subst hlr
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ := Nat.lt_of_lt_of_eq lt rel.holds₁.length.symm
  have lt₂ := Nat.lt_of_lt_of_eq lt rel.holds₂.length.symm
  exact
    ⟨by
      simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂,
        (rel.same idx c hc).1 hcr nas],
      fun pub path hp => rel.lies (q := ⟨width, .deref (.var idx), _, path⟩) ⟨hpl, hp⟩ pub⟩

/-- Two related stores resolve a place whose labels are not all-secret and whose index is public
to the same path, and agree at it according to `l.tree`. -/
public theorem Rel.view_eq {env : RelEnv} {st₁ st₂ : State} {width : Width}
    (rel : Rel env st₁ st₂) :
    ∀ {p : Place} {l : PlaceLabel},
      viewPlace env.cells p = .ok l →
        l.tree.allSecret = false →
        l.index = false →
        p.resolve width st₁ = p.resolve width st₂ ∧
          (l.tree.isSecret = false →
            ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path)
  | .var _, _, hl, _, _ => rel.view_eq_var (sp := ⟨st₁, st₂⟩) hl
  | .field base k, l, hl, nas, index => by
    have hpl : placeLabel env.cells (.field base k) = .ok l := hl
    obtain ⟨lb, hlb, hdone⟩ := bind_eq_ok hpl
    cases hdone
    have nasB : lb.tree.allSecret = false := by
      cases h : lb.tree.allSecret
      · rfl
      · cases hlt : lb.tree <;> simp_all [LabelTree.field, LabelTree.allSecret]
    have ih := (rel.view_eq (width := width) (viewPlace_of_placeLabel hlb) nasB index).1
    exact
      ⟨by simp only [Place.resolve, ih], fun pub path hp =>
        rel.lies (q := ⟨width, .field base k, _, path⟩) ⟨hpl, hp⟩ pub⟩
  | .index base i, l, hl, nas, index => by
    have hpl : placeLabel env.cells (.index base i) = .ok l := hl
    obtain ⟨info, ok⟩ := placeLabel_index hpl
    have hs : info.secret = false := by
      cases hs' : info.secret <;> simp_all [ok.labelTree, LabelTree.allSecret]
    have pub : info.view.index = false ∧ info.idxLabel.isSecret = false :=
      Bool.or_eq_false_iff.mp (ok.indexEq.symm.trans index)
    have ih :=
      rel.view_eq (width := width) ok.viewOk (by simp [ok.viewTree, hs, LabelTree.allSecret]) pub.1
    have hi := rel.atom_scalar (q := ⟨width, i, info.idxLabel⟩) (ty := .usize) ⟨ok.idxOk, pub.2⟩
    refine ⟨?_, fun pub' path hp => rel.lies (q := ⟨width, .index base i, l, path⟩) ⟨hpl, hp⟩ pub'⟩
    cases hr : base.resolve width st₂ <;> cases hn : i.evalScalar width st₂.cells .usize <;>
      simp only [Place.resolve, ih.1, hi, hr, hn]
    · rename_i basePath _
      rw [ih.2 (by simp [ok.viewTree, hs, LabelTree.isSecret]) basePath (ih.1.trans hr)]
  | .deref (.var _), _, hl, nas, _ => rel.view_eq_deref (sp := ⟨st₁, st₂⟩) hl nas
  | .deref (.field ..), _, hl, _, _ | .deref (.index ..), _, hl, _, _ | .deref (.deref ..), _, hl,
    _, _ => by cases hl

/-- A place paired with its target word width and checked `PlaceLabel`. This is data. -/
public structure PlaceCheck where
  /-- the target word width -/
  width : Width
  /-- the place being resolved -/
  place : Place
  /-- the checked place label -/
  label : PlaceLabel

/-- Evidence that `pc.place` checks to a non-all-secret label with public index in `cells`. This
is proof-only evidence. -/
public structure PublicPlaceOk (cells : List Cell) (pc : PlaceCheck) : Prop where
  /-- `placeLabel` accepts `pc.place` with `pc.label` -/
  checked : placeLabel cells pc.place = .ok pc.label
  /-- `pc.label.tree` is not all-secret -/
  notAllSecret : pc.label.tree.allSecret = false
  /-- `pc.label.index` is public -/
  pubIndex : pc.label.index = false

/-- Two related stores resolve a non-all-secret, public-index place to the same path. -/
public theorem Rel.resolve_eq {env : RelEnv} {st₁ st₂ : State} {pc : PlaceCheck}
    (rel : Rel env st₁ st₂) (ok : PublicPlaceOk env.cells pc) :
    pc.place.resolve pc.width st₁ = pc.place.resolve pc.width st₂ :=
  (rel.view_eq (viewPlace_of_placeLabel ok.checked) ok.notAllSecret ok.pubIndex).1

/-- Premises for preserving `Rel` when writing agreeing values into two stores at `pt`. This is
proof-only evidence. -/
public structure SetAgreeOk (env : RelEnv) (sp sp' : Pair State) (pt : PathTree) (vp : Pair Val) :
    Prop where
  /-- `pt.path` lies in a non-reference cell of label `pt.tree` -/
  lies : LiesIn env.cells pt.path pt.tree
  /-- the two written values agree at `pt.tree` -/
  agree : ValAgree pt.tree vp.left vp.right
  /-- the first updated store satisfies `Holds` -/
  holds₁ : Holds env.cells sp'.left
  /-- the second updated store satisfies `Holds` -/
  holds₂ : Holds env.cells sp'.right
  /-- writing `vp.left` at `pt.path` produces `sp'.left` -/
  set₁ : sp.left.set pt.path vp.left = some sp'.left
  /-- writing `vp.right` at `pt.path` produces `sp'.right` -/
  set₂ : sp.right.set pt.path vp.right = some sp'.right

/-- Writing values that agree at `pt.tree` at `pt.path` into two related stores keeps them
related. -/
public theorem Rel.set_agree {env : RelEnv} {sp sp' : Pair State} {pt : PathTree} {vp : Pair Val}
    (rel : Rel env sp.left sp.right) (ok : SetAgreeOk env sp sp' pt vp) :
    Rel env sp'.left sp'.right := by
  obtain ⟨tc, at_⟩ := ok.lies
  have agree := ok.agree
  have holds₁ := ok.holds₁
  have holds₂ := ok.holds₂
  have s₁ := ok.set₁
  have s₂ := ok.set₂
  rcases sp' with ⟨st₁', st₂'⟩
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  have lt := at_.rootLt
  dsimp only at s₁ s₂ ⊢
  unfold State.set at s₁ s₂
  rw [cellAt_eq (by omega), l₁] at s₁
  rw [cellAt_eq (by omega), l₂] at s₂
  rcases hc₁ : sp.left.cells[env.cells.length - 1 - pt.path.root]? with _ | c₁ <;>
    rcases hc₂ : sp.right.cells[env.cells.length - 1 - pt.path.root]? with _ | c₂ <;>
    rw [hc₁] at s₁ <;>
    rw [hc₂] at s₂ <;>
    try simp only [reduceCtorEq] at s₁ s₂
  rcases hs₁ : c₁.set pt.path.sel vp.left with _ | c₁' <;>
    rcases hs₂ : c₂.set pt.path.sel vp.right with _ | c₂' <;>
    rw [hs₁] at s₁ <;>
    rw [hs₂] at s₂ <;>
    try simp only [reduceCtorEq] at s₁ s₂
  cases s₁
  cases s₂
  refine
      ⟨holds₁, holds₂, fun idx c hc => ⟨fun r nas => ?_, fun nr w₁ w₂ hw₁ hw₂ => ?_⟩,
        fun idx a₁ a₂ sa₁ sa₂ n₁ n₂ g₁ g₂ => ?_, rel.world⟩ <;>
    by_cases e : env.cells.length - 1 - pt.path.root = idx
  · subst e
    rw [at_.cell] at hc
    cases hc
    exact absurd at_.noRef (by simp [r])
  · rw [List.getElem?_set_ne e, List.getElem?_set_ne e]
    exact (rel.same idx c hc).1 r nas
  · subst e
    rw [at_.cell] at hc
    cases hc
    rw [List.getElem?_set_self (by omega)] at hw₁ hw₂
    cases hw₁
    cases hw₂
    exact
      ValAgree.set_agree ((rel.same _ _ at_.cell).2 at_.noRef c₁ c₂ hc₁ hc₂) (by rwa [at_.labelEq])
        hs₁ hs₂
  · rw [List.getElem?_set_ne e] at hw₁ hw₂
    exact (rel.same idx c hc).2 nr w₁ w₂ hw₁ hw₂
  · subst e
    exact absurd ((holds₁.cell _ _ _ at_.cell g₁).1 at_.noRef) (by simp [pointsBelow])
  · rw [List.getElem?_set_ne e] at g₁ g₂
    exact rel.sliceLen idx a₁ a₂ sa₁ sa₂ n₁ n₂ g₁ g₂

end Millipede.LabelSound
