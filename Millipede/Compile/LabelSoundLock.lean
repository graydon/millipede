module

public import Millipede.Compile.LabelSoundRun

/-!
# Two runs of a term the label check accepts

Two runs of a term that Core's label check accepts under a public program counter, from stores
that `Rel` relates and against oracles that agree on public calls, end in related stores. Their
signals agree unless the check's outcome says that the term may leave early under a secret
program counter: both finish normally, with the same value when the value is public, or both
leave by the same `break`, `continue` or `return`, with the same returned value when the result
is public. `lock` proves this by structural induction over the term, as `runMode` proves its facts
about one run.

Where a term branches on a secret, or goes on in one run after the other has left early, the
check has raised the program counter, so `runMode` confines what each run does there to secret
cells and `Rel.keeps` relates the ends. A call meets its callee's guarantee: a function's from the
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
@[expose]
public def Agree (scope : Scope) (value : LabelTree) : Signal → Signal → Prop
  | .normal v₁, .normal v₂ => ValAgree value v₁ v₂
  | .brk, .brk | .cont, .cont => True
  | .ret v₁, .ret v₂ => ValAgree scope.result v₁ v₂
  | _, _ => False

/-- Signal agreement is monotone in the normal-value label tree. -/
private theorem Agree.mono {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (le : ∀ v₁ v₂, ValAgree v v₁ v₂ → ValAgree v' v₁ v₂) :
    Agree scope v' s₁ s₂ := by cases s₁ <;> cases s₂ <;> simp_all [Agree]

/-- Signals that agree leave early together. -/
private theorem Agree.early {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.early = s₂.early := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Early signals that agree do so whatever the label of the value. -/
private theorem Agree.of_early {scope : Scope} {v v' : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) (early : s₁.early = true) : Agree scope v' s₁ s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.early]

/-- Every aggregate cell in `st'` was already an aggregate of the same length in `st`. -/
private def AggLenKept (st st' : State) : Prop :=
  ∀ (idx : Nat) (es' : List Val),
    st'.cells[idx]? = some (.agg es') →
      ∃ es, st.cells[idx]? = some (.agg es) ∧ es'.length = es.length

/-- Aggregate lengths are preserved from a store to itself. -/
private theorem AggLenKept.refl (st : State) : AggLenKept st st := fun _ _ h => ⟨_, h, rfl⟩

/-- Aggregate-length preservation is transitive across store transitions. -/
private theorem AggLenKept.trans {s₁ s₂ s₃ : State} (h₁ : AggLenKept s₁ s₂)
    (h₂ : AggLenKept s₂ s₃) : AggLenKept s₁ s₃ := by
  intro idx es' h
  obtain ⟨es₂, h₂', l₂⟩ := h₂ idx es' h
  obtain ⟨es₁, h₁', l₁⟩ := h₁ idx es₂ h₂'
  exact ⟨es₁, h₁', l₂.trans l₁⟩

/-- Popping the pushed top cell preserves `AggLenKept` for the remaining cells. -/
private theorem AggLenKept.of_pop {st st' : State} {v : Val} (h : AggLenKept (st.push v) st') :
    AggLenKept st st'.pop := by
  intro idx es' h2
  simp only [State.pop, List.getElem?_tail] at h2
  obtain ⟨es, h1, hlen⟩ := h (idx + 1) es' h2
  exact ⟨es, by simpa [State.push] using h1, hlen⟩

/-- Every reference cell in `cells` keeps its exact value from `st` to `st'`. -/
private def RefsKept (cells : List Cell) (st st' : State) : Prop :=
  ∀ (idx : Nat) (c : Cell), cells[idx]? = some c → c.ref = true → st'.cells[idx]? = st.cells[idx]?

/-- Reference-cell preservation is transitive across store transitions. -/
private theorem RefsKept.trans {cells : List Cell} {s₁ s₂ s₃ : State} (h₁ : RefsKept cells s₁ s₂)
    (h₂ : RefsKept cells s₂ s₃) : RefsKept cells s₁ s₃ := fun idx c hc hr =>
  (h₂ idx c hc hr).trans (h₁ idx c hc hr)

/-- Writing to a path that lies in a non-reference cell leaves every reference cell unchanged. -/
private theorem RefsKept.of_set {cells : List Cell} {st st' : State} {w : StoreSet}
    (h : Holds cells st) (lies : LiesIn cells w.path w.tree) (hs : st.set w.path w.val = some st') :
    RefsKept cells st st' := by
  intro idx c hc hr
  obtain ⟨targetCell, at_⟩ := lies
  unfold State.set at hs
  split at hs <;> try cases hs
  split at hs <;> cases hs
  have hne : st.cells.length - 1 - w.path.root ≠ idx := by
    intro eq
    rw [h.length] at eq
    subst eq
    rw [at_.cell] at hc
    cases hc
    simp [at_.noRef] at hr
  simp [List.getElem?_set_ne hne]

/-- A `getD` default-false lookup returning `true` implies `xs[idx]? = some true`. -/
private theorem getElem?_eq_some_true_of_getD {xs : List Bool} {idx : Nat}
    (h : xs.getD idx false = true) : xs[idx]? = some true := by
  simp only [List.getD_eq_getElem?_getD] at h
  cases hg : xs[idx]? <;> simp_all

/-- Pushing onto a checking mode preserves `isSome = true` in reverse. -/
private theorem isSome_of_pushMode {mode : Option (List Bool)} {b : Bool}
    (h : (pushMode mode b).isSome = true) : mode.isSome = true := by
  cases mode <;> simp_all [pushMode]

/-- Labels, active cells, and optional fixed-length tracking mode for `RelMode`. This is data. -/
private structure ModeEnv where
  /-- the function-label map -/
  labels : Callee → Option FnLabels
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the optional fixed-length flags, innermost first -/
  mode : Option (List Bool)

/-- `ModeEnv.toRel` drops the fixed-length mode from `me` to form a plain `RelEnv`. -/
private abbrev ModeEnv.toRel (me : ModeEnv) : RelEnv :=
  ⟨me.labels, me.cells⟩

/-- `ModeEnv.push` adds a new cell and fixed-length flag onto `me`. -/
private abbrev ModeEnv.push (me : ModeEnv) (c : Cell) (b : Bool) : ModeEnv :=
  ⟨me.labels, c :: me.cells, pushMode me.mode b⟩

/-- `RelMode` denotes plain `Rel` when `me.mode = none`, or `RelLens` with fixed-length tracking
when `me.mode = some lens`. -/
private abbrev RelMode (me : ModeEnv) (st₁ st₂ : State) : Prop :=
  match me.mode with
  | none => Rel me.toRel st₁ st₂
  | some lens => RelLens ⟨me.labels, me.cells, lens⟩ st₁ st₂

/-- `RelMode` always implies the underlying plain `Rel`. -/
private theorem RelMode.rel {me : ModeEnv} {st₁ st₂ : State} (r : RelMode me st₁ st₂) :
    Rel me.toRel st₁ st₂ := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none => exact r
  | some _ => exact RelLens.rel r

/-- `RelMode` under fixed-length mode `some lens` yields `RelLens`. -/
private theorem RelMode.toLens {me : ModeEnv} {lens : List Bool} {st₁ st₂ : State}
    (r : RelMode me st₁ st₂) (hm : me.mode = some lens) :
    RelLens ⟨me.labels, me.cells, lens⟩ st₁ st₂ := by
  rcases me with ⟨labels, cells, mode⟩
  dsimp only at hm
  subst hm
  exact r

/-- Stepping the clock of both stores preserves `RelMode`. -/
private theorem RelMode.tick {me : ModeEnv} {st₁ st₂ : State} (r : RelMode me st₁ st₂) :
    RelMode me st₁.tick st₂.tick := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none => exact Rel.tick r
  | some _ => exact RelLens.tick r

/-- Popping the top cell from both stores preserves `RelMode`. -/
private theorem RelMode.pop {me : ModeEnv} {c : Cell} {b : Bool} {st₁ st₂ : State}
    (r : RelMode (me.push c b) st₁ st₂) : RelMode me st₁.pop st₂.pop := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none => exact Rel.pop r
  | some _ => exact RelLens.pop r

/-- Pushing two reference-free values satisfying `FreePushOk` preserves `RelMode`. -/
private theorem RelMode.push_free {me : ModeEnv} {st₁ st₂ : State} {p : FreePush}
    (r : RelMode me st₁ st₂) (ok : FreePushOk p me.mode.isSome) :
    RelMode (me.push ⟨p.tree, false⟩ p.fixedLen) (st₁.push p.val₁) (st₂.push p.val₂) := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none =>
    exact
      Rel.push r (p := ⟨⟨p.tree, false⟩, p.val₁, p.val₂⟩)
        ⟨⟨fun _ => ok.free₁, nofun⟩, ⟨fun _ => ok.free₂, nofun⟩, nofun, fun _ => ok.agree,
          fun a₁ a₂ s₁ s₂ n₁ n₂ h _ => by
          have hf := ok.free₁
          dsimp only at h
          rw [h] at hf
          simp [pointsBelow] at hf⟩
  | some _ => exact RelLens.push_free r ⟨ok.free₁, ok.free₂, ok.agree, fun _ => ok.arrLen rfl⟩

/-- Premises for lifting a plain `Rel` on updated stores back into `RelMode`. This is proof-only
evidence. -/
private structure ModeRelUpgradeOk (me : ModeEnv) (st₁ st₂ st₁' st₂' : State) : Prop where
  /-- the updated stores satisfy plain `Rel` -/
  rel' : Rel me.toRel st₁' st₂'
  /-- reference cells in the first store are unchanged -/
  ref₁ : RefsKept me.cells st₁ st₁'
  /-- reference cells in the second store are unchanged -/
  ref₂ : RefsKept me.cells st₂ st₂'
  /-- under fixed-length mode, aggregate cell lengths in the first store are kept -/
  agg₁ : me.mode.isSome = true → AggLenKept st₁ st₁'
  /-- under fixed-length mode, aggregate cell lengths in the second store are kept -/
  agg₂ : me.mode.isSome = true → AggLenKept st₂ st₂'

/-- A plain `Rel` on updated stores lifts to `RelMode` when reference cells and aggregate lengths
are preserved. -/
private theorem RelMode.of_rel {me : ModeEnv} {st₁ st₂ st₁' st₂' : State} (r : RelMode me st₁ st₂)
    (ok : ModeRelUpgradeOk me st₁ st₂ st₁' st₂') : RelMode me st₁' st₂' := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none => exact ok.rel'
  | some lens =>
    refine ⟨ok.rel', ?_, ?_, ?_⟩
    · intro idx c es₁' es₂' hc hl nr g₁' g₂'
      obtain ⟨es₁, g₁, h1⟩ := ok.agg₁ rfl idx es₁' g₁'
      obtain ⟨es₂, g₂, h2⟩ := ok.agg₂ rfl idx es₂' g₂'
      have heq := RelLens.arrLen r idx c es₁ es₂ hc hl nr g₁ g₂
      omega
    · intro idx c p₁ p₂ hc hl hr g₁' g₂'
      rw [ok.ref₁ idx c hc hr] at g₁'
      rw [ok.ref₂ idx c hc hr] at g₂'
      exact RelLens.refLen r idx c p₁ p₂ hc hl hr g₁' g₂'
    · intro idx c p hc hl hr gor'
      refine RelLens.refTarget r idx c p hc hl hr ?_
      rcases gor' with h | h
      · rw [ok.ref₁ idx c hc hr] at h
        exact .inl h
      · rw [ok.ref₂ idx c hc hr] at h
        exact .inr h

/-- Premises for preserving `RelMode` across two confined store updates. This is proof-only
evidence. -/
private structure ModeKeepsOk (me : ModeEnv) (st₁ st₂ st₁' st₂' : State) : Prop where
  /-- the first store preserves public and reference cells -/
  keep₁ : Keeps me.cells st₁ st₁'
  /-- the second store preserves public and reference cells -/
  keep₂ : Keeps me.cells st₂ st₂'
  /-- the first updated store satisfies `Holds` -/
  holds₁ : Holds me.cells st₁'
  /-- the second updated store satisfies `Holds` -/
  holds₂ : Holds me.cells st₂'
  /-- under fixed-length mode, aggregate cell lengths in the first store are kept -/
  agg₁ : me.mode.isSome = true → AggLenKept st₁ st₁'
  /-- under fixed-length mode, aggregate cell lengths in the second store are kept -/
  agg₂ : me.mode.isSome = true → AggLenKept st₂ st₂'

/-- Two confined store updates that preserve aggregate lengths preserve `RelMode`. -/
private theorem RelMode.keeps {me : ModeEnv} {st₁ st₂ st₁' st₂' : State} (r : RelMode me st₁ st₂)
    (ok : ModeKeepsOk me st₁ st₂ st₁' st₂') : RelMode me st₁' st₂' :=
  RelMode.of_rel r
    ⟨Rel.keeps (RelMode.rel r) ⟨ok.keep₁, ok.keep₂, ok.holds₁, ok.holds₂⟩, fun idx c hc hr =>
      (ok.keep₁.same idx c hc).1 hr, fun idx c hc hr => (ok.keep₂.same idx c hc).1 hr, ok.agg₁,
      ok.agg₂⟩

/-- Premises for pushing a general cell under `RelMode`. This is proof-only evidence. -/
private structure ModePushOk (me : ModeEnv) (p : CellPush) (b : Bool) : Prop where
  /-- the plain `Rel` push premises hold -/
  relOk : RelPushOk me.cells p
  /-- under fixed-length mode with `b = true`, non-reference aggregates have equal length -/
  arrLen :
    me.mode.isSome = true →
      b = true →
      p.cell.ref = false →
      ∀ es₁ es₂, p.val₁ = .agg es₁ → p.val₂ = .agg es₂ → es₁.length = es₂.length
  /-- under fixed-length mode with `b = true`, reference values are identical -/
  refSame :
    ∀ lens,
      me.mode = some lens →
        b = true → p.cell.ref = true → ∀ p₁ p₂, p.val₁ = .ref p₁ → p.val₂ = .ref p₂ → p₁ = p₂
  /-- under fixed-length mode with `b = true`, reference targets lie in tracked whole cells -/
  refTarget :
    ∀ lens,
      me.mode = some lens →
        b = true →
        p.cell.ref = true →
        ∀ path,
          (p.val₁ = .ref path ∨ p.val₂ = .ref path) →
            path.root < me.cells.length ∧
              path.sel = [] ∧ lens[me.cells.length - 1 - path.root]? = some true

/-- Pushing a cell satisfying `ModePushOk` preserves `RelMode`. -/
private theorem RelMode.push {me : ModeEnv} {st₁ st₂ : State} {p : CellPush} {b : Bool}
    (r : RelMode me st₁ st₂) (ok : ModePushOk me p b) :
    RelMode (me.push p.cell b) (st₁.push p.val₁) (st₂.push p.val₂) := by
  rcases me with ⟨labels, cells, mode⟩
  cases mode with
  | none => exact Rel.push r ok.relOk
  | some lens =>
    exact RelLens.push r ⟨ok.relOk, ok.arrLen rfl, ok.refSame lens rfl, ok.refTarget lens rfl⟩

/-- Premises for preserving `RelMode` when only one of the two stores takes a confined step. This
is proof-only evidence. -/
private structure HalfKeepOk (me : ModeEnv) (st st' : State) : Prop where
  /-- the single store preserves public and reference cells -/
  keeps : Keeps me.cells st st'
  /-- the updated store satisfies `Holds` -/
  holds : Holds me.cells st'
  /-- under fixed-length mode, aggregate cell lengths are kept -/
  agg : me.mode.isSome = true → AggLenKept st st'

/-- Updating only the first store with a confined step preserves `RelMode`. -/
private theorem RelMode.keep₁ {me : ModeEnv} {st₁ st₂ st : State} (rel : RelMode me st₁ st₂)
    (ok : HalfKeepOk me st₁ st) : RelMode me st st₂ :=
  RelMode.keeps rel
    ⟨ok.keeps, Keeps.refl _ _, ok.holds, (RelMode.rel rel).holds₂, ok.agg, fun _ => .refl _⟩

/-- Updating only the second store with a confined step preserves `RelMode`. -/
private theorem RelMode.keep₂ {me : ModeEnv} {st₁ st₂ st : State} (rel : RelMode me st₁ st₂)
    (ok : HalfKeepOk me st₂ st) : RelMode me st₁ st :=
  RelMode.keeps rel
    ⟨Keeps.refl _ _, ok.keeps, (RelMode.rel rel).holds₁, ok.holds, fun _ => .refl _, ok.agg⟩

/-! ## Typed visits and aggregate lengths -/

/-- A list of values fitting `fields` has length equal to `fields.length`. -/
private theorem fieldsFit_length {width : Width} :
    ∀ {fields : TyList} {es : List Val},
      TypeSound.FieldsFit fields es width → es.length = fields.length
  | .nil, [], _ => rfl
  | .cons _ ts, _ :: es, ⟨_, rest⟩ => by
    simp only [List.length_cons, TyList.length, fieldsFit_length rest]

/-- An aggregate value never fits an enum type. -/
private theorem fits_enum_ne_agg {ps : TyList} {lin : Bool} {es : List Val} {width : Width}
    (h : TypeSound.Fits (.enum ps lin) (.agg es) width) : False := by
  simp [TypeSound.Fits, Ty.encode] at h

/-- Two values of the same type where the second is an aggregate are both aggregates of equal
length. -/
private theorem valOk_agg_len {frame : TypeSound.TyFrame} {t : Ty} {v₁ : Val} {es₂ : List Val}
    (ok₁ : TypeSound.ValOk frame t v₁) (ok₂ : TypeSound.ValOk frame t (.agg es₂)) :
    ∃ es₁, v₁ = .agg es₁ ∧ es₂.length = es₁.length := by
  by_cases hr : Lower.Ty.holdsRef t = true
  · rw [TypeSound.valOk_ref hr] at ok₁ ok₂
    rcases ok₁ with r₁ | ⟨pair₁, pOk₁⟩
    · rcases ok₂ with r₂ | ⟨_, pOk₂⟩
      · cases t <;> cases r₂
      · rw [pOk₂.tyEq] at r₁
        cases r₁
    · rcases ok₂ with r₂ | ⟨_, pOk₂⟩
      · rw [pOk₁.tyEq] at r₂
        cases r₂
      · have h2 := pOk₂.valEq
        cases h2
        exact ⟨[pair₁.valA, pair₁.valB], pOk₁.valEq, rfl⟩
  · have hnr : Lower.Ty.holdsRef t = false := Bool.eq_false_iff.mpr hr
    have f₁ := ok₁.fits hnr
    have f₂ := ok₂.fits hnr
    cases t with
    | unit => cases TypeSound.fits_unit.mp f₂
    | scalar _ =>
      obtain ⟨_, h, _⟩ := TypeSound.fits_scalar.mp f₂
      cases h
    | arr _ _ =>
      obtain ⟨es₁, a₁⟩ := TypeSound.fits_arr.mp f₁
      obtain ⟨_, a₂⟩ := TypeSound.fits_arr.mp f₂
      have h2 := a₂.valEq
      cases h2
      have hl₁ := a₁.lengthEq
      have hl₂ := a₂.lengthEq
      exact ⟨es₁, a₁.valEq, by omega⟩
    | struct _ _ =>
      obtain ⟨es₁, rfl, hf₁⟩ := TypeSound.fits_struct.mp f₁
      obtain ⟨_, h₂, hf₂⟩ := TypeSound.fits_struct.mp f₂
      cases h₂
      exact ⟨es₁, rfl, (fieldsFit_length hf₂).trans (fieldsFit_length hf₁).symm⟩
    | enum _ _ => exact absurd f₂ fits_enum_ne_agg
    | ref _ _
    | slice _ _ => simp [TypeSound.Fits, Ty.encode] at f₂
    | slots _ len =>
      simp only [TypeSound.Fits, Ty.encode] at f₁ f₂
      cases v₁ with
      | agg es₁ =>
        by_cases h₁ : es₁.length = len <;> simp [h₁] at f₁
        by_cases h₂ : es₂.length = len <;> simp [h₂] at f₂
        exact ⟨es₁, rfl, by omega⟩
      | _ => simp at f₁

/-- Two stores well-typed in the same `TyEnv` have identical lengths for every aggregate cell. -/
private theorem storeOk_aggLenKept {env : TypeSound.TyEnv} {st₁ st₂ : State}
    (ok₁ : TypeSound.StoreOk env st₁) (ok₂ : TypeSound.StoreOk env st₂) : AggLenKept st₁ st₂ := by
  intro idx es' h2
  have hlt : idx < env.tys.length := by
    rw [← ok₂.length]
    exact (List.getElem?_eq_some_iff.mp h2).1
  let level := env.tys.length - 1 - idx
  have hlevel : level < env.tys.length := by omega
  have ht : env.tys[level]? = some env.tys[level] := List.getElem?_eq_getElem hlevel
  have hlt₁ : idx < st₁.cells.length := by
    rw [ok₁.length]
    exact hlt
  have hv₁ : st₁.cells[idx]? = some st₁.cells[idx] := List.getElem?_eq_getElem hlt₁
  have cellAt_of :
    ∀ (s : State) (hl : s.cells.length = env.tys.length) (v : Val),
      s.cells[idx]? = some v → s.cellAt level = some v :=
    fun s hl v hv => by
    simp only [State.cellAt, hl, hlevel, ↓reduceIte]
    rwa [show env.tys.length - 1 - level = idx by omega]
  obtain ⟨es, heq, hlen⟩ :=
    valOk_agg_len (ok₁.cells level _ _ ht (cellAt_of st₁ ok₁.length _ hv₁))
      (ok₂.cells level _ _ ht (cellAt_of st₂ ok₂.length _ h2))
  rw [heq] at hv₁
  exact ⟨es, hv₁, hlen⟩

/-- Evidence that a visit `visit` has a typing `Run` and `Check.typeOf` derivation at `scope` and
`ty`. This is proof-only evidence. -/
public structure VisitRunAt (ctx : Ctx) (visit : Visit) (scope : TypeSound.Scope) (ty : Option Ty) :
    Prop where
  /-- the visit satisfies `TypeSound.Run` in `scope` -/
  run : TypeSound.Run ctx scope visit.exp visit.state
  /-- the visit's expression type-checks to `ty` in `scope` -/
  typed : Check.typeOf scope.check visit.exp = .ok ty

/-- A visit paired with its typing `Run` and `Check.typeOf` witness, used by `lockLens` to
preserve array lengths across whole writes and calls. -/
@[expose]
public def VisitRun (ctx : Ctx) (visit : Visit) : Prop :=
  ∃ scope ty, VisitRunAt ctx visit scope ty

/-- Evaluating a visit with a `VisitRun` witness preserves aggregate cell lengths. -/
private theorem typed_agg_len_eq {ctx : Ctx} {e : Exp} {st : State} {r : Outcome}
    (typed : VisitRun ctx ⟨e, st⟩) (ev : e.eval ctx st = some r) : AggLenKept st r.state := by
  obtain ⟨scope, ty, at_⟩ := typed
  exact
    storeOk_aggLenKept at_.run.ok.store
      (TypeSound.exp_ok ctx e scope st ty r at_.run at_.typed ev).1

/-- Every visit of a run of a term the checks accept has a `VisitRun` witness. -/
@[expose]
public def VisitsRun (ctx : Ctx) (e : Exp) : Prop :=
  ∀ scope st ty,
    TypeSound.Run ctx scope e st →
      Check.typeOf scope.check e = .ok ty → ∀ x ∈ visits ctx e st, VisitRun ctx x

/-- Every visit of an arm has a `VisitRun` witness. -/
@[expose]
public def ArmsRun (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => VisitsRun ctx arm ∧ ArmsRun ctx rest

/-- Selecting an arm from an `ArmsRun` list gives `VisitsRun` for that arm. -/
private theorem ArmsRun.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsRun ctx arms → Lower.Sim.armAt arms k = some arm → VisitsRun ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found
    exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsRun.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [Lower.Sim.armAt] at found

/-- `visitArm` at a valid arm index equals `visits` of the selected arm. -/
private theorem visitArm_of_armAt {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {st : State},
      Lower.Sim.armAt arms k = some arm → visitArm ctx arms k st = visits ctx arm st
  | .cons _ _, 0, _, _, found => by
    cases found
    rfl
  | .cons _ rest, k + 1, _, _, found => by
    simpa [visitArm] using visitArm_of_armAt (arms := rest) (k := k) found
  | .nil, _, _, _, found => by simp [Lower.Sim.armAt] at found

/-- `visitArm` at an out-of-bounds arm index is empty. -/
private theorem visitArm_none {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {st : State},
      Lower.Sim.armAt arms k = none → visitArm ctx arms k st = []
  | .nil, _, _, _ => by simp [visitArm]
  | .cons _ _, 0, _, found => by simp [Lower.Sim.armAt] at found
  | .cons _ rest, k + 1, _, found => by
    simpa [visitArm] using visitArm_none (arms := rest) (k := k) found

/-- Unpacked typing facts for a `let` binding's initializer and body. This is proof-only
evidence. -/
private structure LetBoundTyped (ctx : Check.Ctx) (ty : Ty) (bound body : Exp)
    (wholeTy boundTy : Option Ty) : Prop where
  /-- `bound` type-checks to `boundTy` -/
  boundOk : Check.typeOf ctx bound = .ok boundTy
  /-- whenever `boundTy = some tv`, `tv = ty` and `body` checks in the extended context -/
  someBound :
    ∀ tv, boundTy = some tv → tv = ty ∧ Check.typeOf (ctx.push ty .local) body = .ok wholeTy

/-- A checked `.letIn` expression yields a `LetBoundTyped` witness for its initializer and body. -/
private theorem typeOf_let_bound {ctx : Check.Ctx} {ty : Ty} {bound body : Exp}
    {wholeTy : Option Ty} (h : Check.typeOf ctx (.letIn ty bound body) = .ok wholeTy) :
    ∃ boundTy, LetBoundTyped ctx ty bound body wholeTy boundTy := by
  obtain ⟨boundTy, hBound, hLet⟩ := Lower.Sim.typed_let h
  exact ⟨boundTy, ⟨hBound, hLet.2⟩⟩

/-- A checked `.assign` expression yields a checked type for its right-hand side. -/
private theorem typeOf_assign_rhs {ctx : Check.Ctx} {p : Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) : ∃ tyR, Check.typeOf ctx rhs = .ok tyR := by
  simp only [Check.typeOf] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  split at h
  · exact absurd h Borrow.NoAlias.throw_ne_ok
  split at h
  · exact absurd h Borrow.NoAlias.throw_ne_ok
  obtain ⟨tyR, hRhs, -⟩ := bind_eq_ok h
  exact ⟨tyR, hRhs⟩

/-- Unpacked branch typings from `Check.typeOf` on `.switch`. This is proof-only evidence. -/
private structure SwitchBranchesTyped (ctx : Check.Ctx) (cs : List Nat) (arms : ExpList)
    (dflt : Exp) (armsTy dfltTy : Option Ty) : Prop where
  /-- the switch arms type-check to `armsTy` -/
  armsOk : Check.casesTy ctx cs.length arms = .ok armsTy
  /-- the default branch type-checks to `dfltTy` -/
  dfltOk : Check.typeOf ctx dflt = .ok dfltTy

/-- A checked `.switch` expression yields `SwitchBranchesTyped` for its arms and default
branch. -/
private theorem typeOf_switch_branches {ctx : Check.Ctx} {hd : TypeSound.SwitchHead}
    {arms : ExpList} {dflt : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.switch hd.scrut hd.cases arms dflt) = .ok ty) :
    ∃ armsTy dfltTy, SwitchBranchesTyped ctx hd.cases arms dflt armsTy dfltTy := by
  simp only [Check.typeOf] at h
  obtain ⟨t, _, h⟩ := bind_eq_ok h
  cases t with
  | scalar s =>
    simp only at h
    split at h
    · obtain ⟨armsTy, hArms, h⟩ := bind_eq_ok h
      obtain ⟨dfltTy, hDflt, _⟩ := bind_eq_ok h
      exact ⟨armsTy, dfltTy, ⟨hArms, hDflt⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

/-- Every visit produced by `visitIterate` for a typed loop body has a `VisitRun` witness. -/
private theorem visits_run_iterate {s : TypeSound.LoopIterCtx} (okBody : VisitsRun s.ctx s.body)
    (bodyOk : TypeSound.LoopIterBodyOk s) :
    ∀ count counter st,
      count = 0 ∨ counter + count ≤ s.hi →
        TypeSound.StoreOk s.scope.env st →
        (∀
          x ∈
            visitIterate (fun i s' => visits s.ctx s.body (s'.push (.scalar s.scalar i)))
              (fun i s' => (s.body.eval s.ctx (s'.push (.scalar s.scalar i))).map Outcome.pop) count
              counter st,
          x.valueBelow s.ctx) →
        ∀
          x ∈
            visitIterate (fun i s' => visits s.ctx s.body (s'.push (.scalar s.scalar i)))
              (fun i s' => (s.body.eval s.ctx (s'.push (.scalar s.scalar i))).map Outcome.pop) count
              counter st,
          VisitRun s.ctx x
  | 0, _, _, _, _, _, x, member => by simp [visitIterate] at member
  | count + 1, counter, st, within, store, below, x, member => by
    obtain ⟨tb, typed⟩ := bodyOk.typedBody
    simp only [visitIterate, List.mem_append] at below member
    have run := bodyOk.runBody counter st (by omega) store (fun x member => below x (.inl member))
    rcases member with member | member
    · exact okBody _ _ tb run typed x member
    cases evalBody : s.body.eval s.ctx (st.push (.scalar s.scalar counter)) with
    | none => simp [evalBody] at member
    | some
      outBody =>
      obtain ⟨store', -⟩ := TypeSound.exp_ok s.ctx s.body _ _ tb outBody run typed evalBody
      rcases outBody with ⟨signal, st'⟩
      cases signal with
      | normal _
      | cont =>
        simp only [evalBody, Option.map_some, Outcome.pop] at below member
        exact
          visits_run_iterate okBody bodyOk count (counter + 1) _ (by omega) store'.pop
            (fun x member => below x (.inr member)) x member
      | brk
      | ret _ => simp only [evalBody, Option.map_some, Outcome.pop, List.not_mem_nil] at member

/-- `VisitsRun` holds for `.letIn` when it holds for the initializer and the body. -/
private theorem visits_run_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (okBound : VisitsRun ctx bound) (okBody : VisitsRun ctx body) :
    VisitsRun ctx (.letIn ty bound body) := by
  intro scope st t run typed x member
  obtain ⟨tb, lb⟩ := typeOf_let_bound typed
  have runB : TypeSound.Run ctx scope bound st.tick :=
    run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [Lower.callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, t, ⟨run, typed⟩⟩
  · exact okBound scope st.tick tb runB lb.boundOk x member
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at member
  | some outB =>
    rcases outB with ⟨signal, st'⟩
    cases signal <;> simp only [evalB, List.not_mem_nil] at member
    rename_i v
    have ready :=
      TypeSound.letIn_body_run (s := ⟨ctx, scope, ty, bound, body, st, t, tb, v, st'⟩)
        ⟨run, typed, lb.someBound, evalB,
          TypeSound.exp_ok ctx bound scope st.tick tb _ runB lb.boundOk evalB⟩
    exact okBody _ _ t ready.bodyRun ready.bodyTyped x member

/-- `VisitsRun` holds for `.seq` when it holds for both subexpressions. -/
private theorem visits_run_seq {ctx : Ctx} {first second : Exp} (okFirst : VisitsRun ctx first)
    (okSecond : VisitsRun ctx second) : VisitsRun ctx (.seq first second) := by
  intro scope st ty run typed x member
  obtain ⟨⟨tf, typedF⟩, same⟩ := Borrow.NoAlias.typeOf_seq typed
  have runF : TypeSound.Run ctx scope first st.tick :=
    run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [Lower.callSites, m]⟩
  simp only [visits, List.mem_cons, List.mem_append] at member
  rcases member with (rfl | member) | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  · exact okFirst scope st.tick tf runF typedF x member
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at member
  | some outF =>
    rcases outF with ⟨signal, st'⟩
    cases signal <;> simp only [evalF, List.not_mem_nil] at member
    have postF := TypeSound.exp_ok ctx first scope st.tick tf _ runF typedF evalF
    obtain ⟨t, htf, -⟩ := postF.2
    have typedF' : Check.typeOf scope.check first = .ok (some t) := by
      rw [← htf]
      exact typedF
    rw [same t typedF'] at typed
    have runS :=
      run.sub (parent := ⟨scope, .seq first second, st⟩) (child := ⟨scope, second, st'⟩)
        ⟨⟨run.ok.vars, postF.1⟩, rfl, rfl, fun _ m => by simp [visits, evalF, m], fun _ m => by
          simp [Lower.callSites, m]⟩
    exact okSecond scope st' ty runS typed x member

/-- `VisitsRun` holds for `.ite` when it holds for both branches. -/
private theorem visits_run_ite {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : VisitsRun ctx thenBranch) (okElse : VisitsRun ctx elseBranch) :
    VisitsRun ctx (.ite cond thenBranch elseBranch) := by
  intro scope st ty run typed x member
  have typed' := typed
  obtain ⟨_, -, typed'⟩ := bind_eq_ok typed'
  obtain ⟨tt, typedT, typed'⟩ := bind_eq_ok typed'
  obtain ⟨te, typedE, -⟩ := bind_eq_ok typed'
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  split at member
  · rename_i chosen
    have runT : TypeSound.Run ctx scope thenBranch st.tick :=
      run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [Lower.callSites, m]⟩
    exact okThen scope st.tick tt runT typedT x member
  · rename_i chosen
    have runE : TypeSound.Run ctx scope elseBranch st.tick :=
      run.tickSub ⟨fun _ m => by simp [visits, chosen, m], fun _ m => by simp [Lower.callSites, m]⟩
    exact okElse scope st.tick te runE typedE x member
  · simp at member

/-- `VisitsRun` holds for `.matchEnum` when `ArmsRun` holds for its arms. -/
private theorem visits_run_matchEnum {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (okArms : ArmsRun ctx arms) : VisitsRun ctx (.matchEnum scrut arms) := by
  intro scope st ty run typed x member
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  rw [run.width] at member
  split at member <;> try simp at member
  rename_i path resolved
  split at member <;> try simp at member
  rename_i tag payload got
  cases found : Lower.Sim.armAt arms tag with
  | none => simp [visitArm_none found] at member
  | some arm =>
    rw [visitArm_of_armAt found] at member
    obtain ⟨pty, tk, ready⟩ :=
      TypeSound.matchEnum_arm_run (s := ⟨ctx, scope, scrut, arms, st, ty, path, tag, payload, arm⟩)
        ⟨run, typed, resolved, got, found⟩
    exact okArms.at found _ _ tk ready.armRun ready.armTyped x member

/-- `VisitsRun` holds for `.switch` when `ArmsRun` holds for its arms and `VisitsRun` holds for
its default branch. -/
private theorem visits_run_switch {ctx : Ctx} {hd : TypeSound.SwitchHead} {arms : ExpList}
    {dflt : Exp} (okArms : ArmsRun ctx arms) (okDflt : VisitsRun ctx dflt) :
    VisitsRun ctx (.switch hd.scrut hd.cases arms dflt) := by
  intro scope st ty run typed x member
  obtain ⟨_, dfltT, sb⟩ := typeOf_switch_branches (hd := hd) typed
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  split at member <;> try simp at member
  rename_i n gotN
  split at member
  · rename_i k first
    cases found : Lower.Sim.armAt arms k with
    | none => simp [visitArm_none found] at member
    | some arm =>
      rw [visitArm_of_armAt found] at member
      have at_ := Lower.Sim.armAt_some found
      obtain ⟨tk, typedArm, -⟩ := Lower.Sim.casesTy_at sb.armsOk found
      have runArm : TypeSound.Run ctx scope arm st.tick :=
        run.tickSub
          ⟨fun v m => by simp [visits, gotN, first, at_.visit, m], fun c m => by
            simp [Lower.callSites, at_.calls c m]⟩
      exact okArms.at found scope st.tick tk runArm typedArm x member
  · rename_i none
    have runD : TypeSound.Run ctx scope dflt st.tick :=
      run.tickSub
        ⟨fun v m => by simp [visits, gotN, none, m], fun c m => by simp [Lower.callSites, m]⟩
    exact okDflt scope st.tick dfltT runD sb.dfltOk x member

/-- `VisitsRun` holds for `.loop` when it holds for the loop body. -/
private theorem visits_run_loop {ctx : Ctx} {hd : LoopHead} {body : Exp}
    (okBody : VisitsRun ctx body) : VisitsRun ctx (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro scope st ty run typed x member
  simp only [visits, List.mem_cons] at member
  rcases member with rfl | member
  · exact ⟨scope, ty, ⟨run, typed⟩⟩
  rw [run.width] at member
  split at member <;> try simp at member
  rename_i l h gotL gotH
  obtain ⟨small, member⟩ := member
  have ready :=
    TypeSound.loop_body_run (s := ⟨ctx, scope, hd.ty, hd.lo, hd.hi, hd.limit, body, st, ty, h⟩)
      ⟨run, typed, gotH⟩
  have hwithin : h - l = 0 ∨ l + (h - l) ≤ h := by omega
  exact
    visits_run_iterate (s := ⟨ctx, scope, hd.ty, body, h⟩) okBody ⟨ready.runBody, ready.typedBody⟩
      (h - l) l st.tick hwithin (run.ok.cells (st' := st.tick) rfl).store
      (fun x member => run.below x (by simp [visits, run.width, gotL, gotH, small, member])) x
      member

mutual
/-- Every visit of any expression accepted by the type checker has a `VisitRun` witness. -/
public theorem visits_run (ctx : Ctx) : (e : Exp) → VisitsRun ctx e
  | .letIn _ bound body => visits_run_letIn (visits_run ctx bound) (visits_run ctx body)
  | .assign _ rhs => fun scope st ty run typed x member => by
    obtain ⟨tyR, typedR⟩ := typeOf_assign_rhs typed
    simp only [visits, List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨scope, ty, ⟨run, typed⟩⟩
    have runR : TypeSound.Run ctx scope rhs st.tick :=
      run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [Lower.callSites, m]⟩
    exact visits_run ctx rhs scope st.tick tyR runR typedR x member
  | .seq first second => visits_run_seq (visits_run ctx first) (visits_run ctx second)
  | .ite _ thenBranch elseBranch =>
    visits_run_ite (visits_run ctx thenBranch) (visits_run ctx elseBranch)
  | .matchEnum _ arms => visits_run_matchEnum (arms_run ctx arms)
  | .switch a cs arms dflt =>
    visits_run_switch (hd := ⟨a, cs⟩) (arms_run ctx arms) (visits_run ctx dflt)
  | .loop s lo hi limit body => visits_run_loop (hd := ⟨s, lo, hi, limit⟩) (visits_run ctx body)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont | .ret _ =>
    fun scope st ty run typed x member => by
    simp only [visits, List.mem_singleton] at member
    subst member
    exact ⟨scope, ty, ⟨run, typed⟩⟩
/-- Every visit of every arm in an `ExpList` has a `VisitRun` witness. -/
public theorem arms_run (ctx : Ctx) : (arms : ExpList) → ArmsRun ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨visits_run ctx arm, arms_run ctx rest⟩
end

/-! ## Lock environments and contexts -/

/-- The scope, cell labels, checking mode, and checked outcome for `LockMode`. This is data. -/
private structure LockEnv where
  /-- the function scope of labels and result tree -/
  scope : Scope
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the optional fixed-length flags, innermost first -/
  mode : Option (List Bool)
  /-- the checked expression outcome -/
  out : Out

/-- `LockEnv.modeEnv` projects the `ModeEnv` from a `LockEnv`. -/
private abbrev LockEnv.modeEnv (le : LockEnv) : ModeEnv :=
  ⟨le.scope.labels, le.cells, le.mode⟩

/-- `LockEnv.checkEnv` builds a `CheckEnv` from a `LockEnv` and program counter flag `pc`. -/
private abbrev LockEnv.checkEnv (le : LockEnv) (pc : Bool) : CheckEnv :=
  ⟨le.scope, le.cells, le.mode, pc⟩

/-- `LockEnv.withOut` replaces the outcome field of `le` with `o`. -/
private abbrev LockEnv.withOut (le : LockEnv) (o : Out) : LockEnv :=
  { le with out := o }

/-- Replacing `le.out` with an equal `Out` leaves `le` unchanged. -/
private theorem LockEnv.eq_withOut {le : LockEnv} {out : Out} (h : le.out = out) :
    le = le.withOut out := by
  cases le
  simp only [LockEnv.withOut]
  congr 1

/-- `LockEnv.push` adds a new cell and fixed-length flag onto `le`. -/
private abbrev LockEnv.push (le : LockEnv) (c : Cell) (b : Bool) : LockEnv :=
  { le with
    cells := c :: le.cells, mode := pushMode le.mode b }

/-- What two runs of a term the check accepts under a public program counter, with outcome
`le.out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is proof-only evidence. -/
private structure LockMode (le : LockEnv) (r₁ r₂ : Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : RelMode le.modeEnv r₁.state r₂.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : le.out.exit = false → Agree le.scope le.out.tree r₁.signal r₂.signal

/-- What two runs of a term the check accepts under a public program counter, with outcome
`out`, give: related stores, and signals that agree unless the term may leave early under a
secret program counter. This is proof-only evidence. -/
public structure Lock (scope : Scope) (cells : List Cell) (out : Out) (r₁ r₂ : Outcome) : Prop where
  /-- the stores after the runs are related -/
  rel : Rel ⟨scope.labels, cells⟩ r₁.state r₂.state
  /-- the signals agree when the term does not leave early under a secret program counter -/
  agree : out.exit = false → Agree scope out.tree r₁.signal r₂.signal

/-- `LockMode.mono` weakens the outcome in `LockMode` when early exits and value labels are
monotone. -/
private theorem LockMode.mono {le : LockEnv} {out : Out} {r₁ r₂ : Outcome} (l : LockMode le r₁ r₂)
    (exit : out.exit = false → le.out.exit = false)
    (value : out.exit = false → ∀ v₁ v₂, ValAgree le.out.tree v₁ v₂ → ValAgree out.tree v₁ v₂) :
    LockMode (le.withOut out) r₁ r₂ :=
  ⟨l.rel, fun e => (l.agree (exit e)).mono (value e)⟩

/-- Monotonicity premises for `LockMode.mono_at`. This is proof-only evidence. -/
private structure LockMonoAtOk (le : LockEnv) (val : LabelTree) (exit : Bool) : Prop where
  /-- `exit = false` implies `le.out.exit = false` -/
  exitMono : exit = false → le.out.exit = false
  /-- when `exit = false`, agreement at `le.out.tree` implies agreement at `val` -/
  valMono : exit = false → ∀ v₁ v₂, ValAgree le.out.tree v₁ v₂ → ValAgree val v₁ v₂

/-- `LockMode.mono_at` specialises `LockMode.mono` to an outcome constructed with
`Out.at false val exit`. -/
private theorem LockMode.mono_at {le : LockEnv} {r₁ r₂ : Outcome} {val : LabelTree} {exit : Bool}
    (l : LockMode le r₁ r₂) (ok : LockMonoAtOk le val exit) :
    LockMode (le.withOut (.at false val exit)) r₁ r₂ :=
  l.mono (by simpa [Out.at] using ok.exitMono) fun e v₁ v₂ h => by
    have hex : exit = false := by simpa [Out.at] using e
    simpa [Out.at, hex, LabelTree.raise_false] using ok.valMono hex v₁ v₂ h

/-- Popping the top cell and fixed-length flag preserves `LockMode`. -/
private theorem LockMode.pop {le : LockEnv} {c : Cell} {b : Bool} {r₁ r₂ : Outcome}
    (l : LockMode (le.push c b) r₁ r₂) : LockMode le r₁.pop r₂.pop :=
  ⟨l.rel.pop, l.agree⟩

/-- Per-run typing and `VisitRun` witnesses over a list of visits. This is proof-only evidence. -/
private structure VisitsOk (ctx : Ctx) (mode : Option (List Bool)) (vs : List Visit) : Prop where
  /-- every visit is typed -/
  typed : ∀ x ∈ vs, Typed ctx x
  /-- under fixed-length mode, every visit has a `VisitRun` witness -/
  run : mode.isSome = true → ∀ x ∈ vs, VisitRun ctx x

/-- `VisitsOk` restricts to any subset of visits. -/
private theorem VisitsOk.mono {ctx : Ctx} {mode : Option (List Bool)} {vs₁ vs₂ : List Visit}
    (ok : VisitsOk ctx mode vs₂) (sub : ∀ x ∈ vs₁, x ∈ vs₂) : VisitsOk ctx mode vs₁ :=
  ⟨fun x m => ok.typed x (sub x m), fun hm x m => ok.run hm x (sub x m)⟩

/-- `VisitsOk.push` pushes a fixed-length flag onto the mode of `VisitsOk`. -/
private theorem VisitsOk.push {ctx : Ctx} {mode : Option (List Bool)} {b : Bool} {vs : List Visit}
    (ok : VisitsOk ctx mode vs) : VisitsOk ctx (pushMode mode b) vs :=
  ⟨ok.typed, fun hm => ok.run (isSome_of_pushMode hm)⟩

/-- `VisitsOk.root` yields typing and `VisitRun` for the root expression of `visits ctx e st`. -/
private theorem VisitsOk.root {ctx : Ctx} {mode : Option (List Bool)} {e : Exp} {st : State}
    (ok : VisitsOk ctx mode (visits ctx e st)) :
    Typed ctx ⟨e, st⟩ ∧ (mode.isSome = true → VisitRun ctx ⟨e, st⟩) :=
  ⟨ok.typed _ (by cases e <;> exact .head _), fun hm => ok.run hm _ (by cases e <;> exact .head _)⟩

/-- Under fixed-length mode, evaluating a visited expression preserves aggregate lengths. -/
private theorem VisitsOk.agg {ctx : Ctx} {mode : Option (List Bool)} {v : Visit} {r : Outcome}
    (ok : VisitsOk ctx mode (visits ctx v.exp v.state)) (ev : v.exp.eval ctx v.state = some r) :
    mode.isSome = true → AggLenKept v.state r.state := fun hm => typed_agg_len_eq (ok.root.2 hm) ev

/-- Data identifying the first normal step of a `.seq` expression for `VisitsOk.seqSnd`. This is
data. -/
private structure SeqStepData where
  /-- the first subexpression -/
  first : Exp
  /-- the second subexpression -/
  second : Exp
  /-- the store before `.seq` -/
  st : State
  /-- the first subexpression's outcome -/
  out : Outcome
  /-- the normal value produced by `first` -/
  val : Val

/-- A `VisitsOk` witness for a `.seq` restricts to its second subexpression after a normal first
step. -/
private theorem VisitsOk.seqSnd {ctx : Ctx} {mode : Option (List Bool)} {s : SeqStepData}
    (ok : VisitsOk ctx mode (visits ctx (.seq s.first s.second) s.st))
    (ev : s.first.eval ctx s.st.tick = some s.out) (sx : s.out.signal = .normal s.val) :
    VisitsOk ctx mode (visits ctx s.second s.out.state) :=
  ok.mono fun _ m => by
    cases ho : s.out with
    | mk sig st' =>
      rw [ho] at sx ev m
      dsimp only at sx m
      subst sx
      dsimp only [visits]
      rw [ev]
      exact .tail _ (List.mem_append_right _ m)

/-- Data identifying the initializer step of a `.letIn` expression for `VisitsOk.letBody`. This
is data. -/
private structure LetStepData where
  /-- the declared type of the bound variable -/
  ty : Ty
  /-- the initializer expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the store before `.letIn` -/
  st : State
  /-- the initializer's outcome -/
  out : Outcome
  /-- the normal value produced by `bound` -/
  val : Val

/-- A `VisitsOk` witness for a `.letIn` restricts to its body after a normal initializer
evaluation. -/
private theorem VisitsOk.letBody {ctx : Ctx} {mode : Option (List Bool)} {s : LetStepData}
    (ok : VisitsOk ctx mode (visits ctx (.letIn s.ty s.bound s.body) s.st))
    (ev : s.bound.eval ctx s.st.tick = some s.out) (sx : s.out.signal = .normal s.val) :
    VisitsOk ctx mode (visits ctx s.body (s.out.state.push s.val)) :=
  ok.mono fun _ m => by
    cases ho : s.out with
    | mk sig st' =>
      rw [ho] at sx ev m
      dsimp only at sx m
      subst sx
      dsimp only [visits]
      rw [ev]
      exact .tail _ (List.mem_append_right _ m)

/-- Call-site noninterference witnesses for a list of call sites. -/
private abbrev CallsOk (scope : Scope) (env : Oracle → Env) (width : Width)
    (sites : List (String × Sig)) : Prop :=
  ∀ sym sig,
    (sym, sig) ∈ sites →
      ∀ own inst,
        scope.labels (.fn sym) = some own →
          Noninterferes scope.labels sig.params (own.at inst) (fun o => env o sym) width

/-- Shared two-run execution context for lock proofs. This is data. -/
public structure LockCtx where
  /-- the function scope of labels and result tree -/
  scope : Scope
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the target word width -/
  width : Width
  /-- the first run's oracle -/
  oracle₁ : Oracle
  /-- the second run's oracle -/
  oracle₂ : Oracle

/-- The Core execution context for the first run of `lc`. -/
public abbrev LockCtx.ctx₁ (lc : LockCtx) : Ctx :=
  ⟨lc.width, lc.env lc.oracle₁, lc.oracle₁⟩

/-- The Core execution context for the second run of `lc`. -/
public abbrev LockCtx.ctx₂ (lc : LockCtx) : Ctx :=
  ⟨lc.width, lc.env lc.oracle₂, lc.oracle₂⟩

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

/-- A run under a secret program counter whose outcome allows no early exit finishes normally. -/
private theorem Ran.normal {re : RanEnv} {st : State} {r : Outcome} (ran : Ran re st r)
    (pc : re.pc = true) (exit : re.out.exit = false) : ∃ v, r.signal = .normal v := by
  cases h : r.signal with
  | normal v => exact ⟨v, rfl⟩
  | _ =>
    have := ran.exit pc (by simp [h, Signal.early])
    simp_all

/-- Premises for locking two runs confined under a secret program counter. This is proof-only
evidence. -/
private structure SecretLockOk (le : LockEnv) (st₁ st₂ : State) (r₁ r₂ : Outcome) : Prop where
  /-- the first run is confined under a secret program counter -/
  ran₁ : Ran ⟨le.cells, true, le.out⟩ st₁ r₁
  /-- the second run is confined under a secret program counter -/
  ran₂ : Ran ⟨le.cells, true, le.out⟩ st₂ r₂
  /-- under fixed-length mode, the first run preserves aggregate lengths -/
  agg₁ : le.mode.isSome = true → AggLenKept st₁ r₁.state
  /-- under fixed-length mode, the second run preserves aggregate lengths -/
  agg₂ : le.mode.isSome = true → AggLenKept st₂ r₂.state
  /-- normal results agree at `le.out.tree` whenever no early exit is allowed -/
  value :
    le.out.exit = false →
      ∀ v₁ v₂, r₁.signal = .normal v₁ → r₂.signal = .normal v₂ → ValAgree le.out.tree v₁ v₂

/-- Two runs from related stores, each confined under a secret program counter, end in related
stores, and both finish normally when the outcome allows no early exit. -/
private theorem lock_secret {le : LockEnv} {st₁ st₂ : State} {r₁ r₂ : Outcome}
    (rel : RelMode le.modeEnv st₁ st₂) (ok : SecretLockOk le st₁ st₂ r₁ r₂) :
    LockMode le r₁ r₂ := by
  refine
    ⟨RelMode.keeps rel
        ⟨ok.ran₁.keeps rfl, ok.ran₂.keeps rfl, ok.ran₁.holds, ok.ran₂.holds, ok.agg₁, ok.agg₂⟩,
      fun e => ?_⟩
  obtain ⟨v₁, h₁⟩ := ok.ran₁.normal rfl e
  obtain ⟨v₂, h₂⟩ := ok.ran₂.normal rfl e
  rw [h₁, h₂]
  exact ok.value e v₁ v₂ h₁ h₂

/-! ## Places -/

/-- Two stores related by `Rel` have the same number of cells. -/
public theorem Rel.length {env : RelEnv} {st₁ st₂ : State} (rel : Rel env st₁ st₂) :
    st₁.cells.length = st₂.cells.length :=
  rel.holds₁.length.trans rel.holds₂.length.symm

/-- Premises for `Rel.get_agree`. This is proof-only evidence. -/
private structure GetAgreeOk (cells : List Cell) (st₁ st₂ : State) (pt : PathTree) (v₁ v₂ : Val) :
    Prop where
  /-- `pt.path` lies in a non-reference cell of label `pt.tree` -/
  lies : LiesIn cells pt.path pt.tree
  /-- reading `pt.path` in `st₁` yields `v₁` -/
  get₁ : st₁.get pt.path = some v₁
  /-- reading `pt.path` in `st₂` yields `v₂` -/
  get₂ : st₂.get pt.path = some v₂

/-- Two related stores agree at a path into a cell according to its `LabelTree`. -/
private theorem Rel.get_agree {env : RelEnv} {st₁ st₂ : State} {pt : PathTree} {v₁ v₂ : Val}
    (rel : Rel env st₁ st₂) (ok : GetAgreeOk env.cells st₁ st₂ pt v₁ v₂) :
    ValAgree pt.tree v₁ v₂ := by
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  obtain ⟨tc, at_⟩ := ok.lies
  have lt := at_.rootLt
  have g₁ := ok.get₁
  have g₂ := ok.get₂
  rw [get_eq (by omega : pt.path.root < st₁.cells.length), l₁] at g₁
  rw [get_eq (by omega : pt.path.root < st₂.cells.length), l₂] at g₂
  rcases hc₁ : st₁.cells[env.cells.length - 1 - pt.path.root]? with _ | c₁ <;> rw [hc₁] at g₁
  · cases g₁
  rcases hc₂ : st₂.cells[env.cells.length - 1 - pt.path.root]? with _ | c₂ <;> rw [hc₂] at g₂
  · cases g₂
  rw [← at_.labelEq]
  exact ValAgree.atPath ((rel.same _ _ at_.cell).2 at_.noRef c₁ c₂ hc₁ hc₂) g₁ g₂

/-- Two related stores agree at a path into a cell whose label tree has no secret part. -/
private theorem Rel.get_same {env : RelEnv} {st₁ st₂ : State} {pt : PathTree}
    (rel : Rel env st₁ st₂) (lies : LiesIn env.cells pt.path pt.tree)
    (pub : pt.tree.isSecret = false) : st₁.get pt.path = st₂.get pt.path := by
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  obtain ⟨tc, at_⟩ := lies
  have lt := at_.rootLt
  rw [get_eq (by omega : pt.path.root < st₁.cells.length), l₁]
  rw [get_eq (by omega : pt.path.root < st₂.cells.length), l₂]
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, st₁.cells[env.cells.length - 1 - pt.path.root]? = some c₁ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, st₂.cells[env.cells.length - 1 - pt.path.root]? = some c₂ :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hc₁, hc₂]
  have pubAt : (tc.label.atPath pt.path.sel).isSecret = false := by
    rw [at_.labelEq]
    exact pub
  exact ValAgree.get_eq_of_not_isSecret ((rel.same _ _ at_.cell).2 at_.noRef c₁ c₂ hc₁ hc₂) pubAt

/-- Two related stores agree at a path that a place of public-tree root resolves to. -/
public theorem Rel.lies {env : RelEnv} {st₁ st₂ : State} {q : PlaceQuery} (rel : Rel env st₁ st₂)
    (ok : PlaceResolveOk env.cells st₁ q) (pub : q.label.tree.isSecret = false) :
    st₁.get q.path = st₂.get q.path :=
  rel.get_same (pt := ⟨q.path, q.label.tree⟩) (rel.holds₁.resolve ok) pub

/-- Evidence that cell `idx` in `cells` is `c` and has an all-public label tree. This is
proof-only evidence. -/
private structure PublicCellAt (cells : List Cell) (idx : Nat) (c : Cell) : Prop where
  /-- cell `idx` in `cells` is `c` -/
  cell : cells[idx]? = some c
  /-- `c.label` contains no secret leaf -/
  isPublic : c.label.isSecret = false

/-- Two related stores agree at a public variable's cell. -/
private theorem Rel.var_eq {env : RelEnv} {st₁ st₂ : State} {idx : Nat} {c : Cell}
    (rel : Rel env st₁ st₂) (ok : PublicCellAt env.cells idx c) :
    idx < st₁.cells.length ∧
      idx < st₂.cells.length ∧
      st₁.get ⟨st₁.cells.length - 1 - idx, []⟩ = st₂.get ⟨st₂.cells.length - 1 - idx, []⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp ok.cell).1
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  refine ⟨by omega, by omega, ?_⟩
  rw [get_var (by omega), get_var (by omega)]
  cases hcr : c.ref with
  | true =>
    exact (rel.same idx c ok.cell).1 hcr (LabelTree.not_allSecret_of_not_isSecret ok.isPublic)
  | false =>
    obtain ⟨v₁, hv₁⟩ : ∃ v₁, st₁.cells[idx]? = some v₁ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂, st₂.cells[idx]? = some v₂ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [hv₁, hv₂,
      ValAgree.eq_of_not_isSecret ok.isPublic ((rel.same idx c ok.cell).2 hcr v₁ v₂ hv₁ hv₂)]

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

/-- Store pair, environment, and word width for `Rel.view_eq` helper lemmas. This is data. -/
private structure RelViewCtx where
  /-- the labels and active cells -/
  env : RelEnv
  /-- the first store -/
  st₁ : State
  /-- the second store -/
  st₂ : State
  /-- the target word width -/
  width : Width

/-- Variable case of `Rel.view_eq`. -/
private theorem Rel.view_eq_var {v : RelViewCtx} {idx : Nat} {l : PlaceLabel}
    (rel : Rel v.env v.st₁ v.st₂) (hl : viewPlace v.env.cells (.var idx) = .ok l) :
    (Place.var idx).resolve v.width v.st₁ = (Place.var idx).resolve v.width v.st₂ ∧
      (l.tree.isSecret = false →
        ∀ path,
          (Place.var idx).resolve v.width v.st₁ = some path → v.st₁.get path = v.st₂.get path) := by
  simp only [viewPlace, viewLabel] at hl
  rcases hc : v.env.cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hl
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ : idx < v.st₁.cells.length := by
    rw [rel.holds₁.length]
    exact lt
  have lt₂ : idx < v.st₂.cells.length := by
    rw [rel.holds₂.length]
    exact lt
  refine ⟨by simp [Place.resolve, lt₂, rel.length], fun pub path hp => ?_⟩
  obtain ⟨_, _, same⟩ := rel.var_eq ⟨hc, pub⟩
  simp only [Place.resolve, lt₁, ite_true, Option.some.injEq] at hp
  subst hp
  rw [same, rel.length]

/-- Dereference-of-variable case of `Rel.view_eq`. -/
private theorem Rel.view_eq_deref {v : RelViewCtx} {idx : Nat} {l : PlaceLabel}
    (rel : Rel v.env v.st₁ v.st₂) (hl : viewPlace v.env.cells (.deref (.var idx)) = .ok l)
    (nas : l.tree.allSecret = false) :
    (Place.deref (.var idx)).resolve v.width v.st₁ =
        (Place.deref (.var idx)).resolve v.width v.st₂ ∧
      (l.tree.isSecret = false →
        ∀ path,
          (Place.deref (.var idx)).resolve v.width v.st₁ = some path →
            v.st₁.get path = v.st₂.get path) := by
  have hpl : placeLabel v.env.cells (.deref (.var idx)) = .ok l := hl
  obtain ⟨lr, hlr, hp⟩ := bind_eq_ok hpl
  cases hp
  simp only [refLabel] at hlr
  rcases hc : v.env.cells[idx]? with _ | c <;> rw [hc] at hlr
  · cases hlr
  cases hcr : c.ref <;>
    simp only [hcr, refuse, ite_true, ite_false, Bool.false_eq_true, reduceCtorEq,
      Except.ok.injEq] at hlr
  subst hlr
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ : idx < v.st₁.cells.length := by
    rw [rel.holds₁.length]
    exact lt
  have lt₂ : idx < v.st₂.cells.length := by
    rw [rel.holds₂.length]
    exact lt
  have same := (rel.same idx c hc).1 hcr nas
  exact
    ⟨by simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂, same],
      fun pub path hp => rel.lies (q := ⟨v.width, .deref (.var idx), _, path⟩) ⟨hpl, hp⟩ pub⟩

/-- Two related stores resolve a place whose labels are not all-secret and whose index is public
to the same path, and agree at it according to `l.tree`. -/
private theorem Rel.view_eq {env : RelEnv} {st₁ st₂ : State} {width : Width}
    (rel : Rel env st₁ st₂) :
    ∀ {p : Place} {l : PlaceLabel},
      viewPlace env.cells p = .ok l →
        l.tree.allSecret = false →
        l.index = false →
        p.resolve width st₁ = p.resolve width st₂ ∧
          (l.tree.isSecret = false →
            ∀ path, p.resolve width st₁ = some path → st₁.get path = st₂.get path)
  | .var idx, _, hl, _, _ => rel.view_eq_var (v := ⟨env, st₁, st₂, width⟩) hl
  | .field base k, l, hl, nas, index => by
    have hpl : placeLabel env.cells (.field base k) = .ok l := hl
    obtain ⟨lb, hlb, hdone⟩ := bind_eq_ok hpl
    cases hdone
    have nasB : lb.tree.allSecret = false := by
      cases h : lb.tree.allSecret
      · rfl
      · exfalso
        cases hlt : lb.tree <;> simp_all [LabelTree.field, LabelTree.allSecret]
    have ih := (rel.view_eq (width := width) (viewPlace_of_placeLabel hlb) nasB index).1
    exact
      ⟨by simp only [Place.resolve, ih], fun pub path hp =>
        rel.lies (q := ⟨width, .field base k, _, path⟩) ⟨hpl, hp⟩ pub⟩
  | .index base i, l, hl, nas, index => by
    have hpl : placeLabel env.cells (.index base i) = .ok l := hl
    obtain ⟨info, ok⟩ := placeLabel_index hpl
    have hs : info.secret = false := by
      have htree := ok.labelTree
      rw [htree] at nas
      cases hs' : info.secret <;> simp_all [LabelTree.allSecret]
    have hindex := ok.indexEq
    rw [index] at hindex
    have pub : info.view.index = false ∧ info.idxLabel.isSecret = false := by
      simpa using hindex.symm
    have nasV : info.view.tree.allSecret = false := by
      rw [ok.viewTree, hs]
      rfl
    have ih := rel.view_eq (width := width) ok.viewOk nasV pub.1
    have hi := rel.atom_scalar (q := ⟨width, i, info.idxLabel⟩) (ty := .usize) ⟨ok.idxOk, pub.2⟩
    refine ⟨?_, fun pub' path hp => rel.lies (q := ⟨width, .index base i, l, path⟩) ⟨hpl, hp⟩ pub'⟩
    cases hr : base.resolve width st₂ <;> cases hn : i.evalScalar width st₂.cells .usize <;>
      simp only [Place.resolve, ih.1, hi, hr, hn]
    · rename_i basePath _
      have pubV : info.view.tree.isSecret = false := by
        rw [ok.viewTree, hs]
        rfl
      have hr₁ : base.resolve width st₁ = some basePath := by
        rw [ih.1]
        exact hr
      rw [ih.2 pubV basePath hr₁]
  | .deref (.var idx), _, hl, nas, _ => rel.view_eq_deref (v := ⟨env, st₁, st₂, width⟩) hl nas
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

/-- Premises for writing agreeing values at the same path into two related stores. This is
proof-only evidence. -/
private structure SetAgreeOk (cells : List Cell) (st₁ st₂ st₁' st₂' : State) (pt : PathTree)
    (v₁ v₂ : Val) : Prop where
  /-- `pt.path` lies in a non-reference cell of label `pt.tree` -/
  lies : LiesIn cells pt.path pt.tree
  /-- the written values agree at `pt.tree` -/
  agree : ValAgree pt.tree v₁ v₂
  /-- the first updated store satisfies `Holds` -/
  holds₁ : Holds cells st₁'
  /-- the second updated store satisfies `Holds` -/
  holds₂ : Holds cells st₂'
  /-- the first write produces `st₁'` -/
  set₁ : st₁.set pt.path v₁ = some st₁'
  /-- the second write produces `st₂'` -/
  set₂ : st₂.set pt.path v₂ = some st₂'

/-- Writing values that agree at `pt.tree` at `pt.path` into two related stores keeps them
related. -/
private theorem Rel.set_agree {env : RelEnv} {st₁ st₂ st₁' st₂' : State} {pt : PathTree}
    {v₁ v₂ : Val} (rel : Rel env st₁ st₂) (ok : SetAgreeOk env.cells st₁ st₂ st₁' st₂' pt v₁ v₂) :
    Rel env st₁' st₂' := by
  have l₁ := rel.holds₁.length
  have l₂ := rel.holds₂.length
  obtain ⟨tc, at_⟩ := ok.lies
  have lt := at_.rootLt
  have s₁ := ok.set₁
  have s₂ := ok.set₂
  unfold State.set at s₁ s₂
  rw [cellAt_eq (by omega), l₁] at s₁
  rw [cellAt_eq (by omega), l₂] at s₂
  rcases hc₁ : st₁.cells[env.cells.length - 1 - pt.path.root]? with _ | c₁ <;> rw [hc₁] at s₁
  · cases s₁
  rcases hc₂ : st₂.cells[env.cells.length - 1 - pt.path.root]? with _ | c₂ <;> rw [hc₂] at s₂
  · cases s₂
  dsimp only at s₁ s₂
  rcases hs₁ : c₁.set pt.path.sel v₁ with _ | c₁' <;> rw [hs₁] at s₁
  · cases s₁
  rcases hs₂ : c₂.set pt.path.sel v₂ with _ | c₂' <;> rw [hs₂] at s₂
  · cases s₂
  cases s₁
  cases s₂
  refine
      ⟨ok.holds₁, ok.holds₂, fun idx c hc => ⟨fun r nas => ?_, fun nr w₁ w₂ hw₁ hw₂ => ?_⟩,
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
    simp only [List.getElem?_set_self
          (show env.cells.length - 1 - pt.path.root < st₁.cells.length by omega),
      List.getElem?_set_self (show env.cells.length - 1 - pt.path.root < st₂.cells.length by omega),
      Option.some.injEq] at hw₁ hw₂
    subst hw₁ hw₂
    have agreeAt : ValAgree (tc.label.atPath pt.path.sel) v₁ v₂ := by
      rw [at_.labelEq]
      exact ok.agree
    exact ValAgree.set_agree ((rel.same _ _ at_.cell).2 at_.noRef c₁ c₂ hc₁ hc₂) agreeAt hs₁ hs₂
  · rw [List.getElem?_set_ne e] at hw₁ hw₂
    exact (rel.same idx c hc).2 nr w₁ w₂ hw₁ hw₂
  · subst e
    have hf := (ok.holds₁.cell _ _ _ at_.cell g₁).1 at_.noRef
    simp [pointsBelow] at hf
  · rw [List.getElem?_set_ne e] at g₁ g₂
    exact rel.sliceLen idx a₁ a₂ sa₁ sa₂ n₁ n₂ g₁ g₂

/-! ## Terms that only compute a value -/

/-- Two runs of a term that finishes at once lock when their values agree at `l`. -/
private theorem lock_value {le : LockEnv} {l : LabelTree} {st₁ st₂ : State} {v₁ v₂ : Val}
    (rel : RelMode le.modeEnv st₁ st₂) (same : ValAgree l v₁ v₂) :
    LockMode (le.withOut (.at false l false)) (.value v₁ st₁.tick) (.value v₂ st₂.tick) :=
  ⟨rel.tick, fun _ => by simpa [Out.at, LabelTree.raise_false, Agree, Outcome.value] using same⟩

/-- Every two runs of a term the check accepts under a public program counter, from related
stores, whose visits are typed and whose called functions noninterfere at each call site's
signature, lock in `lc`. This is a `Prop`. -/
private def LockOk (lc : LockCtx) (e : Exp) : Prop :=
  ∀ (le : LockEnv) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    le.scope = lc.scope →
      (le.checkEnv false).check e = .ok le.out →
      RelMode le.modeEnv st₁ st₂ →
      VisitsOk lc.ctx₁ le.mode (visits lc.ctx₁ e st₁) →
      VisitsOk lc.ctx₂ le.mode (visits lc.ctx₂ e st₂) →
      CallsOk lc.scope lc.env lc.width (Lower.callSites e) →
      e.eval lc.ctx₁ st₁ = some r₁ → e.eval lc.ctx₂ st₂ = some r₂ → LockMode le r₁ r₂

/-- Every two runs of the same arm of a list the check accepts under a public program counter
lock in `lc`. This is a `Prop`. -/
private def ArmsLockOk (lc : LockCtx) (arms : ExpList) : Prop :=
  ∀ (le : LockEnv) (k : Nat) (st₁ st₂ : State) (r₁ r₂ : Outcome),
    le.scope = lc.scope →
      (le.checkEnv false).checkArms arms = .ok le.out →
      RelMode le.modeEnv st₁ st₂ →
      VisitsOk lc.ctx₁ le.mode (visitArm lc.ctx₁ arms k st₁) →
      VisitsOk lc.ctx₂ le.mode (visitArm lc.ctx₂ arms k st₂) →
      CallsOk lc.scope lc.env lc.width (Lower.callSites.armSites arms) →
      arms.evalArm lc.ctx₁ k st₁ = some r₁ →
      arms.evalArm lc.ctx₂ k st₂ = some r₂ → LockMode le r₁ r₂

/-- Atoms lock because related stores evaluate checked atoms to agreeing values. -/
private theorem atom_lock (lc : LockCtx) (a : Atom) : LockOk lc (.atom a) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel _ _ _ ev₁ ev₂
  have h' : atomLabel le.cells a >>= (fun l => pure (.at false l false)) = .ok le.out := by
    cases hmode : le.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      exact h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h'
  rw [le.eq_withOut (Except.ok.inj h).symm]
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  exact
    lock_value (le := le.withOut _) rel (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) ⟨hl, hv₁, hv₂⟩)

/-- Binary, checked, and unary arithmetic expressions lock. -/
private theorem arith_lock (lc : LockCtx) (e : Exp)
    (arith :
      (∃ op ty a b, e = .bin op ty a b) ∨
        (∃ op ty a b, e = .checked op ty a b) ∨ ∃ op ty a, e = .un op ty a) :
    LockOk lc e := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  rcases arith with ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, b, rfl⟩ | ⟨op, ty, a, rfl⟩ <;>
    simp only [Exp.eval] at ev₁ ev₂
  case inl |
    inr.inl =>
    have h' : checkBinOp le.cells false a b = .ok le.out := by
      cases hmode : le.mode <;>
        simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
        exact h
    obtain ⟨la, ha, h'⟩ := bind_eq_ok h'
    obtain ⟨lb, hb, h'⟩ := bind_eq_ok h'
    rw [le.eq_withOut (Except.ok.inj h').symm]
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value (le := le.withOut _) rel fun e => ?_
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp e
    have sa := rel.rel.atom_scalar (q := ⟨lc.width, a, la⟩) (ty := ty) ⟨ha, h1⟩
    have sb := rel.rel.atom_scalar (q := ⟨lc.width, b, lb⟩) (ty := ty) ⟨hb, h2⟩
    simp_all
  case
    inr.inr =>
    have h' : checkUnOp le.cells false a = .ok le.out := by
      cases hmode : le.mode <;>
        simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
        exact h
    obtain ⟨la, ha, h'⟩ := bind_eq_ok h'
    rw [le.eq_withOut (Except.ok.inj h').symm]
    split at ev₁ <;> try cases ev₁
    split at ev₂ <;> try cases ev₂
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    refine lock_value (le := le.withOut _) rel fun e => ?_
    have sa := rel.rel.atom_scalar (q := ⟨lc.width, a, la⟩) (ty := ty) ⟨ha, e⟩
    simp_all

/-- Reading a checked place locks. -/
private theorem read_lock (lc : LockCtx) (p : Place) : LockOk lc (.read p) := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  have h' :
    placeLabel le.cells p >>= (fun l => pure (.at false (l.tree.raise l.index) false)) =
      .ok le.out := by
    cases hmode : le.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      exact h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h'
  rw [le.eq_withOut (Except.ok.inj h).symm]
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try cases ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try cases ev₂
  rename_i path₂ hp₂
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value (le := le.withOut _) rel ?_
  cases hi : l.index with
  | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise _ rfl)
  | false =>
    cases nas : l.tree.allSecret with
    | true => exact ValAgree.of_allSecret (LabelTree.allSecret_raise_tree _ _ nas)
    | false =>
      rw [LabelTree.raise_false]
      have hres := rel.rel.resolve_eq (pc := ⟨lc.width, p, l⟩) ⟨hl, nas, hi⟩
      rw [hres, hp₂, Option.some.injEq] at hp₁
      subst hp₁
      exact
        Rel.get_agree (pt := ⟨path₂, l.tree⟩) rel.rel
          ⟨rel.rel.holds₂.resolve (q := ⟨lc.width, p, l, path₂⟩) ⟨hl, hp₂⟩, hv₁, hv₂⟩

/-- Evaluation inputs for a `.len p` lock case. This is data. -/
private structure LenCase where
  /-- the two-run context -/
  lc : LockCtx
  /-- the lock environment holding cells and checking mode -/
  le : LockEnv
  /-- the place whose length is read -/
  place : Place
  /-- the first store -/
  st₁ : State
  /-- the second store -/
  st₂ : State
  /-- the first evaluation outcome -/
  r₁ : Outcome
  /-- the second evaluation outcome -/
  r₂ : Outcome

/-- Evidence that `.len c.place` evaluates to `c.r₁` and `c.r₂` from related stores. This is
proof-only evidence. -/
private structure LenCaseOk (c : LenCase) : Prop where
  /-- the starting stores are related -/
  rel : RelMode c.le.modeEnv c.st₁ c.st₂
  /-- the first run evaluates `.len c.place` to `c.r₁` -/
  ev₁ : (Exp.len c.place).eval c.lc.ctx₁ c.st₁ = some c.r₁
  /-- the second run evaluates `.len c.place` to `c.r₂` -/
  ev₂ : (Exp.len c.place).eval c.lc.ctx₂ c.st₂ = some c.r₂

/-- Reading the length of a reference/slice variable always gives equal lengths. -/
private theorem len_ref_var_lock {c : LenCase} {b : Bool} (ok : LenCaseOk c)
    (refVar : isRefVar c.le.cells c.place = true) :
    LockMode (c.le.withOut (Out.at false (.leaf b) false)) c.r₁ c.r₂ := by
  have rel := ok.rel
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  cases hp : c.place with
  | var idx =>
    rw [hp] at refVar ev₁ ev₂
    dsimp only [Exp.eval] at ev₁ ev₂
    simp only [isRefVar] at refVar
    rcases hc : c.le.cells[idx]? with _ | cell <;> rw [hc] at refVar
    · cases refVar
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    have lt₁ : idx < c.st₁.cells.length := by
      rw [rel.rel.holds₁.length]
      exact lt
    have lt₂ : idx < c.st₂.cells.length := by
      rw [rel.rel.holds₂.length]
      exact lt
    simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
    rcases hw₁ : c.st₁.cells[idx]? with _ | w₁ <;> rw [hw₁] at ev₁
    · cases ev₁
    rcases hw₂ : c.st₂.cells[idx]? with _ | w₂ <;> rw [hw₂] at ev₂
    · cases ev₂
    obtain ⟨_, rt₁⟩ := (rel.rel.holds₁.cell idx cell w₁ hc hw₁).2 refVar
    obtain ⟨_, rt₂⟩ := (rel.rel.holds₂.cell idx cell w₂ hc hw₂).2 refVar
    cases w₁ with
    | slice a₁ s₁ n₁ =>
      cases w₂ with
      | slice a₂ s₂ n₂ =>
        rw [← Option.some.inj ev₁, ← Option.some.inj ev₂]
        rw [rel.rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hw₁ hw₂]
        exact lock_value (le := c.le.withOut _) rel (fun _ => rfl)
      | ref _ => cases ev₂
      | _ =>
        have hp := rt₂.points
        cases hp
    | ref _ => cases ev₁
    | _ =>
      have hp := rt₁.points
      cases hp
  | _ =>
    rw [hp] at refVar
    simp [isRefVar] at refVar

/-- Reading the length of a place accepted by `viewPlace` locks at any label `secret` that is
at least as secret as the place's label and index. -/
private theorem len_view_lock {c : LenCase} {l : PlaceLabel} {secret : Bool} (ok : LenCaseOk c)
    (hl : viewPlace c.le.cells c.place = .ok l)
    (hsec : secret = false → (l.tree.isSecret || l.index) = false) :
    LockMode (c.le.withOut (Out.at false (.leaf secret) false)) c.r₁ c.r₂ := by
  have rel := ok.rel
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  dsimp only [Exp.eval] at ev₁ ev₂
  split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
  rename_i path₁ hp₁
  split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
  rename_i path₂ hp₂
  by_cases e : (l.tree.isSecret || l.index) = false
  · obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
    have view :=
      rel.rel.view_eq (width := c.lc.width) hl (LabelTree.not_allSecret_of_not_isSecret e1) e2
    have same := view.2 e1 _ hp₁
    rw [view.1, hp₂, Option.some.injEq] at hp₁
    subst hp₁
    rw [same] at ev₁
    split at ev₂ <;> simp only [*, reduceCtorEq, Option.some.injEq] at ev₁ ev₂ <;>
      rw [← ev₁, ← ev₂] <;>
      exact lock_value (le := c.le.withOut _) rel (fun _ => rfl)
  · repeat' split at ev₁ <;> try simp only [reduceCtorEq] at ev₁
    all_goals repeat' split at ev₂ <;> try simp only [reduceCtorEq] at ev₂
    all_goals
      rw [← Option.some.inj ev₁, ← Option.some.inj ev₂]
      exact lock_value (le := c.le.withOut _) rel (fun e' => absurd (hsec e') e)

/-- Cell-level data for locking `.len` on a fixed-length aggregate cell. This is data. -/
private structure LenAggSpec where
  /-- the function scope -/
  scope : Scope
  /-- the active cell labels -/
  cells : List Cell
  /-- the fixed-length flags -/
  lens : List Bool
  /-- the cell index -/
  idx : Nat
  /-- the cell label at `idx` -/
  cell : Cell
  /-- the first store -/
  st₁ : State
  /-- the second store -/
  st₂ : State
  /-- the value in cell `idx` of `st₁` -/
  val₁ : Val
  /-- the value in cell `idx` of `st₂` -/
  val₂ : Val

/-- Premises for `len_agg_lock`. This is proof-only evidence. -/
private structure LenAggOk (s : LenAggSpec) (r₁ r₂ : Outcome) : Prop where
  /-- the stores satisfy `RelLens` -/
  rel : RelLens ⟨s.scope.labels, s.cells, s.lens⟩ s.st₁ s.st₂
  /-- cell `s.idx` has label `s.cell` -/
  cellEq : s.cells[s.idx]? = some s.cell
  /-- cell `s.idx` is tracked as fixed-length -/
  fixedLen : s.lens[s.idx]? = some true
  /-- cell `s.idx` does not hold a reference -/
  noRef : s.cell.ref = false
  /-- cell `s.idx` holds `s.val₁` in `s.st₁` -/
  val₁Eq : s.st₁.cells[s.idx]? = some s.val₁
  /-- cell `s.idx` holds `s.val₂` in `s.st₂` -/
  val₂Eq : s.st₂.cells[s.idx]? = some s.val₂
  /-- length evaluation of `s.val₁` yields `r₁` -/
  ev₁ :
    (match some s.val₁ with
      | some (.slice _ _ len) => some (Outcome.value (.usize len) s.st₁.tick)
      | some (.agg elems) => some (Outcome.value (.usize elems.length) s.st₁.tick)
      | _ => none) =
      some r₁
  /-- length evaluation of `s.val₂` yields `r₂` -/
  ev₂ :
    (match some s.val₂ with
      | some (.slice _ _ len) => some (Outcome.value (.usize len) s.st₂.tick)
      | some (.agg elems) => some (Outcome.value (.usize elems.length) s.st₂.tick)
      | _ => none) =
      some r₂

/-- Reading the length of a fixed-length non-reference aggregate cell locks publicly. -/
private theorem len_agg_lock {s : LenAggSpec} {b : Bool} {r₁ r₂ : Outcome} (ok : LenAggOk s r₁ r₂) :
    LockMode ⟨s.scope, s.cells, some s.lens, Out.at false (.leaf b) false⟩ r₁ r₂ := by
  have wf₁ := (ok.rel.rel.holds₁.cell s.idx s.cell s.val₁ ok.cellEq ok.val₁Eq).1 ok.noRef
  have wf₂ := (ok.rel.rel.holds₂.cell s.idx s.cell s.val₂ ok.cellEq ok.val₂Eq).1 ok.noRef
  have ev₁ := ok.ev₁
  have ev₂ := ok.ev₂
  cases hw₁ : s.val₁ with
  | agg es₁ =>
    rw [hw₁] at ev₁
    cases hw₂ : s.val₂ with
    | agg es₂ =>
      rw [hw₂] at ev₂
      simp only [Option.some.injEq] at ev₁ ev₂
      subst ev₁ ev₂
      have hv₁ := ok.val₁Eq
      have hv₂ := ok.val₂Eq
      rw [hw₁] at hv₁
      rw [hw₂] at hv₂
      rw [ok.rel.arrLen s.idx s.cell es₁ es₂ ok.cellEq ok.fixedLen ok.noRef hv₁ hv₂]
      exact
        lock_value (le := ⟨s.scope, s.cells, some s.lens, Out.at false (.leaf b) false⟩) ok.rel
          (fun _ => rfl)
    | slice _ _ _ =>
      rw [hw₂] at wf₂
      dsimp only [CellOk, Borrow.NoAlias.refFree, pointsBelow] at wf₂
      cases wf₂
    | _ =>
      rw [hw₂] at ev₂
      cases ev₂
  | slice _ _ _ =>
    rw [hw₁] at wf₁
    dsimp only [CellOk, Borrow.NoAlias.refFree, pointsBelow] at wf₁
    cases wf₁
  | _ =>
    rw [hw₁] at ev₁
    cases ev₁

/-- Premises for `len_fixed_lock`. This is proof-only evidence. -/
private structure LenFixedOk (c : LenCase) (lens : List Bool) (l : PlaceLabel) : Prop where
  /-- the active checking mode is fixed-length mode `some lens` -/
  modeEq : c.le.mode = some lens
  /-- `.len c.place` evaluates from related stores -/
  caseOk : LenCaseOk c
  /-- `viewPlace` accepts `c.place` with `l` -/
  viewOk : viewPlace c.le.cells c.place = .ok l
  /-- `placeFixedLen` accepts `c.place` -/
  fixedLen : placeFixedLen c.le.cells lens c.place = true
  /-- `c.place` is not a reference variable -/
  notRefVar : isRefVar c.le.cells c.place ≠ true

/-- Fixed-length flags, place label, and output secrecy flag for `len_fixed_*_lock`. This is
data. -/
private structure LenFixedSpec where
  /-- the fixed-length flags, innermost first -/
  lens : List Bool
  /-- the checked view label of the place -/
  label : PlaceLabel
  /-- the output secrecy bit of `.len` -/
  secret : Bool

/-- Variable case of `len_fixed_lock`. -/
private theorem len_fixed_var_lock {c : LenCase} {s : LenFixedSpec} {idx : Nat}
    (hplace : c.place = .var idx) (ok : LenFixedOk c s.lens s.label) :
    LockMode (c.le.withOut (Out.at false (.leaf s.secret) false)) c.r₁ c.r₂ := by
  have rel : RelLens ⟨c.le.scope.labels, c.le.cells, s.lens⟩ c.st₁ c.st₂ :=
    ok.caseOk.rel.toLens ok.modeEq
  have ev₁ := ok.caseOk.ev₁
  have ev₂ := ok.caseOk.ev₂
  rw [hplace] at ev₁ ev₂
  dsimp only [Exp.eval] at ev₁ ev₂
  have hfixed := ok.fixedLen
  rw [hplace] at hfixed
  have hlen := getElem?_eq_some_true_of_getD (by simpa [placeFixedLen] using hfixed)
  rcases hc : c.le.cells[idx]? with _ | cell
  · have hl := ok.viewOk
    rw [hplace] at hl
    simp [viewPlace, viewLabel, hc, refuse] at hl
  have hnr : cell.ref = false := by
    have hnv := ok.notRefVar
    rw [hplace] at hnv
    cases hr : cell.ref <;> simp_all [isRefVar]
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ : idx < c.st₁.cells.length := by
    rw [rel.rel.holds₁.length]
    exact lt
  have lt₂ : idx < c.st₂.cells.length := by
    rw [rel.rel.holds₂.length]
    exact lt
  simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
  rcases hw₁ : c.st₁.cells[idx]? with _ | w₁ <;> rw [hw₁] at ev₁
  · cases ev₁
  rcases hw₂ : c.st₂.cells[idx]? with _ | w₂ <;> rw [hw₂] at ev₂
  · cases ev₂
  have hle :
    c.le.withOut (Out.at false (.leaf s.secret) false) =
      ⟨c.le.scope, c.le.cells, some s.lens, Out.at false (.leaf s.secret) false⟩ := by
    cases hce : c.le
    simp only [LockEnv.withOut]
    have hm := ok.modeEq
    rw [hce] at hm
    exact congrArg (LockEnv.mk _ _ · _) hm
  rw [hle]
  exact
    len_agg_lock (s := ⟨c.le.scope, c.le.cells, s.lens, idx, cell, c.st₁, c.st₂, w₁, w₂⟩)
      ⟨rel, hc, hlen, hnr, hw₁, hw₂, ev₁, ev₂⟩

/-- Updating a `LockEnv`'s outcome when `le.mode = some lens` yields an explicit record. -/
private theorem LockEnv.withOut_of_mode {le : LockEnv} {lens : List Bool} {o : Out}
    (hm : le.mode = some lens) : le.withOut o = ⟨le.scope, le.cells, some lens, o⟩ := by
  cases hce : le
  simp only [LockEnv.withOut]
  rw [hce] at hm
  exact congrArg (LockEnv.mk _ _ · _) hm

/-- Dereference-of-variable case of `len_fixed_lock`. -/
private theorem len_fixed_deref_lock {c : LenCase} {s : LenFixedSpec} {idx : Nat}
    (hplace : c.place = .deref (.var idx)) (ok : LenFixedOk c s.lens s.label) :
    LockMode (c.le.withOut (Out.at false (.leaf s.secret) false)) c.r₁ c.r₂ := by
  have rel : RelLens ⟨c.le.scope.labels, c.le.cells, s.lens⟩ c.st₁ c.st₂ :=
    ok.caseOk.rel.toLens ok.modeEq
  have ev₁ := ok.caseOk.ev₁
  have ev₂ := ok.caseOk.ev₂
  have fixed := ok.fixedLen
  rw [hplace] at ev₁ ev₂ fixed
  dsimp only [Exp.eval] at ev₁ ev₂
  simp only [placeFixedLen] at fixed
  rcases hc : c.le.cells[idx]? with _ | cell <;> rw [hc] at fixed
  · cases fixed
  obtain ⟨hcr, hfl⟩ := Bool.and_eq_true _ _ |>.mp fixed
  have hlen := getElem?_eq_some_true_of_getD hfl
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  have lt₁ : idx < c.st₁.cells.length := by
    rw [rel.rel.holds₁.length]
    exact lt
  have lt₂ : idx < c.st₂.cells.length := by
    rw [rel.rel.holds₂.length]
    exact lt
  simp only [Place.resolve, lt₁, lt₂, ite_true, get_var lt₁, get_var lt₂] at ev₁ ev₂
  rcases hw₁ : c.st₁.cells[idx]? with _ | w₁ <;> rw [hw₁] at ev₁
  · cases ev₁
  rcases hw₂ : c.st₂.cells[idx]? with _ | w₂ <;> rw [hw₂] at ev₂
  · cases ev₂
  cases w₁ with
  | ref p₁ =>
    cases w₂ with
    | ref p₂ =>
      have hp := rel.refLen idx cell p₁ p₂ hc hlen hcr hw₁ hw₂
      subst hp
      obtain ⟨plt, psel, ptgt⟩ := rel.refTarget idx cell p₁ hc hlen hcr (.inl hw₁)
      obtain ⟨target, rt⟩ := (rel.rel.holds₁.cell idx cell _ hc hw₁).2 hcr
      have hvt := rt.points
      simp only [Val.target, Option.some.injEq] at hvt
      have tcell := rt.cell
      rw [hvt.symm] at tcell
      dsimp only at ev₁ ev₂
      have plt₁ : p₁.root < c.st₁.cells.length := by
        rw [rel.rel.holds₁.length]
        exact plt
      have plt₂ : p₁.root < c.st₂.cells.length := by
        rw [rel.rel.holds₂.length]
        exact plt
      rw [get_eq plt₁, rel.rel.holds₁.length, psel] at ev₁
      rw [get_eq plt₂, rel.rel.holds₂.length, psel] at ev₂
      dsimp only [Option.bind, Val.get] at ev₁ ev₂
      rcases hg₁ : c.st₁.cells[c.le.cells.length - 1 - p₁.root]? with _ | g₁ <;> rw [hg₁] at ev₁
      · cases ev₁
      rcases hg₂ : c.st₂.cells[c.le.cells.length - 1 - p₁.root]? with _ | g₂ <;> rw [hg₂] at ev₂
      · cases ev₂
      rw [LockEnv.withOut_of_mode ok.modeEq]
      exact
        len_agg_lock (s :=
          ⟨c.le.scope, c.le.cells, s.lens, c.le.cells.length - 1 - p₁.root, target.cell, c.st₁,
            c.st₂, g₁, g₂⟩)
          ⟨rel, tcell, ptgt, rt.noRef, hg₁, hg₂, ev₁, ev₂⟩
    | _ => cases ev₂
  | _ => cases ev₁

/-- Reading the length of a place tracked by `placeFixedLen` under fixed-length mode locks
publicly. -/
private theorem len_fixed_lock {c : LenCase} {lens : List Bool} {l : PlaceLabel} {b : Bool}
    (ok : LenFixedOk c lens l) :
    LockMode (c.le.withOut (Out.at false (.leaf b) false)) c.r₁ c.r₂ := by
  cases hp : c.place with
  | var idx => exact len_fixed_var_lock (s := ⟨lens, l, b⟩) hp ok
  | deref base =>
    cases base with
    | var idx => exact len_fixed_deref_lock (s := ⟨lens, l, b⟩) hp ok
    | _ =>
      have fixed := ok.fixedLen
      rw [hp] at fixed
      simp [placeFixedLen] at fixed
  | _ =>
    have fixed := ok.fixedLen
    rw [hp] at fixed
    simp [placeFixedLen] at fixed

/-- Length queries `.len p` lock in both plain and fixed-length modes. -/
private theorem len_lock (lc : LockCtx) (p : Place) : LockOk lc (.len p) := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  cases hmode : le.mode with
  | none =>
    have h' : lenLabel le.cells p >>= (fun b => pure (.at false (.leaf b) false)) = .ok le.out := by
      simp only [CheckEnv.check, hmode, checkMode, check] at h
      exact h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h'
    rw [le.eq_withOut (Except.ok.inj h).symm]
    dsimp only [lenLabel] at hb
    obtain ⟨l, hl, hb⟩ := bind_eq_ok hb
    cases hb
    by_cases refVar : isRefVar le.cells p = true
    · exact len_ref_var_lock (c := ⟨lc, le, p, st₁, st₂, r₁, r₂⟩) ⟨rel, ev₁, ev₂⟩ refVar
    · exact
        len_view_lock (c := ⟨lc, le, p, st₁, st₂, r₁, r₂⟩) ⟨rel, ev₁, ev₂⟩ hl
          (fun e' => by simpa [refVar] using e')
  | some
    lens =>
    have h' :
      lenLabelLens le.cells lens p >>= (fun b => pure (.at false (.leaf b) false)) =
        .ok le.out := by
      simp only [CheckEnv.check, hmode, checkMode, checkLens] at h
      exact h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h'
    rw [le.eq_withOut (Except.ok.inj h).symm]
    dsimp only [lenLabelLens] at hb
    obtain ⟨l, hl, hb⟩ := bind_eq_ok hb
    cases hb
    by_cases refVar : isRefVar le.cells p = true
    · exact len_ref_var_lock (c := ⟨lc, le, p, st₁, st₂, r₁, r₂⟩) ⟨rel, ev₁, ev₂⟩ refVar
    · by_cases fixed : placeFixedLen le.cells lens p = true
      · exact
          len_fixed_lock (c := ⟨lc, le, p, st₁, st₂, r₁, r₂⟩)
            ⟨hmode, ⟨rel, ev₁, ev₂⟩, hl, fixed, refVar⟩
      · exact
          len_view_lock (c := ⟨lc, le, p, st₁, st₂, r₁, r₂⟩) ⟨rel, ev₁, ev₂⟩ hl
            (fun e' => by simpa [refVar, fixed] using e')

/-- Every member of a list mapped via `mapM` produces a corresponding member of the result. -/
private theorem mapM_mem {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | _ :: _, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    obtain ⟨_, hbs, h⟩ := bind_eq_ok h
    cases h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨b, by simp, hb⟩
    · obtain ⟨z, hz, e⟩ := mapM_mem hbs y hy
      exact ⟨z, by simp [hz], e⟩

/-- `List.mapM` over `Option` depends only on the values of the mapped function on list
elements. -/
private theorem mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: _, h => by
    simp only [List.mapM_cons, h x (by simp),
      mapM_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Pointwise evaluation of a checked atom list in two related stores satisfies `ValAgreeList`. -/
private theorem mapM_atom_agree {env : RelEnv} {width : Width} {st₁ st₂ : State}
    (rel : Rel env st₁ st₂) :
    ∀ {xs : List Atom} {ts : List LabelTree} {es₁ es₂ : List Val},
      xs.mapM (atomLabel env.cells) = .ok ts →
        xs.mapM (Atom.eval width st₁.cells) = some es₁ →
        xs.mapM (Atom.eval width st₂.cells) = some es₂ → ValAgreeList ts es₁ es₂
  | [], ts, es₁, es₂, hts, he₁, he₂ => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hts he₁ he₂
    subst hts he₁ he₂
    rfl
  | a :: as, ts, es₁, es₂, hts, he₁, he₂ => by
    simp only [List.mapM_cons] at hts he₁ he₂
    obtain ⟨t, ht, hts⟩ := bind_eq_ok hts
    obtain ⟨ts', hts', hdone⟩ := bind_eq_ok hts
    cases hdone
    rcases ha₁ : a.eval width st₁.cells with _ | e₁ <;> rw [ha₁] at he₁
    · cases he₁
    rcases ha₂ : a.eval width st₂.cells with _ | e₂ <;> rw [ha₂] at he₂
    · cases he₂
    simp only [Option.bind_eq_bind, Option.bind_some] at he₁ he₂
    rcases hes₁ : as.mapM (Atom.eval width st₁.cells) with _ | es₁' <;> rw [hes₁] at he₁
    · cases he₁
    rcases hes₂ : as.mapM (Atom.eval width st₂.cells) with _ | es₂' <;> rw [hes₂] at he₂
    · cases he₂
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at he₁ he₂
    subst he₁ he₂
    exact ⟨rel.atom_agree (q := ⟨width, a, t⟩) ⟨ht, ha₁, ha₂⟩, mapM_atom_agree rel hts' hes₁ hes₂⟩

/-- Aggregate constructors `.mk ty args` lock. -/
private theorem mk_lock (lc : LockCtx) (ty : Ty) (args : List Atom) : LockOk lc (.mk ty args) := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  have h' : checkMk le.cells false ty args = .ok le.out := by
    cases hmode : le.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      exact h
  dsimp only [checkMk] at h'
  obtain ⟨ls, hls, h⟩ := bind_eq_ok h'
  rw [le.eq_withOut (Except.ok.inj h).symm]
  obtain ⟨vs₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨vs₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  cases ty with
  | struct _ _ =>
    exact lock_value (le := le.withOut _) rel (fun _ => mapM_atom_agree rel.rel hls hv₁ hv₂)
  | _ =>
    refine lock_value (le := le.withOut _) rel fun e => ?_
    have hcongr :
      args.mapM (Atom.eval lc.width st₁.cells) = args.mapM (Atom.eval lc.width st₂.cells) :=
      mapM_congr fun a ha => by
        obtain ⟨l, hl, ha⟩ := mapM_mem hls a ha
        have hpub : l.isSecret = false := by
          cases hsec : l.isSecret
          · rfl
          · exfalso
            have hany : ls.any LabelTree.isSecret = true := List.any_eq_true.mpr ⟨l, hl, hsec⟩
            simp_all
        exact rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨ha, hpub⟩
    rw [hcongr, hv₂, Option.some.injEq] at hv₁
    rw [hv₁]

/-- Enum variant constructors `.ctor ty tag a` lock. -/
private theorem ctor_lock (lc : LockCtx) (ty : Ty) (tag : Nat) (a : Atom) :
    LockOk lc (.ctor ty tag a) := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  have h' :
    atomLabel le.cells a >>= (fun l => pure (.at false (.leaf l.isSecret) false)) = .ok le.out := by
    cases hmode : le.mode <;>
      simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
      exact h
  obtain ⟨l, hl, h⟩ := bind_eq_ok h'
  rw [le.eq_withOut (Except.ok.inj h).symm]
  obtain ⟨_, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨_, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine lock_value (le := le.withOut _) rel fun e => ?_
  rw [rel.rel.atom_eq (q := ⟨lc.width, a, l⟩) ⟨hl, e⟩] at hv₁
  simp_all

/-- A reference made outside a `let` is refused by the check. -/
private theorem ref_lock (lc : LockCtx) (e : Exp)
    (ref :
      (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨ ∃ x p lo hi, e = .slice x p lo hi) :
    LockOk lc e := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  rcases ref with ⟨x, p, rfl⟩ | ⟨p, q, rfl⟩ | ⟨x, p, lo, hi, rfl⟩ <;>
    (cases hmode : le.mode <;>
        simp only [CheckEnv.check, hmode, checkMode, check, checkLens] at h <;>
        cases h)

/-- Loop-exit terms `.brk` and `.cont` lock. -/
private theorem exit_lock (lc : LockCtx) (e : Exp) (leaves : e = .brk ∨ e = .cont) :
    LockOk lc e := by
  intro le st₁ st₂ r₁ r₂ _ h rel _ _ _ ev₁ ev₂
  obtain ⟨-, hout⟩ := checkMode_exit leaves h
  rw [le.eq_withOut hout]
  rcases leaves with rfl | rfl <;> cases ev₁ <;> cases ev₂ <;> exact ⟨rel.tick, fun _ => trivial⟩

/-- Return expressions `.ret a` lock. -/
private theorem ret_lock (lc : LockCtx) (a : Atom) : LockOk lc (.ret a) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel _ _ _ ev₁ ev₂
  obtain ⟨l, rok⟩ := checkMode_ret h
  rw [le.eq_withOut rok.outEq]
  have leq := rok.flows
  obtain ⟨v₁, hv₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
  obtain ⟨v₂, hv₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
  refine ⟨rel.tick, fun _ => ?_⟩
  rw [LabelTree.raise_false] at leq
  exact ValAgree.mono leq (rel.rel.atom_agree (q := ⟨lc.width, a, l⟩) ⟨rok.atomOk, hv₁, hv₂⟩)

/-! ## Terms that run a part first -/

/-- The continuation outcome of a two-step evaluation whose first step yielded `r'`. This is
proof-only evidence. -/
private abbrev ThenStep (k : Val → State → Option Outcome) (r' r : Outcome) : Prop :=
  (∃ v, r'.signal = .normal v ∧ k v r'.state = some r) ∨ (r'.signal.early = true ∧ r = r')

/-- A run of a term that runs a part first and goes on only when the part finishes normally either
goes on from the part's normal end or ends with the part's early signal. -/
private theorem eval_then {x : Option Outcome} {k : Val → State → Option Outcome} {r : Outcome}
    (ev :
      (match x with
        | some ⟨.normal v, st'⟩ => k v st'
        | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
        | none => none) =
        some r) :
    ∃ r', x = some r' ∧ ThenStep k r' r := by
  split at ev
  · exact ⟨_, rfl, .inl ⟨_, rfl, ev⟩⟩
  · rename_i signal _ _
    cases ev
    exact ⟨_, rfl, .inr ⟨by cases signal <;> simp_all [Signal.early], rfl⟩⟩
  · cases ev

/-- Two runs that end at once stay related when each is confined under a secret program counter,
and their signals need not agree when the outcome allows an early exit. -/
private theorem lock_keeps {le : LockEnv} {st₁ st₂ : State} {r₁ r₂ : Outcome}
    (rel : RelMode le.modeEnv st₁ st₂) (ok : ModeKeepsOk le.modeEnv st₁ st₂ r₁.state r₂.state)
    (exit : le.out.exit = true) : LockMode le r₁ r₂ :=
  ⟨RelMode.keeps rel ok, fun e => by simp_all⟩

/-- Data for two-stage sequential composition in `lock_then`. This is data. -/
private structure LockThenSpec where
  /-- the lock environment for the whole expression -/
  le : LockEnv
  /-- the checked outcome of the first stage -/
  firstOut : Out
  /-- the first stage's outcome in the first run -/
  x₁ : Outcome
  /-- the first stage's outcome in the second run -/
  x₂ : Outcome
  /-- the final outcome in the first run -/
  r₁ : Outcome
  /-- the final outcome in the second run -/
  r₂ : Outcome
  /-- the second stage continuation in the first run -/
  k₁ : Val → State → Option Outcome
  /-- the second stage continuation in the second run -/
  k₂ : Val → State → Option Outcome

/-- Premises for `lock_then`. This is proof-only evidence. -/
private structure LockThenPremises (s : LockThenSpec) : Prop where
  /-- the two runs of the first stage lock -/
  first : LockMode (s.le.withOut s.firstOut) s.x₁ s.x₂
  /-- no early exit for the whole implies no early exit for the first stage -/
  exit : s.le.out.exit = false → s.firstOut.exit = false
  /-- when both first stages finish normally, the continuations lock -/
  both :
    ∀ v₁ v₂,
      s.x₁.signal = .normal v₁ →
        s.x₂.signal = .normal v₂ →
        s.k₁ v₁ s.x₁.state = some s.r₁ → s.k₂ v₂ s.x₂.state = some s.r₂ → LockMode s.le s.r₁ s.r₂
  /-- when the first stage may exit under secret pc, a normal first run's continuation is confined -/
  one₁ :
    s.firstOut.exit = true →
      ∀ v,
        s.x₁.signal = .normal v →
          s.k₁ v s.x₁.state = some s.r₁ → HalfKeepOk s.le.modeEnv s.x₁.state s.r₁.state
  /-- when the first stage may exit under secret pc, a normal second run's continuation is confined -/
  one₂ :
    s.firstOut.exit = true →
      ∀ v,
        s.x₂.signal = .normal v →
          s.k₂ v s.x₂.state = some s.r₂ → HalfKeepOk s.le.modeEnv s.x₂.state s.r₂.state
  /-- the first run follows the two-stage evaluation -/
  ev₁ : ThenStep s.k₁ s.x₁ s.r₁
  /-- the second run follows the two-stage evaluation -/
  ev₂ : ThenStep s.k₂ s.x₂ s.r₂

/-- When the parts of a two-stage term lock and the continuations lock after two normal ends, the
wholes lock; if only one run finishes early, the other run's continuation is confined. -/
private theorem lock_then {s : LockThenSpec} (pre : LockThenPremises s) :
    LockMode s.le s.r₁ s.r₂ := by
  have split : s.x₁.signal.early ≠ s.x₂.signal.early → s.firstOut.exit = true := fun ne => by
    cases ae : s.firstOut.exit
    · exact absurd (pre.first.agree ae).early ne
    · rfl
  rcases pre.ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, hr₁⟩ <;> rcases pre.ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, hr₂⟩
  · exact pre.both v₁ v₂ s₁ s₂ k₁ k₂
  · have hne : s.x₁.signal.early ≠ s.x₂.signal.early := by
      rw [s₁, e₂]
      simp [Signal.early]
    have ae := split hne
    rw [hr₂]
    exact
      ⟨RelMode.keep₁ pre.first.rel (pre.one₁ ae v₁ s₁ k₁), fun e => by
        have := pre.exit e
        simp_all⟩
  · have hne : s.x₁.signal.early ≠ s.x₂.signal.early := by
      rw [s₂, e₁]
      simp [Signal.early]
    have ae := split hne
    rw [hr₁]
    exact
      ⟨RelMode.keep₂ pre.first.rel (pre.one₂ ae v₂ s₂ k₂), fun e => by
        have := pre.exit e
        simp_all⟩
  · rw [hr₁, hr₂]
    exact ⟨pre.first.rel, fun e => (pre.first.agree (pre.exit e)).of_early e₁⟩

/-- Sequential composition `.seq first second` locks. -/
private theorem seq_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {first second : Exp} (okFirst : LockOk lc first) (okSecond : LockOk lc second) :
    LockOk lc (.seq first second) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨sq, sqOk⟩ := checkMode_seq h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have hfirst :=
    okFirst (le.withOut sq.firstOut) st₁.tick st₂.tick x₁ x₂ hsc sqOk.firstOk rel.tick
      (vis₁.mono fun _ m => .tail _ (List.mem_append_left _ m))
      (vis₂.mono fun _ m => .tail _ (List.mem_append_left _ m))
      (fun sym sig m => calls sym sig (List.mem_append_left _ m)) hx₁ hx₂
  have envOk' : EnvLabelled le.scope.labels lc.env := by
    rw [hsc]
    exact envOk
  have conf :
    sq.firstOut.exit = true →
      ∀ {o : Oracle} {x r : Outcome},
        Holds le.cells x.state →
          second.eval ⟨lc.width, lc.env o, o⟩ x.state = some r →
          Holds le.cells r.state ∧ Keeps le.cells x.state r.state :=
    fun ae {o} {x} {r} hh ev => by
    have hb := sqOk.secondOk
    simp only [CheckEnv.raise, ae, Bool.false_or] at hb
    have ran :=
      runMode (env := lc.env) (s :=
        ⟨lc.width, o, le.checkEnv true, second, sq.secondOut, x.state, r⟩) envOk' hb hh ev
    exact ⟨ran.holds, ran.keeps rfl⟩
  have exitFirst : le.out.exit = false → sq.firstOut.exit = false := fun e => by
    rw [sqOk.outEq] at e
    exact (Bool.or_eq_false_iff.mp e).1
  refine
    lock_then (s :=
      ⟨le, sq.firstOut, x₁, x₂, r₁, r₂, fun _ st => second.eval lc.ctx₁ st, fun _ st =>
        second.eval lc.ctx₂ st⟩)
      ⟨hfirst, exitFirst, fun v₁ v₂ s₁ s₂ k₁ k₂ => ?_, fun ae v s k =>
        let c := conf ae hfirst.rel.rel.holds₁ k
        ⟨c.2, c.1,
          (vis₁.seqSnd (s := ⟨first, second, st₁, x₁, v⟩) hx₁ s).agg (v := ⟨second, x₁.state⟩) k⟩,
        fun ae v s k =>
        let c := conf ae hfirst.rel.rel.holds₂ k
        ⟨c.2, c.1,
          (vis₂.seqSnd (s := ⟨first, second, st₂, x₂, v⟩) hx₂ s).agg (v := ⟨second, x₂.state⟩) k⟩,
        ev₁, ev₂⟩
  rw [le.eq_withOut sqOk.outEq]
  cases ae : sq.firstOut.exit
  · have hb := sqOk.secondOk
    simp only [CheckEnv.raise, ae, Bool.or_false] at hb
    exact
      (okSecond (le.withOut sq.secondOut) x₁.state x₂.state r₁ r₂ hsc hb hfirst.rel
            (vis₁.seqSnd (s := ⟨first, second, st₁, x₁, v₁⟩) hx₁ s₁)
            (vis₂.seqSnd (s := ⟨first, second, st₂, x₂, v₂⟩) hx₂ s₂)
            (fun sym sig m => calls sym sig (List.mem_append_right _ m)) k₁ k₂).mono_at
        ⟨fun e => (Bool.or_eq_false_iff.mp e).2, fun _ _ _ hv => hv⟩
  · have c₁ := conf ae hfirst.rel.rel.holds₁ k₁
    have c₂ := conf ae hfirst.rel.rel.holds₂ k₂
    exact
      lock_keeps (le := le.withOut (.at false sq.secondOut.tree (true || sq.secondOut.exit)))
        hfirst.rel
        ⟨c₁.2, c₂.2, c₁.1, c₂.1,
          (vis₁.seqSnd (s := ⟨first, second, st₁, x₁, v₁⟩) hx₁ s₁).agg (v := ⟨second, x₁.state⟩) k₁,
          (vis₂.seqSnd (s := ⟨first, second, st₂, x₂, v₂⟩) hx₂ s₂).agg (v := ⟨second, x₂.state⟩) k₂⟩
        (by simp [Out.at])

/-- The store update an assignment performs once its right-hand side finishes with value `v` by
writing `v` at `p`. -/
private abbrev assignRest (width : Width) (p : Place) (v : Val) (st : State) : Option Outcome :=
  match p.resolve width st with
  | some path => (st.set path v).map fun st'' => Outcome.value .unit st''
  | none => none

/-- Evaluation inputs for `assign_agg_len`. This is data. -/
private structure AssignAggSite where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the target place -/
  place : Place
  /-- the right-hand side expression -/
  rhs : Exp
  /-- the store before evaluating the assignment -/
  st : State
  /-- the outcome of evaluating `rhs` -/
  rhsOut : Outcome
  /-- the normal value produced by `rhs` -/
  val : Val
  /-- the final outcome of the assignment -/
  res : Outcome

/-- Evaluating the write step of a typed assignment preserves aggregate cell lengths. -/
private theorem assign_agg_len {s : AssignAggSite}
    (typ : VisitRun s.ctx ⟨.assign s.place s.rhs, s.st⟩)
    (hx : s.rhs.eval s.ctx s.st.tick = some s.rhsOut) (sx : s.rhsOut.signal = .normal s.val)
    (kr : assignRest s.ctx.width s.place s.val s.rhsOut.state = some s.res) :
    AggLenKept s.rhsOut.state s.res.state := by
  have ev_full : (Exp.assign s.place s.rhs).eval s.ctx s.st = some s.res := by
    dsimp only [Exp.eval]
    rw [hx]
    have hsig : s.rhsOut = ⟨.normal s.val, s.rhsOut.state⟩ := by
      cases ho : s.rhsOut
      simp only [ho] at sx
      simp [sx]
    rw [hsig]
    exact kr
  obtain ⟨scopeR, tyR, at_⟩ := typ
  have runRhs : TypeSound.Run s.ctx scopeR s.rhs s.st.tick :=
    at_.run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simpa [Lower.callSites] using m⟩
  obtain ⟨tyRhs, htyRhs⟩ := typeOf_assign_rhs at_.typed
  exact
    storeOk_aggLenKept
      (TypeSound.exp_ok s.ctx s.rhs scopeR s.st.tick tyRhs s.rhsOut runRhs htyRhs hx).1
      (TypeSound.exp_ok s.ctx (.assign s.place s.rhs) scopeR s.st tyR s.res at_.run at_.typed
          ev_full).1

/-- Data for unpacking a single assignment write step. This is data. -/
private structure AssignStepData where
  /-- the target word width -/
  width : Width
  /-- the target place -/
  place : Place
  /-- the checked label of `place` -/
  label : PlaceLabel
  /-- the outcome of the right-hand side -/
  rhsOut : Outcome
  /-- the final outcome of the assignment -/
  res : Outcome
  /-- the normal value produced by the right-hand side -/
  val : Val

/-- Premises for `assign_write_step`. This is proof-only evidence. -/
private structure AssignStepOk (cells : List Cell) (s : AssignStepData) : Prop where
  /-- `placeLabel` accepts `s.place` with `s.label` -/
  placeOk : placeLabel cells s.place = .ok s.label
  /-- `s.rhsOut`'s signal holds no reference -/
  free : s.rhsOut.signal.free = true
  /-- `s.rhsOut` finished normally with `s.val` -/
  sig : s.rhsOut.signal = .normal s.val
  /-- writing `s.val` at `s.place` produces `s.res` -/
  writeEq : assignRest s.width s.place s.val s.rhsOut.state = some s.res

/-- Result of unpacking a single assignment write step. This is proof-only evidence. -/
private structure AssignWriteOk (cells : List Cell) (s : AssignStepData) (path : Path) : Prop where
  /-- `s.place` resolves to `path` in `s.rhsOut.state` -/
  resolved : s.place.resolve s.width s.rhsOut.state = some path
  /-- writing `s.val` at `path` produces `s.res.state` -/
  setEq : s.rhsOut.state.set path s.val = some s.res.state
  /-- the assignment completes with normal unit signal -/
  sigEq : s.res.signal = .normal .unit
  /-- the updated store satisfies `Holds` -/
  holds : Holds cells s.res.state
  /-- writing to an all-secret place preserves public and reference cells -/
  keeps : s.label.tree.allSecret = true → Keeps cells s.rhsOut.state s.res.state

/-- The write step of an assignment resolves its place and updates the store once the right-hand
side finishes normally. -/
private theorem assign_write_step {cells : List Cell} {s : AssignStepData}
    (h : Holds cells s.rhsOut.state) (ok : AssignStepOk cells s) :
    ∃ path, AssignWriteOk cells s path := by
  have ev := ok.writeEq
  unfold assignRest at ev
  split at ev <;> try cases ev
  rename_i path hp
  obtain ⟨_, hs, hres⟩ := Option.map_eq_some_iff.mp ev
  have vf : refFree s.val = true := by
    have hf := ok.free
    rw [ok.sig] at hf
    exact hf
  have w :=
    h.set (w := ⟨path, s.label.tree, s.val⟩)
      ⟨h.resolve (q := ⟨s.width, s.place, s.label, path⟩) ⟨ok.placeOk, hp⟩, vf⟩ hs
  refine ⟨path, ⟨hp, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hres]
    exact hs
  · rw [← hres]
    rfl
  · rw [← hres]
    exact w.1
  · intro hsec
    rw [← hres]
    exact w.2 hsec

/-- Runtime values for the two-run write step of an assignment. This is data. -/
private structure AssignBothData where
  /-- the target word width -/
  width : Width
  /-- the target place -/
  place : Place
  /-- the first right-hand-side outcome -/
  x₁ : Outcome
  /-- the second right-hand-side outcome -/
  x₂ : Outcome
  /-- the first assignment outcome -/
  r₁ : Outcome
  /-- the second assignment outcome -/
  r₂ : Outcome
  /-- the first right-hand-side value -/
  val₁ : Val
  /-- the second right-hand-side value -/
  val₂ : Val

/-- Premises for locking the final write step of an assignment after both right-hand sides finish
normally. This is proof-only evidence. -/
private structure AssignBothOk (le : LockEnv) (asg : AssignChecked) (s : AssignBothData) :
    Prop where
  /-- `s.place` has label `asg.place` -/
  placeOk : placeLabel le.cells s.place = .ok asg.place
  /-- the raised right-hand-side label flows into `asg.place.tree` -/
  flows : LabelTree.le (asg.rhsOut.tree.raise asg.place.index) asg.place.tree = true
  /-- early exit of the right-hand side makes its value all-secret -/
  exitSecret : asg.rhsOut.exit = true → asg.rhsOut.tree.allSecret = true
  /-- the two right-hand-side runs lock -/
  first : LockMode (le.withOut asg.rhsOut) s.x₁ s.x₂
  /-- the first right-hand-side signal is reference-free -/
  free₁ : s.x₁.signal.free = true
  /-- the second right-hand-side signal is reference-free -/
  free₂ : s.x₂.signal.free = true
  /-- the first right-hand side finished normally with `s.val₁` -/
  sig₁ : s.x₁.signal = .normal s.val₁
  /-- the second right-hand side finished normally with `s.val₂` -/
  sig₂ : s.x₂.signal = .normal s.val₂
  /-- the first write produces `s.r₁` -/
  write₁ : assignRest s.width s.place s.val₁ s.x₁.state = some s.r₁
  /-- the second write produces `s.r₂` -/
  write₂ : assignRest s.width s.place s.val₂ s.x₂.state = some s.r₂
  /-- under fixed-length mode, the first write preserves aggregate lengths -/
  agg₁ : le.mode.isSome = true → AggLenKept s.x₁.state s.r₁.state
  /-- under fixed-length mode, the second write preserves aggregate lengths -/
  agg₂ : le.mode.isSome = true → AggLenKept s.x₂.state s.r₂.state

/-- The final write step of an assignment locks when both right-hand sides finish normally. -/
private theorem assign_both_lock {le : LockEnv} {asg : AssignChecked} {s : AssignBothData}
    (ok : AssignBothOk le asg s) :
    LockMode (le.withOut (.at false (.leaf false) asg.rhsOut.exit)) s.r₁ s.r₂ := by
  obtain ⟨path₁, w₁⟩ :=
    assign_write_step (s := ⟨s.width, s.place, asg.place, s.x₁, s.r₁, s.val₁⟩)
      ok.first.rel.rel.holds₁ ⟨ok.placeOk, ok.free₁, ok.sig₁, ok.write₁⟩
  obtain ⟨path₂, w₂⟩ :=
    assign_write_step (s := ⟨s.width, s.place, asg.place, s.x₂, s.r₂, s.val₂⟩)
      ok.first.rel.rel.holds₂ ⟨ok.placeOk, ok.free₂, ok.sig₂, ok.write₂⟩
  refine
    ⟨?_, fun _ => by
      rw [w₁.sigEq, w₂.sigEq]
      exact fun _ => rfl⟩
  cases nas : asg.place.tree.allSecret
  · have hidx : asg.place.index = false := by
      cases hi : asg.place.index
      · rfl
      · exfalso
        have := LabelTree.allSecret_of_le (LabelTree.allSecret_raise _ hi) ok.flows
        simp_all
    have hle : asg.rhsOut.tree.le asg.place.tree = true := by
      simpa [hidx, LabelTree.raise_false] using ok.flows
    have ox : asg.rhsOut.exit = false := by
      cases hx : asg.rhsOut.exit
      · rfl
      · exact absurd (LabelTree.allSecret_of_le (ok.exitSecret hx) hle) (by simp [nas])
    have agreeV : ValAgree asg.place.tree s.val₁ s.val₂ := by
      have hag := ok.first.agree ox
      rw [ok.sig₁, ok.sig₂] at hag
      exact ValAgree.mono hle hag
    have hres :=
      ok.first.rel.rel.resolve_eq (pc := ⟨s.width, s.place, asg.place⟩) ⟨ok.placeOk, nas, hidx⟩
    have hpath : path₁ = path₂ := by
      have hp₁ := w₁.resolved
      rw [hres, w₂.resolved, Option.some.injEq] at hp₁
      exact hp₁.symm
    subst hpath
    have lies₁ :=
      ok.first.rel.rel.holds₁.resolve (q := ⟨s.width, s.place, asg.place, path₁⟩)
        ⟨ok.placeOk, w₁.resolved⟩
    have lies₂ :=
      ok.first.rel.rel.holds₂.resolve (q := ⟨s.width, s.place, asg.place, path₁⟩)
        ⟨ok.placeOk, w₂.resolved⟩
    exact
      RelMode.of_rel ok.first.rel
        ⟨ok.first.rel.rel.set_agree (pt := ⟨path₁, asg.place.tree⟩)
            ⟨lies₂, agreeV, w₁.holds, w₂.holds, w₁.setEq, w₂.setEq⟩,
          RefsKept.of_set (w := ⟨path₁, asg.place.tree, s.val₁⟩) ok.first.rel.rel.holds₁ lies₁
            w₁.setEq,
          RefsKept.of_set (w := ⟨path₁, asg.place.tree, s.val₂⟩) ok.first.rel.rel.holds₂ lies₂
            w₂.setEq,
          ok.agg₁, ok.agg₂⟩
  · exact
      RelMode.keeps ok.first.rel ⟨w₁.keeps nas, w₂.keeps nas, w₁.holds, w₂.holds, ok.agg₁, ok.agg₂⟩

/-- Assignment expressions `.assign p rhs` lock. -/
private theorem assign_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {p : Place}
    {rhs : Exp} (okRhs : LockOk lc rhs) : LockOk lc (.assign p rhs) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨asg, asgOk⟩ := checkMode_assign h
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have first :=
    okRhs (le.withOut asg.rhsOut) st₁.tick st₂.tick x₁ x₂ hsc asgOk.rhsOk rel.tick
      (vis₁.mono fun _ m => .tail _ m) (vis₂.mono fun _ m => .tail _ m) calls hx₁ hx₂
  have envOk' : EnvLabelled le.scope.labels lc.env := by
    rw [hsc]
    exact envOk
  have free₁ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₁, le.checkEnv false, rhs, asg.rhsOut, st₁.tick, x₁⟩) envOk' asgOk.rhsOk
        rel.rel.holds₁.tick hx₁).free
  have free₂ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₂, le.checkEnv false, rhs, asg.rhsOut, st₂.tick, x₂⟩) envOk' asgOk.rhsOk
        rel.rel.holds₂.tick hx₂).free
  have bounded := checkMode_bounded rhs (le.checkEnv false) asg.rhsOut asgOk.rhsOk
  have secret : asg.rhsOut.exit = true → asg.place.tree.allSecret = true := fun e =>
    LabelTree.allSecret_of_le (LabelTree.allSecret_raise_tree _ _ (bounded.exitValue e)) asgOk.flows
  have hout := asgOk.outEq
  have exitRhs : le.out.exit = false → asg.rhsOut.exit = false := fun e => by
    rw [hout] at e
    simpa [Out.at] using e
  refine
    lock_then (s := ⟨le, asg.rhsOut, x₁, x₂, r₁, r₂, assignRest lc.width p, assignRest lc.width p⟩)
      ⟨first, exitRhs, fun v₁ v₂ s₁ s₂ k₁ k₂ => by
        rw [le.eq_withOut hout]
        exact
          assign_both_lock (s := ⟨lc.width, p, x₁, x₂, r₁, r₂, v₁, v₂⟩)
            ⟨asgOk.placeOk, asgOk.flows, bounded.exitValue, first, free₁, free₂, s₁, s₂, k₁, k₂,
              fun hm =>
              assign_agg_len (s := ⟨lc.ctx₁, p, rhs, st₁, x₁, v₁, r₁⟩) (vis₁.root.2 hm) hx₁ s₁ k₁,
              fun hm =>
              assign_agg_len (s := ⟨lc.ctx₂, p, rhs, st₂, x₂, v₂, r₂⟩) (vis₂.root.2 hm) hx₂ s₂ k₂⟩,
        fun ae v s k =>
        let ⟨_, w⟩ :=
          assign_write_step (s := ⟨lc.width, p, asg.place, x₁, r₁, v⟩) first.rel.rel.holds₁
            ⟨asgOk.placeOk, free₁, s, k⟩
        ⟨w.keeps (secret ae), w.holds, fun hm =>
          assign_agg_len (s := ⟨lc.ctx₁, p, rhs, st₁, x₁, v, r₁⟩) (vis₁.root.2 hm) hx₁ s k⟩,
        fun ae v s k =>
        let ⟨_, w⟩ :=
          assign_write_step (s := ⟨lc.width, p, asg.place, x₂, r₂, v⟩) first.rel.rel.holds₂
            ⟨asgOk.placeOk, free₂, s, k⟩
        ⟨w.keeps (secret ae), w.holds, fun hm =>
          assign_agg_len (s := ⟨lc.ctx₂, p, rhs, st₂, x₂, v, r₂⟩) (vis₂.root.2 hm) hx₂ s k⟩,
        ev₁, ev₂⟩

/-! ## Reference bindings and `let` -/

/-- The signal of a slice computed from its resolved path, its bounds, and the store reader. This
is data. -/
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
private theorem slice_signal (ctx : Ctx) (st : State) {x : Bool} (p : Place) (lo hi : Atom) :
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

/-- `sliceSignal` depends on the store reader only at the resolved path. -/
private theorem sliceSignal_congr {path : Path} {lo hi : Option Nat} {g₁ g₂ : Path → Option Val}
    (same : g₁ path = g₂ path) :
    sliceSignal (some path) lo hi g₁ = sliceSignal (some path) lo hi g₂ := by
  cases lo <;> cases hi <;> simp only [sliceSignal, same]

/-- Unpacked label data from `refBound` on a `.slice` expression. This is data. -/
private structure RefBoundSliceInfo where
  /-- the view label of the sliced place -/
  place : PlaceLabel
  /-- the label of the lower-bound atom -/
  loLabel : LabelTree
  /-- the label of the upper-bound atom -/
  hiLabel : LabelTree
  /-- the element secrecy flag of the sliced place -/
  elemSecret : Bool

/-- Evidence linking `RefBoundSliceInfo` to `refBound cells (.slice x p lo hi)`. This is
proof-only evidence. -/
private structure RefBoundSliceOk (cells : List Cell) (p : Place) (lo hi : Atom) (cell : Cell)
    (info : RefBoundSliceInfo) : Prop where
  /-- `viewPlace` accepts `p` with `info.place` -/
  viewOk : viewPlace cells p = .ok info.place
  /-- `atomLabel` accepts `lo` with `info.loLabel` -/
  loOk : atomLabel cells lo = .ok info.loLabel
  /-- `info.loLabel` is all-public -/
  loPub : info.loLabel.isSecret = false
  /-- `atomLabel` accepts `hi` with `info.hiLabel` -/
  hiOk : atomLabel cells hi = .ok info.hiLabel
  /-- `info.hiLabel` is all-public -/
  hiPub : info.hiLabel.isSecret = false
  /-- a non-all-secret slice has public place index -/
  pubIndex : info.place.tree.allSecret = false → info.place.index = false
  /-- the place label tree is the leaf `info.elemSecret` -/
  treeEq : info.place.tree = .leaf info.elemSecret
  /-- the resulting cell is `⟨info.place.tree, true⟩` -/
  cellEq : cell = ⟨info.place.tree, true⟩

/-- A `refBound` success on a slice expression yields `RefBoundSliceInfo` and `RefBoundSliceOk`. -/
private theorem refBound_slice_ok {cells : List Cell} {x : Bool} {p : Place} {lo hi : Atom}
    {ref : LetInRefInfo}
    (h : refBound cells (.slice x p lo hi) = some (.ok (ref.cell, ref.direct))) :
    ∃ info : RefBoundSliceInfo, RefBoundSliceOk cells p lo hi ref.cell info := by
  obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
  obtain ⟨llo, hlo, h⟩ := bind_eq_ok h
  obtain ⟨lhi, hhi, h⟩ := bind_eq_ok h
  dsimp only at h
  split at h
  · cases h
  rename_i nb
  have hb : llo.isSecret = false ∧ lhi.isSecret = false := by
    cases h1 : llo.isSecret <;> cases h2 : lhi.isSecret <;> simp_all
  cases ht : l.tree with
  | node _ _ => simp [ht, refuse] at h
  | leaf s =>
    simp only [ht] at h
    split at h
    · cases h
    · have hpair := Except.ok.inj h
      have hcell : ref.cell = ⟨.leaf s, true⟩ := (congrArg Prod.fst hpair).symm
      exact
        ⟨⟨l, llo, lhi, s⟩,
          ⟨hl, hlo, hb.1, hhi, hb.2, fun nas => by
            cases h' : l.index <;> simp_all [LabelTree.allSecret], ht, by rw [hcell, ht]⟩⟩

/-- A `refBound` success on a variable atom resolves to a reference cell in `cells`. -/
private theorem refBound_var_cell {cells : List Cell} {idx : Nat} {cell : Cell}
    {direct : Option (Nat × List Nat)}
    (h : refBound cells (.atom (.var idx)) = some (.ok (cell, direct))) :
    cells[idx]? = some cell ∧ cell.ref = true := by
  dsimp only [refBound] at h
  split at h <;> try cases h
  split at h <;> cases h
  exact ⟨‹_›, ‹_›⟩

/-- Reading a local variable evaluates to its cell value ticked once. -/
private theorem eval_read_var {ctx : Ctx} {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    (Exp.read (.var idx)).eval ctx st = st.cells[idx]?.map (Outcome.value · st.tick) := by
  simp only [Exp.eval, Place.resolve, lt, ite_true, get_var lt]

/-- Execution contexts and checked reference-binding data for `Rel.refBound_eq_view`. This is
data. -/
public structure RefBoundViewSite where
  /-- the target word width -/
  width : Width
  /-- the first run's function environment -/
  env₁ : Env
  /-- the second run's function environment -/
  env₂ : Env
  /-- the first run's oracle -/
  oracle₁ : Oracle
  /-- the second run's oracle -/
  oracle₂ : Oracle
  /-- the reference-binding expression -/
  bound : Exp
  /-- the cell label assigned to `bound` -/
  cell : Cell
  /-- the optional direct source path recorded by `refBound` -/
  direct : Option (Nat × List Nat)

/-- Premises for `Rel.refBound_eq_view_slice`. This is proof-only evidence. -/
private structure RefBoundViewSliceOk (cells : List Cell) (s : RefBoundViewSite) (sb : SliceBound) :
    Prop where
  /-- `s.bound` is the slice expression `sb` -/
  boundEq : s.bound = .slice sb.isMut sb.place sb.lo sb.hi
  /-- `refBound` accepts `s.bound` with `(s.cell, s.direct)` -/
  refOk : refBound cells s.bound = some (.ok (s.cell, s.direct))
  /-- `s.cell.label` is not all-secret -/
  notAllSecret : s.cell.label.allSecret = false

/-- Slice case of `Rel.refBound_eq_view`. -/
private theorem Rel.refBound_eq_view_slice {env : RelEnv} {st₁ st₂ : State} {s : RefBoundViewSite}
    {sb : SliceBound} (rel : Rel env st₁ st₂) (ok : RefBoundViewSliceOk env.cells s sb) :
    (s.bound.eval ⟨s.width, s.env₁, s.oracle₁⟩ st₁).map (·.signal) =
      (s.bound.eval ⟨s.width, s.env₂, s.oracle₂⟩ st₂).map (·.signal) := by
  have h := ok.refOk
  have nas := ok.notAllSecret
  rw [ok.boundEq] at h ⊢
  obtain ⟨info, sok⟩ := refBound_slice_ok (ref := ⟨s.cell, s.direct⟩) h
  have hcell : s.cell = ⟨info.place.tree, true⟩ := sok.cellEq
  rw [hcell] at nas
  have hs : info.elemSecret = false := by
    have htree := sok.treeEq
    rw [htree] at nas
    cases hsec : info.elemSecret <;> simp_all [LabelTree.allSecret]
  have view := rel.view_eq (width := s.width) sok.viewOk nas (sok.pubIndex nas)
  rw [slice_signal, slice_signal]
  dsimp only
  rw [view.1, rel.atom_scalar (q := ⟨s.width, sb.lo, info.loLabel⟩) ⟨sok.loOk, sok.loPub⟩,
    rel.atom_scalar (q := ⟨s.width, sb.hi, info.hiLabel⟩) ⟨sok.hiOk, sok.hiPub⟩]
  cases hr : sb.place.resolve s.width st₂ with
  | none => rfl
  | some
    path =>
    have pubP : info.place.tree.isSecret = false := by
      rw [sok.treeEq, hs]
      rfl
    have hr₁ : sb.place.resolve s.width st₁ = some path := by
      rw [view.1]
      exact hr
    exact sliceSignal_congr (view.2 pubP path hr₁)

/-- Two related stores give a reference or slice whose label is not all-secret the same value. -/
public theorem Rel.refBound_eq_view {env : RelEnv} {st₁ st₂ : State} {s : RefBoundViewSite}
    (rel : Rel env st₁ st₂) (h : refBound env.cells s.bound = some (.ok (s.cell, s.direct)))
    (nas : s.cell.label.allSecret = false) :
    (s.bound.eval ⟨s.width, s.env₁, s.oracle₁⟩ st₁).map (·.signal) =
      (s.bound.eval ⟨s.width, s.env₂, s.oracle₂⟩ st₂).map (·.signal) := by
  cases hb : s.bound with
  | borrow _ p =>
    rw [hb] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h
    · cases h
    · have hcell : s.cell = ⟨l.tree, true⟩ := (Prod.mk.inj (Except.ok.inj h)).1.symm
      rw [hcell] at nas
      have fits : l.index = false := by cases h' : l.index <;> simp_all
      simp only [Exp.eval, Option.map_map, rel.resolve_eq (pc := ⟨s.width, p, l⟩) ⟨hl, nas, fits⟩]
      rfl
  | slice x p lo hi =>
    rw [← hb]
    exact rel.refBound_eq_view_slice (sb := ⟨x, p, lo, hi⟩) ⟨hb, h, nas⟩
  | atom a =>
    rw [hb] at h
    cases a with
    | var idx =>
      obtain ⟨hc, hr⟩ := refBound_var_cell h
      simp only [Exp.eval, Atom.eval, Option.map_map, (rel.same idx _ hc).1 hr nas]
      rfl
    | _ => cases h
  | read p =>
    rw [hb] at h
    cases p with
    | var idx =>
      obtain ⟨hc, hr⟩ := refBound_var_cell h
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      have lt₁ : idx < st₁.cells.length := by
        rw [rel.holds₁.length]
        exact lt
      have lt₂ : idx < st₂.cells.length := by
        rw [rel.holds₂.length]
        exact lt
      rw [eval_read_var lt₁, eval_read_var lt₂, (rel.same idx _ hc).1 hr nas]
      simp only [Option.map_map]
      rfl
    | _ => cases h
  | _ =>
    rw [hb] at h
    cases h

/-- Premises for `Rel.refBound_sliceLen`. This is proof-only evidence. -/
private structure RefBoundEvalPairOk (cells : List Cell) (s : RefBoundViewSite)
    (st₁ st₂ st₁' st₂' : State) (w₁ w₂ : Val) : Prop where
  /-- `refBound` accepts `s.bound` with `(s.cell, s.direct)` -/
  refOk : refBound cells s.bound = some (.ok (s.cell, s.direct))
  /-- the first run evaluates `s.bound` to `.value w₁ st₁'` -/
  eval₁ : s.bound.eval ⟨s.width, s.env₁, s.oracle₁⟩ st₁ = some (.value w₁ st₁')
  /-- the second run evaluates `s.bound` to `.value w₂ st₂'` -/
  eval₂ : s.bound.eval ⟨s.width, s.env₂, s.oracle₂⟩ st₂ = some (.value w₂ st₂')

/-- A slice signal produced by `sliceSignal` with bounds `l` and `h` has length `h - l`. -/
private theorem sliceSignal_len {path a : Path} {l h s n : Nat} {g : Path → Option Val}
    (hsig : sliceSignal (some path) (some l) (some h) g = some (.normal (.slice a s n))) :
    n = h - l := by
  dsimp only [sliceSignal] at hsig
  cases hg : g path with
  | none => simp [hg] at hsig
  | some v =>
    rw [hg] at hsig
    cases v <;> simp only [reduceCtorEq] at hsig
    · split at hsig
      · simp only [Option.some.injEq, Signal.normal.injEq, Val.slice.injEq] at hsig
        exact hsig.2.2.symm
      · cases hsig
    · split at hsig
      · simp only [Option.some.injEq, Signal.normal.injEq, Val.slice.injEq] at hsig
        exact hsig.2.2.symm
      · cases hsig

/-- Two-run stores and values for `Rel.refBound_sliceLen_slice`. This is data. -/
private structure RefBoundEvalPair where
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first post-evaluation store -/
  st₁' : State
  /-- the second post-evaluation store -/
  st₂' : State
  /-- the first evaluated value -/
  w₁ : Val
  /-- the second evaluated value -/
  w₂ : Val

/-- Premises for `Rel.refBound_sliceLen_slice`. This is proof-only evidence. -/
private structure RefBoundSliceLenOk (cells : List Cell) (s : RefBoundViewSite) (sb : SliceBound)
    (p : RefBoundEvalPair) : Prop where
  /-- the two evaluations satisfy `RefBoundEvalPairOk` -/
  evalOk : RefBoundEvalPairOk cells s p.st₁ p.st₂ p.st₁' p.st₂' p.w₁ p.w₂
  /-- `s.bound` is the slice expression `sb` -/
  boundEq : s.bound = .slice sb.isMut sb.place sb.lo sb.hi

/-- Slice case of `Rel.refBound_sliceLen`. -/
private theorem Rel.refBound_sliceLen_slice {env : RelEnv} {s : RefBoundViewSite} {sb : SliceBound}
    {p : RefBoundEvalPair} (rel : Rel env p.st₁ p.st₂) (ok : RefBoundSliceLenOk env.cells s sb p) :
    ∀ a₁ a₂ s₁ s₂ n₁ n₂, p.w₁ = .slice a₁ s₁ n₁ → p.w₂ = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro a₁ a₂ s₁ s₂ n₁ n₂ hw₁ hw₂
  have h := ok.evalOk.refOk
  have ev₁ := ok.evalOk.eval₁
  have ev₂ := ok.evalOk.eval₂
  rw [ok.boundEq] at h ev₁ ev₂
  rw [hw₁] at ev₁
  rw [hw₂] at ev₂
  obtain ⟨info, sok⟩ := refBound_slice_ok (ref := ⟨s.cell, s.direct⟩) h
  have hsig := congrArg (Option.map (·.signal)) ev₁
  have hsig' := congrArg (Option.map (·.signal)) ev₂
  rw [slice_signal] at hsig hsig'
  simp only [Option.map_some, Outcome.value] at hsig hsig'
  rw [rel.atom_scalar (q := ⟨s.width, sb.lo, info.loLabel⟩) ⟨sok.loOk, sok.loPub⟩,
    rel.atom_scalar (q := ⟨s.width, sb.hi, info.hiLabel⟩) ⟨sok.hiOk, sok.hiPub⟩] at hsig
  cases hr₁ : sb.place.resolve s.width p.st₁ <;> rw [hr₁] at hsig
  · cases hsig
  cases hr₂ : sb.place.resolve s.width p.st₂ <;> rw [hr₂] at hsig'
  · cases hsig'
  cases ha : sb.lo.evalScalar s.width p.st₂.cells .usize <;> rw [ha] at hsig hsig'
  · cases hsig'
  cases hb' : sb.hi.evalScalar s.width p.st₂.cells .usize <;> rw [hb'] at hsig hsig'
  · cases hsig'
  exact (sliceSignal_len hsig).trans (sliceSignal_len hsig').symm

/-- When `refBound` gives a slice, both runs produce slices of the same length even for a secret
target because a cut slice uses public bounds and a copy reads the variable's cell. -/
private theorem Rel.refBound_sliceLen {env : RelEnv} {st₁ st₂ st₁' st₂' : State}
    {s : RefBoundViewSite} {w₁ w₂ : Val} (rel : Rel env st₁ st₂)
    (ok : RefBoundEvalPairOk env.cells s st₁ st₂ st₁' st₂' w₁ w₂) :
    ∀ a₁ a₂ s₁ s₂ n₁ n₂, w₁ = .slice a₁ s₁ n₁ → w₂ = .slice a₂ s₂ n₂ → n₁ = n₂ := by
  intro a₁ a₂ s₁ s₂ n₁ n₂ hw₁ hw₂
  cases hb : s.bound with
  | borrow _ _ =>
    have ev₁ := ok.eval₁
    rw [hb, hw₁] at ev₁
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp ev₁
    cases e
  | slice x p lo hi =>
    exact
      rel.refBound_sliceLen_slice (sb := ⟨x, p, lo, hi⟩) (p := ⟨st₁, st₂, st₁', st₂', w₁, w₂⟩)
        ⟨ok, hb⟩ a₁ a₂ s₁ s₂ n₁ n₂ hw₁ hw₂
  | atom a =>
    have h := ok.refOk
    have ev₁ := ok.eval₁
    have ev₂ := ok.eval₂
    rw [hb] at h ev₁ ev₂
    rw [hw₁] at ev₁
    rw [hw₂] at ev₂
    cases a with
    | var idx =>
      obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
      obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
      cases e₁
      cases e₂
      exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
    | _ => cases h
  | read p =>
    have h := ok.refOk
    have ev₁ := ok.eval₁
    have ev₂ := ok.eval₂
    rw [hb] at h ev₁ ev₂
    rw [hw₁] at ev₁
    rw [hw₂] at ev₂
    cases p with
    | var idx =>
      obtain ⟨hc, -⟩ := refBound_var_cell h
      have lt := (List.getElem?_eq_some_iff.mp hc).1
      have lt₁ : idx < st₁.cells.length := by
        rw [rel.holds₁.length]
        exact lt
      have lt₂ : idx < st₂.cells.length := by
        rw [rel.holds₂.length]
        exact lt
      rw [eval_read_var lt₁] at ev₁
      rw [eval_read_var lt₂] at ev₂
      obtain ⟨_, hv₁, e₁⟩ := Option.map_eq_some_iff.mp ev₁
      obtain ⟨_, hv₂, e₂⟩ := Option.map_eq_some_iff.mp ev₂
      cases e₁
      cases e₂
      exact rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ hv₁ hv₂
    | _ => cases h
  | _ =>
    have h := ok.refOk
    rw [hb] at h
    cases h

/-- Any cell returned by `refBound` has `ref = true`. -/
private theorem refBound_ref {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)} (h : refBound cells bound = some (.ok (cell, direct))) :
    cell.ref = true := by
  cases bound with
  | borrow _ p =>
    obtain ⟨_, _, h⟩ := bind_eq_ok (Option.some.inj h)
    split at h <;> cases h
    rfl
  | slice _ p lo hi =>
    obtain ⟨_, ok⟩ := refBound_slice_ok (ref := ⟨cell, direct⟩) h
    have hcell : cell = ⟨_, true⟩ := ok.cellEq
    rw [hcell]
  | atom a =>
    cases a with
    | var _ => exact (refBound_var_cell h).2
    | _ => cases h
  | read p =>
    cases p with
    | var _ => exact (refBound_var_cell h).2
    | _ => cases h
  | _ => cases h

/-- The local variable index referenced by a forwarding form accepted by `refBound`. This is
data. -/
private def refBoundVarIdx : Exp → Option Nat
  | .borrow _ (.deref (.var idx)) | .atom (.var idx) | .read (.var idx) => some idx
  | _ => none

/-- Evidence that a fixed-length reference binding directly borrows a tracked whole cell. This is
proof-only evidence. -/
private structure RefSourceDirect (cells : List Cell) (lens : List Bool) (bound : Exp) (p : Path)
    (ex : Bool) : Prop where
  /-- `bound` directly borrows local variable `cells.length - 1 - p.root` -/
  boundEq : bound = .borrow ex (.var (cells.length - 1 - p.root))
  /-- the target root lies within `cells` -/
  rootLt : p.root < cells.length
  /-- the target selector is empty -/
  selNil : p.sel = []
  /-- the target cell is tracked as fixed-length -/
  fixedLen : lens[cells.length - 1 - p.root]? = some true

/-- Evidence that a fixed-length reference binding copies or reborrows a tracked reference cell.
This is proof-only evidence. -/
private structure RefSourceVar (cells : List Cell) (lens : List Bool) (bound : Exp) (st : State)
    (p : Path) (idx : Nat) (c : Cell) : Prop where
  /-- `bound` references local variable `idx` -/
  varEq : refBoundVarIdx bound = some idx
  /-- cell `idx` has label `c` -/
  cellEq : cells[idx]? = some c
  /-- cell `idx` is tracked as fixed-length -/
  fixedLen : lens[idx]? = some true
  /-- cell `idx` holds a reference -/
  isRef : c.ref = true
  /-- cell `idx` in `st` holds `.ref p` -/
  valEq : st.cells[idx]? = some (.ref p)

/-- Inputs for `refBound_ref_source`. This is data. -/
private structure RefSourceSite where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the active cell labels -/
  cells : List Cell
  /-- the fixed-length flags -/
  lens : List Bool
  /-- the reference-binding expression -/
  bound : Exp
  /-- the store before ticking -/
  st : State
  /-- the store after evaluating `bound` -/
  stAfter : State
  /-- the target path of the evaluated reference -/
  path : Path

/-- Premises for `refBound_ref_source`. This is proof-only evidence. -/
private structure RefSourceOk (s : RefSourceSite) : Prop where
  /-- `s.st` has one cell per label in `s.cells` -/
  lenEq : s.st.cells.length = s.cells.length
  /-- `refBound` accepts `s.bound` -/
  refOk : ∃ info : LetInRefInfo, refBound s.cells s.bound = some (.ok (info.cell, info.direct))
  /-- `refBoundFixedLen` accepts `s.bound` -/
  fixedLen : refBoundFixedLen s.cells s.lens s.bound = true
  /-- evaluating `s.bound` at `s.st.tick` yields `.value (.ref s.path) s.stAfter` -/
  evalEq : s.bound.eval s.ctx s.st.tick = some (.value (.ref s.path) s.stAfter)

/-- Borrow case of `refBound_ref_source`. -/
private theorem refBound_ref_source_borrow {s : RefSourceSite} {ex : Bool} {pl : Place}
    (hb : s.bound = .borrow ex pl) (ok : RefSourceOk s) :
    (∃ ex', RefSourceDirect s.cells s.lens s.bound s.path ex') ∨
      (∃ idx c, RefSourceVar s.cells s.lens s.bound s.st s.path idx c) := by
  have hlen_st := ok.lenEq
  have hfb := ok.fixedLen
  have hx := ok.evalEq
  obtain ⟨info, hl⟩ := ok.refOk
  rw [hb] at hfb hx hl
  simp only [refBoundFixedLen] at hfb
  cases pl with
  | var idx =>
    have hlen := getElem?_eq_some_true_of_getD (by simpa [placeFixedLen] using hfb)
    have lt : idx < s.cells.length := by
      rcases hc : s.cells[idx]? with _ | c
      · simp [refBound, placeLabel, hc, refuse, bind, Except.bind] at hl
      · exact (List.getElem?_eq_some_iff.mp hc).1
    have lt_st : idx < s.st.tick.cells.length := by simp [State.tick, hlen_st, lt]
    simp only [Exp.eval, Place.resolve, lt_st, ite_true, Option.map_eq_some_iff] at hx
    obtain ⟨_, hx', he⟩ := hx
    cases hx'
    have hpath : ⟨s.st.tick.cells.length - 1 - idx, []⟩ = s.path :=
      (by simpa [Outcome.value] using he : _ ∧ _).1
    have hidx : s.cells.length - 1 - s.path.root = idx := by
      rw [← hpath]
      simp only [State.tick, hlen_st]
      omega
    have hlt : s.path.root < s.cells.length := by
      rw [← hpath]
      simp only [State.tick, hlen_st]
      omega
    have hsel : s.path.sel = [] := by rw [← hpath]
    have hlen' : s.lens[s.cells.length - 1 - s.path.root]? = some true := by
      rw [hidx]
      exact hlen
    exact .inl ⟨ex, ⟨by rw [hb, hidx], hlt, hsel, hlen'⟩⟩
  | deref base =>
    cases base with
    | var idx =>
      simp only [placeFixedLen] at hfb
      rcases hc : s.cells[idx]? with _ | c <;> rw [hc] at hfb
      · cases hfb
      obtain ⟨hcr, hfl⟩ := Bool.and_eq_true _ _ |>.mp hfb
      have hlen := getElem?_eq_some_true_of_getD hfl
      have lt_st : idx < s.st.tick.cells.length := by
        simp [State.tick, hlen_st, (List.getElem?_eq_some_iff.mp hc).1]
      simp only [Exp.eval, Place.resolve, lt_st, ite_true, get_var lt_st] at hx
      rcases hp' : s.st.tick.cells[idx]? with _ | v' <;> rw [hp'] at hx
      · cases hx
      cases v' with
      | ref p' =>
        obtain ⟨_, hx', he⟩ := Option.map_eq_some_iff.mp hx
        cases hx'
        have hpEq : p' = s.path := (by simpa [Outcome.value] using he : _ ∧ _).1
        subst hpEq
        exact
          .inr
            ⟨idx, c,
              ⟨by
                rw [hb]
                rfl, hc, hlen, hcr, by simpa [State.tick] using hp'⟩⟩
      | _ => cases hx
    | _ => simp [placeFixedLen] at hfb
  | _ => simp [placeFixedLen] at hfb

/-- A `.ref` value evaluated from a fixed-length `refBound` expression comes either from a direct
borrow or from a tracked reference variable. -/
private theorem refBound_ref_source {s : RefSourceSite} (ok : RefSourceOk s) :
    (∃ ex, RefSourceDirect s.cells s.lens s.bound s.path ex) ∨
      (∃ idx c, RefSourceVar s.cells s.lens s.bound s.st s.path idx c) := by
  cases hb : s.bound with
  | borrow ex pl =>
    have h := refBound_ref_source_borrow hb ok
    rw [hb] at h
    exact h
  | slice x pl lo hi =>
    have hx := ok.evalEq
    rw [hb] at hx
    have hsig := congrArg (Option.map (·.signal)) hx
    rw [slice_signal] at hsig
    dsimp only [sliceSignal] at hsig
    simp only [Option.map_some] at hsig
    repeat' (split at hsig <;> try cases hsig)
  | atom a =>
    have hfb := ok.fixedLen
    have hx := ok.evalEq
    obtain ⟨info, hl⟩ := ok.refOk
    rw [hb] at hfb hx hl
    cases a with
    | var idx =>
      obtain ⟨hc, hr⟩ := refBound_var_cell hl
      have hlen := getElem?_eq_some_true_of_getD (by simpa [refBoundFixedLen] using hfb)
      obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp (by simpa [Exp.eval, Atom.eval] using hx)
      have hvEq : v = .ref s.path := (by simpa [Outcome.value] using he : _ ∧ _).1
      subst hvEq
      exact .inr ⟨idx, info.cell, ⟨rfl, hc, hlen, hr, by simpa [State.tick] using hv⟩⟩
    | _ => cases hl
  | read pl =>
    have hlen_st := ok.lenEq
    have hfb := ok.fixedLen
    have hx := ok.evalEq
    obtain ⟨info, hl⟩ := ok.refOk
    rw [hb] at hfb hx hl
    cases pl with
    | var idx =>
      obtain ⟨hc, hr⟩ := refBound_var_cell hl
      have hlen := getElem?_eq_some_true_of_getD (by simpa [refBoundFixedLen] using hfb)
      rw [eval_read_var (by simp [State.tick, hlen_st, (List.getElem?_eq_some_iff.mp hc).1])] at hx
      obtain ⟨v, hv, he⟩ := Option.map_eq_some_iff.mp hx
      have hvEq : v = .ref s.path := (by simpa [Outcome.value] using he : _ ∧ _).1
      subst hvEq
      exact .inr ⟨idx, info.cell, ⟨rfl, hc, hlen, hr, by simpa [State.tick] using hv⟩⟩
    | _ => cases hl
  | _ =>
    obtain ⟨_, hl⟩ := ok.refOk
    rw [hb] at hl
    cases hl

/-- Premises for `refBound_refLen` and `refBound_refTarget`. This is proof-only evidence. -/
private structure RefBoundFixedPairOk (env : LensEnv) (s : RefBoundViewSite)
    (st₁ st₂ st₁' st₂' : State) (w₁ w₂ : Val) : Prop where
  /-- `refBound` accepts `s.bound` with `(s.cell, s.direct)` -/
  refOk : refBound env.cells s.bound = some (.ok (s.cell, s.direct))
  /-- `refBoundFixedLen` accepts `s.bound` -/
  fixedLen : refBoundFixedLen env.cells env.lens s.bound = true
  /-- the first run evaluates `s.bound` at `st₁.tick` to `.value w₁ st₁'` -/
  eval₁ : s.bound.eval ⟨s.width, s.env₁, s.oracle₁⟩ st₁.tick = some (.value w₁ st₁')
  /-- the second run evaluates `s.bound` at `st₂.tick` to `.value w₂ st₂'` -/
  eval₂ : s.bound.eval ⟨s.width, s.env₂, s.oracle₂⟩ st₂.tick = some (.value w₂ st₂')

/-- Two runs of a fixed-length `refBound` expression producing references yield the same path. -/
private theorem refBound_refLen {env : LensEnv} {s : RefBoundViewSite} {st₁ st₂ st₁' st₂' : State}
    {w₁ w₂ : Val} (rel : RelLens env st₁ st₂)
    (ok : RefBoundFixedPairOk env s st₁ st₂ st₁' st₂' w₁ w₂) :
    ∀ p₁ p₂, w₁ = .ref p₁ → w₂ = .ref p₂ → p₁ = p₂ := by
  intro p₁ p₂ hw₁ hw₂
  subst hw₁ hw₂
  have src₁ :=
    refBound_ref_source (s :=
      ⟨⟨s.width, s.env₁, s.oracle₁⟩, env.cells, env.lens, s.bound, st₁, st₁', p₁⟩)
      ⟨rel.rel.holds₁.length, ⟨⟨s.cell, s.direct⟩, ok.refOk⟩, ok.fixedLen, ok.eval₁⟩
  have src₂ :=
    refBound_ref_source (s :=
      ⟨⟨s.width, s.env₂, s.oracle₂⟩, env.cells, env.lens, s.bound, st₂, st₂', p₂⟩)
      ⟨rel.rel.holds₂.length, ⟨⟨s.cell, s.direct⟩, ok.refOk⟩, ok.fixedLen, ok.eval₂⟩
  rcases src₁ with ⟨_, d₁⟩ | ⟨idx₁, c₁, v₁⟩ <;> rcases src₂ with ⟨_, d₂⟩ | ⟨idx₂, c₂, v₂⟩
  · have hroot : env.cells.length - 1 - p₁.root = env.cells.length - 1 - p₂.root := by
      have hb := Exp.borrow.inj (d₁.boundEq.symm.trans d₂.boundEq)
      exact
        congrArg
          (fun x =>
            match x with
            | .var n => n
            | _ => 0)
          hb.2
    have hlt₁ := d₁.rootLt
    have hlt₂ := d₂.rootLt
    have hsel₁ := d₁.selNil
    have hsel₂ := d₂.selNil
    cases p₁
    cases p₂
    dsimp only at hlt₁ hlt₂ hsel₁ hsel₂ hroot
    subst hsel₁ hsel₂
    congr 1
    omega
  · have hv := v₂.varEq
    rw [d₁.boundEq] at hv
    cases hv
  · have hv := v₁.varEq
    rw [d₂.boundEq] at hv
    cases hv
  · obtain rfl : idx₁ = idx₂ := Option.some.inj (v₁.varEq.symm.trans v₂.varEq)
    obtain rfl : c₁ = c₂ := Option.some.inj (v₁.cellEq.symm.trans v₂.cellEq)
    exact rel.refLen idx₁ c₁ p₁ p₂ v₁.cellEq v₁.fixedLen v₁.isRef v₁.valEq v₂.valEq

/-- A reference produced by a fixed-length `refBound` expression targets a whole tracked cell. -/
private theorem refBound_refTarget {env : LensEnv} {s : RefBoundViewSite}
    {st₁ st₂ st₁' st₂' : State} {w₁ w₂ : Val} (rel : RelLens env st₁ st₂)
    (ok : RefBoundFixedPairOk env s st₁ st₂ st₁' st₂' w₁ w₂) :
    ∀ p,
      (w₁ = .ref p ∨ w₂ = .ref p) →
        p.root < env.cells.length ∧
          p.sel = [] ∧ env.lens[env.cells.length - 1 - p.root]? = some true := by
  intro p gor
  rcases gor with rfl | rfl
  · rcases
      refBound_ref_source (s :=
        ⟨⟨s.width, s.env₁, s.oracle₁⟩, env.cells, env.lens, s.bound, st₁, st₁', p⟩)
        ⟨rel.rel.holds₁.length, ⟨⟨s.cell, s.direct⟩, ok.refOk⟩, ok.fixedLen, ok.eval₁⟩ with
      ⟨_, d⟩ | ⟨idx, c, v⟩
    · exact ⟨d.rootLt, d.selNil, d.fixedLen⟩
    · exact rel.refTarget idx c p v.cellEq v.fixedLen v.isRef (.inl v.valEq)
  · rcases
      refBound_ref_source (s :=
        ⟨⟨s.width, s.env₂, s.oracle₂⟩, env.cells, env.lens, s.bound, st₂, st₂', p⟩)
        ⟨rel.rel.holds₂.length, ⟨⟨s.cell, s.direct⟩, ok.refOk⟩, ok.fixedLen, ok.eval₂⟩ with
      ⟨_, d⟩ | ⟨idx, c, v⟩
    · exact ⟨d.rootLt, d.selNil, d.fixedLen⟩
    · exact rel.refTarget idx c p v.cellEq v.fixedLen v.isRef (.inr v.valEq)

/-- Premises for `letIn_agg_body`. This is proof-only evidence. -/
private structure LetAggOk (ctx : Ctx) (s : LetStepData) (r : Outcome) : Prop where
  /-- `s.bound` evaluates at `s.st.tick` to `s.out` -/
  evalBound : s.bound.eval ctx s.st.tick = some s.out
  /-- `s.out` finished normally with `s.val` -/
  sig : s.out.signal = .normal s.val
  /-- evaluating `s.body` with `s.val` pushed and popping yields `r` -/
  evalBody : (s.body.eval ctx (s.out.state.push s.val)).map Outcome.pop = some r

/-- Under fixed-length mode, evaluating a `let` body and popping its cell preserves aggregate
lengths. -/
private theorem letIn_agg_body {ctx : Ctx} {mode : Option (List Bool)} {s : LetStepData}
    {r : Outcome} (vis : VisitsOk ctx mode (visits ctx (.letIn s.ty s.bound s.body) s.st))
    (ok : LetAggOk ctx s r) : mode.isSome = true → AggLenKept s.out.state r.state := fun hm => by
  obtain ⟨r', ev, rfl⟩ := Option.map_eq_some_iff.mp ok.evalBody
  exact ((vis.letBody ok.evalBound ok.sig).agg (v := ⟨s.body, s.out.state.push s.val⟩) ev hm).of_pop

/-- Evaluation inputs for `letIn_arr_len`. This is data. -/
private structure LetArrSite where
  /-- the element type of the array -/
  elem : Ty
  /-- the static array length -/
  len : Nat
  /-- the initializer expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the store before `.letIn` -/
  st : State
  /-- the initializer's outcome -/
  out : Outcome

/-- An array-typed `let` initializer evaluated from a `VisitRun` produces an aggregate of the
declared array length. -/
private theorem letIn_arr_len {ctx : Ctx} {s : LetArrSite} {es : List Val}
    (run : VisitRun ctx ⟨.letIn (.arr s.elem s.len) s.bound s.body, s.st⟩)
    (hx : s.bound.eval ctx s.st.tick = some s.out) (sx : s.out.signal = .normal (.agg es)) :
    es.length = s.len := by
  obtain ⟨scope, _, at_⟩ := run
  obtain ⟨tb, lb⟩ := typeOf_let_bound at_.typed
  have runB : TypeSound.Run ctx scope s.bound s.st.tick :=
    at_.run.tickSub ⟨fun _ m => by simp [visits, m], fun _ m => by simp [Lower.callSites, m]⟩
  have pv := (TypeSound.exp_ok ctx s.bound scope s.st.tick tb s.out runB lb.boundOk hx).2
  rw [sx] at pv
  obtain ⟨t, ht, hok⟩ := pv
  obtain rfl : t = .arr s.elem s.len := (lb.someBound t ht).1
  have locOk : Check.localTyOk (s.elem.arr s.len) = true := by
    cases hloc : Check.localTyOk (s.elem.arr s.len)
    · have hty := at_.typed
      simp [Check.typeOf, hloc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hty
    · rfl
  obtain ⟨_, arr⟩ :=
    TypeSound.fits_arr.mp ((hok locOk).fits (by simpa [Check.localTyOk] using locOk))
  have he := arr.valEq
  cases he
  exact arr.lengthEq

/-- Evaluation data for a two-run `.letIn` step whose initializers have already evaluated to `x₁`
and `x₂`. This is data. -/
private structure LetInLockCase where
  /-- the two-run context -/
  lc : LockCtx
  /-- the lock environment for the whole `letIn` -/
  le : LockEnv
  /-- the declared type of the bound variable -/
  ty : Ty
  /-- the initializer expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first initializer outcome -/
  x₁ : Outcome
  /-- the second initializer outcome -/
  x₂ : Outcome
  /-- the first whole outcome -/
  r₁ : Outcome
  /-- the second whole outcome -/
  r₂ : Outcome

/-- Common runtime premises for both branches of `letIn_lock`. This is proof-only evidence. -/
private structure LetInLockRunOk (c : LetInLockCase) : Prop where
  /-- the lock environment's scope matches `c.lc.scope` -/
  scopeEq : c.le.scope = c.lc.scope
  /-- the starting stores are related -/
  rel : RelMode c.le.modeEnv c.st₁ c.st₂
  /-- the first run's visits are well-typed -/
  vis₁ : VisitsOk c.lc.ctx₁ c.le.mode (visits c.lc.ctx₁ (.letIn c.ty c.bound c.body) c.st₁)
  /-- the second run's visits are well-typed -/
  vis₂ : VisitsOk c.lc.ctx₂ c.le.mode (visits c.lc.ctx₂ (.letIn c.ty c.bound c.body) c.st₂)
  /-- every call site inside the `letIn` noninterferes -/
  calls : CallsOk c.lc.scope c.lc.env c.lc.width (Lower.callSites (.letIn c.ty c.bound c.body))
  /-- the first initializer evaluates to `c.x₁` -/
  hx₁ : c.bound.eval c.lc.ctx₁ c.st₁.tick = some c.x₁
  /-- the second initializer evaluates to `c.x₂` -/
  hx₂ : c.bound.eval c.lc.ctx₂ c.st₂.tick = some c.x₂
  /-- the first run continues from `c.x₁` into `c.body` -/
  ev₁ : ThenStep (fun v st => (c.body.eval c.lc.ctx₁ (st.push v)).map Outcome.pop) c.x₁ c.r₁
  /-- the second run continues from `c.x₂` into `c.body` -/
  ev₂ : ThenStep (fun v st => (c.body.eval c.lc.ctx₂ (st.push v)).map Outcome.pop) c.x₂ c.r₂

/-- Premises for `letIn_arrB`. This is proof-only evidence. -/
private structure LetInArrOk (c : LetInLockCase) (v₁ v₂ : Val) : Prop where
  /-- the first run has a `VisitRun` witness -/
  run₁ : VisitRun c.lc.ctx₁ ⟨.letIn c.ty c.bound c.body, c.st₁⟩
  /-- the second run has a `VisitRun` witness -/
  run₂ : VisitRun c.lc.ctx₂ ⟨.letIn c.ty c.bound c.body, c.st₂⟩
  /-- the first initializer finished normally with `v₁` -/
  sig₁ : c.x₁.signal = .normal v₁
  /-- the second initializer finished normally with `v₂` -/
  sig₂ : c.x₂.signal = .normal v₂
  /-- `c.ty` is an array type -/
  isArr : c.ty.isArr = true

/-- Two typed runs of an array-typed `let` binding produce aggregates of equal length. -/
private theorem letIn_arrB {c : LetInLockCase} {v₁ v₂ : Val} (run : LetInLockRunOk c)
    (ok : LetInArrOk c v₁ v₂) :
    ∀ es₁ es₂, v₁ = .agg es₁ → v₂ = .agg es₂ → es₁.length = es₂.length := by
  intro es₁ es₂ hv₁ hv₂
  subst hv₁ hv₂
  have hty := ok.isArr
  cases hct : c.ty with
  | arr elem len =>
    have hr₁ := ok.run₁
    have hr₂ := ok.run₂
    rw [hct] at hr₁ hr₂
    exact
      (letIn_arr_len (s := ⟨elem, len, c.bound, c.body, c.st₁, c.x₁⟩) hr₁ run.hx₁ ok.sig₁).trans
        (letIn_arr_len (s := ⟨elem, len, c.bound, c.body, c.st₂, c.x₂⟩) hr₂ run.hx₂ ok.sig₂).symm
  | _ =>
    rw [hct] at hty
    simp [Ty.isArr] at hty

/-- Premises linking a reference-binding initializer to its evaluated values `w₁` and `w₂`. This
is proof-only evidence. -/
private structure LetInRefValuesOk (c : LetInLockCase) (info : LetInRefInfo) (w₁ w₂ : Val) :
    Prop where
  /-- `refBound` accepts `c.bound` with `info` -/
  refOk : refBound c.le.cells c.bound = some (.ok (info.cell, info.direct))
  /-- the first initializer evaluates to `.value w₁ c.st₁.tick.tick` -/
  val₁Eq : c.x₁ = .value w₁ c.st₁.tick.tick
  /-- the second initializer evaluates to `.value w₂ c.st₂.tick.tick` -/
  val₂Eq : c.x₂ = .value w₂ c.st₂.tick.tick

/-- A reference-binding initializer satisfies `ModePushOk` for pushing its cell in
`letIn_ref_lock`. -/
private theorem letIn_ref_pushOk {c : LetInLockCase} {info : LetInRefInfo} {w₁ w₂ : Val}
    (run : LetInLockRunOk c) (ok : LetInRefValuesOk c info w₁ w₂) :
    ModePushOk c.le.modeEnv ⟨info.cell, w₁, w₂⟩ (refBoundMode c.le.cells c.le.mode c.bound) := by
  have hx₁' : c.bound.eval c.lc.ctx₁ c.st₁.tick = some (.value w₁ c.st₁.tick.tick) := by
    rw [← ok.val₁Eq]
    exact run.hx₁
  have hx₂' : c.bound.eval c.lc.ctx₂ c.st₂.tick = some (.value w₂ c.st₂.tick.tick) := by
    rw [← ok.val₂Eq]
    exact run.hx₂
  obtain ⟨u₁, hu₁, top₁⟩ :=
    refBound_run (s :=
      ⟨c.le.cells, c.bound, info.cell, info.direct, c.lc.ctx₁, c.st₁.tick,
        .value w₁ c.st₁.tick.tick⟩)
      ok.refOk run.rel.rel.holds₁.tick hx₁'
  obtain ⟨u₂, hu₂, top₂⟩ :=
    refBound_run (s :=
      ⟨c.le.cells, c.bound, info.cell, info.direct, c.lc.ctx₂, c.st₂.tick,
        .value w₂ c.st₂.tick.tick⟩)
      ok.refOk run.rel.rel.holds₂.tick hx₂'
  dsimp only [Outcome.value] at hu₁ hu₂
  have hw₁Eq : w₁ = u₁ := by
    have hsig := congrArg Outcome.signal hu₁
    exact Signal.normal.inj hsig
  have hw₂Eq : w₂ = u₂ := by
    have hsig := congrArg Outcome.signal hu₂
    exact Signal.normal.inj hsig
  subst hw₁Eq hw₂Eq
  let viewSite : RefBoundViewSite :=
    ⟨c.lc.width, c.lc.env c.lc.oracle₁, c.lc.env c.lc.oracle₂, c.lc.oracle₁, c.lc.oracle₂, c.bound,
      info.cell, info.direct⟩
  have sameRef : info.cell.ref = true → info.cell.label.allSecret = false → w₁ = w₂ := fun _ nas =>
    by
    have h' := run.rel.rel.tick.refBound_eq_view (s := viewSite) ok.refOk nas
    dsimp only [viewSite] at h'
    rw [hx₁', hx₂'] at h'
    simpa [Outcome.value] using h'
  have sameVal : info.cell.ref = false → ValAgree info.cell.label w₁ w₂ := fun nr =>
    absurd (refBound_ref ok.refOk) (by simp [nr])
  refine
    ⟨⟨top₁, top₂, sameRef, sameVal,
        run.rel.rel.tick.refBound_sliceLen (s := viewSite) ⟨ok.refOk, hx₁', hx₂'⟩⟩,
      fun _ _ nr => absurd (refBound_ref ok.refOk) (by simpa using nr), fun lens hm hfb _ => ?_,
      fun lens hm hfb _ => ?_⟩
  · have relL := run.rel.toLens hm
    have hfb' : refBoundFixedLen c.le.cells lens c.bound = true := by
      dsimp only [refBoundMode] at hfb
      rw [show c.le.mode = some lens from hm] at hfb
      exact hfb
    exact refBound_refLen (s := viewSite) relL ⟨ok.refOk, hfb', hx₁', hx₂'⟩
  · have relL := run.rel.toLens hm
    have hfb' : refBoundFixedLen c.le.cells lens c.bound = true := by
      dsimp only [refBoundMode] at hfb
      rw [show c.le.mode = some lens from hm] at hfb
      exact hfb
    exact refBound_refTarget (s := viewSite) relL ⟨ok.refOk, hfb', hx₁', hx₂'⟩

/-- Reference-binding branch of `letIn_lock`. -/
private theorem letIn_ref_lock {c : LetInLockCase} {info : LetInRefInfo}
    (okBody : LockOk c.lc c.body) (run : LetInLockRunOk c)
    (ref : LetInRefOk (c.le.checkEnv false) c.bound c.body c.le.out info) :
    LockMode c.le c.r₁ c.r₂ := by
  obtain ⟨w₁, hw₁, _⟩ :=
    refBound_run (s := ⟨c.le.cells, c.bound, info.cell, info.direct, c.lc.ctx₁, c.st₁.tick, c.x₁⟩)
      ref.refOk run.rel.rel.holds₁.tick run.hx₁
  obtain ⟨w₂, hw₂, _⟩ :=
    refBound_run (s := ⟨c.le.cells, c.bound, info.cell, info.direct, c.lc.ctx₂, c.st₂.tick, c.x₂⟩)
      ref.refOk run.rel.rel.holds₂.tick run.hx₂
  dsimp only at hw₁ hw₂
  rcases run.ev₁ with ⟨v₁, s₁, k₁⟩ | ⟨e₁, -⟩
  · rcases run.ev₂ with ⟨v₂, s₂, k₂⟩ | ⟨e₂, -⟩
    · rw [hw₁] at s₁
      rw [hw₂] at s₂
      cases s₁
      cases s₂
      obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp k₁
      obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp k₂
      have hx₁' : c.bound.eval c.lc.ctx₁ c.st₁.tick = some (.value w₁ c.st₁.tick.tick) := by
        rw [← hw₁]
        exact run.hx₁
      have hx₂' : c.bound.eval c.lc.ctx₂ c.st₂.tick = some (.value w₂ c.st₂.tick.tick) := by
        rw [← hw₂]
        exact run.hx₂
      have ey₁' : c.body.eval c.lc.ctx₁ (c.st₁.tick.tick.push w₁) = some r₁' := by
        simpa [hw₁, Outcome.value] using ey₁
      have ey₂' : c.body.eval c.lc.ctx₂ (c.st₂.tick.tick.push w₂) = some r₂' := by
        simpa [hw₂, Outcome.value] using ey₂
      have pushOk := letIn_ref_pushOk run ⟨ref.refOk, hw₁, hw₂⟩
      have lk :=
        (okBody (c.le.push info.cell (refBoundMode c.le.cells c.le.mode c.bound))
            (c.st₁.tick.tick.push w₁) (c.st₂.tick.tick.push w₂) r₁' r₂' run.scopeEq ref.bodyOk
            (RelMode.push run.rel.tick.tick pushOk)
            (run.vis₁.letBody (s := ⟨c.ty, c.bound, c.body, c.st₁, .value w₁ c.st₁.tick.tick, w₁⟩)
                hx₁' rfl).push
            (run.vis₂.letBody (s := ⟨c.ty, c.bound, c.body, c.st₂, .value w₂ c.st₂.tick.tick, w₂⟩)
                hx₂' rfl).push
            (fun sym sig m => run.calls sym sig (List.mem_append_right _ m)) ey₁' ey₂').pop
      rw [← hr₁, ← hr₂]
      exact lk
    · rw [hw₂] at e₂
      simp [Outcome.value, Signal.early] at e₂
  · rw [hw₁] at e₁
    simp [Outcome.value, Signal.early] at e₁

/-- Sub-expression lock hypotheses for `letIn_val_lock`. This is proof-only evidence. -/
private structure LetInSubLocks (lc : LockCtx) (bound body : Exp) : Prop where
  /-- the initializer satisfies `LockOk` -/
  okBound : LockOk lc bound
  /-- the body satisfies `LockOk` -/
  okBody : LockOk lc body

/-- Single-run continuation data for `letIn_val_conf`. This is data. -/
private structure LetInConfStep where
  /-- the oracle used for the body run -/
  oracle : Oracle
  /-- the initializer outcome -/
  initOut : Outcome
  /-- the normal initializer value -/
  val : Val
  /-- the popped body outcome -/
  res : Outcome

/-- Premises for `letIn_val_conf`. This is proof-only evidence. -/
private structure LetInConfOk (c : LetInLockCase) (info : LetInValInfo) (s : LetInConfStep) :
    Prop where
  /-- every Core function in `c.lc.env` satisfies `EnvLabelled` at `c.le.scope` -/
  envOk : EnvLabelled c.le.scope.labels c.lc.env
  /-- the value-binding check facts hold -/
  val : LetInValOk (c.le.checkEnv false) c.ty c.bound c.body c.le.out info
  /-- the initializer may exit -/
  boundExits : info.boundOut.exit = true
  /-- the initializer outcome's store satisfies `Holds` -/
  holds : Holds c.le.cells s.initOut.state
  /-- the initializer outcome's signal holds no reference -/
  free : s.initOut.signal.free = true
  /-- the initializer finished normally with `s.val` -/
  sig : s.initOut.signal = .normal s.val
  /-- evaluating `c.body` with `s.val` pushed and popping yields `s.res` -/
  evalBody :
    (c.body.eval ⟨c.lc.width, c.lc.env s.oracle, s.oracle⟩ (s.initOut.state.push s.val)).map
        Outcome.pop =
      some s.res

/-- A confined `let` body execution preserves `Holds` and `Keeps` when the initializer may exit
under a secret program counter. -/
private theorem letIn_val_conf {c : LetInLockCase} {info : LetInValInfo} {s : LetInConfStep}
    (step : LetInConfOk c info s) :
    Holds c.le.cells s.res.state ∧ Keeps c.le.cells s.initOut.state s.res.state := by
  obtain ⟨r', ev, hr⟩ := Option.map_eq_some_iff.mp step.evalBody
  have hb := step.val.bodyOk
  simp only [CheckEnv.raise, step.boundExits, Bool.false_or] at hb
  have hpush : Holds (⟨info.cellTree, false⟩ :: c.le.cells) (s.initOut.state.push s.val) :=
    step.holds.push (c := ⟨info.cellTree, false⟩)
      ⟨fun _ => by simpa [step.sig, Signal.free] using step.free, nofun⟩
  have ran :=
    runMode (env := c.lc.env) (s :=
      ⟨c.lc.width, s.oracle, (c.le.checkEnv true).push ⟨info.cellTree, false⟩ c.ty.isArr, c.body,
        info.bodyOut, s.initOut.state.push s.val, r'⟩)
      step.envOk hb hpush ev
  have popped := ran.pop (re := ⟨c.le.cells, true, info.bodyOut⟩)
  rw [← hr]
  exact ⟨popped.holds, popped.keeps rfl⟩

/-- Premises for `letIn_val_both`. This is proof-only evidence. -/
private structure LetInValBothOk (c : LetInLockCase) (info : LetInValInfo) (v₁ v₂ : Val) :
    Prop where
  /-- every Core function in `c.lc.env` satisfies `EnvLabelled` at `c.le.scope` -/
  envOk : EnvLabelled c.le.scope.labels c.lc.env
  /-- the `let` body satisfies `LockOk` -/
  okBody : LockOk c.lc c.body
  /-- the runtime premises of the `letIn` hold -/
  run : LetInLockRunOk c
  /-- the value-binding check facts hold -/
  val : LetInValOk (c.le.checkEnv false) c.ty c.bound c.body c.le.out info
  /-- the two runs of `c.bound` lock -/
  first : LockMode (c.le.withOut info.boundOut) c.x₁ c.x₂
  /-- the first initializer signal is reference-free -/
  free₁ : c.x₁.signal.free = true
  /-- the second initializer signal is reference-free -/
  free₂ : c.x₂.signal.free = true
  /-- the first initializer finished normally with `v₁` -/
  sig₁ : c.x₁.signal = .normal v₁
  /-- the second initializer finished normally with `v₂` -/
  sig₂ : c.x₂.signal = .normal v₂
  /-- the first body run evaluates to `c.r₁` -/
  eval₁ : (c.body.eval c.lc.ctx₁ (c.x₁.state.push v₁)).map Outcome.pop = some c.r₁
  /-- the second body run evaluates to `c.r₂` -/
  eval₂ : (c.body.eval c.lc.ctx₂ (c.x₂.state.push v₂)).map Outcome.pop = some c.r₂

/-- The both-normal continuation of a value-binding `let` expression satisfies `LockMode`. -/
private theorem letIn_val_both {c : LetInLockCase} {info : LetInValInfo} {v₁ v₂ : Val}
    (ok : LetInValBothOk c info v₁ v₂) : LockMode c.le c.r₁ c.r₂ := by
  rw [c.le.eq_withOut ok.val.outEq]
  cases be : info.boundOut.exit
  · obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp ok.eval₁
    obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp ok.eval₂
    have same : ValAgree info.cellTree v₁ v₂ := by
      have h' := ok.first.agree be
      rw [ok.sig₁, ok.sig₂] at h'
      exact ok.val.raised v₁ v₂ h'
    have hb := ok.val.bodyOk
    simp only [CheckEnv.raise, be, Bool.or_false] at hb
    have lkBody :=
      (ok.okBody ((c.le.withOut info.bodyOut).push ⟨info.cellTree, false⟩ c.ty.isArr)
          (c.x₁.state.push v₁) (c.x₂.state.push v₂) r₁' r₂' ok.run.scopeEq hb
          (RelMode.push_free (p := ⟨info.cellTree, c.ty.isArr, v₁, v₂⟩) ok.first.rel
            ⟨by simpa [ok.sig₁, Signal.free] using ok.free₁, by
              simpa [ok.sig₂, Signal.free] using ok.free₂, same, fun hm hty =>
              letIn_arrB ok.run
                ⟨ok.run.vis₁.root.2 hm, ok.run.vis₂.root.2 hm, ok.sig₁, ok.sig₂, hty⟩⟩)
          (ok.run.vis₁.letBody (s := ⟨c.ty, c.bound, c.body, c.st₁, c.x₁, v₁⟩) ok.run.hx₁
              ok.sig₁).push
          (ok.run.vis₂.letBody (s := ⟨c.ty, c.bound, c.body, c.st₂, c.x₂, v₂⟩) ok.run.hx₂
              ok.sig₂).push
          (fun sym sig m => ok.run.calls sym sig (List.mem_append_right _ m)) ey₁ ey₂).pop
    have lk :=
      lkBody.mono_at (val := info.bodyOut.tree) (exit := false || info.bodyOut.exit)
        ⟨fun e => (Bool.or_eq_false_iff.mp e).2, fun _ _ _ h => h⟩
    rw [← hr₁, ← hr₂]
    exact lk
  · have cf₁ :=
      letIn_val_conf (s := ⟨c.lc.oracle₁, c.x₁, v₁, c.r₁⟩)
        ⟨ok.envOk, ok.val, be, ok.first.rel.rel.holds₁, ok.free₁, ok.sig₁, ok.eval₁⟩
    have cf₂ :=
      letIn_val_conf (s := ⟨c.lc.oracle₂, c.x₂, v₂, c.r₂⟩)
        ⟨ok.envOk, ok.val, be, ok.first.rel.rel.holds₂, ok.free₂, ok.sig₂, ok.eval₂⟩
    exact
      lock_keeps (le := c.le.withOut (.at false info.bodyOut.tree (true || info.bodyOut.exit)))
        ok.first.rel
        ⟨cf₁.2, cf₂.2, cf₁.1, cf₂.1,
          letIn_agg_body (s := ⟨c.ty, c.bound, c.body, c.st₁, c.x₁, v₁⟩) ok.run.vis₁
            ⟨ok.run.hx₁, ok.sig₁, ok.eval₁⟩,
          letIn_agg_body (s := ⟨c.ty, c.bound, c.body, c.st₂, c.x₂, v₂⟩) ok.run.vis₂
            ⟨ok.run.hx₂, ok.sig₂, ok.eval₂⟩⟩
        (by simp [Out.at])

/-- Value-binding branch of `letIn_lock`. -/
private theorem letIn_val_lock {c : LetInLockCase} {info : LetInValInfo}
    (envOk : EnvLabelled c.lc.scope.labels c.lc.env) (sub : LetInSubLocks c.lc c.bound c.body)
    (run : LetInLockRunOk c)
    (val : LetInValOk (c.le.checkEnv false) c.ty c.bound c.body c.le.out info) :
    LockMode c.le c.r₁ c.r₂ := by
  have first :=
    sub.okBound (c.le.withOut info.boundOut) c.st₁.tick c.st₂.tick c.x₁ c.x₂ run.scopeEq val.boundOk
      run.rel.tick (run.vis₁.mono fun _ m => .tail _ (List.mem_append_left _ m))
      (run.vis₂.mono fun _ m => .tail _ (List.mem_append_left _ m))
      (fun sym sig m => run.calls sym sig (List.mem_append_left _ m)) run.hx₁ run.hx₂
  have envOk' : EnvLabelled c.le.scope.labels c.lc.env := by
    rw [run.scopeEq]
    exact envOk
  have free₁ :=
    (runMode (env := c.lc.env) (s :=
        ⟨c.lc.width, c.lc.oracle₁, c.le.checkEnv false, c.bound, info.boundOut, c.st₁.tick, c.x₁⟩)
        envOk' val.boundOk run.rel.rel.holds₁.tick run.hx₁).free
  have free₂ :=
    (runMode (env := c.lc.env) (s :=
        ⟨c.lc.width, c.lc.oracle₂, c.le.checkEnv false, c.bound, info.boundOut, c.st₂.tick, c.x₂⟩)
        envOk' val.boundOk run.rel.rel.holds₂.tick run.hx₂).free
  have hout := val.outEq
  have exitBound : c.le.out.exit = false → info.boundOut.exit = false := fun e => by
    rw [hout] at e
    exact (Bool.or_eq_false_iff.mp e).1
  exact
    lock_then (s :=
      ⟨c.le, info.boundOut, c.x₁, c.x₂, c.r₁, c.r₂, fun v st =>
        (c.body.eval c.lc.ctx₁ (st.push v)).map Outcome.pop, fun v st =>
        (c.body.eval c.lc.ctx₂ (st.push v)).map Outcome.pop⟩)
      ⟨first, exitBound, fun v₁ v₂ s₁ s₂ k₁ k₂ =>
        letIn_val_both ⟨envOk', sub.okBody, run, val, first, free₁, free₂, s₁, s₂, k₁, k₂⟩,
        fun be v s k =>
        let cf :=
          letIn_val_conf (s := ⟨c.lc.oracle₁, c.x₁, v, c.r₁⟩)
            ⟨envOk', val, be, first.rel.rel.holds₁, free₁, s, k⟩
        ⟨cf.2, cf.1,
          letIn_agg_body (s := ⟨c.ty, c.bound, c.body, c.st₁, c.x₁, v⟩) run.vis₁ ⟨run.hx₁, s, k⟩⟩,
        fun be v s k =>
        let cf :=
          letIn_val_conf (s := ⟨c.lc.oracle₂, c.x₂, v, c.r₂⟩)
            ⟨envOk', val, be, first.rel.rel.holds₂, free₂, s, k⟩
        ⟨cf.2, cf.1,
          letIn_agg_body (s := ⟨c.ty, c.bound, c.body, c.st₂, c.x₂, v⟩) run.vis₂ ⟨run.hx₂, s, k⟩⟩,
        run.ev₁, run.ev₂⟩

/-- Let bindings `.letIn ty bound body` lock. -/
private theorem letIn_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {ty : Ty}
    {bound body : Exp} (okBound : LockOk lc bound) (okBody : LockOk lc body) :
    LockOk lc (.letIn ty bound body) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨x₁, hx₁, ev₁⟩ := eval_then ev₁
  obtain ⟨x₂, hx₂, ev₂⟩ := eval_then ev₂
  have run : LetInLockRunOk ⟨lc, le, ty, bound, body, st₁, st₂, x₁, x₂, r₁, r₂⟩ :=
    ⟨hsc, rel, vis₁, vis₂, calls, hx₁, hx₂, ev₁, ev₂⟩
  rcases checkMode_letIn h with ⟨info, ref⟩ | ⟨info, val⟩
  · exact letIn_ref_lock okBody run ref
  · exact letIn_val_lock envOk ⟨okBound, okBody⟩ run val

/-! ## Terms that branch -/

/-- Expression, re-checked outcome, and two-run states for `lock_raised`. This is data. -/
private structure LockRaisedSite where
  /-- the expression being evaluated -/
  exp : Exp
  /-- the outcome returned by checking `exp` under a secret program counter -/
  out' : Out
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first evaluation outcome -/
  r₁ : Outcome
  /-- the second evaluation outcome -/
  r₂ : Outcome

/-- Premises for `lock_raised` when a checked expression is re-checked under a secret program
counter. This is proof-only evidence. -/
private structure LockRaisedOk (lc : LockCtx) (le : LockEnv) (s : LockRaisedSite) : Prop where
  /-- the lock environment's scope matches `lc.scope` -/
  scopeEq : le.scope = lc.scope
  /-- `s.exp` also checks under a secret program counter to `s.out'` -/
  checked : (le.checkEnv true).check s.exp = .ok s.out'
  /-- `s.out'` has the same early-exit flag as `le.out` -/
  exitEq : s.out'.exit = le.out.exit
  /-- the first run's visits are well-typed -/
  vis₁ : VisitsOk lc.ctx₁ le.mode (visits lc.ctx₁ s.exp s.st₁)
  /-- the second run's visits are well-typed -/
  vis₂ : VisitsOk lc.ctx₂ le.mode (visits lc.ctx₂ s.exp s.st₂)
  /-- the first run evaluates `s.exp` to `s.r₁` -/
  ev₁ : s.exp.eval lc.ctx₁ s.st₁ = some s.r₁
  /-- the second run evaluates `s.exp` to `s.r₂` -/
  ev₂ : s.exp.eval lc.ctx₂ s.st₂ = some s.r₂
  /-- normal results agree at `le.out.tree` whenever no early exit is allowed -/
  value :
    le.out.exit = false →
      ∀ v₁ v₂, s.r₁.signal = .normal v₁ → s.r₂.signal = .normal v₂ → ValAgree le.out.tree v₁ v₂

/-- A term that the check also accepts under a secret program counter, with the same early exits,
is confined in both runs. -/
private theorem lock_raised {lc : LockCtx} {le : LockEnv} {s : LockRaisedSite}
    (envOk : EnvLabelled lc.scope.labels lc.env) (rel : RelMode le.modeEnv s.st₁ s.st₂)
    (ok : LockRaisedOk lc le s) : LockMode le s.r₁ s.r₂ := by
  have envOk' : EnvLabelled le.scope.labels lc.env := by
    rw [ok.scopeEq]
    exact envOk
  have exitSub : true = true → s.out'.exit = true → le.out.exit = true := fun _ x => by
    rw [← ok.exitEq]
    exact x
  have ran₁ :=
    (runMode (env := lc.env) (s :=
          ⟨lc.width, lc.oracle₁, le.checkEnv true, s.exp, s.out', s.st₁, s.r₁⟩) envOk' ok.checked
          rel.rel.holds₁ ok.ev₁).sub
      (outer := ⟨le.cells, true, le.out⟩) ⟨rfl, fun _ => Keeps.refl _ _, id, exitSub⟩
  have ran₂ :=
    (runMode (env := lc.env) (s :=
          ⟨lc.width, lc.oracle₂, le.checkEnv true, s.exp, s.out', s.st₂, s.r₂⟩) envOk' ok.checked
          rel.rel.holds₂ ok.ev₂).sub
      (outer := ⟨le.cells, true, le.out⟩) ⟨rfl, fun _ => Keeps.refl _ _, id, exitSub⟩
  exact
    lock_secret rel
      ⟨ran₁, ran₂, ok.vis₁.agg (v := ⟨s.exp, s.st₁⟩) ok.ev₁,
        ok.vis₂.agg (v := ⟨s.exp, s.st₂⟩) ok.ev₂, ok.value⟩

/-- A `LockMode` outcome widens on the left of a branch join. -/
private theorem LockMode.join_left {le : LockEnv} {o₂ : Out} {r₁ r₂ : Outcome}
    (h : LockMode le r₁ r₂) :
    LockMode (le.withOut (.at false (le.out.tree.join o₂.tree) (le.out.exit || o₂.exit))) r₁ r₂ :=
  h.mono_at
    ⟨fun e => (Bool.or_eq_false_iff.mp e).1, fun _ _ _ hv =>
      ValAgree.mono (LabelTree.le_join_left le.out.tree o₂.tree) hv⟩

/-- A `LockMode` outcome widens on the right of a branch join. -/
private theorem LockMode.join_right {le : LockEnv} {o₁ : Out} {r₁ r₂ : Outcome}
    (h : LockMode le r₁ r₂) :
    LockMode (le.withOut (.at false (o₁.tree.join le.out.tree) (o₁.exit || le.out.exit))) r₁ r₂ :=
  h.mono_at
    ⟨fun e => (Bool.or_eq_false_iff.mp e).2, fun _ _ _ hv =>
      ValAgree.mono (LabelTree.le_join_right o₁.tree le.out.tree) hv⟩

/-- A conditional with a secret condition also checks under a secret program counter. -/
private theorem ite_raised_check {le : LockEnv} {c : Atom} {t f : Exp} {ic : IteChecked}
    (icOk : IteCheckedOk (le.checkEnv false) c t f le.out ic) (hsec : ic.condTree.isSecret = true) :
    (le.checkEnv true).check (.ite c t f) =
      .ok
        (.at true ((ic.thenOut.tree.join ic.elseOut.tree).raise true)
          (ic.thenOut.exit || ic.elseOut.exit)) := by
  have ht := icOk.thenOk
  have hf := icOk.elseOk
  simp only [CheckEnv.raise, hsec, Bool.false_or] at ht hf
  have hcond := icOk.condOk
  cases hmode : le.mode <;>
    simp only [CheckEnv.check, hmode, checkMode, check, checkLens, checkIteWith] at ht hf ⊢ <;>
    simp [hcond, hsec, ht, hf, bind, Except.bind, pure, Except.pure]

/-- Conditional expressions `.ite c t f` lock. -/
private theorem ite_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env) {c : Atom}
    {t f : Exp} (okThen : LockOk lc t) (okElse : LockOk lc f) : LockOk lc (.ite c t f) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨ic, icOk⟩ := checkMode_ite h
  rw [le.eq_withOut icOk.outEq]
  cases hsec : ic.condTree.isSecret
  · simp only [Exp.eval] at ev₁ ev₂
    have sc :=
      rel.rel.atom_scalar (q := ⟨lc.width, c, ic.condTree⟩) (ty := .bool) ⟨icOk.condOk, hsec⟩
    rw [sc] at ev₁
    split at ev₂ <;> try cases ev₂
    · rename_i hv
      simp only [hv] at ev₁
      have ht := icOk.thenOk
      simp only [CheckEnv.raise, hsec, Bool.or_false] at ht
      rw [LabelTree.raise_false]
      exact
        (okThen (le.withOut ic.thenOut) st₁.tick st₂.tick r₁ r₂ hsc ht rel.tick
            (vis₁.mono fun _ m => by simpa [visits, sc, hv] using Or.inr m)
            (vis₂.mono fun _ m => by simpa [visits, hv] using Or.inr m)
            (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ev₁ ev₂).join_left
    · rename_i hv
      simp only [hv] at ev₁
      have hf := icOk.elseOk
      simp only [CheckEnv.raise, hsec, Bool.or_false] at hf
      rw [LabelTree.raise_false]
      exact
        (okElse (le.withOut ic.elseOut) st₁.tick st₂.tick r₁ r₂ hsc hf rel.tick
            (vis₁.mono fun _ m => by simpa [visits, sc, hv] using Or.inr m)
            (vis₂.mono fun _ m => by simpa [visits, hv] using Or.inr m)
            (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ev₁ ev₂).join_right
  · exact
      lock_raised (le := le.withOut _) (s := ⟨.ite c t f, _, st₁, st₂, r₁, r₂⟩) envOk rel
        ⟨hsc, ite_raised_check (le := le) icOk hsec, rfl, vis₁, vis₂, ev₁, ev₂, fun _ v₁ v₂ _ _ =>
          ValAgree.of_allSecret
            (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ rfl))⟩

/-- A switch expression with a secret scrutinee also checks under a secret program counter. -/
private theorem switch_raised_check {le : LockEnv} {sw : TypeSound.SwitchExpr} {sc : SwitchChecked}
    (scOk : SwitchCheckedOk (le.checkEnv false) sw.head sw.arms sw.dflt le.out sc)
    (hsec : sc.scrutTree.isSecret = true) :
    (le.checkEnv true).check (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) =
      .ok
        (.at true ((sc.armsOut.tree.join sc.dfltOut.tree).raise true)
          (sc.armsOut.exit || sc.dfltOut.exit)) := by
  have harms := scOk.armsOk
  have hdflt := scOk.dfltOk
  simp only [CheckEnv.raise, hsec, Bool.false_or] at harms hdflt
  have hscrut := scOk.scrutOk
  cases hmode : le.mode <;>
    simp only [CheckEnv.check, CheckEnv.checkArms, hmode, checkMode, checkArmsMode, check,
      checkLens, checkSwitchWith] at harms hdflt ⊢ <;>
    simp [hscrut, hsec, harms, hdflt, bind, Except.bind, pure, Except.pure]

/-- Switch expressions `.switch a cases arms dflt` lock. -/
private theorem switch_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {sw : TypeSound.SwitchExpr} (okArms : ArmsLockOk lc sw.arms) (okDflt : LockOk lc sw.dflt) :
    LockOk lc (.switch sw.head.scrut sw.head.cases sw.arms sw.dflt) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨sc, scOk⟩ := checkMode_switch (hd := sw.head) h
  rw [le.eq_withOut scOk.outEq]
  cases hsec : sc.scrutTree.isSecret
  · simp only [Exp.eval] at ev₁ ev₂
    have sn := rel.rel.atom_nat (q := ⟨lc.width, sw.head.scrut, sc.scrutTree⟩) ⟨scOk.scrutOk, hsec⟩
    rw [sn] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i n hn
    simp only [hn] at ev₁
    split at ev₂
    · rename_i k hk
      simp only [hk] at ev₁
      have harms := scOk.armsOk
      simp only [CheckEnv.raise, hsec, Bool.or_false] at harms
      rw [LabelTree.raise_false]
      exact
        (okArms (le.withOut sc.armsOut) k st₁.tick st₂.tick r₁ r₂ hsc harms rel.tick
            (vis₁.mono fun _ m => by simpa [visits, sn, hn, hk] using Or.inr m)
            (vis₂.mono fun _ m => by simpa [visits, hn, hk] using Or.inr m)
            (fun _ _ m => calls _ _ (List.mem_append_left _ m)) ev₁ ev₂).join_left
    · rename_i hk
      simp only [hk] at ev₁
      have hdflt := scOk.dfltOk
      simp only [CheckEnv.raise, hsec, Bool.or_false] at hdflt
      rw [LabelTree.raise_false]
      exact
        (okDflt (le.withOut sc.dfltOut) st₁.tick st₂.tick r₁ r₂ hsc hdflt rel.tick
            (vis₁.mono fun _ m => by simpa [visits, sn, hn, hk] using Or.inr m)
            (vis₂.mono fun _ m => by simpa [visits, hn, hk] using Or.inr m)
            (fun _ _ m => calls _ _ (List.mem_append_right _ m)) ev₁ ev₂).join_right
  · exact
      lock_raised (le := le.withOut _) (s :=
        ⟨.switch sw.head.scrut sw.head.cases sw.arms sw.dflt, _, st₁, st₂, r₁, r₂⟩) envOk rel
        ⟨hsc, switch_raised_check (le := le) scOk hsec, rfl, vis₁, vis₂, ev₁, ev₂,
          fun _ v₁ v₂ _ _ =>
          ValAgree.of_allSecret
            (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ rfl))⟩

/-- An enum match with a secret scrutinee or index also checks under a secret program counter. -/
private theorem matchEnum_raised_check {le : LockEnv} {p : Place} {arms : ExpList}
    {mc : MatchChecked} (mcOk : MatchCheckedOk (le.checkEnv false) p arms le.out mc)
    (inner : (mc.scrut.tree.isSecret || mc.scrut.index) = true) :
    (le.checkEnv true).check (.matchEnum p arms) =
      .ok (.at true (mc.armsOut.tree.raise true) mc.armsOut.exit) := by
  have harms := mcOk.armsOk
  simp only [CheckEnv.enter, Bool.false_or, inner] at harms
  have hplace := mcOk.scrutOk
  cases hmode : le.mode <;>
    simp only [CheckEnv.check, CheckEnv.checkArms, hmode, checkMode, checkArmsMode, check,
      checkLens, checkMatchEnumWith, pushMode] at harms ⊢ <;>
    simp [hplace, harms, unbind, bind, Except.bind, pure, Except.pure]

/-- Enum pattern matches `.matchEnum p arms` lock. -/
private theorem matchEnum_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {p : Place} {arms : ExpList} (okArms : ArmsLockOk lc arms) : LockOk lc (.matchEnum p arms) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨mc, mcOk⟩ := checkMode_matchEnum h
  rw [le.eq_withOut mcOk.outEq]
  cases inner : (mc.scrut.tree.isSecret || mc.scrut.index)
  · simp only [Bool.or_eq_false_iff] at inner
    simp only [Exp.eval] at ev₁ ev₂
    have hr :=
      rel.rel.resolve_eq (pc := ⟨lc.width, p, mc.scrut⟩)
        ⟨mcOk.scrutOk, LabelTree.not_allSecret_of_not_isSecret inner.1, inner.2⟩
    rw [hr] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i path hp
    simp only [hp] at ev₁
    have hp₁ : p.resolve lc.width st₁ = some path := hr.trans hp
    have hget := rel.rel.lies (q := ⟨lc.width, p, mc.scrut, path⟩) ⟨mcOk.scrutOk, hp₁⟩ inner.1
    rw [hget] at ev₁
    split at ev₂ <;> try cases ev₂
    rename_i tag payload got
    simp only [got] at ev₁
    obtain ⟨r₁', ey₁, rfl⟩ := Option.map_eq_some_iff.mp ev₁
    obtain ⟨r₂', ey₂, rfl⟩ := Option.map_eq_some_iff.mp ev₂
    have free : refFree payload = true := by
      have hg :=
        rel.rel.holds₂.get_free (pr := ⟨path, mc.scrut.tree, .enum tag payload⟩)
          (rel.rel.holds₂.resolve (q := ⟨lc.width, p, mc.scrut, path⟩) ⟨mcOk.scrutOk, hp⟩) got
      simpa [pointsBelow] using hg
    have harms := mcOk.armsOk
    simp only [CheckEnv.enter, Bool.false_or, inner.1, inner.2] at harms
    have pushRel :=
      RelMode.push_free (p := ⟨.leaf false, false, payload, payload⟩) rel.tick
        ⟨free, free, ValAgree.refl _ _, fun _ _ es₁ es₂ h1 h2 => by
          cases h1
          cases h2
          rfl⟩
    exact
      (okArms ((le.withOut mc.armsOut).push ⟨.leaf false, false⟩ false) tag (st₁.tick.push payload)
            (st₂.tick.push payload) r₁' r₂' hsc harms pushRel
            (vis₁.mono fun _ m => by simpa [visits, hp₁, hget, got] using Or.inr m).push
            (vis₂.mono fun _ m => by simpa [visits, hp, got] using Or.inr m).push calls ey₁
            ey₂).pop.mono_at
        ⟨id, fun _ _ _ hv => by simpa [inner.1, inner.2, LabelTree.raise_false] using hv⟩
  · exact
      lock_raised (le := le.withOut _) (s := ⟨.matchEnum p arms, _, st₁, st₂, r₁, r₂⟩) envOk rel
        ⟨hsc, matchEnum_raised_check (le := le) mcOk inner, rfl, vis₁, vis₂, ev₁, ev₂,
          fun _ v₁ v₂ _ _ =>
          ValAgree.of_allSecret
            (LabelTree.allSecret_raise_tree _ _ (LabelTree.allSecret_raise _ (by simp [inner])))⟩

/-- Cons of an arm list locks when both the head arm and the tail lock. -/
private theorem cons_lock {lc : LockCtx} {e : Exp} {es : ExpList} (okArm : LockOk lc e)
    (okRest : ArmsLockOk lc es) : ArmsLockOk lc (.cons e es) := by
  intro le k st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨cc, ccOk⟩ := checkArmsMode_cons h
  rw [le.eq_withOut ccOk.outEq]
  cases k with
  | zero =>
    exact
      (okArm (le.withOut cc.headOut) st₁ st₂ r₁ r₂ hsc ccOk.headOk rel vis₁ vis₂
            (fun s g m => calls s g (List.mem_append_left _ m)) ev₁ ev₂).mono
        (fun e => (Bool.or_eq_false_iff.mp e).1)
        (fun _ _ _ hv => ValAgree.mono (LabelTree.le_join_left cc.headOut.tree cc.tailOut.tree) hv)
  | succ k =>
    exact
      (okRest (le.withOut cc.tailOut) k st₁ st₂ r₁ r₂ hsc ccOk.tailOk rel vis₁ vis₂
            (fun s g m => calls s g (List.mem_append_right _ m)) ev₁ ev₂).mono
        (fun e => (Bool.or_eq_false_iff.mp e).2)
        (fun _ _ _ hv => ValAgree.mono (LabelTree.le_join_right cc.headOut.tree cc.tailOut.tree) hv)

/-! ## Loops -/

/-- Whether a loop continues after an iteration that ends with a normal signal or `continue`. -/
private def _root_.Millipede.Core.Signal.goesOn : Signal → Bool
  | .normal _ | .cont => true
  | .brk | .ret _ => false

/-- The signal a loop leaves with after an iteration that stops it with a signal. -/
private def _root_.Millipede.Core.Signal.leave : Signal → Signal
  | .brk => .normal .unit
  | s => s

/-- An iteration of a loop either goes on to the rest of the iterations or stops the loop. -/
private theorem iterate_succ {body : Nat → State → Option Outcome} {count counter : Nat}
    {st : State} {r : Outcome} (ev : Exp.iterate body (count + 1) counter st = some r) :
    ∃ y,
      body counter st = some y ∧
        (y.signal.goesOn = true ∧ Exp.iterate body count (counter + 1) y.state = some r ∨
          y.signal.goesOn = false ∧ r = ⟨y.signal.leave, y.state⟩) := by
  simp only [Exp.iterate] at ev
  split at ev
  case' h_1 | h_2 => exact ⟨_, ‹_›, .inl ⟨rfl, ev⟩⟩
  case' h_3 | h_4 =>
    cases ev
    exact ⟨_, ‹_›, .inr ⟨rfl, rfl⟩⟩
  cases ev

/-- A loop finishes normally only with `()`. -/
private theorem iterate_unit {body : Nat → State → Option Outcome} :
    ∀ {count counter : Nat} {st : State} {r : Outcome} {v : Val},
      Exp.iterate body count counter st = some r → r.signal = .normal v → v = .unit
  | 0, _, _, _, _, ev, sig => by
    cases ev
    cases sig
    rfl
  | _ + 1, _, _, _, _, ev, sig => by
    obtain ⟨y, -, ⟨-, it⟩ | ⟨stop, rfl⟩⟩ := iterate_succ ev
    · exact iterate_unit it sig
    · revert stop sig
      cases y.signal <;> simp [Signal.goesOn, Signal.leave, eq_comm]

/-- Evaluation inputs for `loop_unit`. This is data. -/
private structure LoopUnitSite where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the loop header -/
  hd : LoopHead
  /-- the loop body -/
  body : Exp
  /-- the starting store -/
  st : State
  /-- the loop's outcome -/
  res : Outcome
  /-- the normal value produced by the loop -/
  val : Val

/-- A `.loop` expression finishes normally only with `()`. -/
private theorem loop_unit {s : LoopUnitSite}
    (ev : (Exp.loop s.hd.ty s.hd.lo s.hd.hi s.hd.limit s.body).eval s.ctx s.st = some s.res)
    (sig : s.res.signal = .normal s.val) : s.val = .unit := by
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev
  · exact iterate_unit ev sig
  · cases ev

/-- Signals that agree continue or stop a loop together. -/
private theorem Agree.goesOn {scope : Scope} {v : LabelTree} {s₁ s₂ : Signal}
    (h : Agree scope v s₁ s₂) : s₁.goesOn = s₂.goesOn := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn]

/-- Stopping signals that agree at a secret value tree leave the loop agreeing at `.leaf false`. -/
private theorem Agree.leave {scope : Scope} {s₁ s₂ : Signal} (h : Agree scope (.leaf true) s₁ s₂)
    (stop : s₁.goesOn = false) : Agree scope (.leaf false) s₁.leave s₂.leave := by
  cases s₁ <;> cases s₂ <;> simp_all [Agree, Signal.goesOn, Signal.leave]
  exact ValAgree.refl _ _

/-- Single-run iteration visit and step functions for `visitIterate_tail`. This is data. -/
private structure IterFns where
  /-- the visit generator for each iteration -/
  vis : Nat → State → List Visit
  /-- the evaluation step function for each iteration -/
  step : Nat → State → Option Outcome

/-- Iteration counter, store, and step outcome for `visitIterate_tail`. This is data. -/
private structure IterPoint where
  /-- the remaining iteration count after the current step -/
  count : Nat
  /-- the current counter value -/
  counter : Nat
  /-- the store at the start of the current step -/
  st : State
  /-- the outcome of the current step -/
  stepOut : Outcome

/-- Evidence that an iteration step succeeded and continues the loop. This is proof-only
evidence. -/
private structure IterContOk (fns : IterFns) (pt : IterPoint) : Prop where
  /-- the current step evaluates to `pt.stepOut` -/
  stepEq : fns.step pt.counter pt.st = some pt.stepOut
  /-- `pt.stepOut.signal` continues the loop -/
  goesOn : pt.stepOut.signal.goesOn = true

/-- A `VisitsOk` witness for `visitIterate` restricts to the remaining iterations after one
continuing iteration. -/
private theorem visitIterate_tail {ctx : Ctx} {mode : Option (List Bool)} {fns : IterFns}
    {pt : IterPoint}
    (h : VisitsOk ctx mode (visitIterate fns.vis fns.step (pt.count + 1) pt.counter pt.st))
    (ok : IterContOk fns pt) :
    VisitsOk ctx mode (visitIterate fns.vis fns.step pt.count (pt.counter + 1) pt.stepOut.state) :=
  h.mono fun _ mv => by
    have hb := ok.stepEq
    have go := ok.goesOn
    cases ho : pt.stepOut with
    | mk sig st' =>
      rw [ho] at hb go
      cases sig <;> simp_all [Signal.goesOn, visitIterate]

/-- One loop iteration evaluates `body` with counter `i` pushed and pops the counter cell. -/
private abbrev loopBody (ctx : Ctx) (ty : Scalar) (body : Exp) (i : Nat) (s : State) :
    Option Outcome :=
  (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop

/-- Iterating a loop body whose visits have `VisitRun` witnesses preserves aggregate cell
lengths. -/
private theorem iterate_agg_len_eq {ctx : Ctx} {body : Exp} {ty : Scalar} :
    ∀ {count counter : Nat} {st : State} {r : Outcome},
      (∀
          v ∈
            visitIterate (fun i s => visits ctx body (s.push (.scalar ty i))) (loopBody ctx ty body)
              count counter st,
          VisitRun ctx v) →
        Exp.iterate (loopBody ctx ty body) count counter st = some r → AggLenKept st r.state
  | 0, _, _, _, _, ev => by
    cases ev
    exact .refl _
  | count + 1, counter, st, r, vis, ev => by
    obtain ⟨y, hy, rest⟩ := iterate_succ ev
    have one : AggLenKept st y.state := by
      obtain ⟨_, ev', rfl⟩ := Option.map_eq_some_iff.mp hy
      have typB :=
        vis ⟨body, st.push (.scalar ty counter)⟩
          (by
            simp only [visitIterate, List.mem_append]
            left
            cases body <;> exact .head _)
      exact (typed_agg_len_eq typB ev').of_pop
    rcases rest with ⟨g, it⟩ | ⟨_, rfl⟩
    · exact
        one.trans
          (iterate_agg_len_eq
            (fun v mv =>
              vis v
                (by
                  obtain ⟨sig, _⟩ := y
                  cases sig <;> simp [Signal.goesOn, visitIterate, hy, mv] at g ⊢))
            it)
    · exact one

/-- Configuration of two lock-step loop iterations for `iterate_lock`. This is data. -/
private structure IterLockSpec where
  /-- the two-run context -/
  lc : LockCtx
  /-- the lock environment holding cells and mode -/
  le : LockEnv
  /-- whether an iteration may exit under a secret program counter -/
  exit : Bool
  /-- the outcome used for confined trailing iterations -/
  confOut : Out
  /-- the visit generator for the first run -/
  vis₁ : Nat → State → List Visit
  /-- the visit generator for the second run -/
  vis₂ : Nat → State → List Visit
  /-- the iteration step function for the first run -/
  step₁ : Nat → State → Option Outcome
  /-- the iteration step function for the second run -/
  step₂ : Nat → State → Option Outcome

/-- Premises for `iterate_lock`. This is proof-only evidence. -/
private structure IterLockPremises (s : IterLockSpec) : Prop where
  /-- each paired iteration keeps stores related and agrees when `s.exit = false` -/
  step :
    ∀ i s₁ s₂ r₁ r₂,
      RelMode s.le.modeEnv s₁ s₂ →
        VisitsOk s.lc.ctx₁ s.le.mode (s.vis₁ i s₁) →
        VisitsOk s.lc.ctx₂ s.le.mode (s.vis₂ i s₂) →
        s.step₁ i s₁ = some r₁ →
        s.step₂ i s₂ = some r₂ →
        RelMode s.le.modeEnv r₁.state r₂.state ∧
          (s.exit = false → Agree s.le.scope (.leaf true) r₁.signal r₂.signal)
  /-- when `s.exit = true`, each step of the first run is confined -/
  conf₁ :
    s.exit = true →
      ∀ i st r, Holds s.le.cells st → s.step₁ i st = some r → Ran ⟨s.le.cells, true, s.confOut⟩ st r
  /-- when `s.exit = true`, each step of the second run is confined -/
  conf₂ :
    s.exit = true →
      ∀ i st r, Holds s.le.cells st → s.step₂ i st = some r → Ran ⟨s.le.cells, true, s.confOut⟩ st r
  /-- under fixed-length mode, iterated first steps preserve aggregate lengths -/
  agg₁ :
    s.le.mode.isSome = true →
      ∀ count counter st r,
        (∀ v ∈ visitIterate s.vis₁ s.step₁ count counter st, VisitRun s.lc.ctx₁ v) →
          Exp.iterate s.step₁ count counter st = some r → AggLenKept st r.state
  /-- under fixed-length mode, iterated second steps preserve aggregate lengths -/
  agg₂ :
    s.le.mode.isSome = true →
      ∀ count counter st r,
        (∀ v ∈ visitIterate s.vis₂ s.step₂ count counter st, VisitRun s.lc.ctx₂ v) →
          Exp.iterate s.step₂ count counter st = some r → AggLenKept st r.state

/-- Remaining iterations of a confined loop preserve `Holds` and `Keeps`. -/
private theorem iterate_lock_confined {cells : List Cell} {confOut : Out}
    {B : Nat → State → Option Outcome}
    (conf : ∀ i st r, Holds cells st → B i st = some r → Ran ⟨cells, true, confOut⟩ st r) :
    ∀ {count counter : Nat} {y r : Outcome},
      Holds cells y.state →
        Exp.iterate B count counter y.state = some r →
        Holds cells r.state ∧ Keeps cells y.state r.state :=
  fun {count counter y r} h ev =>
  let ran := iterate_ran (re := ⟨cells, true, confOut⟩) conf count counter y.state r h ev
  ⟨ran.holds, ran.keeps rfl⟩

/-- Iterations of two loop bodies that lock, from related stores, lock; an iteration that stops
only one loop leaves the other loop's remaining iterations confined. -/
private theorem iterate_lock {s : IterLockSpec} (pre : IterLockPremises s) :
    ∀ (count counter : Nat) (s₁ s₂ : State) (r₁ r₂ : Outcome),
      RelMode s.le.modeEnv s₁ s₂ →
        VisitsOk s.lc.ctx₁ s.le.mode (visitIterate s.vis₁ s.step₁ count counter s₁) →
        VisitsOk s.lc.ctx₂ s.le.mode (visitIterate s.vis₂ s.step₂ count counter s₂) →
        Exp.iterate s.step₁ count counter s₁ = some r₁ →
        Exp.iterate s.step₂ count counter s₂ = some r₂ →
        LockMode (s.le.withOut (.at false (.leaf false) s.exit)) r₁ r₂
  | 0, _, _, _, _, _, rel, _, _, ev₁, ev₂ => by
    cases ev₁
    cases ev₂
    exact
      ⟨rel, fun _ => by
        simp only [Out.at, Agree]
        exact ValAgree.refl _ _⟩
  | count + 1, counter, s₁, s₂, r₁, r₂, rel, vis₁, vis₂, ev₁, ev₂ => by
    obtain ⟨y₁, hy₁, e₁⟩ := iterate_succ ev₁
    obtain ⟨y₂, hy₂, e₂⟩ := iterate_succ ev₂
    obtain ⟨rel', ag⟩ :=
      pre.step counter s₁ s₂ y₁ y₂ rel (vis₁.mono fun _ mv => by simp [visitIterate, mv])
        (vis₂.mono fun _ mv => by simp [visitIterate, mv]) hy₁ hy₂
    rcases e₁ with ⟨g₁, it₁⟩ | ⟨g₁, rfl⟩ <;> rcases e₂ with ⟨g₂, it₂⟩ | ⟨g₂, rfl⟩
    · exact
        iterate_lock pre count (counter + 1) y₁.state y₂.state r₁ r₂ rel'
          (visitIterate_tail (fns := ⟨s.vis₁, s.step₁⟩) (pt := ⟨count, counter, s₁, y₁⟩) vis₁
            ⟨hy₁, g₁⟩)
          (visitIterate_tail (fns := ⟨s.vis₂, s.step₂⟩) (pt := ⟨count, counter, s₂, y₂⟩) vis₂
            ⟨hy₂, g₂⟩)
          it₁ it₂
    · cases xe : s.exit
      · have hgo := (ag xe).goesOn
        simp_all
      · have c₁ := iterate_lock_confined (pre.conf₁ xe) rel'.rel.holds₁ it₁
        have tv₁ :=
          visitIterate_tail (fns := ⟨s.vis₁, s.step₁⟩) (pt := ⟨count, counter, s₁, y₁⟩) vis₁
            ⟨hy₁, g₁⟩
        exact
          lock_keeps (le := s.le.withOut (.at false (.leaf false) true)) rel'
            ⟨c₁.2, Keeps.refl _ _, c₁.1, rel'.rel.holds₂, fun hm =>
              pre.agg₁ hm count (counter + 1) y₁.state r₁ (tv₁.run hm) it₁, fun _ => .refl _⟩
            (by simp [Out.at])
    · cases xe : s.exit
      · have hgo := (ag xe).goesOn
        simp_all
      · have c₂ := iterate_lock_confined (pre.conf₂ xe) rel'.rel.holds₂ it₂
        have tv₂ :=
          visitIterate_tail (fns := ⟨s.vis₂, s.step₂⟩) (pt := ⟨count, counter, s₂, y₂⟩) vis₂
            ⟨hy₂, g₂⟩
        exact
          lock_keeps (le := s.le.withOut (.at false (.leaf false) true)) rel'
            ⟨Keeps.refl _ _, c₂.2, rel'.rel.holds₁, c₂.1, fun _ => .refl _, fun hm =>
              pre.agg₂ hm count (counter + 1) y₂.state r₂ (tv₂.run hm) it₂⟩
            (by simp [Out.at])
    · cases xe : s.exit
      · exact
          ⟨rel', fun _ => by
            simpa [Out.at, xe, LabelTree.raise_false, Agree] using (ag xe).leave g₁⟩
      · exact ⟨rel', fun e => by simp [Out.at] at e⟩

/-- Runtime inputs for a checked loop. This is data. -/
private structure LoopLockCase where
  /-- the two-run context -/
  lc : LockCtx
  /-- the lock environment -/
  le : LockEnv
  /-- the loop header -/
  hd : LoopHead
  /-- the loop body -/
  body : Exp
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first outcome -/
  r₁ : Outcome
  /-- the second outcome -/
  r₂ : Outcome

/-- Runtime premises for `loop_public_lock` and `loop_secret_lock`. This is proof-only
evidence. -/
private structure LoopLockRunOk (c : LoopLockCase) : Prop where
  /-- the lock environment's scope matches `c.lc.scope` -/
  scopeEq : c.le.scope = c.lc.scope
  /-- the starting stores are related -/
  rel : RelMode c.le.modeEnv c.st₁ c.st₂
  /-- the first run's visits are well-typed -/
  vis₁ :
    VisitsOk c.lc.ctx₁ c.le.mode
      (visits c.lc.ctx₁ (.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body) c.st₁)
  /-- the second run's visits are well-typed -/
  vis₂ :
    VisitsOk c.lc.ctx₂ c.le.mode
      (visits c.lc.ctx₂ (.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body) c.st₂)
  /-- every call site in the loop body noninterferes -/
  calls : CallsOk c.lc.scope c.lc.env c.lc.width (Lower.callSites c.body)
  /-- the first run evaluates the loop to `c.r₁` -/
  ev₁ : (Exp.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body).eval c.lc.ctx₁ c.st₁ = some c.r₁
  /-- the second run evaluates the loop to `c.r₂` -/
  ev₂ : (Exp.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body).eval c.lc.ctx₂ c.st₂ = some c.r₂

/-- Premises for `loop_public_lock` combining a checked loop with public bounds. This is
proof-only evidence. -/
private structure LoopPublicOk (c : LoopLockCase) (lc' : LoopChecked) : Prop where
  /-- `checkMode_loop` holds for `c` -/
  checked : LoopCheckedOk (c.le.checkEnv false) c.hd c.body c.le.out lc'
  /-- both loop bounds are public -/
  pubBounds : (lc'.loTree.isSecret || lc'.hiTree.isSecret) = false

/-- Counter and two-run states for one loop iteration in `loop_public_step`. This is data. -/
private structure LoopStepState where
  /-- the iteration counter -/
  counter : Nat
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first iteration outcome -/
  r₁ : Outcome
  /-- the second iteration outcome -/
  r₂ : Outcome

/-- Premises for one iteration in `loop_public_step`. This is proof-only evidence. -/
private structure LoopStepOk (c : LoopLockCase) (s : LoopStepState) : Prop where
  /-- the loop body satisfies `LockOk` -/
  okBody : LockOk c.lc c.body
  /-- the runtime premises of the loop hold -/
  run : LoopLockRunOk c
  /-- the starting stores are related -/
  rel : RelMode c.le.modeEnv s.st₁ s.st₂
  /-- the first iteration's visits are well-typed -/
  vis₁ :
    VisitsOk c.lc.ctx₁ c.le.mode (visits c.lc.ctx₁ c.body (s.st₁.push (.scalar c.hd.ty s.counter)))
  /-- the second iteration's visits are well-typed -/
  vis₂ :
    VisitsOk c.lc.ctx₂ c.le.mode (visits c.lc.ctx₂ c.body (s.st₂.push (.scalar c.hd.ty s.counter)))
  /-- the first iteration evaluates to `s.r₁` -/
  eval₁ : loopBody c.lc.ctx₁ c.hd.ty c.body s.counter s.st₁ = some s.r₁
  /-- the second iteration evaluates to `s.r₂` -/
  eval₂ : loopBody c.lc.ctx₂ c.hd.ty c.body s.counter s.st₂ = some s.r₂

/-- One iteration of a loop with public bounds satisfies `LockMode`. -/
private theorem loop_public_step {c : LoopLockCase} {lc' : LoopChecked} {s : LoopStepState}
    (ok : LoopPublicOk c lc') (stepOk : LoopStepOk c s) :
    LockMode (c.le.withOut lc'.bodyOut) s.r₁ s.r₂ := by
  obtain ⟨r₁', ey₁, hr₁⟩ := Option.map_eq_some_iff.mp stepOk.eval₁
  obtain ⟨r₂', ey₂, hr₂⟩ := Option.map_eq_some_iff.mp stepOk.eval₂
  have hbody := ok.checked.bodyOk
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp ok.pubBounds
  simp only [CheckEnv.enter, Bool.false_or, hlo, hhi] at hbody
  rw [← hr₁, ← hr₂]
  exact
    (stepOk.okBody ((c.le.withOut lc'.bodyOut).push ⟨.leaf false, false⟩ false)
        (s.st₁.push (.scalar c.hd.ty s.counter)) (s.st₂.push (.scalar c.hd.ty s.counter)) r₁' r₂'
        stepOk.run.scopeEq hbody
        (RelMode.push_free (p :=
          ⟨.leaf false, false, .scalar c.hd.ty s.counter, .scalar c.hd.ty s.counter⟩) stepOk.rel
          ⟨rfl, rfl, ValAgree.refl _ _, fun _ _ es₁ _ h1 _ => by cases h1⟩)
        stepOk.vis₁.push stepOk.vis₂.push stepOk.run.calls ey₁ ey₂).pop

/-- Bounds and re-checked outcome for `loop_public_recheck_lock`. This is data. -/
private structure LoopRecheckSite where
  /-- the evaluated lower bound -/
  loVal : Nat
  /-- the evaluated upper bound -/
  hiVal : Nat
  /-- the outcome of re-checking the loop body under a secret program counter -/
  recheckOut : Out

/-- Premises for `loop_public_recheck_lock`. This is proof-only evidence. -/
private structure LoopRecheckOk (c : LoopLockCase) (lc' : LoopChecked) (r : LoopRecheckSite) :
    Prop where
  /-- every Core function in `c.lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled c.lc.scope.labels c.lc.env
  /-- the loop body satisfies `LockOk` -/
  okBody : LockOk c.lc c.body
  /-- the runtime premises of the loop hold -/
  run : LoopLockRunOk c
  /-- the loop checks with public bounds -/
  pubOk : LoopPublicOk c lc'
  /-- the loop body re-checks under a secret program counter to `r.recheckOut` -/
  rechecked : ((c.le.checkEnv false).enter true).check c.body = .ok r.recheckOut
  /-- the first run's loop-iteration visits are well-typed -/
  ivis₁ :
    VisitsOk c.lc.ctx₁ c.le.mode
      (visitIterate (fun i s => visits c.lc.ctx₁ c.body (s.push (.scalar c.hd.ty i)))
        (loopBody c.lc.ctx₁ c.hd.ty c.body) (r.hiVal - r.loVal) r.loVal c.st₁.tick)
  /-- the second run's loop-iteration visits are well-typed -/
  ivis₂ :
    VisitsOk c.lc.ctx₂ c.le.mode
      (visitIterate (fun i s => visits c.lc.ctx₂ c.body (s.push (.scalar c.hd.ty i)))
        (loopBody c.lc.ctx₂ c.hd.ty c.body) (r.hiVal - r.loVal) r.loVal c.st₂.tick)
  /-- the first run iterates to `c.r₁` -/
  ev₁ :
    Exp.iterate (loopBody c.lc.ctx₁ c.hd.ty c.body) (r.hiVal - r.loVal) r.loVal c.st₁.tick =
      some c.r₁
  /-- the second run iterates to `c.r₂` -/
  ev₂ :
    Exp.iterate (loopBody c.lc.ctx₂ c.hd.ty c.body) (r.hiVal - r.loVal) r.loVal c.st₂.tick =
      some c.r₂

/-- Re-checked body branch of `loop_public_lock`, where the loop body was re-checked under a
secret program counter. -/
private theorem loop_public_recheck_lock {c : LoopLockCase} {lc' : LoopChecked}
    {r : LoopRecheckSite} (ok : LoopRecheckOk c lc' r) :
    LockMode (c.le.withOut (.at false (.leaf false) r.recheckOut.exit)) c.r₁ c.r₂ := by
  have envOk' : EnvLabelled c.le.scope.labels c.lc.env := by
    rw [ok.run.scopeEq]
    exact ok.envOk
  have step :
    ∀ i s₁ s₂ r₁ r₂,
      RelMode c.le.modeEnv s₁ s₂ →
        VisitsOk c.lc.ctx₁ c.le.mode (visits c.lc.ctx₁ c.body (s₁.push (.scalar c.hd.ty i))) →
        VisitsOk c.lc.ctx₂ c.le.mode (visits c.lc.ctx₂ c.body (s₂.push (.scalar c.hd.ty i))) →
        loopBody c.lc.ctx₁ c.hd.ty c.body i s₁ = some r₁ →
        loopBody c.lc.ctx₂ c.hd.ty c.body i s₂ = some r₂ →
        LockMode (c.le.withOut lc'.bodyOut) r₁ r₂ :=
    fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ =>
    loop_public_step (s := ⟨i, s₁, s₂, r₁, r₂⟩) ok.pubOk ⟨ok.okBody, ok.run, rel, v₁, v₂, k₁, k₂⟩
  have conf :
    ∀ {o'' : Oracle} i s res,
      Holds c.le.cells s →
        loopBody ⟨c.lc.width, c.lc.env o'', o''⟩ c.hd.ty c.body i s = some res →
        Ran ⟨c.le.cells, true, r.recheckOut⟩ s res :=
    fun {o''} i s res h k => by
    obtain ⟨r', ey, rfl⟩ := Option.map_eq_some_iff.mp k
    have hpush : Holds (⟨.leaf true, false⟩ :: c.le.cells) (s.push (.scalar c.hd.ty i)) :=
      h.push (c := ⟨.leaf true, false⟩) ⟨fun _ => rfl, nofun⟩
    have ran :=
      runMode (env := c.lc.env) (s :=
        ⟨c.lc.width, o'', (c.le.checkEnv false).enter true, c.body, r.recheckOut,
          s.push (.scalar c.hd.ty i), r'⟩)
        envOk' ok.rechecked hpush ey
    exact ran.pop (re := ⟨c.le.cells, true, r.recheckOut⟩)
  refine
    iterate_lock (s :=
      ⟨c.lc, c.le, r.recheckOut.exit, r.recheckOut, fun i s =>
        visits c.lc.ctx₁ c.body (s.push (.scalar c.hd.ty i)), fun i s =>
        visits c.lc.ctx₂ c.body (s.push (.scalar c.hd.ty i)), loopBody c.lc.ctx₁ c.hd.ty c.body,
        loopBody c.lc.ctx₂ c.hd.ty c.body⟩)
      ⟨fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ => ⟨(step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).rel, fun e => ?_⟩,
        fun _ => conf, fun _ => conf, fun _ _ _ st res => iterate_agg_len_eq, fun _ _ _ st res =>
        iterate_agg_len_eq⟩
      (r.hiVal - r.loVal) r.loVal c.st₁.tick c.st₂.tick c.r₁ c.r₂ ok.run.rel.tick ok.ivis₁ ok.ivis₂
      ok.ev₁ ok.ev₂
  obtain ⟨_, h₁⟩ := (conf i s₁ r₁ rel.rel.holds₁ k₁).normal rfl e
  obtain ⟨_, h₂⟩ := (conf i s₂ r₂ rel.rel.holds₂ k₂).normal rfl e
  rw [h₁, h₂]
  exact ValAgree.of_allSecret rfl

/-- Public-bounds branch of `loop_lock`. -/
private theorem loop_public_lock {c : LoopLockCase} {lc' : LoopChecked}
    (envOk : EnvLabelled c.lc.scope.labels c.lc.env) (okBody : LockOk c.lc c.body)
    (run : LoopLockRunOk c) (ok : LoopPublicOk c lc') : LockMode c.le c.r₁ c.r₂ := by
  obtain ⟨hlo, hhi⟩ := Bool.or_eq_false_iff.mp ok.pubBounds
  have ev₁ := run.ev₁
  have ev₂ := run.ev₂
  simp only [Exp.eval] at ev₁ ev₂
  have scl :=
    run.rel.rel.atom_scalar (q := ⟨c.lc.width, c.hd.lo, lc'.loTree⟩) (ty := c.hd.ty)
      ⟨ok.checked.loOk, hlo⟩
  have sch :=
    run.rel.rel.atom_scalar (q := ⟨c.lc.width, c.hd.hi, lc'.hiTree⟩) (ty := c.hd.ty)
      ⟨ok.checked.hiOk, hhi⟩
  rw [scl, sch] at ev₁
  split at ev₂ <;> try cases ev₂
  rename_i l u hl hu
  simp only [hl, hu] at ev₁
  split at ev₂ <;> try cases ev₂
  rename_i fits
  simp only [fits, ite_true] at ev₁
  have ivis₁ :=
    run.vis₁.mono fun _ mv => by
      dsimp only [visits]
      rw [scl, hl, sch, hu]
      simp only [fits, ite_true]
      exact .tail _ mv
  have ivis₂ :=
    run.vis₂.mono fun _ mv => by
      dsimp only [visits]
      rw [hl, hu]
      simp only [fits, ite_true]
      exact .tail _ mv
  have step :
    ∀ i s₁ s₂ r₁ r₂,
      RelMode c.le.modeEnv s₁ s₂ →
        VisitsOk c.lc.ctx₁ c.le.mode (visits c.lc.ctx₁ c.body (s₁.push (.scalar c.hd.ty i))) →
        VisitsOk c.lc.ctx₂ c.le.mode (visits c.lc.ctx₂ c.body (s₂.push (.scalar c.hd.ty i))) →
        loopBody c.lc.ctx₁ c.hd.ty c.body i s₁ = some r₁ →
        loopBody c.lc.ctx₂ c.hd.ty c.body i s₂ = some r₂ →
        LockMode (c.le.withOut lc'.bodyOut) r₁ r₂ :=
    fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ =>
    loop_public_step (s := ⟨i, s₁, s₂, r₁, r₂⟩) ok ⟨okBody, run, rel, v₁, v₂, k₁, k₂⟩
  rcases ok.checked.exitBranch with ⟨hout, quiet⟩ | ⟨-, o', ho', hout⟩
  · rw [c.le.eq_withOut hout]
    exact
      iterate_lock (s :=
        ⟨c.lc, c.le, lc'.bodyOut.exit, lc'.bodyOut, fun i s =>
          visits c.lc.ctx₁ c.body (s.push (.scalar c.hd.ty i)), fun i s =>
          visits c.lc.ctx₂ c.body (s.push (.scalar c.hd.ty i)), loopBody c.lc.ctx₁ c.hd.ty c.body,
          loopBody c.lc.ctx₂ c.hd.ty c.body⟩)
        ⟨fun i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂ =>
          ⟨(step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).rel, fun e =>
            ((step i s₁ s₂ r₁ r₂ rel v₁ v₂ k₁ k₂).agree e).mono fun _ _ _ =>
              ValAgree.of_allSecret rfl⟩,
          fun e => by simp [quiet (by simp [hlo, hhi])] at e, fun e => by
          simp [quiet (by simp [hlo, hhi])] at e, fun _ _ _ st r => iterate_agg_len_eq,
          fun _ _ _ st r => iterate_agg_len_eq⟩
        (u - l) l c.st₁.tick c.st₂.tick c.r₁ c.r₂ run.rel.tick ivis₁ ivis₂ ev₁ ev₂
  · rw [c.le.eq_withOut hout]
    exact
      loop_public_recheck_lock (r := ⟨l, u, o'⟩)
        ⟨envOk, okBody, run, ok, ho', ivis₁, ivis₂, ev₁, ev₂⟩

/-- Secret-bounds branch of `loop_lock`. -/
private theorem loop_secret_lock {c : LoopLockCase} {lc' : LoopChecked}
    (envOk : EnvLabelled c.lc.scope.labels c.lc.env) (run : LoopLockRunOk c)
    (chk : LoopCheckedOk (c.le.checkEnv false) c.hd c.body c.le.out lc')
    (inner : (lc'.loTree.isSecret || lc'.hiTree.isSecret) = true) : LockMode c.le c.r₁ c.r₂ := by
  have ho' : ((c.le.checkEnv false).enter true).check c.body = .ok lc'.bodyOut := by
    have hb := chk.bodyOk
    simp only [CheckEnv.enter, Bool.false_or, inner] at hb
    exact hb
  rcases chk.exitBranch with ⟨hout, -⟩ | ⟨off, -⟩
  · rw [c.le.eq_withOut hout]
    have hraised :
      (c.le.checkEnv true).check (.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body) =
        .ok (.at true (.leaf false) lc'.bodyOut.exit) := by
      have hll := chk.loOk
      have hlh := chk.hiOk
      cases hmode : c.le.mode <;>
        simp only [CheckEnv.check, hmode, checkMode, check, checkLens, checkLoopWith, pushMode, hll,
          hlh, Bool.true_or, unbind, bind, Except.bind, pure, Except.pure, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ite_false] at ho' ⊢ <;>
        simp [ho']
    exact
      lock_raised (le := c.le.withOut _) (s :=
        ⟨.loop c.hd.ty c.hd.lo c.hd.hi c.hd.limit c.body, _, c.st₁, c.st₂, c.r₁, c.r₂⟩) envOk
        run.rel
        ⟨run.scopeEq, hraised, rfl, run.vis₁, run.vis₂, run.ev₁, run.ev₂, fun _ v₁ v₂ h₁ h₂ => by
          have hv₁ : v₁ = .unit :=
            loop_unit (s := ⟨c.lc.ctx₁, c.hd, c.body, c.st₁, c.r₁, v₁⟩) run.ev₁ h₁
          have hv₂ : v₂ = .unit :=
            loop_unit (s := ⟨c.lc.ctx₂, c.hd, c.body, c.st₂, c.r₂, v₂⟩) run.ev₂ h₂
          rw [hv₁, hv₂]
          exact ValAgree.refl _ _⟩
  · simp [inner] at off

/-- Loop expressions `.loop ty lo hi limit body` lock. -/
private theorem loop_lock {lc : LockCtx} (envOk : EnvLabelled lc.scope.labels lc.env)
    {hd : LoopHead} {body : Exp} (okBody : LockOk lc body) :
    LockOk lc (.loop hd.ty hd.lo hd.hi hd.limit body) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  obtain ⟨lc', chk⟩ := checkMode_loop (hd := hd) h
  have run : LoopLockRunOk ⟨lc, le, hd, body, st₁, st₂, r₁, r₂⟩ :=
    ⟨hsc, rel, vis₁, vis₂, calls, ev₁, ev₂⟩
  cases inner : (lc'.loTree.isSecret || lc'.hiTree.isSecret)
  · exact loop_public_lock envOk okBody run ⟨chk, inner⟩
  · exact loop_secret_lock envOk run chk inner

/-! ## Calls -/

/-- The labels of a call of `callee` with summary `own`, parameter types `tys`, and instantiation
`inst`, packaging parameter labels, final labels, result label, and slice flags. -/
@[expose]
public def callLabels (callee : Callee) (own : FnLabels) (tys : List Ty) (inst : Nat → Bool) :
    CallLabels :=
  ⟨own.paramTreesList.map (·.at inst), finalLabels callee own tys inst, own.resTree.at inst,
    own.slices⟩

/-- Every extern call noninterferes for the labels the check gives it, when the extern's labels
name no label variable, give each parameter a label and say which parameters are slices. Each
final value has the label of its parameter joined with the result's. This is a `Prop`. -/
@[expose]
public def ExternsNoninterfere (width : Width) (labels : Callee → Option FnLabels) : Prop :=
  ∀ (name : ExternName) (sig : Sig) (own : FnLabels) (inst : Nat → Bool),
    labels (calleeOf name) = some own →
      (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
          (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
          (own.resTree == .leaf own.result)) =
        true →
      own.paramTreesList.length = sig.params.length →
      slicesFit own.slices sig.params = true →
      Noninterferes labels sig.params (callLabels (calleeOf name) own sig.params inst)
        (fun o => (⟨width, fun _ _ _ => none, o⟩ : Ctx).callExtern name sig) width

/-- Scope, function environment, and word width for callee-level call lemmas. This is data. -/
private structure CalleeCtx where
  /-- the function scope of labels and result tree -/
  scope : Scope
  /-- the oracle-indexed function environment -/
  env : Oracle → Env
  /-- the target word width -/
  width : Width

/-- Callee identity, signature, label summary, and instantiation for `callee_noninterferes`. This
is data. -/
private structure CalleeSpec where
  /-- the callee being invoked -/
  callee : Callee
  /-- the callee's registered label summary -/
  own : FnLabels
  /-- the call site's Core signature -/
  sig : Sig
  /-- the label-variable instantiation -/
  inst : Nat → Bool

/-- Premises establishing `Noninterferes` for a checked function or extern call target. This is
proof-only evidence. -/
private structure CalleeNoninterfereOk (cc : CalleeCtx) (cs : CalleeSpec) : Prop where
  /-- the callee's labels are registered in `cc.scope.labels` -/
  found : cc.scope.labels cs.callee = some cs.own
  /-- if `cs.callee` is a Core function, its call site satisfies `Noninterferes` -/
  fnOk :
    ∀ sym,
      cs.callee = .fn sym →
        Noninterferes cc.scope.labels cs.sig.params (cs.own.at cs.inst) (fun o => cc.env o sym)
          cc.width
  /-- if `cs.callee` is an extern, its labels are fixed flat leaves -/
  fixed :
    (∀ sym, cs.callee = .fn sym → False) →
      (cs.own.paramTreesList.all (·.fixed) && cs.own.resTree.fixed &&
          (cs.own.paramTreesList == cs.own.params.map SigLabelTree.leaf) &&
          (cs.own.resTree == .leaf cs.own.result)) =
        true
  /-- the parameter label count matches `cs.sig.params.length` -/
  len : cs.own.paramTreesList.length = cs.sig.params.length
  /-- slice flags match `cs.sig.params` -/
  slices : slicesFit cs.own.slices cs.sig.params = true

/-- A callee the check accepts noninterferes for the labels of the call, using the call-site
hypothesis for a function and `ExternsNoninterfere` for an extern. -/
private theorem callee_noninterferes {cc : CalleeCtx} {cs : CalleeSpec}
    (ext : ExternsNoninterfere cc.width cc.scope.labels) (ok : CalleeNoninterfereOk cc cs) :
    Noninterferes cc.scope.labels cs.sig.params (callLabels cs.callee cs.own cs.sig.params cs.inst)
      (fun o => (⟨cc.width, cc.env o, o⟩ : Ctx).call cs.callee cs.sig) cc.width := by
  cases hcal : cs.callee with
  | fn sym => exact ok.fnOk sym hcal
  | externC sym =>
    have hfound := ok.found
    have hfixed :=
      ok.fixed
        (by
          rw [hcal]
          exact nofun)
    rw [hcal] at hfound
    exact ext (.cfn sym) cs.sig cs.own cs.inst hfound hfixed ok.len ok.slices
  | syscall n =>
    have hfound := ok.found
    have hfixed :=
      ok.fixed
        (by
          rw [hcal]
          exact nofun)
    rw [hcal] at hfound
    exact ext (.syscall n) cs.sig cs.own cs.inst hfound hfixed ok.len ok.slices

/-- Runtime invocation data for `call_free`. This is data. -/
private structure CallFreeSite where
  /-- the oracle used during the call -/
  oracle : Oracle
  /-- the callee being invoked -/
  callee : Callee
  /-- the call signature -/
  sig : Sig
  /-- the passed argument values -/
  passed : List Val
  /-- the starting world -/
  world : World
  /-- the call result -/
  res : CallResult

/-- What a callee gives back holds no reference. -/
private theorem call_free {cc : CalleeCtx} {s : CallFreeSite}
    (envOk : EnvLabelled cc.scope.labels cc.env) (free : ∀ v ∈ s.passed, refFree v = true)
    (hc :
      (⟨cc.width, cc.env s.oracle, s.oracle⟩ : Ctx).call s.callee s.sig s.passed s.world =
        some s.res) :
    ∀ f ∈ s.res.finals, refFree f = true := by
  cases hcal : s.callee with
  | fn sym =>
    rw [hcal] at hc
    exact (envOk.refFree sym s.oracle s.passed s.world s.res free hc).2
  | externC _
  | syscall _ =>
    rw [hcal] at hc
    exact (callExtern_refFree (by simpa only [Ctx.call] using hc)).2

/-- Agreement on lists implies agreement on their head elements. -/
public theorem PublicAgree.head {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) : ValAgree l v₁ v₂ :=
  h.2 0 l rfl v₁ v₂ rfl rfl

/-- Agreement on lists implies agreement on their tail elements. -/
public theorem PublicAgree.tail {l : LabelTree} {ls : List LabelTree} {v₁ v₂ : Val}
    {vs₁ vs₂ : List Val} (h : PublicAgree (l :: ls) (v₁ :: vs₁) (v₂ :: vs₂)) :
    PublicAgree ls vs₁ vs₂ :=
  ⟨by simpa using h.1, fun k t ht v₁ v₂ h₁ h₂ =>
    h.2 (k + 1) t (by simpa using ht) v₁ v₂ (by simpa using h₁) (by simpa using h₂)⟩

/-- Passing arguments succeeds with lists matching `tys.length` and pointwise `State.passArg`. -/
private theorem passArgs_at {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed →
        vals.length = tys.length ∧
          passed.length = tys.length ∧
          ∀ (i : Nat) (ty : Ty) (v : Val),
            tys[i]? = some ty → vals[i]? = some v → passed[i]? = st.passArg ty v
  | [], [], _, h => by
    simp [State.passArgs] at h
    subst h
    simp
  | _ :: _, _ :: _, _, h => by
    simp only [State.passArgs] at h
    split at h <;> cases h
    rename_i _ _ hh hl
    obtain ⟨l₁, l₂, rest⟩ := passArgs_at hl
    refine ⟨by simp [l₁], by simp [l₂], fun i t u ht hu => ?_⟩
    cases i with
    | zero =>
      simp at ht hu
      subst ht hu
      simp [hh]
    | succ i => simpa using rest i t u (by simpa using ht) (by simpa using hu)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

/-- `argLabels` returns one label tree per parameter type. -/
private theorem argLabels_length {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by
    simp only [argLabels] at h
    cases h
    rfl
  | _ :: _, _ :: _, _, h => by
    simp only [argLabels] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, hrest, h⟩ := bind_eq_ok h
    cases h
    simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- Pointwise lookup in a `flowsAll` check yields `LabelTree.le` at index `k`. -/
private theorem flowsAll_getElem :
    ∀ {ls ps : List LabelTree} {k : Nat} {p : LabelTree},
      flowsAll ls ps = true → ps[k]? = some p → ∃ l, ls[k]? = some l ∧ LabelTree.le l p = true
  | [], [], _, _, _, hp => by simp at hp
  | l :: _, p :: _, k, _, h, hp => by
    simp only [flowsAll, Bool.and_eq_true] at h
    cases k with
    | zero =>
      simp at hp
      subst hp
      exact ⟨l, rfl, h.1⟩
    | succ _ => simpa using flowsAll_getElem h.2 (by simpa using hp)
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [flowsAll] at h

/-- `flowsAll ls ps = true` implies `ls.length = ps.length`. -/
private theorem flowsAll_length :
    ∀ {ls ps : List LabelTree}, flowsAll ls ps = true → ls.length = ps.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [flowsAll, Bool.and_eq_true] at h
    simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

/-- Query describing a single by-reference argument atom for `Rel.arg_eq_of_not_allSecret`. This
is data. -/
private structure ByRefArgQuery where
  /-- the target word width -/
  width : Width
  /-- the parameter type -/
  ty : Ty
  /-- the argument atom -/
  atom : Atom
  /-- the checked argument label tree -/
  label : LabelTree

/-- Premises for `Rel.arg_eq_of_not_allSecret`. This is proof-only evidence. -/
private structure ByRefArgOk (cells : List Cell) (q : ByRefArgQuery) : Prop where
  /-- `argLabel` accepts `q.atom` at `q.ty` with `q.label` -/
  checked : argLabel cells q.ty q.atom = .ok q.label
  /-- `q.ty` is passed by reference -/
  byRef : q.ty.isByRef = true
  /-- `q.label` is not all-secret -/
  notAllSecret : q.label.allSecret = false

/-- Two related runs give a by-reference argument whose label is not all-secret the same value. -/
private theorem Rel.arg_eq_of_not_allSecret {env : RelEnv} {st₁ st₂ : State} {q : ByRefArgQuery}
    (rel : Rel env st₁ st₂) (ok : ByRefArgOk env.cells q) :
    q.atom.eval q.width st₁.cells = q.atom.eval q.width st₂.cells := by
  have h := ok.checked
  have byRef := ok.byRef
  have nas := ok.notAllSecret
  cases ha : q.atom with
  | var idx =>
    rw [ha] at h
    obtain ⟨c, av⟩ := argLabel_var byRef h
    rw [← av.labelEq] at nas
    exact (rel.same idx c av.cell).1 av.isRef nas
  | _ =>
    rw [ha] at h
    simp [argLabel, byRef, refuse] at h

/-- Two-run argument list data for `Rel.args_same`. This is data. -/
private structure CallArgsPair where
  /-- the target word width -/
  width : Width
  /-- the first store -/
  st₁ : State
  /-- the second store -/
  st₂ : State
  /-- the parameter types -/
  tys : List Ty
  /-- the argument atoms -/
  args : List Atom
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the checked argument label trees -/
  labels : List LabelTree

/-- Premises for `Rel.args_same`. This is proof-only evidence. -/
private structure CallArgsPairOk (cells : List Cell) (d : CallArgsPair) : Prop where
  /-- `d.args` evaluate to `d.vals₁` in `d.st₁` -/
  vals₁Eq : d.args.mapM (Atom.eval d.width d.st₁.cells) = some d.vals₁
  /-- `d.args` evaluate to `d.vals₂` in `d.st₂` -/
  vals₂Eq : d.args.mapM (Atom.eval d.width d.st₂.cells) = some d.vals₂
  /-- `argLabels` checks `d.args` to `d.labels` -/
  labelsOk : argLabels cells d.tys d.args = .ok d.labels

/-- Evidence that two by-reference argument values point to non-reference cells of label `l`.
This is proof-only evidence. -/
private structure RefPairLies (cells : List Cell) (v₁ v₂ : Val) (l : LabelTree) (p₁ p₂ : Path) :
    Prop where
  /-- `v₁` targets `p₁` -/
  target₁ : v₁.target = some p₁
  /-- `v₂` targets `p₂` -/
  target₂ : v₂.target = some p₂
  /-- `p₁` lies in a non-reference cell of label `l` -/
  lies₁ : LiesIn cells p₁ l
  /-- `p₂` lies in a non-reference cell of label `l` -/
  lies₂ : LiesIn cells p₂ l

/-- Evidence relating the `i`-th argument in two related runs of a call. This is proof-only
evidence. -/
private structure ArgsSameOk (cells : List Cell) (d : CallArgsPair) (i : Nat) (ty : Ty)
    (v₁ v₂ : Val) (res : CallArgAt) : Prop where
  /-- argument `i` in `d.args` is `res.atom` -/
  argEq : d.args[i]? = some res.atom
  /-- `res.atom` evaluates to `v₁` in `d.st₁` -/
  eval₁ : res.atom.eval d.width d.st₁.cells = some v₁
  /-- `res.atom` evaluates to `v₂` in `d.st₂` -/
  eval₂ : res.atom.eval d.width d.st₂.cells = some v₂
  /-- label `i` in `d.labels` is `res.label` -/
  labelEq : d.labels[i]? = some res.label
  /-- `argLabel` accepts `res.atom` at `ty` with `res.label` -/
  argLabelOk : argLabel cells ty res.atom = .ok res.label
  /-- by-reference arguments point into cells of label `res.label` in both stores -/
  byRef : ty.isByRef = true → ∃ p₁ p₂, RefPairLies cells v₁ v₂ res.label p₁ p₂
  /-- non-all-secret by-reference arguments are identical across the two runs -/
  sameRef : ty.isByRef = true → res.label.allSecret = false → v₁ = v₂
  /-- by-value arguments agree at `res.label` -/
  sameVal : ty.isByRef = false → ValAgree res.label v₁ v₂

/-- Position, type, and evaluated argument pair selected for `Rel.args_same`. This is data. -/
private structure CallArgIndex where
  /-- the parameter position -/
  index : Nat
  /-- the parameter type -/
  ty : Ty
  /-- the first run's argument value -/
  val₁ : Val
  /-- the second run's argument value -/
  val₂ : Val

/-- Evidence that `idx` selects a valid position in `d`. This is proof-only evidence. -/
private structure CallArgIndexOk (d : CallArgsPair) (idx : CallArgIndex) : Prop where
  /-- parameter `idx.index` has type `idx.ty` -/
  tyEq : d.tys[idx.index]? = some idx.ty
  /-- first argument `idx.index` has value `idx.val₁` -/
  val₁Eq : d.vals₁[idx.index]? = some idx.val₁
  /-- second argument `idx.index` has value `idx.val₂` -/
  val₂Eq : d.vals₂[idx.index]? = some idx.val₂

/-- Two related stores evaluate the `idx.index`-th call argument to related values. -/
private theorem Rel.args_same {env : RelEnv} {d : CallArgsPair} {idx : CallArgIndex}
    (rel : Rel env d.st₁ d.st₂) (ok : CallArgsPairOk env.cells d) (atIdx : CallArgIndexOk d idx) :
    ∃ res : CallArgAt, ArgsSameOk env.cells d idx.index idx.ty idx.val₁ idx.val₂ res := by
  obtain ⟨res₁, ok₁⟩ :=
    rel.holds₁.args (d := ⟨env.cells, d.st₁, d.width, d.tys, d.args, d.vals₁, d.labels⟩) ok.vals₁Eq
      ok.labelsOk idx.index idx.ty idx.val₁ atIdx.tyEq atIdx.val₁Eq
  obtain ⟨res₂, ok₂⟩ :=
    rel.holds₂.args (d := ⟨env.cells, d.st₂, d.width, d.tys, d.args, d.vals₂, d.labels⟩) ok.vals₂Eq
      ok.labelsOk idx.index idx.ty idx.val₂ atIdx.tyEq atIdx.val₂Eq
  have haEq : res₁.atom = res₂.atom := Option.some.inj (ok₁.argEq.symm.trans ok₂.argEq)
  have hlEq : res₁.label = res₂.label := Option.some.inj (ok₁.labelEq.symm.trans ok₂.labelEq)
  have he₂ : res₁.atom.eval d.width d.st₂.cells = some idx.val₂ := by
    rw [haEq]
    exact ok₂.evalEq
  refine
    ⟨res₁,
      ⟨ok₁.argEq, ok₁.evalEq, he₂, ok₁.labelEq, ok₁.argLabelOk, fun hr => ?_, fun hr nas => ?_,
        fun nref => ?_⟩⟩
  · obtain ⟨p₁, t₁, lies₁⟩ := ok₁.byRef hr
    obtain ⟨p₂, t₂, lies₂⟩ := ok₂.byRef hr
    rw [← hlEq] at lies₂
    exact ⟨p₁, p₂, ⟨t₁, t₂, lies₁, lies₂⟩⟩
  · have heq :=
      rel.arg_eq_of_not_allSecret (q := ⟨d.width, idx.ty, res₁.atom, res₁.label⟩)
        ⟨ok₁.argLabelOk, hr, nas⟩
    have he₁ := ok₁.evalEq
    rw [heq, he₂, Option.some.injEq] at he₁
    exact he₁.symm
  · have hal := ok₁.argLabelOk
    simp only [argLabel, nref, Bool.false_eq_true, ite_false] at hal
    exact rel.atom_agree (q := ⟨d.width, res₁.atom, res₁.label⟩) ⟨hal, ok₁.evalEq, he₂⟩

/-- Components of a slice value `.slice array start len`. This is data. -/
private structure SliceVal where
  /-- the backing array path -/
  array : Path
  /-- the starting element index -/
  start : Nat
  /-- the slice length -/
  len : Nat

/-- Query describing an argument position checked by `argLabel_slice_leaf`. This is data. -/
private structure SliceArgLabelQuery where
  /-- the active cell labels -/
  cells : List Cell
  /-- the evaluated argument values -/
  vals : List Val
  /-- the parameter position -/
  index : Nat
  /-- the parameter type -/
  ty : Ty
  /-- the argument atom -/
  atom : Atom
  /-- the checked argument label tree -/
  label : LabelTree

/-- Evidence that parameter `q.index` of `call` is by-reference with a slice runtime value and
checked argument label `q.label`. This is proof-only evidence. -/
private structure SliceArgLabelOk (call : TypeSound.CallSite) (q : SliceArgLabelQuery) : Prop where
  /-- parameter `q.index` has type `q.ty` -/
  paramEq : call.sig.params[q.index]? = some q.ty
  /-- argument `q.index` evaluated to a slice value -/
  valSlice : ∃ sv : SliceVal, q.vals[q.index]? = some (.slice sv.array sv.start sv.len)
  /-- `q.ty` is passed by reference -/
  byRef : q.ty.isByRef = true
  /-- `argLabel` accepts `q.atom` at `q.ty` with label `q.label` -/
  argLabelOk : argLabel q.cells q.ty q.atom = .ok q.label

/-- An argument whose evaluated value is a slice must have a `.leaf` label tree when checked by
`argLabel` and typed at the call site. -/
private theorem argLabel_slice_leaf {ctx : Ctx} {call : TypeSound.CallSite} {q : SliceArgLabelQuery}
    (typed : Typed ctx call.visit)
    (hv : call.args.mapM (Atom.eval ctx.width call.st.cells) = some q.vals)
    (ok : SliceArgLabelOk call q) : ∃ b, q.label = .leaf b := by
  have hal := ok.argLabelOk
  have byRef := ok.byRef
  cases ha : q.atom with
  | var idx =>
    rw [ha] at hal
    simp only [argLabel, byRef, ite_true] at hal
    obtain ⟨l₀, _, hal'⟩ := bind_eq_ok hal
    cases hty : q.ty with
    | slice _ _ =>
      rw [hty] at hal'
      cases l₀ with
      | leaf b => exact ⟨b, (Except.ok.inj hal').symm⟩
      | node _ _ =>
        simp only [refuse] at hal'
        cases hal'
    | ref ex target =>
      obtain ⟨sv, hval⟩ := ok.valSlice
      have hparam := ok.paramEq
      rw [hty] at hparam
      have conflict : TypeSound.SliceRefConflict call.sig q.vals :=
        ⟨q.index, ex, target, sv.array, sv.start, sv.len, hparam, hval⟩
      exact False.elim (typed.call_not_ref_of_slice hv conflict)
    | _ =>
      rw [hty] at byRef
      simp [Ty.isByRef] at byRef
  | _ =>
    rw [ha] at hal
    simp only [argLabel, byRef, ite_true, refuse] at hal
    cases hal

/-- Query describing a single by-reference argument passed in `Rel.passArg_agree`. This is
data. -/
private structure PassArgQuery where
  /-- the parameter type -/
  ty : Ty
  /-- the reference or slice argument value -/
  val : Val
  /-- the target path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree

/-- Premises for `Rel.passArg_agree`. This is proof-only evidence. -/
private structure PassArgAgreeOk (cells : List Cell) (q : PassArgQuery) : Prop where
  /-- `q.ty` is passed by reference -/
  byRef : q.ty.isByRef = true
  /-- `q.val` targets `q.path` -/
  points : q.val.target = some q.path
  /-- `q.path` lies in a non-reference cell of label `q.tree` -/
  lies : LiesIn cells q.path q.tree
  /-- if `q.val` is a slice, `q.tree` is a leaf label -/
  sliceLeaf : ∀ a s n, q.val = .slice a s n → ∃ b, q.tree = .leaf b

/-- Two related runs pass values that agree at `q.tree` for a reference or slice into a cell of
label `q.tree` with a leaf label on slices. -/
private theorem Rel.passArg_agree {env : RelEnv} {st₁ st₂ : State} {q : PassArgQuery}
    (rel : Rel env st₁ st₂) (ok : PassArgAgreeOk env.cells q) :
    ∀ w₁ w₂,
      st₁.passArg q.ty q.val = some w₁ →
        st₂.passArg q.ty q.val = some w₂ → ValAgree q.tree w₁ w₂ := by
  intro w₁ w₂ p₁ p₂
  have byRef := ok.byRef
  have points := ok.points
  cases hv : q.val with
  | ref p =>
    rw [hv] at points p₁ p₂
    simp only [Val.target, Option.some.injEq] at points
    have hlies := ok.lies
    rw [← points] at hlies
    simp only [State.passArg, byRef] at p₁ p₂
    exact rel.get_agree (pt := ⟨p, q.tree⟩) ⟨hlies, p₁, p₂⟩
  | slice a s n =>
    rw [hv] at points p₁ p₂
    simp only [Val.target, Option.some.injEq] at points
    obtain ⟨b, hb⟩ := ok.sliceLeaf a s n hv
    rw [hb]
    cases b with
    | true => exact ValAgree.of_allSecret rfl
    | false =>
      simp only [State.passArg, byRef] at p₁ p₂
      rcases hg₁ : st₁.get a with _ | v₁ <;> rw [hg₁] at p₁ <;> try cases p₁
      cases v₁ <;> simp at p₁
      rcases hg₂ : st₂.get a with _ | v₂ <;> rw [hg₂] at p₂ <;> try cases p₂
      cases v₂ <;> simp at p₂
      have hlies : LiesIn env.cells a (.leaf false) := by
        have hl := ok.lies
        rw [← points, hb] at hl
        exact hl
      have heq := rel.get_same (pt := ⟨a, .leaf false⟩) hlies rfl
      rw [hg₁, hg₂, Option.some.injEq, Val.agg.injEq] at heq
      subst heq
      cases p₁
      cases p₂
      exact ValAgree.refl _ _
  | _ =>
    rw [hv] at points
    simp [Val.target] at points

/-- Call data for proving `PublicAgree` on passed arguments across two related runs. This is
data. -/
public structure PassedAgreeSite where
  /-- the target word width -/
  width : Width
  /-- the callee -/
  callee : Callee
  /-- the call signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the first run's passed values -/
  passed₁ : List Val
  /-- the second run's passed values -/
  passed₂ : List Val
  /-- the checked argument label trees -/
  argTrees : List LabelTree
  /-- the callee's parameter label trees -/
  paramTrees : List LabelTree

/-- Premises for `Rel.passed_agree`. This is proof-only evidence. -/
public structure PassedAgreeOk (cells : List Cell) (st₁ st₂ : State) (ctx₂ : Ctx)
    (s : PassedAgreeSite) : Prop where
  /-- the second call visit is well-typed -/
  typed₂ : Typed ctx₂ ⟨.call s.callee s.sig s.args, st₂⟩
  /-- `ctx₂`'s width equals `s.width` -/
  widthEq : ctx₂.width = s.width
  /-- `argLabels` checks `s.args` to `s.argTrees` -/
  argsOk : argLabels cells s.sig.params s.args = .ok s.argTrees
  /-- `s.argTrees` flow into `s.paramTrees` -/
  flows : flowsAll s.argTrees s.paramTrees = true
  /-- `s.args` evaluate to `s.vals₁` in `st₁` -/
  vals₁Eq : s.args.mapM (Atom.eval s.width st₁.cells) = some s.vals₁
  /-- `s.args` evaluate to `s.vals₂` in `st₂` -/
  vals₂Eq : s.args.mapM (Atom.eval s.width st₂.cells) = some s.vals₂
  /-- passing `s.vals₁` in `st₁` yields `s.passed₁` -/
  pass₁Eq : st₁.passArgs s.sig.params s.vals₁ = some s.passed₁
  /-- passing `s.vals₂` in `st₂` yields `s.passed₂` -/
  pass₂Eq : st₂.passArgs s.sig.params s.vals₂ = some s.passed₂

/-- Two related runs pass values that agree at each parameter's label tree, since each argument's
label tree flows to its parameter's. -/
public theorem Rel.passed_agree {env : RelEnv} {st₁ st₂ : State} {ctx₂ : Ctx} {s : PassedAgreeSite}
    (rel : Rel env st₁ st₂) (ok : PassedAgreeOk env.cells st₁ st₂ ctx₂ s) :
    PublicAgree s.paramTrees s.passed₁ s.passed₂ := by
  obtain ⟨len₁, plen₁, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨len₂, plen₂, at₂⟩ := passArgs_at ok.pass₂Eq
  refine ⟨by rw [plen₁, plen₂], fun k t hk w₁ w₂ hw₁ hw₂ => ?_⟩
  obtain ⟨l, hl, fl⟩ := flowsAll_getElem ok.flows hk
  have lt : k < s.sig.params.length := by
    rw [← argLabels_length ok.argsOk]
    exact (List.getElem?_eq_some_iff.mp hl).1
  have hty := List.getElem?_eq_getElem lt
  have h₁ := List.getElem?_eq_getElem (show k < s.vals₁.length by omega)
  have h₂ := List.getElem?_eq_getElem (show k < s.vals₂.length by omega)
  obtain ⟨res, asOk⟩ :=
    rel.args_same (d := ⟨s.width, st₁, st₂, s.sig.params, s.args, s.vals₁, s.vals₂, s.argTrees⟩)
      (idx := ⟨k, s.sig.params[k], s.vals₁[k], s.vals₂[k]⟩) ⟨ok.vals₁Eq, ok.vals₂Eq, ok.argsOk⟩
      ⟨hty, h₁, h₂⟩
  have hlEq : res.label = l := Option.some.inj (asOk.labelEq.symm.trans hl)
  rw [at₁ k _ _ hty h₁] at hw₁
  rw [at₂ k _ _ hty h₂] at hw₂
  cases nas : t.allSecret
  · cases hb : s.sig.params[k].isByRef
    · simp only [State.passArg, hb] at hw₁ hw₂
      cases hw₁
      cases hw₂
      rw [← hlEq] at fl
      exact ValAgree.mono fl (asOk.sameVal hb)
    · have nasL : res.label.allSecret = false := by
        cases h : res.label.allSecret
        · rfl
        · exfalso
          rw [hlEq] at h
          have := LabelTree.allSecret_of_le h fl
          rw [this] at nas
          cases nas
      obtain ⟨p₁, p₂, rp⟩ := asOk.byRef hb
      have hsame := asOk.sameRef hb nasL
      have t₁ := rp.target₁
      dsimp only at hsame t₁
      rw [hsame] at t₁ hw₁
      have vals₂Ctx : s.args.mapM (Atom.eval ctx₂.width st₂.cells) = some s.vals₂ := by
        rw [ok.widthEq]
        exact ok.vals₂Eq
      rw [← hlEq] at fl
      exact
        ValAgree.mono fl
          (rel.passArg_agree (q := ⟨s.sig.params[k], s.vals₂[k], p₁, res.label⟩)
            ⟨hb, t₁, rp.lies₁, fun a' s' n' hs =>
              argLabel_slice_leaf (call := ⟨s.callee, s.sig, s.args, st₂⟩) (q :=
                ⟨env.cells, s.vals₂, k, s.sig.params[k], res.atom, res.label⟩) ok.typed₂ vals₂Ctx
                ⟨hty,
                  ⟨⟨a', s', n'⟩, by
                    rw [← hs]
                    exact h₂⟩,
                  hb, asOk.argLabelOk⟩⟩
            w₁ w₂ hw₁ hw₂)
  · exact ValAgree.of_allSecret nas

/-- Call data for proving `ShapeAgree` on passed arguments across two related runs. This is
data. -/
public structure PassedShapeSite where
  /-- the target word width -/
  width : Width
  /-- the callee -/
  callee : Callee
  /-- the call signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the first run's passed values -/
  passed₁ : List Val
  /-- the second run's passed values -/
  passed₂ : List Val
  /-- the checked argument label trees -/
  argTrees : List LabelTree

/-- Premises for `Rel.passed_shape`. This is proof-only evidence. -/
public structure PassedShapeOk (cells : List Cell) (st₁ st₂ : State) (ctx₁ ctx₂ : Ctx)
    (s : PassedShapeSite) : Prop where
  /-- the first call visit is well-typed -/
  typed₁ : Typed ctx₁ ⟨.call s.callee s.sig s.args, st₁⟩
  /-- the second call visit is well-typed -/
  typed₂ : Typed ctx₂ ⟨.call s.callee s.sig s.args, st₂⟩
  /-- `argLabels` checks `s.args` to `s.argTrees` -/
  argsOk : argLabels cells s.sig.params s.args = .ok s.argTrees
  /-- `s.args` evaluate to `s.vals₁` in `st₁` -/
  vals₁Eq : s.args.mapM (Atom.eval s.width st₁.cells) = some s.vals₁
  /-- `s.args` evaluate to `s.vals₂` in `st₂` -/
  vals₂Eq : s.args.mapM (Atom.eval s.width st₂.cells) = some s.vals₂
  /-- passing `s.vals₁` in `st₁` yields `s.passed₁` -/
  pass₁Eq : st₁.passArgs s.sig.params s.vals₁ = some s.passed₁
  /-- passing `s.vals₂` in `st₂` yields `s.passed₂` -/
  pass₂Eq : st₂.passArgs s.sig.params s.vals₂ = some s.passed₂

/-- Two related runs pass arrays of the same length for each slice parameter, because `Rel` gives
every slice variable the same length in both runs and each run's typed visit keeps the slice
within its array. -/
public theorem Rel.passed_shape {env : RelEnv} {st₁ st₂ : State} {ctx₁ ctx₂ : Ctx}
    {s : PassedShapeSite} (rel : Rel env st₁ st₂)
    (ok : PassedShapeOk env.cells st₁ st₂ ctx₁ ctx₂ s) :
    ShapeAgree (s.sig.params.map Inline.isSlice) s.passed₁ s.passed₂ := by
  obtain ⟨len₁, -, at₁⟩ := passArgs_at ok.pass₁Eq
  obtain ⟨len₂, -, at₂⟩ := passArgs_at ok.pass₂Eq
  intro k e₁ e₂ hk g₁ g₂
  obtain ⟨ty, hty, sl⟩ : ∃ ty, s.sig.params[k]? = some ty ∧ Inline.isSlice ty = true := by
    simp only [List.getElem?_map] at hk
    cases h : s.sig.params[k]? <;> simp_all
  have isRef : ty.isByRef = true := by cases ty <;> simp_all [Inline.isSlice, Ty.isByRef]
  have lt : k < s.sig.params.length := (List.getElem?_eq_some_iff.mp hty).1
  obtain ⟨v₁, h₁⟩ : ∃ v, s.vals₁[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v₂, h₂⟩ : ∃ v, s.vals₂[k]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨res, asOk⟩ :=
    rel.args_same (d := ⟨s.width, st₁, st₂, s.sig.params, s.args, s.vals₁, s.vals₂, s.argTrees⟩)
      (idx := ⟨k, ty, v₁, v₂⟩) ⟨ok.vals₁Eq, ok.vals₂Eq, ok.argsOk⟩ ⟨hty, h₁, h₂⟩
  rw [at₁ k ty v₁ hty h₁] at g₁
  rw [at₂ k ty v₂ hty h₂] at g₂
  have ha := asOk.argEq
  have ev₁ := asOk.eval₁
  have ev₂ := asOk.eval₂
  have hal := asOk.argLabelOk
  cases hAtom : res.atom with
  | var idx =>
    rw [hAtom] at ha ev₁ ev₂
    simp only [Atom.eval] at ev₁ ev₂
    have hs₁ :=
      ok.typed₁.call_slice (call := ⟨s.callee, s.sig, s.args, st₁⟩) ⟨k, idx, ty, hty, sl, ha, ev₁⟩
    have hs₂ :=
      ok.typed₂.call_slice (call := ⟨s.callee, s.sig, s.args, st₂⟩) ⟨k, idx, ty, hty, sl, ha, ev₂⟩
    cases v₁ with
    | slice a₁ s₁ n₁ =>
      cases v₂ with
      | slice a₂ s₂ n₂ =>
        have eqLen := rel.sliceLen idx a₁ a₂ s₁ s₂ n₁ n₂ ev₁ ev₂
        obtain ⟨_, got₁, _⟩ := ok.typed₁.within idx a₁ s₁ n₁ ev₁
        obtain ⟨_, got₂, _⟩ := ok.typed₂.within idx a₂ s₂ n₂ ev₂
        simp only [State.passArg, isRef, got₁, Option.some.injEq, Val.agg.injEq] at g₁
        simp only [State.passArg, isRef, got₂, Option.some.injEq, Val.agg.injEq] at g₂
        subst g₁ g₂
        simp only [List.length_take, List.length_drop]
        omega
      | _ => simp at hs₂
    | _ => simp at hs₁
  | _ =>
    rw [hAtom] at hal
    simp [argLabel, isRef, refuse] at hal

/-- Query describing a single two-run exclusive write-back in `Rel.writeArg_agree`. This is
data. -/
private structure WriteArgPairQuery where
  /-- the reference or slice argument value -/
  arg : Val
  /-- the first run's final value -/
  final₁ : Val
  /-- the second run's final value -/
  final₂ : Val
  /-- the target path -/
  path : Path
  /-- the label tree at `path` -/
  tree : LabelTree

/-- Premises for writing back agreeing final values through the same reference or slice into two
related stores. This is proof-only evidence. -/
private structure WriteArgAgreeOk (cells : List Cell) (st₁ st₂ st₁' st₂' : State)
    (q : WriteArgPairQuery) : Prop where
  /-- `q.arg` targets `q.path` -/
  points : q.arg.target = some q.path
  /-- `q.path` lies in a non-reference cell of label `q.tree` -/
  lies : LiesIn cells q.path q.tree
  /-- the two final values agree at `q.tree` -/
  agree : ValAgree q.tree q.final₁ q.final₂
  /-- if `q.arg` is a slice, `q.tree` is all-public and `q.final₁ = q.final₂` -/
  slicePub : ∀ a s n, q.arg = .slice a s n → q.tree.isSecret = false ∧ q.final₁ = q.final₂
  /-- the first updated store satisfies `Holds` -/
  holds₁ : Holds cells st₁'
  /-- the second updated store satisfies `Holds` -/
  holds₂ : Holds cells st₂'
  /-- the first write-back produces `st₁'` -/
  write₁ : st₁.writeArg q.arg q.final₁ = some st₁'
  /-- the second write-back produces `st₂'` -/
  write₂ : st₂.writeArg q.arg q.final₂ = some st₂'

/-- Writing back final values that agree at `q.tree` through the same reference or slice into two
related stores keeps them related. -/
private theorem Rel.writeArg_agree {env : RelEnv} {st₁ st₂ st₁' st₂' : State}
    {q : WriteArgPairQuery} (rel : Rel env st₁ st₂)
    (ok : WriteArgAgreeOk env.cells st₁ st₂ st₁' st₂' q) : Rel env st₁' st₂' := by
  have points := ok.points
  have w₁ := ok.write₁
  have w₂ := ok.write₂
  cases hv : q.arg with
  | ref p =>
    rw [hv] at points w₁ w₂
    simp only [Val.target, Option.some.injEq] at points
    have hlies := ok.lies
    rw [← points] at hlies
    exact rel.set_agree (pt := ⟨p, q.tree⟩) ⟨hlies, ok.agree, ok.holds₁, ok.holds₂, w₁, w₂⟩
  | slice a s n =>
    rw [hv] at points w₁ w₂
    simp only [Val.target, Option.some.injEq] at points
    obtain ⟨nas, heq⟩ := ok.slicePub a s n hv
    rw [← heq] at w₂
    have hlies := ok.lies
    rw [← points] at hlies
    cases hg : q.final₁ <;> rw [hg] at w₁ w₂ <;> simp only [State.writeArg, reduceCtorEq] at w₁ w₂
    rw [rel.get_same (pt := ⟨a, q.tree⟩) hlies nas] at w₁
    split at w₂ <;> try cases w₂
    rename_i _ hget
    simp only [hget] at w₁
    split at w₂ <;> try cases w₂
    rename_i hlen
    simp only [hlen, ite_true] at w₁
    exact rel.set_agree (pt := ⟨a, q.tree⟩) ⟨hlies, ValAgree.refl _ _, ok.holds₁, ok.holds₂, w₁, w₂⟩
  | _ =>
    rw [hv] at points
    simp [Val.target] at points

/-- Target paths and agreement facts for an exclusive argument pair in `Rel.writeBack`. This is
data. -/
private structure ExclPairData where
  /-- the checked label tree of the argument -/
  label : LabelTree
  /-- the target path in the first store -/
  path₁ : Path
  /-- the target path in the second store -/
  path₂ : Path

/-- Evidence linking `ExclPairData` to an exclusive parameter position across two runs. This is
proof-only evidence. -/
private structure ExclPairOk (cells : List Cell) (ls : List LabelTree) (i : Nat) (v₁ v₂ : Val)
    (d : ExclPairData) : Prop where
  /-- label `i` in `ls` is `d.label` -/
  labelEq : ls[i]? = some d.label
  /-- `v₁` targets `d.path₁` -/
  target₁ : v₁.target = some d.path₁
  /-- `v₂` targets `d.path₂` -/
  target₂ : v₂.target = some d.path₂
  /-- `d.path₁` lies in a non-reference cell of label `d.label` -/
  lies₁ : LiesIn cells d.path₁ d.label
  /-- `d.path₂` lies in a non-reference cell of label `d.label` -/
  lies₂ : LiesIn cells d.path₂ d.label
  /-- when `d.label` is not all-secret, `v₁ = v₂` -/
  sameRef : d.label.allSecret = false → v₁ = v₂
  /-- if `v₁` is a slice, `d.label` is a leaf label -/
  sliceLeaf : ∀ a s n, v₁ = .slice a s n → ∃ b, d.label = .leaf b

/-- Lists of arguments and final values for `Rel.writeBack`. This is data. -/
private structure WriteBackPair where
  /-- the parameter types -/
  tys : List Ty
  /-- the argument atoms -/
  args : List Atom
  /-- the checked argument label trees -/
  argTrees : List LabelTree
  /-- the callee's final label trees -/
  finalTrees : List LabelTree
  /-- the first run's evaluated argument values -/
  vals₁ : List Val
  /-- the second run's evaluated argument values -/
  vals₂ : List Val
  /-- the first run's final values -/
  finals₁ : List Val
  /-- the second run's final values -/
  finals₂ : List Val

/-- Premises for `Rel.writeBack`. This is proof-only evidence. -/
private structure WriteBackPairOk (cells : List Cell) (st₁ st₂ st₁' st₂' : State)
    (p : WriteBackPair) : Prop where
  /-- the label checker accepted the exclusive write-backs -/
  writesOk : writesOk false p.tys p.args p.argTrees p.finalTrees = .ok ()
  /-- every exclusive argument pair satisfies `ExclPairOk` -/
  argsOk :
    ∀ (i : Nat) (ty : Ty) (v₁ v₂ : Val),
      p.tys[i]? = some ty →
        ty.isExclusive = true →
        p.vals₁[i]? = some v₁ →
        p.vals₂[i]? = some v₂ → ∃ d : ExclPairData, ExclPairOk cells p.argTrees i v₁ v₂ d
  /-- the final values agree at `p.finalTrees` -/
  agree : PublicAgree p.finalTrees p.finals₁ p.finals₂
  /-- the first run's final values are reference-free -/
  free₁ : ∀ f ∈ p.finals₁, refFree f = true
  /-- the second run's final values are reference-free -/
  free₂ : ∀ f ∈ p.finals₂, refFree f = true
  /-- writing back `p.finals₁` into `st₁` yields `st₁'` -/
  write₁ : st₁.writeBack p.tys p.vals₁ p.finals₁ = some st₁'
  /-- writing back `p.finals₂` into `st₂` yields `st₂'` -/
  write₂ : st₂.writeBack p.tys p.vals₂ p.finals₂ = some st₂'

/-- Data for a single exclusive write-back step in `Rel.writeBack`. This is data. -/
private structure ExclStepArgs where
  /-- the first run's argument value -/
  val₁ : Val
  /-- the second run's argument value -/
  val₂ : Val
  /-- the first run's final value -/
  fin₁ : Val
  /-- the second run's final value -/
  fin₂ : Val
  /-- the final value's label tree -/
  finTree : LabelTree
  /-- the target paths and argument label -/
  data : ExclPairData

/-- Premises for a single exclusive write-back step in `Rel.writeBack`. This is proof-only
evidence. -/
private structure ExclStepOk (cells : List Cell) (st₁ st₂ s₁ s₂ : State) (a : ExclStepArgs) :
    Prop where
  /-- the final label flows into `a.data.label` -/
  flows : LabelTree.le (a.finTree.raise false) a.data.label = true
  /-- the two final values agree at `a.finTree` -/
  agree : ValAgree a.finTree a.fin₁ a.fin₂
  /-- `a.val₁` targets `a.data.path₁` -/
  target₁ : a.val₁.target = some a.data.path₁
  /-- `a.val₂` targets `a.data.path₂` -/
  target₂ : a.val₂.target = some a.data.path₂
  /-- `a.data.path₁` lies in a non-reference cell of label `a.data.label` -/
  lies₁ : LiesIn cells a.data.path₁ a.data.label
  /-- `a.data.path₂` lies in a non-reference cell of label `a.data.label` -/
  lies₂ : LiesIn cells a.data.path₂ a.data.label
  /-- when `a.data.label` is not all-secret, `a.val₁ = a.val₂` -/
  sameRef : a.data.label.allSecret = false → a.val₁ = a.val₂
  /-- if `a.val₁` is a slice, `a.data.label` is a leaf label -/
  sliceLeaf : ∀ ar st len, a.val₁ = .slice ar st len → ∃ b, a.data.label = .leaf b
  /-- `a.fin₁` is reference-free -/
  free₁ : refFree a.fin₁ = true
  /-- `a.fin₂` is reference-free -/
  free₂ : refFree a.fin₂ = true
  /-- writing `a.fin₁` through `a.val₁` yields `s₁` -/
  write₁ : st₁.writeArg a.val₁ a.fin₁ = some s₁
  /-- writing `a.fin₂` through `a.val₂` yields `s₂` -/
  write₂ : st₂.writeArg a.val₂ a.fin₂ = some s₂

/-- One exclusive write-back step in `Rel.writeBack` preserves `Rel`. -/
private theorem Rel.writeBack_excl_step {env : RelEnv} {st₁ st₂ s₁ s₂ : State} {a : ExclStepArgs}
    (rel : Rel env st₁ st₂) (ok : ExclStepOk env.cells st₁ st₂ s₁ s₂ a) : Rel env s₁ s₂ := by
  have hw₁ :=
    rel.holds₁.writeArg (w := ⟨a.val₁, a.fin₁, a.data.path₁, a.data.label⟩)
      ⟨ok.target₁, ok.lies₁, ok.free₁⟩ ok.write₁
  have hw₂ :=
    rel.holds₂.writeArg (w := ⟨a.val₂, a.fin₂, a.data.path₂, a.data.label⟩)
      ⟨ok.target₂, ok.lies₂, ok.free₂⟩ ok.write₂
  cases nas : a.data.label.allSecret
  · have hle : LabelTree.le a.finTree a.data.label = true := by
      simpa [LabelTree.raise_false] using ok.flows
    have agreeG : ValAgree a.data.label a.fin₁ a.fin₂ := ValAgree.mono hle ok.agree
    have hsame := ok.sameRef nas
    have wa₂' : st₂.writeArg a.val₁ a.fin₂ = some s₂ := by
      rw [hsame]
      exact ok.write₂
    have slicePub :
      ∀ ar st len, a.val₁ = .slice ar st len → a.data.label.isSecret = false ∧ a.fin₁ = a.fin₂ :=
      fun ar st len hs => by
      obtain ⟨b, hb⟩ := ok.sliceLeaf ar st len hs
      have hb0 : b = false := by
        rw [hb] at nas
        cases b <;> simp_all [LabelTree.allSecret]
      have hleaf : a.data.label = .leaf false := by rw [hb, hb0]
      have hpub : a.data.label.isSecret = false := by
        rw [hleaf]
        rfl
      have heq : a.fin₁ = a.fin₂ := by
        rw [hleaf] at agreeG
        exact agreeG rfl
      exact ⟨hpub, heq⟩
    exact
      rel.writeArg_agree (q := ⟨a.val₁, a.fin₁, a.fin₂, a.data.path₁, a.data.label⟩)
        ⟨ok.target₁, ok.lies₁, agreeG, slicePub, hw₁.1, hw₂.1, ok.write₁, wa₂'⟩
  · exact rel.keeps ⟨hw₁.2 nas, hw₂.2 nas, hw₁.1, hw₂.1⟩

/-- Head parameter tuple removed when shifting `WriteBackPairOk` to its tail. This is data. -/
private structure WriteBackHead where
  /-- the head parameter type -/
  ty : Ty
  /-- the head argument atom -/
  arg : Atom
  /-- the head argument label tree -/
  label : LabelTree
  /-- the first run's head evaluated argument -/
  val₁ : Val
  /-- the second run's head evaluated argument -/
  val₂ : Val

/-- Per-argument exclusive write-back evidence shifts from a cons list to its tail. -/
private theorem WriteBackPairOk.tailArgs {cells : List Cell} {st₁ st₂ st₁' st₂' : State}
    {hd : WriteBackHead} {tl : WriteBackPair}
    (ok :
      WriteBackPairOk cells st₁ st₂ st₁' st₂'
        ⟨hd.ty :: tl.tys, hd.arg :: tl.args, hd.label :: tl.argTrees, tl.finalTrees,
          hd.val₁ :: tl.vals₁, hd.val₂ :: tl.vals₂, tl.finals₁, tl.finals₂⟩) :
    ∀ (i : Nat) (t : Ty) (u₁ u₂ : Val),
      tl.tys[i]? = some t →
        t.isExclusive = true →
        tl.vals₁[i]? = some u₁ →
        tl.vals₂[i]? = some u₂ → ∃ d : ExclPairData, ExclPairOk cells tl.argTrees i u₁ u₂ d :=
  fun i t u₁ u₂ ht ex h₁ h₂ => by
  obtain ⟨d, ep⟩ :=
    ok.argsOk (i + 1) t u₁ u₂ (by simpa using ht) ex (by simpa using h₁) (by simpa using h₂)
  exact
    ⟨d,
      ⟨by simpa using ep.labelEq, ep.target₁, ep.target₂, ep.lies₁, ep.lies₂, ep.sameRef,
        ep.sliceLeaf⟩⟩

/-- Writing back agreeing reference-free final values across two related stores preserves `Rel`. -/
private theorem Rel.writeBack {env : RelEnv} :
    ∀ {tys : List Ty} {args : List Atom} {ls fs : List LabelTree} {vs₁ vs₂ gs₁ gs₂ : List Val}
      {st₁ st₂ st₁' st₂' : State},
      Rel env st₁ st₂ →
        WriteBackPairOk env.cells st₁ st₂ st₁' st₂' ⟨tys, args, ls, fs, vs₁, vs₂, gs₁, gs₂⟩ →
        Rel env st₁' st₂'
  | [], _, _, _, vs₁, vs₂, gs₁, gs₂, _, _, _, _, rel, ok => by
    have w₁ := ok.write₁
    have w₂ := ok.write₂
    cases vs₁ <;> cases gs₁ <;> simp [State.writeBack] at w₁
    cases vs₂ <;> cases gs₂ <;> simp [State.writeBack] at w₂
    subst w₁ w₂
    exact rel
  | ty :: tys, args, ls, fs, vs₁, vs₂, gs₁, gs₂, st₁, st₂, st₁', st₂', rel, ok => by
    have w₁ := ok.write₁
    have w₂ := ok.write₂
    have hw := ok.writesOk
    rcases vs₁ with _ | ⟨v₁, vs₁⟩
    · cases w₁
    rcases vs₂ with _ | ⟨v₂, vs₂⟩
    · cases w₂
    rcases args with _ | ⟨a, as⟩
    · simp [writesOk, refuse] at hw
    rcases ls with _ | ⟨l, ls⟩
    · simp [writesOk, refuse] at hw
    have later :=
      ok.tailArgs (hd := ⟨ty, a, l, v₁, v₂⟩) (tl := ⟨tys, as, ls, fs, vs₁, vs₂, gs₁, gs₂⟩)
    dsimp only [State.writeBack] at w₁ w₂
    dsimp only [writesOk] at hw
    cases ex : ty.isExclusive
    · simp only [ex, Bool.false_eq_true, ite_false] at w₁ w₂ hw
      exact Rel.writeBack rel ⟨hw, later, ok.agree, ok.free₁, ok.free₂, w₁, w₂⟩
    · simp only [ex, ite_true] at w₁ w₂ hw
      rcases fs with _ | ⟨f, fs⟩
      · cases hw
      rcases gs₁ with _ | ⟨g₁, gs₁⟩
      · simp at w₁
      rcases gs₂ with _ | ⟨g₂, gs₂⟩
      · simp at w₂
      dsimp only at hw w₁ w₂
      split at hw
      · split at hw <;> cases hw
      rename_i fits
      split at w₁ <;> try cases w₁
      rename_i s₁ wa₁
      split at w₂ <;> try cases w₂
      rename_i s₂ wa₂
      obtain ⟨d, ep⟩ := ok.argsOk 0 ty v₁ v₂ rfl ex rfl rfl
      have hl : l = d.label := Option.some.inj (by simpa using ep.labelEq)
      have fits' : LabelTree.le (f.raise false) d.label = true := by
        rw [← hl]
        simpa using fits
      have rel' :=
        rel.writeBack_excl_step (a := ⟨v₁, v₂, g₁, g₂, f, d⟩)
          ⟨fits', PublicAgree.head ok.agree, ep.target₁, ep.target₂, ep.lies₁, ep.lies₂, ep.sameRef,
            ep.sliceLeaf, ok.free₁ g₁ (by simp), ok.free₂ g₂ (by simp), wa₁, wa₂⟩
      exact
        Rel.writeBack rel'
          ⟨hw, later, PublicAgree.tail ok.agree, fun g hg => ok.free₁ g (by simp [hg]), fun g hg =>
            ok.free₂ g (by simp [hg]), w₁, w₂⟩

/-- Intermediate values produced by evaluating a Core `.call` expression. This is data. -/
public structure EvalCallResult where
  /-- the evaluated argument values -/
  vals : List Val
  /-- the values passed across the call boundary -/
  passed : List Val
  /-- the callee's result and final values -/
  res : CallResult
  /-- the store after write-back -/
  stAfter : State

/-- Evidence linking `EvalCallResult` to `(Exp.call hd.callee hd.sig hd.args).eval ctx st = some r`.
This is proof-only evidence. -/
public structure EvalCallOk (ctx : Ctx) (hd : CallHead) (st : State) (r : Outcome)
    (ev : EvalCallResult) : Prop where
  /-- `hd.args` evaluate to `ev.vals` -/
  valsEq : hd.args.mapM (Atom.eval ctx.width st.cells) = some ev.vals
  /-- passing `ev.vals` yields `ev.passed` -/
  passedEq : st.passArgs hd.sig.params ev.vals = some ev.passed
  /-- invoking `hd.callee` yields `ev.res` -/
  callEq : ctx.call hd.callee hd.sig ev.passed st.world = some ev.res
  /-- writing back `ev.res.finals` produces `ev.stAfter` -/
  writeEq : st.writeBack hd.sig.params ev.vals ev.res.finals = some ev.stAfter
  /-- the final outcome equals `ev.res.result` with `ev.stAfter.cells`, `ev.res.world`, and ticked
  steps -/
  outEq :
    r =
      .value ev.res.result
        { cells := ev.stAfter.cells, world := ev.res.world, steps := st.steps + 1 }

/-- A successful evaluation of `.call` decomposes into argument evaluation, passing, call
invocation, and write-back. -/
public theorem evalCall_some {ctx : Ctx} {hd : CallHead} {st : State} {r : Outcome}
    (ev : (Exp.call hd.callee hd.sig hd.args).eval ctx st = some r) :
    ∃ res : EvalCallResult, EvalCallOk ctx hd st r res := by
  dsimp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨⟨_, _, _, st'⟩, ⟨‹_›, ‹_›, ‹_›, hw, rfl⟩⟩

/-- Premises for `writeArg_ref_same`. This is proof-only evidence. -/
private structure WriteArgRefOk (cells : List Cell) (w : WriteArgSpec) : Prop where
  /-- `w.arg` targets `w.path` -/
  points : w.arg.target = some w.path
  /-- `w.path` lies in a non-reference cell of label `w.tree` -/
  lies : LiesIn cells w.path w.tree

/-- Writing back a single exclusive argument into a non-reference cell leaves all reference cells
unchanged. -/
private theorem writeArg_ref_same {cells : List Cell} {st st' : State} {w : WriteArgSpec}
    (h : Holds cells st) (ok : WriteArgRefOk cells w)
    (written : st.writeArg w.arg w.final = some st') : RefsKept cells st st' := by
  have points := ok.points
  have lies := ok.lies
  cases hv : w.arg with
  | ref p =>
    rw [hv] at points written
    simp only [Val.target, Option.some.injEq] at points
    rw [← points] at lies
    exact RefsKept.of_set (w := ⟨p, w.tree, w.final⟩) h lies written
  | slice a s n =>
    rw [hv] at points written
    simp only [Val.target, Option.some.injEq] at points
    rw [← points] at lies
    cases hfin : w.final <;> rw [hfin] at written <;>
      simp only [State.writeArg, reduceCtorEq] at written
    split at written <;> try cases written
    split at written <;> try cases written
    exact RefsKept.of_set (w := ⟨a, w.tree, _⟩) h lies written
  | _ =>
    rw [hv] at points
    simp [Val.target] at points

/-- Every exclusive argument at a call targets a non-reference cell in `cells`. This is a `Prop`. -/
private abbrev ExclArgsTarget (cells : List Cell) (tys : List Ty) (vals : List Val) : Prop :=
  ∀ (i : Nat) (ty : Ty) (v : Val),
    tys[i]? = some ty →
      ty.isExclusive = true →
      vals[i]? = some v →
      ∃ target : PathTree, v.target = some target.path ∧ LiesIn cells target.path target.tree

/-- Writing back all exclusive arguments of a call leaves every reference cell unchanged. -/
private theorem writeBack_ref_same {cells : List Cell} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      Holds cells st →
        ExclArgsTarget cells tys vals →
        (∀ f ∈ finals, refFree f = true) →
        st.writeBack tys vals finals = some st' → RefsKept cells st st'
  | [], [], [], _, _, _, _, _, w => by
    cases w
    exact fun idx c hc hr => rfl
  | ty :: tys, v :: vs, finals, st, st', h, args, free, w => by
    simp only [State.writeBack] at w
    have later : ExclArgsTarget cells tys vs := fun i t u ht ex hu =>
      args (i + 1) t u (by simpa using ht) ex (by simpa using hu)
    split at w
    · cases finals with
      | nil => simp at w
      | cons final rest =>
        simp only at w
        split at w <;> try cases w
        rename_i _ hw
        obtain ⟨target, points, lies⟩ := args 0 ty v rfl ‹_› rfl
        have hmid :=
          h.writeArg (w := ⟨v, final, target.path, target.tree⟩)
            ⟨points, lies, free final (List.mem_cons_self ..)⟩ hw
        exact
          (writeArg_ref_same (w := ⟨v, final, target.path, target.tree⟩) h ⟨points, lies⟩ hw).trans
            (writeBack_ref_same hmid.1 later (fun f hf => free f (List.mem_cons_of_mem _ hf)) w)
    · exact writeBack_ref_same h later free w
  | [], [], _ :: _, _, _, _, _, _, w | [], _ :: _, _, _, _, _, _, _, w | _ :: _, [], _, _, _, _, _,
    _, w => by cases w

/-- Every exclusive argument of a checked call targets a non-reference cell. -/
private theorem holds_excl_args {d : CallArgsData} (h : Holds d.cells d.st)
    (hv : d.args.mapM (Atom.eval d.width d.st.cells) = some d.vals)
    (hls : argLabels d.cells d.tys d.args = .ok d.labels) :
    ExclArgsTarget d.cells d.tys d.vals := by
  intro i ty v hty ex hv'
  obtain ⟨res, ok⟩ := h.args hv hls i ty v hty hv'
  obtain ⟨path, points, lies⟩ := ok.byRef (isByRef_of_isExclusive ex)
  exact ⟨⟨path, res.label⟩, points, lies⟩

/-- Environment and oracle assumptions shared by `call_lock`, `locks`, `armsLocks`, and
`CtSound`. This is proof-only evidence. -/
public structure LockEnvAssumptions (lc : LockCtx) : Prop where
  /-- every Core function in `lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled lc.scope.labels lc.env
  /-- every extern callee satisfies `ExternsNoninterfere` -/
  ext : ExternsNoninterfere lc.width lc.scope.labels
  /-- the two oracles agree on public extern events -/
  agree : OraclesAgree lc.scope.labels lc.oracle₁ lc.oracle₂

/-- Unpacked two-run call evaluation data for `call_lock_finish`. This is data. -/
private structure CallLockData where
  /-- the two-run context -/
  lc : LockCtx
  /-- the lock environment -/
  le : LockEnv
  /-- the call header -/
  hd : CallHead
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first call outcome -/
  r₁ : Outcome
  /-- the second call outcome -/
  r₂ : Outcome
  /-- the checked result label tree -/
  value : LabelTree
  /-- the unpacked `callLabel` info -/
  info : CallLabelInfo
  /-- the first call's unpacked evaluation -/
  ev₁ : EvalCallResult
  /-- the second call's unpacked evaluation -/
  ev₂ : EvalCallResult

/-- Premises for `call_lock_finish`. This is proof-only evidence. -/
private structure CallLockFinishOk (d : CallLockData) : Prop where
  /-- the lock environment's scope matches `d.lc.scope` -/
  scopeEq : d.le.scope = d.lc.scope
  /-- `d.le.out` equals `.at false d.value false` -/
  outEq : d.le.out = .at false d.value false
  /-- the starting stores satisfy `RelMode` -/
  rel : RelMode d.le.modeEnv d.st₁ d.st₂
  /-- the first run's post-call store satisfies `Holds` -/
  held₁ : Holds d.le.cells d.r₁.state
  /-- the second run's post-call store satisfies `Holds` -/
  held₂ : Holds d.le.cells d.r₂.state
  /-- the first call visit is well-typed -/
  vis₁ :
    VisitsOk d.lc.ctx₁ d.le.mode (visits d.lc.ctx₁ (.call d.hd.callee d.hd.sig d.hd.args) d.st₁)
  /-- the second call visit is well-typed -/
  vis₂ :
    VisitsOk d.lc.ctx₂ d.le.mode (visits d.lc.ctx₂ (.call d.hd.callee d.hd.sig d.hd.args) d.st₂)
  /-- the call site satisfies `CallsOk` -/
  calls :
    CallsOk d.lc.scope d.lc.env d.lc.width (Lower.callSites (.call d.hd.callee d.hd.sig d.hd.args))
  /-- the `callLabel` check holds -/
  labelOk :
    CallLabelOk ⟨d.le.scope.labels, d.le.cells, false, d.hd.callee, d.hd.sig, d.hd.args, d.value⟩
      d.info
  /-- the first call evaluation holds -/
  eval₁Ok : EvalCallOk d.lc.ctx₁ d.hd d.st₁ d.r₁ d.ev₁
  /-- the second call evaluation holds -/
  eval₂Ok : EvalCallOk d.lc.ctx₂ d.hd d.st₂ d.r₂ d.ev₂
  /-- the first run evaluates `.call` to `d.r₁` -/
  fullEv₁ : (Exp.call d.hd.callee d.hd.sig d.hd.args).eval d.lc.ctx₁ d.st₁ = some d.r₁
  /-- the second run evaluates `.call` to `d.r₂` -/
  fullEv₂ : (Exp.call d.hd.callee d.hd.sig d.hd.args).eval d.lc.ctx₂ d.st₂ = some d.r₂

/-- Noninterference outcome of a call in `call_lock_finish`. This is proof-only evidence. -/
private structure CallNonintOut (d : CallLockData) : Prop where
  /-- the post-call worlds agree on public extern events -/
  world :
    publicTrace d.le.scope.labels d.ev₁.res.world = publicTrace d.le.scope.labels d.ev₂.res.world
  /-- the returned results agree at the instantiated result label tree -/
  result :
    ValAgree (d.info.own.resTree.at (instOf d.info.own.paramTreesList d.info.argTrees))
      d.ev₁.res.result d.ev₂.res.result
  /-- the final values agree at the instantiated final label trees -/
  finals :
    PublicAgree
      (finalLabels d.hd.callee d.info.own d.hd.sig.params
        (instOf d.info.own.paramTreesList d.info.argTrees))
      d.ev₁.res.finals d.ev₂.res.finals
  /-- every final value returned by the first run is reference-free -/
  free₁ : ∀ f ∈ d.ev₁.res.finals, refFree f = true
  /-- every final value returned by the second run is reference-free -/
  free₂ : ∀ f ∈ d.ev₂.res.finals, refFree f = true

/-- A checked call satisfies callee noninterference and returns reference-free final values. -/
private theorem call_lock_nonint {d : CallLockData} (assm : LockEnvAssumptions d.lc)
    (ok : CallLockFinishOk d) : CallNonintOut d := by
  have envOk' : EnvLabelled d.le.scope.labels d.lc.env := by
    rw [ok.scopeEq]
    exact assm.envOk
  have ext' : ExternsNoninterfere d.lc.width d.le.scope.labels := by
    rw [ok.scopeEq]
    exact assm.ext
  have agree' : OraclesAgree d.le.scope.labels d.lc.oracle₁ d.lc.oracle₂ := by
    rw [ok.scopeEq]
    exact assm.agree
  have t₁ := ok.vis₁.root.1
  have t₂ := ok.vis₂.root.1
  have fit₁ :=
    t₁.passed (call := ⟨d.hd.callee, d.hd.sig, d.hd.args, d.st₁⟩) ok.eval₁Ok.valsEq
      ok.eval₁Ok.passedEq
  have fit₂ :=
    t₂.passed (call := ⟨d.hd.callee, d.hd.sig, d.hd.args, d.st₂⟩) ok.eval₂Ok.valsEq
      ok.eval₂Ok.passedEq
  let inst := instOf d.info.own.paramTreesList d.info.argTrees
  have nonint :=
    callee_noninterferes (cc := ⟨d.le.scope, d.lc.env, d.lc.width⟩) (cs :=
      ⟨d.hd.callee, d.info.own, d.hd.sig, inst⟩) ext'
      ⟨ok.labelOk.found, fun sym e => by
        dsimp only at e
        have hfound : d.lc.scope.labels (.fn sym) = some d.info.own := by
          rw [← ok.scopeEq, ← e]
          exact ok.labelOk.found
        have hmem : (sym, d.hd.sig) ∈ Lower.callSites (.call d.hd.callee d.hd.sig d.hd.args) := by
          rw [e]
          exact .head _
        have hcall := ok.calls sym d.hd.sig hmem d.info.own inst hfound
        rw [ok.scopeEq]
        exact hcall, ok.labelOk.externFixed, by
        simpa [argLabels_length ok.labelOk.argsOk] using (flowsAll_length ok.labelOk.flows).symm,
        ok.labelOk.slicesOk⟩
  have pagree :=
    ok.rel.rel.passed_agree (s :=
      ⟨d.lc.width, d.hd.callee, d.hd.sig, d.hd.args, d.ev₁.vals, d.ev₂.vals, d.ev₁.passed,
        d.ev₂.passed, d.info.argTrees, d.info.own.paramTreesList.map (·.at inst)⟩)
      ⟨t₂, rfl, ok.labelOk.argsOk, ok.labelOk.flows, ok.eval₁Ok.valsEq, ok.eval₂Ok.valsEq,
        ok.eval₁Ok.passedEq, ok.eval₂Ok.passedEq⟩
  have pshape :=
    ShapeAgree.congr (fun k => (slicesFit_iff ok.labelOk.slicesOk k).symm)
      (ok.rel.rel.passed_shape (s :=
        ⟨d.lc.width, d.hd.callee, d.hd.sig, d.hd.args, d.ev₁.vals, d.ev₂.vals, d.ev₁.passed,
          d.ev₂.passed, d.info.argTrees⟩)
        ⟨t₁, t₂, ok.labelOk.argsOk, ok.eval₁Ok.valsEq, ok.eval₂Ok.valsEq, ok.eval₁Ok.passedEq,
          ok.eval₂Ok.passedEq⟩)
  obtain ⟨world, result, finals⟩ :=
    nonint d.lc.oracle₁ d.lc.oracle₂ d.ev₁.passed d.ev₂.passed d.st₁.world d.st₂.world d.ev₁.res
      d.ev₂.res agree' ok.rel.rel.world pagree pshape fit₁ fit₂ ok.eval₁Ok.callEq ok.eval₂Ok.callEq
  have free₁ :=
    call_free (cc := ⟨d.le.scope, d.lc.env, d.lc.width⟩) (s :=
      ⟨d.lc.oracle₁, d.hd.callee, d.hd.sig, d.ev₁.passed, d.st₁.world, d.ev₁.res⟩) envOk'
      (fit₁.mem fun _ _ f => f.refFree) ok.eval₁Ok.callEq
  have free₂ :=
    call_free (cc := ⟨d.le.scope, d.lc.env, d.lc.width⟩) (s :=
      ⟨d.lc.oracle₂, d.hd.callee, d.hd.sig, d.ev₂.passed, d.st₂.world, d.ev₂.res⟩) envOk'
      (fit₂.mem fun _ _ f => f.refFree) ok.eval₂Ok.callEq
  exact ⟨world, result, finals, free₁, free₂⟩

/-- Unpacked `callLabel` and `evalCall_some` facts establish `LockMode` for a call expression. -/
private theorem call_lock_finish {d : CallLockData} (assm : LockEnvAssumptions d.lc)
    (ok : CallLockFinishOk d) : LockMode d.le d.r₁ d.r₂ := by
  have out := call_lock_nonint assm ok
  have t₁ := ok.vis₁.root.1
  have rel' :=
    ok.rel.rel.writeBack
      ⟨ok.labelOk.writes, fun i ty v₁ v₂ hty ex h₁ h₂ => by
        obtain ⟨res, asOk⟩ :=
          ok.rel.rel.args_same (d :=
            ⟨d.lc.width, d.st₁, d.st₂, d.hd.sig.params, d.hd.args, d.ev₁.vals, d.ev₂.vals,
              d.info.argTrees⟩)
            (idx := ⟨i, ty, v₁, v₂⟩) ⟨ok.eval₁Ok.valsEq, ok.eval₂Ok.valsEq, ok.labelOk.argsOk⟩
            ⟨hty, h₁, h₂⟩
        obtain ⟨p₁, p₂, rp⟩ := asOk.byRef (isByRef_of_isExclusive ex)
        exact
          ⟨⟨res.label, p₁, p₂⟩,
            ⟨asOk.labelEq, rp.target₁, rp.target₂, rp.lies₁, rp.lies₂,
              asOk.sameRef (isByRef_of_isExclusive ex), fun a' s' n' hs =>
              argLabel_slice_leaf (call := ⟨d.hd.callee, d.hd.sig, d.hd.args, d.st₁⟩) (q :=
                ⟨d.le.cells, d.ev₁.vals, i, ty, res.atom, res.label⟩) t₁ ok.eval₁Ok.valsEq
                ⟨hty,
                  ⟨⟨a', s', n'⟩, by
                    rw [← hs]
                    exact h₁⟩,
                  isByRef_of_isExclusive ex, asOk.argLabelOk⟩⟩⟩,
        out.finals, out.free₁, out.free₂, ok.eval₁Ok.writeEq, ok.eval₂Ok.writeEq⟩
  have ref₁ :=
    writeBack_ref_same ok.rel.rel.holds₁
      (holds_excl_args (d :=
        ⟨d.le.cells, d.st₁, d.lc.width, d.hd.sig.params, d.hd.args, d.ev₁.vals, d.info.argTrees⟩)
        ok.rel.rel.holds₁ ok.eval₁Ok.valsEq ok.labelOk.argsOk)
      out.free₁ ok.eval₁Ok.writeEq
  have ref₂ :=
    writeBack_ref_same ok.rel.rel.holds₂
      (holds_excl_args (d :=
        ⟨d.le.cells, d.st₂, d.lc.width, d.hd.sig.params, d.hd.args, d.ev₂.vals, d.info.argTrees⟩)
        ok.rel.rel.holds₂ ok.eval₂Ok.valsEq ok.labelOk.argsOk)
      out.free₂ ok.eval₂Ok.writeEq
  have hrelEnd : Rel d.le.modeEnv.toRel d.r₁.state d.r₂.state := by
    have h1 := ok.held₁
    have h2 := ok.held₂
    rw [ok.eval₁Ok.outEq] at h1 ⊢
    rw [ok.eval₂Ok.outEq] at h2 ⊢
    exact ⟨h1, h2, rel'.same, rel'.sliceLen, out.world⟩
  have ref₁' : RefsKept d.le.cells d.st₁ d.r₁.state := by
    rw [ok.eval₁Ok.outEq]
    exact ref₁
  have ref₂' : RefsKept d.le.cells d.st₂ d.r₂.state := by
    rw [ok.eval₂Ok.outEq]
    exact ref₂
  refine
    ⟨RelMode.of_rel ok.rel
        ⟨hrelEnd, ref₁', ref₂',
          ok.vis₁.agg (v := ⟨.call d.hd.callee d.hd.sig d.hd.args, d.st₁⟩) ok.fullEv₁,
          ok.vis₂.agg (v := ⟨.call d.hd.callee d.hd.sig d.hd.args, d.st₂⟩) ok.fullEv₂⟩,
      fun _ => ?_⟩
  have hval : d.value = d.info.own.resTree.at (instOf d.info.own.paramTreesList d.info.argTrees) :=
    ok.labelOk.resultEq
  rw [ok.eval₁Ok.outEq, ok.eval₂Ok.outEq, ok.outEq, hval]
  simpa [Outcome.value, Out.at, LabelTree.raise_false, Agree, callLabels] using out.result

/-- Call expressions `.call callee sig args` lock. -/
private theorem call_lock {lc : LockCtx} (assm : LockEnvAssumptions lc) (hd : CallHead) :
    LockOk lc (.call hd.callee hd.sig hd.args) := by
  intro le st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂
  have envOk' : EnvLabelled le.scope.labels lc.env := by
    rw [hsc]
    exact assm.envOk
  have held₁ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₁, le.checkEnv false, .call hd.callee hd.sig hd.args, le.out, st₁, r₁⟩)
        envOk' h rel.rel.holds₁ ev₁).holds
  have held₂ :=
    (runMode (env := lc.env) (s :=
        ⟨lc.width, lc.oracle₂, le.checkEnv false, .call hd.callee hd.sig hd.args, le.out, st₂, r₂⟩)
        envOk' h rel.rel.holds₂ ev₂).holds
  obtain ⟨value, hl, hout⟩ := checkMode_call (hd := hd) h
  obtain ⟨info, cok⟩ :=
    callLabel_ok (s := ⟨le.scope.labels, le.cells, false, hd.callee, hd.sig, hd.args, value⟩) hl
  obtain ⟨e₁, ok₁⟩ := evalCall_some (hd := hd) ev₁
  obtain ⟨e₂, ok₂⟩ := evalCall_some (hd := hd) ev₂
  exact
    call_lock_finish (d := ⟨lc, le, hd, st₁, st₂, r₁, r₂, value, info, e₁, e₂⟩) assm
      ⟨hsc, hout, rel, held₁, held₂, vis₁, vis₂, calls, cok, ok₁, ok₂, ev₁, ev₂⟩

/-! ## Every term -/

mutual
/-- Every two runs of a term the check accepts under a public program counter lock, by structural
induction on the term. -/
private theorem locks {lc : LockCtx} (assm : LockEnvAssumptions lc) : (e : Exp) → LockOk lc e
  | .atom a => atom_lock lc a
  | .bin op ty a b => arith_lock lc _ (.inl ⟨op, ty, a, b, rfl⟩)
  | .checked op ty a b => arith_lock lc _ (.inr (.inl ⟨op, ty, a, b, rfl⟩))
  | .un op ty a => arith_lock lc _ (.inr (.inr ⟨op, ty, a, rfl⟩))
  | .read p => read_lock lc p
  | .borrow x p => ref_lock lc _ (.inl ⟨x, p, rfl⟩)
  | .borrow2 p q => ref_lock lc _ (.inr (.inl ⟨p, q, rfl⟩))
  | .slice x p lo hi => ref_lock lc _ (.inr (.inr ⟨x, p, lo, hi, rfl⟩))
  | .len p => len_lock lc p
  | .mk ty args => mk_lock lc ty args
  | .ctor ty tag a => ctor_lock lc ty tag a
  | .call callee sig args => call_lock assm ⟨callee, sig, args⟩
  | .letIn _ bound body => letIn_lock assm.envOk (locks assm bound) (locks assm body)
  | .assign _ rhs => assign_lock assm.envOk (locks assm rhs)
  | .seq first second => seq_lock assm.envOk (locks assm first) (locks assm second)
  | .ite _ t f => ite_lock assm.envOk (locks assm t) (locks assm f)
  | .matchEnum _ arms => matchEnum_lock assm.envOk (armsLocks assm arms)
  | .switch a cs arms dflt =>
    switch_lock assm.envOk (sw := ⟨⟨a, cs⟩, arms, dflt⟩) (armsLocks assm arms) (locks assm dflt)
  | .loop ty lo hi limit body => loop_lock assm.envOk (hd := ⟨ty, lo, hi, limit⟩) (locks assm body)
  | .brk => exit_lock lc _ (.inl rfl)
  | .cont => exit_lock lc _ (.inr rfl)
  | .ret a => ret_lock lc a
/-- Every two runs of the same arm of a list the check accepts lock. -/
private theorem armsLocks {lc : LockCtx} (assm : LockEnvAssumptions lc) :
    (arms : ExpList) → ArmsLockOk lc arms
  | .nil => fun le k st₁ st₂ r₁ r₂ hsc h rel vis₁ vis₂ calls ev₁ ev₂ => by cases ev₁
  | .cons e es => cons_lock (locks assm e) (armsLocks assm es)
end

/-- Inputs and outcomes for two runs of a label-checked expression. This is data. -/
public structure LockSite where
  /-- the two-run execution context -/
  lc : LockCtx
  /-- the expression being evaluated -/
  exp : Exp
  /-- the active cell labels, innermost first -/
  cells : List Cell
  /-- the checked outcome of `exp` -/
  out : Out
  /-- the first starting store -/
  st₁ : State
  /-- the second starting store -/
  st₂ : State
  /-- the first evaluation outcome -/
  r₁ : Outcome
  /-- the second evaluation outcome -/
  r₂ : Outcome

/-- Shared runtime and environment premises for `lock` and `lockLens`. This is proof-only
evidence. -/
public structure LockPremises (s : LockSite) : Prop where
  /-- every Core function in `s.lc.env` satisfies `EnvLabelled` -/
  envOk : EnvLabelled s.lc.scope.labels s.lc.env
  /-- every extern callee satisfies `ExternsNoninterfere` -/
  ext : ExternsNoninterfere s.lc.width s.lc.scope.labels
  /-- the two oracles agree on public extern events -/
  agree : OraclesAgree s.lc.scope.labels s.lc.oracle₁ s.lc.oracle₂
  /-- every visit of the first run is typed -/
  typed₁ : ∀ x ∈ visits s.lc.ctx₁ s.exp s.st₁, Typed s.lc.ctx₁ x
  /-- every visit of the second run is typed -/
  typed₂ : ∀ x ∈ visits s.lc.ctx₂ s.exp s.st₂, Typed s.lc.ctx₂ x
  /-- every call site inside `s.exp` noninterferes -/
  calls :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites s.exp →
        ∀ own inst,
          s.lc.scope.labels (.fn sym) = some own →
            Noninterferes s.lc.scope.labels sig.params (own.at inst) (fun o => s.lc.env o sym)
              s.lc.width
  /-- the first run evaluates `s.exp` to `s.r₁` -/
  ev₁ : s.exp.eval s.lc.ctx₁ s.st₁ = some s.r₁
  /-- the second run evaluates `s.exp` to `s.r₂` -/
  ev₂ : s.exp.eval s.lc.ctx₂ s.st₂ = some s.r₂

/-- Two runs of a term the plain label check accepts under a public program counter lock. -/
public theorem lock {s : LockSite} (h : check s.lc.scope s.cells false s.exp = .ok s.out)
    (rel : Rel ⟨s.lc.scope.labels, s.cells⟩ s.st₁ s.st₂) (pre : LockPremises s) :
    Lock s.lc.scope s.cells s.out s.r₁ s.r₂ :=
  let lk :=
    locks ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp ⟨s.lc.scope, s.cells, none, s.out⟩ s.st₁ s.st₂ s.r₁
      s.r₂ rfl h rel ⟨pre.typed₁, fun h => by cases h⟩ ⟨pre.typed₂, fun h => by cases h⟩ pre.calls
      pre.ev₁ pre.ev₂
  ⟨lk.rel, lk.agree⟩

/-- Additional fixed-length checking, `RelLens`, and `VisitRun` premises for `lockLens`. This is
proof-only evidence. -/
public structure LockLensPremises (s : LockSite) (lens : List Bool) : Prop where
  /-- `checkLens` accepts `s.exp` with `s.out` -/
  checked : checkLens s.lc.scope s.cells lens false s.exp = .ok s.out
  /-- the starting stores satisfy `RelLens` -/
  rel : RelLens ⟨s.lc.scope.labels, s.cells, lens⟩ s.st₁ s.st₂
  /-- every visit of the first run has a `VisitRun` witness -/
  run₁ : ∀ x ∈ visits s.lc.ctx₁ s.exp s.st₁, VisitRun s.lc.ctx₁ x
  /-- every visit of the second run has a `VisitRun` witness -/
  run₂ : ∀ x ∈ visits s.lc.ctx₂ s.exp s.st₂, VisitRun s.lc.ctx₂ x

/-- Two runs of a term the fixed-length label check accepts under a public program counter lock
with `RelLens` preserved. -/
public theorem lockLens {s : LockSite} {lens : List Bool} (pre : LockPremises s)
    (lensPre : LockLensPremises s lens) :
    RelLens ⟨s.lc.scope.labels, s.cells, lens⟩ s.r₁.state s.r₂.state ∧
      (s.out.exit = false → Agree s.lc.scope s.out.tree s.r₁.signal s.r₂.signal) :=
  let lk :=
    locks ⟨pre.envOk, pre.ext, pre.agree⟩ s.exp ⟨s.lc.scope, s.cells, some lens, s.out⟩ s.st₁ s.st₂
      s.r₁ s.r₂ rfl lensPre.checked lensPre.rel ⟨pre.typed₁, fun _ => lensPre.run₁⟩
      ⟨pre.typed₂, fun _ => lensPre.run₂⟩ pre.calls pre.ev₁ pre.ev₂
  ⟨lk.rel, lk.agree⟩

end Millipede.LabelSound
