module

public import Millipede.Core.Sem

/-!
# What an observer of a run sees

Noninterference says that what an observer that sees only public values learns of a run does not
depend on the run's secret inputs. This file says what such an observer sees, for the two labels
public and secret: of each event of the world, the extern's name, its words and bytes when all its
parameters are public, and its answer when its result is public. The observer also sees the length
of every slice a function is passed, whatever the label of its elements, as it sees the length of
a TLS record. `Millipede.Compile.LabelSound` states and proves that the functions Core's label check
accepts noninterfere.
-/

namespace Millipede.Core.Noninterference

mutual
/-- Whether two values agree where `tree` says public: at a leaf, equal when not secret; at a
node whose fields are not all secret, equal on every public field when both are aggregates, and
equal otherwise. This is a `Prop`. -/
@[expose]
public def ValAgree : LabelTree → Val → Val → Prop
  | .leaf s, v₁, v₂ => s = false → v₁ = v₂
  | .node s fs, v₁, v₂ =>
    LabelTree.allSecret (.node s fs) = false →
      match v₁, v₂ with
      | .agg es₁, .agg es₂ => ValAgreeList fs es₁ es₂
      | _, _ => v₁ = v₂
/-- Pointwise agreement of aggregate fields against a list of field label trees. -/
@[expose]
public def ValAgreeList : List LabelTree → List Val → List Val → Prop
  | [], es₁, es₂ => es₁ = es₂
  | f :: fs, e₁ :: es₁, e₂ :: es₂ => ValAgree f e₁ e₂ ∧ ValAgreeList fs es₁ es₂
  | _ :: _, es₁, es₂ => es₁ = es₂
end

/-- The labels of a call, with per-field trees, at one instantiation of the callee's label
variables. This is data. -/
public structure CallLabels where
  /-- label tree of each parameter, in order -/
  params : List LabelTree
  /-- label tree of the final value of each exclusive reference or slice parameter, in order -/
  finals : List LabelTree
  /-- label tree of the result -/
  result : LabelTree
  /-- whether each parameter is a slice, whose length is public -/
  slices : List Bool

/-- The labels of a call of a function with labels `labels` at the instantiation `inst`. -/
@[expose]
public def _root_.Millipede.Core.FnLabels.at (labels : FnLabels) (inst : Nat → Bool) : CallLabels :=
  { params := labels.paramTreesList.map (·.at inst),
    finals := labels.finalTreesList.map (·.at inst), result := labels.resTree.at inst,
    slices := labels.slices }

/-- What Core calls for an extern name. -/
@[expose]
public def calleeOf : ExternName → Callee
  | .syscall number => .syscall number
  | .cfn sym => .externC sym

/-- The part of an extern call an observer sees: its name, and its words and bytes when all its
parameters are public. An extern without labels shows only its name. -/
@[expose]
public def publicCall (labels : Callee → Option FnLabels) (call : ExternCall) : ExternCall :=
  match labels (calleeOf call.name) with
  | some lab =>
    if lab.params.any (·.secret) then
      { call with
        args := [], bytesIn := [] }
    else call
  | none =>
    { call with
      args := [], bytesIn := [] }

/-- Whether an observer sees the answer of a call of the extern `name`: when its result is
public. -/
@[expose]
public def answerPublic (labels : Callee → Option FnLabels) (name : ExternName) : Bool :=
  match labels (calleeOf name) with
  | some lab => !lab.result.secret
  | none => false

/-- The part of an event an observer sees. -/
@[expose]
public def publicEvent (labels : Callee → Option FnLabels) (e : Event) :
    ExternCall × Option ExternAnswer :=
  (publicCall labels e.call, if answerPublic labels e.call.name then some e.answer else none)

/-- The public part of a world. -/
@[expose]
public def publicTrace (labels : Callee → Option FnLabels) (w : World) :
    List (ExternCall × Option ExternAnswer) :=
  w.map (publicEvent labels)

/-- Two oracles agree on public calls: after worlds with the same public part, two calls with the
same public part get the same answer when the answer is public. -/
@[expose]
public def OraclesAgree (labels : Callee → Option FnLabels) (o₁ o₂ : Oracle) : Prop :=
  ∀ (w₁ w₂ : World) (c₁ c₂ : ExternCall),
    publicTrace labels w₁ = publicTrace labels w₂ →
      publicCall labels c₁ = publicCall labels c₂ →
      answerPublic labels c₁.name = true → o₁ w₁ c₁ = o₂ w₂ c₂

/-- Two lists of values agree where the label trees say public. -/
@[expose]
public def PublicAgree (trees : List LabelTree) (vs₁ vs₂ : List Val) : Prop :=
  vs₁.length = vs₂.length ∧
    ∀ k : Nat,
      ∀ t, trees[k]? = some t → ∀ v₁ v₂, vs₁[k]? = some v₁ → vs₂[k]? = some v₂ → ValAgree t v₁ v₂

/-- Two lists of values agree in shape where `slices` marks a slice: two arrays there have the same
length, which an observer sees even when the elements are secret. -/
@[expose]
public def ShapeAgree (slices : List Bool) (vs₁ vs₂ : List Val) : Prop :=
  ∀ (k : Nat) (e₁ e₂ : List Val),
    slices[k]? = some true →
      vs₁[k]? = some (.agg e₁) → vs₂[k]? = some (.agg e₂) → e₁.length = e₂.length

end Millipede.Core.Noninterference
