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

/-- The labels of a call, with `true` for secret, at one instantiation of the callee's label
variables. This is data. -/
public structure CallLabels where
  /-- whether each parameter is secret, in order -/
  params : List Bool
  /-- whether the final value of each exclusive reference or slice parameter is secret, in order -/
  finals : List Bool
  /-- whether the result is secret -/
  result : Bool
  /-- whether each parameter is a slice, whose length is public -/
  slices : List Bool

/-- The labels of a call of a function with labels `labels` at the instantiation `inst`. -/
@[expose] public def _root_.Millipede.Core.FnLabels.at (labels : FnLabels) (inst : Nat → Bool) : CallLabels :=
  { params := labels.params.map (·.at inst), finals := labels.finals.map (·.at inst),
    result := labels.result.at inst, slices := labels.slices }

/-- What Core calls for an extern name. -/
@[expose] public def calleeOf : ExternName → Callee
  | .syscall number => .syscall number
  | .cfn sym => .externC sym

/-- The part of an extern call an observer sees: its name, and its words and bytes when all its
parameters are public. An extern without labels shows only its name. -/
@[expose] public def publicCall (labels : Callee → Option FnLabels) (call : ExternCall) : ExternCall :=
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
@[expose] public def answerPublic (labels : Callee → Option FnLabels) (name : ExternName) : Bool :=
  match labels (calleeOf name) with
  | some lab => !lab.result.secret
  | none => false

/-- The part of an event an observer sees. -/
@[expose] public def publicEvent (labels : Callee → Option FnLabels) (e : Event) :
    ExternCall × Option ExternAnswer :=
  (publicCall labels e.call, if answerPublic labels e.call.name then some e.answer else none)

/-- The public part of a world. -/
@[expose] public def publicTrace (labels : Callee → Option FnLabels) (w : World) :
    List (ExternCall × Option ExternAnswer) :=
  w.map (publicEvent labels)

/-- Two oracles agree on public calls: after worlds with the same public part, two calls with the
same public part get the same answer when the answer is public. -/
@[expose] public def OraclesAgree (labels : Callee → Option FnLabels) (o₁ o₂ : Oracle) : Prop :=
  ∀ (w₁ w₂ : World) (c₁ c₂ : ExternCall),
    publicTrace labels w₁ = publicTrace labels w₂ →
      publicCall labels c₁ = publicCall labels c₂ →
      answerPublic labels c₁.name = true → o₁ w₁ c₁ = o₂ w₂ c₂

/-- Two lists of values agree where the labels say public. -/
@[expose] public def PublicAgree (secret : List Bool) (vs₁ vs₂ : List Val) : Prop :=
  vs₁.length = vs₂.length ∧ ∀ k : Nat, secret[k]? = some false → vs₁[k]? = vs₂[k]?

/-- Two lists of values agree in shape where `slices` marks a slice: two arrays there have the same
length, which an observer sees even when the elements are secret. -/
@[expose] public def ShapeAgree (slices : List Bool) (vs₁ vs₂ : List Val) : Prop :=
  ∀ (k : Nat) (e₁ e₂ : List Val),
    slices[k]? = some true →
      vs₁[k]? = some (.agg e₁) → vs₂[k]? = some (.agg e₂) → e₁.length = e₂.length

end Millipede.Core.Noninterference
