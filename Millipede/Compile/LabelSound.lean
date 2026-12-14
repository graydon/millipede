module

public import Millipede.Compile.LabelCheck
public import Millipede.Compile.BorrowSound
public import Millipede.Core.Noninterference

/-!
# What the label check guarantees

`Millipede.LabelSound.Statement` is the guarantee of Core's label check: a function it accepts
noninterferes at every instantiation of its label variables. Two runs whose arguments agree on
their public parts and on the length of every slice, from worlds that agree on public events and
against oracles that give equal answers to equal public calls, give the same public events, the
same result when it is public, and the same public final values. A slice's length is so public
whatever the label of its elements. The callees are assumed to meet the same guarantee for their own
labels, to keep the world when their labels say that they do not reach it, and to give back
values without references, so the guarantee of each function rests on its callees' as its
contract does.

Because the headline theorem gives the machine exactly the source's trace of events under every
oracle, a program whose functions noninterfere has machine traces that noninterfere too.
-/

@[expose] public section

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree)

/-- A meaning, under every oracle, noninterferes for the labels `own`: two calls whose arguments
agree on the public parameters and on the lengths of the slices and hold no reference, from worlds
with the same public part and against oracles that agree on public calls, that both give back,
agree on the public part of the world after them, on the result when it is public, and on each
public final value. This is a `Prop`. -/
def Noninterferes (labels : Callee → Option FnLabels) (own : CallLabels)
    (meaning : Oracle → FnMeaning) : Prop :=
  ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult),
    OraclesAgree labels o₁ o₂ → publicTrace labels w₁ = publicTrace labels w₂ →
    PublicAgree own.params args₁ args₂ → ShapeAgree own.slices args₁ args₂ →
    (∀ v ∈ args₁, refFree v = true) →
    (∀ v ∈ args₂, refFree v = true) →
    meaning o₁ args₁ w₁ = some r₁ → meaning o₂ args₂ w₂ = some r₂ →
    publicTrace labels r₁.world = publicTrace labels r₂.world ∧
    (own.result = false → r₁.result = r₂.result) ∧ PublicAgree own.finals r₁.finals r₂.finals

/-- What the environment's functions are assumed to meet, which the guarantee of each checked
function gives in turn. This is a `Prop`. -/
structure EnvLabelled (labels : Callee → Option FnLabels) (env : Oracle → Env) : Prop where
  /-- each function noninterferes for its labels at every instantiation -/
  noninterferes : ∀ sym own, labels (.fn sym) = some own → ∀ inst,
    Noninterferes labels (own.at inst) (fun o => env o sym)
  /-- a function whose labels say that it does not reach the world keeps it -/
  keeps : ∀ sym own o args w r, labels (.fn sym) = some own → own.effectful = false →
    env o sym args w = some r → r.world = w
  /-- a function passed values without references gives back values without references -/
  refFree : ∀ sym o args w r, (∀ v ∈ args, refFree v = true) → env o sym args w = some r →
    refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true

/-- The claim, proved by `statement`: a function that Core's label check accepts at labels `own` noninterferes at
every instantiation of its label variables, in every environment whose functions meet
`EnvLabelled`. -/
def Statement : Prop :=
  ∀ (width : Width) (labels : Callee → Option FnLabels) (env : Oracle → Env) (f : Fn)
    (own : FnLabels), fnOk labels f own = .ok () → EnvLabelled labels env → ∀ inst : Nat → Bool,
    Noninterferes labels (own.at inst) (fun o => f.meaning ⟨width, env o, o⟩)

end Millipede.LabelSound
