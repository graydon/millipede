module

public import Millipede.Compile.LabelCheck
public import Millipede.Compile.BorrowSound
public import Millipede.Compile.TypeSoundVisits
public import Millipede.Core.Noninterference

/-!
# What the label check guarantees

`Millipede.LabelSound.Statement` is the guarantee of Core's label check: a function it accepts
and whose types and borrows pass the checks noninterferes at every instantiation of its label
variables. Two runs whose arguments fit the parameter types and agree on their public parts and on
the length of every slice, from worlds that agree on public events and against oracles that give
equal answers to equal public calls, give the same public events, the same result when it is
public, and the same public final values. Every slice's length is public whatever the label of its
elements. The callees are assumed to meet the same guarantee and to give back what fits their
signatures at each call site's signature, to keep the world when their labels say that they do not
reach it, and to give back values without references, so the guarantee of each function rests on
its callees' as its contract does.

Because the headline theorem gives the machine exactly the source's trace of events under every
oracle, a program whose functions noninterfere has machine traces that noninterfere too.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (refFree)
open Millipede.TypeSound (Each PassedFits MeaningFits)

/-- A meaning, under every oracle, noninterferes for the parameter types `params` and the labels
`own`: two calls whose arguments fit `params` and agree on the public parameters and on the lengths
of the slices, from worlds with the same public part and against oracles that agree on public
calls, that both give back, agree on the public part of the world after them, on the result when it
is public, and on each public final value. This is a `Prop`. -/
@[expose] public def Noninterferes (labels : Callee → Option FnLabels) (params : List Ty) (own : CallLabels)
    (meaning : Oracle → FnMeaning) (width : Width := .w64) : Prop :=
  ∀ (o₁ o₂ : Oracle) (args₁ args₂ : List Val) (w₁ w₂ : World) (r₁ r₂ : CallResult),
    OraclesAgree labels o₁ o₂ →
      publicTrace labels w₁ = publicTrace labels w₂ →
      PublicAgree own.params args₁ args₂ →
      ShapeAgree own.slices args₁ args₂ →
      Each (PassedFits · · width) params args₁ →
      Each (PassedFits · · width) params args₂ →
      meaning o₁ args₁ w₁ = some r₁ →
      meaning o₂ args₂ w₂ = some r₂ →
      publicTrace labels r₁.world = publicTrace labels r₂.world ∧
        (own.result = false → r₁.result = r₂.result) ∧ PublicAgree own.finals r₁.finals r₂.finals

/-- What the environment's functions are assumed to meet beyond their call sites' signatures: pure
callees keep the world, and every callee gives back values without references when passed none. This
is a `Prop`. -/
public structure EnvLabelled (labels : Callee → Option FnLabels) (env : Oracle → Env) : Prop where
  /-- a function whose labels say that it does not reach the world keeps it -/
  keeps :
    ∀ sym own o args w r,
      labels (.fn sym) = some own → own.effectful = false → env o sym args w = some r → r.world = w
  /-- a function passed values without references gives back values without references -/
  refFree :
    ∀ sym o args w r,
      (∀ v ∈ args, refFree v = true) →
        env o sym args w = some r → refFree r.result = true ∧ ∀ v ∈ r.finals, refFree v = true

/-- What the label guarantee of a function assumes of the function and its callees. This is
proof-only evidence. -/
public structure Premises (labels : Callee → Option FnLabels) (env : Oracle → Env) (f : Fn)
    (own : FnLabels) : Prop where
  /-- the function passes Core's label check at `own` -/
  labelled : fnOk labels f own = .ok ()
  /-- its types and signature pass the checks with 64-bit words -/
  checked : Check.fn .w64 (Lower.callSites f.body) f = .ok ()
  /-- its linearity and borrows pass the checks -/
  borrowed : Borrow.fn .w64 f = .ok ()
  /-- the environment keeps the world for pure callees and gives back values without references -/
  envOk : EnvLabelled labels env
  /-- each function it calls noninterferes for its labels at the call site's signature -/
  callees :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites f.body →
        ∀ own',
          labels (.fn sym) = some own' →
            ∀ inst, Noninterferes labels sig.params (own'.at inst) (fun o => env o sym)
  /-- each function it calls gives back what fits the call site's signature -/
  fits : ∀ sym sig, (sym, sig) ∈ Lower.callSites f.body → ∀ o, MeaningFits sig (env o sym)

/-- The claim, proved by `statement`: a function that Core's label check accepts and whose types
and borrows pass the checks noninterferes at every instantiation of its label variables, under the
premises of `Premises`. -/
@[expose] public def Statement : Prop :=
  ∀ (labels : Callee → Option FnLabels) (env : Oracle → Env) (f : Fn) (own : FnLabels),
    Premises labels env f own →
      ∀ inst : Nat → Bool,
        Noninterferes labels f.sig.params (own.at inst) (fun o => f.meaning ⟨.w64, env o, o⟩)

end Millipede.LabelSound
