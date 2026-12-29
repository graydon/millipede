module

public import Millipede.Core.Sem

/-!
# Contracts, safety and realisation

A contract is a function's precondition, `requires`, and postcondition, `ensures`. The proofs
about a function see each callee only through its signature and contract, which together form
the callee's spec, and they hold for every environment whose functions meet their specs. That
is how a caller's proof never unfolds a callee.

`Fn.Safe` says that a function never gets stuck when its precondition holds, so every obligation
of its body is met, the preconditions of its callees among them. `Fn.Satisfies` says that what it
gives back meets its postcondition, and `Fn.Typed` that it gives back values of its result and
parameter types. These three are what `mp def` proves of a function. `Fn.realizes_of` combines
them into `Fn.Realizes`, the statement that the function's meaning meets its own spec, which is
the premise the specs of its callers need.

An environment that is chosen to be stuck outside every precondition still meets the specs, and
safety holds for it too. So a safe caller calls each callee only where the callee's precondition
holds, without any separate check in the semantics.
-/

namespace Millipede.Core

/-- What a call passes for an argument of a parameter type: the value of the target type for a
reference, an array of elements for a slice, and a value of the type itself otherwise. -/
@[expose]
public def Ty.admitsPassed (width : Width) : Ty → Val → Bool
  | .ref _ target, v => target.admits width v
  | .slice _ elem, v =>
    match v with
    | .agg elems => elems.all (elem.admits width)
    | _ => false
  | ty, v => ty.admits width v

/-- Whether argument values are what a call passes for parameters of these types. -/
@[expose]
public def admitsArgList (width : Width) : List Ty → List Val → Bool
  | [], [] => true
  | ty :: tys, v :: vs => ty.admitsPassed width v && admitsArgList width tys vs
  | [], _ :: _ | _ :: _, [] => false

/-- Whether final values are what a call gives back for the exclusive parameters among these
types with these arguments: each is of the parameter's type, and a slice keeps its length. -/
@[expose]
public def admitsFinalList (width : Width) : List Ty → List Val → List Val → Bool
  | [], _, finals => finals.isEmpty
  | ty :: tys, v :: vs, finals =>
    if ty.isExclusive then
      match finals with
      | final :: rest =>
        let sameLength :=
          match ty, v, final with
          | .slice _ _, .agg elems, .agg elems' => elems.length == elems'.length
          | .slice _ _, _, _ => false
          | _, _, _ => true
        ty.admitsPassed width final && sameLength && admitsFinalList width tys vs rest
      | [] => false
    else admitsFinalList width tys vs finals
  | _ :: _, [], _ => false

/-- Whether arguments fit a signature. -/
@[expose]
public def Sig.admitsArgs (sig : Sig) (width : Width) (args : List Val) : Bool :=
  admitsArgList width sig.params args

/-- Whether what a call gives back fits a signature, given the arguments: the result is of the
result type and the final values fit the exclusive parameters. -/
@[expose]
public def Sig.admitsResult (sig : Sig) (width : Width) (args : List Val) (r : CallResult) : Bool :=
  sig.result.admits width r.result && admitsFinalList width sig.params args r.finals

/-- A function's contract. This is proof-only: both fields are propositions. -/
public structure Contract where
  /-- the precondition, over the width of a word and the argument values -/
  requires : Width → List Val → Prop
  /-- the postcondition, over the width of a word, the argument values, the world before the
  call and what the call gives back -/
  ensures : Width → List Val → World → CallResult → Prop

/-- The contract that requires nothing and promises nothing. -/
@[expose]
public def Contract.trivial : Contract :=
  ⟨fun _ _ => True, fun _ _ _ _ => True⟩

/-- What a caller knows of a function: its signature, which is data, and its contract, which is
proof-only. -/
public structure Spec where
  /-- the signature -/
  sig : Sig
  /-- the contract -/
  contract : Contract

/-- The specs of the functions a term may call, by symbol, and `none` for a symbol with no
spec. -/
public abbrev Specs :=
  String → Option Spec

/-- A function meaning meets a spec: on well-typed arguments that meet the precondition, it is not
stuck, and what it gives back is well typed and meets the postcondition. -/
@[expose]
public def Spec.Holds (spec : Spec) (width : Width) (meaning : FnMeaning) : Prop :=
  ∀ (args : List Val) (world : World),
    spec.sig.admitsArgs width args = true →
      spec.contract.requires width args →
      ∃ r,
        meaning args world = some r ∧
          spec.sig.admitsResult width args r = true ∧ spec.contract.ensures width args world r

/-- Every function of an environment that has a spec meets it. -/
@[expose]
public def Env.Meets (env : Env) (width : Width) (specs : Specs) : Prop :=
  ∀ (sym : String) (spec : Spec), specs sym = some spec → spec.Holds width (env sym)

/-- What every property of a function quantifies over: an environment that meets the callees'
specs, an oracle, and well-typed arguments that meet the precondition. This is proof-only
evidence, apart from the data it is about. -/
public structure Fn.Setting (width : Width) (specs : Specs) (spec : Spec) where
  /-- the meanings of the callees -/
  env : Env
  /-- the oracle that answers extern calls -/
  oracle : Oracle
  /-- the callees meet their specs -/
  meets : env.Meets width specs
  /-- the arguments -/
  args : List Val
  /-- the world before the call -/
  world : World
  /-- the arguments fit the signature -/
  admits : spec.sig.admitsArgs width args = true
  /-- the arguments meet the precondition -/
  requires : spec.contract.requires width args

/-- The context of a setting. -/
@[expose]
public def Fn.Setting.ctx {width : Width} {specs : Specs} {spec : Spec}
    (setting : Fn.Setting width specs spec) : Ctx :=
  ⟨width, setting.env, setting.oracle⟩

/-- A function is safe: in every setting, its meaning is not stuck. This is the statement of its
obligations, which `mp def` proves as `f.SafeGoal`. -/
@[expose]
public def Fn.Safe (f : Fn) (width : Width) (specs : Specs) (spec : Spec) : Prop :=
  ∀ setting : Fn.Setting width specs spec, f.meaning setting.ctx setting.args setting.world ≠ none

/-- A function satisfies its contract: in every setting, whatever it gives back meets the
postcondition. -/
@[expose]
public def Fn.Satisfies (f : Fn) (width : Width) (specs : Specs) (spec : Spec) : Prop :=
  ∀ (setting : Fn.Setting width specs spec) (r : CallResult),
    f.meaning setting.ctx setting.args setting.world = some r →
      spec.contract.ensures width setting.args setting.world r

/-- A function gives back values of its types: in every setting, whatever it gives back fits its
signature. -/
@[expose]
public def Fn.Typed (f : Fn) (width : Width) (specs : Specs) (spec : Spec) : Prop :=
  ∀ (setting : Fn.Setting width specs spec) (r : CallResult),
    f.meaning setting.ctx setting.args setting.world = some r →
      spec.sig.admitsResult width setting.args r = true

/-- A function realises its spec: in every environment that meets the callees' specs, and for
every oracle, its meaning meets its own spec. -/
@[expose]
public def Fn.Realizes (f : Fn) (width : Width) (specs : Specs) (spec : Spec) : Prop :=
  ∀ (env : Env) (oracle : Oracle),
    env.Meets width specs → spec.Holds width (f.meaning ⟨width, env, oracle⟩)

/-- A function that is safe, satisfies its contract and gives back values of its types realises
its spec. The proof builds the setting from the arguments and applies each property to it. -/
-- readability-allow: binders (public API constructed via mkAppN in Millipede/Meta/Unit.lean)
public theorem Fn.realizes_of {f : Fn} {width : Width} {specs : Specs} {spec : Spec}
    (safe : f.Safe width specs spec) (satisfies : f.Satisfies width specs spec)
    (typed : f.Typed width specs spec) : f.Realizes width specs spec := by
  intro env oracle meets args world admits requires
  let setting : Fn.Setting width specs spec := ⟨env, oracle, meets, args, world, admits, requires⟩
  show ∃ r, f.meaning setting.ctx args world = some r ∧ _
  rcases h : f.meaning setting.ctx args world with _ | r
  · exact absurd h (safe setting)
  · exact ⟨r, rfl, typed setting r h, satisfies setting r h⟩

end Millipede.Core
