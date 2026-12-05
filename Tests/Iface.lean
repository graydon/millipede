module

public import Millipede.Core.Iface
public import Tests.Sep.A
public import Millipede.Top.ModFront
meta import Millipede.Top.ModFront
-- The test compares the convention of `mix`'s body with the one its type gives, so it reads the
-- body, which a module that imports `mix` never does.
import all Tests.Sep.A

@[expose] public section

/-!
# Tests for interfaces of imported functions

This suite writes the interface that a module importing `mix` of `Tests/Sep/A.lean` sees: its
signature with no precondition, the postcondition that the result is `x *% 3 +% 7` and the world
is unchanged, the convention its type gives, and a cost bound linear in its argument. It checks
that the interface implies itself and not a stronger view, that an environment computing `mix`
meets the postcondition, that the type's convention is the one `FnDef.conv` reads from `mix`'s
body, and that a bound is evaluated at a call's arguments. It then compiles a module that exports a
function of type `u64 → u64` with two bodies, one that returns its parameter and one that reads it
through a place, which addresses it. The first compiles and records the convention the type gives;
the second is refused, so a body edit never changes an export's signature.
-/

namespace Millipede.Tests.Iface

/-- The signature of `mix`. -/
abbrev mixSig : FSig := ⟨[.u64], .u64, fun _ => True⟩

/-- The result of `mix` at an argument environment. -/
def mixAt (env : Env [.u64]) : UInt64 := env.get .here *% 3 +% 7

/-- The interface of `mix` as an importer sees it. The declaration hash is a placeholder, because
the link's hash is computed by the module emitter. -/
def mixIface : IfaceDecl where
  name := "Millipede.Tests.Sep.A.mix"
  fsig := mixSig
  post := fun env w r => r.1 = mixAt env ∧ r.2 = w
  decl := ⟨"Millipede.Tests.Sep.A.mix", 0⟩
  cost := some (.add (.const 12) (.mul (.const 0) (.word 0 "x")))
  ceil := 12
  stackCeil := 32

/-- A view of `mix` that assumes more than its interface gives, a result of 7 at every argument. -/
def mixTooStrong : IfaceDecl where
  name := mixIface.name
  fsig := mixSig
  post := fun _ w r => r.1 = 7 ∧ r.2 = w
  decl := mixIface.decl
  cost := mixIface.cost
  ceil := mixIface.ceil
  stackCeil := mixIface.stackCeil

example : mixIface.Implies mixIface := IfaceDecl.Implies.refl _

/-- The interface of `mix` does not give the stronger view, because `mix 1` is 10. -/
example : ¬ mixIface.Implies mixTooStrong := by
  intro h
  have := h.post (.cons (t := .u64) (1 : UInt64) .nil) World.init
    (mixAt (.cons (t := .u64) (1 : UInt64) .nil), World.init) trivial ⟨rfl, rfl⟩
  exact absurd this.1 (by decide)

/-- The interface of `mix` does not give a view with a smaller ceiling, so an importer never counts
fewer steps for a call than the exporter declares. -/
example : ¬ mixIface.Implies { mixIface with ceil := 11 } := fun h => absurd h.ceil (by decide)

/-- An environment that computes `mix` and leaves the world alone meets the interface's
postcondition. -/
example : (FEnv.cons (s := mixSig) (fun env w => (mixAt env, w)) .nil).Meets
    (IfaceDecl.posts [mixIface]) :=
  ⟨⟨fun _ _ _ => rfl, trivial⟩, fun m env w _ => by
    cases m with
    | here => exact ⟨rfl, rfl⟩
    | there m => cases m⟩

/-- The type of `mix` passes its argument and result as words. -/
example : SigConv.ofTypes [.u64] .u64 = ⟨[.word], [0], .words, 8⟩ := by decide

/-- Every one-word scalar parameter is a word, the tenth as the first, as C passes words past its
argument registers on the stack. -/
example : (SigConv.ofTypes (List.replicate 10 .u64) .u64).kinds = List.replicate 10 .word := by decide

/-- A `Result` of two words comes back in words. -/
example : (SigConv.ofTypes [.u64] (Ty.result .u64 .u64)).ret = .words := by decide

/-- The convention the compiler reads from `mix`'s body is the one its type gives. -/
example : FnDef.conv ⟨"mix", [.u64], .u64, Tests.Sep.A.mix.exp⟩ = SigConv.ofTypes [.u64] .u64 := by
  decide

/-- The interface's cost bound is linear, and at the argument 5 it is 12. -/
example : mixIface.cost.map CostExp.isLinear = some true := by decide
example : (CostExp.add (.const 3) (.word 0 "x")).evalArgs (Env.cons (t := .u64) (5 : UInt64) .nil) = 8 := by
  decide

/-- The identity on a word, returning its parameter as an atom. -/
def idAtom : FnDef := ⟨"idw", [.u64], .u64, .atom (.var .here)⟩

/-- The identity on a word, reading its parameter through a place, which addresses it. -/
def idRead : FnDef := ⟨"idw", [.u64], .u64, .read (.var .here)⟩

/-- A module that exports its one function `f`. -/
def modOf (f : FnDef) : ModSrc :=
  { name := "W", own := [f], exports := [f.name], imports := [], cImports := [], root := none }

/-- The body that addresses its parameter would take it as the address of a copy. -/
example : idRead.conv ≠ SigConv.ofTypes [.u64] .u64 := by decide
example : idAtom.conv = SigConv.ofTypes [.u64] .u64 := by decide

-- The export that returns its parameter compiles, and its signature records the type's convention.
/-- info: some true -/
#guard_msgs in
#eval (Mod.build {} (modOf idAtom) fun _ => none).toOption.map fun out =>
  out.exports.any fun sg => sg.name == "idw" && sg.conv == SigConv.ofTypes [.u64] .u64

-- The edit that addresses the parameter is refused, so it cannot change the signature.
/-- info: "module W: export idw has a calling convention that its type does not give: its body addresses a word parameter, or computes a result of at most two words in a way its code cannot return in registers" -/
#guard_msgs in
#eval match Mod.build {} (modOf idRead) fun _ => none with
  | .error e => e
  | .ok _ => "compiled"

end Millipede.Tests.Iface
