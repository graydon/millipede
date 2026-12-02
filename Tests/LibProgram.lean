module

public import Millipede.Core.LibProgram
meta import Millipede.Core.LibProgram

@[expose] public section

/-!
# Tests for programs over a library

A library program calls `sub x y`, which is `x - y`, and `twice x`, which calls `sub` twice, by
name. Its root starts at 50, and each step applies `twice` and then subtracts 1 with `sub`, so after
`n` steps the root is `50 - 3 * n`. The closed program, whose calls carry their callees' bodies,
computes the same roots, checked by `decide` because closing runs in the kernel. The closed `init`
and `step` call nothing by name. The theorem `closed_run` gives the same equality for every oracle.

A seeded bug closes the step with a closure that drops the calls inside `twice`, so its closed body
returns its argument. The closed step then gives a different root, which the comparison catches.
-/

namespace Millipede.Tests.LibProgram

open Millipede

abbrev lit (v : UInt64) {varTypes : List Ty} : Atom varTypes .u64 := .lit v
abbrev v0 {varTypes : List Ty} {t : Ty} : Atom (t :: varTypes) t := .var .here

abbrev sig2 : FSig := ⟨[.u64, .u64], .u64, fun _ => True⟩
abbrev sig1 : FSig := ⟨[.u64], .u64, fun _ => True⟩

/-- `sub x y := x - y`, where `x` is index 0. -/
def subBody : Exp [] [.u64, .u64] .u64 := .prim .sub (.cons v0 (.cons (.var (.there .here)) .nil))

/-- `twice x := sub (sub x 1) 1`. -/
def twiceBody : Exp [sig2] [.u64] .u64 :=
  .let_ (.call .here (.cons v0 (.cons (lit 1) .nil))) (.call .here (.cons v0 (.cons (lit 1) .nil)))

/-- The library of `sub` and `twice`. -/
def lib : FLib [] [sig1, sig2] :=
  .cons (.cons .nil "sub" sig2 .nil subBody) "twice" sig1 (.cons .here .nil) twiceBody

/-- A program whose root starts at 50 and loses 3 in each step. -/
def prog : LibProgram where
  fnSigs := [sig1, sig2]
  lib := lib
  State := .u64
  init := .atom (lit 50)
  step := .let_ (.call .here (.cons v0 .nil)) (.call (.there .here) (.cons v0 (.cons (lit 1) .nil)))

/-- An oracle for the kernel's evaluation. -/
def oracle₀ : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩

example : (prog.run oracle₀ 4).root = (38 : UInt64) := rfl
example : (prog.closed.run oracle₀ 4).root = (38 : UInt64) := rfl
example (oracle : Oracle) (n : Nat) : prog.closed.run oracle n = prog.run oracle n := prog.closed_run oracle n

/-- The calls by name left in a closed term, which closing removes. -/
def callsByName : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => callsByName e₁ + callsByName e₂
  | _, _, .callB _ b _ => callsByName b
  | _, _, .call _ _ => 1
  | _, _, _ => 0

/-- The symbols of the closed step's top-level calls. -/
def callNames : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List String
  | _, _, .let_ e₁ e₂ => callNames e₁ ++ callNames e₂
  | _, _, .callB n _ _ => [n]
  | _, _, _ => []

example : callsByName prog.closed.step = 0 := rfl
example : callNames prog.closed.step = ["twice", "sub"] := rfl

/-! ## A seeded bug -/

/-- A closure whose body for `twice` has lost its calls of `sub`. -/
def badClosure : Closure [sig1, sig2] :=
  .cons "twice" (.prim .sub (.cons v0 (.cons (lit 0) .nil))) (.cons "sub" (subBody.close .nil) .nil)

/-- The step closed under the seeded bug. -/
def badStep : Exp [] [.u64] .u64 := prog.step.close badClosure

theorem badStep_val : (badStep.denote oracle₀ .nil (.cons 50 .nil) World.init).1 = (49 : UInt64) := rfl
theorem closedStep_val :
    (prog.closed.step.denote oracle₀ .nil (.cons (50 : UInt64) .nil) World.init).1 = (47 : UInt64) := rfl

example : (badStep.denote oracle₀ .nil (.cons 50 .nil) World.init).1 ≠
    (prog.closed.step.denote oracle₀ .nil (.cons (50 : UInt64) .nil) World.init).1 := by
  rw [badStep_val, closedStep_val]; decide

end Millipede.Tests.LibProgram
