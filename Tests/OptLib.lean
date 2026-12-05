module

public import Millipede
meta import Millipede

@[expose] public section

/-!
# Tests for inlining calls by signature

A small library is written directly with calls by signature. It imports `sub x y`, which is
`x - y` and whose interface carries that body, and its one function `twice x` calls `sub` twice. A
term that calls `sub` with the arguments `a, 7` is inlined from the imports' table to `a - 7`, which
has the same value under a meaning of `sub` that is its body's. A call with no body in the table,
an own function's or an import's without an inline body, keeps its call. Optimising the library
rewrites the body of `twice` so that it calls nothing.

A seeded bug, which substitutes the arguments in reverse order, gives a different value, so the
comparison of values catches it.
-/

namespace Millipede.Tests.OptLib

open Millipede Opt

abbrev lit (v : UInt64) {varTypes : List Ty} : Atom varTypes .u64 := .lit v
abbrev v0 {varTypes : List Ty} {t : Ty} : Atom (t :: varTypes) t := .var .here
abbrev v1 {varTypes : List Ty} {s t : Ty} : Atom (s :: t :: varTypes) t := .var (.there .here)

/-- The signature of a function of two words. -/
abbrev sig2 : FSig := ⟨[.u64, .u64], .u64, fun _ => True⟩
/-- The signature of a function of one word. -/
abbrev sig1 : FSig := ⟨[.u64], .u64, fun _ => True⟩

/-- `sub x y := x - y`, where `x` is index 0. -/
def subBody : Exp [] [.u64, .u64] .u64 := .prim .sub (.cons v0 (.cons v1 .nil))

/-- `twice x := sub (sub x 1) 1`, which calls its only callee `sub`. -/
def twiceBody : Exp [sig2] [.u64] .u64 :=
  .let_ (.call .here (.cons v0 (.cons (lit 1) .nil))) (.call .here (.cons v0 (.cons (lit 1) .nil)))

/-- The library of `twice` over the import `sub`. -/
def lib : FLib [sig2] [sig1, sig2] := .cons .nil "twice" sig1 (.cons .here .nil) twiceBody

/-- The imports' table, which gives `sub` its body. -/
def subTable : InlTable [sig2] := InlTable.ofList [⟨.here, ⟨[], .nil, subBody⟩⟩]

/-- The table of all of the library's functions. -/
abbrev table : InlTable [sig1, sig2] := lib.inlTable subTable

/-- The meaning of the import that its body has. -/
def subSem (oracle : Oracle) : FEnv [sig2] := .cons (fun env w => subBody.denote oracle .nil env w) .nil

/-- `sub a 7`. -/
def callIn : Exp [sig1, sig2] [.u64] .u64 := .call (.there .here) (.cons v0 (.cons (lit 7) .nil))

example : callIn.inlineL table = .prim .sub (.cons v0 (.cons (lit 7) .nil)) := rfl
example (oracle : Oracle) :
    ((callIn.inlineL table).denote oracle (lib.sem oracle (subSem oracle)) (.cons 20 .nil) World.init).1 = 13 := rfl
theorem callIn_val (oracle : Oracle) :
    (callIn.denote oracle (lib.sem oracle (subSem oracle)) (.cons 20 .nil) World.init).1 = 13 := rfl

/-! ## Calls without an inline body -/

/-- `twice a`, a call of the library's own function. -/
def callTwice : Exp [sig1, sig2] [.u64] .u64 := .call .here (.cons v0 .nil)

example : callTwice.inlineL table = callTwice := rfl
example : callIn.inlineL (lib.inlTable InlTable.none) = callIn := rfl

/-! ## Inlining inside the library -/

/-- The number of calls of a term. -/
def callsLeft : {varTypes : List Ty} → {t : Ty} → Exp [sig1, sig2] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => callsLeft e₁ + callsLeft e₂
  | _, _, .call _ _ => 1
  | _, _, _ => 0

/-- The optimiser that only inlines. -/
def inlineOnly : LibOpt := ⟨[], 0, true⟩

example : ((lib.optimize inlineOnly subTable).body .here).map (fun B => callsLeft (B.body.rename B.fnRen)) = some 0 := rfl
example : (lib.body .here).map (fun B => callsLeft (B.body.rename B.fnRen)) = some 2 := rfl
/-- An oracle for the kernel's evaluation. -/
def oracle₀ : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩
example : (((lib.optimize inlineOnly subTable).sem oracle₀ (subSem oracle₀)).get .here (.cons (10 : UInt64) .nil)
    World.init).1 = 8 := by decide
example : ((lib.sem oracle₀ (subSem oracle₀)).get .here (.cons (10 : UInt64) .nil) World.init).1 = 8 := by decide

/-! ## A seeded bug -/

/-- `Args` in reverse order, which `inlineBad` substitutes for the parameters. -/
def swap2 {varTypes : List Ty} : Args varTypes [.u64, .u64] → Args varTypes [.u64, .u64]
  | .cons a (.cons b .nil) => .cons b (.cons a .nil)

/-- The inlining of `callIn` with its arguments swapped. -/
def inlineBad : Exp [sig1, sig2] [.u64] .u64 :=
  (inlineCall table (.there .here) (swap2 (.cons v0 (.cons (lit 7) .nil)))).getD callIn

theorem inlineBad_val (oracle : Oracle) :
    (inlineBad.denote oracle (lib.sem oracle (subSem oracle)) (.cons 20 .nil) World.init).1 = 7 - 20 := rfl

example (oracle : Oracle) : (inlineBad.denote oracle (lib.sem oracle (subSem oracle)) (.cons 20 .nil) World.init).1 ≠
    (callIn.denote oracle (lib.sem oracle (subSem oracle)) (.cons 20 .nil) World.init).1 := by
  rw [inlineBad_val, callIn_val]; decide

end Millipede.Tests.OptLib
