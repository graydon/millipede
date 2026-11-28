module

public import Millipede
meta import Millipede

@[expose] public section

/-!
# Tests for inlining calls by signature

A small library is written directly with calls by signature. Its first function `sub x y` is
`x - y`, and its second `twice x` calls `sub` twice. A term that calls `sub` with the arguments
`a, 7` is inlined from the library to `a - 7`, which has fewer nodes, a smaller static step bound
under the library's cost environment and the same value, checked by `rfl` and `decide` because
inlining runs in the kernel. A call of an import keeps its call, since the library has no body for
it, and inlining inside the library rewrites the body of `twice`.

A seeded bug, which substitutes the arguments in reverse order, gives a different value, so the
comparison of values catches it.
-/

namespace Millipede.Tests.OptLib

open Millipede Opt

abbrev lit (v : UInt64) {Γ : List Ty} : Atom Γ .u64 := .lit v
abbrev v0 {Γ : List Ty} {t : Ty} : Atom (t :: Γ) t := .var .here
abbrev v1 {Γ : List Ty} {s t : Ty} : Atom (s :: t :: Γ) t := .var (.there .here)

/-- The signature of a function of two words. -/
abbrev sig2 : FSig := ⟨[.u64, .u64], .u64, fun _ => True⟩
/-- The signature of a function of one word. -/
abbrev sig1 : FSig := ⟨[.u64], .u64, fun _ => True⟩

/-- `sub x y := x - y`, where `x` is index 0. -/
def subBody : Exp [] [.u64, .u64] .u64 := .prim .sub (.cons v0 (.cons v1 .nil))

/-- `twice x := sub (sub x 1) 1`, which calls its only callee `sub`. -/
def twiceBody : Exp [sig2] [.u64] .u64 :=
  .let_ (.call .here (.cons v0 (.cons (lit 1) .nil))) (.call .here (.cons v0 (.cons (lit 1) .nil)))

/-- The library of `sub` and `twice`, with no imports. -/
def lib : FLib [] [sig1, sig2] :=
  .cons (.cons .nil "sub" sig2 .nil subBody) "twice" sig1 (.cons .here .nil) twiceBody

/-- `sub a 7`. -/
def callIn : Exp [sig1, sig2] [.u64] .u64 := .call (.there .here) (.cons v0 (.cons (lit 7) .nil))

example : (callIn.inlineL lib).nodes = 1 := rfl
example : callIn.nodes = 1 := rfl
example (ω : Oracle) : ((callIn.inlineL lib).denote ω (lib.sem ω .nil) (.cons 20 .nil) World.init).1 = 13 :=
  rfl
theorem callIn_val (ω : Oracle) : (callIn.denote ω (lib.sem ω .nil) (.cons 20 .nil) World.init).1 = 13 :=
  rfl
example : (callIn.inlineL lib).cost X64.κ (lib.cost X64.κ .nil) .copy <
    callIn.cost X64.κ (lib.cost X64.κ .nil) .copy := by decide

/-- The steps theorem at this term, under the library's cost environment. -/
example (ω : Oracle) (hb : Hb) (env : Env [.u64]) (w : World) :
    ((callIn.inlineL lib).exec ω (lib.sem ω .nil) X64.κ (lib.cost X64.κ .nil) hb env w).steps ≤
      (callIn.exec ω (lib.sem ω .nil) X64.κ (lib.cost X64.κ .nil) hb env w).steps :=
  Exp.inlineL_steps ω .nil lib X64.κ .nil callIn hb env w

/-! ## A call of an import is not inlined -/

/-- A library over one import of signature `sig2`, whose only body is `twice`. -/
def libI : FLib [sig2] [sig1, sig2] := .cons .nil "twice" sig1 (.cons .here .nil) twiceBody

/-- `inc a 7`, a call of the import. -/
def callImp : Exp [sig1, sig2] [.u64] .u64 := .call (.there .here) (.cons v0 (.cons (lit 7) .nil))

example : callImp.inlineL libI = callImp := rfl
example : (libI.body (.there .here)).isNone = true := rfl

/-! ## Inlining inside the library -/

/-- The number of nodes of the body of `twice` in a library. -/
def twiceNodes (L : FLib [] [sig1, sig2]) : Option Nat := (L.body .here).map (·.body.nodes)

example : twiceNodes lib = some 3 := rfl
example : twiceNodes lib.inline = some 3 := rfl
/-- After inlining, `twice` calls nothing. -/
def callsLeft : {Γ : List Ty} → {t : Ty} → Exp [sig1, sig2] Γ t → Nat
  | _, _, .let_ e₁ e₂ => callsLeft e₁ + callsLeft e₂
  | _, _, .call _ _ => 1
  | _, _, _ => 0
example : (lib.inline.body .here).map (fun B => callsLeft (B.body.rename B.ρ)) = some 0 := rfl
example : (lib.body .here).map (fun B => callsLeft (B.body.rename B.ρ)) = some 2 := rfl
/-- An oracle for the kernel's evaluation. -/
def ω₀ : Oracle := ⟨fun _ _ => ⟨0, []⟩⟩
example : ((lib.inline.sem ω₀ .nil).get .here (.cons (10 : UInt64) .nil) World.init).1 = 8 := by decide
example : ((lib.sem ω₀ .nil).get .here (.cons (10 : UInt64) .nil) World.init).1 = 8 := by decide
example (ω : Oracle) : lib.inline.sem ω .nil = lib.sem ω .nil := FLib.inline_sem ω .nil lib

/-! ## A seeded bug -/

/-- `Args` in reverse order, which `inlineBad` substitutes for the parameters. -/
def swap2 {Γ : List Ty} : Args Γ [.u64, .u64] → Args Γ [.u64, .u64]
  | .cons a (.cons b .nil) => .cons b (.cons a .nil)

/-- The inlining of `callIn` with its arguments swapped. -/
def inlineBad : Exp [sig1, sig2] [.u64] .u64 :=
  (inlineCall lib (.there .here) (swap2 (.cons v0 (.cons (lit 7) .nil)))).getD callIn

theorem inlineBad_val (ω : Oracle) :
    (inlineBad.denote ω (lib.sem ω .nil) (.cons 20 .nil) World.init).1 = 7 - 20 := rfl

example (ω : Oracle) : (inlineBad.denote ω (lib.sem ω .nil) (.cons 20 .nil) World.init).1 ≠
    (callIn.denote ω (lib.sem ω .nil) (.cons 20 .nil) World.init).1 := by
  rw [inlineBad_val, callIn_val]; decide

end Millipede.Tests.OptLib
