module

public import Millipede.Opt.Calls
meta import Millipede.Opt.Calls

@[expose] public section

/-!
# Tests for imported callees under the optimiser

A term calls `imp`, which it imports, and `loc`, which it does not, each with the body
`let x := 2 + 3; if x < 9 then x * x else 0`. The passes given `imp` as an import fold the body
at the call of `loc` to one node and leave the body at the call of `imp` as it is. With no
imports, both bodies are folded, as before.
-/

namespace Millipede.Tests.OptImports

open Millipede Opt

/-- The number of nodes of a term, callee bodies included. -/
def nodes : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .ite _ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .callB _ b _ => 1 + nodes b
  | _, _, .match_ _ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .loop _ _ _ c b k => 1 + nodes c + nodes b + nodes k
  | _, _, _ => 1

/-- `let x := 2 + 3; if x < 9 then x * x else 0`, which `fold` makes `25`. -/
def body : Exp [] [] .u64 :=
  .let_ (.prim .add (.cons (.lit 2) (.cons (.lit 3) .nil)))
    (.let_ (.prim .ult (.cons (.var .here) (.cons (.lit 9) .nil)))
      (.ite (.var .here) (.prim .mul (.cons (.var (.there .here)) (.cons (.var (.there .here)) .nil)))
        (.atom (.lit 0))))

/-- `imp() + loc()`, each callee with the body `body`. -/
def twoCalls : Exp [] [] .u64 :=
  .let_ (.callB "imp" body .nil)
    (.let_ (.callB "loc" body .nil)
      (.prim .add (.cons (.var (.there .here)) (.cons (.var .here) .nil))))

/-- Each call site's name and the number of nodes of its body after the registered passes, which
leave the callees `nl` called and the bodies of `imports` as they are. -/
def sites (nl imports : List String) : List (String × Nat) :=
  (((registry nl imports).foldl (fun e P => P.run e) twoCalls).calls).map fun f => (f.name, nodes f.body)

example : nodes body = 7 := by decide

/-- With `imp` imported, its body stays as it is and `loc`'s is folded to one node. -/
example : sites ["imp", "loc"] ["imp"] = [("imp", 7), ("loc", 1)] := by decide

/-- With no imports, both bodies are folded. -/
example : sites ["imp", "loc"] [] = [("imp", 1), ("loc", 1)] := by decide

/-- `fold` alone, with `imp` imported. -/
example : (((foldPassO ["imp"]).run twoCalls).calls.map fun f => (f.name, nodes f.body)) =
    [("imp", 7), ("loc", 1)] := by decide

/-- With `imp` imported and `loc` not kept from the inliner, `loc` is inlined and `imp` keeps its
call and its body. -/
example : sites ["imp"] ["imp"] = [("imp", 7)] := by decide

end Millipede.Tests.OptImports
