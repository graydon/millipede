module

public import Millipede
public import Millipede.Meta.EmitMod
public import Millipede.Top.BuildOne
meta import Millipede
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.BuildOne

@[expose] public section

/-!
# Tests for the short circuit of `||` and `&&`

The token-character test below is a chain of strict `||` and `&&` of byte comparisons. After
`shortc` it has no `or` or `and` primitive left, and every byte gives the same result as before
with at most the same steps under the x64 cost model. Operands bound by `let`s before the
operators move into the arms that read them, so the first operand that decides the result stops
the evaluation. Its static step bound does not grow under
the cost models of the three backends, which `scCostOk` admits, while a cost model with an
expensive conditional switches the pass off. A program that calls the test compiles with the
passes on and no fallback on x64 and arm64.

A seeded bug, which swaps the arms of each conditional that the rewrite of `||` makes, gives a
different result on some byte, so the comparison of results catches it.
-/

namespace Millipede.Tests.ShortC

open Millipede Opt

/-- The `or` and `and` primitives of a term, without entering callee bodies. -/
def boolOps : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => boolOps e₁ + boolOps e₂
  | _, _, .ite _ e₁ e₂ => boolOps e₁ + boolOps e₂
  | _, _, .prim .or _ => 1
  | _, _, .prim .and _ => 1
  | _, _, _ => 0

/-- The conditionals of a term, without entering callee bodies. -/
def ites : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => ites e₁ + ites e₂
  | _, _, .ite _ e₁ e₂ => 1 + ites e₁ + ites e₂
  | _, _, _ => 0

set_option mp.autoSafe false

mp def tchar (c : UInt8) : Bool :=
  ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') ||
  c == '!' || ('#' <= c && c <= '\'') || c == '*' || c == '|' || c == '~'

def histOracle : Oracle := ⟨fun h _ => ⟨UInt64.ofNat h.length + 5, [], 0⟩⟩

/-- The value of a term of one byte parameter on `c`. -/
def run (e : Exp [] [.u8] .bool) (c : Nat) : Bool := (e.denote histOracle .nil (.cons c.toUInt8 .nil) World.init).1

/-- The steps of a term of one byte parameter on `c` under `costModel`. -/
def steps (costModel : CostModel) (e : Exp [] [.u8] .bool) (c : Nat) : Nat :=
  (e.exec histOracle .nil costModel .nil .copy (.cons c.toUInt8 .nil) World.init).steps

def opt : Exp [] [.u8] .bool := scPass.run tchar.exp

#guard boolOps tchar.exp == 11 && ites tchar.exp == 0
#guard boolOps opt == 0 && ites opt == 11
#guard (List.range 256).all fun c => run opt c == run tchar.exp c
#guard (List.range 256).all fun c => steps X64.costModel opt c ≤ steps X64.costModel tchar.exp c
#guard (List.range 256).any fun c => steps X64.costModel opt c < steps X64.costModel tchar.exp c
#guard opt.cost X64.costModel .nil .copy ≤ tchar.exp.cost X64.costModel .nil .copy

/-! ## Operands bound before the operator -/

/-- The operands of `a || (b && d)` bound by `let`s before the operators, which `shortc` moves into
the arms that read them. -/
mp def pick (c : UInt8) : Bool :=
  let a := c == 1
  let b := c == 2
  let d := c == 3
  a || (b && d)

def optPick : Exp [] [.u8] .bool := scPass.run pick.exp

#guard boolOps pick.exp == 2 && boolOps optPick == 0 && ites optPick == 2
#guard (List.range 256).all fun c => run optPick c == run pick.exp c
#guard steps X64.costModel optPick 1 < steps X64.costModel optPick 2

/-! ## The cost models -/

#guard scCostOk X64.costModel && scCostOk (CostModel.const 1)

/-- A cost model whose conditional costs more than a `let` and a primitive. -/
def iteCostModel : CostModel := { X64.costModel with ite := X64.costModel.let_ + X64.costModel.prim + 1 }

#guard !scCostOk iteCostModel
#guard (Config.all.passesAt X64.costModel).map (·.name) == ["inline", "fold", "dce", "strength", "shortc"]
#guard (Config.all.passesAt iteCostModel).map (·.name) == ["inline", "fold", "dce", "strength"]
#guard (Config.all.off "strength").passes.map (·.name) == ["inline", "fold", "dce"]

/-! ## A program -/

mp extern noreturn "exit" scExit (code : UInt64) : UInt64

mp def scInit : UInt64 := 0

mp def scStep (r : &mut UInt64) : Unit := do
  if tchar (r.toUInt8) then
    r := r +% 1
  else
    let _x := scExit r
    ()

mp program scProg (root : UInt64) init scInit step scStep

#guard (Mod.buildSrc { opt := Opt.Config.all, fallback := false } (mp_lib_src% scProg)).toBool

/-! ## A seeded bug -/

/-- Swaps the arms of a conditional whose first arm is a literal, which in the rewritten test is
the rewrite of `||` with its arms in the wrong order. -/
def swapOr : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | _, _, .let_ e₁ e₂ => .let_ (swapOr e₁) (swapOr e₂)
  | _, _, .ite c (.atom (.lit v)) e₂ => .ite c (swapOr e₂) (.atom (.lit v))
  | _, _, .ite c e₁ e₂ => .ite c (swapOr e₁) (swapOr e₂)
  | _, _, e => e

#guard !((List.range 256).all fun c => run (swapOr opt) c == run tchar.exp c)

end Millipede.Tests.ShortC
