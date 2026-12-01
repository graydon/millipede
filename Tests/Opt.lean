module

public import Millipede
meta import Millipede

@[expose] public section

/-!
# Tests for the optimisation passes on Core

Each pass is run on a small term, and the result has fewer nodes, a lower cost under the targets'
cost models, and the same value, checked by `rfl` because the passes run in the kernel. The
passes' laws are theorems, and `scripts/check/opt-compare.sh` compares optimised and unoptimised images
over the whole differential suite. The suite also checks the switches that select the passes,
and that the soundness theorem holds for every configuration of them.
-/

namespace Millipede.Tests.Opt

open Millipede Opt

/-- The number of nodes of a term, callee bodies included. -/
def nodes : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .ite _ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .callB _ b _ => 1 + nodes b
  | _, _, .match_ _ e₁ e₂ => 1 + nodes e₁ + nodes e₂
  | _, _, .loop _ _ _ c b k => 1 + nodes c + nodes b + nodes k
  | _, _, _ => 1

abbrev lit (v : UInt64) {varTypes : List Ty} : Atom varTypes .u64 := .lit v
abbrev v0 {varTypes : List Ty} {t : Ty} : Atom (t :: varTypes) t := .var .here
abbrev v1 {varTypes : List Ty} {s t : Ty} : Atom (s :: t :: varTypes) t := .var (.there .here)

/-! ## `fold`: `let x := 2 + 3; if x < 9 then x * x else 0` is `25` -/

def foldIn : Exp [] [] .u64 :=
  .let_ (.prim .add (.cons (lit 2) (.cons (lit 3) .nil)))
    (.let_ (.prim .ult (.cons v0 (.cons (lit 9) .nil)))
      (.ite v0 (.prim .mul (.cons v1 (.cons v1 .nil))) (.atom (lit 0))))

example : nodes (foldPass.run foldIn) = 1 := by decide
example : nodes foldIn = 7 := by decide
example (oracle : Oracle) : ((foldPass.run foldIn).denote oracle .nil .nil World.init).1 = 25 := rfl
example : (foldPass.run foldIn).cost X64.costModel .nil .copy < foldIn.cost X64.costModel .nil .copy := by decide
example : (foldPass.run foldIn).cost A64.costModel .nil .copy < foldIn.cost A64.costModel .nil .copy := by decide

/-- Whether the term is a `let` of a primitive. -/
def primLet : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Bool
  | _, _, .let_ (.prim _ _) _ => true
  | _, _, _ => false

/-- A constant whose variable is later written cannot be substituted, so `fold` keeps its `let`
as it is, since a `let` of the literal can take more steps than the primitive. -/
def foldKeep : Exp [] [] .u64 :=
  .let_ (.prim .add (.cons (lit 2) (.cons (lit 3) .nil))) (.assign (.var .here) (lit 7) (.atom v0))

example : primLet (foldPass.run foldKeep) = true := by decide
example : (foldPass.run foldKeep).cost X64.costModel .nil .copy ≤ foldKeep.cost X64.costModel .nil .copy := by decide

/-! ## `dce`: an unused pure `let` goes; an extern call stays -/

def dceIn : Exp [] [.u64] .u64 :=
  .let_ (.prim .mul (.cons v0 (.cons v0 .nil)))
    (.let_ (.ext ExtSig.exit (.word v1 .nil)) (.atom (.var (.there (.there .here)))))

example : nodes (dcePass.run dceIn) = 3 := rfl
example : nodes dceIn = 5 := rfl

/-! ## `inline`: a call of `x + y` with arguments `a, 7` is `a + 7` -/

def addBody : Exp [] [.u64, .u64] .u64 := .prim .add (.cons v0 (.cons v1 .nil))

def inlineIn : Exp [] [.u64] .u64 := .callB "add" addBody (.cons v0 (.cons (lit 7) .nil))

example : nodes ((inlinePass []).run inlineIn) = 1 := rfl
example (oracle : Oracle) : (((inlinePass []).run inlineIn).denote oracle .nil (.cons 5 .nil) World.init).1 = 12 := rfl
example : ((inlinePass []).run inlineIn).cost X64.costModel .nil .copy < inlineIn.cost X64.costModel .nil .copy := by decide

/-- A callee that writes its parameter is not inlined, because the parameter is the root of a
place. -/
def writesParam : Exp [] [.u64] .u64 := .assign (.var .here) (lit 1) (.atom v0)

example : nodes ((inlinePass []).run (.callB "w" writesParam (.cons v0 .nil) : Exp [] [.u64] .u64)) = 2 := rfl

/-- A constructor whose first argument is wider than its value. -/
def firstC : Ctor [.pair .u64 .u64] .u64 := ⟨"first", .struct, fun | .cons p .nil => p.1, none, none⟩

/-- A callee whose tail constructor has an argument wider than its value is not inlined, because
in the mode of a call site that hands back components in place the constructor would cost more
than the call, which copies the callee's value. -/
def wideBody : Exp [] [.pair .u64 .u64] .u64 := .mk firstC (.cons v0 .nil)

example : nodes ((inlinePass []).run
    (.callB "f" wideBody (.cons v0 .nil) : Exp [] [.pair .u64 .u64] .u64)) = 2 := rfl

/-! ## `strength`: `x / 8` is `x >>> 3`, `x % 8` is `x &&& 7`, `x / 6` stays -/

def divIn (d : UInt64) : Exp [] [.u64] .u64 := .prim .udiv (.cons v0 (.cons (lit d) .nil))

example (oracle : Oracle) : ((strengthPass.run (divIn 8)).denote oracle .nil (.cons 100 .nil) World.init).1 = 12 := rfl
example : (strengthPass.run (divIn 8)).cost X64.costModel .nil .copy < (divIn 8).cost X64.costModel .nil .copy := by decide
example : (strengthPass.run (divIn 6)).cost X64.costModel .nil .copy = (divIn 6).cost X64.costModel .nil .copy := by decide

/-! ## The switches -/

#guard Opt.names == ["inline", "fold", "dce", "strength"]
#guard (Opt.Config.parse "none").toOption == some Opt.Config.none
#guard (Opt.Config.parse "fold,dce").toOption.map (·.on) == some ["fold", "dce"]
#guard (Opt.Config.parse "-inline").toOption.map (·.on) == some ["fold", "dce", "strength"]
#guard !(Opt.Config.parse "nosuch").toBool
-- `mp.opt.<pass>` (`#mp_compile`) names every registered pass.
#guard Meta.optOn {} == Opt.names

/-! ## The weight of an extern call covers its result's store

`let _ := write(1, ".")` in `init` is a `mov`, the `write` sequence and the store of its result word
into the root's frame, which is 15 instructions on x64 and 17 on arm64, against
`costModel.let_ + costModel.ext`. The harnesses of the differential suite reduce to runs of such
calls once `inline` and `fold` have evaluated their arguments. Twenty calls in a row compile,
unoptimised and optimised, with no fallback. -/

/-- `n` calls `write(1, ".")` in a row, followed by `exit(0)`. -/
def writes : (k : Nat) → Nat → Exp [] (List.replicate k Ty.u64) Ty.unit
  | _, 0 => .let_ (.ext ExtSig.exit (.word (lit 0) .nil)) (.atom (.lit (t := Ty.unit) ()))
  | k, n + 1 => .let_ (.ext ExtSig.write (.word (lit 1) (.bufIn (.const [46]) .nil)))
      (writes (k + 1) n)

def writesProg (n : Nat) : Program := ⟨Ty.unit, writes 0 n, Examples.keepUnit.exp⟩

#guard (compileWith { opt := Opt.Config.none, fallback := false } (writesProg 20) x64Linux).toBool
#guard (compileWith { opt := Opt.Config.none, fallback := false } (writesProg 20) arm64Linux).toBool
#guard (compileWith { opt := Opt.Config.all, fallback := false } (writesProg 20) x64Linux).toBool
#guard (compileWith { opt := Opt.Config.all, fallback := false } (writesProg 20) arm64Linux).toBool

/-! ## The headline theorems hold for the compiler with every pass on -/

example : CompileSound.Statement compile x64Linux := compile_sound
/-- The soundness theorem holds for every configuration of the switches. -/
example (o : Compile.Options) : CompileSound.Statement (compileWith o) x64Linux :=
  compileWith_sound_of_backend o (x64Backend o) (x64Backend_laws o) rfl

end Millipede.Tests.Opt
