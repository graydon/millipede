module

public import Millipede.Top.Driver
public import Millipede.Top.ModUnit
meta import Millipede.Top.Driver
meta import Millipede.Top.ModUnit

@[expose] public section

/-!
# A program of many functions

The backend's time grows linearly with the number of functions, and this file makes the program
that `scripts/check/scale-check.sh` compiles to show it. `treeProg n` is a reactor whose first step calls
function `f1` of a binary tree of `n` distinct functions, numbered as in a heap: function `i` calls
functions `2i` and `2i + 1` when they exist, and every function takes and returns one word. The
step exits with the word that `f1` returns for the root 0.

Building this file writes `treeProg scaleN` as one build unit to `.lake/test-scale-units`, with
every Core pass off so that no call is inlined, and the expected exit status to
`.lake/test-scale.expect`. The script compiles the build unit with `mpc --build` within a bound on
CPU time and runs the image.
-/

namespace Millipede.Tests.Scale

open Millipede

/-- The word type. -/
abbrev U : Ty := .u64

def v0 {varTypes : List Ty} : Atom (U :: varTypes) U := .var .here
def add {varTypes : List Ty} (a b : Atom varTypes U) : Exp [] varTypes U := .prim .add (.cons a (.cons b .nil))
def mul {varTypes : List Ty} (a b : Atom varTypes U) : Exp [] varTypes U := .prim .mul (.cons a (.cons b .nil))
def lit {varTypes : List Ty} (n : Nat) : Atom varTypes U := .lit (UInt64.ofNat n)

/-- Function `i` of the tree of `n` functions, with `fuel` bounding the depth. A leaf returns
`x + i`, a function with one child `f(x) + 1`, and one with two children `3 r(l(x)) + i`. -/
def tree (n : Nat) : Nat → Nat → Exp [] [U] U
  | 0, _ => add v0 (lit 1)
  | fuel + 1, i =>
    if n < 2 * i then add v0 (lit i)
    else
      let callL : Exp [] [U] U := .callB s!"f{2 * i}" (tree n fuel (2 * i)) (.cons v0 .nil)
      if n < 2 * i + 1 then .let_ callL (add v0 (lit 1))
      else
        .let_ callL (.let_ (.callB s!"f{2 * i + 1}" (tree n fuel (2 * i + 1)) (.cons v0 .nil))
          (.let_ (mul v0 (lit 3)) (add v0 (lit i))))

/-- What function `i` of the tree returns for `x`, computed directly. -/
def treeVal (n : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, x => x + 1
  | fuel + 1, i, x =>
    if n < 2 * i then x + UInt64.ofNat i
    else
      let a := treeVal n fuel (2 * i) x
      if n < 2 * i + 1 then a + 1
      else treeVal n fuel (2 * i + 1) a * 3 + UInt64.ofNat i

/-- The reactor whose first step exits with `f1` applied to the root. -/
def treeProg (n : Nat) : Program :=
  ⟨U, .atom (.lit 0), .let_ (.callB "f1" (tree n 64 1) (.cons v0 .nil))
    (.let_ (.ext ExtSig.exit (.word v0 .nil)) (.atom (.var (.there .here))))⟩

/-- The number of functions of the program that `scripts/check/scale-check.sh` compiles. -/
def scaleN : Nat := 12000

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  -- the program as one build unit, without Core passes
  let .ok 1 ← ModUnit.writeAll { opt := Opt.Config.none } ".lake/test-scale-units" (treeProg scaleN)
      [ModUnit.oneSrc "main" (treeProg scaleN)] ("treeProg", "timing") [] | return false
  IO.FS.writeFile ".lake/test-scale.expect" s!"{(treeVal scaleN 64 1 0).toNat % 256}\n"
  -- every function of the tree is a distinct function of the lowered program
  return match Compile.lowerAt (treeProg scaleN) with
    | .ok l => l.tab.funs.length == scaleN
    | .error _ => false

end Millipede.Tests.Scale
