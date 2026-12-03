module

public import Millipede.Link.OpenLin
meta import Millipede.Link.OpenLin

@[expose] public section

/-!
# Tests for the stack bounds of a module's open Lin semantics

A small Lin program has a leaf `inc` with a data block of 12 bytes, a function `two` that calls
`inc` twice, and an entry `top` that calls `two` and then `inc`. The tests compute the bounds
`needsOpen` with the first functions taken as imports whose declared stacks are their Lin bounds,
and check that they are the whole program's bounds, so splitting a program into imports and the
rest keeps its bounds. An import whose declared stack is one byte short gives `top` a smaller
bound, which shows that the comparison catches a stack declared too small. Imports declared as
compiled exports, with a return address on top of each export's open bound, give `top` its bound
in the whole program.
-/

namespace Millipede.Tests.OpenLin

open Millipede Millipede.Comp.X64

def testFrameModel : FrameModel := ⟨fun w => 8 * w + 16, fun h => by omega⟩

def inc : Lin.Fn := ⟨"inc", 3, [.tick .prim, .block 1, .store .w8 (.slot 1) 0 (.slot 0),
  .bin .add 0 (.slot 0) (.imm 1), .ret], [.slot 0], 12⟩
def two : Lin.Fn := ⟨"two", 3, [.call 0 [.slot 0] 1, .call 0 [.slot 1] 2, .tick .ite, .ret],
  [.slot 2], 0⟩
def top : Lin.Fn := ⟨"top", 2, [.call 1 [.imm 5] 0, .call 0 [.slot 0] 1, .ret], [], 0⟩
def prog : Lin.Prog := ⟨[inc, two, top], 2⟩

/-- An import with stack `st` whose meaning returns nothing and leaves memory and world as they
are; the bounds read only its stack. -/
def stub (st : Nat) : Imp where
  mean _ _ h w := ⟨[], h, w⟩
  cost _ _ _ _ := 0
  stack := st

def need (g : Nat) : Nat := (Lin.needs testFrameModel prog.funs).getD g 0

-- With the imports' stacks set to their Lin bounds, the open bounds are the whole program's.
#guard needsOpen testFrameModel [stub (need 0)] prog == Lin.needs testFrameModel prog.funs
#guard needsOpen testFrameModel [stub (need 0), stub (need 1)] prog == Lin.needs testFrameModel prog.funs
-- `inc`'s data block counts in its bound: 3 frame words, 16 bytes of frame overhead, 2 data words.
#guard need 0 == 8 * 3 + 16 + 16
-- A seeded bug: `inc` declared one byte short gives `top` a smaller bound than the program's.
#guard (needsOpen testFrameModel [stub (need 0 - 1)] prog).getD 2 0 < need 2

/-- The stack that `Export.imp` counts for a contract that declares `n` bytes: `n` rounded up to
whole words, one word at least. -/
def impStack (n : Nat) : Nat := 8 * ((n - 1) / 8 + 1)

/-- The imports of `top` as a link of three modules declares them: `inc` alone, then `two` with
`inc` imported, each with its own open bound as its declared stack, as `Export.imp` counts a
compiled export, and with `extra` bytes more on each, which a correct count leaves at 0. -/
def asExports (extra : Nat := 0) : List Imp :=
  [stub (impStack (need 0) + extra),
    stub (impStack ((needsOpen testFrameModel [stub (impStack (need 0) + extra)] prog).getD 1 0) +
      extra)]

-- A contract's stack counts the callee's return address once, as the callee's frame does, so
-- `top`'s open bound is the program's, as `SnocLink.openBound_le` states.
#guard (needsOpen testFrameModel (asExports) prog).getD 2 0 == need 2
-- A seeded bug: counting the return address again on top of each declared stack makes the bound
-- larger than the program's.
#guard (needsOpen testFrameModel (asExports 8) prog).getD 2 0 != need 2

end Millipede.Tests.OpenLin
