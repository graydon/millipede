module

public import Millipede.Link.OpenLin
meta import Millipede.Link.OpenLin

@[expose] public section

/-!
# Tests for the open Lin semantics of a module

A small Lin program has a leaf `inc`, which ticks, makes an extern call, stores its argument at
the data region and returns it plus one, a function `two` that calls `inc` twice, and an entry
`top` that calls `two` and then `inc`. The suite runs the program in Lin to the entry's `ret`,
and runs it in the open semantics with `inc`, and then `inc` and `two`, as imports whose meanings
and costs are their Lin calls, and with `two` alone as an import, which is not among the first
functions. The runs end in the same function, position, frame, memory,
events and clock. An import whose cost is one more than its Lin call's gives a different clock,
which shows that the comparison catches a wrong charge.

The stack tests compute the bounds `needsOpen` with the imports' stacks set to their Lin bounds
and check that they are the whole program's bounds. The closed run's deepest stack and the open
run's deepest stack, the stack of an import it calls included, are within the bound of `top`. An
import whose declared stack is one byte short makes the closed run's deepest stack exceed the
open bound, which shows that the check catches a stack declared too small. Imports declared as
compiled exports, with a return address on top of each export's open bound, give `top` an open
bound 8 bytes over the program's for each module before it.
-/

namespace Millipede.Tests.OpenLin

open Millipede Millipede.Comp.X64

def testCostModel : CostModel := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, .std⟩
def testOracle : Oracle := ⟨fun h _ => ⟨UInt64.ofNat h.length + 5, [], 0⟩⟩
def testFrameModel : FrameModel := ⟨fun w => 8 * w + 16, fun h => by omega⟩
def Dt : UInt64 := 0x1000

def inc : Lin.Fn := ⟨"inc", 3, [.tick .prim, Lin.Instr.ext "put" false 2 [.word (.slot 0)], .base 1,
  .store .w8 (.slot 1) 0 (.slot 0), .bin .add 0 (.slot 0) (.imm 1), .ret], [.slot 0]⟩
def two : Lin.Fn := ⟨"two", 3, [.call 0 [.slot 0] 1, .call 0 [.slot 1] 2, .tick .ite, .ret],
  [.slot 2]⟩
def top : Lin.Fn := ⟨"top", 2, [.call 1 [.imm 5] 0, .call 0 [.slot 0] 1, .ret], []⟩
def prog : Lin.Prog := ⟨[inc, two, top], 2, 16⟩

/-- Runs `step` from `s` until a running state with nothing suspended reaches `ret`, or the world
halts, within `fuel` steps. -/
def runToRet (P : Lin.Prog) (step : Lin.State → Option Lin.State) : Nat → Lin.State → Option Lin.State
  | 0, _ => none
  | n + 1, s =>
    if s.world.halted then some s
    else if s.stack.isEmpty && (P.funs[s.fn]?.bind fun fn => fn.code[s.pc]?) == some .ret then
      some s
    else (step s).bind (runToRet P step n)

/-- The import that is function `g` of `P`: its Lin call's outcome and ticks, with stack `st`. -/
def linImp (P : Lin.Prog) (g st : Nat) (extra : Nat := 0) : Imp where
  mean oracle _ vs h w :=
    match runToRet P (Lin.step testCostModel Dt P oracle) 200 (linEntry g (Flat.Frame.ofList vs) h w) with
    | some t => ⟨((P.funs[t.fn]?).map fun fn => fn.ret.map (·.eval t.frame)).getD [], t.mem, t.world⟩
    | none => ⟨[], h, w⟩
  cost oracle _ vs h w :=
    ((runToRet P (Lin.step testCostModel Dt P oracle) 200 (linEntry g (Flat.Frame.ofList vs) h w)).map (·.clock)).getD 0
      + extra
  stack := st

/-- What a test compares of a state. -/
def obs (s : Lin.State) : Nat × Nat × List UInt64 × Nat × List UInt8 × List Event × Nat :=
  (s.fn, s.pc, (List.range 4).map s.frame, s.stack.length,
    (List.range 4).map fun i => s.mem (Dt + UInt64.ofNat i), s.world.events, s.clock)

def closedEnd : Option Lin.State := runToRet prog (Lin.step testCostModel Dt prog testOracle) 500 prog.init
def openEnd (I : List Imp) : Option Lin.State := runToRet prog (ostep testCostModel Dt prog I testOracle) 500 prog.init

def need (g : Nat) : Nat := (Lin.needs testFrameModel prog.funs).getD g 0
def imps1 : List Imp := [linImp prog 0 (need 0)]
def imps2 : List Imp := [linImp prog 0 (need 0), linImp prog 1 (need 1)]

-- The closed run reaches `top`'s `ret` after two extern calls per `inc`.
#guard (closedEnd.map fun s => (s.fn, s.world.events.length)) == some (2, 3)
-- The open runs end where the closed run does.
#guard (closedEnd.map obs) == (openEnd imps1).map obs
#guard (closedEnd.map obs) == (openEnd imps2).map obs
-- A seeded bug: an import charging one tick more than its Lin call gives another clock.
#guard (closedEnd.map obs) != (openEnd [linImp prog 0 (need 0) 1]).map obs
#guard (closedEnd.map obs) != (openEnd [linImp prog 0 (need 0), linImp prog 1 (need 1) 1]).map obs

/-- The import map in which only `two`, function 1, is an import, as in a program where a module's
import does not come first. -/
def impsTwo (extra : Nat := 0) : ImpMap := fun g => if g = 1 then some (linImp prog 1 (need 1) extra) else none
def openEndM (I : ImpMap) : Option Lin.State := runToRet prog (ostep testCostModel Dt prog I testOracle) 500 prog.init

-- An import that is not among the first functions: the open run ends where the closed run does.
#guard (closedEnd.map obs) == (openEndM (impsTwo)).map obs
-- A seeded bug: the same import charging one tick more gives another clock.
#guard (closedEnd.map obs) != (openEndM (impsTwo 1)).map obs

/-! ## Stack -/

/-- The deepest value of `d` over the states of a run of `fuel` steps of `step` from `s`. -/
def maxOver (step : Lin.State → Option Lin.State) (d : Lin.State → Nat) : Nat → Lin.State → Nat
  | 0, s => d s
  | n + 1, s => max (d s) (((step s).map (maxOver step d n)).getD 0)

def closedMax : Nat := maxOver (Lin.step testCostModel Dt prog testOracle) (·.depth testFrameModel prog) 60 prog.init
def openMax (I : List Imp) : Nat := maxOver (ostep testCostModel Dt prog I testOracle) (odepth testFrameModel prog I) 60 prog.init

-- With the imports' stacks set to their Lin bounds, the open bounds are the whole program's.
#guard needsOpen testFrameModel imps1 prog == Lin.needs testFrameModel prog.funs
#guard needsOpen testFrameModel imps2 prog == Lin.needs testFrameModel prog.funs
-- Both runs reach the bound of `top` and stay within it.
#guard closedMax == (needsOpen testFrameModel imps2 prog).getD 2 0
#guard openMax imps1 == (needsOpen testFrameModel imps1 prog).getD 2 0
#guard openMax imps2 == (needsOpen testFrameModel imps2 prog).getD 2 0
-- A seeded bug: `inc` declared one byte short makes the closed run exceed the open bound.
#guard closedMax > (needsOpen testFrameModel [linImp prog 0 (need 0 - 1)] prog).getD 2 0

/-- The stack that `Export.imp` counts for a contract that declares `n` bytes: `n` rounded up to
whole words, one word at least. -/
def impStack (n : Nat) : Nat := 8 * ((n - 1) / 8 + 1)

/-- The imports of `top` as a link of three modules declares them: `inc` alone, then `two` with
`inc` imported, each with its own open bound as its declared stack, as `Export.imp` counts a
compiled export, and with `extra` bytes more on each, which a correct count leaves at 0. -/
def asExports (extra : Nat := 0) : List Imp :=
  [linImp prog 0 (impStack (need 0) + extra),
    linImp prog 1 (impStack ((needsOpen testFrameModel [linImp prog 0 (impStack (need 0) + extra)] prog).getD 1 0) +
      extra)]

-- A contract's stack counts the callee's return address once, as the callee's frame does, so
-- `top`'s open bound is the program's, as `SnocLink.openBound_le` states.
#guard (needsOpen testFrameModel (asExports) prog).getD 2 0 == need 2
-- A seeded bug: counting the return address again on top of each declared stack makes the bound
-- larger than the program's.
#guard (needsOpen testFrameModel (asExports 8) prog).getD 2 0 != need 2

end Millipede.Tests.OpenLin
