module

public import Millipede.Compile.LinearizeProof
public import Millipede.Compile.LowerStack
public import Tests.Lower
meta import Millipede.Compile.LinearizeProof
meta import Millipede.Compile.LowerStack
meta import Tests.Lower

@[expose] public section

/-!
# Tests for `linearize` and the Lin interpreter

This suite linearizes lowered Core terms and programs, runs them in the Lin interpreter by
kernel reduction, and compares the result's bytes, the events and the clock with the source.
The runs use two cost models and an oracle whose answers depend on the history. The stack tests
check that Lin's static stack bound is within Core's stack measure and is attained by the
deepest stack a run reaches.

A Lin program has a data region, in which memory accesses run while an access outside it is
stuck. Lowered programs run in Lin with the source trace and leave the root's bytes in the data
region. Negated twins show that each comparison can fail, for example that a run with a data
region too small for the step's locals is stuck.
-/

namespace Millipede.Tests.Lin

open Millipede Millipede.Flat Millipede.Lin Millipede.Tests.Core Millipede.Tests.Lower

set_option maxRecDepth 100000

/-- Linearizes the lowered code of a term, with its parameters from offset 0 of the data region,
the result after them and the term's own memory above. -/
def linOf {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Lin.Prog :=
  let d := ctxSize varTypes
  linearize ⟨lowerM e .none ⟨(paramOffs varTypes 0).map .own, d + t.size, d⟩, FR + e.slotNeed⟩
    (d + t.size + e.ownData)

/-- The start used by these tests: the zero stack oracle, a zero heap, and the root block
`[0, P.mainData)` with its callees placed below address 0. -/
def zeroStart (P : Lin.Prog) : Start := ⟨StackOracle.zero, fun _ => 0, ⟨0, P.mainData, 0⟩⟩

/-- Runs the linearized code of `e` from `main` with `env`'s bytes in memory for `fuel` Lin
steps. It returns the result's bytes, the events and the clock, or `none` if the run got stuck. -/
def linRun (costModel : CostModel) (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes)
    (fuel : Nat) : Option (List UInt8 × List Event × Nat) :=
  let P := linOf e
  let bs := envBytes env
  ((Lin.sem costModel P).run oracle 
    (P.init ⟨StackOracle.zero, fun a => bs.getD a.toNat 0, ⟨0, P.mainData, 0⟩⟩)
    fuel).map fun s => (rd s.mem (ctxSize varTypes) t.size, s.world.events, s.clock)

/-- Whether the Lin run agrees with the source. -/
def linAgree (costModel : CostModel) (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes)
    (fuel : Nat) : Bool :=
  linRun costModel oracle e env fuel == some (memCore costModel oracle e env)

/-! ## Straight-line code, conditionals and calls

Each callee becomes a function of the Lin program. -/

example : linAgree costModel1 oracle0 f_exp (.cons 7 .nil) 300 := by decide +kernel
example : linAgree costModel2 oracle0 f_exp (.cons 4294967296 .nil) 300 := by decide +kernel
example : linAgree costModel2 oracle0 clampAdd.fn.body (.cons 1 (.cons 18446744073709551615 .nil)) 600 := by
  decide +kernel
example : linAgree costModel2 oracle0 clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 1000 := by
  decide +kernel
/-- A wrong expected value is noticed. -/
example : (linRun costModel2 oracle0 clamp3 (.cons 1 (.cons 2 (.cons 3 .nil))) 1000).map (·.1) ≠
    some (Data.encodeBytes (7 : UInt64)) := by decide +kernel
/-- `clamp3` has two call sites of the same callee, which share one function before `main`. -/
example : (linOf clamp3).funs.length = 2 ∧ (linOf clamp3).main = 1 := by decide +kernel

/-! ## Every primitive -/

/-- Lin agrees with the source on `U64` primitives for the arguments `x y`. -/
def primsAgree (x y : UInt64) : Bool :=
  let env : Env [.u64, .u64] := .cons y (.cons x .nil)
  linAgree costModel2 oracle0 (binU .add) env 100 && linAgree costModel2 oracle0 (binU .sub) env 100 &&
  linAgree costModel2 oracle0 (binU .mul) env 100 && linAgree costModel2 oracle0 (binU .udiv) env 100 &&
  linAgree costModel2 oracle0 (binU .umod) env 100 && linAgree costModel2 oracle0 (binU .shl) env 100 &&
  linAgree costModel2 oracle0 (binU .ult) env 100 && linAgree costModel2 oracle0 (binU .ugt) env 100 &&
  linAgree costModel2 oracle0 (binU .uge) env 100

example : primsAgree 3 5 = true := by decide +kernel
example : primsAgree 7 0 = true := by decide +kernel
example : primsAgree 18446744073709551615 2 = true := by decide +kernel
example : primsAgree 1 65 = true := by decide +kernel

/-! ## Loops -/

example : linAgree costModel2 oracle0 (sumTo 10) .nil 4000 := by decide +kernel
example : linAgree costModel2 oracle0 (sumTo 0) .nil 400 := by decide +kernel
-- `sumWhile` is unfolded first, because the kernel decides the folded constant far more slowly.
example : linAgree costModel2 oracle0 sumWhile .nil 3000 := by unfold sumWhile; decide +kernel
/-- The early exit is visible in the Lin clock exactly as in `exec`. -/
example : (linRun costModel1 oracle0 sumWhile .nil 3000).map (·.2.2) = some (2 + 8 * 3 + 7 * 6 + 2) := by
  unfold sumWhile; decide +kernel

/-! ## `Result`, `match`, calls -/

example : linAgree costModel2 oracle0 useDiv (.cons 3 (.cons 20 .nil)) 1000 := by decide +kernel
example : linAgree costModel2 oracle0 useDiv (.cons 0 (.cons 20 .nil)) 1000 := by decide +kernel
example : linAgree costModel2 oracle0 resLoop .nil 1000 := by decide +kernel

/-! ## Externs -/

example : linAgree costModel2 histOracle twoWrites .nil 500 := by decide +kernel
example : (linRun costModel2 histOracle exitLoop .nil 3000).map (·.2.1) = some [⟨"exit", [7], [], 0, []⟩] := by
  decide +kernel

/-! ## Programs (reactors) -/

/-- Runs a lowered and linearized program for `fuel` Lin steps and returns its events. -/
def linEvents (costModel : CostModel) (oracle : Oracle) (p : Program) (fuel : Nat) : Option (List Event) :=
  let P := linearize (lowerProg p) p.mainData
  ((Lin.sem costModel P).run oracle (P.init (zeroStart P)) fuel).map (·.world.events)

example : linEvents costModel2 histOracle hello 40 = some (hello.events histOracle 5) := by decide +kernel
example : linEvents costModel1 oracle0 hello 40 = some (helloEvents oracle0) := by decide +kernel
example : linEvents costModel2 histOracle counter 250 = some (counter.events histOracle 10) := by decide +kernel
/-- A partial run sees a prefix of the source trace. -/
example : (linEvents costModel2 histOracle counter 30).map (·.isPrefixOf (counter.events histOracle 10)) =
    some true := by
  decide +kernel

example : linEvents costModel2 histOracle resProg 300 = some (resProg.events histOracle 10) := by decide +kernel

/-- `clamp3` as a function, which calls `clampAdd` twice. -/
def clamp3.fn : Millipede.Fn [] [.u64, .u64, .u64] .u64 := ⟨"clamp3", clamp3, fun _ => True⟩

/-- A reactor with nested calls, whose step is
`x := clamp3 st st 1; write(x, "c"); if x > 20 then exit(x)` with the new state `x`. Its states
are 1, 3, 7, 15 and 31. -/
def callProg : Program where
  State := .u64
  init := .atom (.lit 1)
  step :=
    .let_ (clamp3.fn.call (.cons (.lit 1) (.cons v0 (.cons v0 .nil))))
      (.let_ (.ext .write (.word v0 (.bufIn (.const [99]) .nil)))
        (.let_ (bin .ugt v1 (.lit 20))
          (.ite v0 (.let_ (.ext .exit (.word v2 .nil)) (.atom v3)) (.atom v2))))

example : linEvents costModel2 histOracle callProg 600 = some (callProg.events histOracle 10) := by decide +kernel
example : (linEvents costModel2 histOracle callProg 600).map (·.map (·.args)) =
    some [[3], [7], [15], [31], [31]] := by decide +kernel

/-! ## Stack depth -/

/-- A frame model of 8 bytes per slot plus 16 for the return address and alignment. -/
def frameModel8 : FrameModel := ⟨fun w => 8 * w + 16, fun h => by omega⟩

/-- Runs `fuel` Lin steps and returns the deepest stack seen, or `none` if the run got stuck. -/
def maxDepth (costModel : CostModel) (oracle : Oracle) (frameModel : FrameModel) (P : Lin.Prog) :
    Nat → Lin.State → Option Nat
  | 0, s => some (s.depth frameModel P)
  | n + 1, s =>
    match Lin.step costModel P oracle s with
    | none => none
    | some s' => (maxDepth costModel oracle frameModel P n s').map (max (s.depth frameModel P))

/-- Nested calls from `main` to `clamp3` to `clampAdd` give three frames, and the two calls of
`clampAdd` share one function. -/
example : (linearize (lowerProg callProg) callProg.mainData).funs.length = 3 := by decide +kernel
/-- The static bound is the main frame, `main`'s data block rounded up to words, and the frames
and blocks of the calls it makes, and it is within Core's own-data stack measure, which charges
every activation at least the scratch slots. -/
example : (linearize (lowerProg callProg) callProg.mainData).stackBytes frameModel8 =
    frameModel8.frame (lowerProg callProg).frame + 8 * ((callProg.mainData + 7) / 8) +
      Stmt.callBytes frameModel8 (lowerProg callProg).main := by
  decide +kernel
example : (linearize (lowerProg callProg) callProg.mainData).stackBytes frameModel8 ≤
    callProg.stackOwn frameModel8 := by decide +kernel
/-- The deepest stack reached is exactly the static bound. -/
example : maxDepth costModel2 histOracle frameModel8 (linearize (lowerProg callProg) callProg.mainData) 600
    ((linearize (lowerProg callProg) callProg.mainData).init (zeroStart (linearize (lowerProg callProg) callProg.mainData))) =
      some ((linearize (lowerProg callProg) callProg.mainData).stackBytes frameModel8) := by decide +kernel
example : maxDepth costModel2 histOracle frameModel8 (linOf clamp3) 100 ((linOf clamp3).init (zeroStart (linOf clamp3))) =
    some ((linOf clamp3).stackBytes frameModel8) := by decide +kernel
/-- Without calls the stack is the main frame and `main`'s data block alone. -/
example : (linearize (lowerProg counter) counter.mainData).stackBytes frameModel8 =
    frameModel8.frame (lowerProg counter).frame + 8 * ((counter.mainData + 7) / 8) := by
  decide +kernel

/-! ## The data region -/

/-- A Lin program whose `main` has a data block of `M` bytes, which stores `0x1122334455667788` at address
`a`, then loads the byte at `a + 1` into slot 0 and the word at `a` into slot 1. -/
def memProg (M : Nat) (a : UInt64) : Lin.Prog :=
  { funs := [⟨"main", 3, [.store .w64 (.imm a) 0 (.imm 0x1122334455667788), .load .w8 0 (.imm a) 1,
      .load .w64 1 (.imm 0) a, .jmp 3], [.slot 0, .slot 1], M⟩], main := 0 }

/-- Runs a Lin program for `fuel` steps and returns slots 0 and 1 and the memory byte at 15, or
`none` if the run got stuck. -/
def runSlots (P : Lin.Prog) (fuel : Nat) : Option (UInt64 × UInt64 × UInt8) :=
  ((Lin.sem costModel1 P).run oracle0 (P.init (zeroStart P)) fuel).map fun s => (s.frame 0, s.frame 1, s.mem 15)

example : runSlots (memProg 16 8) 10 = some (0x77, 0x1122334455667788, 0x11) := by
  decide +kernel
/-- An access out of bounds is stuck, here because the store's last byte, at address 16, is
outside `[0, 16)`. -/
example : runSlots (memProg 16 9) 10 = none := by decide +kernel
/-- The word at `[8, 16)` fits exactly at the edge. -/
example : runSlots (memProg 16 8) 1 = some (0, 0, 0x11) := by decide +kernel
/-- A data block one byte too small refuses the same program. -/
example : runSlots (memProg 15 8) 10 = none := by decide +kernel

/-! ### Lowering then linearizing -/

/-- A reactor over a struct root whose step increments `root.x` in place, writes it and exits
after the third step. -/
def ptCount : Program where
  State := PT
  init := .mk Pt.ctor (.cons (.lit 0) (.cons (.lit 10) .nil))
  step :=
    .let_ (.read (.field (.var .here) Pt.lx))
      (.let_ (bin .add v0 (.lit 1))
        (.assign (.field (.var (.there (.there .here))) Pt.lx) v0
          (.let_ (.ext .write (.word v0 (.bufIn (.const [112]) .nil)))
            (.let_ (bin .eq v1 (.lit 3))
              (.ite v0
                (.let_ (.ext .exit (.word (.var (.there (.there .here))) .nil))
                  (.atom (.var (.there (.there (.there (.there (.there .here))))))))
                (.atom (.var (.there (.there (.there (.there .here)))))))))))

example : ptCount.wf = true := by decide
example : (lower ptCount).toBool = true := by decide +kernel

/-- The lowered and linearized program. -/
def ptCountLin : Option Lin.Prog :=
  (lower ptCount).toOption.map fun fp => linearize fp ptCount.mainData

example : ptCountLin.isSome = true := by decide +kernel
example : ptCountLin.map (·.mainData) = some ptCount.mainData := by decide +kernel

/-- The events and the root's bytes after `fuel` Lin steps, or `none` if the run got stuck. -/
def linMemRun (P : Option Lin.Prog) (fuel : Nat) : Option (List Event × List UInt8) := do
  let P ← P
  let s ← (Lin.sem costModel2 P).run histOracle (P.init (zeroStart P)) fuel
  pure (s.world.events, rd s.mem 0 16)

-- Lin has the source trace, and the root at address 0 holds the source root's bytes, because
-- the step that exits has already updated the root in place.
#guard (linMemRun ptCountLin 3000).map (·.1) == some (ptCount.events histOracle 10)
#guard (linMemRun ptCountLin 3000).map (·.2) == some (Data.encodeBytes (ptCount.run histOracle 3).root)
/-- `main`'s block is the 16-byte root, updated in place, and above it a 16-byte temporary of the
root's size and the step's 33 bytes of locals. -/
example : ptCount.mainData = 16 + (16 + 33) := by decide
-- With a data region of only the root's 16 bytes the run is stuck, since each step's locals
-- live above it.
#guard ((lower ptCount).toOption.bind fun fp =>
  (linMemRun (some (linearize fp 16)) 3000)) == none

/-- The decidable frame check, by which lowered code is proved to stay within its frames,
refuses a statement that uses a slot outside its frame. -/
example : withinB (.mov 5 (.imm 0)) 3 = false := by decide
example : withinB (.mov 2 (.imm 0)) 3 = true := by decide

/-! ## The pipeline's stack bound

`lower` gives every activation the scratch frame `FR = 16` plus a slot for each binder that
lives in a slot, and Core charges every activation the scratch slots on top of its own slot
words. The step of `nest` calls `f`, which calls `g`, both with one word parameter and a word
result. So the Lin bound is three scratch frames, the step's frame larger by the slot of its
`let` binder and each callee's by its parameter and its result, plus `main`'s data block and each
callee's 24-byte block, and Core's own-data measure bounds it. -/

/-- `g x = x`. -/
def nestG : Exp [] [.u64] .u64 := .atom v0
/-- `f x = g x`. -/
def nestF : Exp [] [.u64] .u64 := .callB "g" nestG (.cons v0 .nil)
/-- A reactor whose step calls `f`, which calls `g`, and keeps its state since `f x = x`. The
result is bound and used, so its binder lives in a slot. -/
def nest : Program where
  State := .u64
  init := .atom (.lit 1)
  step := .let_ (.callB "f" nestF (.cons v0 .nil)) (.atom v0)

/-- The Lin stack bound of the pipeline's image of `nest`. -/
def nestStack (frameModel : FrameModel) : Option Nat :=
  (lower nest).toOption.map fun fp => (linearize fp nest.mainData).stackBytes frameModel

-- The main code's frame holds the scratch slots and its binder. Each callee's frame holds the
-- scratch slots, its word parameter and its result, which is returned as a word.
#guard nestStack frameModel8 == some (frameModel8.frame (FR + 1) + 8 * ((nest.mainData + 7) / 8) +
  2 * (frameModel8.frame (FR + 2) + 24))
#guard (nestStack frameModel8).all (· ≤ nest.stackOwn frameModel8)
#guard nest.stackBytes frameModel8 == frameModel8.frame (FR + nest.step.slotWords) + frameModel8.frame (FR + calleeWords nestF) +
  frameModel8.frame (FR + calleeWords nestG)
-- The callees' own slot words are far below the scratch frame they run in, so a measure that
-- charged callees only their own slot words would fall below the Lin bound.
#guard 2 * frameModel8.frame (ctxWords [.u64] + nestG.slotWords) + frameModel8.frame FR < 3 * frameModel8.frame FR

/-- The pipeline's stack bound is within Core's own-data stack measure for every frame model. -/
example (frameModel : FrameModel) :
    (linearize (lowerProg nest) nest.mainData).stackBytes frameModel ≤ nest.stackOwn frameModel :=
  linearize_stackOwn frameModel nest

/-! ## The theorems, instantiated -/

/-- Every reachable state of the linearized `callProg` is within the static bound, which is
within Core's own-data stack measure. -/
example (costModel : CostModel) (frameModel : FrameModel) (oracle : Oracle) (start : Start) (n : Nat) (s : Lin.State)
    (hs : (Lin.sem costModel (linearize (lowerProg callProg) callProg.mainData)).run oracle
      ((linearize (lowerProg callProg) callProg.mainData).init start) n = some s) :
    s.depth frameModel (linearize (lowerProg callProg) callProg.mainData) ≤ callProg.stackOwn frameModel :=
  Nat.le_trans (depth_le costModel frameModel _ (linearize_callsDown _ _) oracle start n s hs)
    (linearize_stackOwn frameModel callProg)

example (fp : Flat.Prog) (h : lower callProg = .ok fp) : (linearize fp callProg.mainData).Wf :=
  lower_linearize_wf h _

end Millipede.Tests.Lin
