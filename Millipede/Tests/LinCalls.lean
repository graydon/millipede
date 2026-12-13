module

public import Millipede.Compile.LinCalls
public import Millipede.Tests.E2EPrograms
meta import Millipede.Compile.LinCalls
meta import Millipede.Tests.E2EPrograms

/-!
# Tests of the bound on the callees of Lin code

Each test runs `Lin.callBound` on hand-written Lin code, in which the callee `f` costs 100 steps
and `g` costs 7, and checks what it finds: a callee called outside every cycle is paid once in the
potential at the entry, and a callee called on a cycle is paid for each unit of cost, at the least
rise per unit among those `callBound` tries that pays for its loop. The last test
checks that the three-module program `multi` of the end-to-end test declares a step bound that
adds its functions' costs along its chain of calls, 16,384 steps for a run of 128, where their
product would be 8,388,608.

The suite catches a seeded bug: making `Lin.cyclePerTick` count every call, as if every call lay on
a cycle, makes the tests of `straight`, `twoCalls`, `fourTicks` and `multi` fail.
-/

namespace Millipede.Tests.LinCalls

open Millipede.Lin

/-- The costs of the callees of the tests. -/
def callCost : String → Nat
  | "f" => 100
  | "g" => 7
  | _ => 0

/-- Code that calls `f` once and returns. -/
def straight : List (Instr Nat) := [.tick 1, .call "f" [] [], .ret []]

/-- Code that calls `f` and then `g`, each once. -/
def twoCalls : List (Instr Nat) := [.tick 1, .call "f" [] [], .tick 1, .call "g" [] [], .ret []]

/-- A loop that charges a unit and calls `g` in each iteration, after a call of `f` before it. -/
def loop : List (Instr Nat) :=
  [.call "f" [] [], .label 0, .tick 1, .call "g" [] [], .jnz (.loc 0) 0, .ret []]

#guard callBound straight callCost = some ⟨100, 0⟩
#guard callBound twoCalls callCost = some ⟨107, 0⟩
#guard callBound loop callCost = some ⟨100, 7⟩

/-- A loop whose iteration charges four units and calls `g`, which costs less than two a unit. -/
def fourTicks : List (Instr Nat) :=
  [.call "f" [] [], .label 0, .tick 1, .tick 1, .tick 1, .tick 1, .call "g" [] [],
    .jnz (.loc 0) 0, .ret []]

#guard callBound fourTicks callCost = some ⟨100, 2⟩

-- a potential that does not fall along the calls is refused
#guard !checkCalls loop callCost #[0, 0, 0, 0, 0, 0] 7

-- the step bound the link of `multi` declares adds the costs of its functions along each chain of
-- calls, and is above the steps its run takes
#guard (E2E.machineRun E2E.multi).any fun (run, built) =>
  built.stepBound.any fun bound => run.steps ≤ bound && bound ≤ 16384

end Millipede.Tests.LinCalls
