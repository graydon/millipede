module

public import Millipede.Core.StackOracle
public import Millipede.Compile.OwnData
meta import Millipede.Core.StackOracle
meta import Millipede.Compile.OwnData

@[expose] public section

/-!
# The stack oracle on a small run

These checks run the oracle construction on a run of seven states, the numbers 0 to 6, in which
each odd state is a counted entry. They check that the `n`-th counted entry has count `n`, which
`MachineRun.oracle_at` turns into "the oracle's fill `n` is read at the `n`-th entry", and they check
the clamped gap and the filled block on concrete numbers.

Each check is shown to catch a seeded bug, written beside it: a counter that also counts the
current step, a clamp that forgets the callee's own data size, and a block fill that writes one
byte past the block.

The last section checks the own data of a caller and its callee, and that the check rejects the
seeded bug of a measure that counts the callee's data in the caller, as the region need does.
-/

namespace Millipede.Tests.StackOracle

open Millipede

/-- The run `0, 1, …, 6`, whose odd states are counted entries, and whose fill at state `m` has gap
`m` and byte `m + o` at offset `o`. -/
def sampleRun : MachineRun Nat where
  state := MachineRun.ofStep (fun n => if n < 6 then some (n + 1) else none) 0
  entry := fun m => m % 2 == 1
  fillOf := fun m => ⟨m, fun o => UInt8.ofNat (m + o), 0⟩

/-- The steps of `sampleRun` that are counted entries. -/
def entrySteps : List Nat := (List.range 10).filter sampleRun.entryAt

#guard entrySteps == [1, 3, 5]

/-- Whether a counter gives the `n`-th counted entry the count `n`. -/
def countsOk (count : Nat → Nat) : Bool := entrySteps.map count == List.range entrySteps.length

#guard countsOk sampleRun.entryCount
#guard (List.range 9).map sampleRun.entryCount == [0, 0, 1, 1, 2, 2, 3, 3, 3]

/-- Seeded bug: a counter that includes the current step. -/
def mutantCount (k : Nat) : Nat := sampleRun.entryCount (k + 1)

#guard !countsOk mutantCount

/-- The oracle of `sampleRun` gives as its fill `1` the fill of state 3, the second entry. -/
theorem sampleOracle_one : sampleRun.oracle 1 = sampleRun.fillOf 3 :=
  sampleRun.oracle_at (k := 3) (by decide) (by decide)

/-- Whether a clamp keeps the gap between the own data size and the bound, for all three up to 6. -/
def clampOk (clamp : Nat → Nat → Nat → Nat) : Bool :=
  (List.range 7).all fun own => (List.range 7).all fun cap => (List.range 7).all fun gap =>
    own ≤ clamp own cap gap && (!(own ≤ cap) || clamp own cap gap ≤ cap) &&
      (!(own ≤ gap && gap ≤ cap) || clamp own cap gap == gap)

#guard clampOk clampGap

/-- Seeded bug: a clamp that forgets the callee's own data size. -/
def mutantClamp (_own cap gap : Nat) : Nat := min gap cap

#guard !clampOk mutantClamp

/-- The fill of state 3 written over a zero heap as a block of 4 bytes at 100. -/
def sampleBlock : UInt64 → UInt8 := (sampleRun.fillOf 3).initBlock (fun _ => 0) 100 4

/-- Whether a filled block of 4 bytes at 100 holds bytes 3 to 6 and leaves its neighbours zero. -/
def blockOk (block : UInt64 → UInt8) : Bool :=
  [99, 100, 101, 102, 103, 104].map block == [0, 3, 4, 5, 6, 0]

#guard blockOk sampleBlock

/-- Seeded bug: a block fill that writes one byte too many. -/
def mutantBlock : UInt64 → UInt8 := fun a =>
  if (a - 100).toNat ≤ 4 then (sampleRun.fillOf 3).bytes (a - 100).toNat else 0

#guard !blockOk mutantBlock

/-! ## Own data

A callee whose body binds a 1024-byte array has 1024 bytes of own data. A caller that passes it one
word has 40 bytes of own data, which are the argument copy and the result and the callee's 24-byte entry
block, and the callee's own data is counted on the stack with the callee's frame. -/

/-- A byte array of 1024 bytes. -/
abbrev Buf : Ty := .arr ⟨UInt8⟩ 1024

/-- The word 7. -/
def w7 {varTypes : List Ty} : Exp [] varTypes .u64 := .atom (.lit (7 : UInt64))

/-- A callee that binds a byte array and returns 7. -/
def bufCallee : Exp [] [.u64] .u64 :=
  .let_ (.atom (.lit (Vector.replicate 1024 (0 : UInt8)) : Atom [.u64] Buf)) w7

/-- A caller that calls `bufCallee` with the word 7. -/
def bufCaller : Exp [] [] .u64 := .callB "f" bufCallee (.cons (.lit (7 : UInt64)) .nil)

/-- A frame model of one word per slot. -/
def wordFrames : FrameModel := ⟨fun w => 8 * w, fun h => by omega⟩

/-- Whether a measure gives the callee 1024 bytes and the caller 40. -/
def ownOk (measure : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat) : Bool :=
  measure bufCallee == 1024 && measure bufCaller == 40

#guard ownOk Exp.ownData
#guard bufCaller.ownStackBytes wordFrames ==
  wordFrames.frame (frameWords (calleeWords bufCallee)) + 1024
#guard bufCaller.memNeed ≤ bufCaller.ownData + bufCaller.ownStackBytes wordFrames

/-- Seeded bug: the region need, which counts the callee's data in the caller. -/
def mutantOwn {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Nat := e.memNeed

#guard !ownOk mutantOwn

end Millipede.Tests.StackOracle
