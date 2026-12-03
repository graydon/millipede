module

public import Millipede.Compile.Lin

@[expose] public section

/-!
# Activation blocks and the stack oracle in Lin

These checks run a two-function Lin program in which `main` calls `f` twice, and `f`, whose own
block has 24 bytes, passes its block base and the first byte of its block, which nothing wrote, to
`write`. The run starts with the root block at a static data address and the root stack base at a
stack address.

The first check places `f`'s block where the frame layout of a caller with a 24-byte block puts it:
`main`'s frame tops at word 1000 of the stack and `f`'s block starts at word 982, so with the root
stack base at word 1000 and a gap of 144 bytes the block base is 144 bytes below it, and it is
16-aligned. The other checks give the program's events under two oracles. Oracles that differ at
the first call give different events, so the stale bytes of a fresh block reach the trace, and
oracles that agree at the first call but differ at the second give different events, so the
second call reads the next fill.

A seeded bug, a call counter that does not advance, makes both calls read the first fill, and the
last check shows that the counter check rejects it. Every check is decided by kernel reduction.
-/

namespace Millipede.Tests.StackBlocks

open Millipede Millipede.Flat Millipede.Lin

/-- `f` writes its block base as a word and its block's first byte as a one-byte buffer. -/
def fnF : Lin.Fn where
  name := "f"
  frame := 2
  code := [.block 0, .ext "write" false 1 [.word (.slot 0), .mem (.slot 0) (.imm 1)], .ret]
  ret := []
  data := 24

/-- `main` calls `f` twice and then spins. -/
def fnMain : Lin.Fn where
  name := "main"
  frame := 1
  code := [.call 0 [] 0, .call 0 [] 0, .jmp 2]
  ret := []
  data := 64

def prog : Lin.Prog := ⟨[fnF, fnMain], 1⟩

/-- The root data address, as for `mp_mem`, and the root stack base. -/
def rootData : UInt64 := 0x400000
def rootStack : UInt64 := 0x7fff0000

/-- An oracle with gap 144 and drop 0 whose fill `n` holds byte `tag n` at every offset. -/
def oracleOf (tag : Nat → UInt8) : StackOracle := fun n => ⟨144, fun _ => tag n, 0⟩

def startOf (oracle : StackOracle) : Start := ⟨oracle, fun _ => 0, ⟨rootData, 64, rootStack⟩⟩

def oracle0 : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩
def costModel1 : CostModel := ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, .std⟩

/-- The events after 20 steps from `startOf stackOracle`, or `none` if the run is stuck. -/
def eventsOf (stackOracle : StackOracle) : Option (List Event) :=
  ((Lin.sem costModel1 prog).run oracle0 (prog.init (startOf stackOracle)) 20).map
    (·.world.events)

/-- The block base of `f` and the byte it writes, per call. -/
def written (stackOracle : StackOracle) : Option (List (List UInt64 × List (List UInt8))) :=
  (eventsOf stackOracle).map (·.map fun e => (e.args, e.bytesIn))

-- Placement: f's block lies at word 982 of a stack whose word 1000 is the root stack base,
-- 16-aligned, and outside the root data block.
example : ((written (oracleOf fun _ => 7)).map (·.map (·.1)) ==
  some [[rootStack - 8 * (1000 - 982)], [rootStack - 8 * (1000 - 982)]]) = true := by decide +kernel
example : ((rootStack - 8 * (1000 - 982)) % 16 == 0) = true := by decide +kernel

-- Stale bytes reach the trace: oracles that differ at the first call give different events.
example : ((written (oracleOf fun n => UInt8.ofNat (n + 1))).map (·.map (·.2)) == some [[[1]], [[2]]]) = true := by decide +kernel
example : (eventsOf (oracleOf fun _ => 1) != eventsOf (oracleOf fun _ => 2)) = true := by decide +kernel

-- The counter advances: oracles agreeing at call 0 and differing at call 1 give different events.
def agreeFirst (second : UInt8) : StackOracle := oracleOf fun n => if n = 0 then 5 else second
example : (eventsOf (agreeFirst 6) != eventsOf (agreeFirst 9)) = true := by decide +kernel

/-- The first byte of the block of the second of two calls of a function with 24 bytes, with the
block state advanced by `push`. -/
def secondByte (push : Blocks → Nat → Blocks) (oracle : StackOracle) : UInt8 :=
  let b := push (Blocks.start (startOf oracle)) 24
  b.enterHeap (fun _ => 0) 24 (b.calleeBase 24)

/-- The seeded bug: a call that does not advance the counter. -/
def pushStuck (b : Blocks) (own : Nat) : Blocks := { b.push own with calls := b.calls }

example : (secondByte Blocks.push (agreeFirst 6) != secondByte Blocks.push (agreeFirst 9)) = true := by decide +kernel
example : (!(secondByte pushStuck (agreeFirst 6) != secondByte pushStuck (agreeFirst 9))) = true := by decide +kernel

end Millipede.Tests.StackBlocks
