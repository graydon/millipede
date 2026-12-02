module

public import Millipede.Link.OpenLocal
meta import Millipede.Link.OpenLocal

@[expose] public section

/-!
# Tests for open runs from memories that agree on the data region

A function `rd` loads the byte at the data region's address plus 3, writes the region's last four
bytes with an extern `read`, and returns the loaded byte. Two heaps agree on the region's
16 bytes and differ outside it. The open runs of `rd` from the two heaps end at `ret` with the same
returned word, world and clock, and their memories still agree on the region, as `oreturns_local`
states. A function `far` loads the byte 100 past the region's address, where the two heaps
differ. Its load is stuck, so neither run answers, which shows that the comparison would catch a
load outside the region if Lin allowed one.

The run of `rd` also leaves every byte outside the region as it was, as `oreturns_keep` states for
extern calls of the shapes that x64's selector accepts. A function `wide` makes an extern `read`
with a byte output buffer before its buffer in memory, a shape the selector refuses. Its write
takes the first buffer's capacity of eight bytes and runs past the region, which the check of
the bytes outside the region catches.
-/

namespace Millipede.Tests.OpenLocal

open Millipede Millipede.Comp.X64

def testCostModel : CostModel := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, .std⟩
def testOracle : Oracle := ⟨fun _ _ => ⟨7, [[9, 9, 9, 9, 9, 9, 9, 9]], 0⟩⟩
def Dt : UInt64 := 0x1000

def rd : Lin.Fn := ⟨"rd", 3, [.load .w8 0 (.imm Dt) 3,
  Lin.Instr.ext "read" false 1 [.word (.imm 0), .outMem (.imm (Dt + 12)) (.imm 4)] none, .ret],
  [.slot 0]⟩
def far : Lin.Fn := ⟨"far", 3, [.load .w8 0 (.imm Dt) 100, .ret], [.slot 0]⟩
def wide : Lin.Fn := ⟨"wide", 3,
  [Lin.Instr.ext "read" false 1 [.word (.imm 0), .out 8, .outMem (.imm (Dt + 12)) (.imm 4)] none, .ret],
  [.slot 0]⟩
def prog : Lin.Prog := ⟨[rd, far, wide], 0, 16⟩

/-- Two heaps that agree on the 16 bytes of the data region and differ outside it. -/
def h₁ : Flat.Heap := fun a => (a - Dt).toUInt8
def h₂ : Flat.Heap := fun a => if (a - Dt).toNat < 16 then (a - Dt).toUInt8 else 0xEE

/-- Runs the open semantics without imports for `n` steps from the entry of `g` with heap `h`. -/
def runFrom (g : Nat) (h : Flat.Heap) (n : Nat) : Option Lin.State :=
  (osem testCostModel Dt prog (fun _ => none)).run testOracle (linEntry g Flat.Frame.zero h World.init) n

/-- The returned word, events, clock, and the region's bytes of the state after `n` steps. -/
def summary (g : Nat) (h : Flat.Heap) (n : Nat) : Option (UInt64 × List Event × Nat × List UInt8) :=
  (runFrom g h n).map fun s =>
    (s.frame 0, s.world.events, s.clock, (List.range 16).map fun i => s.mem (Dt + UInt64.ofNat i))

-- `rd` reaches its `ret` after two steps from both heaps, with the same summary.
#guard (runFrom 0 h₁ 2).map (·.pc) == some 2
#guard summary 0 h₁ 2 == summary 0 h₂ 2
#guard (summary 0 h₁ 2).map (·.1) == some 3
-- The extern call wrote the oracle's bytes into the region's last four bytes.
#guard ((runFrom 0 h₁ 2).map fun s => s.mem (Dt + 12)) == some 9

-- `far` reads where the heaps differ, so its load is stuck in both runs.
#guard h₁ (Dt + 100) != h₂ (Dt + 100)
#guard (runFrom 1 h₁ 1).isNone && (runFrom 1 h₂ 1).isNone

-- `rd` keeps the first byte past the region.
#guard ((runFrom 0 h₁ 2).map fun s => s.mem (Dt + 16)) == some (h₁ (Dt + 16))
-- `wide` writes eight bytes from the region's last four, so the byte past the region changes.
#guard ((runFrom 2 h₁ 1).map fun s => s.mem (Dt + 16)) != some (h₁ (Dt + 16))

end Millipede.Tests.OpenLocal
