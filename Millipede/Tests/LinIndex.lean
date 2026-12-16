module

public import Millipede.Backend.Pipeline.IndexAddr
meta import Millipede.Backend.Pipeline.IndexAddr

/-!
# Tests of addressing by base, index and scale

Each test runs `Backend.fuseIndex` on hand-written Lin code and checks which loads and stores
become indexed. Slot 0 is the base, slot 1 the index, slot 2 the product and slot 3 the address.
An element of eight bytes is indexed with a scale of 3 and one of a byte with a scale of 0, and
an access is left as it is when a label comes between it and its address, when the address
overwrites its own base, or when the element size is not a power of two up to 8.

The suite catches a seeded bug: dropping the condition `base ≠ .loc t` from `addrParts` makes the
test of `ownBase` fail.
-/

namespace Millipede.Tests.LinIndex

open Millipede.Lin
open Millipede.Backend (fuseIndex)

/-- `a[i]` of eight-byte elements, loaded, then stored back. -/
def eight : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .load 4 .w8 (.loc 3) 0,
   .bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .store .w8 (.loc 3) 8 (.loc 4),
   .ret []]

#guard fuseIndex eight =
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .loadIdx 4 .w8 (.loc 0) (.loc 1) 3 0,
   .bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2),
   .storeIdx .w8 (.loc 0) (.loc 1) 3 8 (.loc 4), .ret []]

/-- `a[i]` of bytes, whose address is a single add. -/
def bytes : List (Instr Nat) := [.bin 3 .add (.loc 0) (.loc 1), .load 4 .w1 (.loc 3) 0, .ret []]

#guard fuseIndex bytes = [.bin 3 .add (.loc 0) (.loc 1), .loadIdx 4 .w1 (.loc 0) (.loc 1) 0 0, .ret []]

/-- A label between the address and the load: a jump may reach the load with another address. -/
def labelled : List (Instr Nat) :=
  [.bin 3 .add (.loc 0) (.loc 1), .label 7, .load 4 .w1 (.loc 3) 0, .ret []]

#guard fuseIndex labelled = labelled

/-- An address that overwrites its own base. -/
def ownBase : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 0 .add (.loc 0) (.loc 2), .load 4 .w8 (.loc 0) 0, .ret []]

#guard fuseIndex ownBase = ownBase

/-- Twelve-byte elements, whose size is no scale: the product stays, and the add is the index. -/
def twelve : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 12), .bin 3 .add (.loc 0) (.loc 2), .load 4 .w4 (.loc 3) 0, .ret []]

#guard fuseIndex twelve =
  [.bin 2 .mul (.loc 1) (.imm 12), .bin 3 .add (.loc 0) (.loc 2), .loadIdx 4 .w4 (.loc 0) (.loc 2) 0 0,
   .ret []]

end Millipede.Tests.LinIndex
