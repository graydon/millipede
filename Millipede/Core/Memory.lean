module

/-!
# Byte memory

The byte-addressed memory shared by the semantics of Flat, Lin and the machine models. A memory
maps each address to a byte, and an address is accessible only when it lies in one of the
memory's regions, so an access outside them is stuck. Words are read and written little-endian,
the byte order of every target Millipede supports.
-/

namespace Millipede

/-- A region of addresses `[base, base + size)` and whether it may be written. -/
public structure Region where
  /-- the first address -/
  base : Nat
  /-- the number of bytes -/
  size : Nat
  /-- whether the region may be written -/
  writable : Bool
  deriving @[expose] DecidableEq, Repr, Inhabited

/-- Whether an address lies in a region. -/
@[expose] public def Region.contains (region : Region) (addr : Nat) : Bool :=
  region.base ≤ addr && addr < region.base + region.size

/-- A byte memory: the bytes at every address, and the regions that may be accessed. -/
public structure Memory where
  /-- the byte at each address -/
  bytes : Nat → UInt8
  /-- the accessible regions -/
  regions : List Region

namespace Memory

/-- Whether `count` bytes from `addr` may be read. -/
@[expose] public def readable (mem : Memory) (addr count : Nat) : Bool :=
  (List.range count).all fun i => mem.regions.any fun r => r.contains (addr + i)

/-- Whether `count` bytes from `addr` may be written. -/
@[expose] public def writable (mem : Memory) (addr count : Nat) : Bool :=
  (List.range count).all fun i => mem.regions.any fun r => r.writable && r.contains (addr + i)

/-- The `count` bytes from `addr`, lowest address first. -/
@[expose] public def readBytes (mem : Memory) (addr count : Nat) : List UInt8 :=
  (List.range count).map fun i => mem.bytes (addr + i)

/-- The little-endian number held in `count` bytes from `addr`. -/
@[expose] public def readNat (mem : Memory) (addr count : Nat) : Nat :=
  (List.range count).foldr (fun i acc => acc * 256 + (mem.bytes (addr + i)).toNat) 0

/-- Write a list of bytes from `addr`. -/
@[expose] public def writeBytes (mem : Memory) (addr : Nat) (data : List UInt8) : Memory :=
  { mem with
    bytes := fun a =>
      if addr ≤ a ∧ a < addr + data.length then data.getD (a - addr) 0 else mem.bytes a }

/-- The little-endian bytes of the low `count` bytes of a number. -/
@[expose] public def natBytes (value count : Nat) : List UInt8 :=
  (List.range count).map fun i => UInt8.ofNat (value / 256 ^ i)

/-- Write the low `count` bytes of a number little-endian from `addr`. -/
@[expose] public def writeNat (mem : Memory) (addr count value : Nat) : Memory :=
  mem.writeBytes addr (natBytes value count)

/-- A writable run is readable. -/
public theorem readable_of_writable {mem : Memory} {addr count : Nat}
    (writable : mem.writable addr count = true) : mem.readable addr count = true := by
  simp only [Memory.writable, Memory.readable, List.all_eq_true, List.any_eq_true,
    Bool.and_eq_true] at writable ⊢
  intro i lt
  obtain ⟨region, member, -, contains⟩ := writable i lt
  exact ⟨region, member, contains⟩

end Memory

end Millipede
