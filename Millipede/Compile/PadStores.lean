module

public import Millipede.Compile.RefDef

@[expose] public section

/-!
# The stores that zero padding at an export's exit

A function that a C caller or another module calls may leave a padded struct in memory the caller
lends, as a `&mut` referent or as the result behind the result pointer. `padStores` zeroes the
padding bytes that `Shape.padBits` flags in one such range, a word at a time, and
`RefDef.padExit` is those stores for every `&mut` referent and the result of a reference function.
The module front adds them to the code of the function that an export's name names.
-/

namespace Millipede

namespace Flat

/-- The statements `ss` one after another, then `.skip`. -/
def seqAll (ss : List Stmt) : Stmt := ss.foldr .seq .skip

/-- The mask that keeps the bytes of a word whose flag in `bits` is false and clears the others:
the word whose little-endian bytes are `0xFF` at each clear flag and zero at each set one. -/
def keepMask (bits : List Bool) : UInt64 := decodeLE (bits.map fun b => if b then 0 else 0xFF)

/-- The stores that zero the bytes flagged in the eight flags `bits` of the word at `base + off`: a
store of zero when every byte is flagged, a byte load and a word store when all but the first are,
a load, a mask and a store when some are, and nothing when none is. `RT` is the scratch slot. -/
def padWord (base : Operand) (off : Nat) (bits : List Bool) : List Stmt :=
  if bits.all id then [.store .w64 base (UInt64.ofNat off) (.imm 0)]
  else if bits == false :: List.replicate 7 true then
    [.load .w8 RT base (UInt64.ofNat off), .store .w64 base (UInt64.ofNat off) (.slot RT)]
  else if bits.any id then
    [.load .w64 RT base (UInt64.ofNat off), .bin .band RT (.slot RT) (.imm (keepMask bits)),
      .store .w64 base (UInt64.ofNat off) (.slot RT)]
  else []

/-- A store of a zero byte at `base + off` for each flag of `bits` that is set, the first flag at
`off`. -/
def padBytes (base : Operand) : Nat → List Bool → List Stmt
  | _, [] => []
  | off, b :: bs =>
    (if b then [.store .w8 base (UInt64.ofNat off) (.imm 0)] else []) ++ padBytes base (off + 1) bs

/-- The stores that zero the bytes flagged in `bits` from `base + off`: `n` words by `padWord`, then
a byte at a time. -/
def padWords (base : Operand) : Nat → Nat → List Bool → List Stmt
  | 0, off, bits => padBytes base off bits
  | n + 1, off, bits => padWord base off (bits.take 8) ++ padWords base n (off + 8) (bits.drop 8)

/-- The stores that zero the bytes flagged in `bits` from the address in `base`: a word at a
time for each whole word, then a byte at a time for the bytes after the last whole word. -/
def padStores (bits : List Bool) (base : Operand) : List Stmt := padWords base (bits.length / 8) 0 bits

/-- The stores that zero the padding of the `&mut` referents of a reference function whose
parameters from number `j` have the modes `m`. The referent of a parameter with the parameters `ts`
after it has its address in frame slot `FR + ts.length`, as `RModes.refRanges` reads it. -/
def _root_.Millipede.RModes.padExit : {ps os : List Ty} → RModes ps os → List Stmt
  | _, _, .nil => []
  | _, _, .own m => m.padExit
  | _, _, .shr m => m.padExit
  | _, _, .mut (t := t) (ps := ts) m =>
    padStores (Shape.padBits t.data.shape) (.slot (FR + ts.length)) ++ m.padExit

/-- The stores at the exit of reference function `d` that zero the padding of its `&mut` referents
and, when the result goes through the result pointer, which is then in `RA`, of its result. -/
def _root_.Millipede.RefDef.padExit (d : RefDef) : List Stmt :=
  d.modes.padExit ++ (if resPtr d.ret then padStores (Shape.padBits d.ret.data.shape) (.slot RA) else [])

end Flat

end Millipede
