module

public import Millipede.Target.A64.Select
public import Millipede.Object.MachO.Load
public import Millipede.Object.MachO.Write
public import Millipede.Object.Link

@[expose] public section

/-!
# arm64 macOS: the start sequence

A macOS program starts at the entry function `mp_mac_start`, which dyld calls with registers that
the model does not fix. The function runs the start sequence `startIs`, which sets the flags and
every register but `sp` to zero, and then branches to the program's `main`, so the program starts
in the state that the arm64 Linux loader gives. The loader model of macOS checks for the sequence
with `startAt` and starts the process after it.
-/

namespace Millipede.A64.Mac

/-- The routine that performs a system call, which the libSystem backend adds. -/
def sysSym : String := "mp_mac_sys"
/-- The entry function. -/
def startSym : String := "mp_mac_start"

/-! ## The start sequence -/

/-- The start sequence, which sets every register but `sp` to zero and then clears the flags by
adding 1 to `x0`, which is zero, into `xzr`. -/
def startIs : List Instr :=
  ((List.range 31).map fun k => .mov .z true (BitVec.ofNat 5 k) 0 0) ++
    [.addImm true false true 31 0 1 false]

/-- The bytes of the start sequence. -/
def startBytes : List UInt8 := startIs.flatMap bytes

/-- The address where the start sequence at the entry of `img` branches to, or `none` when the
bytes at the entry are not the start sequence followed by `b imm26`. -/
def startAt (img : Image) : Option UInt64 :=
  let n := startBytes.length
  let bs := (List.range (n + 4)).map fun i => img.byteAt (img.entry + UInt64.ofNat i)
  let w : Nat := (bs.drop n).foldr (fun b acc => acc * 256 + b.toNat) 0
  if bs.take n = startBytes ∧ w / 2 ^ 26 = 5 then
    let imm := w % 2 ^ 26
    let off : UInt64 := UInt64.ofNat (if imm < 2 ^ 25 then 4 * imm else 4 * imm + (2 ^ 64 - 2 ^ 28))
    some (img.entry + UInt64.ofNat n + off)
  else none

/-- `mp_mac_start`, the start sequence and a branch to `main`. -/
def startFn (mainSym : String) : Asm.Fn arch where
  name := startSym
  entry := ops startIs ++ [.fix .branch26 (.b false 0) (.sym mainSym)]
  blocks := []

/-! ## The process model -/

/-- The stack top of the model, which lies in the user address space of arm64 macOS. -/
def stackTop : UInt64 := 0x7ff000000000

end Millipede.A64.Mac
