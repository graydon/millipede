module

public import Millipede.Target.A64.Select
public import Millipede.Object.MachO.Load
public import Millipede.Object.MachO.Write
public import Millipede.Object.Link

@[expose] public section

/-!
# arm64 macOS

A macOS program makes system calls with `svc #0x80`, the call number in `x16`, the arguments in
`x0` to `x2` and the result in `x0`. On an error the kernel sets the carry flag and puts the
positive error number in `x0`, where Linux returns the negated error number. The arm64 macOS
backend selects every program as for arm64 Linux and then makes two changes to the selected
program, so selection, register allocation and the budget check are those of Linux:

* every `svc #0` becomes `bl mp_mac_sys`, a routine that the backend adds to the program and that
  takes the Linux call number in `x8` and the arguments in `x0` to `x2`, as `svc #0` does on
  Linux;
* the entry function is `mp_mac_start`, the start sequence `startIs`, which sets the flags and
  every register but `sp` to zero, followed by a branch to the program's `main`.

`mp_mac_sys` makes the macOS call whose number belongs to the Linux one in `x8`: `exit` is 1,
and `read` 63 and `write` 64 become 3 and 4 by subtracting 60. After the call it negates `x0` when
the carry flag is set, so the result is the Linux one, and it restores `x1`, which it keeps in
`x17` across the call. It changes only `x0`, `x16`, `x17`, `x30` and the flags. The selector
treats `x0` as destroyed by an extern call and `x16` and `x17` as scratch registers, while `x30`
holds nothing between a function's entry, which saves it in the frame, and its return, which
reloads it.

The model of the system is `macos`, the Linux-shaped system-call model with macOS's numbers and
registers, in which a failed call sets the carry flag and puts the negated result word in `x0`.
-/

namespace Millipede.A64.Mac

/-- The routine that performs a system call. -/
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

/-! ## The system-call routine -/

/-- `mp_mac_sys`. It keeps `x1` in `x17` across the call, because the kernel clears `x1`. Block 0
restores `x1` and returns, block 1 makes `exit`, and block 2 is a branch to itself after it. -/
def sysFn : Asm.Fn arch where
  name := sysSym
  entry :=
    ops [.addImm true true true 31 8 93 false] ++ [.fix .cond19 (.bcond .eq 0) (.label 1)] ++
    ops [.addImm true true false 16 8 60 false, .logReg .orr true 17 31 1, .svc 0x80] ++
    [.fix .cond19 (.bcond .cc 0) (.label 0)] ++ ops [.addReg true true false 0 31 0]
  blocks := [
    ops [.logReg .orr true 1 31 17, .ret 30],
    ops [.mov .z true 16 1 0, .svc 0x80],
    [.fix .branch26 (.b false 0) (.label 2)]]

/-- `mp_mac_start`, the start sequence and a branch to `main`. -/
def startFn (mainSym : String) : Asm.Fn arch where
  name := startSym
  entry := ops startIs ++ [.fix .branch26 (.b false 0) (.sym mainSym)]
  blocks := []

/-! ## The program for macOS -/

/-- A symbolic instruction with `svc #0` replaced by a call of `mp_mac_sys`. -/
def patchSI : SI → SI
  | .op (.svc 0) => .fix .branch26 (.b true 0) (.sym sysSym)
  | i => i

/-- A function with every `svc #0` replaced. -/
def patchFn (f : Asm.Fn arch) : Asm.Fn arch :=
  { f with entry := f.entry.map patchSI, blocks := f.blocks.map (·.map patchSI) }

/-- The program for macOS: every `svc #0` replaced by a call of `mp_mac_sys`, and the routine and
the start function added, the start function as the entry. -/
def patch (A : Asm.Prog arch) : Asm.Prog arch :=
  let mainSym := ((A.funs[A.main]?).map (·.name)).getD ""
  { A with funs := A.funs.map patchFn ++ [startFn mainSym, sysFn], main := A.funs.length }

/-! ## The model of the system -/

/-- Whether a result word is a negated error number, `-4095` to `-1`. -/
def isErr (v : UInt64) : Bool := 0xFFFFFFFFFFFFF001 ≤ v

/-- The registers after a macOS system call whose result in the Linux convention is `v`: on an
error `x0` holds the negated word and the carry flag is set, and otherwise `x0` holds `v` and the
carry flag is clear. `x1` is zero, as the kernel leaves it for these calls. -/
def setRet (v : UInt64) (r : Regs) : Regs :=
  { (r.set 0 (if isErr v then 0 - v else v)).set 1 0 with flags := { r.flags with c := isErr v } }

/-- The stack top of the model, which lies in the user address space of arm64 macOS. -/
def stackTop : UInt64 := 0x7ff000000000

/-- The arm64 macOS process and system-call model. It lays out segments in 16 KiB pages and places
the stack below `stackTop`. A system call takes its number in `x16`, 1 for `exit`, 3 for `read`
and 4 for `write`, from `bsd/kern/syscalls.master`, and its arguments in `x0` to `x2`, and
returns as `setRet` says. At entry every register except `sp` is `0`, which is what the start
sequence makes true. -/
def macos : Abi isa :=
  Abi.linux 14 stackTop
    (fun entry sp => ⟨fun k => if k = 31 then sp else 0, entry, ⟨false, false, false, false⟩⟩)
    ⟨3, 4, 1⟩ ⟨fun r => r.x 16, fun i r => r.x (BitVec.ofNat 5 i), setRet⟩

/-- The format of arm64 macOS: the Mach-O writer, and as loader model `MachO.loadStart`, which
starts the process after the start sequence. -/
def fmt : Format isa macos where
  write := MachO.write MachO.Config.a64Macos macos.pageBits macos.stackTop
  load := MachO.loadStart MachO.Config.a64Macos macos startAt

/-- The linker settings for macOS: 16 KiB pages filled to the end, the code above `__PAGEZERO` and
the header page, the entry at `mp_mac_start`, and the stack bound rounded up to whole pages. -/
def linkConfig (stackSize : Nat) : Link.Config :=
  { pageBits := 14, stackTop := macos.stackTop, base := 2 ^ 32 + 2 ^ 14, entry := startSym,
    stackSize := (stackSize + 2 ^ 14 - 1) / 2 ^ 14 * 2 ^ 14, fullPages := true }

/-- The instructions a system call adds to its block on macOS: `bl` and the routine's longest
path, less the `svc` they replace. -/
def sysInstrs : Nat := 9

/-- The macOS cost model, which is `A64.κ` with `ext` raised by `sysInstrs`. -/
def κ : CostModel := { A64.κ with ext := A64.κ.ext + sysInstrs }

end Millipede.A64.Mac
