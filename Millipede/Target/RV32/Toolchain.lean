module

public import Millipede.Target.RV32.Select
public import Millipede.Target.RV32.Asm
public import Millipede.Target.RV32.Target
public import Millipede.Link.Target
public import Millipede.Backend.Emit
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain

/-!
# The RISC-V 32 Linux target

`RV32.link` is RISC-V 32 Linux as a `LinkTarget`: RISC-V 32 under the standard convention with
the data the link adds. `RV32.linuxToolchain` is its toolchain and `RV32.linux` its target, which
joins the toolchain with the trusted model of the machine.
-/

namespace Millipede

namespace RV32

open Millipede.Backend (roundUp16)

/-- How RISC-V 32 code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, which are an illegal instruction, in the gaps. -/
@[expose] public def textLayout : Backend.TextLayout :=
  { machine := .riscv32, fnAlign := 16, padByte := 0 }

/-- The registers the reactor zeroes, all but `zero` and `sp`, so no value is ever undefined. -/
@[expose] public def zeroedRegs : List Reg :=
  [.ra, .gp, .tp, .t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .s2, .s3, .s4,
    .s5, .s6, .s7, .s8, .s9, .s10, .s11, .t3, .t4, .t5, .t6]

/-- The `count` stores of `zero` of `width` bytes at `sp + start + width * i`. -/
@[expose] public def zeroStores (width : MemWidth) (start count : Nat) : List Instr :=
  (List.range count).flatMap fun i =>
    let at_ := addressFor .sp (start + width.bytes * i)
    at_.code ++ [.store width .zero at_.base at_.offset]

/-- The stores of `zero` that clear the `rootBytes` bytes at `sp`: words, then single bytes. -/
@[expose] public def zeroRoot (rootBytes : Nat) : List Instr :=
  zeroStores .w4 0 (rootBytes / 4) ++ zeroStores .w1 (4 * (rootBytes / 4)) (rootBytes % 4)

/-- The instructions of the reactor before it calls `init`: zero every register, push a frame
record with a null link, and reserve and zero the root. -/
@[expose] public def reactorPrefix (rootBytes : Nat) : List Instr :=
  zeroedRegs.map (fun r => .imm .addi r .zero 0) ++ pushRecord ++
    moveSp true (roundUp16 rootBytes) ++
    zeroRoot rootBytes

/-- The instructions of the reactor, `_start`: zero every register, push a frame record with a
null link, reserve and zero the root, call `init` on it, then call `step` on it forever. -/
@[expose] public def reactorInstrs (stub : ReactorStub) : List Instr :=
  reactorPrefix stub.rootBytes ++
    [.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step, .j 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
@[expose] public def reactorStack (rootBytes : Nat) : Nat :=
  16 + roundUp16 rootBytes

/-- The instructions the reactor runs up to its call of `init`, and on each round of its loop. -/
@[expose] public def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  ((reactorPrefix rootBytes).length + 2, 3)

/-- The number of instructions selection gives for an allocated function, labels included. -/
@[expose] public def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return instrs.length

/-- What the machine runs a loaded program against: its executable regions, no entry of a C
function, the system calls of Linux and the oracle. -/
public abbrev machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  Backend.linuxEnv oracle loaded

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register undefined, and no events. -/
@[expose] public def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat 32 loaded.stackPointer) else none,
    pc := BitVec.ofNat 32 loaded.entry, mem := loaded.memory, world := [] }

/-- The RISC-V 32 Linux target: RISC-V 32 under the standard convention with the data the link
adds. -/
public abbrev link : Link.LinkTarget where
  toSelTarget := target
  inhabited := (inferInstance : Inhabited Reg)
  name := "riscv32-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits _ := true
  stubStack := reactorStack
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode := "RV32.reactorInstrs"
  loadEnv := machEnv
  withC := Backend.MachEnv.withC
  start := startState
  -- an address is the entry of a C function when the environment's entry there is made from the
  -- symbol and signature, which excludes a result through a hidden pointer
  cMade env addr sym sig :=
    ∃ entry,
      env.cEntryAt addr (wordBits := 32) = some entry ∧ CEntry.ofSig addr sym sig .w32 = .ok entry

/-- The toolchain of RISC-V 32 Linux. -/
public abbrev linuxToolchain : Toolchain :=
  link.toolchain

/-- The target RISC-V 32 Linux. -/
public abbrev linux : Target :=
  link.target

end RV32

end Millipede
