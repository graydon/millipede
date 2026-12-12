module

public import Millipede.Target.A64.SelectCorrect
public import Millipede.Backend.Emit
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain
public import Millipede.Link.Target

/-!
# The AArch64 Linux target

`A64.link` is AArch64 Linux as a `LinkTarget`: AArch64 under AAPCS64 with the data the link adds.
`A64.linuxToolchain` is its toolchain and `A64.linux` its target, which joins the toolchain with the
trusted model of the machine.
-/

@[expose] public section

namespace Millipede

namespace A64

open Millipede.Backend (roundUp16)

/-- How AArch64 code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, the permanently undefined instruction `udf #0`, in the gaps. -/
def textLayout : Backend.TextLayout := { machine := .aarch64, fnAlign := 16, padByte := 0 }

/-- The registers the reactor zeroes, all but `sp`, so that no value is ever undefined. -/
def zeroedRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The stores of a zero `x0` that clear the `rootBytes` bytes at `sp`: words, then single bytes. -/
def zeroRoot (rootBytes : Nat) : List Instr :=
  (List.range (rootBytes / 8)).map (fun i => .str .w8 .x0 .sp (8 * i)) ++
    (List.range (rootBytes % 8)).map fun i => .str .w1 .x0 .sp (8 * (rootBytes / 8) + i)

/-- The instructions of the reactor, `_start`: zero every register, push a frame record with a
null link, reserve and zero the root, call `init` on it, then call `step` on it forever. -/
def reactorInstrs (stub : ReactorStub) : List Instr :=
  zeroedRegs.map (fun r => .movz r 0 0) ++
  pushRecord ++
  moveSp true (roundUp16 stub.rootBytes) ++ zeroRoot stub.rootBytes ++
  [.addImm .x0 .sp 0, .bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
def reactorStack (rootBytes : Nat) : Nat := 16 + roundUp16 rootBytes

/-- The instructions the reactor runs up to its call of `init`, and on each round of its loop. -/
def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  (zeroedRegs.length + 4 + (moveSp true (roundUp16 rootBytes)).length + rootBytes / 8 +
    rootBytes % 8 + 2, 3)

/-- The number of instructions selection gives for an allocated function, labels left out. -/
def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return (instrs.filter fun | .label _ => false | _ => true).length

/-- What the machine runs a loaded program against: its executable regions, no entry of a C
function, the system calls of Linux and the oracle. -/
abbrev machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv := Backend.linuxEnv oracle loaded

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register and flag undefined, and no events. -/
def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    pc := BitVec.ofNat 64 loaded.entry, flags := Flags.undefined, mem := loaded.memory,
    world := [] }

/-- AArch64 Linux: AArch64 under AAPCS64 with the data the link adds. The reactor's frame holds
its root when the root's words are in reach of a store's offset from `sp`. -/
abbrev link : Link.LinkTarget where
  toSelTarget := target
  inhabited := (inferInstance : Inhabited Reg)
  name := "aarch64-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits stub := decide (roundUp16 stub.rootBytes ≤ frameReach)
  stubStack := reactorStack
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode := "A64.reactorInstrs, run by Millipede.A64.reactorRun"
  loadEnv := machEnv
  start := startState
  -- an address is the entry of a C function when the environment's entry there is made from the
  -- symbol and signature, which excludes a result through a hidden pointer
  cMade env addr sym sig :=
    ∃ entry, env.cEntryAt addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry

/-- The toolchain of AArch64 Linux. -/
abbrev linuxToolchain : Toolchain := link.toolchain

/-- The target AArch64 Linux. -/
abbrev linux : Target := link.target

end A64

end Millipede
