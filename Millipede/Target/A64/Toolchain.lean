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

namespace Millipede

namespace A64

open Millipede.Backend (roundUp16)

/-- How AArch64 code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, the permanently undefined instruction `udf #0`, in the gaps. -/
@[expose]
public def textLayout : Backend.TextLayout :=
  { machine := .aarch64, fnAlign := 16, padByte := 0 }

/-- The registers the reactor zeroes, all but `sp`, so that no value is ever undefined. -/
@[expose]
public def zeroedRegs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
    .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The number of eight-byte words cleared by one chunk of `zeroRoot`, so every word's offset fits
the 12-bit scaled offset field of `str`. -/
@[expose]
public def zeroChunkWords : Nat :=
  4096

/-- The stores of a zero `x0` that clear `count` values of `width` bytes starting at `x16`. -/
@[expose]
public def zeroChunk (width : Flat.Width) (count : Nat) : List Instr :=
  (List.range count).map fun i => .str width .x0 .x16 (width.bytes * i)

/-- Step the zeroing base register `x16` forward by `bytes` through `x17`, when `bytes` fits in
the 16-bit immediate of `movz`. -/
@[expose]
public def stepBase (bytes : Nat) : List Instr :=
  [.movz .x17 bytes 0, .reg .add .x16 .x16 .x17]

/-- The instructions that clear the `rootBytes` bytes at `sp`: copy `sp` into `x16`, clear full
chunks of 4096 eight-byte words while advancing `x16` by 32768 bytes through `x17`, clear the
remaining eight-byte words, and, when trailing bytes remain, advance `x16` past those words and
clear them. -/
@[expose]
public def zeroRoot (rootBytes : Nat) : List Instr :=
  let words := rootBytes / 8
  [.addImm .x16 .sp 0] ++
    (List.range (words / zeroChunkWords)).flatMap
      (fun _ => zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
    zeroChunk .w8 (words % zeroChunkWords) ++
    if rootBytes % 8 = 0 then []
    else stepBase (8 * (words % zeroChunkWords)) ++ zeroChunk .w1 (rootBytes % 8)

/-- The instructions of the reactor, `_start`: zero every register, push a frame record with a
null link, reserve and zero the root, call `init` on it, then call `step` on it forever. -/
@[expose]
public def reactorInstrs (stub : ReactorStub) : List Instr :=
  zeroedRegs.map (fun r => .movz r 0 0) ++ pushRecord ++ moveSp true (roundUp16 stub.rootBytes) ++
    zeroRoot stub.rootBytes ++
    [.addImm .x0 .sp 0, .bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
@[expose]
public def reactorStack (rootBytes : Nat) : Nat :=
  16 + roundUp16 rootBytes

/-- The instructions the reactor runs up to its call of `init`, and on each round of its loop. -/
@[expose]
public def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  let words := rootBytes / 8
  let zeroLen :=
    1 + words / zeroChunkWords * (zeroChunkWords + 2) + words % zeroChunkWords +
      if rootBytes % 8 = 0 then 0 else 2 + rootBytes % 8
  (zeroedRegs.length + 4 + (moveSp true (roundUp16 rootBytes)).length + zeroLen + 2, 3)

/-- The number of instructions selection gives for an allocated function, labels included. -/
@[expose]
public def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return instrs.length

/-- What the machine runs a loaded program against: its executable regions, no entry of a C
function, the system calls of Linux and the oracle. -/
public abbrev machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  Backend.linuxEnv oracle loaded

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register and flag undefined, and no events. -/
@[expose]
public def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    pc := BitVec.ofNat 64 loaded.entry, flags := Flags.undefined, mem := loaded.memory,
    world := [] }

/-- AArch64 Linux: AArch64 under AAPCS64 with the data the link adds. -/
public abbrev link : Link.LinkTarget where
  toSelTarget := target
  inhabited := (inferInstance : Inhabited Reg)
  name := "aarch64-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits _ := true
  stubStack := reactorStack
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode := "A64.reactorInstrs, run by Millipede.A64.reactorRun"
  loadEnv := machEnv
  withC := Backend.MachEnv.withC
  start := startState
  -- an address is the entry of a C function when the environment's entry there is made from the
  -- symbol and signature, which excludes a result through a hidden pointer
  cMade env addr sym sig :=
    ∃ entry, env.cEntryAt addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry

/-- The toolchain of AArch64 Linux. -/
public abbrev linuxToolchain : Toolchain :=
  link.toolchain

/-- The target AArch64 Linux. -/
public abbrev linux : Target :=
  link.target

end A64

end Millipede
