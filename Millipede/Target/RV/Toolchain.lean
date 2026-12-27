module

public import Millipede.Target.RV.Target
public import Millipede.Link.Target
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain

/-!
# Shared RISC-V Linux target helpers

Reactor prologue, zeroing stores, initial state, and `LinkTarget` constructor shared between
RV32 and RV64.
-/

namespace Millipede.RV

open Millipede.Backend (roundUp16)

/-- How RISC-V code is laid out in `.text`: each function at a multiple of 16 bytes, with zero
bytes, which are an illegal instruction, in the gaps. -/
@[expose] public def textLayoutWith (machine : _root_.Millipede.Obj.Machine) : Backend.TextLayout :=
  { machine, fnAlign := 16, padByte := 0 }

/-- The registers the reactor zeroes, all but `zero` and `sp`, so no value is ever undefined. -/
@[expose] public def zeroedRegs : List Reg :=
  [.ra, .gp, .tp, .t0, .t1, .t2, .s0, .s1, .a0, .a1, .a2, .a3, .a4, .a5, .a6, .a7, .s2, .s3, .s4,
    .s5, .s6, .s7, .s8, .s9, .s10, .s11, .t3, .t4, .t5, .t6]

/-- The `count` stores of `zero` of `width` bytes at `sp + start + width * i`. -/
@[expose] public def zeroStoresWith {W : Type} (xlen nDigits : Nat) (wBytes : W → Nat)
    (width : W) (start count : Nat) : List (Instr W) :=
  (List.range count).flatMap fun i =>
    let at_ := addressForWith xlen nDigits .sp (start + wBytes width * i)
    at_.code ++ [.store width .zero at_.base at_.offset]

/-- The stores of `zero` that clear the `rootBytes` bytes at `sp`: words, then single bytes. -/
@[expose] public def zeroRootWith {W : Type} (xlen nDigits : Nat) (wBytes : W → Nat)
    (wordWidth byteWidth : W) (wordBytes : Nat) (rootBytes : Nat) : List (Instr W) :=
  zeroStoresWith xlen nDigits wBytes wordWidth 0 (rootBytes / wordBytes) ++
    zeroStoresWith xlen nDigits wBytes byteWidth
      (wordBytes * (rootBytes / wordBytes)) (rootBytes % wordBytes)

/-- The instructions of the reactor before it calls `init`: zero every register, push a frame
record with a null link, and reserve and zero the root. -/
@[expose] public def reactorPrefixWith {W : Type} (xlen nDigits : Nat) (wBytes : W → Nat)
    (wordWidth byteWidth : W) (wordBytes : Nat) (rootBytes : Nat) : List (Instr W) :=
  zeroedRegs.map (fun r => .imm .addi r .zero 0) ++ pushRecordWith wordWidth wordBytes ++
    moveSpWith xlen nDigits true (roundUp16 rootBytes) ++
    zeroRootWith xlen nDigits wBytes wordWidth byteWidth wordBytes rootBytes

/-- The instructions of the reactor, `_start`: zero every register, push a frame record with a
null link, reserve and zero the root, call `init` on it, then call `step` on it forever. -/
@[expose] public def reactorInstrsWith {W : Type} (xlen nDigits : Nat) (wBytes : W → Nat)
    (wordWidth byteWidth : W) (wordBytes : Nat) (stub : ReactorStub) : List (Instr W) :=
  reactorPrefixWith xlen nDigits wBytes wordWidth byteWidth wordBytes stub.rootBytes ++
    [.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step, .j 0]

/-- The bytes of stack the reactor's frame occupies: the frame record and the root. -/
@[expose] public def reactorStack (rootBytes : Nat) : Nat :=
  16 + roundUp16 rootBytes

/-- The instructions the reactor runs up to its call of `init`, and on each round of its loop. -/
@[expose] public def reactorStepsWith {W : Type} (xlen nDigits : Nat) (wBytes : W → Nat)
    (wordWidth byteWidth : W) (wordBytes : Nat) (rootBytes : Nat) : Nat × Nat :=
  ((reactorPrefixWith xlen nDigits wBytes wordWidth byteWidth wordBytes rootBytes).length + 2, 3)

/-- The number of instructions selection gives for an allocated function, labels included. -/
@[expose] public def codeLengthWith {W : Type} (select : Lin.Fn (Lin.Loc Reg) → Except String (List (Instr W)))
    (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return instrs.length

/-- What the machine runs a loaded program against: its executable regions, no entry of a C
function, the system calls of Linux and the oracle. -/
public abbrev machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  Backend.linuxEnv oracle loaded

/-- The state Linux starts a loaded program in, as the model has it: the program counter at the
entry, `sp` at the top of the stack, every other register undefined, and no events. -/
@[expose] public def startState (xlen : Nat) (loaded : Loader.Loaded) : MachState xlen :=
  { regs := fun reg => if reg = .sp then some (BitVec.ofNat xlen loaded.stackPointer) else none,
    pc := BitVec.ofNat xlen loaded.entry, mem := loaded.memory, world := [] }

/-- Build a `Link.LinkTarget` for RISC-V from target-specific parameters. -/
public abbrev linkTargetOf {W : Type} (xlen : Nat) (wordWidth : W) (wordBytes : Nat)
    (wBytes : W → Nat) (decodeBytes : List UInt8 → Option (MachInstr W))
    (assemble : List (Instr W) → Except String Backend.AsmOut)
    (kit : Backend.SelKit Reg (Instr W))
    (name : String) (textLayout : Backend.TextLayout)
    (reactorInstrs : ReactorStub → List (Instr W))
    (stubSteps : Nat → Nat × Nat)
    (codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat)
    (entryCode : String)
    (start : Loader.Loaded → MachState xlen) : Link.LinkTarget where
  toSelTarget := targetWith xlen wordWidth wordBytes wBytes decodeBytes assemble kit
  inhabited := (inferInstance : Inhabited Reg)
  name := name
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits _ := true
  stubStack := reactorStack
  stubSteps := stubSteps
  codeLength := codeLength
  entryCode := entryCode
  loadEnv := machEnv
  withC := Backend.MachEnv.withC
  start := start
  cMade env addr sym sig :=
    ∃ entry, env.cEntryAt addr (wordBits := xlen) = some entry ∧
      CEntry.ofSig addr sym sig (if xlen = 32 then .w32 else .w64) = .ok entry

end Millipede.RV
