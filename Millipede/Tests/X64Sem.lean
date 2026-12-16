module

public import Millipede.Target.X64.Sem
public import Millipede.Tests.CCallRealises
meta import Millipede.Target.X64.Sem
meta import Millipede.Tests.CCallRealises
public import Millipede.Target.X64.Decode
meta import Millipede.Target.X64.Decode
public import Millipede.Tests.X64Samples
meta import Millipede.Tests.X64Samples
public import Millipede.Target.X64.Asm
meta import Millipede.Target.X64.Asm

@[expose] public section

/-!
# Tests of the x86-64 machine model's system calls and calls of C

A program writes five bytes with `write`, calls a C function whose entry the loader marks, and
exits with the C function's result. The checks run it on the model and compare the events of
the run and the exit status with what the oracle answered. Recording the address of the buffer
in the `write` event, or failing to forget a caller-saved register after the C call, makes a
check fail. Further checks call a C function with eight arguments and two result words, and
push and pop an undefined register.

The last checks make the C calls `mix` and `two` of `Millipede.Tests.CCallRealises` on the machine,
with entries that `CEntry.ofSig` computes from their Core signatures, and compare each event with
the one Core's meaning of the call gives, and the memory and registers after the call with the
encodings of Core's final value and result. Recording the byte argument of `mix` as the whole
register, which holds bytes above it, makes the check of its event fail.
-/


namespace Millipede.X64.Tests

/-- The address of the code. -/
def semCodeBase : Nat := 0x400000

/-- The address of the data, which holds the bytes written, and the stack above it. -/
def semDataBase : Nat := 0x600000

/-- The address of the C function's entry, outside the code. -/
def semCEntry : Nat := 0x700000

/-- The program's instructions, with the C call's offset from its own address given. -/
def semProgram (callOffset : Int) : List MachInstr :=
  [.plain (.movRI .rsi semDataBase), .plain (.movRI .rax 1), .plain (.movRI .rdi 1),
   .plain (.movRI .rdx 5), .plain .syscall,
   .plain (.movRI .rdi 7), .callRel callOffset,
   .plain (.movRR .rdi .rax), .plain (.movRI .rax 60), .plain .syscall]

/-- The bytes of a list of machine instructions. -/
def encodeAll (instrs : List MachInstr) : List UInt8 :=
  instrs.flatMap fun instr => (encode instr).getD []

/-- The program's bytes. The call is the seventh instruction, so its address is the length of
the six before it. -/
def semCode : List UInt8 :=
  let callAddr : Nat := semCodeBase + (encodeAll ((semProgram 0).take 6)).length
  encodeAll (semProgram ((semCEntry : Int) - callAddr))

/-- The oracle: `write` writes all its bytes, the C function `answer` gives 42, and everything
else gives 0. -/
def semOracle : Oracle := fun _ call =>
  match call.name with
  | .syscall 1 => { result := call.bytesIn.length, bytesOut := [] }
  | .cfn "answer" => { result := 42, bytesOut := [] }
  | _ => { result := 0, bytesOut := [] }

/-- The machine the program runs against. -/
def semEnv : MachEnv where
  code := [{ base := semCodeBase, size := semCode.length, writable := false }]
  cEntries := [{ addr := semCEntry, symbol := "answer", arity := 1,
                 buffers := fun _ => { inputs := [], output := none } }]
  syscalls := SyscallSpec.linux
  oracle := semOracle

/-- The starting state: code and data in memory, `rsp` 16-byte aligned at the top of the data. -/
def semStart : MachState where
  regs := fun reg => if reg = .rsp then some (BitVec.ofNat 64 (semDataBase + 0x1000)) else some 0
  rip := BitVec.ofNat 64 semCodeBase
  flags := Flags.undefined
  mem :=
    { bytes := fun addr =>
        if semCodeBase ≤ addr && addr < semCodeBase + semCode.length then
          semCode.getD (addr - semCodeBase) 0
        else if semDataBase ≤ addr && addr < semDataBase + 5 then
          "hello".toUTF8.toList.getD (addr - semDataBase) 0
        else 0,
      regions := [{ base := semCodeBase, size := semCode.length, writable := false },
                  { base := semDataBase, size := 0x1000, writable := true }] }
  world := []

/-- The events and exit status of a run, or `none` when it does not exit. -/
def semOutcome : Option (World × Nat) :=
  match run semEnv 100 semStart with
  | .exited state => state.exitStatus.map fun status => (state.world, status)
  | _ => none

#guard semOutcome.map (·.2) == some 42
#guard (semOutcome.map fun outcome => outcome.1.map (·.call)) == some
  [{ name := .syscall 1, args := [1, 5], bytesIn := "hello".toUTF8.toList },
   { name := .cfn "answer", args := [7], bytesIn := [] },
   { name := .syscall 60, args := [42], bytesIn := [] }]

/-- The state after the C call: the result is in `rax` and `rdi` is undefined. -/
def semAfterCall : Option MachState :=
  match run semEnv 7 semStart with
  | .running state => some state
  | _ => none

#guard (semAfterCall.bind fun state => state.regs .rax) == some 42
#guard (semAfterCall.map fun state => (state.regs .rdi).isNone) == some true
#guard (semAfterCall.bind fun state => state.regs .rsp) ==
  some (BitVec.ofNat 64 (semDataBase + 0x1000))

/-- A call of C with `rsp` not 16-byte aligned is stuck. -/
def semMisaligned : Bool :=
  let start : MachState := { semStart with
    regs := fun reg => if reg = .rsp then some (BitVec.ofNat 64 (semDataBase + 0xFF8))
                       else some 0 }
  match run semEnv 100 start with
  | .stuck state => state.rip.toNat = semCodeBase + (encodeAll ((semProgram 0).take 6)).length
  | _ => false

#guard semMisaligned

/-- `lea` relative to `rip` gives the instruction's own address plus its offset. -/
def semLeaRel : Option (BitVec 64) :=
  let code : List UInt8 := (encode (.leaRel .rbx (-0x100))).getD []
  let start : MachState := { semStart with
    mem := { semStart.mem with bytes := fun addr => code.getD (addr - semCodeBase) 0 } }
  let env : MachEnv := { semEnv with
    code := [{ base := semCodeBase, size := code.length, writable := false }] }
  (step env start).bind fun state => state.regs .rbx

#guard semLeaRel == some (BitVec.ofNat 64 (semCodeBase - 0x100))

/-- A machine whose code is `instrs` at `semCodeBase`, with a C entry `wide` of eight arguments
and two result words at `semCEntry`, and the state at its start. -/
def wideRun (instrs : List MachInstr) (regs : Reg → Option (BitVec 64)) (steps : Nat) :
    Option MachState :=
  let code : List UInt8 := encodeAll instrs
  let env : MachEnv := { semEnv with
    code := [{ base := semCodeBase, size := code.length, writable := false }],
    cEntries := [{ addr := semCEntry, symbol := "wide", arity := 8, resultWords := 2,
                   buffers := fun _ => { inputs := [], output := none } }],
    oracle := fun _ call => { result := call.args.foldl (· + ·) 0 + 5 * 2 ^ 64, bytesOut := [] } }
  let start : MachState := { semStart with
    regs, mem := { semStart.mem with bytes := fun addr =>
      if semCodeBase ≤ addr ∧ addr < semCodeBase + code.length then code.getD (addr - semCodeBase) 0
      else 0 } }
  match run env steps start with
  | .running state => some state
  | _ => none

/-- Registers 1 to 6 in the argument registers, `rsp` 16-byte aligned. -/
def wideRegs : Reg → Option (BitVec 64) := fun reg =>
  if reg = .rsp then some (BitVec.ofNat 64 (semDataBase + 0x1000))
  else match cArgRegs.idxOf? reg with
    | some i => some (BitVec.ofNat 64 (i + 1))
    | none => some 0

/-- The C call of eight words reads the seventh and eighth from the stack, which two pushes put
there with `rsp` aligned again, and returns the two words of its result in `rax` and `rdx`. -/
def wideCall : Option MachState :=
  let callAddr : Nat := semCodeBase + (encodeAll [.plain (.movRI .rax 8), .plain (.push .rax),
    .plain (.movRI .rax 7), .plain (.push .rax)]).length
  wideRun [.plain (.movRI .rax 8), .plain (.push .rax), .plain (.movRI .rax 7),
    .plain (.push .rax), .callRel ((semCEntry : Int) - callAddr)] wideRegs 5

#guard (wideCall.map fun state => state.world.map (·.call.args)) == some [[1, 2, 3, 4, 5, 6, 7, 8]]
#guard (wideCall.bind fun state => state.regs .rax) == some (BitVec.ofNat 64 36)
#guard (wideCall.bind fun state => state.regs .rdx) == some 5

/-- Pushing an undefined register and popping it carries the undefined value through, and the
push is not stuck. -/
def undefinedRoundTrip : Option MachState :=
  wideRun [.plain (.push .rbx), .plain (.pop .r12)]
    (fun reg => if reg = .rbx then none else wideRegs reg) 2

#guard (undefinedRoundTrip.map fun state => (state.regs .r12).isNone) == some true

/-- A load of the bytes an undefined push wrote is stuck. -/
def undefinedLoad : Bool :=
  (wideRun [.plain (.push .rbx), .plain (.load64 .rax { base := .rsp, disp := 0 })]
    (fun reg => if reg = .rbx then none else wideRegs reg) 2).isNone

#guard undefinedLoad

/-! ## Calls of C that pass memory -/

section Extern
open Millipede.Core.Tests.Extern

/-- The address of `mix`'s exclusive structure. -/
def structAddr : Nat := semDataBase + 0x100
/-- The address of `mix`'s shared array. -/
def arrayAddr : Nat := semDataBase + 0x200
/-- The address of `mix`'s hidden result buffer. -/
def hiddenAddr : Nat := semDataBase + 0x300
/-- The address of `two`'s byte slice. -/
def sliceAddr : Nat := semDataBase + 0x400

/-- The byte at `addr` of the chunks of bytes `chunks`, each at its address, and 0 outside them. -/
def chunkByte (chunks : List (Nat × List UInt8)) (addr : Nat) : UInt8 :=
  match chunks.find? (fun chunk => chunk.1 ≤ addr && addr < chunk.1 + chunk.2.length) with
  | some chunk => chunk.2.getD (addr - chunk.1) 0
  | none => 0

/-- The machine state after one call of the C function `sym` with signature `sig` from the
argument registers `args`, with the chunks of bytes `chunks` at their addresses in memory and the oracle of
the Core tests. -/
def externCall (sym : String) (sig : Core.Sig) (args : List Nat) (chunks : List (Nat × List UInt8)) :
    Option MachState := do
  let entry ← (CEntry.ofSig semCEntry sym sig).toOption
  let code : List UInt8 := encodeAll [.callRel ((semCEntry : Int) - semCodeBase)]
  let env : MachEnv := { semEnv with
    code := [{ base := semCodeBase, size := code.length, writable := false }],
    cEntries := [entry], oracle := oracle }
  let start : MachState := { semStart with
    regs := fun reg =>
      if reg = .rsp then some (BitVec.ofNat 64 (semDataBase + 0x1000))
      else some (BitVec.ofNat 64 (args.getD (cArgRegs.idxOf reg) 0)),
    mem := { semStart.mem with bytes := chunkByte ((semCodeBase, code) :: chunks) } }
  step env start

/-- `mix` on the machine: the hidden pointer, `p` and `a` are addresses, and `k` is 5 under bytes
that a C callee ignores. -/
def mixMachine : Option MachState :=
  externCall "mix" mixSig [hiddenAddr, structAddr, arrayAddr, 0x1234_0005]
    [(structAddr, pairBytes 1 2),
     (arrayAddr, Memory.natBytes 3 8 ++ Memory.natBytes 4 8)]

#guard mixMachine.isSome && (mixMachine.map (·.world)) == (coreCall "mix" mixSig mixArgs).map (·.world)
#guard (mixMachine.map (·.mem.readBytes structAddr 16)) ==
  ((coreCall "mix" mixSig mixArgs).bind fun r => (r.finals.head?).bind (pairTy.encode .w64))
#guard (mixMachine.map (·.mem.readBytes hiddenAddr 24)) ==
  ((coreCall "mix" mixSig mixArgs).bind fun r => tripleTy.encode .w64 r.result)
#guard (mixMachine.bind (·.regs .rax)) == some (BitVec.ofNat 64 hiddenAddr)

/-- `two` on the machine: the slice is its address and length, then `x`. -/
def twoMachine : Option MachState :=
  externCall "two" twoSig [sliceAddr, 3, 6] [(sliceAddr, [10, 11, 12])]

#guard twoMachine.isSome && (twoMachine.map (·.world)) == (coreCall "two" twoSig twoArgs).map (·.world)
#guard (twoMachine.bind (·.regs .rax)) == some 20
#guard (twoMachine.bind (·.regs .rdx)) == some 30

end Extern

end Millipede.X64.Tests


/-! ### X64Encode -/

/-!
# Tests of the x86-64 encoder, decoder and assembler

The checks below decode the bytes of each instruction of `samples` and compare with the
original, and check the layout of jumps and the relocations of calls in assembled functions.
Changing the width of a field read by the decoder, such as the displacement of a `jcc`, makes
`roundTripFailures` non-empty.
-/


namespace Millipede.X64.Tests

/-- The samples whose decoded bytes do not give them back. -/
def roundTripFailures : List MachInstr :=
  samples.filter fun instr =>
    match encode instr with
    | some bytes => decode (bytes ++ [0x90, 0x90]) != some { instr, length := bytes.length }
    | none => true

#guard samples.length > 5000
#guard roundTripFailures = []

/-- A function with a forward jump that fits the short form only when a backward jump takes the
short form too, and a call. -/
def sampleFunction : List Instr :=
  [.push .rbp, .movRR .rbp .rsp, .label 0, .jcc .e 1] ++
    (List.replicate 31 (.load64 .rax { base := .rbp, disp := -8 })) ++
    [.jmp 0, .label 1, .call "callee", .pop .rbp, .ret]

#guard match assemble sampleFunction with
  | .ok out =>
    out.bytes.length = 4 + 2 + 31 * 4 + 2 + 5 + 2 &&
    out.relocs == [{ offset := 4 + 2 + 124 + 2 + 1, symbol := "callee", kind := .pc32,
                     addend := -4 }] &&
    out.labels == [{ label := 0, offset := 4 }, { label := 1, offset := 4 + 2 + 124 + 2 }]
  | .error _ => false

/-- A function whose forward and backward jumps are out of reach of the short form. -/
def longJumpFunction : List Instr :=
  [.label 0, .jcc .ne 1] ++ List.replicate 40 (.load64 .rax { base := .rbp, disp := -8 }) ++
    [.jmp 0, .label 1, .ret]

#guard match assemble longJumpFunction with
  | .ok out => out.bytes.take 2 == [0x0F, 0x85] && out.bytes.length = 6 + 160 + 5 + 1
  | .error _ => false

#guard match assemble [.ret, .leaSym .r9 "table" 16] with
  | .ok out =>
    out.bytes == [0xC3, 0x4C, 0x8D, 0x0D, 0, 0, 0, 0] &&
    out.relocs == [{ offset := 4, symbol := "table", kind := .pc32, addend := 12 }]
  | .error _ => false

#guard (assemble [.jmp 3]).toOption.isNone
#guard (assemble [.label 1, .label 1]).toOption.isNone

end Millipede.X64.Tests
