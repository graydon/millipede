module

public import Millipede.Target.X64.Sem
meta import Millipede.Target.X64.Sem

/-!
# Tests of the x86-64 machine model's system calls and calls of C

A program writes five bytes with `write`, calls a C function whose entry the loader marks, and
exits with the C function's result. The checks run it on the model and compare the events of
the run and the exit status with what the oracle answered. Recording the address of the buffer
in the `write` event, or failing to forget a caller-saved register after the C call, makes a
check fail.
-/

@[expose] public section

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

end Millipede.X64.Tests
