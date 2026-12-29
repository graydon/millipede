module

public import Millipede.Core.Value
public import Millipede.Core.Cost
public import Millipede.Compile.LinSyntax
public import Millipede.Compile.Syscall
public import Millipede.Object.Loader
public import Millipede.Object.Link
public import Millipede.Link.Simulation
public import Millipede.Target.X64.Emit
public import Millipede.Target.X64.Frame
public import Millipede.Target.X64.Syscall
public import Millipede.Target.X64.Sem
public import Millipede.Target.X64.RegConv
public import Millipede.Backend.Pipeline
public import Millipede.Backend.Toolchain
public import Millipede.Link.Target
public import Millipede.Target.X64.Target

/-!
# The x86-64 Linux target

`X64.link` is x86-64 Linux as a `LinkTarget`: x86-64 under the System V convention with the data
the link adds. `X64.linuxToolchain` is its toolchain and `X64.linux` its target, which joins the
toolchain with the trusted model of the machine.
-/

namespace Millipede

namespace X64

open Millipede.Backend (roundUp16)

/-- The bytes the reactor's frame reserves for the root below its saved `rbp`: the root rounded
up to 16 bytes, and 8 more, so that `rsp` is aligned to 16 bytes at each call. -/
@[expose]
public def rootReserve (rootBytes : Nat) : Nat :=
  roundUp16 rootBytes + 8

/-- Stores of a zero `rax` that clear the `rootBytes` bytes at `rsp`: words, then bytes. -/
@[expose]
public def zeroRoot (rootBytes : Nat) : List Instr :=
  (List.range (rootBytes / 8)).map (fun i => .store64 { base := .rsp, disp := 8 * i } .rax) ++
    (List.range (rootBytes % 8)).map fun i =>
      .store8 { base := .rsp, disp := 8 * (rootBytes / 8) + i } .rax

/-- The instructions of the reactor, `_start`: zero `rbp`, `rbx` and `r12` to `r15`, which the
callees need defined, push `rbp` as the null link, reserve and zero the root, call `init` on it,
then call `step` on it forever. -/
@[expose]
public def reactorInstrs (stub : ReactorStub) : List Instr :=
  [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
      .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve stub.rootBytes), .movRI .rax 0] ++
    zeroRoot stub.rootBytes ++
    [.movRR .rdi .rsp, .call stub.init, .label 0, .movRR .rdi .rsp, .call stub.step, .jmp 0]

/-- The bytes of stack the reactor's frame occupies: the saved `rbp` and the reserve. -/
@[expose]
public def reactorStack (rootBytes : Nat) : Nat :=
  8 + rootReserve rootBytes

/-- The instructions the reactor runs up to its call of `init`, and on each round of its loop. -/
@[expose]
public def reactorSteps (rootBytes : Nat) : Nat × Nat :=
  (12 + rootBytes / 8 + rootBytes % 8, 3)

/-- The number of instructions selection gives for an allocated function, labels included. -/
@[expose]
public def codeLength (fn : Lin.Fn (Lin.Loc Reg)) : Except String Nat := do
  let instrs ← select fn
  return instrs.length

/-- What the machine runs a loaded program against: its executable regions, the system calls of
Linux and the oracle. No C function is linked yet, so the program has no C entries. -/
@[expose]
public def machEnv (oracle : Oracle) (loaded : Loader.Loaded) : MachEnv :=
  { code := loaded.executableRegions, cEntries := [], syscalls := SyscallSpec.linux, oracle }

/-- The environment with the entries of the C functions a program links, each at the address the
linker gave the function. A call of that address is one step that makes one extern call, as
`callC` says: the machine does not run the function's own code, whose conformance to the C
convention the theorem assumes. -/
@[expose]
public def withC (env : MachEnv) (entries : List CEntry) : MachEnv :=
  { env with cEntries := entries }

/-- The state Linux starts a loaded program in, as the model has it: `rip` at the entry, `rsp` at
the top of the stack, every other register and flag undefined, and no events. -/
@[expose]
public def startState (loaded : Loader.Loaded) : MachState :=
  { regs := fun reg => if reg = .rsp then some (BitVec.ofNat 64 loaded.stackPointer) else none,
    rip := BitVec.ofNat 64 loaded.entry, flags := Flags.undefined, mem := loaded.memory,
    world := [] }

/-- The x86-64 Linux target: x86-64 under the System V convention with the data the link adds. -/
public abbrev link : Link.LinkTarget where
  toSelTarget := target
  inhabited := (inferInstance : Inhabited Reg)
  name := "x86_64-linux"
  textLayout := textLayout
  reactorInstrs := reactorInstrs
  rootFits stub := decide (rootReserve stub.rootBytes < 2 ^ 31)
  stubStack := reactorStack
  stubSteps := reactorSteps
  codeLength := codeLength
  entryCode :=
    "X64.reactorInstrs, run by Millipede.X64.prologue_state and Millipede.X64.reactor_enter"
  loadEnv := machEnv
  withC := withC
  start := startState
  cMade env addr sym sig :=
    ∃ entry, cEntryAt env addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry

/-- The toolchain of x86-64 Linux. -/
public abbrev linuxToolchain : Toolchain :=
  link.toolchain

/-- The target x86-64 Linux. -/
public abbrev linux : Target :=
  link.target

end X64

end Millipede
