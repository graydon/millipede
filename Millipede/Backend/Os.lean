module

public import Millipede.Compile.Abi
public import Millipede.Compile.LinSyntax
public import Millipede.Object.Link
public import Millipede.Compile.Syscall

/-!
# Operating systems

An operating system is what a target's compiler knows of the system its programs run on: how a
program makes a system call, the symbol its process starts at, and which functions it imports from
the system's libraries. The object format with the system's loader model, which gives the state
the process starts in, is the other half, `ObjectFormat`.

Core and every level down to Lin name a system call by its x86-64 Linux number, and the buffers
each call reads and writes are those of `SyscallSpec.linux` on every system, so a trace means the
same everywhere. Linux takes a system call at the target's trap instruction. macOS has no stable
interface below its C library, so a program calls `read`, `write` and `_exit` of libSystem as a C
compiler's output does, and Windows goes through kernel32 by way of small functions of the
program's runtime. `Backend.callServices` turns each system call of a Lin module into such a call
before register allocation, so the selector compiles it as any other call.
-/

namespace Millipede

/-- An operating system as the compiler knows it. This is data, one value per system. -/
public structure Os where
  /-- the system's name, such as `linux` -/
  name : String
  /-- the functions through which the system calls are made, by their x86-64 Linux numbers, or
  `none` when every system call is made at the target's trap instruction; a call is made under
  the C convention with the argument words after the number, and a number the table lacks is
  refused -/
  serviceCalls : Option (List (Nat × String))
  /-- the symbol where execution starts -/
  entrySymbol : String
  /-- the functions every executable imports from the system's libraries -/
  imports : List Linker.DynImport

/-- Linux, which takes every system call at the trap instruction and jumps to `_start`. -/
@[expose] public def Os.linux : Os where
  name := "linux"
  serviceCalls := none
  entrySymbol := "_start"
  imports := []

/-- Whether `SyscallSpec.linux` agrees with Core's view of a system call of `number` made at
`sig`: a call that `linuxBufferSlots` lists, made with as many argument words as it takes, passes
exactly the byte slices it lists, each as the word of its address and the word of its length,
exclusive where the call writes it, and any other call passes no slice. The compile refuses a
system call for which this fails. -/
@[expose] public def SyscallSpec.linuxAgrees (width : Core.Width) (number : Nat) (sig : Core.Sig) : Bool :=
  match Lower.Convention.ofSig width sig with
  | .error _ => true
  | .ok conv =>
    match linuxBufferSlots number with
    | some (count, slots) =>
      if conv.argWords == count then Lower.sliceSlots 0 sig.params conv.params == slots
      else (Lower.sliceSlots 0 sig.params conv.params).isEmpty
    | none => (Lower.sliceSlots 0 sig.params conv.params).isEmpty

namespace Backend

/-- Whether an extern call ends the process, on every system: the system calls `exit` and
`exit_group`, by their Linux numbers. -/
@[expose] public def linuxExits (call : ExternCall) : Bool :=
  match call.name with
  | .syscall number => linuxSyscallExits number
  | .cfn _ => false

/-- The instruction that makes a system call through the functions `table` names: a call of the
function of the call's number with the argument words after the number. -/
@[expose] public def callService (table : List (Nat × String)) : Lin.Instr Nat → Except String (Lin.Instr Nat)
  | .syscall (.imm number :: args) dst =>
    match table.lookup number with
    | some symbol =>
      if linuxSyscallArity number = some args.length then pure (.call symbol args [dst])
      else throw s!"system call {number} with {args.length} arguments"
    | none => throw s!"the system does not offer system call {number}"
  | .syscall _ _ => throw "a system call whose number is not a constant"
  | instr => pure instr

/-- A Lin module with every system call made as the system makes it, with each function it then
calls added to its externs, which leaves the module unchanged on a system that takes every system
call at the trap instruction. -/
@[expose] public def callServices (os : Os) (mod : Lin.Module Nat) : Except String (Lin.Module Nat) :=
  match os.serviceCalls with
  | none => pure mod
  | some table => do
    let fns ←
      mod.fns.mapM fun fn => do
          pure { fn with code := ← fn.code.mapM (callService table) }
    let called : List String :=
      (table.map Prod.snd).eraseDups.filter fun symbol =>
        !mod.externs.contains symbol &&
          fns.any fun fn =>
            fn.code.any fun
              | .call callee _ _ _ => callee == symbol
              | _ => false
    pure
        { mod with
          fns, externs := mod.externs ++ called }

end Backend

end Millipede
