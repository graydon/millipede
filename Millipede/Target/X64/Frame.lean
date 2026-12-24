module

public import Millipede.Compile.LinSyntax
public import Millipede.Target.X64.Instr
public import Millipede.Backend.Frame

/-!
# The x86-64 frame model

The frame on x86-64 is the generic layout of `Backend.Frame`, whose record holds the return
address `call` pushed and the caller's `rbp`. The prologue `push rbp; mov rbp, rsp` then pushes
the callee-saved registers the function writes.
-/

namespace Millipede.X64

open Millipede.Lin (Loc)
open Millipede.Backend (roundUp16 locRegs instrWrittenRegs)

/-- The registers that carry the first six argument words of a call, in order. -/
@[expose] public def argRegs : List Reg :=
  [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The registers that carry the result words of a call, in order. -/
@[expose] public def resultRegs : List Reg :=
  [.rax, .rdx]

/-- The registers a function must give back unchanged to its caller, apart from `rbp` and `rsp`,
which the prologue and epilogue keep. -/
@[expose] public def calleeSaved : List Reg :=
  [.rbx, .r12, .r13, .r14, .r15]

/-- The selector's own scratch registers, which register allocation never assigns. -/
@[expose] public def scratchRegs : List Reg :=
  [.r10, .r11]

/-- The registers allocation may assign: all but `rsp`, `rbp` and the scratch registers. -/
@[expose] public def allocatable : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsi, .rdi, .r8, .r9, .r12, .r13, .r14, .r15]

/-- The registers a pattern may have to keep across a division, the high word of a product or a
system call, each with its own save slot in the frame, numbered by its position in this list. -/
@[expose] public def saveOrder : List Reg :=
  [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]

/-- The layout of one activation's frame on x86-64, the generic layout over the registers of
x86-64. The save slot of a register is its position in `saveOrder`. -/
public abbrev Frame :=
  Backend.Frame Reg

/-- Whether a Lin instruction needs save slots: a division, the high word of a product or a system
call. -/
@[expose] public def needsSaveSlots : Lin.Instr (Loc Reg) → Bool
  | .bin _ .udiv _ _ | .bin _ .urem _ _ | .bin _ .sdiv _ _ | .bin _ .srem _ _ | .bin _ .mulhu _ _ |
    .syscall _ _ => true
  | _ => false

/-- What the frame layout needs to know of the convention: a division, the high word of a product
or a system call needs the save slots. -/
@[expose] public def frameConv : Backend.FrameConv Reg :=
  { calleeSaved, argRegCount := argRegs.length, syscallSaves := saveOrder.length,
    needsSaves := needsSaveSlots }

/-- The frame of a Lin function after register allocation. -/
@[expose] public def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame :=
  Backend.Frame.layout frameConv fn

end Millipede.X64
