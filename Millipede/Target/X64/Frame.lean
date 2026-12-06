module

public import Millipede.Compile.LinSyntax
public import Millipede.Target.X64.Instr
public import Millipede.Backend.Frame

/-!
# The x86-64 frame model

The frame of one activation of a function on x86-64 is the generic layout of `Backend.Frame`,
whose record at the top holds the return address that `call` pushed and the caller's `rbp`. The
prologue `push rbp; mov rbp, rsp` keeps the frame-pointer chain and then pushes the callee-saved
registers the function writes, and the body addresses every part of the frame from `rsp`.

This file gives the registers of the System V convention, the memory operands of the frame's
slots, and `Frame.ofFn`, which computes the frame of a Lin function after register allocation.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)
open Millipede.Backend (roundUp16 locRegs instrWrittenRegs)

/-- The registers that carry the first six argument words of a call, in order. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The registers that carry the result words of a call, in order. -/
def resultRegs : List Reg := [.rax, .rdx]

/-- The registers that carry the arguments of a Linux system call: the number in `rax`, then six
argument words. -/
def syscallRegs : List Reg := [.rax, .rdi, .rsi, .rdx, .r10, .r8, .r9]

/-- The registers a function must give back unchanged to its caller, apart from `rbp` and `rsp`,
which the prologue and epilogue keep. -/
def calleeSaved : List Reg := [.rbx, .r12, .r13, .r14, .r15]

/-- The selector's own scratch registers, which register allocation never assigns. `r11` holds
an operand that is not in a register, and `r10` holds a second such operand or the word that
breaks a cycle of moves. -/
def scratchRegs : List Reg := [.r10, .r11]

/-- The registers register allocation may assign: every register except `rsp`, `rbp` and the
scratch registers. -/
def allocatable : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsi, .rdi, .r8, .r9, .r12, .r13, .r14, .r15]

/-- The registers a pattern may have to keep across a division or a system call, each with its
own save slot in the frame, numbered by its position in this list. -/
def saveOrder : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]

/-- The layout of one activation's frame on x86-64, the generic layout over the registers of
x86-64. The save slot of a register is its position in `saveOrder`. -/
abbrev Frame := Backend.Frame Reg

namespace Frame

/-- The memory operand of spill slot `n`. -/
def spillMem (frame : Frame) (n : Nat) : Mem := { base := .rsp, disp := frame.spillOffset n }

/-- The memory operand of save slot `i`. -/
def saveMem (frame : Frame) (i : Nat) : Mem := { base := .rsp, disp := frame.saveOffset i }

/-- The memory operand of incoming stack argument word `i`. -/
def incomingMem (frame : Frame) (i : Nat) : Mem :=
  { base := .rsp, disp := frame.incomingOffset i }

/-- The memory operand of outgoing stack argument word `i`, which the callee reads as its
incoming word `i`. -/
def outgoingMem (i : Nat) : Mem := { base := .rsp, disp := 8 * i }

end Frame

/-- The location an operand names, none for an immediate. -/
def operandLocs : Lin.Operand (Loc Reg) → List (Loc Reg)
  | .loc l => [l]
  | .imm _ => []

/-- The locations one Lin instruction names, read or written. -/
def instrLocs : Lin.Instr (Loc Reg) → List (Loc Reg)
  | .mov dst src => dst :: operandLocs src
  | .bin dst _ lhs rhs => dst :: operandLocs lhs ++ operandLocs rhs
  | .frameAddr dst _ => [dst]
  | .load dst _ addr _ => dst :: operandLocs addr
  | .store _ addr _ src => operandLocs addr ++ operandLocs src
  | .call _ args dsts => args.flatMap operandLocs ++ dsts
  | .syscall args dst => args.flatMap operandLocs ++ [dst]
  | .jnz cond _ => operandLocs cond
  | .jcmp _ lhs rhs _ => operandLocs lhs ++ operandLocs rhs
  | .ret vals => vals.flatMap operandLocs
  | .label _ | .jmp _ | .tick _ => []

/-- The locations a Lin function names, its parameters included. -/
def usedLocsOf (fn : Lin.Fn (Loc Reg)) : List (Loc Reg) :=
  fn.params ++ fn.code.flatMap instrLocs

/-- Whether a Lin instruction needs save slots: a division or a system call. -/
def needsSaveSlots : Lin.Instr (Loc Reg) → Bool
  | .bin _ .udiv _ _ | .bin _ .urem _ _ | .syscall _ _ => true
  | _ => false

/-- The number of stack argument words of one Lin instruction, nonzero only for a call with more
than six argument words. -/
def instrStackArgWords : Lin.Instr (Loc Reg) → Nat
  | .call _ args _ => args.length - argRegs.length
  | _ => 0

/-- The frame of a Lin function after register allocation. -/
def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame where
  savedRegs := Backend.savedRegsOf calleeSaved fn
  outArgWords := (fn.code.map instrStackArgWords).foldr max 0
  saveSlots := if fn.code.any needsSaveSlots then saveOrder.length else 0
  spillSlots := fn.stackSlots
  dataBytes := fn.dataBytes

end Millipede.X64
