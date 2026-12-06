module

public import Millipede.Compile.LinSyntax
public import Millipede.Target.X64.Instr

/-!
# The x86-64 frame model

The frame of one activation of a function on the machine stack, as the selector lays it out. The
stack grows down, and a frame holds, from the highest address to the lowest, the return address
that `call` pushed, the caller's `rbp`, the callee-saved registers the function writes, padding,
the data block, the spill slots, the selector's save slots and the outgoing stack arguments of
the calls the function makes. The prologue `push rbp; mov rbp, rsp` keeps the frame-pointer
chain, and while the body runs `rsp` is fixed and 16-byte aligned, so every `call` in the body
is made with an aligned stack and every part of the frame is addressed from `rsp` at a constant
offset.

`Frame.ofFn` computes the frame of a Lin function after register allocation, and
`Frame.stackBytes` is the stack one call occupies, the number the stack bound of a program adds
up along its calls.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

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

/-- Round a byte count up to a multiple of 16. -/
def roundUp16 (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The layout of one activation's frame. This is data the selector computes from the Lin
function, and every offset below is derived from it. -/
structure Frame where
  /-- the callee-saved registers the function writes, in the order the prologue pushes them -/
  savedRegs : List Reg
  /-- the number of outgoing stack argument words of the call with the most of them -/
  outArgWords : Nat
  /-- the number of save slots, one word each: `saveOrder.length` when the function divides or
  makes a system call, and zero otherwise -/
  saveSlots : Nat
  /-- the number of spill slots, one word each -/
  spillSlots : Nat
  /-- the size of the data block in bytes -/
  dataBytes : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Frame

/-- The offset from `rsp` of the selector's save slot `i`, above the outgoing arguments. The save
slot of a register is its position in `saveOrder`. -/
def saveOffset (frame : Frame) (i : Nat) : Nat := 8 * frame.outArgWords + 8 * i

/-- The offset from `rsp` of spill slot `n`, above the save slots. -/
def spillOffset (frame : Frame) (n : Nat) : Nat :=
  8 * frame.outArgWords + 8 * frame.saveSlots + 8 * n

/-- The offset from `rsp` of the data block, above the spill slots and aligned to 16 bytes. -/
def dataOffset (frame : Frame) : Nat :=
  roundUp16 (8 * frame.outArgWords + 8 * frame.saveSlots + 8 * frame.spillSlots)

/-- The bytes the prologue subtracts from `rsp` after its pushes, which hold everything below
the saved registers. Together with the pushes it is a multiple of 16, so `rsp` is aligned in
the body. -/
def bodyBytes (frame : Frame) : Nat :=
  roundUp16 (frame.dataOffset + frame.dataBytes + 8 * frame.savedRegs.length)
    - 8 * frame.savedRegs.length

/-- The offset from `rsp` of the saved `rbp`, which is where `rbp` points in the body. -/
def rbpOffset (frame : Frame) : Nat := frame.bodyBytes + 8 * frame.savedRegs.length

/-- The offset from `rsp` of incoming stack argument word `i`, the seventh argument word being
`i = 0`. It lies above the return address. -/
def incomingOffset (frame : Frame) (i : Nat) : Nat := frame.rbpOffset + 16 + 8 * i

/-- The stack one call of the function occupies: the bytes between the caller's `rsp` before the
`call` and the function's `rsp` in its body. -/
def stackBytes (frame : Frame) : Nat := frame.rbpOffset + 16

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

/-- The registers a location names, none for a stack slot. -/
def locRegs : Loc Reg → List Reg
  | .reg r => [r]
  | .stack _ => []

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

/-- The registers a Lin function names, its parameters included. -/
def usedRegsOf (fn : Lin.Fn (Loc Reg)) : List Reg :=
  (usedLocsOf fn).flatMap locRegs

/-- Whether a Lin instruction needs save slots: a division or a system call. -/
def needsSaveSlots : Lin.Instr (Loc Reg) → Bool
  | .bin _ .udiv _ _ | .bin _ .urem _ _ | .syscall _ _ => true
  | _ => false

/-- The registers one Lin instruction writes. -/
def instrWrittenRegs : Lin.Instr (Loc Reg) → List Reg
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .syscall _ dst =>
    locRegs dst
  | .call _ _ dsts => dsts.flatMap locRegs
  | _ => []

/-- The number of stack argument words of one Lin instruction, nonzero only for a call with more
than six argument words. -/
def instrStackArgWords : Lin.Instr (Loc Reg) → Nat
  | .call _ args _ => args.length - argRegs.length
  | _ => 0

/-- The callee-saved registers a Lin function writes, in the fixed order of `calleeSaved`. A
parameter location counts as written, because the prologue moves the parameter there. -/
def savedRegsOf (fn : Lin.Fn (Loc Reg)) : List Reg :=
  let written := fn.params.flatMap locRegs ++ fn.code.flatMap instrWrittenRegs
  calleeSaved.filter (written.contains ·)

/-- The frame of a Lin function after register allocation. -/
def Frame.ofFn (fn : Lin.Fn (Loc Reg)) : Frame where
  savedRegs := savedRegsOf fn
  outArgWords := (fn.code.map instrStackArgWords).foldr max 0
  saveSlots := if fn.code.any needsSaveSlots then saveOrder.length else 0
  spillSlots := fn.stackSlots
  dataBytes := fn.dataBytes

/-- In the body `rsp` is 16-byte aligned: the return address, the saved `rbp`, the saved
registers and the body bytes add up to a multiple of 16, and the caller's `rsp` was a multiple
of 16 before its `call`. -/
theorem Frame.stackBytes_aligned (frame : Frame) : frame.stackBytes % 16 = 0 := by
  simp only [stackBytes, rbpOffset, bodyBytes, roundUp16]
  omega

/-- The data block lies above the spill slots and the save slots, so no spill or save store
touches it. -/
theorem Frame.spill_below_data (frame : Frame) (n : Nat) (h : n < frame.spillSlots) :
    frame.spillOffset n + 8 ≤ frame.dataOffset := by
  simp only [spillOffset, dataOffset, roundUp16]
  omega

/-- The data block lies below the saved registers. -/
theorem Frame.data_below_saved (frame : Frame) :
    frame.dataOffset + frame.dataBytes ≤ frame.bodyBytes := by
  simp only [bodyBytes, roundUp16]
  omega

/-- The data block is 16-byte aligned when `rsp` is. -/
theorem Frame.dataOffset_aligned (frame : Frame) : frame.dataOffset % 16 = 0 := by
  simp only [dataOffset, roundUp16]
  omega

end Millipede.X64
