module

public import Millipede.Compile.LinSyntax

/-!
# The frame layout

The frame of one activation of a function on the machine stack, as a selector lays it out. The
layout is the same on every target that keeps a frame-pointer chain with a 16-byte record of the
caller's frame pointer and the return address at the top of the frame, which x86-64 and AArch64
both do, so it is written once here and each target's selector reads its offsets.

The stack grows down, and a frame holds, from the highest address to the lowest, the record of
the caller's frame pointer and the return address, the callee-saved registers the function
writes, padding, the data block, the spill slots, the selector's save slots and the outgoing
stack arguments of the calls the function makes. While the body runs the stack pointer is fixed
and 16-byte aligned, so every call in the body is made with an aligned stack and every part of
the frame is addressed from the stack pointer at a constant offset.

A target computes a `Frame` from a Lin function after register allocation, and
`Frame.stackBytes` is the stack one call occupies, the number the stack bound of a program adds
up along its calls. `Frame.layout` computes it for a target whose selector keeps its save slots
for system calls only, from what the target's `FrameConv` says of its registers.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- Round a byte count up to a multiple of 16. -/
def roundUp16 (n : Nat) : Nat := (n + 15) / 16 * 16

/-- The layout of one activation's frame, over the target's registers `R`. This is data the
selector computes from the Lin function, and every offset below is derived from it. -/
structure Frame (R : Type) where
  /-- the callee-saved registers the function writes, in the order the prologue saves them -/
  savedRegs : List R
  /-- the number of outgoing stack argument words of the call with the most of them -/
  outArgWords : Nat
  /-- the number of save slots, one word each, which the selector's patterns use to keep
  registers across an instruction that overwrites them -/
  saveSlots : Nat
  /-- the number of spill slots, one word each -/
  spillSlots : Nat
  /-- the size of the data block in bytes -/
  dataBytes : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Frame

variable {R : Type}

/-- The offset from the stack pointer of the selector's save slot `i`, above the outgoing
arguments. -/
def saveOffset (frame : Frame R) (i : Nat) : Nat := 8 * frame.outArgWords + 8 * i

/-- The offset from the stack pointer of spill slot `n`, above the save slots. -/
def spillOffset (frame : Frame R) (n : Nat) : Nat :=
  8 * frame.outArgWords + 8 * frame.saveSlots + 8 * n

/-- The offset from the stack pointer of the data block, above the spill slots and aligned to 16
bytes. -/
def dataOffset (frame : Frame R) : Nat :=
  roundUp16 (8 * frame.outArgWords + 8 * frame.saveSlots + 8 * frame.spillSlots)

/-- The bytes below the saved registers, which hold everything from the stack pointer up to them.
Together with the saved registers it is a multiple of 16, so the stack pointer is aligned in the
body. -/
def bodyBytes (frame : Frame R) : Nat :=
  roundUp16 (frame.dataOffset + frame.dataBytes + 8 * frame.savedRegs.length)
    - 8 * frame.savedRegs.length

/-- The offset from the stack pointer of the saved frame pointer, which is where the frame
pointer points in the body. -/
def rbpOffset (frame : Frame R) : Nat := frame.bodyBytes + 8 * frame.savedRegs.length

/-- The offset from the stack pointer of incoming stack argument word `i`, the first argument
word that the convention passes on the stack being `i = 0`. It lies above the record of the
frame pointer and the return address. -/
def incomingOffset (frame : Frame R) (i : Nat) : Nat := frame.rbpOffset + 16 + 8 * i

/-- The stack one call of the function occupies: the bytes between the caller's stack pointer at
the call and the function's stack pointer in its body. -/
def stackBytes (frame : Frame R) : Nat := frame.rbpOffset + 16

/-- In the body the stack pointer is 16-byte aligned: the record of the frame pointer and the
return address, the saved registers and the body bytes add up to a multiple of 16, and the
caller's stack pointer was a multiple of 16 at its call. -/
theorem stackBytes_aligned (frame : Frame R) : frame.stackBytes % 16 = 0 := by
  simp only [stackBytes, rbpOffset, bodyBytes, roundUp16]
  omega

/-- The data block lies above the spill slots and the save slots, so no spill or save store
touches it. -/
theorem spill_below_data (frame : Frame R) (n : Nat) (h : n < frame.spillSlots) :
    frame.spillOffset n + 8 ≤ frame.dataOffset := by
  simp only [spillOffset, dataOffset, roundUp16]
  omega

/-- The data block lies below the saved registers. -/
theorem data_below_saved (frame : Frame R) :
    frame.dataOffset + frame.dataBytes ≤ frame.bodyBytes := by
  simp only [bodyBytes, roundUp16]
  omega

/-- The data block is 16-byte aligned when the stack pointer is. -/
theorem dataOffset_aligned (frame : Frame R) : frame.dataOffset % 16 = 0 := by
  simp only [dataOffset, roundUp16]
  omega

end Frame

/-- The registers a location names, none for a stack slot. -/
def locRegs {R : Type} : Loc R → List R
  | .reg r => [r]
  | .stack _ => []

/-- The registers one Lin instruction writes. -/
def instrWrittenRegs {R : Type} : Lin.Instr (Loc R) → List R
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .syscall _ dst =>
    locRegs dst
  | .call _ _ dsts => dsts.flatMap locRegs
  | _ => []

/-- The callee-saved registers of `calleeSaved` that a Lin function writes, in the order of
`calleeSaved`. A parameter location counts as written, because the prologue moves the parameter
there. -/
def savedRegsOf {R : Type} [BEq R] (calleeSaved : List R) (fn : Lin.Fn (Loc R)) : List R :=
  let written := fn.params.flatMap locRegs ++ fn.code.flatMap instrWrittenRegs
  calleeSaved.filter (written.contains ·)

/-- What the frame layout of a target needs to know of its convention: the callee-saved
registers, the number of registers that carry argument words, and the save slots a function
that makes a system call needs. This is data, one value per target. -/
structure FrameConv (R : Type) where
  /-- the registers a function saves when it writes them, in the order the prologue saves them -/
  calleeSaved : List R
  /-- the number of argument words a call passes in registers -/
  argRegCount : Nat
  /-- the save slots of a function that makes a system call -/
  syscallSaves : Nat

/-- The number of stack argument words of one Lin instruction, nonzero only for a call with more
argument words than registers. -/
def stackArgWords {R : Type} (argRegCount : Nat) : Lin.Instr (Loc R) → Nat
  | .call _ args _ => args.length - argRegCount
  | _ => 0

/-- The frame of a Lin function after register allocation, for a target whose selector needs
save slots only around a system call. -/
def Frame.layout {R : Type} [BEq R] (conv : FrameConv R) (fn : Lin.Fn (Loc R)) : Frame R where
  savedRegs := savedRegsOf conv.calleeSaved fn
  outArgWords := (fn.code.map (stackArgWords conv.argRegCount)).foldr max 0
  saveSlots := if fn.code.any (fun | .syscall _ _ => true | _ => false) then conv.syscallSaves else 0
  spillSlots := fn.stackSlots
  dataBytes := fn.dataBytes

end Millipede.Backend
