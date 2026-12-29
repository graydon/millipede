module

public import Millipede.Compile.LinSyntax

/-!
# The frame layout

The frame of one activation of a function on the machine stack, written once for every target
that keeps a frame-pointer chain with a 16-byte record of the caller's frame pointer and the
return address at the top of the frame. From the highest address down, a frame holds that record,
the callee-saved registers the function writes, padding, the data block, the spill slots, the
selector's save slots and the outgoing stack arguments. While the body runs the stack pointer is
fixed and 16-byte aligned, so every part of the frame is at a constant offset from it.

`Frame.stackBytes` is the stack one call occupies, which the stack bound of a program adds up
along its calls. `Frame.layout` computes a frame from what the target's `FrameConv` says.
-/

namespace Millipede.Backend

open Millipede.Lin (Loc)

/-- Round a byte count up to a multiple of 16. -/
@[expose]
public def roundUp16 (n : Nat) : Nat :=
  (n + 15) / 16 * 16

/-- The layout of one activation's frame, over the target's registers `R`. This is data the
selector computes from the Lin function, and every offset below is derived from it. -/
public structure Frame (R : Type) where
  /-- the callee-saved registers the function writes, in the order the prologue saves them -/
  savedRegs : List R
  /-- the number of outgoing stack argument words of the call with the most of them -/
  outArgWords : Nat
  /-- the number of one-word save slots, which keep registers across an instruction -/
  saveSlots : Nat
  /-- the number of spill slots, one word each -/
  spillSlots : Nat
  /-- the size of the data block in bytes -/
  dataBytes : Nat
  /-- the bytes per machine word -/
  wordBytes : Nat := 8
  deriving DecidableEq, Repr, Inhabited

namespace Frame

variable {R : Type}

/-- The offset from the stack pointer of save slot `i`, above the outgoing arguments. -/
@[expose]
public def saveOffset (frame : Frame R) (i : Nat) : Nat :=
  frame.wordBytes * frame.outArgWords + frame.wordBytes * i

/-- The offset from the stack pointer of spill slot `n`, above the save slots. -/
@[expose]
public def spillOffset (frame : Frame R) (n : Nat) : Nat :=
  frame.wordBytes * frame.outArgWords + frame.wordBytes * frame.saveSlots + frame.wordBytes * n

/-- The offset from the stack pointer of the data block, above the spill slots, 16-aligned. -/
@[expose]
public def dataOffset (frame : Frame R) : Nat :=
  roundUp16
    (frame.wordBytes * frame.outArgWords + frame.wordBytes * frame.saveSlots +
      frame.wordBytes * frame.spillSlots)

/-- The bytes below the saved registers, with them a multiple of 16, so the body's `sp` aligns. -/
@[expose]
public def bodyBytes (frame : Frame R) : Nat :=
  roundUp16 (frame.dataOffset + frame.dataBytes + frame.wordBytes * frame.savedRegs.length) -
    frame.wordBytes * frame.savedRegs.length

/-- The offset from the stack pointer of the saved frame pointer, where the frame pointer points. -/
@[expose]
public def rbpOffset (frame : Frame R) : Nat :=
  frame.bodyBytes + frame.wordBytes * frame.savedRegs.length

/-- The offset from `sp` of incoming stack argument word `i`, above the frame record. -/
@[expose]
public def incomingOffset (frame : Frame R) (i : Nat) : Nat :=
  frame.rbpOffset + 16 + frame.wordBytes * i

/-- The stack one call of the function occupies: the bytes between the caller's stack pointer at
the call and the function's stack pointer in its body. -/
@[expose]
public def stackBytes (frame : Frame R) : Nat :=
  frame.rbpOffset + 16

/-- The frame record, saved registers and body bytes add up to a multiple of 16, so `sp` aligns. -/
public theorem stackBytes_aligned (frame : Frame R) : frame.stackBytes % 16 = 0 := by
  simp only [stackBytes, rbpOffset, bodyBytes, roundUp16]
  omega

/-- The data block lies above the spill and save slots, so no spill or save touches it. -/
public theorem spill_below_data (frame : Frame R) (n : Nat) (h : n < frame.spillSlots) :
    frame.spillOffset n + frame.wordBytes ≤ frame.dataOffset := by
  have := Nat.mul_le_mul_left frame.wordBytes h
  rw [Nat.mul_add_one] at this
  simp only [spillOffset, dataOffset, roundUp16]
  omega

/-- The data block lies below the saved registers. -/
public theorem data_below_saved (frame : Frame R) :
    frame.dataOffset + frame.dataBytes ≤ frame.bodyBytes := by
  simp only [bodyBytes, roundUp16]
  omega

end Frame

/-- The registers a location names, none for a stack slot. -/
@[expose]
public def locRegs {R : Type} : Loc R → List R
  | .reg r => [r]
  | .stack _ => []

/-- The registers one Lin instruction writes. -/
@[expose]
public def instrWrittenRegs {R : Type} : Lin.Instr (Loc R) → List R
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ |
    .syscall _ dst => locRegs dst
  | .call _ _ dsts _ => dsts.flatMap locRegs
  | .store .. | .storeIdx .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => []

/-- The registers of `calleeSaved`, in order, that a Lin function writes, parameters included. -/
@[expose]
public def savedRegsOf {R : Type} [BEq R] (calleeSaved : List R) (fn : Lin.Fn (Loc R)) : List R :=
  let written := fn.params.flatMap locRegs ++ fn.code.flatMap instrWrittenRegs
  calleeSaved.filter (written.contains ·)

/-- What the frame layout needs to know of a convention. This is data, one value per target. -/
public structure FrameConv (R : Type) where
  /-- the registers a function saves when it writes them, in the order the prologue saves them -/
  calleeSaved : List R
  /-- the number of argument words a call passes in registers -/
  argRegCount : Nat
  /-- the save slots of a function that has an instruction that needs them -/
  syscallSaves : Nat
  /-- whether an instruction's pattern needs the save slots, by default a system call -/
  needsSaves : Lin.Instr (Loc R) → Bool := fun
    | .syscall _ _ => true
    | _ => false
  /-- the bytes per machine word -/
  wordBytes : Nat := 8

/-- The stack argument words of one Lin instruction, nonzero only for a call with many arguments. -/
@[expose]
public def stackArgWords {R : Type} (argRegCount : Nat) : Lin.Instr (Loc R) → Nat
  | .call _ args _ _ => args.length - argRegCount
  | _ => 0

/-- The frame of an allocated Lin function. -/
@[expose]
public def Frame.layout {R : Type} [BEq R] (conv : FrameConv R) (fn : Lin.Fn (Loc R)) :
    Frame R where
  savedRegs := savedRegsOf conv.calleeSaved fn
  outArgWords := (fn.code.map (stackArgWords conv.argRegCount)).foldr max 0
  saveSlots := if fn.code.any conv.needsSaves then conv.syscallSaves else 0
  spillSlots := fn.stackSlots
  dataBytes := fn.dataBytes
  wordBytes := conv.wordBytes

end Millipede.Backend
