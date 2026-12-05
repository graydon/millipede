module

public import Millipede.Compile.Asm
public import Millipede.Target.Abi
public import Millipede.Target.CallArgs
public import Millipede.RegAlloc.Lock

@[expose] public section

/-!
# The operations a selector builds its code from

`Ops` names the operations an ISA's selected code for the frame-local Lin instructions is made
of, and `CallOps` names the pieces its call and return code is made of. The builders here put
these pieces together into the blocks of a call and of a return, so a selector that selects
these blocks is the selector the shared proofs of calls and returns speak about.

A call block saves the caller's location registers that the call must keep into the callee's
frame, stores the memory arguments while the caller's registers still hold its values, loads the
preserved register arguments, runs the parallel move of the caller-saved register arguments that
sit in caller-saved registers, loads the other caller-saved ones and transfers control to the
callee. A return block puts the returned words into the result registers, restores the caller's
location registers from the running frame, frees the frame and returns, and the caller's code
after the call moves each returned word to its location.
-/

namespace Millipede.Sel

open Flat (Operand BinOp)

/-- The operations that an ISA's selected code for frame-local instructions is made of. -/
structure Ops (A : Asm.Arch) where
  Reg : Type
  deq : DecidableEq Reg := by infer_instance
  get : A.isa.Regs → Reg → UInt64
  r0 : Reg
  r1 : Reg
  /-- An instruction without references, as an Asm instruction. -/
  op : A.isa.Instr → A.SInstr
  /-- Puts an operand into a given register. -/
  ld : Reg → Operand → List A.isa.Instr
  /-- Puts an operand into some register, and returns the code and the register. -/
  src : Reg → Operand → List A.isa.Instr × Reg
  /-- Puts a register into a location. -/
  st : Nat → Reg → List A.isa.Instr
  /-- Puts `n op m` into `binRes op d`. -/
  bin : BinOp → Reg → Reg → Reg → List A.isa.Instr
  binRes : BinOp → Reg → Reg
  /-- The registers besides the destination that `bin op` may destroy, such as a division's. -/
  binKill : BinOp → List Reg := fun _ => []
  /-- The register of register location `x`. -/
  preg : Nat → Reg
  /-- The address code of a `load` or `store` of the data address `o + off`, and its length
  once resolved. -/
  memX : Operand → UInt64 → List A.SInstr
  memXLen : Operand → UInt64 → Nat
  /-- The machine address that the accesses after `memX o off` reach in a register file. -/
  ea : A.isa.Regs → Operand → UInt64 → UInt64
  /-- Load from and store to the address that `memX o off` set up, at a width, into or from a
  register. -/
  ldW : Flat.Width → Reg → Operand → UInt64 → List A.isa.Instr
  stW : Flat.Width → Reg → Operand → UInt64 → List A.isa.Instr
  /-- An immediate form of `bin`, which puts `n op w` into `binRes op d`, where the ISA has one. -/
  binI : BinOp → Reg → Reg → UInt64 → Option (List A.isa.Instr)
  /-- An immediate form of `stW`, which stores `v` to the address `memX o off` set up, where the
  ISA has one. -/
  stI : Flat.Width → UInt64 → Operand → UInt64 → Option (List A.isa.Instr)
  /-- The registers `ld` may load and `st` may store, and the operand registers of `bin`. -/
  ldOk : Reg → Prop
  stOk : Reg → Prop
  binOk : Reg → Reg → Prop
  /-- An invariant of the states the code runs through. -/
  Ok : MState A.isa.Regs → Prop
  /-- The Linux system calls: the numbers and the registers of the number, the arguments and
  the result. -/
  nums : LinuxNums
  nrR : Reg
  argR : Nat → Reg
  res : Reg
  /-- The code of a system call, one symbolic instruction: the system-call instruction where the
  program enters the system itself, or a call of a routine that calls library code. -/
  trapSI : A.SInstr
  /-- The machine steps from `trapSI` to the instruction after it, at most, and to a halted state
  when the call is `exit`. -/
  sysSteps : Nat := 1
  exitSteps : Nat := 1
  /-- The bytes below `sp` that the system-call code may move `sp` into, such as a routine's
  frame. -/
  sysWin : Nat := 0
  /-- The oracles whose answers the system-call code reports as the system-call model does. -/
  oracleOk : Oracle → Prop := fun _ => True
  /-- The lengths of a `write` or `read` that the system-call code passes on whole. -/
  lenOk : Nat → Prop := fun _ => True
  /-- `mv d s` copies register `s` into `d`. -/
  mv : Reg → Reg → List A.isa.Instr
  /-- Puts the address of a symbol into a register, with the code's length once resolved. -/
  symA : Reg → String → List A.SInstr
  symLen : Nat
  /-- The code of `read(fd, slot x, 1)` between the descriptor and the trap, which clears the
  slot and sets up its address, the length and the number, and the code after the trap, which
  puts the call's value into `rdRes`. -/
  rdPre : Nat → List A.isa.Instr
  rdFix : Nat → List A.isa.Instr
  rdRes : Reg
  /-- The registers the system-call code overwrites besides the number, the arguments and the
  result, such as those x64's `syscall` writes. -/
  sysKill : List Reg := []

variable {A : Asm.Arch}

namespace Ops

instance (O : Ops A) : DecidableEq O.Reg := O.deq

/-- The place of operand `o` with `k` register locations: its register for a register location. -/
abbrev place (O : Ops A) (k : Nat) : Operand → Place O.Reg := Sel.place O.preg k

/-- The code of one move into a register: a copy from a register, or a load of an operand. -/
def emit (O : Ops A) : Place O.Reg × Place O.Reg → List A.isa.Instr
  | (.inl d, .inl r) => O.mv d r
  | (.inl d, .inr o) => O.ld d o
  | (.inr _, _) => []

end Ops

/-- The pieces of the caller's moves of the returned words into their locations after a call,
which every calling convention builds the same way. -/
structure ResOps (A : Asm.Arch) (O : Ops A) where
  /-- The register of returned word `i`, for `i < maxRet`. -/
  resR : Nat → O.Reg
  maxRet : Nat
  /-- The temporary of the parallel moves of the returned words. -/
  tmpR : O.Reg
  /-- Sets up the addressing of the result stores into the locations from `d` on. -/
  resPre : Nat → List A.isa.Instr
  /-- Stores register `r` into the running frame's slot of location `x`, after `resPre d`. -/
  stR : Nat → Nat → O.Reg → List A.isa.Instr
  /-- The result stores into the locations from `d` on of the frame at word `j` are
  addressable. -/
  RBase : Nat → Nat → Nat → A.isa.Regs → Prop

/-- The fuel of the result moves, which bounds their number: `n` moves and one more for each
cycle, of which there are at most `n / 2`. -/
def CallOps.resFuel (n : Nat) : Nat := n + n / 2

namespace ResOps

variable {O : Ops A} (RO : ResOps A O) (k c : Nat)

/-- The code of one move after a call into the locations from `d` on: a copy into a register, or
the store of a register into a slot. -/
def emitW (d : Nat) : Place O.Reg × Place O.Reg → List A.isa.Instr
  | (.inl r, .inl r') => O.mv r r'
  | (.inr (.slot x), .inl r) => RO.stR d x r
  | _ => []

/-- The caller's moves of the `n` returned words into the locations from `d` on, sequentialised
through `tmpR`. -/
def retW (d n : Nat) : Option (List A.isa.Instr) :=
  (PMove.seq (.inl RO.tmpR) (CallOps.resFuel n) (Sel.resMoves RO.resR (O.place (k + c)) d 0 n)).map
    fun l => RO.resPre d ++ l.flatMap (RO.emitW d)

end ResOps


end Millipede.Sel
