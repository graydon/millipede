module

public import Millipede.Compile.FlatSyntax

/-!
# Lin

Lin is a list of instructions with labels and jumps, over locations of a type `L`. Before
register allocation a location is a frame slot, a `Nat`, and after it a location is a machine
register or a stack slot, a `Loc`. `linearize` translates Flat to Lin, the branch pass turns a
test of a condition slot into a compare and jump, register allocation replaces slots by
locations, and `select` translates Lin to machine instructions.
-/

namespace Millipede.Lin

open Millipede.Flat (Width BinOp)

/-- An operand: the word at a location or an immediate. -/
public inductive Operand (L : Type) where
  | loc (l : L)
  | imm (value : Nat)
  deriving Repr, Inhabited

public instance {L : Type} [DecidableEq L] : DecidableEq (Operand L)
  | .loc a, .loc b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Operand.loc.inj e))
  | .imm a, .imm b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Operand.imm.inj e))
  | .loc _, .imm _ => isFalse (fun e => by cases e)
  | .imm _, .loc _ => isFalse (fun e => by cases e)

/-- A comparison for a conditional jump, unsigned. -/
public inductive Cmp where
  | eq
  | ne
  | ult
  | ule
  | ugt
  | uge
  deriving DecidableEq, Repr, Inhabited

/-- A Lin instruction over locations of type `L`. Labels are numbers local to a function. -/
public inductive Instr (L : Type) where
  /-- `dst := src` -/
  | mov (dst : L) (src : Operand L)
  /-- `dst := lhs op rhs` -/
  | bin (dst : L) (op : BinOp) (lhs rhs : Operand L)
  /-- `dst := the address of byte `offset` of the frame's data block` -/
  | frameAddr (dst : L) (offset : Nat)
  /-- `dst := zero-extended load of `width` bytes at `addr + offset`` -/
  | load (dst : L) (width : Width) (addr : Operand L) (offset : Nat)
  /-- store the low `width` bytes of `src` at `addr + offset` -/
  | store (width : Width) (addr : Operand L) (offset : Nat) (src : Operand L)
  /-- `dst := zero-extended load of `width` bytes at `base + index * 2^scale + offset`` -/
  | loadIdx (dst : L) (width : Width) (base index : Operand L) (scale offset : Nat)
  /-- store the low `width` bytes of `src` at `base + index * 2^scale + offset` -/
  | storeIdx (width : Width) (base index : Operand L) (scale offset : Nat) (src : Operand L)
  /-- call a function by symbol; `cCall` holds for a call of C -/
  | call (sym : String) (args : List (Operand L)) (dsts : List L) (cCall : Bool := false)
  /-- a system call -/
  | syscall (args : List (Operand L)) (dst : L)
  /-- a label, the target of jumps -/
  | label (l : Nat)
  /-- jump to a label -/
  | jmp (l : Nat)
  /-- jump to a label when the operand is not zero -/
  | jnz (cond : Operand L) (l : Nat)
  /-- jump to a label when the comparison holds -/
  | jcmp (cmp : Cmp) (lhs rhs : Operand L) (l : Nat)
  /-- leave the function with result words -/
  | ret (vals : List (Operand L))
  /-- charge `n` units of cost -/
  | tick (n : Nat)
  deriving Repr, Inhabited

/-- A location after register allocation: a machine register of type `R`, or a stack slot
numbered from zero in the frame's spill area. -/
public inductive Loc (R : Type) where
  | reg (r : R)
  | stack (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A Lin function over locations of type `L`. This is data. -/
public structure Fn (L : Type) where
  /-- the function's symbol -/
  name : String
  /-- the locations the parameter words arrive in -/
  params : List L
  /-- the number of result words -/
  results : Nat
  /-- the size in bytes of the frame's data block -/
  dataBytes : Nat
  /-- the number of stack slots for spills, zero before allocation -/
  stackSlots : Nat
  /-- the instructions -/
  code : List (Instr L)
  /-- whether its result goes through a hidden pointer, which decides its argument registers -/
  hiddenResult : Bool := false
  /-- the symbols it calls at a signature whose result goes through a hidden pointer, whose calls
  follow the target's convention for such a result -/
  hiddenCalls : List String := []
  deriving Repr, Inhabited

/-- A Lin module. This is data. -/
public structure Module (L : Type) where
  /-- the module's name -/
  name : String
  /-- the functions, numbered by position -/
  fns : List (Fn L)
  /-- the external symbols the functions call -/
  externs : List String
  deriving Repr, Inhabited

end Millipede.Lin
