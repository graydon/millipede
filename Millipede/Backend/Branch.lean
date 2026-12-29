module

public import Millipede.Backend.Liveness

/-!
# The branch pass

`linearize` tests a condition by computing it into a slot with a comparison and then jumping when
the slot is not zero. The branch pass turns each such pair `bin d op a b; jnz d l`, where `op` is
a comparison and neither operand is `d`, into `bin d op a b; jcmp cmp a b l`, so the selector
emits one compare and one conditional jump. The comparison stays in place, and when nothing reads
`d` afterwards, register allocation drops it as a dead definition.

The pass keeps the length of the code and the position of every label, and
`Millipede.Backend.BranchCheck` validates its output instruction by instruction.
-/

namespace Millipede.Backend

open Millipede.Lin (Operand Instr Cmp Fn Module)
open Millipede.Flat (BinOp)

/-- The comparison of a conditional jump that holds exactly when a comparison operation gives a
nonzero word, if `op` is a comparison. -/
@[expose]
public def cmpOfBinOp : BinOp → Option Cmp
  | .eq => some .eq
  | .ne => some .ne
  | .ult => some .ult
  | .ule => some .ule
  | .add | .sub | .mul | .mulhu | .udiv | .urem | .band | .bor | .bxor | .shl | .shr | .sdiv |
    .srem | .sar | .slt | .sle | .rol32 => none

/-- The conditional jump that replaces `instr` when the instruction before it is `prev`: a
`jnz d l` after a comparison `bin d op a b` whose operands are not `d` becomes `jcmp cmp a b l`. -/
@[expose]
public def fuseBranch (prev instr : Instr Nat) : Option (Instr Nat) :=
  match prev, instr with
  | .bin d op lhs rhs, .jnz (.loc cond) l =>
    match cmpOfBinOp op with
    | some cmp =>
      if cond = d ∧ lhs ≠ .loc d ∧ rhs ≠ .loc d then some (.jcmp cmp lhs rhs l) else none
    | none => none
  | _, _ => none

/-- Rewrite every instruction `fuseBranch` fuses, given the instruction before the list. -/
@[expose]
public def branchCodeFrom : Option (Instr Nat) → List (Instr Nat) → List (Instr Nat)
  | _, [] => []
  | prev, instr :: rest =>
    (match prev.bind (fuseBranch · instr) with
      | some fused => fused
      | none => instr) ::
      branchCodeFrom (some instr) rest

/-- The branch pass on one function. -/
@[expose]
public def branchFn (fn : Fn Nat) : Fn Nat :=
  { fn with code := branchCodeFrom none fn.code }

end Millipede.Backend
