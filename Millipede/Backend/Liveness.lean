module

public import Millipede.Compile.LinSem

/-!
# Liveness of Lin

A location is live before an instruction when some path from the instruction reads it before
writing it. Register allocation computes the slots live before every instruction of a function
with `liveness`, the usual backward iteration to a fixpoint, and the allocation checker takes the
result as an annotation of the function, which it validates instead of trusting. The validation
asks only that the annotation be closed under the flow of the code, which `usesOf`, `defsOf` and
`successors` describe, so `liveness` itself carries no proof.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin (Operand Instr findLabel)

-- Instructions are compared by the checkers of the branch pass and of register allocation.
deriving instance DecidableEq for Millipede.Lin.Instr

variable {L : Type}

/-- The locations an operand reads. -/
def operandLocs : Operand L → List L
  | .loc l => [l]
  | .imm _ => []

/-- The locations an instruction reads. -/
def usesOf : Instr L → List L
  | .mov _ src => operandLocs src
  | .bin _ _ lhs rhs => operandLocs lhs ++ operandLocs rhs
  | .frameAddr _ _ => []
  | .load _ _ addr _ => operandLocs addr
  | .store _ addr _ src => operandLocs addr ++ operandLocs src
  | .call _ args _ => args.flatMap operandLocs
  | .syscall args _ => args.flatMap operandLocs
  | .label _ => []
  | .jmp _ => []
  | .jnz cond _ => operandLocs cond
  | .jcmp _ lhs rhs _ => operandLocs lhs ++ operandLocs rhs
  | .ret vals => vals.flatMap operandLocs
  | .tick _ => []

/-- The locations an instruction writes. -/
def defsOf : Instr L → List L
  | .mov dst _ => [dst]
  | .bin dst _ _ _ => [dst]
  | .frameAddr dst _ => [dst]
  | .load dst _ _ _ => [dst]
  | .store _ _ _ _ => []
  | .call _ _ dsts => dsts
  | .syscall _ dst => [dst]
  | .label _ => []
  | .jmp _ => []
  | .jnz _ _ => []
  | .jcmp _ _ _ _ => []
  | .ret _ => []
  | .tick _ => []

/-- The indices of the instructions that may run after the instruction `instr` at index `pc` of
`code`. A jump to a missing label has no successor along that edge, because the jump is stuck. -/
def successors [DecidableEq L] (code : List (Instr L)) (pc : Nat) : Instr L → List Nat
  | .jmp l => (findLabel code l).toList
  | .jnz _ l => (pc + 1) :: (findLabel code l).toList
  | .jcmp _ _ _ l => (pc + 1) :: (findLabel code l).toList
  | .ret _ => []
  | _ => [pc + 1]

/-- Insert a number into a list kept sorted and free of duplicates. -/
def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest => if n < m then n :: m :: rest else if n = m then m :: rest
    else m :: insertSorted n rest

/-- The union of a list with a sorted list free of duplicates, sorted and free of duplicates. -/
def unionSorted (extra base : List Nat) : List Nat :=
  extra.foldl (fun acc n => insertSorted n acc) base

/-- The slots live after the instruction at `pc`: the union of the live slots before its
successors. -/
def liveOutOf (code : List (Instr Nat)) (live : Array (List Nat)) (pc : Nat) (instr : Instr Nat) :
    List Nat :=
  (successors code pc instr).foldl (fun acc q => unionSorted (live.getD q []) acc) []

/-- One backward pass of the liveness iteration, which recomputes the slots live before each
instruction from the last instruction to the first. -/
def livenessPass (code : List (Instr Nat)) (live : Array (List Nat)) : Array (List Nat) :=
  (code.zipIdx.reverse).foldl (fun acc (instr, pc) =>
    let out : List Nat := liveOutOf code acc pc instr
    let kept : List Nat := out.filter fun x => !(defsOf instr).contains x
    acc.set! pc (unionSorted (usesOf instr) (unionSorted kept []))) live

/-- Iterate liveness passes until nothing changes, for at most `fuel` passes. -/
def livenessIter (code : List (Instr Nat)) : Nat → Array (List Nat) → Array (List Nat)
  | 0, live => live
  | fuel + 1, live =>
    let next : Array (List Nat) := livenessPass code live
    if next == live then live else livenessIter code fuel next

/-- The slots live before each instruction of `code`, indexed by the instruction's position. The
iteration stops at a fixpoint, which it reaches within one pass per pair of an instruction and a
slot, because every pass only adds slots. -/
def liveness (code : List (Instr Nat)) : List (List Nat) :=
  let slots : Nat := (code.flatMap fun instr => usesOf instr ++ defsOf instr).foldl max 0 + 1
  (livenessIter code (code.length * slots + 2) (Array.replicate code.length [])).toList

end Millipede.Backend
