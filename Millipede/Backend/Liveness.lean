module

public import Millipede.Compile.LinSem

/-!
# Liveness of Lin

A location is live before an instruction when some path from it reads the location before
writing it. `liveness` iterates backward to a fixpoint and carries no proof, because the
allocation checker validates its result.
-/

namespace Millipede.Backend

open Millipede.Lin (Operand Instr findLabel)

-- Instructions are compared by the checkers of the branch pass and of register allocation.
deriving instance DecidableEq for Millipede.Lin.Instr

variable {L : Type}

/-- The locations an operand reads. -/
@[expose] public def operandLocs : Operand L → List L
  | .loc l => [l]
  | .imm _ => []

/-- The locations an instruction reads. -/
@[expose] public def usesOf : Instr L → List L
  | .mov _ src => operandLocs src
  | .bin _ _ lhs rhs => operandLocs lhs ++ operandLocs rhs
  | .frameAddr _ _ => []
  | .load _ _ addr _ => operandLocs addr
  | .store _ addr _ src => operandLocs addr ++ operandLocs src
  | .loadIdx _ _ base index _ _ => operandLocs base ++ operandLocs index
  | .storeIdx _ base index _ _ src => operandLocs base ++ operandLocs index ++ operandLocs src
  | .call _ args _ _ => args.flatMap operandLocs
  | .syscall args _ => args.flatMap operandLocs
  | .label _ => []
  | .jmp _ => []
  | .jnz cond _ => operandLocs cond
  | .jcmp _ lhs rhs _ => operandLocs lhs ++ operandLocs rhs
  | .ret vals => vals.flatMap operandLocs
  | .tick _ => []

/-- The locations an instruction writes. -/
@[expose] public def defsOf : Instr L → List L
  | .mov dst _ | .bin dst .. | .frameAddr dst _ | .load dst .. | .loadIdx dst .. | .syscall _ dst =>
    [dst]
  | .call _ _ dsts _ => dsts
  | .store .. | .storeIdx .. | .label _ | .jmp _ | .jnz .. | .jcmp .. | .ret _ | .tick _ => []

/-- The indices of the instructions that may run after the instruction `instr` at index `pc` of
`code`. A jump to a missing label has no successor along that edge, because the jump is stuck. -/
@[expose] public def successors [DecidableEq L] (code : List (Instr L)) (pc : Nat) : Instr L → List Nat
  | .jmp l => (findLabel code l).toList
  | .jnz _ l => (pc + 1) :: (findLabel code l).toList
  | .jcmp _ _ _ l => (pc + 1) :: (findLabel code l).toList
  | .ret _ => []
  | .mov .. | .bin .. | .frameAddr .. | .load .. | .store .. | .loadIdx .. | .storeIdx .. |
    .call .. | .syscall .. | .label _ | .tick _ => [pc + 1]

/-- Insert a number into a list kept sorted and free of duplicates. -/
@[expose] public def insertSorted (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: rest =>
    if n < m then n :: m :: rest else if n = m then m :: rest else m :: insertSorted n rest

/-- The union of a list with a sorted list free of duplicates, sorted and free of duplicates. -/
@[expose] public def unionSorted (extra base : List Nat) : List Nat :=
  extra.foldl (fun acc n => insertSorted n acc) base

/-- The slots live after the instruction at `pc`: those live before its successors. -/
@[expose] public def liveOutOf (code : List (Instr Nat)) (live : Array (List Nat)) (pc : Nat) (instr : Instr Nat) :
    List Nat :=
  (successors code pc instr).foldl (fun acc q => unionSorted (live.getD q []) acc) []

/-- One backward pass of liveness over the code, from the last instruction to the first. -/
@[expose] public def livenessPass (code : List (Instr Nat)) (live : Array (List Nat)) : Array (List Nat) :=
  (code.zipIdx.reverse).foldl
    (fun acc (instr, pc) =>
      let out : List Nat := liveOutOf code acc pc instr
      let kept : List Nat := out.filter fun x => !(defsOf instr).contains x
      acc.set! pc (unionSorted (usesOf instr) (unionSorted kept [])))
    live

/-- Iterate liveness passes until nothing changes, for at most `fuel` passes. -/
@[expose] public def livenessIter (code : List (Instr Nat)) : Nat → Array (List Nat) → Array (List Nat)
  | 0, live => live
  | fuel + 1, live =>
    let next : Array (List Nat) := livenessPass code live
    if next == live then live else livenessIter code fuel next

/-- The slots live before each instruction of `code`, iterated to a fixpoint. -/
@[expose] public def liveness (code : List (Instr Nat)) : List (List Nat) :=
  let slots : Nat := (code.flatMap fun instr => usesOf instr ++ defsOf instr).foldl max 0 + 1
  (livenessIter code (code.length * slots + 2) (Array.replicate code.length [])).toList

end Millipede.Backend
