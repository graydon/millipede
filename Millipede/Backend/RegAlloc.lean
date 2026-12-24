module

public import Millipede.Backend.Regs
public import Millipede.Backend.AllocCheck

/-!
# Register allocation

`allocate` gives every frame slot a location by greedy colouring of the interference graph and
proposes the result as an `Allocation`, which `checkAlloc` validates, so nothing here is proved.

Each slot takes the first allowed location of a list of preferences: a parameter's argument
register, the location of a move's other side, the register a call or a return passes it in, the
location of an operand that an operation reads into it, which spares a two-address machine its
copy, and then the allocatable registers in order. A slot with no allowed register takes the
lowest stack slot no neighbour holds.

The slots are coloured in the order of their numbers, which follows the code, so a slot's hints
are mostly coloured before it. When that spills, the allocator colours again in the order of a
slot's uses per instruction it is live across, weighted by the depth of the loops it is used in,
keeps that order's choice of the slots to spill, and colours the others in the order of their
numbers. It proposes whichever of the two colourings spills the uses of less weight.
-/

namespace Millipede.Backend

open Millipede.Lin
variable {R : Type} [DecidableEq R]

/-- The interference graph and the slots live across a call. This is data. -/
public structure Interference where
  /-- the number of slots, one more than the largest slot the function names -/
  slots : Nat
  /-- the neighbours of each slot -/
  neighbours : Array (List Nat)
  /-- whether each slot is live across a call -/
  acrossCall : Array Bool
  /-- for each slot, the slots it is moved from or to, whose locations it prefers -/
  moveHints : Array (List Nat)
  /-- for each slot, the operands an operation reads into it and the destinations it is read
  into, whose locations it prefers after the move hints -/
  opHints : Array (List Nat)

/-- Add an edge between two distinct slots. -/
@[expose] public def Interference.addEdge (graph : Interference) (a b : Nat) : Interference :=
  if a = b then graph
  else { graph with neighbours := (graph.neighbours.modify a (b :: ·)).modify b (a :: ·) }

/-- Whether an operation's operands may change places. -/
@[expose] public def BinOp.commutes : Flat.BinOp → Bool
  | .add | .mul | .band | .bor | .bxor => true
  | _ => false

/-- Add a hint between a destination and an operand it is computed from. -/
@[expose] public def Interference.addOpHint (graph : Interference) (dst : Nat) : Operand Nat → Interference
  | .loc x => { graph with opHints := (graph.opHints.modify dst (· ++ [x])).modify x (· ++ [dst]) }
  | .imm _ => graph

/-- Add the edges, call crossings and hints of one instruction, whose live-after slots are `out`. -/
@[expose] public def Interference.addInstr (graph : Interference) (instr : Instr Nat) (out : List Nat) :
    Interference :=
  let withDefs : Interference :=
    (defsOf instr).foldl
      (fun g d =>
        out.foldl
          (fun g x =>
            match instr with
            | .mov _ (.loc src) => if x = src then g else g.addEdge d x
            | _ => g.addEdge d x)
          g)
      graph
  match instr with
  | .call _ _ dsts _ =>
    let pairs : Interference :=
      dsts.foldl (fun g a => dsts.foldl (fun g b => g.addEdge a b) g) withDefs
    out.foldl
      (fun g x => if dsts.contains x then g else { g with acrossCall := g.acrossCall.set! x true })
      pairs
  | .mov dst (.loc src) =>
    { withDefs with moveHints := (withDefs.moveHints.modify dst (src :: ·)).modify src (dst :: ·) }
  | .bin dst op lhs rhs =>
    let withLhs : Interference := withDefs.addOpHint dst lhs
    if BinOp.commutes op then withLhs.addOpHint dst rhs else withLhs
  | _ => withDefs

/-- The interference graph of a function, given the slots live before each instruction. -/
@[expose] public def interference (fn : Fn Nat) (live : List (List Nat)) : Interference :=
  let named : List Nat := fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr
  let slots : Nat := named.foldl max 0 + 1
  let empty : Interference :=
    { slots, neighbours := Array.replicate slots [], acrossCall := Array.replicate slots false,
      moveHints := Array.replicate slots [], opHints := Array.replicate slots [] }
  let withParams : Interference :=
    fn.params.foldl (fun g a => fn.params.foldl (fun g b => g.addEdge a b) g) empty
  fn.code.zipIdx.foldl (fun g (instr, pc) => g.addInstr instr (liveAfter fn.code live pc instr))
    withParams

/-- The registers each slot is passed in: the argument registers of the calls that read it, the
result registers of the calls that write it, and the result registers of the returns that read
it. -/
@[expose] public def fixedHints (conv : RegConv R) (fn : Fn Nat) (slots : Nat) : Array (List R) :=
  let hint (hints : Array (List R)) (regs : List R) (ops : List (Operand Nat)) : Array (List R) :=
    (ops.zip regs).foldl
      (fun hints (op, r) =>
        match op with
        | .loc x => hints.modify x (· ++ [r])
        | .imm _ => hints)
      hints
  fn.code.foldl
    (fun hints instr =>
      match instr with
      | .call sym args dsts _ =>
        hint (hint hints (conv.argRegs (fn.hiddenCalls.contains sym)) args) conv.results
          (dsts.map .loc)
      | .ret vals => if fn.hiddenResult then hints else hint hints conv.results vals
      | _ => hints)
    (Array.replicate slots [])

/-- The depth of loops around each instruction, where a loop runs from a label to a jump back to
it. -/
@[expose] public def loopDepth (code : List (Instr Nat)) : Array Nat :=
  -- how many loops start at and end before each index
  let (starts, ends) :=
    code.zipIdx.foldl
      (fun (starts, ends) (instr, pc) =>
        (successors code pc instr).foldl
          (fun (starts, ends) q =>
            if q ≤ pc then (starts.modify q (· + 1), ends.modify (pc + 1) (· + 1))
            else (starts, ends))
          (starts, ends))
      (Array.replicate (code.length + 1) 0, Array.replicate (code.length + 1) 0)
  let (_, depths) :=
    (List.range code.length).foldl
      (fun (depth, depths) pc =>
        let depth : Nat := depth + starts.getD pc 0 - ends.getD pc 0
        (depth, depths.push depth))
      ((0 : Nat), (#[] : Array Nat))
  depths

/-- The weight of each slot's uses and definitions, eight times as much for each loop around
them up to three. -/
@[expose] public def useWeights (code : List (Instr Nat)) (slots : Nat) : Array Nat :=
  let depth : Array Nat := loopDepth code
  code.zipIdx.foldl
    (fun weights (instr, pc) =>
      let weight : Nat := 8 ^ min 3 (depth.getD pc 0)
      (usesOf instr ++ defsOf instr).foldl (fun weights x => weights.modify x (· + weight)) weights)
    (Array.replicate slots 0)

/-- The order in which to colour the slots when the first colouring spills: by weight of uses per
instruction live across, the highest first. -/
@[expose] public def priorityOrder (weights : Array Nat) (live : List (List Nat)) (slots : Nat) : List Nat :=
  let spans : Array Nat :=
    live.foldl (fun spans xs => xs.foldl (fun spans x => spans.modify x (· + 1)) spans)
      (Array.replicate slots 0)
  let priority : Nat → Nat := fun x => weights.getD x 0 * 1024 / (spans.getD x 0 + 1)
  (List.range slots).mergeSort fun a b => priority a ≥ priority b

/-- The lowest stack slot not in `taken`, searching at most `fuel` slots from `n`. -/
@[expose] public def freeStackSlot {R : Type} [DecidableEq R] (taken : List (Loc R)) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if taken.contains (.stack n) then freeStackSlot taken fuel (n + 1) else n

/-- Colour the slots in the order `order`, the slots `spilled` marks on the stack. -/
@[expose] public def colour (conv : RegConv R) (fn : Fn Nat) (graph : Interference) (fixed : Array (List R))
    (order : List Nat) (spilled : Array Bool) : List (Loc R) :=
  let isReg : Loc R → Bool := fun
    | .reg r => conv.allocatable.contains r
    | .stack _ => false
  let locs : Array (Option (Loc R)) :=
    order.foldl
      (fun locs slot =>
        let coloured : List Nat → List (Loc R) := fun slots =>
          slots.filterMap fun n => locs.getD n none
        let taken : List (Loc R) := coloured (graph.neighbours.getD slot [])
        let allowed : Loc R → Bool := fun loc =>
          !taken.contains loc && (!graph.acrossCall.getD slot false || conv.keptByCalls loc)
        let paramHint : List (Loc R) :=
          match fn.params.idxOf? slot with
          | some i => ((conv.argRegs fn.hiddenResult)[i]?.map Loc.reg).toList
          | none => []
        let candidates : List (Loc R) :=
          paramHint ++ (coloured (graph.moveHints.getD slot [])).filter isReg ++
            ((fixed.getD slot []).map Loc.reg).filter isReg ++
            (coloured (graph.opHints.getD slot [])).filter isReg ++
            conv.allocatable.map Loc.reg
        let loc : Loc R :=
          match (if spilled.getD slot false then none else candidates.find? allowed) with
          | some loc => loc
          | none => .stack (freeStackSlot taken (taken.length + 1) 0)
        locs.set! slot (some loc))
      (Array.replicate graph.slots none)
  locs.toList.map (·.getD (.stack 0))

/-- The weight of the uses of the slots a colouring puts on the stack. -/
@[expose] public def spillWeight (weights : Array Nat) (locs : List (Loc R)) : Nat :=
  locs.zipIdx.foldl
    (fun total (loc, x) =>
      match loc with
      | .stack _ => total + weights.getD x 0
      | .reg _ => total)
    0

/-- The location of each slot: the colouring in the order of the slots, or, when that spills, the
one that spills the slots a colouring by priority spills, whichever spills less weight. -/
@[expose] public def chooseLocs (conv : RegConv R) (fn : Fn Nat) (live : List (List Nat)) : List (Loc R) :=
  let graph : Interference := interference fn live
  let fixed : Array (List R) := fixedHints conv fn graph.slots
  let inOrder : List Nat := List.range graph.slots
  let noSpills : Array Bool := Array.replicate graph.slots false
  let first : List (Loc R) := colour conv fn graph fixed inOrder noSpills
  if
      first.all
        (fun
          | .reg _ => true
          | .stack _ => false) then
    first
  else
    let weights : Array Nat := useWeights fn.code graph.slots
    let byPriority : List (Loc R) :=
      colour conv fn graph fixed (priorityOrder weights live graph.slots) noSpills
    let spilled : Array Bool :=
      byPriority.toArray.map fun
        | .stack _ => true
        | .reg _ => false
    let second : List (Loc R) :=
      colour conv fn graph fixed
        (inOrder.filter (!spilled.getD · false) ++ inOrder.filter (spilled.getD · false)) spilled
    if spillWeight weights second < spillWeight weights first then second else first

/-- The number of stack slots a list of locations uses. -/
@[expose] public def stackSlotsOf (locs : List (Loc R)) : Nat :=
  locs.foldl
    (fun acc loc =>
      match loc with
      | .stack n => max acc (n + 1)
      | .reg _ => acc)
    0

/-- Whether an instruction only defines a slot that `out` does not hold. -/
@[expose] public def deadDef (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ =>
    !out.contains dst
  | _ => false

/-- The code with every dead definition under `live` replaced by `tick 0`, so that a liveness of
it finds dead what only those definitions read, such as the product of an address whose sum is
dead. -/
@[expose] public def withoutDead (code : List (Instr Nat)) (live : List (List Nat)) : List (Instr Nat) :=
  code.zipIdx.map fun (instr, pc) =>
    if deadDef instr (liveAfter code live pc instr) then .tick 0 else instr

/-- The allocation the allocator proposes for one function. Its liveness is that of the code
without the dead definitions, which the checker lets read slots that are not live. -/
@[expose] public def allocate (conv : RegConv R) (fn : Fn Nat) [Inhabited R] : Allocation (Loc R) :=
  let live : List (List Nat) := liveness (withoutDead fn.code (liveness fn.code))
  let locs : List (Loc R) := chooseLocs conv fn live
  let loc : Nat → Loc R := fun slot => locs.getD slot default
  let code : List (Option (Instr (Loc R))) :=
    fn.code.zipIdx.map fun (instr, pc) =>
      if droppable loc instr (liveAfter fn.code live pc instr) then none
      else some (renameInstr loc instr)
  { locs, code, live, stackSlots := stackSlotsOf locs }

end Millipede.Backend
