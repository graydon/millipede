module

public import Millipede.Backend.Regs
public import Millipede.Backend.AllocCheck

/-!
# Register allocation

`allocate` gives every frame slot of a Lin function a location, by greedy colouring of the graph
of slots that interfere, and proposes the function over locations as an `Allocation`, which
`checkAlloc` validates. Nothing here is proved, because the checker refuses a wrong proposal.

The allocator computes the live slots with `liveness`. A slot interferes with every other slot
live after an instruction that writes it, except the source of a move, and the parameters
interfere with each other because they arrive together. A slot live across a call must not lose
its word to the call, so it gets a register that calls keep or a stack slot. The slots are
coloured in order of their numbers, each with the first register of the target's preference
that no neighbour holds, trying first the argument register a parameter arrives in and the
location of a slot it is moved from or to. A slot that finds no register goes to the lowest stack
slot that no neighbour holds, so spilled slots that never interfere share a stack slot.

The new code keeps every instruction renamed, except a definition of a slot that is dead after
it and a move between two slots at one location, which it drops.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin

variable {R : Type} [DecidableEq R]

/-- The interference graph of a function and the slots live across a call. This is data the
allocator computes. -/
structure Interference where
  /-- the number of slots, one more than the largest slot the function names -/
  slots : Nat
  /-- the neighbours of each slot -/
  neighbours : Array (List Nat)
  /-- whether each slot is live across a call -/
  acrossCall : Array Bool
  /-- for each slot, the slots it is moved from or to, whose locations it prefers -/
  moveHints : Array (List Nat)

/-- Add an edge between two distinct slots. -/
def Interference.addEdge (graph : Interference) (a b : Nat) : Interference :=
  if a = b then graph
  else { graph with neighbours := (graph.neighbours.modify a (b :: ·)).modify b (a :: ·) }

/-- Add the edges, call crossings and hints of one instruction, whose live-after slots are
`out`. -/
def Interference.addInstr (graph : Interference) (instr : Instr Nat) (out : List Nat) :
    Interference :=
  let withDefs : Interference := (defsOf instr).foldl (fun g d =>
    out.foldl (fun g x => match instr with
      | .mov _ (.loc src) => if x = src then g else g.addEdge d x
      | _ => g.addEdge d x) g) graph
  match instr with
  | .call _ _ dsts =>
    let pairs : Interference := dsts.foldl (fun g a => dsts.foldl (fun g b => g.addEdge a b) g)
      withDefs
    out.foldl (fun g x => if dsts.contains x then g
      else { g with acrossCall := g.acrossCall.set! x true }) pairs
  | .mov dst (.loc src) =>
    { withDefs with moveHints := (withDefs.moveHints.modify dst (src :: ·)).modify src (dst :: ·) }
  | _ => withDefs

/-- The interference graph of a function, given the slots live before each instruction. -/
def interference (fn : Fn Nat) (live : List (List Nat)) : Interference :=
  let named : List Nat := fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr
  let slots : Nat := named.foldl max 0 + 1
  let empty : Interference :=
    { slots, neighbours := Array.replicate slots [], acrossCall := Array.replicate slots false,
      moveHints := Array.replicate slots [] }
  let withParams : Interference :=
    fn.params.foldl (fun g a => fn.params.foldl (fun g b => g.addEdge a b) g) empty
  fn.code.zipIdx.foldl (fun g (instr, pc) => g.addInstr instr (liveAfter fn.code live pc instr))
    withParams

/-- The lowest stack slot not in `taken`, searching at most `fuel` slots from `n`. -/
def freeStackSlot {R : Type} [DecidableEq R] (taken : List (Loc R)) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if taken.contains (.stack n) then freeStackSlot taken fuel (n + 1) else n

/-- Colour the slots in order, given the locations of the slots before them. -/
def colour (conv : RegConv R) (fn : Fn Nat) (graph : Interference) : List (Loc R) :=
  (List.range graph.slots).foldl (fun (locs : Array (Loc R)) slot =>
    let taken : List (Loc R) :=
      (graph.neighbours.getD slot []).filterMap fun n => if n < slot then locs[n]? else none
    let allowed : Loc R → Bool := fun loc =>
      !taken.contains loc && (!graph.acrossCall.getD slot false || conv.keptByCalls loc)
    let paramHint : List (Loc R) :=
      match fn.params.idxOf? slot with
      | some i => (conv.args[i]?.map Loc.reg).toList
      | none => []
    let moveHint : List (Loc R) :=
      (graph.moveHints.getD slot []).filterMap fun n => if n < slot then locs[n]? else none
    let candidates : List (Loc R) :=
      paramHint ++ moveHint.filter (fun
        | .reg r => conv.allocatable.contains r
        | .stack _ => false) ++ conv.allocatable.map Loc.reg
    let loc : Loc R := match candidates.find? allowed with
      | some loc => loc
      | none => .stack (freeStackSlot taken (taken.length + 1) 0)
    locs.push loc) #[] |>.toList

/-- The number of stack slots a list of locations uses. -/
def stackSlotsOf (locs : List (Loc R)) : Nat :=
  locs.foldl (fun acc loc => match loc with
    | .stack n => max acc (n + 1)
    | .reg _ => acc) 0

/-- The allocation the allocator proposes for one function. -/
def allocate (conv : RegConv R) (fn : Fn Nat) [Inhabited R] : Allocation (Loc R) :=
  let live : List (List Nat) := liveness fn.code
  let locs : List (Loc R) := colour conv fn (interference fn live)
  let loc : Nat → Loc R := fun slot => locs.getD slot default
  let code : List (Option (Instr (Loc R))) := fn.code.zipIdx.map fun (instr, pc) =>
    if droppable loc instr (liveAfter fn.code live pc instr) then none
    else some (renameInstr loc instr)
  { locs, code, live, stackSlots := stackSlotsOf locs }

end Millipede.Backend
