module

public import Millipede.Backend.Regs
public import Millipede.Backend.AllocCheck

/-!
# Register allocation

`allocate` gives every frame slot a location by greedy colouring of the interference graph and
proposes the result as an `Allocation`, which `checkAlloc` validates, so nothing here is proved.
Each slot takes the first allowed register, preferring a parameter's argument register and the
location of a move's other side, or else the lowest stack slot no neighbour holds.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin

variable {R : Type} [DecidableEq R]

/-- The interference graph and the slots live across a call. This is data. -/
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

/-- Add the edges, call crossings and hints of one instruction, whose live-after slots are `out`. -/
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
      | some i => ((conv.argRegs fn.hiddenResult)[i]?.map Loc.reg).toList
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

/-- Whether an instruction only defines a slot that `out` does not hold. -/
def deadDef (instr : Instr Nat) (out : List Nat) : Bool :=
  match instr with
  | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ | .load dst _ _ _ | .loadIdx dst _ _ _ _ _ =>
    !out.contains dst
  | _ => false

/-- The code with every dead definition under `live` replaced by `tick 0`, so that a liveness of
it finds dead what only those definitions read, such as the product of an address whose sum is
dead. -/
def withoutDead (code : List (Instr Nat)) (live : List (List Nat)) : List (Instr Nat) :=
  code.zipIdx.map fun (instr, pc) =>
    if deadDef instr (liveAfter code live pc instr) then .tick 0 else instr

/-- The allocation the allocator proposes for one function. Its liveness is that of the code
without the dead definitions, which the checker lets read slots that are not live. -/
def allocate (conv : RegConv R) (fn : Fn Nat) [Inhabited R] : Allocation (Loc R) :=
  let live : List (List Nat) := liveness (withoutDead fn.code (liveness fn.code))
  let locs : List (Loc R) := colour conv fn (interference fn live)
  let loc : Nat → Loc R := fun slot => locs.getD slot default
  let code : List (Option (Instr (Loc R))) := fn.code.zipIdx.map fun (instr, pc) =>
    if droppable loc instr (liveAfter fn.code live pc instr) then none
    else some (renameInstr loc instr)
  { locs, code, live, stackSlots := stackSlotsOf locs }

end Millipede.Backend
