module

public import Millipede.RegAlloc.Check
public import Millipede.RegAlloc.EntryCopy
public import Millipede.RegAlloc.IdOps

@[expose] public section

/-!
# The register allocator

The allocator is ordinary Lean code with no proof. Whatever it proposes is validated by the
proved checker `check`, and `alloc` refuses the program, naming the functions, when the check
fails, so a bug in the allocator can make a compile fail but never make it wrong.

The allocator handles one function at a time in index order, because a call site needs the
entry map of its callee. For each function it takes the following steps:

1. It computes the live slots of each position by backward iteration to a fixed point. A call
   uses only the argument positions that are live at the callee's entry. A move of a slot to
   itself neither uses nor defines it. A move or binary operation whose destination is dead
   after it becomes such a move, and the liveness is computed again until no more change, so a
   chain of definitions that only feed each other disappears.
2. It joins the live points `(pc, y)` and the definitions `(pc, x)` along control flow into webs
   with union-find. Every web gets one location for its whole life, so no move is ever inserted
   and code positions do not change.
3. Two webs interfere when one is defined at a position that the other is carried across, or when
   both are live at the function's entry. Two webs live at the same point without such a
   definition hold the same value there, so they may share a location. A move `x := y` gives `x`
   the value of `y`, and a web that holds the value of `y` at the move, as straight-line moves
   before it show, is exempt from interfering with the definition of `x`, so that a chain of
   copies collapses into one location.
4. It colours the webs greedily by weight, counting uses and definitions eight times over for
   each enclosing loop up to three, and prefers the colour of a move's other end. Locations
   `0 … k-1` are the preserved register locations and `k … k+c-1` the caller-saved ones, which
   the selector places in machine registers, so `k = c = 0` only compacts the slots. A web live
   across an instruction that destroys a caller-saved register (a call destroys them all) does
   not get that register; a web live across none tries the caller-saved registers first. The
   results of a call get consecutive locations, and the destination of a one-byte `read`, whose
   buffer is its slot, never gets a register location. A parameter in a slot `y` that `pins`
   assigns argument `i` is coloured first when it is live at entry, with location `k + i` if its
   web may take that register.
5. It rewrites every instruction through the maps, and a call passes its arguments in the
   positions of the callee's entry map.

A function whose result groups cannot be coloured, or whose colouring needs more frame words
(`Sel.frameW`: a caller-saved location has none) than its frame has locations, is coloured again
without caller-saved registers, and if that fails too it keeps its slots unchanged.
-/

namespace Millipede.RegAlloc.Alloc

open Flat (Operand ExtArg)
open Lin (Instr Prog)

def opSlots : Operand → List Nat
  | .slot y => [y]
  | .imm _ => []

def extSlots : ExtArg → List Nat
  | .word a => opSlots a
  | .mem a n => opSlots a ++ opSlots n
  | .outMem a c => opSlots a ++ opSlots c
  | .wordOut a => opSlots a
  | _ => []

/-- The union of two strictly increasing lists, with their total length as fuel. -/
def merge : Nat → List Nat → List Nat → List Nat
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | f + 1, x :: a, y :: b =>
    if x < y then x :: merge f a (y :: b)
    else if y < x then y :: merge f (x :: a) b
    else x :: merge f a b

/-- The union of two sets of slots, each a strictly increasing list. -/
def uni (a b : List Nat) : List Nat := merge (a.length + b.length) a b

/-- The merge of two lists sorted by `le`, taking from the first on ties, with their total length
as fuel. -/
def mergeBy {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | f + 1, x :: a, y :: b =>
    if le x y then x :: mergeBy le f a (y :: b) else y :: mergeBy le f (x :: a) b

/-- A stable merge sort by `le`, structurally recursive on the fuel `n` (the length suffices), so
the kernel reduces it. -/
def sortBy {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | n + 1, l =>
    if l.length ≤ 1 then l
    else mergeBy le l.length (sortBy le n (l.take (l.length / 2))) (sortBy le n (l.drop (l.length / 2)))

/-- The set of a list. -/
def toSet (l : List Nat) : List Nat := l.foldl (fun acc x => uni [x] acc) []

/-- The uses, definitions and successors of the instruction at `pc`, where `entry g` gives the
slots live at the entry of function `g` and `rl g` the number of words it returns. -/
def info (rl : Nat → Nat) (fn : Lin.Fn) (entry : Nat → List Nat) (pc : Nat) :
    Instr → List Nat × List Nat × List Nat
  | .mov x a => if a == .slot x then ([], [], [pc + 1]) else (opSlots a, [x], [pc + 1])
  | .bin _ x a b => (opSlots a ++ opSlots b, [x], [pc + 1])
  | .load _ x a _ => (opSlots a, [x], [pc + 1])
  | .store _ a _ b => (opSlots a ++ opSlots b, [], [pc + 1])
  | .jmp l => ([], [], [l])
  | .jz c l => (opSlots c, [], [pc + 1, l])
  | .jcmp cs l => ((Lin.Cmp.ops cs).flatMap opSlots, [], [pc + 1, l])
  | .call g args d => ((entry g).flatMap (fun y => opSlots (args.getD y (.imm 0))),
      (List.range (rl g)).map (d + ·), [pc + 1])
  | .ret => (fn.ret.flatMap opSlots, [], [])
  | .ext _ _ x args _ => (args.flatMap extSlots, [x], [pc + 1])
  | .tick _ => ([], [], [pc + 1])
  | .base x => ([], [x], [pc + 1])
  | .block x => ([], [x], [pc + 1])

/-- The loop depth of each position of `code`, which counts the back edges `l ≤ pc` around it. -/
def loopDepth (code : Array Instr) : Array Nat := Id.run do
  let mut depth : Array Nat := Array.replicate code.size 0
  for pc in [0:code.size] do
    let l? := match code[pc]! with
      | .jmp l => some l | .jz _ l => some l | .jcmp _ l => some l | _ => none
    if let some l := l? then
      if l ≤ pc then
        for q in [l:pc + 1] do depth := depth.set! q (depth[q]! + 1)
  return depth

/-- The weight of a use or definition at loop depth `d`, which grows by a factor of 8 a level. -/
def depthWeight (d : Nat) : Nat := match d with | 0 => 1 | 1 => 8 | 2 => 64 | _ => 512

/-- The live-in slots of every position, by backward iteration in which the sets only grow. -/
def liveness (infos : Array (List Nat × List Nat × List Nat)) : Array (List Nat) := Id.run do
  let n := infos.size
  let mut live : Array (List Nat) := Array.replicate n []
  let mut changed := true
  for _ in [0:10000] do
    if !changed then break
    changed := false
    for idx in [0:n] do
      let pc := n - 1 - idx
      let (u, d, ss) := infos[pc]!
      let out := ss.foldl (fun acc s => uni (live.getD s []) acc) []
      let inn := uni (toSet u) (out.filter fun y => !d.contains y)
      if inn.length != (live[pc]!).length then
        live := live.set! pc inn
        changed := true
  return live

/-- The root of `x` in the union-find forest `par`. -/
def find (par : Array Nat) (x : Nat) : Nat := Id.run do
  let mut y := x
  for _ in [0:par.size] do
    let p := par.getD y y
    if p == y then break
    y := p
  return y

/-- Points every node on the path from `x` to its root `r` at `r`, which keeps every node's root. -/
def compress (par : Array Nat) (x r : Nat) : Array Nat := Id.run do
  let mut par := par
  let mut y := x
  for _ in [0:par.size] do
    let p := par.getD y y
    if p == y then break
    par := par.set! y r
    y := p
  return par

/-- Joins the sets of `a` and `b`, with the root of `b`'s set as the root, and shortens the paths
from `a` and `b`. -/
def link (par : Array Nat) (a b : Nat) : Array Nat :=
  let ra := find par a
  let rb := find par b
  let par := compress (compress par a ra) b rb
  if ra == rb then par else par.set! ra rb

def lookup (M : List (Nat × Nat)) (y : Nat) : Option Nat := (M.find? (·.1 == y)).map (·.2)

def ren (M : List (Nat × Nat)) : Operand → Operand
  | .slot y => .slot ((lookup M y).getD y)
  | .imm w => .imm w

def renExt (M : List (Nat × Nat)) : ExtArg → ExtArg
  | .word a => .word (ren M a)
  | .mem a n => .mem (ren M a) (ren M n)
  | .outMem a c => .outMem (ren M a) (ren M c)
  | .wordOut a => .wordOut (ren M a)
  | a => a

/-- Whether `ins` is a one-byte `read` whose buffer is its destination slot. -/
def isReadOut : Instr → Bool
  | .ext "read" false _ [.word _, .out 1] => true
  | _ => false

/-- The result of allocating one function. -/
structure FnRes where
  fn : Lin.Fn
  maps : Array LocMap
  /-- The number of webs in register locations, kept with `inSlots` for statistics only. -/
  inRegs : Nat
  inSlots : Nat
  fallback : Bool

/-- Rewrite function `fn` given its maps and the location `defLoc pc x` of each definition, where
`entryMaps g` is the entry map of function `g` and `rl g` the number of words it returns. -/
def rewrite (rl : Nat → Nat) (fn : Lin.Fn) (frame : Nat) (maps : Array LocMap)
    (defLoc : Nat → Nat → Nat) (entryMaps : Nat → LocMap) (retPc : Nat) : Lin.Fn :=
  let M := fun pc => maps.getD pc []
  let code := (fn.code.zipIdx).map fun (i, pc) => match i with
    | .mov x a =>
      if a == .slot x then (let l := (lookup (M pc) x).getD 0; .mov l (.slot l))
      else .mov (defLoc pc x) (ren (M pc) a)
    | .bin op x a b => .bin op (defLoc pc x) (ren (M pc) a) (ren (M pc) b)
    | .load w x a off => .load w (defLoc pc x) (ren (M pc) a) off
    | .store w a off b => .store w (ren (M pc) a) off (ren (M pc) b)
    | .jz c l => .jz (ren (M pc) c) l
    | .jcmp cs l => .jcmp (cs.map fun c => { c with a := ren (M pc) c.a, b := ren (M pc) c.b }) l
    | .call g args d =>
      let E := entryMaps g
      let len := E.foldl (fun m p => max m (p.2 + 1)) 0
      let args' := (List.range len).map fun l =>
        match E.find? (·.2 == l) with
        | some (y, _) => ren (M pc) (args.getD y (.imm 0))
        | none => .imm 0
      .call g args' (if rl g = 0 then 0 else defLoc pc d)
    | .ext sym nr x args c => .ext sym nr (defLoc pc x) (args.map (renExt (M pc))) c
    | .base x => .base (defLoc pc x)
    | .block x => .block (defLoc pc x)
    | i => i
  { fn with frame := frame, code := code, ret := fn.ret.map (ren (M retPc)) }

/-- The register classes the allocator colours with. Locations `0 … k-1` are preserved registers,
which keep their value across everything; locations `k … k+c-1` are caller-saved registers; the
rest are frame slots. `kill ins` lists, by their index `0 … c-1`, the caller-saved registers that
`ins` destroys for a value live across it, and those a value live into it may not take; the
selectors' classes leave the second list empty, and the clobber mutants of the differential tests
use it to steer values into particular registers. By default a web live
across no instruction that destroys a caller-saved register tries the caller-saved registers
first and every other web the preserved ones first; `callerFirst := some b` puts the
caller-saved registers first for every web (`b`) or for none (`!b`). Before either, a web tries
the register its value is next used or defined in: the `i`-th returned word of `ret` or of a
call (`resReg i`), the `i`-th argument of an extern call (`argReg i`), or, when `callHint` is set,
the caller-saved location `l` of the callee's entry that a call passes it in, so that no move is
needed there. -/
structure Classes where
  k : Nat
  c : Nat := 0
  kill : Instr → List Nat × List Nat := fun _ => ([], [])
  callerFirst : Option Bool := none
  /-- Whether values that hold the same value may share a location (step 3 above); when `false`,
  any two webs live at the same point interfere. -/
  copies : Bool := true
  /-- The caller-saved register, by index, that holds the `i`-th returned word, if any. -/
  resReg : Nat → Option Nat := fun _ => none
  /-- The caller-saved register, by index, that holds the `i`-th system-call argument, if any. -/
  argReg : Nat → Option Nat := fun _ => none
  /-- Whether a value a call passes to a parameter in caller-saved location `l` of the callee's
  entry tries location `l` first. -/
  callHint : Bool := true
  /-- The parameters fixed to argument locations in a function whose calls pass `w` words, as
  pairs `(y, i)` of a slot and an argument number: when slot `y` is live at the function's entry,
  its web gets location `k + i` if that location is allowed for it, so a convention that passes
  argument `i` in caller-saved register `i` needs no move at entry. The pairs depend on `w`
  because the argument that follows the word parameters depends on how many there are. -/
  pins : Nat → List (Nat × Nat) := fun _ => []
  /-- The number of argument words of each function, by its number, which selects its `pins`,
  when the functions' signatures give it. With `none` a function takes the words of its first
  call, which in a whole program, where every function is called and every call of a function
  passes its argument words, is the same number. -/
  words : Option (Nat → Nat) := none
  /-- Whether a pinned parameter `(y, i)` that is live after an instruction destroying location
  `k + i` is first copied at its function's entry (`EntryCopy`), so that the parameter can keep
  its argument location at entry and the copy takes another location. The same option sets to
  zero, at each function's entry, each slot that the function reads before writing it and in
  which every call passes zero, so that no function reads a location outside its arguments at
  entry. -/
  entryCopy : Bool := false
  /-- The argument locations of the standard calling convention, as the indices `i` of the
  caller-saved locations `k + i` that hold argument words 0, 1, … in order, or `none` for no
  limit; `Live.abiCheck` refuses an allocated program in which a function reads any other
  location at entry. -/
  argWords : Option (List Nat) := none

/-- The locations instruction `ins` destroys for a value live across it, which is the clobber set
the selectors declare and `Live.clobOk` checks. -/
def Classes.across (cl : Classes) (ins : Instr) (x : Nat) : Bool :=
  decide (cl.k ≤ x) && decide (x < cl.k + cl.c) && (cl.kill ins).1.contains (x - cl.k)

/-- The code of a function after dead definitions are removed. This is data the allocator computes
with, not evidence. -/
structure Pruned where
  /-- the instructions, where a removed definition is a move of slot 0 to itself -/
  code : Array Instr
  /-- the uses, definitions and successors of each instruction -/
  infos : Array (List Nat × List Nat × List Nat)
  /-- the slots live before each position -/
  live : Array (List Nat)

/-- Remove the definitions of slots that are never read, by turning each into a move of slot 0 to
itself, until none is left. -/
def pruneDead (rl : Nat → Nat) (fn : Lin.Fn) (entryLive : Nat → List Nat) : Pruned := Id.run do
  let n := fn.code.length
  -- Dead definitions become moves of slot 0 to itself, until none is left.
  let nop : Instr := .mov 0 (.slot 0)
  let mut code := fn.code.toArray
  let mut infos := (Array.range n).map fun pc => info rl fn entryLive pc code[pc]!
  let mut live := liveness infos
  for _ in [0:n + 1] do
    let mut changed := false
    for pc in [0:n] do
      let dead : Bool := match code[pc]! with
        | .mov x a => a != .slot x && !(live.getD (pc + 1) []).contains x
        | .bin _ x _ _ => !(live.getD (pc + 1) []).contains x
        | _ => false
      if dead then
        code := code.set! pc nop
        infos := infos.set! pc (info rl fn entryLive pc nop)
        changed := true
    if !changed then break
    live := liveness infos
  return ⟨code, infos, live⟩

/-- The webs of a function, which are the groups of live ranges and definitions that must share a
location. This is data the allocator computes with, not evidence. -/
structure Webs where
  /-- for each position, the live slots with the number of their node -/
  nodeOf : Array (List (Nat × Nat))
  /-- for each position, the defined slots with the number of their node -/
  defOf : Array (List (Nat × Nat))
  /-- the number of nodes -/
  count : Nat
  /-- the representative node of each node's web -/
  roots : Array Nat

/-- The node of slot `y` live at position `pc`. -/
def Webs.node (wb : Webs) (pc y : Nat) : Option Nat := lookup (wb.nodeOf.getD pc []) y

/-- The node of the definition of slot `x` at position `pc`. -/
def Webs.dnode (wb : Webs) (pc x : Nat) : Option Nat := lookup (wb.defOf.getD pc []) x

/-- The representative of the web of node `x`. -/
def Webs.root (wb : Webs) (x : Nat) : Nat := wb.roots.getD x x

/-- The representative nodes, in increasing order. -/
def Webs.rootList (wb : Webs) : List Nat := (List.range wb.count).filter fun x => wb.root x == x

/-- The webs of the function `fn`, whose pruned code is `pr` and whose `ret` instructions are at
`retPcs`: nodes are numbered, and the nodes along each control-flow edge and of the words every
`ret` reads are joined. -/
def Webs.build (fn : Lin.Fn) (pr : Pruned) (retPcs : List Nat) : Webs := Id.run do
  let n := pr.code.size
  let infos := pr.infos
  let live := pr.live
  -- Number the nodes, live points first and then definitions.
  let mut nodeOf : Array (List (Nat × Nat)) := Array.replicate n []
  let mut defOf : Array (List (Nat × Nat)) := Array.replicate n []
  let mut cnt := 0
  for pc in [0:n] do
    let mut l := []
    for y in live[pc]! do
      l := (y, cnt) :: l
      cnt := cnt + 1
    nodeOf := nodeOf.set! pc l
    let mut dl := []
    for x in (infos[pc]!).2.1 do
      dl := (x, cnt) :: dl
      cnt := cnt + 1
    defOf := defOf.set! pc dl
  let node := fun (pc y : Nat) => lookup (nodeOf.getD pc []) y
  let dnode := fun (pc x : Nat) => lookup (defOf.getD pc []) x
  let mut par : Array Nat := Array.range cnt
  -- Join nodes along control flow.
  for pc in [0:n] do
    let (_, ds, ss) := infos[pc]!
    for s in ss do
      for y in live.getD s [] do
        match node s y, (if ds.contains y then dnode pc y else node pc y) with
        | some a, some b => par := link par a b
        | _, _ => pure ()
  -- Every `ret` reads its words from the same locations.
  match retPcs with
  | r :: rs =>
    for r' in rs do
      for o in fn.ret do
        for y in opSlots o do
          match node r y, node r' y with
          | some a, some b => par := link par a b
          | _, _ => pure ()
  | [] => pure ()
  let mut roots : Array Nat := Array.range cnt
  for x in [0:cnt] do
    let r := find par x
    par := compress par x r
    roots := roots.set! x r
  return ⟨nodeOf, defOf, cnt, roots⟩

/-- For each position, the value numbers of the slots a move there asks about, where two slots
hold the same value when their numbers are equal. -/
def valueNumbers (pr : Pruned) (F : Nat) : Array (List (Nat × Nat)) := Id.run do
  let n := pr.code.size
  let code := pr.code
  let infos := pr.infos
  let live := pr.live
  -- Slots that hold the same value: within straight-line code, a move `x := y` gives `x` the
  -- value of `y`, and any other definition a new value. The values are forgotten at every jump
  -- target and after every call, so equal values are known only from moves earlier in a block.
  let mut isTarget : Array Bool := Array.replicate (n + 1) false
  for pc in [0:n] do
    match code[pc]! with
    | .jmp l | .jz _ l | .jcmp _ l => isTarget := isTarget.set! l true
    | _ => pure ()
  -- The values are numbered as they are made. A reset gives slot `x` the value `base + x`, read
  -- for every slot not written since, so a reset takes constant time; the values of the slots a
  -- move's coalescing asks about are kept at the move.
  let mut stamp : Array Nat := Array.replicate F 0
  let mut stored : Array Nat := Array.replicate F 0
  let mut epoch := 1
  let mut base := 0
  let mut fresh := F
  let mut valsAt : Array (List (Nat × Nat)) := Array.replicate n []
  for pc in [0:n] do
    if isTarget[pc]! then
      epoch := epoch + 1
      base := fresh
      fresh := fresh + F
    let val := fun (st sto : Array Nat) (ep b x : Nat) => if st[x]! == ep then sto[x]! else b + x
    match code[pc]! with
    | .mov _ (.slot a) =>
      let ys := a :: (infos[pc]!).2.2.flatMap fun s => live.getD s []
      valsAt := valsAt.set! pc (ys.filterMap fun y =>
        if y < F then some (y, val stamp stored epoch base y) else none)
    | _ => pure ()
    match code[pc]! with
    | .mov x (.slot y) =>
      let v := if y < F then val stamp stored epoch base y else fresh
      if x < F then
        stamp := stamp.set! x epoch
        stored := stored.set! x v
      fresh := fresh + 1
    | .call .. =>
      epoch := epoch + 1
      base := fresh
      fresh := fresh + F
    | _ =>
      for x in (infos[pc]!).2.1 do
        if x < F then
          stamp := stamp.set! x epoch
          stored := stored.set! x fresh
        fresh := fresh + 1
  return valsAt

/-- The interference graph and the per-web facts the colouring reads. This is data the allocator
computes with, not evidence. -/
structure Interference where
  /-- the neighbours of each web, possibly with repeats -/
  adj : Array (List Nat)
  /-- the use and definition count of each web, weighted by loop depth -/
  weight : Array Nat
  /-- whether a web may not take a register -/
  noReg : Array Bool
  /-- the webs each web would like to share a location with -/
  pref : Array (List Nat)
  /-- the registers each web's value is next used or defined in, by location -/
  hint : Array (List Nat)
  /-- the caller-saved registers each web may not take -/
  forbid : Array (List Nat)
  /-- whether each web is live across a destroying instruction -/
  crosses : Array Bool

/-- The interference graph of `fn`, with `valsAt` the value numbers of `valueNumbers`. -/
def Interference.build (cl : Classes) (fn : Lin.Fn) (entryMaps : Nat → LocMap) (pr : Pruned)
    (wb : Webs) (valsAt : Array (List (Nat × Nat))) : Interference := Id.run do
  let k := cl.k
  let n := pr.code.size
  let code := pr.code
  let infos := pr.infos
  let live := pr.live
  let cnt := wb.count
  let nodeOf := wb.nodeOf
  let node := wb.node
  let dnode := wb.dnode
  let root := wb.root
  let F := fn.frame
  -- Interference and weights. A web's list of neighbours may name a neighbour more than once.
  let mut adj : Array (List Nat) := Array.replicate cnt []
  let mut weight : Array Nat := Array.replicate cnt 0
  let mut noReg : Array Bool := Array.replicate cnt false
  let mut pref : Array (List Nat) := Array.replicate cnt []
  -- The registers a web's value is next used or defined in, by location.
  let mut hint : Array (List Nat) := Array.replicate cnt []
  let hintOf := fun (q : Option Nat) => match q with
    | some i => if i < cl.c then [k + i] else []
    | none => []
  -- The caller-saved registers a web may not take, and whether it is live across a destroying
  -- instruction.
  let mut forbid : Array (List Nat) := Array.replicate cnt []
  let mut crosses : Array Bool := Array.replicate cnt false
  let depth := loopDepth code
  -- Whether slot `z` holds the value of operand slot `y` before position `pc`, asked only at a move
  -- of `y` and for slots live after it.
  let same := fun (pc y z : Nat) =>
    let vs := valsAt.getD pc []
    y == z || (cl.copies && F > max y z && (vs.lookup y).isSome && vs.lookup y == vs.lookup z)
  for pc in [0:n] do
    let w := depthWeight depth[pc]!
    let (us, ds, ss) := infos[pc]!
    let here := (nodeOf.getD pc []).map fun p => root p.2
    let (cross, inn) := cl.kill code[pc]!
    for a in here do
      if !inn.isEmpty then forbid := forbid.set! a (inn ++ forbid[a]!)
      if pc == 0 || !cl.copies then
        for b in here do
          if a != b then adj := adj.modify a (b :: ·)
    if !cross.isEmpty then
      for s in ss do
        for y in live.getD s [] do
          if !ds.contains y then
            if let some b := node s y then
              forbid := forbid.set! (root b) (cross ++ forbid[root b]!)
              crosses := crosses.set! (root b) true
    for y in us do
      if let some a := node pc y then weight := weight.set! (root a) (weight[root a]! + w)
    let uses : List (Nat × Option Nat) := match code[pc]! with
      | .ret => fn.ret.zipIdx.filterMap fun (o, i) => match o with
        | .slot y => some (y, cl.resReg i)
        | _ => none
      | .ext _ _ _ args _ => (args.zipIdx.map fun (a, i) => match a with
        | .word (.slot y) => [(y, cl.argReg i)]
        | .mem _ (.slot y) => [(y, cl.argReg (i + 1))]
        | .outMem _ (.slot y) => [(y, cl.argReg (i + 1))]
        | _ => []).flatten
      | .call g args _ => if !cl.callHint then [] else
        (entryMaps g).filterMap fun (y, l) => match args.getD y (.imm 0) with
          | .slot s => if k ≤ l then some (s, some (l - k)) else none
          | _ => none
      | _ => []
    for (y, q) in uses do
      if let some a := node pc y then
        hint := hint.set! (root a) (hint[root a]! ++ hintOf q)
    let coal : Option (Nat × Nat) := match code[pc]! with
      | .mov x (.slot a) => some (x, a)
      | _ => none
    for x in ds do
      if let some dn := dnode pc x then
        let r := root dn
        if let .call _ _ d := code[pc]! then
          if d ≤ x then hint := hint.set! r (hint[r]! ++ hintOf (cl.resReg (x - d)))
        weight := weight.set! r (weight[r]! + w)
        if isReadOut code[pc]! then noReg := noReg.set! r true
        for s in ss do
          for y in live.getD s [] do
            let copy := match coal with
              | some (_, a) => same pc a y
              | none => false
            if !ds.contains y && !copy then
              if let some b := node s y then
                let rb := root b
                if rb != r then
                  adj := adj.modify r (rb :: ·)
                  adj := adj.modify rb (r :: ·)
        if let some (_, a) := coal then
          if let some b := node pc a then
            pref := pref.set! r (root b :: pref[r]!)
            pref := pref.set! (root b) (r :: pref[root b]!)
  return ⟨adj, weight, noReg, pref, hint, forbid, crosses⟩

/-- The results of each call that returns two or more words, as the webs of consecutive locations. -/
def callGroups (rl : Nat → Nat) (code : Array Instr) (wb : Webs) : List (List Nat) := Id.run do
  let n := code.size
  let dnode := wb.dnode
  let root := wb.root
  -- The results of each call form a group of consecutive locations.
  let mut groups : List (List Nat) := []
  for pc in [0:n] do
    match code[pc]! with
    | .call g _ d =>
      let m := rl g
      if m ≥ 2 then
        groups := ((List.range m).filterMap fun j => (dnode pc (d + j)).map root) :: groups
    | _ => pure ()
  return groups

/-- Colour the webs with the registers of `cl` and then with frame slots, or `none` when a call's
results cannot be given consecutive locations. -/
def colourWebs (cl : Classes) (noC : Bool) (fn : Lin.Fn) (w : Nat) (wb : Webs) (ig : Interference)
    (groups : List (List Nat)) : Option (Array (Option Nat)) := Id.run do
  let k := cl.k
  let K := cl.k + cl.c
  let cnt := wb.count
  let nodeOf := wb.nodeOf
  let root := wb.root
  let adj := ig.adj
  let weight := ig.weight
  let noReg := ig.noReg
  let pref := ig.pref
  let hint := ig.hint
  let forbid := ig.forbid
  let crosses := ig.crosses
  -- Colouring.
  let allowed (r c : Nat) : Bool :=
    if c < k then !noReg[r]!
    else if c < K then !noC && !noReg[r]! && !(forbid[r]!).contains (c - k)
    else true
  let rootList := wb.rootList
  let order := sortBy (fun a b => weight[a]! ≥ weight[b]!) rootList.length rootList
  let mut col : Array (Option Nat) := Array.replicate cnt none
  let mut ok := true
  -- Parameters live at entry take their argument locations, unless their web is a call's result.
  let inGroup := groups.flatten
  for (y, nd) in nodeOf.getD 0 [] do
    let r := root nd
    match (cl.pins w).lookup y with
    | some i =>
      if i < cl.c && allowed r (k + i) && !inGroup.contains r then
        col := col.set! r (some (k + i))
    | none => pure ()
  let forbidden (col : Array (Option Nat)) (r : Nat) : List Nat :=
    (adj[r]!).foldl (fun acc b => match col[b]! with | some c => uni [c] acc | none => acc) []
  for grp in groups do
    if grp.any fun r => (col[r]!).isSome then ok := false
    else
      let fits := fun (c : Nat) => (grp.zipIdx).all fun (r, j) =>
        !(forbidden col r).contains (c + j) && allowed r (c + j)
      -- The start that puts some result in its result register, if it fits.
      let starts := (grp.zipIdx).flatMap fun (r, j) => (hint[r]!).filterMap fun h =>
        if j ≤ h then some (h - j) else none
      let mut c := 0
      let mut found := false
      if let some h := starts.find? fits then
        c := h
        found := true
      for _ in [0:fn.frame + 1] do
        if !found then
          if fits c then found := true else c := c + 1
      if found then
        for (r, j) in grp.zipIdx do col := col.set! r (some (c + j))
      else ok := false
  for r in order do
    if (col[r]!).isNone then
      let fb := forbidden col r
      let prefs := (pref[r]!).filterMap fun b => col[root b]!
      let regs := if cl.callerFirst.getD !crosses[r]! then (List.range cl.c).map (k + ·) ++ List.range k
        else List.range k ++ (List.range cl.c).map (k + ·)
      match (hint[r]! ++ prefs ++ regs).find? fun c => allowed r c && !fb.contains c with
      | some c => col := col.set! r (some c)
      | none =>
        let mut c := K
        for _ in [0:fb.length + 1] do
          if fb.contains c then c := c + 1
        col := col.set! r (some c)
  if !ok then return none
  return some col

/-- Allocate one function with the register classes `cl`, and with no caller-saved register when
`noC`, where function `g` returns `rl g` words and a call of `fn` passes `w` words. The phases are
`pruneDead`, `Webs.build`, `valueNumbers`, `Interference.build`, `callGroups` and `colourWebs`. -/
def allocFn (rl : Nat → Nat) (cl : Classes) (noC : Bool) (fn : Lin.Fn) (entryLive : Nat → List Nat)
    (entryMaps : Nat → LocMap) (w : Nat) : FnRes :=
  let k := cl.k
  let K := cl.k + cl.c
  let pr := pruneDead rl fn entryLive
  let code := pr.code
  let n := code.size
  let fn := { fn with code := code.toList }
  -- The identity allocation, which is always valid, keeps every slot in itself.
  let idMaps := pr.live.map fun l => l.map fun y => (y, y)
  let retPcs := (List.range n).filter fun pc => match code[pc]! with | .ret => true | _ => false
  let identity : FnRes :=
    ⟨rewrite rl fn fn.frame idMaps (fun _ x => x) entryMaps (retPcs.headD 0), idMaps, 0, 0, true⟩
  let wb := Webs.build fn pr retPcs
  let ig := Interference.build cl fn entryMaps pr wb (valueNumbers pr fn.frame)
  match colourWebs cl noC fn w wb ig (callGroups rl code wb) with
  | none => identity
  | some col =>
    let colOf := fun x => (col[wb.root x]!).getD 0
    let maps : Array LocMap := (Array.range n).map fun pc =>
      (wb.nodeOf.getD pc []).reverse.map fun (y, nd) => (y, colOf nd)
    let defLoc := fun pc x => match wb.dnode pc x with | some d => colOf d | none => 0
    -- A move of a slot to itself whose slot is dead becomes a move of location 0 to itself.
    let selfMove := code.any fun i => match i with | .mov x a => a == .slot x | _ => false
    let used := (List.range wb.count).foldl (fun m x => max m (colOf x + 1)) (if selfMove then 1 else 0)
    -- A call writes its results at `d', …` even when they are dead, so the frame covers them.
    let frame := (List.range n).foldl (fun m pc => match code[pc]! with
      | .call g _ d => if rl g = 0 then m else max m (defLoc pc d + rl g)
      | _ => m) used
    if Sel.frameW k cl.c frame > fn.frame then identity
    else
      let fn' := rewrite rl fn frame maps defLoc entryMaps (retPcs.headD 0)
      let rs := wb.rootList.map colOf
      ⟨fn', maps, (rs.filter (· < K)).length, (rs.filter (· ≥ K)).length, false⟩

/-- The number of words the first call of each function in `fs` passes, by function number,
where a function that no function of `fs` calls, or that has no entry, has 0. The words of a
function's first call fix the slots of its word parameters. -/
def callWords (fs : List Lin.Fn) : Array Nat :=
  fs.foldl (fun t fn => fn.code.foldl (fun t i => match i with
    | .call g args _ =>
      let t := if g < t.size then t else t ++ Array.replicate (g + 1 - t.size) 0
      if t[g]! = 0 then t.set! g args.length else t
    | _ => t) t) #[]

/-- The number of argument words of function `i` under the classes `cl`, where `cw` is
`callWords` of the program: the one that `cl.words` gives, and otherwise the words of the
function's first call. -/
def Classes.wordsAt (cl : Classes) (cw : Array Nat) (i : Nat) : Nat :=
  match cl.words with
  | some f => f i
  | none => cw.getD i 0

/-- Allocate a program with the register classes `cl` in every function. The result is the target
program, the maps for the checker and the statistics of each function. -/
def allocate (cl : Classes) (P : Prog) : Prog × Array (Array LocMap) × List FnRes := Id.run do
  let rl := Lin.natAt P.retLens
  let cw := callWords P.funs
  let mut res : Array FnRes := #[]
  for fn in P.funs do
    let entryLive := fun g => ((res[g]?).map fun r => (r.maps.getD 0 []).map (·.1)).getD []
    let entryMaps := fun g => ((res[g]?).map fun r => r.maps.getD 0 []).getD []
    -- The hints put values in caller-saved registers, which can lengthen a frame that would
    -- otherwise hold only preserved locations by the save words of all of them: keep the
    -- allocation without hints when its frame is shorter.
    let w := cl.wordsAt cw res.size
    let rh := allocFn rl cl false fn entryLive entryMaps w
    let rn := allocFn rl { cl with resReg := fun _ => none, argReg := fun _ => none, callHint := false } false fn
      entryLive entryMaps w
    let r := if cl.c != 0 && Sel.frameW cl.k cl.c rn.fn.frame < Sel.frameW cl.k cl.c rh.fn.frame
      then rn else rh
    -- A function that keeps its slots would have some of them in caller-saved registers, which
    -- the selector refuses when they are live across a call: try it without those first.
    res := res.push (if r.fallback && cl.c != 0 then allocFn rl cl true fn entryLive entryMaps w else r)
  let P' : Prog := { P with funs := res.toList.map (·.fn) }
  return (P', res.map (·.maps), res.toList)

end Millipede.RegAlloc.Alloc

namespace Millipede.RegAlloc.Live

open Lin (Prog)

/-- The untrusted live sets of a program, from the allocator's liveness of each function in index
order, since a call uses the argument positions live at its callee's entry. -/
def compute (P : Prog) : Array (Array (List Nat)) := Id.run do
  let rl := Lin.natAt P.retLens
  let mut res : Array (Array (List Nat)) := #[]
  for fn in P.funs do
    let entry := fun g => (res.getD g #[]).getD 0 []
    let code := fn.code.toArray
    let infos := (Array.range code.size).map fun pc => Alloc.info rl fn entry pc code[pc]!
    res := res.push (Alloc.liveness infos)
  return res

end Millipede.RegAlloc.Live

namespace Millipede.RegAlloc.Alloc

open Lin (Instr Prog)

/-- The parameters copied at the entry of function `fn` under `cl`, whose calls pass `w` words and
whose live sets are `live`: a pinned slot `(y, i)` when it is live at the entry and after an
instruction that destroys location `cl.k + i`. -/
def copiesFn (cl : Classes) (w : Nat) (live : Array (List Nat)) (fn : Lin.Fn) : List Nat :=
  let code := fn.code.toArray
  ((cl.pins w).filter fun (y, i) => (live.getD 0 []).contains y &&
    (List.range code.size).any fun pc =>
      (cl.kill code[pc]!).1.contains i && (live.getD (pc + 1) []).contains y).map (·.1)

/-- The parameters copied at the entry of each function of `P` other than `main` under `cl`, each a
pinned slot `(y, i)` live at the entry. A parameter is copied when it is live after an instruction
that destroys location `cl.k + i`. When some position inside a loop has `e` more live slots than
there are register locations, the `e` other parameters live at such a position with the least weight
of uses, by loop depth, are copied too, so that the allocator may keep these seldom used parameters
in frame slots, which a parameter fixed to its argument location for its whole life cannot be. -/
def entryCopiesArr (cl : Classes) (P : Prog) : Array (List Nat) :=
  let lv := Live.compute P
  let ws := callWords P.funs
  let rl := Lin.natAt P.retLens
  let ys := (P.funs.zipIdx.map fun (fn, i) =>
    if i = P.main then [] else
    let code := fn.code.toArray
    let live := lv.getD i #[]
    let w := cl.wordsAt ws i
    let pins := (cl.pins w).filter fun (y, _) => (live.getD 0 []).contains y
    let killed := copiesFn cl w live fn
    let depth := loopDepth code
    let inLoop := (List.range code.size).filterMap fun pc =>
      if 0 < depth.getD pc 0 then some (live.getD pc []) else none
    let excess := inLoop.foldl (fun m l => max m (l.length - (cl.k + cl.c))) 0
    if excess = 0 then killed else
    let entry := fun g => (lv.getD g #[]).getD 0 []
    let weightOf := fun (y : Nat) => (List.range code.size).foldl (fun s pc =>
      let us := (info rl fn entry pc code[pc]!).1
      s + depthWeight (depth.getD pc 0) * us.count y) 0
    let crowded := inLoop.filter fun l => cl.k + cl.c < l.length
    let rest := (pins.map (·.1)).filter fun y =>
      !killed.contains y && crowded.any fun l => l.contains y
    let light := (sortBy (fun a b => weightOf a ≤ weightOf b) rest.length rest).take excess
    killed ++ light).toArray
  ys

/-- `entryCopies cl P i` is the list of slots function `i` copies at entry, from
`entryCopiesArr`. -/
def entryCopies (cl : Classes) (P : Prog) (i : Nat) : List Nat := (entryCopiesArr cl P).getD i []

/-- The slots in which some call of each function passes a word other than the immediate `0`, by
the function's number. -/
def passedSlots (P : Prog) : Array (List Nat) :=
  P.funs.foldl (fun acc fn => fn.code.foldl (fun acc ins => match ins with
    | .call g args _ => acc.modify g fun l =>
        (((args.zipIdx.filter fun (a, _) => a != .imm 0).map (·.2)).filter (!l.contains ·)) ++ l
    | _ => acc) acc) (Array.replicate P.funs.length [])

/-- The slots live at each function's entry in which no call passes a word other than zero, by
the function's number, which the function reads before writing them. The pass checks again that
every call passes zero in them (`EntryCopy.zerosOk`). -/
def entryZeros (P : Prog) : List (List Nat) :=
  let ps := passedSlots P
  (Live.compute P).toList.zipIdx.map fun (l, i) =>
    (l.getD 0 []).filter fun y => !(ps.getD i []).contains y

/-- The program the allocator starts from: `P` with the entry copies of `cl` and the zeros of
`entryZeros` when `cl.entryCopy`, and `P` itself otherwise. -/
def prepare (cl : Classes) (P : Prog) : Prog :=
  if cl.entryCopy then
    let ys := entryCopiesArr cl P
    EntryCopy.insert (fun i => ys.getD i []) (entryZeros P) P
  else P

/-- The names of the functions of `P` whose allocation in `P'` the checker or the frame check at
`k` preserved and `c` caller-saved register locations refuses, which name the refusal. -/
def refused (k c : Nat) (P P' : Prog) (maps : Array (Array LocMap)) : List String :=
  ((P.funs.zip P'.funs).zipIdx.filter fun ((fn, fn'), i) =>
    !(fnOk (retLen P) maps i fn fn' && decide (Sel.frameW k c fn'.frame ≤ fn.frame))).map
    (·.1.1.name)

/-- The refusal of an allocation of `P` as `P'`, which names the functions refused. -/
def refusal (k c : Nat) (P P' : Prog) (maps : Array (Array LocMap)) : String :=
  match refused k c P P' maps with
  | [] => "compile: the register allocation checker refuses the allocation of the program"
  | fs => s!"compile: the register allocation checker refuses the allocation of {", ".intercalate fs}"

/-- The checked allocation of `P`, or a refusal naming the functions when the checker or the frame
check at `cl`'s register locations refuses the allocator's proposal. -/
def checked (cl : Classes) (P : Prog) : Except String Prog :=
  let (P', maps, _) := allocate cl P
  if check P P' maps && frameOk cl.k cl.c P P' then .ok P' else .error (refusal cl.k cl.c P P' maps)

/-- The allocation pass: the checked allocation of the prepared program. With entry copies, each
copy `y := y + 0` then becomes a move of the parameter's argument location into the copy's
location (`idOps`), which selects to one move or, when the two locations are one, to no code. -/
def alloc (cl : Classes) (P : Prog) : Except String Prog :=
  (checked cl (prepare cl P)).map fun Q => if cl.entryCopy then idOps Q else Q

end Millipede.RegAlloc.Alloc
