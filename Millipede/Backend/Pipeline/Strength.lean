module

public import Millipede.Backend.Pipeline.StrengthSound

/-!
# Strength reduction of a loop's addresses

A loop over an array computes the address of each element as `u := i * size; t := base + u` on
every iteration, or `t := base + i` for bytes. When `i` changes in the loop only by steps
`i := i + c` and `base` does not change in it, `reduceLoops` computes `t` once before the loop,
steps it by `c * size` before each step of `i`, and replaces the multiply and add in the loop by
`tick 0`, which selects to nothing. A run then does at most two more instructions before each
entry to the loop and, for each address, one add for each step of `i` instead of the multiply and
the add, so it is never longer by more than a constant for each entry to a loop.

The pass is not trusted: `Strength.check` validates what it makes, and a function whose result the
checker refuses keeps its code.
-/

namespace Millipede.Backend.Strength

open Millipede.Lin

/-- The reduction of one address in a loop. This is data. -/
public structure Reduction where
  /-- the index of the loop's label -/
  head : Nat
  /-- the index of the multiply, when the size is not one -/
  mulAt : Option Nat
  /-- the index of the add -/
  addAt : Nat
  /-- the slot of the address -/
  dst : Nat
  /-- the slot of the base -/
  base : Nat
  /-- the slot of the index -/
  idx : Nat
  /-- the size of an element -/
  scale : Nat

/-- What the pass knows of a function's code: its instructions, where each label first is, the
jumps, and where each slot is written and read. This is data. -/
public structure CodeInfo where
  /-- the instructions -/
  code : Array (Instr Nat)
  /-- the index of each label, by number -/
  labelAt : Array (Option Nat)
  /-- each jump's index and the index of its label -/
  jumps : Array (Nat × Nat)
  /-- the indices that write each slot, by slot -/
  writes : Array (List Nat)
  /-- the indices that read each slot, by slot -/
  reads : Array (List Nat)

/-- The label an instruction may jump to. -/
@[expose]
public def jumpTarget : Instr Nat → Option Nat
  | .jmp l | .jnz _ l | .jcmp _ _ _ l => some l
  | _ => none

/-- Add an index to the entry of a slot. -/
@[expose]
public def addAt (table : Array (List Nat)) (slot index : Nat) : Array (List Nat) :=
  let table :=
    if slot < table.size then table else table ++ Array.replicate (slot + 1 - table.size) []
  table.modify slot (index :: ·)

/-- What the pass knows of a code. -/
@[expose]
public def codeInfo (code : Array (Instr Nat)) : CodeInfo :=
  Id.run do
    let mut labelAt : Array (Option Nat) := #[]
    let mut writes : Array (List Nat) := #[]
    let mut reads : Array (List Nat) := #[]
    for h : j in [0:code.size] do
      let instr := code[j]
      if let .label l := instr then
        if labelAt.size ≤ l then
          labelAt := labelAt ++ Array.replicate (l + 1 - labelAt.size) none
        if labelAt[l]!.isNone then
          labelAt := labelAt.set! l (some j)
      for slot in defsOf instr do
        writes := addAt writes slot j
      for slot in usesOf instr do
        reads := addAt reads slot j
    let mut jumps : Array (Nat × Nat) := #[]
    for h : j in [0:code.size] do
      if let some l := jumpTarget code[j] then
        if let some (some target) := labelAt[l]? then
          jumps := jumps.push (j, target)
    return { code, labelAt, jumps, writes, reads }

/-- The indices that write or read a slot. -/
@[expose]
public def entriesOf (table : Array (List Nat)) (slot : Nat) : List Nat :=
  table[slot]?.getD []

/-- Whether the instruction at an index steps a slot by a constant, and by how much. -/
@[expose]
public def stepOfAt (info : CodeInfo) (slot j : Nat) : Option Nat :=
  match info.code[j]? with
  | some (.bin dst .add (.loc lhs) (.imm amount)) =>
    if dst = slot ∧ lhs = slot then some amount else none
  | _ => none

/-- A loop from the label at `head` to the jump back at `back`, whose only entry is falling into
its label, and which calls nothing. -/
@[expose]
public def isLoop (info : CodeInfo) (head back : Nat) : Bool :=
  let inside (j : Nat) : Bool := head ≤ j && j ≤ back
  0 < head &&
    (match info.code[head - 1]? with
    | some (.jmp _) | some (.ret _) => false
    | _ => true) &&
    info.jumps.all (fun (j, target) => !inside target || inside j) &&
    (List.range (back + 1 - head)).all fun k =>
      match info.code[head + k]? with
      | some (.call _ _ _ _) => false
      | _ => true

/-- Whether a slot is a basic induction slot of the loop: written in it only by steps. -/
@[expose]
public def isInduction (info : CodeInfo) (head back slot : Nat) : Bool :=
  let inLoop : List Nat := (entriesOf info.writes slot).filter fun j => head ≤ j && j ≤ back
  !inLoop.isEmpty && inLoop.all fun j => (stepOfAt info slot j).isSome

/-- Whether a slot is not written in the loop. -/
@[expose]
public def isInvariant (info : CodeInfo) (head back slot : Nat) : Bool :=
  (entriesOf info.writes slot).all fun j => j < head || back < j

/-- Whether the address slot `dst`, written only at `addAt`, is read only after it in the loop
with no label between. -/
@[expose]
public def readsAfter (info : CodeInfo) (back dst addAt : Nat) : Bool :=
  entriesOf info.writes dst == [addAt] &&
    (entriesOf info.reads dst).all fun j =>
      addAt < j && j ≤ back &&
        (List.range (j - addAt)).all fun k =>
          match info.code[addAt + k]? with
          | some (.label _) => false
          | _ => true

/-- The reduction of the address computed at index `p` of a loop, if it has one of the two forms
and its slots qualify. -/
@[expose]
public def reductionAt (info : CodeInfo) (head back p : Nat) : Option Reduction :=
  let qualifies (dst base idx addAt : Nat) : Bool :=
    dst != base && dst != idx && isInduction info head back idx &&
      isInvariant info head back base &&
      readsAfter info back dst addAt
  match info.code[p]?, info.code[p + 1]? with
  | some (.bin u .mul (.loc idx) (.imm scale)), some (.bin dst .add (.loc base) (.loc u')) =>
    if
        u' = u && u != idx && u != base && u != dst && 0 < scale &&
          entriesOf info.writes u == [p] &&
          entriesOf info.reads u == [p + 1] &&
          qualifies dst base idx (p + 1) then
      some { head, mulAt := some p, addAt := p + 1, dst, base, idx, scale }
    else none
  | some (.bin dst .add (.loc base) (.loc idx)), _ =>
    if qualifies dst base idx p then
      some { head, mulAt := none, addAt := p, dst, base, idx, scale := 1 }
    else none
  | _, _ => none

/-- The reductions of every loop of a code, each address once. -/
@[expose]
public def reductions (info : CodeInfo) : List Reduction :=
  Id.run do
    let mut found : Array Reduction := #[]
    let mut claimed : List Nat := []
    for h : e in [0:info.code.size] do
      if let .jmp l := info.code[e] then
        if let some (some head) := info.labelAt[l]? then
          if head < e && isLoop info head e then
            for p in [head:e] do
              if let some red := reductionAt info head e p then
                if !claimed.contains red.addAt && red.mulAt.all (!claimed.contains ·) then
                  found := found.push red
                  claimed := red.addAt :: red.mulAt.toList ++ claimed
    return found.toList

/-- The instructions that compute a reduced address before its loop. -/
@[expose]
public def initOf (red : Reduction) : List (Instr Nat) :=
  match red.mulAt with
  | some _ =>
    [.bin red.dst .mul (.loc red.idx) (.imm red.scale),
      .bin red.dst .add (.loc red.base) (.loc red.dst)]
  | none => [.bin red.dst .add (.loc red.base) (.loc red.idx)]

/-- The code with every reduction made: the addresses computed before their loops and stepped
before each step of their index, and the multiplies and adds in the loops dropped. -/
@[expose]
public def reduceCode (code : List (Instr Nat)) : List (Instr Nat) :=
  let info : CodeInfo := codeInfo code.toArray
  let reds : List Reduction := reductions info
  if reds.isEmpty then code
  else
    let dropped : List Nat := reds.flatMap fun red => red.addAt :: red.mulAt.toList
    -- the loop of each reduction, from its label to its jump back
    let loopOf (red : Reduction) (j : Nat) : Bool :=
      red.head ≤ j && (info.jumps.any fun (back, target) => target = red.head && j ≤ back)
    (code.zipIdx.flatMap fun (instr, j) =>
      let inits : List (Instr Nat) := (reds.filter (·.head = j)).flatMap initOf
      let steps : List (Instr Nat) :=
        reds.filterMap fun red =>
          if loopOf red j then
            (stepOfAt info red.idx j).map fun amount =>
              .bin red.dst .add (.loc red.dst) (.imm (amount * red.scale))
          else none
      inits ++ steps ++ [if dropped.contains j then .tick 0 else instr])

/-- Strength reduction as an optimiser pass, validated by `check` with `check_sound`. It inserts
instructions before loops, so it may make code longer. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width where
  name := "strength"
  run := fun fn => reduceCode fn.code
  trust := .validated check fun fn code ok => check_sound fn code ok
  grows := true

end Millipede.Backend.Strength
