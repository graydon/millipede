module

public import Millipede.Backend.Pipeline.Pad
public import Millipede.Compile.LinTicks

/-!
# The checker of strength reduction

Strength reduction inserts instructions that keep a slot equal to `base + index * size` as the
index steps through a loop, and drops the multiply and add that computed it in the loop. `check`
validates its output against its input without trusting the pass. It first lines the new code up
with the old by `unpad`, which puts a `tick 0` in the old code where the pass inserted an
instruction, so that the padded old code runs as the old code does (`padded_keeps`). It then
compares the padded code with the new code index by index under a dataflow analysis.

The analysis holds, before each index, an `Abs`: the slots whose words may differ between the two
runs, and `Fact`s of the form `dst = base + (idx + add) * scale` that hold of the old run and of the
new run. At each index the new instruction is the old one, which must read no slot that differs;
or an inserted instruction where the old code has `tick 0`, whose destination then differs; or a
`tick 0` where the old code has a `mov`, `bin` or `frameAddr`, whose destination then differs
unless a fact of the new run gives it the word the old run computes. `analyse` finds the states by
iterating to a fixpoint, and `verify` checks that they hold at every index and along every jump,
so only `verify` is trusted.

`check_sound` says that whatever `check` accepts returns what the function returns. It joins
`padded_keeps` with `lockstep_keeps`, whose step is `post_sound`, and the facts are kept by
`transfer_holds`.
-/

namespace Millipede.Backend.Strength

open Millipede.Lin
open Millipede.Flat (BinOp)

/-! ## Facts about slots -/

/-- A fact about the words of slots: `dst` holds `base + (idx + add) * scale`, where no base is
zero. This is data. -/
public structure Fact where
  /-- the slot the fact is about -/
  dst : Nat
  /-- the slot of the base, if any -/
  base : Option Nat
  /-- the slot of the index -/
  idx : Nat
  /-- the factor of the index -/
  scale : Nat
  /-- the amount the index is ahead of the slot's word -/
  add : Nat
  deriving DecidableEq, Repr

/-- The slots a fact's right side reads. -/
@[expose]
public def Fact.reads (fact : Fact) : List Nat :=
  fact.idx :: fact.base.toList

/-- Whether a fact names a slot. -/
@[expose]
public def Fact.mentions (fact : Fact) (x : Nat) : Bool :=
  fact.dst == x || fact.reads.contains x

/-- A step `slot := slot + amount` of a slot by a constant. This is data. -/
public structure SlotStep where
  /-- the slot -/
  slot : Nat
  /-- the constant -/
  amount : Nat

/-- The step an instruction makes, if it adds a constant to a slot in place. -/
@[expose]
public def slotStep : Instr Nat → Option SlotStep
  | .bin dst .add (.loc lhs) (.imm amount) => if lhs = dst then some ⟨dst, amount⟩ else none
  | _ => none

/-- What a fact becomes after an instruction: moved along by a step of its slot or its index, kept
when the instruction writes nothing it names, and otherwise lost. A call may destroy any slot. -/
@[expose]
public def Fact.after (instr : Instr Nat) (fact : Fact) : Option Fact :=
  match instr with
  | .call _ _ _ _ => none
  | _ =>
    match slotStep instr with
    | some step =>
      if
          fact.dst = step.slot ∧
            step.slot ∉ fact.reads ∧ 0 < fact.scale ∧ step.amount % fact.scale = 0 then
        some { fact with add := fact.add + step.amount / fact.scale }
      else
        if
            fact.idx = step.slot ∧
              fact.dst ≠ step.slot ∧ fact.base ≠ some step.slot ∧ step.amount ≤ fact.add then
          some { fact with add := fact.add - step.amount }
        else if fact.mentions step.slot then none else some fact
    | none => if (defsOf instr).any fact.mentions then none else some fact

/-- The facts that `dst := lhs op rhs` establishes about `dst`, given the facts before it: a product
of a slot and a constant, and a sum of a base and a slot, which a fact about that slot carries. -/
@[expose]
public def genBin (dst : Nat) (op : BinOp) (lhs : Nat) (rhs : Operand Nat) (facts : List Fact) :
    List Fact :=
  match op, rhs with
  | .mul, .imm scale => if lhs ≠ dst then [⟨dst, none, lhs, scale, 0⟩] else []
  | .add, .loc idx =>
    if lhs ≠ dst then
      (if idx ≠ dst then [⟨dst, some lhs, idx, 1, 0⟩] else []) ++
        facts.filterMap fun fact =>
          if fact.dst = idx ∧ fact.base = none ∧ fact.idx ≠ dst then
            some ⟨dst, some lhs, fact.idx, fact.scale, fact.add⟩
          else none
    else []
  | _, _ => []

/-- The facts an instruction establishes about its destination, when `track` holds of it. -/
@[expose]
public def gen (track : Nat → Bool) (facts : List Fact) : Instr Nat → List Fact
  | .bin dst op (.loc lhs) rhs => if track dst then genBin dst op lhs rhs facts else []
  | _ => []

/-- The facts after an instruction, given those before it. -/
@[expose]
public def transfer (track : Nat → Bool) (facts : List Fact) (instr : Instr Nat) : List Fact :=
  facts.filterMap (Fact.after instr) ++ gen track facts instr

/-! ## The state of the analysis -/

/-- What the analysis knows before an instruction: the slots whose words may differ between the
old run and the new, and facts that hold of each run. This is data. -/
public structure Abs where
  /-- the slots whose words may differ -/
  diverged : List Nat
  /-- facts of the old run -/
  old : List Fact
  /-- facts of the new run -/
  new : List Fact
  deriving DecidableEq, Repr

/-- Whether `b` knows less than `a`: more slots may differ and fewer facts hold. -/
@[expose]
public def Abs.le (a b : Abs) : Bool :=
  a.diverged.all (· ∈ b.diverged) && b.old.all (· ∈ a.old) && b.new.all (· ∈ a.new)

/-- What both of `a` and `b` know. -/
@[expose]
public def Abs.join (a b : Abs) : Abs :=
  { diverged := a.diverged ++ b.diverged.filter (· ∉ a.diverged), old := a.old.filter (· ∈ b.old),
    new := a.new.filter (· ∈ b.new) }

/-- The destination of an instruction that only sets it and cannot get stuck. -/
@[expose]
public def pureDst : Instr Nat → Option Nat
  | .mov dst _ => some dst
  | .bin dst _ _ _ => some dst
  | .frameAddr dst _ => some dst
  | _ => none

/-- The state after the old instruction `old` and the new `new` at one index, or `none` when they
are not a pair the checker allows: the same instruction, which reads no slot that may differ; an
inserted instruction against a `tick 0`; or a `tick 0` against a dropped instruction, whose
destination agrees when a fact of the new run gives it the old run's word. -/
@[expose]
public def post (track : Nat → Bool) (abs : Abs) (old new : Instr Nat) : Option Abs :=
  if new = old then
    if (usesOf old).any (· ∈ abs.diverged) then none
    else
      some
        { diverged := abs.diverged.filter (· ∉ defsOf old), old := transfer track abs.old old,
          new := transfer track abs.new old }
  else
    if old = .tick 0 then
      (pureDst new).map fun dst =>
        { abs with
          diverged := dst :: abs.diverged, new := transfer track abs.new new }
    else
      if new = .tick 0 then
        (pureDst old).map fun dst =>
          let old' : List Fact := transfer track abs.old old
          let agrees : Bool :=
            old'.any fun fact =>
              fact.dst = dst && fact ∈ abs.new &&
                fact.reads.all fun x => x ≠ dst && x ∉ abs.diverged
          { abs with
            diverged := if agrees then abs.diverged.filter (· ≠ dst) else dst :: abs.diverged,
            old := old' }
      else none

/-! ## The analysis and its check -/

/-- Join the state `abs` into the state at index `q`, and say whether it changed. -/
@[expose]
public def pushTo (states : Array (Option Abs)) (q : Nat) (abs : Abs) : Array (Option Abs) × Bool :=
  match states[q]? with
  | some (some known) =>
    if abs.le known then (states, false) else (states.set! q (some (known.join abs)), true)
  | some none => (states.set! q (some abs), true)
  | none => (states, false)

/-- One pass of the analysis over the indices, pushing each state to the indices after it. -/
@[expose]
public def analyseRound (track : Nat → Bool) (old : List (Instr Nat))
    (pairs : Array (Instr Nat × Instr Nat)) (states : Array (Option Abs)) :
    Array (Option Abs) × Bool :=
  (List.range pairs.size).foldl (init := (states, false)) fun (states, changed) j =>
    match states[j]?, pairs[j]? with
    | some (some abs), some (instr, instr') =>
      match post track abs instr instr' with
      | some after =>
        (instr.succs old j).foldl (init := (states, changed)) fun (states, changed) q =>
          let (states', moved) := pushTo states q after
          (states', changed || moved)
      | none => (states, changed)
    | _, _ => (states, changed)

/-- Iterate the analysis until nothing changes, at most `fuel` times. -/
@[expose]
public def analyseIter (track : Nat → Bool) (old : List (Instr Nat))
    (pairs : Array (Instr Nat × Instr Nat)) : Nat → Array (Option Abs) → Array (Option Abs)
  | 0, states => states
  | fuel + 1, states =>
    let (states', changed) := analyseRound track old pairs states
    if changed then analyseIter track old pairs fuel states' else states'

/-- The states of the analysis of the old code `old` against the new code `new`. -/
@[expose]
public def analyse (track : Nat → Bool) (old new : List (Instr Nat)) : Array (Option Abs) :=
  let pairs : Array (Instr Nat × Instr Nat) := (old.zip new).toArray
  let start : Array (Option Abs) := (Array.replicate pairs.size none).set! 0 (some ⟨[], [], []⟩)
  analyseIter track old pairs 32 start

/-- Check the states at one index: the pair is allowed, defines the same label, and the state after
it is below the state at every index it may continue at. -/
@[expose]
public def verifyAt (track : Nat → Bool) (old : List (Instr Nat)) (states : Array (Option Abs))
    (j : Nat) (instr instr' : Instr Nat) : Bool :=
  labelOf instr' == labelOf instr &&
    match states[j]? with
    | some (some abs) =>
      match post track abs instr instr' with
      | some after =>
        (instr.succs old j).all fun q =>
          !(q < old.length) ||
            match states[q]? with
            | some (some next) => after.le next
            | _ => false
      | none => false
    | _ => true

/-- Check every index of two codes of the same length. -/
@[expose]
public def verifyFrom (check : Nat → Instr Nat → Instr Nat → Bool) :
    Nat → List (Instr Nat) → List (Instr Nat) → Bool
  | j, instr :: rest, instr' :: rest' => check j instr instr' && verifyFrom check (j + 1) rest rest'
  | _, [], [] => true
  | _, _, _ => false

/-- Check the states of the analysis of `old` against `new`: the entry knows no facts, and every
index is checked. -/
@[expose]
public def verify (track : Nat → Bool) (old new : List (Instr Nat)) (states : Array (Option Abs)) :
    Bool :=
  (old.isEmpty ||
      match states[0]? with
      | some (some abs) => abs.old.isEmpty && abs.new.isEmpty
      | _ => false) &&
    verifyFrom (verifyAt track old states) 0 old new

/-- The slots facts are kept about: those the new code writes where it differs from the old, and
those the old code reads or writes there. -/
@[expose]
public def trackOf (old new : List (Instr Nat)) : List Nat :=
  (old.zip new).flatMap fun (instr, instr') =>
    if instr' = instr then [] else defsOf instr' ++ usesOf instr ++ defsOf instr

/-- Whether a new instruction stands for an old one: the same, or a `tick 0` for an instruction
the checker may drop. -/
@[expose]
public def fits (instr instr' : Instr Nat) : Bool :=
  instr' == instr || (instr' == .tick 0 && (pureDst instr).isSome)

/-- Check the code `code'` that strength reduction made of the function `fn`. -/
@[expose]
public def check (fn : Fn Nat) (code' : List (Instr Nat)) : Except String Unit :=
  match unpad fits fn.code code' with
  | none => .error "the new code does not line up with the old"
  | some padded =>
    let tracked : List Nat := trackOf padded code'
    let track : Nat → Bool := fun x => tracked.contains x
    if verify track padded code' (analyse track padded code') then .ok ()
    else .error "the analysis does not show the new code equal to the old"

end Millipede.Backend.Strength
