module

public import Millipede.Backend.Liveness
public import Millipede.Backend.Pipeline.LicmSound

/-!
# Loop-invariant code motion pass

`licmCode` discovers natural-looking loop regions (a label paired with the latest jump targeting
it), processes them from innermost to outermost, computes a fixpoint mask of pure (`mov`, `bin`,
`frameAddr`) instructions whose destinations are dead at the header and single-def in the loop and
whose operands are invariant, and applies each hoist through `LicmCheck.checkStep`.

Each accepted step is proved sound by `LicmSound.checkStep_keeps` and `LicmSound.checkStep_ranked`,
and refused steps fall back to the unchanged code, so `licmFn_keeps` and `licmFn_ranked` hold for
every Lin function without trusting the planner.
-/

@[expose] public section

namespace Millipede.Backend.Licm

open Millipede.Lin
open Millipede.Backend
open Millipede.Backend.LicmCheck
open Millipede.Backend.LicmSound

/-- Hybrid bitset over `Nat`, storing values `< flags.size` in an array and larger values in `extra`.
This is data. -/
structure NatSet where
  /-- fast membership flags for small slot/label indices -/
  flags : Array Bool
  /-- overflow list for indices `≥ flags.size` -/
  extra : List Nat

/-- An empty `NatSet` backed by `cap` fast array flags. -/
def NatSet.empty (cap : Nat) : NatSet :=
  { flags := Array.replicate cap false, extra := [] }

/-- Membership test for `NatSet`. -/
def NatSet.contains (s : NatSet) (x : Nat) : Bool :=
  if h : x < s.flags.size then s.flags[x] else s.extra.contains x

/-- Insert `x` into `s`. -/
def NatSet.insert (s : NatSet) (x : Nat) : NatSet :=
  if h : x < s.flags.size then
    if s.flags[x] then s else { s with flags := s.flags.set x true }
  else
    if s.extra.contains x then s else { s with extra := x :: s.extra }

/-- Insert every element of `xs` into `s`. -/
def NatSet.insertAll (s : NatSet) (xs : List Nat) : NatSet :=
  xs.foldl NatSet.insert s

/-- Record `pc` as the maximum back-edge for header `hdr` in an association list. -/
def upsertMaxBack (hdr pc : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(hdr, pc)]
  | (h, b) :: rest =>
    if h == hdr then (h, max b pc) :: rest else (h, b) :: upsertMaxBack hdr pc rest

/-- Insert `(hdr, back)` into a list sorted by span `back - hdr` ascending. -/
def insertLoopSorted (hdr back : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(hdr, back)]
  | (h, b) :: rest =>
    if back - hdr ≤ b - h then (hdr, back) :: (h, b) :: rest
    else (h, b) :: insertLoopSorted hdr back rest

/-- Lookup the first index of label `l` using an array cache when possible. -/
def lookupLabelPc (code : List (Instr Nat)) (cache : Array Nat) (l : Nat) : Option Nat :=
  if h : l < cache.size then
    let idx := cache[l]
    if idx < code.length then some idx else none
  else
    findLabel code l

/-- Discover candidate loop intervals `(headerPc, backPc)`, sorted from smallest span to largest
so inner loops are processed before enclosing loops. -/
def findLoops (code : List (Instr Nat)) : List (Nat × Nat) :=
  let len := code.length
  let maxLab := code.foldl (fun m instr =>
    match labelOf instr with | some l => max m l | none => m) 0
  let cacheCap := min (maxLab + 1) 4096
  let initCache : Array Nat := Array.replicate cacheCap len
  let cache := (code.zipIdx).foldl (fun acc (instr, pc) =>
    match labelOf instr with
    | some l =>
      if h : l < acc.size then if acc[l] == len then acc.set l pc else acc
      else acc
    | none => acc) initCache
  let grouped := (code.zipIdx).foldl (fun acc (instr, pc) =>
    match jumpTarget instr with
    | some l =>
      match lookupLabelPc code cache l with
      | some hdr => if hdr ≤ pc then upsertMaxBack hdr pc acc else acc
      | none => acc
    | none => acc) []
  grouped.foldl (fun sorted (h, b) => insertLoopSorted h b sorted) []

/-- Check whether `[headerPc, backPc]` contains at least one pure hoistable instruction. -/
def hasPureCandidate (code : List (Instr Nat)) (headerPc backPc : Nat) : Bool :=
  let loop := (code.drop headerPc).take (backPc + 1 - headerPc)
  loop.any fun instr => (dstOf instr).isSome

/-- Increment the loop definition count of slot `x`. -/
def addDefCount (small : Array Nat) (large : List (Nat × Nat)) (x : Nat) :
    Array Nat × List (Nat × Nat) :=
  if h : x < small.size then
    (small.set x (small[x] + 1), large)
  else
    let rec inc : List (Nat × Nat) → List (Nat × Nat)
      | [] => [(x, 1)]
      | (k, c) :: rest => if k == x then (k, c + 1) :: rest else (k, c) :: inc rest
    (small, inc large)

/-- Query the loop definition count of slot `x`. -/
def getDefCount (small : Array Nat) (large : List (Nat × Nat)) (x : Nat) : Nat :=
  if h : x < small.size then small[x]
  else match large.find? (fun p => p.1 == x) with | some p => p.2 | none => 0

/-- Perform one forward sweep over the loop mask, marking unhoistable candidates as kept. -/
def refineRound (loopArr : Array (Instr Nat)) (liveSet : NatSet)
    (mask : Array Bool) (remSet defined : NatSet) : Nat → Bool → Array Bool × NatSet × Bool
  | 0, changed => (mask, remSet, changed)
  | n + 1, changed =>
    let idx := loopArr.size - (n + 1)
    if h : idx < loopArr.size then
      if mask[idx]! then
        refineRound loopArr liveSet mask remSet defined n changed
      else
        let instr := loopArr[idx]
        match dstOf instr with
        | none =>
          let rem' := remSet.insertAll (defsOf instr)
          refineRound loopArr liveSet (mask.set! idx true) rem' defined n true
        | some dst =>
          let ok := !(defined.contains dst) && !(remSet.contains dst) && !(liveSet.contains dst) &&
            (usesOf instr).all (fun u => !(remSet.contains u) && (defined.contains u || liveSet.contains u))
          if ok then
            refineRound loopArr liveSet mask remSet (defined.insert dst) n changed
          else
            refineRound loopArr liveSet (mask.set! idx true) (remSet.insert dst) defined n true
    else (mask, remSet, changed)

/-- Iterate `refineRound` to a fixpoint under structural fuel `fuel`. -/
def refineFixpoint (loopArr : Array (Instr Nat)) (liveSet : NatSet) (cap : Nat) :
    Nat → Array Bool → NatSet → Array Bool
  | 0, mask, _ => mask
  | fuel + 1, mask, remSet =>
    let (mask', remSet', changed) :=
      refineRound loopArr liveSet mask remSet (NatSet.empty cap) loopArr.size false
    if changed then refineFixpoint loopArr liveSet cap fuel mask' remSet' else mask'

/-- Propose a `LoopPlan` for `[headerPc, backPc]`, or `none` when nothing can be hoisted. -/
def planLoop (live : List (List Nat)) (code : List (Instr Nat)) (headerPc backPc : Nat) :
    Option LoopPlan :=
  if !(headerPc < backPc ∧ backPc < code.length) then none
  else
    match code[headerPc]? with
    | some (.label _) =>
      let pre := code.take headerPc
      let loop := (code.drop headerPc).take (backPc + 1 - headerPc)
      let post := code.drop (backPc + 1)
      let preLabels := pre.filterMap labelOf
      let loopLabels := loop.filterMap labelOf
      if !(loopLabels.all (!preLabels.contains ·)) then none
      else if !((pre ++ post).all (noJumpTo loopLabels)) then none
      else if !(loop.all noCall) then none
      else
        let liveHeader := liveAt live headerPc
        let maxSlot := (loop.foldl (fun m instr =>
          (usesOf instr ++ defsOf instr).foldl max m) 0)
        let maxSlot := liveHeader.foldl max maxSlot
        let cap := min (maxSlot + 1) 4096
        let liveSet := (NatSet.empty cap).insertAll liveHeader
        let (dcSmall, dcLarge) := loop.foldl (fun (accS, accL) instr =>
          (defsOf instr).foldl (fun (s, l) x => addDefCount s l x) (accS, accL))
          (Array.replicate cap 0, [])
        let loopArr := loop.toArray
        let lastIdx := loopArr.size - 1
        let (initMask, initRem) := (loopArr.zipIdx).foldl (fun (mArr, rSet) (instr, i) =>
          let hoistable :=
            i < lastIdx &&
            match dstOf instr with
            | some dst => getDefCount dcSmall dcLarge dst == 1 && !(liveSet.contains dst)
            | none => false
          if hoistable then
            (mArr.push false, rSet)
          else
            (mArr.push true, rSet.insertAll (defsOf instr))) (#[], NatSet.empty cap)
        if initMask.all (· == true) then none
        else
          let finalMask := refineFixpoint loopArr liveSet cap (loopArr.size + 1) initMask initRem
          if finalMask.all (· == true) then none
          else some { headerPc, backPc, mask := finalMask.toList, live }
    | _ => none

/-- Validate `plan` via `LicmCheck.checkStep` and return the hoisted code, falling back to `code`
on refusal. -/
def applyStep (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  match checkStep code plan with
  | .ok code' => code'
  | .error _ => code

private theorem applyStep_keeps (width : Nat) (fn : Fn Nat) (plan : LoopPlan) :
    Opt.Keeps width fn (Opt.withCode fn (applyStep fn.code plan)) := by
  unfold applyStep
  split
  · exact checkStep_keeps fn plan _ ‹_›
  · exact Opt.Keeps.refl width fn

private theorem applyStep_ranked {code : List (Instr Nat)} {plan : LoopPlan}
    {rank : Nat → Nat} {span : Nat} (ranked : Ranked code rank span) :
    ∃ rank' span', Ranked (applyStep code plan) rank' span' := by
  unfold applyStep
  split
  · exact checkStep_ranked ‹_› ranked
  · exact ⟨rank, span, ranked⟩

private theorem applyStep_ticks (code : List (Instr Nat)) (plan : LoopPlan) :
    Opt.ticksOf (applyStep code plan) = Opt.ticksOf code := by
  unfold applyStep
  split
  · exact checkStep_ticks ‹_›
  · rfl

private theorem applyStep_length (code : List (Instr Nat)) (plan : LoopPlan) :
    (applyStep code plan).length = code.length := by
  unfold applyStep
  split
  · exact checkStep_length ‹_›
  · rfl

/-- Apply `planLoop` + `applyStep` to each loop interval in turn, recomputing `liveness` only when
a hoisting step modifies the code and further loops remain. -/
def licmSteps (code : List (Instr Nat)) (live : List (List Nat)) :
    List (Nat × Nat) → List (Instr Nat)
  | [] => code
  | (headerPc, backPc) :: rest =>
    match planLoop live code headerPc backPc with
    | none => licmSteps code live rest
    | some plan =>
      let code' := applyStep code plan
      if code' == code then
        licmSteps code live rest
      else
        let live' := if rest.isEmpty then [] else liveness code'
        licmSteps code' live' rest

private theorem licmSteps_keeps (width : Nat) :
    ∀ (loops : List (Nat × Nat)) (fn : Fn Nat) (live : List (List Nat)),
      Opt.Keeps width fn (Opt.withCode fn (licmSteps fn.code live loops))
  | [], fn, _ => Opt.Keeps.refl width fn
  | (headerPc, backPc) :: rest, fn, live => by
    simp only [licmSteps]
    cases planLoop live fn.code headerPc backPc with
    | none => exact licmSteps_keeps width rest fn live
    | some plan =>
      dsimp only
      split
      · exact licmSteps_keeps width rest fn live
      · exact (applyStep_keeps width fn plan).trans
          (licmSteps_keeps width rest (Opt.withCode fn (applyStep fn.code plan)) _)

private theorem licmSteps_ranked :
    ∀ (loops : List (Nat × Nat)) (code : List (Instr Nat)) (live : List (List Nat))
      {rank : Nat → Nat} {span : Nat},
      Ranked code rank span → ∃ rank' span', Ranked (licmSteps code live loops) rank' span'
  | [], _, _, rank, span, h => ⟨rank, span, h⟩
  | (headerPc, backPc) :: rest, code, live, rank, span, h => by
    simp only [licmSteps]
    cases planLoop live code headerPc backPc with
    | none => exact licmSteps_ranked rest code live h
    | some plan =>
      dsimp only
      split
      · exact licmSteps_ranked rest code live h
      · obtain ⟨rank', span', h'⟩ := applyStep_ranked h
        exact licmSteps_ranked rest (applyStep code plan) _ h'

private theorem licmSteps_ticks :
    ∀ (loops : List (Nat × Nat)) (code : List (Instr Nat)) (live : List (List Nat)),
      Opt.ticksOf (licmSteps code live loops) = Opt.ticksOf code
  | [], _, _ => rfl
  | (headerPc, backPc) :: rest, code, live => by
    simp only [licmSteps]
    cases planLoop live code headerPc backPc with
    | none => exact licmSteps_ticks rest code live
    | some plan =>
      dsimp only
      split
      · exact licmSteps_ticks rest code live
      · rw [licmSteps_ticks rest (applyStep code plan) _, applyStep_ticks]

private theorem licmSteps_length :
    ∀ (loops : List (Nat × Nat)) (code : List (Instr Nat)) (live : List (List Nat)),
      (licmSteps code live loops).length = code.length
  | [], _, _ => rfl
  | (headerPc, backPc) :: rest, code, live => by
    simp only [licmSteps]
    cases planLoop live code headerPc backPc with
    | none => exact licmSteps_length rest code live
    | some plan =>
      dsimp only
      split
      · exact licmSteps_length rest code live
      · rw [licmSteps_length rest (applyStep code plan) _, applyStep_length]

/-- Hoist loop-invariant pure instructions out of all qualifying loops in `code`. -/
def licmCode (code : List (Instr Nat)) : List (Instr Nat) :=
  match findLoops code with
  | [] => code
  | loops =>
    if !(loops.any fun (h, b) => hasPureCandidate code h b) then code
    else licmSteps code (liveness code) loops

/-- **Loop-invariant code motion keeps every outcome a function returns.** -/
theorem licmFn_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (licmCode fn.code)) := by
  unfold licmCode
  split
  · exact Opt.Keeps.refl width fn
  · split
    · exact Opt.Keeps.refl width fn
    · exact licmSteps_keeps width _ fn (liveness fn.code)

/-- **Loop-invariant code motion preserves `Lin.Ranked`.** -/
theorem licmFn_ranked {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (h : Ranked code rank span) :
    ∃ rank' span', Ranked (licmCode code) rank' span' := by
  unfold licmCode
  split
  · exact ⟨rank, span, h⟩
  · split
    · exact ⟨rank, span, h⟩
    · exact licmSteps_ranked _ code (liveness code) h

/-- Loop-invariant code motion preserves every nonzero `tick` in order. -/
theorem licmFn_ticks (code : List (Instr Nat)) :
    Opt.ticksOf (licmCode code) = Opt.ticksOf code := by
  unfold licmCode
  split
  · rfl
  · split
    · rfl
    · exact licmSteps_ticks _ code (liveness code)

/-- Loop-invariant code motion preserves code length. -/
theorem licmFn_length (code : List (Instr Nat)) : (licmCode code).length = code.length := by
  unfold licmCode
  split
  · rfl
  · split
    · rfl
    · exact licmSteps_length _ code (liveness code)

/-- The optimiser pass for loop-invariant code motion over Lin. -/
def pass (width : Nat) : Opt.Pass width :=
  { name := "licm"
    run := fun fn => licmCode fn.code
    trust := .proved fun fn => licmFn_keeps width fn }

end Millipede.Backend.Licm
