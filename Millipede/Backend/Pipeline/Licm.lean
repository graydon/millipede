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

namespace Millipede.Backend.Licm

open Millipede.Lin
open Millipede.Backend
open Millipede.Backend.LicmCheck
open Millipede.Backend.LicmSound

/-- Hybrid bitset over `Nat`, storing values `< flags.size` in an array and larger values in `extra`.
This is data. -/
public structure NatSet where
  /-- fast membership flags for small slot/label indices -/
  flags : Array Bool
  /-- overflow list for indices `≥ flags.size` -/
  extra : List Nat

/-- An empty `NatSet` backed by `cap` fast array flags. -/
@[expose]
public def NatSet.empty (cap : Nat) : NatSet :=
  { flags := Array.replicate cap false, extra := [] }

/-- Membership test for `NatSet`. -/
@[expose]
public def NatSet.contains (s : NatSet) (x : Nat) : Bool :=
  if h : x < s.flags.size then s.flags[x] else s.extra.contains x

/-- Insert `x` into `s`. -/
@[expose]
public def NatSet.insert (s : NatSet) (x : Nat) : NatSet :=
  if h : x < s.flags.size then if s.flags[x] then s else { s with flags := s.flags.set x true }
  else if s.extra.contains x then s else { s with extra := x :: s.extra }

/-- Insert every element of `xs` into `s`. -/
@[expose]
public def NatSet.insertAll (s : NatSet) (xs : List Nat) : NatSet :=
  xs.foldl NatSet.insert s

/-- Record `pc` as the maximum back-edge for header `hdr` in an association list. -/
@[expose]
public def upsertMaxBack (hdr pc : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(hdr, pc)]
  | (h, b) :: rest =>
    if h == hdr then (h, max b pc) :: rest else (h, b) :: upsertMaxBack hdr pc rest

/-- Insert `(hdr, back)` into a list sorted by span `back - hdr` ascending. -/
@[expose]
public def insertLoopSorted (hdr back : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(hdr, back)]
  | (h, b) :: rest =>
    if back - hdr ≤ b - h then (hdr, back) :: (h, b) :: rest
    else (h, b) :: insertLoopSorted hdr back rest

/-- Lookup the first index of label `l` using an array cache when possible. -/
@[expose]
public def lookupLabelPc (code : List (Instr Nat)) (cache : Array Nat) (l : Nat) : Option Nat :=
  if h : l < cache.size then
    let idx := cache[l]
    if idx < code.length then some idx else none
  else findLabel code l

/-- Discover candidate loop intervals `(headerPc, backPc)`, sorted from smallest span to largest
so inner loops are processed before enclosing loops. -/
@[expose]
public def findLoops (code : List (Instr Nat)) : List (Nat × Nat) :=
  let len := code.length
  let maxLab :=
    code.foldl
      (fun m instr =>
        match labelOf instr with
        | some l => max m l
        | none => m)
      0
  let cacheCap := min (maxLab + 1) 4096
  let initCache : Array Nat := Array.replicate cacheCap len
  let cache :=
    (code.zipIdx).foldl
      (fun acc (instr, pc) =>
        match labelOf instr with
        | some l => if h : l < acc.size then if acc[l] == len then acc.set l pc else acc else acc
        | none => acc)
      initCache
  let grouped :=
    (code.zipIdx).foldl
      (fun acc (instr, pc) =>
        match jumpTarget instr with
        | some l =>
          match lookupLabelPc code cache l with
          | some hdr => if hdr ≤ pc then upsertMaxBack hdr pc acc else acc
          | none => acc
        | none => acc)
      []
  grouped.foldl (fun sorted (h, b) => insertLoopSorted h b sorted) []

/-- Check whether `[headerPc, backPc]` contains at least one pure hoistable instruction. -/
@[expose]
public def hasPureCandidate (code : List (Instr Nat)) (headerPc backPc : Nat) : Bool :=
  let loop := (code.drop headerPc).take (backPc + 1 - headerPc)
  loop.any fun instr => (dstOf instr).isSome

/-- Increment the loop definition count of slot `x`. -/
@[expose]
public def addDefCount (small : Array Nat) (large : List (Nat × Nat)) (x : Nat) :
    Array Nat × List (Nat × Nat) :=
  if h : x < small.size then (small.set x (small[x] + 1), large)
  else
    let rec inc : List (Nat × Nat) → List (Nat × Nat)
      | [] => [(x, 1)]
      | (k, c) :: rest => if k == x then (k, c + 1) :: rest else (k, c) :: inc rest
    (small, inc large)

/-- Query the loop definition count of slot `x`. -/
@[expose]
public def getDefCount (small : Array Nat) (large : List (Nat × Nat)) (x : Nat) : Nat :=
  if h : x < small.size then small[x]
  else
    match large.find? (fun p => p.1 == x) with
    | some p => p.2
    | none => 0

/-- Perform one forward sweep over the loop mask, marking unhoistable candidates as kept. -/
@[expose]
public def refineRound (loopArr : Array (Instr Nat)) (liveSet : NatSet) (mask : Array Bool)
    (remSet defined : NatSet) : Nat → Bool → Array Bool × NatSet × Bool
  | 0, changed => (mask, remSet, changed)
  | n + 1, changed =>
    let idx := loopArr.size - (n + 1)
    if h : idx < loopArr.size then
      if mask[idx]! then refineRound loopArr liveSet mask remSet defined n changed
      else
        let instr := loopArr[idx]
        match dstOf instr with
        | none =>
          let rem' := remSet.insertAll (defsOf instr)
          refineRound loopArr liveSet (mask.set! idx true) rem' defined n true
        | some dst =>
          let ok :=
            !(defined.contains dst) && !(remSet.contains dst) && !(liveSet.contains dst) &&
              (usesOf instr).all
                (fun u => !(remSet.contains u) && (defined.contains u || liveSet.contains u))
          if ok then refineRound loopArr liveSet mask remSet (defined.insert dst) n changed
          else refineRound loopArr liveSet (mask.set! idx true) (remSet.insert dst) defined n true
    else (mask, remSet, changed)

/-- Iterate `refineRound` to a fixpoint under structural fuel `fuel`. -/
@[expose]
public def refineFixpoint (loopArr : Array (Instr Nat)) (liveSet : NatSet) (cap : Nat) :
    Nat → Array Bool → NatSet → Array Bool
  | 0, mask, _ => mask
  | fuel + 1, mask, remSet =>
    let (mask', remSet', changed) :=
      refineRound loopArr liveSet mask remSet (NatSet.empty cap) loopArr.size false
    if changed then refineFixpoint loopArr liveSet cap fuel mask' remSet' else mask'

/-- Propose a `LoopPlan` for `[headerPc, backPc]`, or `none` when nothing can be hoisted. -/
@[expose]
public def planLoop (live : List (List Nat)) (code : List (Instr Nat)) (headerPc backPc : Nat) :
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
      else
        if !((pre ++ post).all (noJumpTo loopLabels)) then none
        else
          if !(loop.all noCall) then none
          else
            let liveHeader := liveAt live headerPc
            let maxSlot :=
              (loop.foldl (fun m instr => (usesOf instr ++ defsOf instr).foldl max m) 0)
            let maxSlot := liveHeader.foldl max maxSlot
            let cap := min (maxSlot + 1) 4096
            let liveSet := (NatSet.empty cap).insertAll liveHeader
            let (dcSmall, dcLarge) :=
              loop.foldl
                (fun (accS, accL) instr =>
                  (defsOf instr).foldl (fun (s, l) x => addDefCount s l x) (accS, accL))
                (Array.replicate cap 0, [])
            let loopArr := loop.toArray
            let lastIdx := loopArr.size - 1
            let (initMask, initRem) :=
              (loopArr.zipIdx).foldl
                (fun (mArr, rSet) (instr, i) =>
                  let hoistable :=
                    i < lastIdx &&
                      match dstOf instr with
                      | some dst => getDefCount dcSmall dcLarge dst == 1 && !(liveSet.contains dst)
                      | none => false
                  if hoistable then (mArr.push false, rSet)
                  else (mArr.push true, rSet.insertAll (defsOf instr)))
                (#[], NatSet.empty cap)
            if initMask.all (· == true) then none
            else
              let finalMask :=
                refineFixpoint loopArr liveSet cap (loopArr.size + 1) initMask initRem
              if finalMask.all (· == true) then none
              else some { headerPc, backPc, mask := finalMask.toList, live }
    | _ => none

/-- Validate `plan` via `LicmCheck.checkStep` and return the hoisted code, falling back to `code`
on refusal. -/
@[expose]
public def applyStep (code : List (Instr Nat)) (plan : LoopPlan) : List (Instr Nat) :=
  match checkStep code plan with
  | .ok code' => code'
  | .error _ => code

/-- Apply `planLoop` + `applyStep` to each loop interval in turn, recomputing `liveness` only when
a hoisting step modifies the code and further loops remain. -/
@[expose]
public def licmSteps (code : List (Instr Nat)) (live : List (List Nat)) :
    List (Nat × Nat) → List (Instr Nat)
  | [] => code
  | (headerPc, backPc) :: rest =>
    match planLoop live code headerPc backPc with
    | none => licmSteps code live rest
    | some plan =>
      let code' := applyStep code plan
      if code' == code then licmSteps code live rest
      else
        let live' := if rest.isEmpty then [] else liveness code'
        licmSteps code' live' rest

/-- Hoist loop-invariant pure instructions out of all qualifying loops in `code`. -/
@[expose]
public def licmCode (code : List (Instr Nat)) : List (Instr Nat) :=
  match findLoops code with
  | [] => code
  | loops =>
    if !(loops.any fun (h, b) => hasPureCandidate code h b) then code
    else licmSteps code (liveness code) loops

/-- `applyStep` preserves any reflexive relation preserved by every accepted `checkStep`. -/
private theorem applyStep_rel {R : List (Instr Nat) → List (Instr Nat) → Prop} (hrefl : ∀ c, R c c)
    (hstep : ∀ c plan c', checkStep c plan = .ok c' → R c c') (code : List (Instr Nat))
    (plan : LoopPlan) : R code (applyStep code plan) := by
  unfold applyStep
  cases ok : checkStep code plan with
  | ok code' => exact hstep code plan code' ok
  | error _ => exact hrefl code

/-- `licmSteps` preserves any preorder preserved by every accepted `checkStep`. -/
private theorem licmSteps_rel {R : List (Instr Nat) → List (Instr Nat) → Prop} (hrefl : ∀ c, R c c)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hstep : ∀ c plan c', checkStep c plan = .ok c' → R c c') :
    ∀ loops code live, R code (licmSteps code live loops)
  | [], code, _ => hrefl code
  | (headerPc, backPc) :: rest, code, live => by
    simp only [licmSteps]
    cases planLoop live code headerPc backPc with
    | none => exact licmSteps_rel hrefl htrans hstep rest code live
    | some plan =>
      dsimp only
      split
      · exact licmSteps_rel hrefl htrans hstep rest code live
      · exact
          htrans (applyStep_rel hrefl hstep code plan) (licmSteps_rel hrefl htrans hstep rest _ _)

/-- `licmCode` preserves any preorder preserved by every accepted `checkStep`. -/
private theorem licmCode_rel {R : List (Instr Nat) → List (Instr Nat) → Prop} (hrefl : ∀ c, R c c)
    (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hstep : ∀ c plan c', checkStep c plan = .ok c' → R c c') (code : List (Instr Nat)) :
    R code (licmCode code) := by
  unfold licmCode
  cases findLoops code with
  | nil => exact hrefl code
  | cons _ _ =>
    dsimp only
    split
    · exact hrefl code
    · exact licmSteps_rel hrefl htrans hstep _ code (liveness code)

/-- Loop-invariant code motion keeps every outcome a function returns. -/
public theorem licmFn_keeps (width : Nat) (fn : Fn Nat) :
    Opt.Keeps width fn (Opt.withCode fn (licmCode fn.code)) :=
  licmCode_rel (R := fun c c' => Opt.Keeps width (Opt.withCode fn c) (Opt.withCode fn c'))
    (fun c => Opt.Keeps.refl width (Opt.withCode fn c)) (fun h1 h2 => Opt.Keeps.trans h1 h2)
    (fun c plan c' ok => checkStep_keeps (Opt.withCode fn c) plan c' ok) fn.code

/-- Loop-invariant code motion preserves `Lin.Ranked`. -/
public theorem licmFn_ranked {code : List (Instr Nat)} {rank : Nat → Nat} {span : Nat}
    (h : Ranked code rank span) : ∃ rank' span', Ranked (licmCode code) rank' span' :=
  licmCode_rel (R := fun c c' => ∀ r s, Ranked c r s → ∃ r' s', Ranked c' r' s')
    (fun _ r s h => ⟨r, s, h⟩)
    (fun h1 h2 r s h =>
      let ⟨r', s', h'⟩ := h1 r s h
      h2 r' s' h')
    (fun _ _ _ ok _ _ h => checkStep_ranked ok h) code rank span h

/-- Loop-invariant code motion preserves every nonzero `tick` in order. -/
private theorem licmFn_ticks (code : List (Instr Nat)) :
    Opt.ticksOf (licmCode code) = Opt.ticksOf code :=
  licmCode_rel (R := fun c c' => Opt.ticksOf c' = Opt.ticksOf c) (fun _ => rfl)
    (fun h1 h2 => h2.trans h1) (fun _ _ _ => checkStep_ticks) code

/-- Loop-invariant code motion preserves code length. -/
private theorem licmFn_length (code : List (Instr Nat)) : (licmCode code).length = code.length :=
  licmCode_rel (R := fun c c' => c'.length = c.length) (fun _ => rfl) (fun h1 h2 => h2.trans h1)
    (fun _ _ _ => checkStep_length) code

/-- The optimiser pass for loop-invariant code motion over Lin. -/
@[expose]
public def pass (width : Nat) : Opt.Pass width :=
  { name := "licm"
    run := fun fn => licmCode fn.code
    trust := .proved fun fn => licmFn_keeps width fn }

end Millipede.Backend.Licm
