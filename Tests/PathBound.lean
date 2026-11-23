import Tests.Top
import Millipede.Top.SoundA64

/-!
# Instructions against the steps of the source

`compileWith_path_noOpt` says that, without Core passes, the image's instructions in each reactor
step stay within the steps that the source semantics takes in that step, `p.stepSteps ω t.κ k`.
This suite checks it on the machine model for the programs of Tests/Top.lean on both targets:
when the machine produces an event of reactor step `k`, at most the sum of the source's steps of
reactor steps `0..k` have run. A quarter of those sums is too small for some program on each target.
-/

namespace Millipede.Tests.PathBound

open Millipede Millipede.Tests.Top Millipede.Tests.Core Millipede.Tests.Lower

/-- The compiler without Core passes. -/
def noOpt : Compile.Options := { opt := Opt.Config.none }

/-- The instruction count at each event of a run of `p` compiled by `noOpt` for `t`. -/
def eventTimes (t : Target) (ω : Oracle) (p : Program) : Option (List Nat) := do
  let b ← (compileWith noOpt p t).toOption
  let s₀ ← t.fmt.load b.data.toList
  let (_, _, ats) ← runTrack t ω (t.isa.sp s₀.regs) 20000 (s₀, 0) 0 []
  pure ats

/-- The source's steps in reactor steps `0..k`, scaled by `num / den`. -/
def stepsUpTo (κ : CostModel) (ω : Oracle) (p : Program) (num den k : Nat) : Nat :=
  ((List.range (k + 1)).map fun j => p.stepSteps ω κ j).sum * num / den

/-- Whether every event of the run comes within the source's steps up to its reactor step,
scaled by `num / den`. -/
def withinSteps (t : Target) (ω : Oracle) (p : Program) (num den : Nat) : Bool :=
  match eventTimes t ω p with
  | some ats => (List.range ats.length).all fun j =>
      match (List.range 21).find? (fun k => (p.events ω k).length > j), ats[j]? with
      | some k, some n => n ≤ stepsUpTo t.κ ω p num den k
      | _, _ => false
  | none => false

#guard programs.all fun (_, p) => withinSteps x64Linux ω0 p 1 1 && withinSteps x64Linux ωc p 1 1
#guard programs.all fun (_, p) => withinSteps arm64Linux ω0 p 1 1 && withinSteps arm64Linux ωc p 1 1
#guard !(programs.all fun (_, p) => withinSteps x64Linux ωc p 1 4)
#guard !(programs.all fun (_, p) => withinSteps arm64Linux ωc p 1 4)

end Millipede.Tests.PathBound
