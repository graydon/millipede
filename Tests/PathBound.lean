module

public import Tests.Top
public import Millipede.Top.PathBound
meta import Tests.Top
meta import Millipede.Top.PathBound

@[expose] public section

/-!
# Instructions against the steps of the source

`compileWith_path` says that the image's instructions in each reactor step stay within the steps
that the source semantics takes in that step, `p.stepSteps oracle t.costModel k`, for every setting
of the options. This suite checks it on the machine model for the programs of Tests/Top.lean on both
targets, compiled with every Core pass and without: when the machine produces an event of reactor
step `k`, at most the sum of the source's steps of reactor steps `0..k` have run. An eighth of those
sums on x64 and a quarter on arm64 is too small for some program.
-/

namespace Millipede.Tests.PathBound

open Millipede Millipede.Tests.Top Millipede.Tests.Core Millipede.Tests.Lower

/-- The compiler without Core passes. -/
def noOpt : Compile.Options := { opt := Opt.Config.none }

/-- The instruction count at each event of a run of `p` compiled with options `o` for `t`. -/
def eventTimes (o : Compile.Options) (t : Target) (oracle : Oracle) (p : Program) :
    Option (List Nat) := do
  let b ← (compileWith o p t).toOption
  let s₀ ← t.fmt.load b.data.toList
  let (_, _, ats) ← runTrack t oracle (t.isa.sp s₀.regs) 20000 (s₀, 0) 0 []
  pure ats

/-- The source's steps in reactor steps `0..k`, scaled by `num / den`. -/
def stepsUpTo (costModel : CostModel) (oracle : Oracle) (p : Program) (num den k : Nat) : Nat :=
  ((List.range (k + 1)).map fun j => p.stepSteps oracle costModel j).sum * num / den

/-- Whether every event of the run comes within the source's steps up to its reactor step,
scaled by `num / den`. -/
def withinSteps (o : Compile.Options) (t : Target) (oracle : Oracle) (p : Program) (num den : Nat) :
    Bool :=
  match eventTimes o t oracle p with
  | some ats => (List.range ats.length).all fun j =>
      match (List.range 21).find? (fun k => (p.events oracle k).length > j), ats[j]? with
      | some k, some n => n ≤ stepsUpTo t.costModel oracle p num den k
      | _, _ => false
  | none => false

#guard [noOpt, {}].all fun o => programs.all fun (_, p) =>
  withinSteps o x64Linux oracle0 p 1 1 && withinSteps o x64Linux histOracle p 1 1
#guard [noOpt, {}].all fun o => programs.all fun (_, p) =>
  withinSteps o arm64Linux oracle0 p 1 1 && withinSteps o arm64Linux histOracle p 1 1
#guard [noOpt, {}].all fun o => !(programs.all fun (_, p) => withinSteps o x64Linux histOracle p 1 8)
#guard [noOpt, {}].all fun o => !(programs.all fun (_, p) => withinSteps o arm64Linux histOracle p 1 4)

end Millipede.Tests.PathBound
