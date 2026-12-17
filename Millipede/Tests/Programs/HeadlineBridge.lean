module

public import Millipede.Meta
public import Millipede.Target.X64.ReactorRun

/-!
# Headline bridge from `mp def`, `mp program` and `mp unit` to `Link.Compose.x64_headline`

This file demonstrates a complete end-to-end source-to-headline instantiation with no
`Link.SourceObligations` or `Link.Sources` assumption:

1. A private pure helper (`clampStep`) and two pure reactor functions (`counterInit` and
   `counterStep`) over a structured state `CounterRoot` are proved via `mp def`.
2. `mp program counterProg` declares the reactor with a non-trivial invariant
   `r.stepCount ≤ 10 ∧ r.total = r.stepCount * 2` and automatically builds its `Sources` and
   `SourceObligations` bridge (`mp obligations counterProg` confirms the bridge is assembled).
3. `counterProg_x64_headline` instantiates `Millipede.Link.Compose.x64_headline` supplying
   `SourceObligations` directly from `counterProg.sourceObligations_of` using only the pure
   invariant theorems `counterProg_initEstablishes` and `counterProg_stepPreserves`.
-/

namespace Millipede.Tests.Programs.HeadlineBridge

open Millipede

/-- The reactor's structured state: a step counter and an accumulated total. This is data. -/
public structure CounterRoot where
  /-- the number of steps executed so far -/
  stepCount : UInt64
  /-- the accumulated total across steps -/
  total : UInt64
  deriving Data

/- `clampStep` returns a bounded step increment of `2`. -/
private mp def clampStep (n : UInt64) ensures result = 2 : UInt64 := do
  if n < 10 then
    return 2
  else
    return 2

/- `counterInit` zeroes both fields of `CounterRoot`. -/
public mp def counterInit (r : &mut CounterRoot) ensures r'.stepCount = 0 ∧ r'.total = 0 : Unit := do
  r.stepCount := 0
  r.total := 0

/- `counterStep` increments `stepCount` by `1` and `total` by `2` while `stepCount < 10`. -/
public mp def counterStep (r : &mut CounterRoot)
    ensures (r.stepCount < 10 → r'.stepCount = r.stepCount +% 1 ∧ r'.total = r.total +% 2) ∧
      (¬ r.stepCount < 10 → r'.stepCount = r.stepCount ∧ r'.total = r.total) : Unit := do
  if r.stepCount < 10 then
    let delta := clampStep r.stepCount
    r.stepCount := r.stepCount +% 1
    r.total := r.total +% delta

mp program counterProg (root : CounterRoot) init counterInit step counterStep
  invariant fun r => r.stepCount ≤ 10 ∧ r.total = r.stepCount * 2

/-- Initialization establishes `counterProg.Invariant` from any incoming root. -/
public theorem counterProg_initEstablishes : counterProg.InitEstablishes := by
  intro r r' hsome
  obtain ⟨res, hres, hr⟩ := Triple.option_some (counterInit.spec r) trivial
  rw [hsome] at hres
  cases hres
  simp only [counterProg.Invariant, hr.1, hr.2]
  decide

/-- Every step preserves `counterProg.Invariant`. -/
public theorem counterProg_stepPreserves : counterProg.StepPreserves := by
  intro r r' hinv hsome
  obtain ⟨res, hres, hr⟩ := Triple.option_some (counterStep.spec r) trivial
  rw [hsome] at hres
  cases hres
  simp only [counterProg.Invariant] at hinv ⊢
  obtain ⟨hcnt, htot⟩ := hinv
  by_cases hlt : r.stepCount < 10
  · obtain ⟨hs, ht⟩ := hr.1 hlt
    rw [hs, ht, htot]
    have hltNat : r.stepCount.toNat < 10 := hlt
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have h2 : (2 : UInt64).toNat = 2 := rfl
    have hadd1 : (r.stepCount + 1).toNat = r.stepCount.toNat + 1 := by
      rw [UInt64.toNat_add, h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hmul : (r.stepCount * 2).toNat = r.stepCount.toNat * 2 := by
      rw [UInt64.toNat_mul, h2]
      exact Nat.mod_eq_of_lt (by omega)
    have hadd2 : (r.stepCount * 2 + 2).toNat = r.stepCount.toNat * 2 + 2 := by
      rw [UInt64.toNat_add, hmul, h2]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨?_, ?_⟩
    · change (r.stepCount + 1).toNat ≤ (10 : UInt64).toNat
      have h10 : (10 : UInt64).toNat = 10 := rfl
      omega
    · apply UInt64.toNat_inj.mp
      rw [hadd2, UInt64.toNat_mul, hadd1, h2, Nat.mod_eq_of_lt (by omega)]
      omega
  · obtain ⟨hs, ht⟩ := hr.2 hlt
    rw [hs, ht]
    exact ⟨hcnt, htot⟩

mp obligations counterProg

/-- The source state starts validly from zeroed root bytes on x86-64 Linux. -/
public theorem counterProg_starts :
    ∃ sourceStart, Link.Reactor.start X64.linux.toolchain.width counterProg = some sourceStart :=
  Option.isSome_iff_exists.mp (by decide)

open Link in
/-- Machine-level safety (`Headline.Holds`) of `counterProg` on x86-64 Linux, discharging
`SourceObligations` directly from `counterProg.sourceObligations_of` with no `SourceObligations`
or `Sources` hypothesis. -/
public theorem counterProg_x64_headline
    (units : List CompiledUnit) (built : Link.Build) (oracle : Oracle)
    (config : Loader.LoadConfig) (loaded : Loader.Loaded) (sourceStart : Reactor.State)
    (compiles : Separate X64.linux.toolchain (counterProg.meaning X64.linux.toolchain.width) units)
    (links : linkUnits X64.linux.toolchain units counterProg [] = Except.ok built)
    (starts : Reactor.start X64.linux.toolchain.width counterProg = some sourceStart)
    (loads : X64.linux.toolchain.objectFormat.load config built.executable = Except.ok loaded)
    (stackFits : built.codeStack ≤ config.stackSize) :
    Headline.Holds
      (sourceReactor X64.linux (counterProg.meaning X64.linux.toolchain.width) counterProg oracle)
      (X64.linux.machine.semantics oracle loaded) sourceStart
      (X64.linux.machine.start oracle loaded) (X64.linux.machine.stackPointer oracle loaded)
      config.stackTop built.stackBound built.stepBound :=
  Compose.x64_headline (counterProg.meaning X64.linux.toolchain.width) units counterProg built
    oracle config loaded sourceStart
    ⟨compiles, by simp, links, starts,
      ⟨counterProg.programSpecs,
        counterProg.sourceObligations_of counterProg_initEstablishes counterProg_stepPreserves⟩,
      loads, stackFits⟩

end Millipede.Tests.Programs.HeadlineBridge

mp unit
