module

@[expose] public section

/-!
# Stack oracles

A stack oracle says where each call's data block lies and which bytes it holds when the callee
starts. When every activation keeps its memory-resident data in its own block on the machine
stack, a fresh block covers bytes that earlier, deeper frames used for saves, spills and return
addresses. The intermediate languages cannot know those bytes, so their semantics take an oracle
as a parameter and every pass is proved for every oracle. The backend's run theorem then picks the
oracle that the machine's own run defines, and the events cannot depend on the choice because the
source semantics does not mention it.

The oracle is indexed by a count of calls. Only an entry into one of this program's own functions
counts, because only then does the program place a block. A call of an import, an extern or a C
function does not count, because the machine does not run this program's code for it and the
callee lays out its own frame.

A fill gives a gap and initial bytes. The callee's base is the caller's base less the gap, clamped
between the callee's own data size and its static bound, so the semantics stays total whatever
the oracle says.

## Theorem map

- `clampGap_ge_own`, `clampGap_le_cap` and `clampGap_eq` bound the clamped gap, and
  `initBlock_inside` and `initBlock_outside` say what `Fill.initBlock` writes.
- `entryCount_mono` gives `entry_unique`, that two counted entries with the same count are the
  same step, and `entry_unique` gives `MachineRun.oracle_at`, that the oracle a run defines returns, at the
  count of a counted entry, the fill read from the machine state at that entry.
-/

namespace Millipede

/-- What the oracle gives for one counted call. This is data: the semantics reads both fields when
it places the callee's block. -/
structure Fill where
  /-- the distance from the caller's base down to the callee's base, before clamping -/
  gap : Nat
  /-- the callee block's initial byte at each offset from its base -/
  bytes : Nat → UInt8

instance : Inhabited Fill := ⟨⟨0, fun _ => 0⟩⟩

/-- A stack oracle, which gives the fill of the `n`-th counted call of a run. -/
abbrev StackOracle := Nat → Fill

/-- The gap clamped to at least the callee's own data size `own` and at most its bound `cap`. -/
def clampGap (own cap gap : Nat) : Nat := max own (min gap cap)

/-- The clamped gap leaves room for the callee's own data. -/
theorem clampGap_ge_own (own cap gap : Nat) : own ≤ clampGap own cap gap := by
  simp only [clampGap]; omega

/-- The clamped gap is within the callee's bound when its own data is. -/
theorem clampGap_le_cap {own cap : Nat} (gap : Nat) (h : own ≤ cap) : clampGap own cap gap ≤ cap :=
  by simp only [clampGap]; omega

/-- A gap that already lies between the own data size and the bound is unchanged by clamping. -/
theorem clampGap_eq {own cap gap : Nat} (h₁ : own ≤ gap) (h₂ : gap ≤ cap) :
    clampGap own cap gap = gap := by
  simp only [clampGap]; omega

/-- The callee's base: the caller's base less the clamped gap. -/
def Fill.calleeBase (fill : Fill) (callerBase : UInt64) (own cap : Nat) : UInt64 :=
  callerBase - UInt64.ofNat (clampGap own cap fill.gap)

/-- The heap with the callee's block of `own` bytes at `base` filled with the fill's bytes. -/
def Fill.initBlock (fill : Fill) (heap : UInt64 → UInt8) (base : UInt64) (own : Nat) :
    UInt64 → UInt8 :=
  fun a => if (a - base).toNat < own then fill.bytes (a - base).toNat else heap a

/-- Inside the block, the filled heap holds the fill's byte at that offset. -/
theorem initBlock_inside (fill : Fill) (heap : UInt64 → UInt8) (base : UInt64) {own off : Nat}
    (hoff : off < own) (hword : off < 2 ^ 64) :
    fill.initBlock heap base own (base + UInt64.ofNat off) = fill.bytes off := by
  have hsub : (base + UInt64.ofNat off - base).toNat = off := by
    grind
  simp only [Fill.initBlock, hsub, hoff, ↓reduceIte]

/-- Outside the block, the filled heap is the heap. -/
theorem initBlock_outside (fill : Fill) (heap : UInt64 → UInt8) (base : UInt64) {own : Nat}
    {a : UInt64} (h : own ≤ (a - base).toNat) : fill.initBlock heap base own a = heap a := by
  simp only [Fill.initBlock, show ¬ (a - base).toNat < own by omega, ↓reduceIte]

/-! ## The oracle a run defines -/

/-- A machine run seen by the oracle construction. This is data: the states of the run by step,
which states are counted entries, and the fill each counted entry gives. -/
structure MachineRun (α : Type) where
  /-- the machine state after each number of steps, `none` once the run has stopped -/
  state : Nat → Option α
  /-- whether the state is an entry into one of the program's own functions, which counts -/
  entry : α → Bool
  /-- the fill read from the state at a counted entry: the callee's frame size and the bytes then
  in its block -/
  fillOf : α → Fill

/-- The run of a step function from `start`, which stops when a step gives `none`. -/
def MachineRun.ofStep {α : Type} (step : α → Option α) (start : α) : Nat → Option α
  | 0 => some start
  | k + 1 => (MachineRun.ofStep step start k).bind step

@[simp] theorem MachineRun.ofStep_zero {α : Type} (step : α → Option α) (start : α) :
    MachineRun.ofStep step start 0 = some start := rfl

@[simp] theorem MachineRun.ofStep_succ {α : Type} (step : α → Option α) (start : α) (k : Nat) :
    MachineRun.ofStep step start (k + 1) = (MachineRun.ofStep step start k).bind step := rfl

namespace MachineRun

variable {α : Type} (run : MachineRun α)

/-- Whether step `k` of the run is a counted entry. -/
def entryAt (k : Nat) : Bool :=
  match run.state k with
  | some m => run.entry m
  | none => false

/-- The number of counted entries strictly before step `k`. -/
def entryCount : Nat → Nat
  | 0 => 0
  | k + 1 => entryCount k + if run.entryAt k then 1 else 0

@[simp] theorem entryCount_zero : run.entryCount 0 = 0 := rfl

/-- A counted entry at step `k` adds one to the count. -/
theorem entryCount_succ_of_entry {k : Nat} (h : run.entryAt k = true) :
    run.entryCount (k + 1) = run.entryCount k + 1 := by
  simp only [entryCount, h, ↓reduceIte]

/-- A step that is not a counted entry leaves the count unchanged. -/
theorem entryCount_succ_of_not_entry {k : Nat} (h : run.entryAt k = false) :
    run.entryCount (k + 1) = run.entryCount k := by
  simp only [entryCount, h, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- The count of entries never decreases along the run. -/
theorem entryCount_mono {i : Nat} : ∀ {j : Nat}, i ≤ j → run.entryCount i ≤ run.entryCount j
  | 0, h => by simp only [Nat.le_zero.mp h, Nat.le_refl]
  | j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := entryCount_mono (i := i) (j := j) (by omega); simp only [entryCount]; omega
    · rw [h]; exact Nat.le_refl _

/-- Two counted entries with the same count are the same step. The step after a counted entry has
a larger count, and the count never decreases. -/
theorem entry_unique {k k' : Nat} (hk : run.entryAt k = true) (hk' : run.entryAt k' = true)
    (heq : run.entryCount k = run.entryCount k') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := run.entryCount_mono (show k + 1 ≤ k' by omega)
    rw [run.entryCount_succ_of_entry hk] at this; omega
  · exact h
  · have := run.entryCount_mono (show k' + 1 ≤ k by omega)
    rw [run.entryCount_succ_of_entry hk'] at this; omega

open Classical in
/-- The oracle the run defines: fill `n` is read from the machine state at the counted entry whose
count is `n`, and any fill serves when the run has no such entry. -/
noncomputable def oracle : StackOracle := fun n =>
  if h : ∃ k, run.entryAt k = true ∧ run.entryCount k = n then
    match run.state (Classical.choose h) with
    | some m => run.fillOf m
    | none => default
  else default

/-- At a counted entry, the run's oracle returns, for the entry's count, the fill read from the
machine state at that entry. The entry with that count is unique by `entry_unique`, so the
oracle's choice of entry is this one. -/
theorem oracle_at {k : Nat} {m : α} (hentry : run.entryAt k = true) (hstate : run.state k = some m) :
    run.oracle (run.entryCount k) = run.fillOf m := by
  have h : ∃ k', run.entryAt k' = true ∧ run.entryCount k' = run.entryCount k := ⟨k, hentry, rfl⟩
  have hspec := Classical.choose_spec h
  have hk : Classical.choose h = k := run.entry_unique hspec.1 hentry hspec.2
  unfold oracle
  rw [dite_eq_left_of_eq_true (eq_true h)]; simp only [hk, hstate]

end MachineRun

end Millipede
