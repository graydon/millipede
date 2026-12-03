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

A fill gives a gap, initial bytes and a drop. The callee's base is the caller's `below` less the
gap, clamped between the callee's own data size and its static bound, so the semantics stays total
whatever the oracle says. The callee's own `below` is its base less the drop, which on the machine
is the bottom of the callee's frame, since the block lies above the frame's slots and save words.

## Theorem map

- `clampGap_ge_own`, `clampGap_le_cap` and `clampGap_eq` bound the clamped gap, and
  `initBlock_inside` and `initBlock_outside` say what `Fill.initBlock` writes.
- `entryCount_mono` gives `entry_unique`, that two counted entries with the same count are the
  same step, and `entry_unique` gives `MachineRun.oracle_at`, that the oracle a run defines returns, at the
  count of a counted entry, the fill read from the machine state at that entry.
- `NestedList.apart` gives `NestedList.pairwise` and `Blocks.Nested.pairwise`, that nested live
  blocks are pairwise apart, and with `NestedList.end_le` it gives `NestedList.sep`, that blocks nested
  below `2 ^ 64` with no lent blocks satisfy `Blocks.Sep`; `Blocks.Nested.push` and `Blocks.Nested.pop` keep nesting, and
  `Blocks.calleeBase_eq` places a callee whose gap is not clamped.
-/

namespace Millipede

/-- What the oracle gives for one counted call. This is data: the semantics reads every field when
it places the callee's block. -/
structure Fill where
  /-- the distance from the caller's `below` down to the callee's base, before clamping -/
  gap : Nat
  /-- the callee block's initial byte at each offset from its base -/
  bytes : Nat → UInt8
  /-- the distance from the callee's base down to the callee's `below`, the address below which
  the callee's own callees place their blocks -/
  drop : Nat

instance : Inhabited Fill := ⟨⟨0, fun _ => 0, 0⟩⟩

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

/-- A heap with an empty block filled is the heap. -/
theorem initBlock_zero (fill : Fill) (heap : UInt64 → UInt8) (base : UInt64) :
    fill.initBlock heap base 0 = heap := by
  funext a; simp [Fill.initBlock]

/-! ## Activation blocks -/

/-- An activation's block. This is data: the semantics places it, reads its base for `block`, and
checks accesses against its bytes `[base, base + size)`. Callees of its activation are placed below
`below`, which lies at or below `base`. -/
structure Block where
  /-- the address of the block's first byte -/
  base : UInt64
  /-- the number of bytes in the block -/
  size : Nat
  /-- the address below which the activation's callees place their blocks -/
  below : UInt64
deriving Repr, DecidableEq, Inhabited

/-- The bound on a clamped gap. It is a constant, so every pass sees the same placement, and every
machine gap lies below it. -/
def gapCap : Nat := 2 ^ 64

/-- The oracle whose every fill has gap 0, zero bytes and drop 0. -/
def StackOracle.zero : StackOracle := fun _ => default

/-- The block state of a run. This is data: the run's oracle, which never changes, the number of
counted calls so far, the running activation's block, the blocks of the suspended activations,
innermost first, and the lent blocks, which never change. -/
structure Blocks where
  /-- the run's stack oracle -/
  oracle : StackOracle
  /-- the number of calls of the program's own functions so far -/
  calls : Nat
  /-- the running activation's block -/
  cur : Block
  /-- the suspended activations' blocks, innermost first -/
  saved : List Block
  /-- ranges another program lends for the whole run, outside the activation blocks -/
  lent : List Block

/-- What a run starts from. This is data: the stack oracle, the initial bytes of memory, which
include the root block's, and the root activation's block. -/
structure Start where
  /-- the run's stack oracle -/
  oracle : StackOracle
  /-- the initial heap -/
  heap : UInt64 → UInt8
  /-- the root activation's block -/
  root : Block

/-- The block state at the start of a run: no calls, only the root's block and no lent blocks. -/
def Blocks.start (st : Start) : Blocks := ⟨st.oracle, 0, st.root, [], []⟩

/-- The base of the block of a callee with `own` bytes of data, called next. -/
def Blocks.calleeBase (b : Blocks) (own : Nat) : UInt64 :=
  (b.oracle b.calls).calleeBase b.cur.below own gapCap

/-- The heap once a callee with `own` bytes of data, called next, has its block filled. -/
def Blocks.enterHeap (b : Blocks) (heap : UInt64 → UInt8) (own : Nat) : UInt64 → UInt8 :=
  (b.oracle b.calls).initBlock heap (b.calleeBase own) own

/-- The block state after a call of a function with `own` bytes of data. The callee's `below` is
its base less the fill's drop. -/
def Blocks.push (b : Blocks) (own : Nat) : Blocks :=
  { b with calls := b.calls + 1,
           cur := ⟨b.calleeBase own, own, b.calleeBase own - UInt64.ofNat (b.oracle b.calls).drop⟩,
           saved := b.cur :: b.saved }

/-- The block state after a return. With no suspended block it is unchanged. -/
def Blocks.pop (b : Blocks) : Blocks :=
  match b.saved with
  | [] => b
  | c :: cs => { b with cur := c, saved := cs }

/-- The live blocks, innermost first. -/
def Blocks.live (b : Blocks) : List Block := b.cur :: b.saved

/-- The blocks a run may access: the live blocks, then the lent ones. -/
def Blocks.reach (b : Blocks) : List Block := b.live ++ b.lent

/-- A live block is reachable. -/
theorem Blocks.mem_reach_of_live {b : Blocks} {blk : Block} (h : blk ∈ b.live) : blk ∈ b.reach :=
  List.mem_append_left _ h

/-- The running block is reachable. -/
theorem Blocks.cur_mem_reach (b : Blocks) : b.cur ∈ b.reach := b.mem_reach_of_live List.mem_cons_self

/-- A call puts the callee's block in front of the reachable blocks. -/
theorem Blocks.reach_push (b : Blocks) (own : Nat) : (b.push own).reach = (b.push own).cur :: b.reach := rfl

@[simp] theorem Blocks.lent_push (b : Blocks) (own : Nat) : (b.push own).lent = b.lent := rfl

@[simp] theorem Blocks.lent_pop (b : Blocks) : b.pop.lent = b.lent := by
  unfold Blocks.pop; split <;> rfl

@[simp] theorem Blocks.lent_start (st : Start) : (Blocks.start st).lent = [] := rfl

/-- The outermost live block, which is the root's in every run. -/
def Blocks.bottom (b : Blocks) : Block := b.saved.getLast?.getD b.cur

/-- A callee with no data leaves the heap unchanged. -/
theorem Blocks.enterHeap_zero (b : Blocks) (heap : UInt64 → UInt8) : b.enterHeap heap 0 = heap :=
  initBlock_zero _ _ _

/-- A call keeps the outermost block. -/
@[simp] theorem Blocks.bottom_push (b : Blocks) (own : Nat) : (b.push own).bottom = b.bottom := by
  cases h : b.saved <;> simp_all [Blocks.push, Blocks.bottom, List.getLast?_cons]

/-- A return keeps the outermost block. -/
@[simp] theorem Blocks.bottom_pop (b : Blocks) : b.pop.bottom = b.bottom := by
  rcases b with ⟨o, n, c, _ | ⟨d, ds⟩, l⟩ <;> simp [Blocks.pop, Blocks.bottom, List.getLast?_cons]

@[simp] theorem Blocks.oracle_push (b : Blocks) (own : Nat) : (b.push own).oracle = b.oracle := rfl

@[simp] theorem Blocks.oracle_pop (b : Blocks) : b.pop.oracle = b.oracle := by
  unfold Blocks.pop; split <;> rfl

@[simp] theorem Blocks.oracle_start (st : Start) : (Blocks.start st).oracle = st.oracle := rfl

/-- The outermost block is live. -/
theorem Blocks.bottom_mem_live (b : Blocks) : b.bottom ∈ b.live := by
  rcases b with ⟨o, n, c, s, l⟩
  simp only [Blocks.bottom, Blocks.live]
  cases h : s.getLast? with
  | none => simp
  | some x => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)

/-! ## Nested blocks

The semantics does not keep blocks apart: a gap of `2 ^ 64` places a callee's block at its caller's
own base, and a gap above the caller's base wraps. A run whose blocks lie in a stack keeps them
apart, and the machine's run is such a run, so the backend proves `Blocks.Nested` of the blocks it
relates and a pass that needs disjoint blocks cites `Blocks.Nested.pairwise`. -/

/-- Two blocks' bytes do not overlap. -/
def Block.Apart (x y : Block) : Prop :=
  x.base.toNat + x.size ≤ y.base.toNat ∨ y.base.toNat + y.size ≤ x.base.toNat

/-- Live blocks, innermost first, nested in a stack that occupies the addresses `[lo, hi)`. Each
block has its `below` at or above `lo` and at or below its base, and ends at or below the `below` of
the block after it, its caller's; the last block, the root's, ends at or below `hi`. -/
def NestedList (lo hi : Nat) : List Block → Prop
  | [] => True
  | [root] => root.below.toNat ≤ root.base.toNat ∧ lo ≤ root.below.toNat ∧ root.base.toNat + root.size ≤ hi
  | inner :: outer :: rest => inner.below.toNat ≤ inner.base.toNat ∧ lo ≤ inner.below.toNat ∧
      inner.base.toNat + inner.size ≤ outer.below.toNat ∧ NestedList lo hi (outer :: rest)

/-- The live blocks of a block state are nested in a stack that occupies `[lo, hi)`. -/
def Blocks.Nested (b : Blocks) (lo hi : Nat) : Prop := NestedList lo hi b.live

/-- Every reachable block is apart from every other one and ends below `2 ^ 64`, so no block wraps
around the address space. The lowering needs this of every state it runs from. -/
def Blocks.Sep (b : Blocks) : Prop :=
  b.reach.Pairwise Block.Apart ∧ ∀ blk ∈ b.reach, blk.base.toNat + blk.size < 2 ^ 64

/-- The first block of a nested list has its `below` at or below its base. -/
theorem NestedList.head_below {lo hi : Nat} {x : Block} :
    ∀ {l : List Block}, NestedList lo hi (x :: l) → x.below.toNat ≤ x.base.toNat
  | [], h => h.1
  | _ :: _, h => h.1

/-- Every block of a nested list ends at or below `hi`. Each block but the root ends at or below
the next one's `below`, which lies at or below that block's base. -/
theorem NestedList.end_le {lo hi : Nat} : ∀ {l : List Block}, NestedList lo hi l →
    ∀ y ∈ l, y.base.toNat + y.size ≤ hi
  | [], _, _, hy => by cases hy
  | [root], h, y, hy => by
    simp only [List.mem_singleton] at hy; subst hy; exact h.2.2
  | x :: x2 :: rest, h, y, hy => by
    obtain ⟨-, -, hx2, h'⟩ := h
    have hb := NestedList.head_below h'
    have he := NestedList.end_le h' x2 (List.mem_cons_self ..)
    rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · exact NestedList.end_le h' y hy

/-- A block that starts at or above `lo` and ends at or below the `below` of the first block of a
nested list is apart from every block of the list, since every block of the list starts at or
above its own `below`, and each but the root ends at or below the next one's `below`. -/
theorem NestedList.apart {lo hi : Nat} {z : Block} (hz : lo ≤ z.base.toNat) :
    ∀ {l : List Block}, NestedList lo hi l → (∀ x ∈ l.head?, z.base.toNat + z.size ≤ x.below.toNat) →
      ∀ y ∈ l, z.Apart y
  | [], _, _, _, hy => by cases hy
  | [root], h, hb, y, hy => by
    simp only [List.mem_singleton] at hy; subst hy
    have := hb y rfl; exact .inl (by have := h.1; omega)
  | x :: x2 :: rest, h, hb, y, hy => by
    obtain ⟨hxb, -, hx2, h'⟩ := h
    have hzx : z.base.toNat + z.size ≤ x.base.toNat := by
      have := hb x rfl; omega
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl hzx
    · exact NestedList.apart hz h' (fun x' hx' => by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx'; subst hx'; omega) y hy

/-- The blocks of a nested list are pairwise apart. -/
theorem NestedList.pairwise {lo hi : Nat} : ∀ {l : List Block}, NestedList lo hi l → l.Pairwise Block.Apart
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: x2 :: rest, h => by
    obtain ⟨hxb, hlo, hx2, h'⟩ := h
    refine List.Pairwise.cons (fun y hy => NestedList.apart (by omega) h' (fun x' hx' => ?_) y hy)
      (NestedList.pairwise h')
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx'; subst hx'; exact hx2

/-- Blocks nested in a stack that ends at or below `2 ^ 64`, with no lent blocks, are separate. -/
theorem NestedList.sep {lo hi : Nat} {b : Blocks} (h : NestedList lo hi b.live) (hhi : hi < 2 ^ 64)
    (hlent : b.lent = []) : b.Sep := by
  have hreach : b.reach = b.live := by simp [Blocks.reach, hlent]
  rw [Blocks.Sep, hreach]
  exact ⟨NestedList.pairwise h, fun y hy => Nat.lt_of_le_of_lt (NestedList.end_le h y hy) hhi⟩

/-- The live blocks of a nested block state are pairwise apart, so a store into one of them
leaves every other one unchanged. -/
theorem Blocks.Nested.pairwise {b : Blocks} {lo hi : Nat} (h : b.Nested lo hi) : b.live.Pairwise Block.Apart :=
  NestedList.pairwise h

/-- A return keeps the blocks nested, since it drops the innermost one. -/
theorem Blocks.Nested.pop {b : Blocks} {lo hi : Nat} (h : b.Nested lo hi) : b.pop.Nested lo hi := by
  rcases b with ⟨o, n, c, _ | ⟨d, ds⟩, l⟩
  · exact h
  · exact h.2.2.2

/-- A call keeps the blocks nested when the callee's `below` lies at or above `lo` and at or below
its base, and its block ends at or below its caller's `below`, as the machine places it. -/
theorem Blocks.Nested.push {b : Blocks} {lo hi own : Nat} (h : b.Nested lo hi)
    (hbelow : (b.calleeBase own - UInt64.ofNat (b.oracle b.calls).drop).toNat ≤ (b.calleeBase own).toNat)
    (hlo : lo ≤ (b.calleeBase own - UInt64.ofNat (b.oracle b.calls).drop).toNat)
    (hend : (b.calleeBase own).toNat + own ≤ b.cur.below.toNat) :
    (b.push own).Nested lo hi :=
  ⟨hbelow, hlo, hend, h⟩

/-- A gap between the callee's own data size and `2 ^ 64` is not clamped, so the callee's block
starts that gap below its caller's `below`. -/
theorem Blocks.calleeBase_eq (b : Blocks) {own : Nat} (hown : own ≤ (b.oracle b.calls).gap)
    (hcap : (b.oracle b.calls).gap ≤ gapCap) :
    b.calleeBase own = b.cur.below - UInt64.ofNat (b.oracle b.calls).gap := by
  simp only [Blocks.calleeBase, Fill.calleeBase, clampGap_eq hown hcap]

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
