module

public import Millipede.Core.Memory
public import Millipede.Core.World
public import Millipede.Backend.SelRuns

/-!
# Target-generic Hoare stepping and frame-effect algebra

`MachModel` exposes the step function, safety invariant, register, memory, undefinedness, world,
and exit-status projections shared by every machine model. `BoundedRun` records multi-step
execution under `MachModel.safe`, `MemFrame` tracks untouched memory regions, bytes, and
undefinedness marks outside a modified address set, `PureRun` pairs `BoundedRun` with an explicit
register, memory, and undefinedness `Footprint`, and `Hoare` lifts `PureRun` into a composable
Hoare logic with `Hoare.seq`, `Hoare.frame`, `Hoare.widen`, and `Hoare.forRange`.

For instruction-selection proofs over `SelTarget`, `StraightRun` and `StraightHoare` package
`SelTarget.Straight` with a `SelFootprint` of written registers and frame words, and `SpRun` and
`SpHoare` package `SelTarget.RunsIn` with an `SpFrame` combining stack-pointer bounds and write
footprints.
-/

namespace Millipede.Backend

/-! ## Machine interface and bounded runs -/

/-- Minimal machine interface for Hoare-style symbolic stepping and frame reasoning. This is
data. -/
public structure MachModel where
  /-- machine register identifier type -/
  Reg : Type
  /-- register value type -/
  Val : Type
  /-- machine state type -/
  State : Type
  /-- single machine step function -/
  step : State → Option State
  /-- safety invariant preserved at every intermediate step -/
  safe : State → Prop
  /-- register file projection -/
  regs : State → Reg → Option Val
  /-- byte-addressed memory projection -/
  mem : State → Memory
  /-- byte undefinedness map projection -/
  undef : State → Nat → Bool
  /-- external event log projection -/
  world : State → World
  /-- process exit status projection -/
  exitStatus : State → Option Nat

/-- Iterates `step` for `steps` steps, returning `none` if any step fails. -/
@[expose]
public def runSteps {State : Type} (step : State → Option State) : Nat → State → Option State
  | 0, state => some state
  | steps + 1, state => (step state).bind (runSteps step steps)

/-- Iterated stepping splits additively across step counts. -/
private theorem runSteps_add {State : Type} (step : State → Option State) (first second : Nat)
    (state : State) :
    runSteps step (first + second) state =
      (runSteps step first state).bind (runSteps step second) := by
  induction first generalizing state with
  | zero => simp [runSteps]
  | succ first ih =>
    rw [Nat.succ_add]
    simp only [runSteps]
    cases step state <;> simp [ih]

/-- Evidence that `runSteps m.step steps src` reaches `dst` while every intermediate state satisfies
`m.safe`. This is proof-only evidence. -/
public structure BoundedRun (m : MachModel) (steps : Nat) (src dst : m.State) : Prop where
  /-- `steps` iterations of `m.step` reach `dst` from `src` -/
  ran : runSteps m.step steps src = some dst
  /-- every prefix state at `k ≤ steps` satisfies `m.safe` -/
  safeAt : ∀ k mid, k ≤ steps → runSteps m.step k src = some mid → m.safe mid

/-- Zero steps leave any safe state in place. -/
private theorem BoundedRun.refl {m : MachModel} {state : m.State} (hsafe : m.safe state) :
    BoundedRun m 0 state state :=
  ⟨rfl, fun k mid hk hrun => by
    cases Nat.le_zero.mp hk
    cases hrun
    exact hsafe⟩

/-- One step between two safe states forms a 1-step `BoundedRun`. -/
public theorem BoundedRun.single {m : MachModel} {src dst : m.State} (hsrc : m.safe src)
    (hstep : m.step src = some dst) (hdst : m.safe dst) : BoundedRun m 1 src dst := by
  refine ⟨by simp [runSteps, hstep], fun k mid hk hrun => ?_⟩
  cases k with
  | zero =>
    cases hrun
    exact hsrc
  | succ k =>
    cases Nat.le_zero.mp (Nat.le_of_succ_le_succ hk)
    simp only [runSteps, hstep, Option.bind_some, Option.some.injEq] at hrun
    rw [← hrun]
    exact hdst

/-- Sequential `BoundedRun` segments compose additively in step count. -/
public theorem BoundedRun.trans {m : MachModel} {first second : Nat} {src mid dst : m.State}
    (h1 : BoundedRun m first src mid) (h2 : BoundedRun m second mid dst) :
    BoundedRun m (first + second) src dst := by
  refine ⟨by rw [runSteps_add, h1.ran, Option.bind_some, h2.ran], fun k state hk hrun => ?_⟩
  by_cases hle : k ≤ first
  · exact h1.safeAt k state hle hrun
  · have hsplit : k = first + (k - first) := by omega
    rw [hsplit, runSteps_add, h1.ran, Option.bind_some] at hrun
    exact h2.safeAt (k - first) state (by omega) hrun

/-! ## Memory frames and footprints -/

/-- Predicate selecting addresses in the half-open byte interval `[lo, hi)`. -/
public abbrev InSpan (lo hi addr : Nat) : Prop :=
  lo ≤ addr ∧ addr < hi

/-- Evidence that `dst` shares memory regions with `src` and agrees on bytes and undefinedness
outside `modMem`. This is proof-only evidence. -/
public structure MemFrame (m : MachModel) (src dst : m.State) (modMem : Nat → Prop) : Prop where
  /-- accessible memory regions are unchanged -/
  regions : (m.mem dst).regions = (m.mem src).regions
  /-- memory bytes outside `modMem` are unchanged -/
  bytes : ∀ addr, ¬modMem addr → (m.mem dst).bytes addr = (m.mem src).bytes addr
  /-- undefinedness marks outside `modMem` are unchanged -/
  undef : ∀ addr, ¬modMem addr → m.undef dst addr = m.undef src addr

/-- Every state agrees with itself outside any address set. -/
private theorem MemFrame.refl (m : MachModel) (state : m.State) (modMem : Nat → Prop) :
    MemFrame m state state modMem :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `MemFrame` composes transitively over the same modified address set. -/
public theorem MemFrame.trans {m : MachModel} {a b c : m.State} {modMem : Nat → Prop}
    (h1 : MemFrame m a b modMem) (h2 : MemFrame m b c modMem) : MemFrame m a c modMem :=
  ⟨h2.regions.trans h1.regions, fun addr h => (h2.bytes addr h).trans (h1.bytes addr h),
    fun addr h => (h2.undef addr h).trans (h1.undef addr h)⟩

/-- `MemFrame` weakens to any enclosing modified address set. -/
public theorem MemFrame.weaken {m : MachModel} {src dst : m.State} {mod₁ mod₂ : Nat → Prop}
    (hf : MemFrame m src dst mod₁) (hsub : ∀ addr, mod₁ addr → mod₂ addr) :
    MemFrame m src dst mod₂ :=
  ⟨hf.regions, fun addr h => hf.bytes addr (fun h1 => h (hsub addr h1)), fun addr h =>
    hf.undef addr (fun h1 => h (hsub addr h1))⟩

/-- `MemFrame` weakens between half-open spans when `[lo₁, hi₁) ⊆ [lo₂, hi₂)`. -/
public theorem MemFrame.weakenSpan {m : MachModel} {src dst : m.State} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (hf : MemFrame m src dst (InSpan lo₁ hi₁)) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    MemFrame m src dst (InSpan lo₂ hi₂) :=
  hf.weaken fun _ ⟨h1, h2⟩ => ⟨Nat.le_trans hlo h1, Nat.lt_of_lt_of_le h2 hhi⟩

/-- `MemFrame` preserves byte-range writability. -/
public theorem MemFrame.writable {m : MachModel} {src dst : m.State} {modMem : Nat → Prop}
    (hf : MemFrame m src dst modMem) {addr count : Nat}
    (hw : (m.mem src).writable addr count = true) : (m.mem dst).writable addr count = true := by
  rw [(SelTarget.access_of_regions hf.regions addr count).2]
  exact hw

/-- `MemFrame` preserves byte-range readability. -/
public theorem MemFrame.readable {m : MachModel} {src dst : m.State} {modMem : Nat → Prop}
    (hf : MemFrame m src dst modMem) {addr count : Nat}
    (hr : (m.mem src).readable addr count = true) : (m.mem dst).readable addr count = true := by
  rw [(SelTarget.access_of_regions hf.regions addr count).1]
  exact hr

/-- Reading a byte slice disjoint from `modMem` returns identical bytes across `MemFrame`. -/
public theorem MemFrame.readBytes_apart {m : MachModel} {src dst : m.State} {modMem : Nat → Prop}
    (hf : MemFrame m src dst modMem) {addr count : Nat}
    (hapart : ∀ i, i < count → ¬modMem (addr + i)) :
    (m.mem dst).readBytes addr count = (m.mem src).readBytes addr count :=
  List.map_congr_left fun i hi => hf.bytes (addr + i) (hapart i (List.mem_range.mp hi))

/-- Writing `count` bytes via `writeNat` and marking them defined satisfies `MemFrame` on
`InSpan addr (addr + count)`. -/
public theorem MemFrame.of_writeNat {m : MachModel} {src dst : m.State} {addr count val : Nat}
    (hmem : m.mem dst = (m.mem src).writeNat addr count val)
    (hundef : ∀ a, m.undef dst a = if addr ≤ a ∧ a < addr + count then false else m.undef src a) :
    MemFrame m src dst (InSpan addr (addr + count)) :=
  ⟨by
    rw [hmem]
    rfl, fun a ha => by
    rw [hmem]
    exact
      SelTarget.writeNat_bytes_apart (m.mem src) val
        (by
          unfold InSpan at ha
          omega),
    fun a ha => by
    rw [hundef a]
    simp [ha]⟩

/-- Explicit footprint of registers, memory addresses, and undefinedness clobbers that a pure
machine segment may modify. This is data. -/
public structure Footprint (Reg : Type) where
  /-- registers that the segment may overwrite -/
  modRegs : Reg → Prop
  /-- memory addresses whose bytes or undefinedness marks may change -/
  modMem : Nat → Prop
  /-- addresses that the segment may mark undefined -/
  clobberUndef : Nat → Prop

/-- Footprint modifying only a single register. -/
@[expose]
public def Footprint.reg {Reg : Type} (r : Reg) : Footprint Reg :=
  ⟨(· = r), fun _ => False, fun _ => False⟩

/-- Footprint modifying only memory and clearing undefinedness inside `modMem`. -/
@[expose]
public def Footprint.mem {Reg : Type} (modMem : Nat → Prop) : Footprint Reg :=
  ⟨fun _ => False, modMem, fun _ => False⟩

/-- Inclusion relation between footprints. This is proof-only evidence. -/
public structure Footprint.Sub {Reg : Type} (fp₁ fp₂ : Footprint Reg) : Prop where
  /-- every modified register of `fp₁` lies in `fp₂` -/
  regs : ∀ r, fp₁.modRegs r → fp₂.modRegs r
  /-- every modified memory address of `fp₁` lies in `fp₂` -/
  mem : ∀ a, fp₁.modMem a → fp₂.modMem a
  /-- every clobbered undefinedness address of `fp₁` lies in `fp₂` -/
  clobber : ∀ a, fp₁.clobberUndef a → fp₂.clobberUndef a

/-- `Footprint.reg dst` is contained in any footprint whose `modRegs` includes `dst`. -/
public theorem Footprint.sub_reg {Reg : Type} {fp : Footprint Reg} {dst : Reg}
    (hdst : fp.modRegs dst) : (Footprint.reg dst).Sub fp :=
  ⟨fun _ hr => by rwa [hr], fun _ h => False.elim h, fun _ h => False.elim h⟩

/-- `Footprint.mem mod₁` is contained in any footprint whose `modMem` covers `mod₁`. -/
public theorem Footprint.sub_mem {Reg : Type} {fp : Footprint Reg} {mod₁ : Nat → Prop}
    (hmem : ∀ a, mod₁ a → fp.modMem a) : (Footprint.mem mod₁).Sub fp :=
  ⟨fun _ h => False.elim h, hmem, fun _ h => False.elim h⟩

/-! ## Pure Hoare runs and composable Hoare triples -/

/-- Evidence that `m` executes `steps` steps from `src` to `dst` under invariant `m.safe`,
modifying only `fp` while preserving `world` and `exitStatus`. This is proof-only evidence. -/
public structure PureRun (m : MachModel) (fp : Footprint m.Reg) (steps : Nat) (src dst : m.State) :
    Prop where
  /-- bounded multi-step run keeping `m.safe` at every intermediate state -/
  run : BoundedRun m steps src dst
  /-- registers outside `fp.modRegs` are unchanged -/
  regs : ∀ r, ¬fp.modRegs r → m.regs dst r = m.regs src r
  /-- memory and undefinedness outside `fp.modMem` are unchanged -/
  mem : MemFrame m src dst fp.modMem
  /-- defined bytes outside `fp.clobberUndef` remain defined -/
  undefPres : ∀ addr, ¬fp.clobberUndef addr → m.undef src addr = false → m.undef dst addr = false
  /-- external event log is unchanged -/
  world : m.world dst = m.world src
  /-- exit status is unchanged -/
  exitStatus : m.exitStatus dst = m.exitStatus src

/-- Zero steps from a safe state form a `PureRun` for any footprint. -/
private theorem PureRun.refl {m : MachModel} (fp : Footprint m.Reg) {state : m.State}
    (hsafe : m.safe state) : PureRun m fp 0 state state :=
  ⟨BoundedRun.refl hsafe, fun _ _ => rfl, MemFrame.refl m state fp.modMem, fun _ _ h => h, rfl, rfl⟩

/-- Weakens the footprint of a `PureRun` to an enclosing footprint. -/
public theorem PureRun.weaken {m : MachModel} {fp₁ fp₂ : Footprint m.Reg} {steps : Nat}
    {src dst : m.State} (h : PureRun m fp₁ steps src dst) (hsub : fp₁.Sub fp₂) :
    PureRun m fp₂ steps src dst :=
  ⟨h.run, fun r hr => h.regs r (fun h1 => hr (hsub.regs r h1)), h.mem.weaken hsub.mem, fun a ha =>
    h.undefPres a (fun h1 => ha (hsub.clobber a h1)), h.world, h.exitStatus⟩

/-- Composes two sequential `PureRun` segments sharing the same footprint. -/
public theorem PureRun.seqSame {m : MachModel} {fp : Footprint m.Reg} {n₁ n₂ : Nat}
    {src mid dst : m.State} (h1 : PureRun m fp n₁ src mid) (h2 : PureRun m fp n₂ mid dst) :
    PureRun m fp (n₁ + n₂) src dst :=
  ⟨h1.run.trans h2.run, fun r hr => (h2.regs r hr).trans (h1.regs r hr), h1.mem.trans h2.mem,
    fun a ha hdef => h2.undefPres a ha (h1.undefPres a ha hdef), h2.world.trans h1.world,
    h2.exitStatus.trans h1.exitStatus⟩

/-- Hoare triple stating that from any `src` satisfying `pre`, `m` executes `steps` steps inside
`m.safe`, modifies only `fp`, and reaches a `dst` satisfying `post`. -/
public abbrev Hoare (m : MachModel) (fp : Footprint m.Reg) (steps : Nat)
    (pre post : m.State → Prop) : Prop :=
  ∀ src, pre src → ∃ dst, PureRun m fp steps src dst ∧ post dst

/-- Weakens the footprint of a `Hoare` triple to an enclosing footprint. -/
public theorem Hoare.widen {m : MachModel} {fp₁ fp₂ : Footprint m.Reg} {steps : Nat}
    {pre post : m.State → Prop} (h : Hoare m fp₁ steps pre post) (hsub : fp₁.Sub fp₂) :
    Hoare m fp₂ steps pre post := fun src hpre =>
  let ⟨dst, hrun, hpost⟩ := h src hpre
  ⟨dst, hrun.weaken hsub, hpost⟩

/-- Strengthens the precondition of a `Hoare` triple. -/
public theorem Hoare.pre {m : MachModel} {fp : Footprint m.Reg} {steps : Nat}
    {pre₁ pre₂ post : m.State → Prop} (h : Hoare m fp steps pre₁ post)
    (hpre : ∀ s, pre₂ s → pre₁ s) : Hoare m fp steps pre₂ post := fun src h2 => h src (hpre src h2)

/-- Weakens the postcondition of a `Hoare` triple. -/
public theorem Hoare.post {m : MachModel} {fp : Footprint m.Reg} {steps : Nat}
    {pre post₁ post₂ : m.State → Prop} (h : Hoare m fp steps pre post₁)
    (hpost : ∀ s, post₁ s → post₂ s) : Hoare m fp steps pre post₂ := fun src hpre =>
  let ⟨dst, hrun, h1⟩ := h src hpre
  ⟨dst, hrun, hpost dst h1⟩

/-- Composes two sequential `Hoare` triples sharing the same footprint. -/
public theorem Hoare.seq {m : MachModel} {fp : Footprint m.Reg} {n₁ n₂ : Nat}
    {pre mid post : m.State → Prop} (h1 : Hoare m fp n₁ pre mid) (h2 : Hoare m fp n₂ mid post) :
    Hoare m fp (n₁ + n₂) pre post := fun src hpre =>
  let ⟨mState, r1, hmid⟩ := h1 src hpre
  let ⟨dst, r2, hpost⟩ := h2 mState hmid
  ⟨dst, r1.seqSame r2, hpost⟩

/-- Conjoins any predicate preserved by `PureRun m fp steps` onto a `Hoare` triple. -/
public theorem Hoare.frame {m : MachModel} {fp : Footprint m.Reg} {steps : Nat}
    {pre post frame : m.State → Prop} (h : Hoare m fp steps pre post)
    (hframe : ∀ src dst, PureRun m fp steps src dst → frame src → frame dst) :
    Hoare m fp steps (fun s => pre s ∧ frame s) (fun s => post s ∧ frame s) := fun src ⟨hp, hf⟩ =>
  let ⟨dst, hrun, hq⟩ := h src hp
  ⟨dst, hrun, hq, hframe src dst hrun hf⟩

/-- Composes `count` consecutive loop iterations of a `Hoare` triple under a shared footprint and
indexed invariant. -/
public theorem Hoare.forRange {m : MachModel} {fp : Footprint m.Reg} {stepLen : Nat}
    {inv : Nat → m.State → Prop} (count : Nat)
    (hstep : ∀ i, i < count → Hoare m fp stepLen (inv i) (inv (i + 1))) :
    Hoare m fp (count * stepLen) (fun s => m.safe s ∧ inv 0 s) (inv count) := by
  induction count with
  | zero =>
    intro src ⟨hsafe, h0⟩
    exact ⟨src, by simpa using PureRun.refl fp hsafe, h0⟩
  | succ count ih =>
    intro src hinit
    obtain ⟨mid, rPrev, hmid⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)) src hinit
    obtain ⟨final, rNext, hfinal⟩ := hstep count (Nat.lt_succ_self count) mid hmid
    refine ⟨final, ?_, hfinal⟩
    rw [Nat.succ_mul]
    exact rPrev.seqSame rNext

/-! ## Target-generic code-list Hoare runs (`StraightRun`, `StraightHoare`, `SpRun`, `SpHoare`) -/

/-- Explicit list of registers and frame word addresses modified by a selected instruction
sequence. This is data. -/
public structure SelFootprint (R : Type) where
  /-- registers that may be modified -/
  regs : List R
  /-- frame word addresses that may be modified -/
  words : List Nat

/-- Empty selection footprint writing no registers and no frame words. -/
@[expose]
public def SelFootprint.empty {R : Type} : SelFootprint R :=
  ⟨[], []⟩

/-- Selection footprint writing only a single register. -/
@[expose]
public def SelFootprint.reg {R : Type} (r : R) : SelFootprint R :=
  ⟨[r], []⟩

/-- Selection footprint writing a list of registers and no memory. -/
@[expose]
public def SelFootprint.ofRegs {R : Type} (rs : List R) : SelFootprint R :=
  ⟨rs, []⟩

/-- Selection footprint writing only a single frame word address. -/
@[expose]
public def SelFootprint.word {R : Type} (addr : Nat) : SelFootprint R :=
  ⟨[], [addr]⟩

/-- Concatenates two selection footprints. -/
@[expose]
public def SelFootprint.append {R : Type} (a b : SelFootprint R) : SelFootprint R :=
  ⟨a.regs ++ b.regs, a.words ++ b.words⟩

/-- Inclusion between selection footprints. This is proof-only evidence. -/
public structure SelFootprint.Sub {R : Type} (a b : SelFootprint R) : Prop where
  /-- every modified register of `a` appears in `b` -/
  regs : ∀ r ∈ a.regs, r ∈ b.regs
  /-- every modified word address of `a` appears in `b` -/
  words : ∀ w ∈ a.words, w ∈ b.words

/-- Evidence that `code` executes straight-line on `t` from `src` to `dst` while modifying only
the registers and frame words in `fp`. This is proof-only evidence. -/
public structure StraightRun (t : SelTarget) (code : List t.Instr) (fp : SelFootprint t.Reg)
    (src dst : t.State) : Prop where
  /-- every instruction in `code` is plain, runs, and preserves `t.sp` -/
  straight : t.Straight code src dst
  /-- only registers in `fp.regs` and words in `fp.words` are modified -/
  writes : t.Writes fp.regs fp.words src dst

/-- Empty straight-line code leaves any state unchanged. -/
public theorem StraightRun.refl (t : SelTarget) (state : t.State) :
    StraightRun t [] .empty state state :=
  ⟨.nil state, SelTarget.Writes.refl state⟩

/-- Sequential straight-line runs compose by concatenating code and footprints. -/
public theorem StraightRun.append {t : SelTarget} {c1 c2 : List t.Instr}
    {fp1 fp2 : SelFootprint t.Reg} {src mid dst : t.State} (h1 : StraightRun t c1 fp1 src mid)
    (h2 : StraightRun t c2 fp2 mid dst) : StraightRun t (c1 ++ c2) (fp1.append fp2) src dst :=
  ⟨h1.straight.append h2.straight, h1.writes.trans h2.writes⟩

/-- Weakens the write footprint of a `StraightRun`. -/
public theorem StraightRun.mono {t : SelTarget} {code : List t.Instr} {fp1 fp2 : SelFootprint t.Reg}
    {src dst : t.State} (h : StraightRun t code fp1 src dst) (hsub : fp1.Sub fp2) :
    StraightRun t code fp2 src dst :=
  ⟨h.straight, h.writes.mono hsub.regs hsub.words⟩

/-- Sequential straight-line runs sharing a footprint compose under the same footprint. -/
public theorem StraightRun.seqSame {t : SelTarget} {c1 c2 : List t.Instr} {fp : SelFootprint t.Reg}
    {src mid dst : t.State} (h1 : StraightRun t c1 fp src mid) (h2 : StraightRun t c2 fp mid dst) :
    StraightRun t (c1 ++ c2) fp src dst :=
  (h1.append h2).mono
    ⟨fun _ hr => (List.mem_append.mp hr).elim id id, fun _ hw => (List.mem_append.mp hw).elim id id⟩

/-- Any register outside `fp.regs` keeps its value across a `StraightRun`. -/
public theorem StraightRun.kept {t : SelTarget} {code : List t.Instr} {fp : SelFootprint t.Reg}
    {src dst : t.State} (h : StraightRun t code fp src dst) :
    ∀ r, r ∉ fp.regs → t.regs dst r = t.regs src r := fun r hr => h.writes.regs r hr

/-- Any register distinct from `d` keeps its value across a single-register `StraightRun`. -/
public theorem StraightRun.kept_reg {t : SelTarget} {code : List t.Instr} {d : t.Reg}
    {src dst : t.State} (h : StraightRun t code (.reg d) src dst) :
    ∀ r, r ≠ d → t.regs dst r = t.regs src r := fun r hne =>
  h.writes.regs r fun hm => hne (List.mem_singleton.mp hm)

/-- A `StraightRun` writing no memory preserves `t.srcValue` for any source whose register is
outside `fp.regs`. -/
public theorem StraightRun.srcValue_kept {t : SelTarget} {code : List t.Instr} {regs : List t.Reg}
    {src dst : t.State} (h : StraightRun t code (.ofRegs regs) src dst) :
    ∀ op,
      (∀ a, t.undef src a = false) →
        (∀ r, op = .loc (.reg r) → r ∉ regs) → t.srcValue dst op = t.srcValue src op := by
  intro op hdef hnot
  rcases op with (r | offset) | imm
  · exact h.writes.regs r (hnot r rfl)
  · have spEq : t.regs dst t.sp = t.regs src t.sp := h.straight.sp
    cases hsp : t.regs src t.sp with
    | none =>
      show (t.regs dst t.sp).bind _ = (t.regs src t.sp).bind _
      rw [spEq, hsp]
      rfl
    | some _ =>
      exact
        SelTarget.Writes.slot_apart h.writes
          ⟨_, spEq.trans hsp, hsp, hdef, by simp [SelFootprint.ofRegs]⟩
  · rfl

/-- A `StraightRun` preserves `SelTarget.InBody`. -/
public theorem StraightRun.inBody {t : SelTarget} {code : List t.Instr} {fp : SelFootprint t.Reg}
    {src dst : t.State} (h : StraightRun t code fp src dst) :
    ∀ {base : BitVec t.wordBits} {size : Nat}, t.InBody base size src → t.InBody base size dst :=
  fun body =>
  { body with
    sp := h.straight.sp.trans body.sp
    writable := (SelTarget.access_of_regions h.writes.regions _ _).2.trans body.writable
    defined := h.writes.defined body.defined }

/-- Hoare triple for straight-line selected code `code` modifying only `fp`. -/
public abbrev StraightHoare (t : SelTarget) (code : List t.Instr) (fp : SelFootprint t.Reg)
    (pre post : t.State → Prop) : Prop :=
  ∀ src, pre src → ∃ dst, StraightRun t code fp src dst ∧ post dst

/-- Conditional straight-line code `if cond then code else []` satisfies `StraightHoare` under the
true branch's footprint. -/
public theorem StraightHoare.ifCode {t : SelTarget} {cond : Bool} {code : List t.Instr}
    {fp : SelFootprint t.Reg} {pre post : t.State → Prop}
    (h : (cond = true → StraightHoare t code fp pre post) ∧ (cond = false → ∀ s, pre s → post s)) :
    StraightHoare t (if cond then code else []) fp pre post := by
  cases hc : cond
  · intro src hpre
    exact
      ⟨src,
        (StraightRun.refl t src).mono ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
        h.2 hc src hpre⟩
  · exact h.1 hc

/-- Stack-pointer interval and write footprint for a `RunsIn` segment. This is data. -/
public structure SpFrame (R : Type) where
  /-- lower bound on the stack pointer -/
  lo : Nat
  /-- upper bound on the stack pointer -/
  hi : Nat
  /-- registers that may be modified -/
  regs : List R
  /-- frame word addresses that may be modified -/
  words : List Nat

/-- Joins two `SpFrame` specifications by widening the stack-pointer interval and concatenating
footprints. -/
@[expose]
public def SpFrame.join {R : Type} (a b : SpFrame R) : SpFrame R :=
  ⟨min a.lo b.lo, max a.hi b.hi, a.regs ++ b.regs, a.words ++ b.words⟩

/-- Containment between `SpFrame` specifications. This is proof-only evidence. -/
public structure SpFrame.Sub {R : Type} (a b : SpFrame R) : Prop where
  /-- target lower bound is no higher than source lower bound -/
  lo : b.lo ≤ a.lo
  /-- target upper bound is no lower than source upper bound -/
  hi : a.hi ≤ b.hi
  /-- every modified register of `a` appears in `b` -/
  regs : ∀ r ∈ a.regs, r ∈ b.regs
  /-- every modified word address of `a` appears in `b` -/
  words : ∀ w ∈ a.words, w ∈ b.words

/-- Evidence that `code` executes via `t.RunsIn` within `sf`'s stack bounds while modifying only
`sf`'s registers and frame words. This is proof-only evidence. -/
public structure SpRun (t : SelTarget) (code : List t.Instr) (sf : SpFrame t.Reg)
    (src dst : t.State) : Prop where
  /-- every instruction runs with `t.sp` inside `[sf.lo, sf.hi]` -/
  runs : t.RunsIn sf.lo sf.hi code src dst
  /-- only registers in `sf.regs` and words in `sf.words` are modified -/
  writes : t.Writes sf.regs sf.words src dst

/-- Empty code leaves any in-bounds state unchanged. -/
public theorem SpRun.refl {t : SelTarget} {lo hi : Nat} {state : t.State}
    (hsp : t.SpIn lo hi state) : SpRun t [] ⟨lo, hi, [], []⟩ state state :=
  ⟨.nil state hsp, SelTarget.Writes.refl state⟩

/-- Lifts a `StraightRun` to an `SpRun` when the starting state satisfies `SpIn lo hi`. -/
public theorem SpRun.ofStraight {t : SelTarget} {code : List t.Instr} {fp : SelFootprint t.Reg}
    {src dst : t.State} (h : StraightRun t code fp src dst) :
    ∀ {lo hi : Nat}, t.SpIn lo hi src → SpRun t code ⟨lo, hi, fp.regs, fp.words⟩ src dst :=
  fun hsp => ⟨h.straight.runsIn hsp, h.writes⟩

/-- Weakens the stack bounds and write footprint of an `SpRun`. -/
public theorem SpRun.weaken {t : SelTarget} {code : List t.Instr} {f1 f2 : SpFrame t.Reg}
    {src dst : t.State} (h : SpRun t code f1 src dst) (hsub : f1.Sub f2) :
    SpRun t code f2 src dst :=
  ⟨h.runs.widen hsub.lo hsub.hi, h.writes.mono hsub.regs hsub.words⟩

/-- Composes two sequential `SpRun` segments, automatically widening both to `[min lo, max hi]`. -/
public theorem SpRun.append {t : SelTarget} {c1 c2 : List t.Instr} {f1 f2 : SpFrame t.Reg}
    {src mid dst : t.State} (h1 : SpRun t c1 f1 src mid) (h2 : SpRun t c2 f2 mid dst) :
    SpRun t (c1 ++ c2) (f1.join f2) src dst :=
  ⟨(h1.runs.widen (Nat.min_le_left ..) (Nat.le_max_left ..)).append
      (h2.runs.widen (Nat.min_le_right ..) (Nat.le_max_right ..)),
    h1.writes.trans h2.writes⟩

end Millipede.Backend
