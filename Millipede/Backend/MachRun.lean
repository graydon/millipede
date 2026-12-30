module

public import Millipede.Core.Memory
public import Millipede.Core.World
import Millipede.Backend.SelMem

/-!
# Target-generic Hoare stepping and frame-effect algebra

`MachModel` exposes the step function, safety invariant, register, memory, undefinedness, world,
and exit-status projections shared by every machine model. `BoundedRun` records multi-step
execution under `MachModel.safe`, `MemFrame` tracks untouched memory regions, bytes, and
undefinedness marks outside a modified address set, `PureRun` pairs `BoundedRun` with an explicit
register, memory, and undefinedness `Footprint`, and `Hoare` lifts `PureRun` into a composable
Hoare logic with `Hoare.seq`, `Hoare.frame`, `Hoare.widen`, and `Hoare.forRange`.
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

/-- Hoare triple for a pure machine segment: from any `src` satisfying `pre`, `m` executes `steps`
steps inside `m.safe`, modifying only `fp`, and reaches a `dst` satisfying `post`. -/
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

/-- Frame rule for `Hoare`: conjoins any predicate preserved by `PureRun m fp steps`. -/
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

end Millipede.Backend
