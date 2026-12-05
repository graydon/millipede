module

public import Millipede.Link.X64Abi

@[expose] public section

/-!
# The Lin semantics of a module

A module calls the functions it imports without knowing their code. Its open semantics `osem`
is Lin's, except that a call of an import runs the import's meaning in one step. The step writes
the meaning's result words to the caller's destination slots, takes the memory and the world from
the meaning's outcome, and charges the import's cost to the clock. A map `I` from function numbers
gives the imports, so a call of function `g` is a call of an import exactly when `I g` is some
meaning. In a module's view the imports are the functions numbered below the length of a list of
meanings, and in the program that several modules make together a module's imports are functions
of other modules, which can have any numbers.

The stack of a module's function is its frame plus the largest stack of the functions it calls,
where an import's stack is the constant `Imp.stack` declared with it. `needsOpen` computes it
function by function in the module's order, from the imports' constants, as `Lin.needs` does for
a whole program. `odepth_le` proves that every state of an open run from a function's entry has a
stack within the function's computed bound, the stack of an import that the state calls included,
and `needsOpen_split` that splitting a program into imports and the rest gives the whole
program's bounds when the imports' constants are their own bounds.

The open run of a module's entry function runs a reactor loop. `OMarks` states that the run
reaches a reactor-step boundary (`AtBoundary`) after each reactor step, with that step's events and
within a bound per step, and `ORuns` adds that the run never gets stuck, calls each import on its
precondition and stays within the given events. When each import extends the world's events on its precondition
(`ImpsExtend`), an open run whose calls of imports meet their preconditions only extends its events
(`CallsMeet.events`).
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- The Lin state at the entry of function `g` with frame `f`, heap `h`, world `w` and block state
`b`, called from outside the program, so that no activation is suspended. -/
def linEntry (g : Nat) (f : Frame) (h : Heap) (w : World) (b : Blocks) : State :=
  ⟨g, 0, f, [], h, w, 0, b⟩

/-- Heap `h` with the bytes of block `root` replaced by `bytes`, read at each offset from the
block's base. An export's open run starts from it, so the root block's initial bytes come from the
placement of the export's blocks, as a callee's come from the stack oracle. -/
def rootFill (h : Heap) (root : Millipede.Block) (bytes : Nat → UInt8) : Heap :=
  Millipede.Fill.initBlock ⟨0, bytes, 0⟩ h root.base root.size

/-- The bytes of block `root` in heap `h`, by offset from the block's base. -/
def rootBytes (h : Heap) (root : Millipede.Block) : Nat → UInt8 :=
  fun off => h (root.base + UInt64.ofNat off)

/-- Filling the root block with the bytes it already holds leaves the heap as it is, so the
machine's own heap is the heap of the placement that takes the root's bytes from it. -/
theorem rootFill_rootBytes (h : Heap) (root : Millipede.Block) : rootFill h root (rootBytes h root) = h := by
  funext a
  simp only [rootFill, Millipede.Fill.initBlock, rootBytes]
  split <;> grind

/-- Inside the root block, the filled heap holds the fill's bytes. -/
theorem rootFill_inside {h : Heap} {root : Millipede.Block} {bytes : Nat → UInt8} {a : UInt64}
    (ha : (a - root.base).toNat < root.size) : rootFill h root bytes a = bytes (a - root.base).toNat := by
  simp [rootFill, Millipede.Fill.initBlock, ha]

/-- The Lin call of function `g` of `P` from frame `f`, heap `h`, world `w` and block state `b` ends with outcome
`o` after ticks worth `clk`: it reaches either a halted world or `ret` of the function it entered,
with nothing suspended, and `o` holds the returned words, the heap and the world there. -/
def LinReturns (costModel : CostModel) (P : Lin.Prog) (oracle : Oracle) (g : Nat) (f : Frame)
    (h : Heap) (w : World) (b : Blocks) (o : Outcome) (clk : Nat) : Prop :=
  ∃ n s, (Lin.sem costModel P).run oracle (linEntry g f h w b) n = some s ∧ s.clock = clk ∧ s.mem = o.bytes ∧
    s.world = o.world ∧
    (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧
      fn.code[s.pc]? = some .ret ∧ o.rets = fn.ret.map (·.eval s.frame))

/-- A function a module imports, as its open semantics sees it: its meaning, its cost in clock
units as a function of the oracle, the argument words, the memory and the world at entry, and
its stack, counted as a Lin activation's stack is, its return address included.
Its precondition says which entries its meaning and cost describe: the open semantics runs the
meaning at every call, and what a call outside the precondition does is not the callee's. Its data
gives the ranges it may write and its shared ranges the ones it may only read, both from its
argument words, so that a caller can show that a call writes none of the ranges lent to the caller
only to read and that every byte a call lends lies in one of the caller's blocks. -/
structure Imp where
  mean : Meaning
  cost : Oracle → List UInt64 → Heap → World → Nat
  stack : Nat
  pre : Oracle → List UInt64 → Heap → World → Prop := fun _ _ _ _ => True
  /-- the address ranges the import may write, as a function of the argument words -/
  data : List UInt64 → List (UInt64 × Nat) := fun _ => []
  /-- the address ranges the import may only read, as a function of the argument words -/
  shared : List UInt64 → List (UInt64 × Nat) := fun _ => []

/-- A byte that a call of import `im` with argument words `vs` may write: one of its data ranges. -/
def Imp.Owned (im : Imp) (vs : List UInt64) (y : UInt64) : Prop :=
  ∃ r ∈ im.data vs, Memory.InRange r.1 r.2 y

/-- A byte that a call of import `im` with argument words `vs` lends it: one it may write or one of
its shared ranges. -/
def Imp.Lent (im : Imp) (vs : List UInt64) (y : UInt64) : Prop :=
  im.Owned vs y ∨ ∃ r ∈ im.shared vs, Memory.InRange r.1 r.2 y

/-- The bytes that a call of import `im` with argument words `vs` lends lie in blocks that the
block state `b` reaches, and no byte is both shared and owned (proof-only). -/
structure Imp.LendsIn (im : Imp) (vs : List UInt64) (b : Blocks) : Prop where
  /-- each lent byte lies in a reachable block -/
  inBlocks : ∀ y, im.Lent vs y → ∃ blk ∈ b.reach, Memory.InRange blk.base blk.size y
  /-- no shared byte is owned -/
  apart : ∀ y, (∃ r ∈ im.shared vs, Memory.InRange r.1 r.2 y) → ¬ im.Owned vs y

/-- Import `im` is lent no byte by any call. -/
def Imp.LendsNone (im : Imp) : Prop := ∀ vs y, ¬ im.Lent vs y

/-- A call that lends no byte lends bytes that lie in any blocks. -/
theorem Imp.LendsNone.lendsIn {im : Imp} (h : im.LendsNone) (vs : List UInt64) (b : Blocks) :
    im.LendsIn vs b :=
  ⟨fun y hy => absurd hy (h vs y), fun y hs ho => h vs y (.inl ho)⟩

/-- The imports of a program's open semantics by function number: function `g` is an import with
meaning `im` when the map gives `some im`, and a function of the program otherwise. -/
abbrev ImpMap := Nat → Option Imp

/-- The imports `I` as the functions numbered below `I.length`, as in a module's view. -/
@[coe] def Imp.ofList (I : List Imp) : ImpMap := fun g => I[g]?

instance : Coe (List Imp) ImpMap := ⟨Imp.ofList⟩

@[simp] theorem Imp.ofList_apply (I : List Imp) (g : Nat) : Imp.ofList I g = I[g]? := rfl

/-- The import called at state `s`, with the call's argument operands and destination slot, when
the instruction at `s` calls an import. -/
def impAt (P : Lin.Prog) (I : ImpMap) (s : State) : Option (Imp × List Operand × Nat) :=
  match P.funs[s.fn]? with
  | none => none
  | some fn =>
    match fn.code[s.pc]? with
    | some (.call g args d) => (I g).map fun im => (im, args, d)
    | _ => none

/-- The call of import `im` with argument operands `args` and destination `d` at state `s`, in one
step. The call counts as an entry of the stack oracle, as a hooked call of the lowering does, so the
fill at the call's count belongs to the import and the next own call reads the next fill. -/
def Imp.exec (im : Imp) (oracle : Oracle) (args : List Operand) (d : Nat) (s : State) :
    State :=
  let vs := args.map (Operand.eval s.frame)
  let o := im.mean oracle vs s.mem s.world
  { s with pc := s.pc + 1, frame := s.frame.writes d o.rets, mem := o.bytes, world := o.world,
           clock := s.clock + im.cost oracle vs s.mem s.world,
           blocks := { s.blocks with calls := s.blocks.calls + 1 } }

/-- One transition of the open semantics: a halted state stutters, a call of an import runs its
meaning, and every other state steps as in Lin. -/
def ostep (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s : State) :
    Option State :=
  if s.world.halted then some s
  else
    match impAt P I s with
    | some (im, args, d) => some (im.exec oracle args d s)
    | none => Lin.step costModel P oracle s

/-- An import whose meaning, bound and precondition read only the argument words of the locations
live at the entry of function `g` under the live sets `lvo`. -/
def Imp.ReadsLive (im : Imp) (lvo : Option RegAlloc.LiveSets) (g : Nat) : Prop :=
  ∀ oracle (vs vs' : List UInt64), (∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → vs.getD x 0 = vs'.getD x 0) →
    ∀ h w, im.mean oracle vs h w = im.mean oracle vs' h w ∧ im.cost oracle vs h w = im.cost oracle vs' h w ∧
      (im.pre oracle vs h w ↔ im.pre oracle vs' h w)

/-- The open semantics of program `P` with the imports `I`. -/
abbrev osem (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) : Sem where
  State := State
  step oracle s := ostep costModel P I oracle s
  events s := s.world.events
  clock s := s.clock

/-- The open run of a halted state stays at that state. -/
theorem ostep_run_halted {costModel : CostModel} {oracle : Oracle} {P : Lin.Prog} {I : ImpMap}
    {s : State} (hh : s.world.halted = true) :
    ∀ n, (osem costModel P I).run oracle s n = some s
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ]
    show (ostep costModel P I oracle s).bind _ = _
    simp only [ostep, hh, ite_true, Option.bind_some]
    exact ostep_run_halted hh n

/-- The open call of function `g` of `P` with the imports `I` from frame `f`, heap `h` and world `w`
ends with outcome `o` after ticks worth `clk`, as `LinReturns` says of a Lin call. -/
def OReturns (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (g : Nat)
    (f : Frame) (h : Heap) (w : World) (b : Blocks) (o : Outcome) (clk : Nat) : Prop :=
  ∃ n s, (osem costModel P I).run oracle (linEntry g f h w b) n = some s ∧ s.clock = clk ∧ s.mem = o.bytes ∧
    s.world = o.world ∧
    (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧
      fn.code[s.pc]? = some .ret ∧ o.rets = fn.ret.map (·.eval s.frame))

/-- Every call of an import that the open run from `s₀` makes in a running world meets the
import's precondition, with the call's argument words, memory and world. -/
def CallsMeet (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₀ : State) :
    Prop :=
  ∀ n s im args d, (osem costModel P I).run oracle s₀ n = some s → s.world.halted = false →
    impAt P I s = some (im, args, d) → im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world

/-- At state `s`, a call of an import lends bytes that lie in the blocks `s` reaches. -/
def LendsAt (P : Lin.Prog) (I : ImpMap) (s : State) : Prop :=
  ∀ im args d, impAt P I s = some (im, args, d) → im.LendsIn (args.map (Operand.eval s.frame)) s.blocks

/-- Every call of an import that the open run from `s₀` makes in a running world lends bytes that
lie in the blocks of its state. -/
def CallsLend (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₀ : State) :
    Prop :=
  ∀ n s, (osem costModel P I).run oracle s₀ n = some s → s.world.halted = false → LendsAt P I s

/-- Every state lends in blocks when no import is lent a byte. -/
theorem lendsAt_none {P : Lin.Prog} {I : ImpMap} (hI : ∀ g im, I g = some im → im.LendsNone)
    (s : State) : LendsAt P I s := by
  intro im args d hi
  unfold impAt at hi
  split at hi
  · cases hi
  split at hi
  · obtain ⟨im', h1, h2⟩ := Option.map_eq_some_iff.1 hi
    cases h2; exact (hI _ _ h1).lendsIn _ _
  · cases hi

/-- Every call lends in blocks when no import is lent a byte. -/
theorem callsLend_none {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ : State} (hI : ∀ g im, I g = some im → im.LendsNone) : CallsLend costModel P I oracle s₀ :=
  fun _ s _ _ => lendsAt_none hI s

/-- Lin state `s` of program `P` is at a reactor-step boundary: it has halted, or it has no
activation suspended and is at the reactor loop's test `jz 1`. -/
def AtBoundary (P : Lin.Prog) (s : Lin.State) : Prop :=
  s.world.halted = false → s.stack = [] ∧
    ∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)

/-- The open run of program `P` with the imports `I` from `s₁` reaches a reactor-step boundary at
each of the marks `μ (k + 1)`, no earlier than the mark before it, with the events `events k`, after
an advance of the open clock since the mark `μ k` of at most `bound k` (proof-only). -/
def OMarks (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) (bound : Nat → Nat) : Prop :=
  ∃ μ : Nat → Nat, μ 0 = 0 ∧ ∀ k, μ k ≤ μ (k + 1) ∧
    ∃ s, (osem costModel P I).run oracle s₁ (μ (k + 1)) = some s ∧
      s.world.events = events k ∧ AtBoundary P s ∧
      (osem costModel P I).clockAt oracle s₁ (μ (k + 1)) ≤
        (osem costModel P I).clockAt oracle s₁ (μ k) + bound k

/-- The events of the open run of program `P` with the imports `I` from `s₁` after every number of
steps are a prefix of some `events m` (proof-only). -/
def OTrace (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) : Prop :=
  ∀ n, ∃ m, (osem costModel P I).traceAt oracle s₁ n <+: events m

/-- The open run of program `P` with the imports `I` from `s₁` runs the events `events` within
`bound` per reactor step (proof-only): its calls of imports meet their preconditions, it is defined
at every length, it has the marks `OMarks`, and its events stay within `events`. -/
structure ORuns (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₁ : State)
    (events : Nat → List Event) (bound : Nat → Nat) : Prop where
  /-- every call of an import meets its precondition -/
  meet : CallsMeet costModel P I oracle s₁
  /-- the run is defined at every length -/
  run : ∀ k, ∃ s, (osem costModel P I).run oracle s₁ k = some s
  /-- the reactor-step boundaries -/
  marks : OMarks costModel P I oracle s₁ events bound
  /-- the events after every number of steps are a prefix of some `events m` -/
  trace : OTrace costModel P I oracle s₁ events

/-- An open run with `ORuns` never gets stuck and has the trace `events`, since the events at each
mark are those of one reactor step. -/
theorem ORuns.traceEq {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₁ : State} {events : Nat → List Event} {bound : Nat → Nat}
    (O : ORuns costModel P I oracle s₁ events bound) :
    (osem costModel P I).NeverStuck oracle s₁ ∧
      TraceEq ((osem costModel P I).traceAt oracle s₁) events := by
  refine ⟨fun n => by obtain ⟨u, hu⟩ := O.run n; rw [hu]; rfl, O.trace, fun m => ?_⟩
  obtain ⟨μ, -, hμ⟩ := O.marks
  obtain ⟨-, s, hs, hev, -⟩ := hμ m
  refine ⟨μ (m + 1), ?_⟩
  unfold Sem.traceAt; rw [hs]
  show events m <+: s.world.events
  rw [hev]; exact List.prefix_refl _

/-- The calls of imports that a run makes after a step are calls that the run makes from before
the step. -/
theorem CallsMeet.step {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (h : CallsMeet costModel P I oracle s) (hs : ostep costModel P I oracle s = some s') :
    CallsMeet costModel P I oracle s' :=
  fun n x im args d hx => h (n + 1) x im args d (by
    rw [Sem.run_succ]; simp only [osem] at hs ⊢; rw [hs]; exact hx)

/-- The calls of imports that a run makes after some steps are calls that the run makes from its
start. -/
theorem CallsMeet.run {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (h : CallsMeet costModel P I oracle s) {n : Nat}
    (hs : (osem costModel P I).run oracle s n = some s') : CallsMeet costModel P I oracle s' :=
  fun m x im args d hx => h (n + m) x im args d (by rw [Sem.run_add_of hs]; exact hx)

theorem impAt_eq_some {P : Lin.Prog} {I : ImpMap} {s : State} {im : Imp} {args : List Operand}
    {d : Nat} : impAt P I s = some (im, args, d) ↔
      ∃ fn g, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.call g args d) ∧ I g = some im := by
  unfold impAt
  cases hf : P.funs[s.fn]? with
  | none => simp
  | some fn =>
    cases hc : fn.code[s.pc]? with
    | none => simp [hc]
    | some i =>
      cases i <;> simp [hc, Option.map_eq_some_iff]
      exact ⟨fun ⟨_, hi, h1, h2, h3⟩ => ⟨_, ⟨rfl, h2, h3⟩, h1 ▸ hi⟩,
        fun ⟨_, ⟨h1, h2, h3⟩, hi⟩ => ⟨im, h1 ▸ hi, rfl, h2, h3⟩⟩

theorem Sem.run_succ_right (S : Sem) (oracle : Oracle) (s : S.State) (n : Nat) :
    S.run oracle s (n + 1) = (S.run oracle s n).bind (S.step oracle) := by
  rw [Sem.run_add]
  cases S.run oracle s n with
  | none => rfl
  | some t =>
    simp only [Option.bind_some, Sem.run_succ, Sem.run_zero]
    cases S.step oracle t <;> rfl

/-- Each import's meaning, called from a running world on its precondition, extends the world's
events. This is proof-only. -/
def ImpsExtend (I : ImpMap) : Prop :=
  ∀ g im, I g = some im → ∀ oracle vs h (w : World), w.halted = false → im.pre oracle vs h w →
    w.events <+: (im.mean oracle vs h w).world.events

/-- One open step extends the events when the imports extend them and a call of an import from a
running world meets its precondition: a halted state stutters, a call of an import takes the
import's world, and a Lin step extends the events (`Lin.sem_mono`). -/
theorem ostep_events {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (hI : ImpsExtend I) (hs : ostep costModel P I oracle s = some s')
    (hpre : s.world.halted = false → ∀ im args d, impAt P I s = some (im, args, d) →
      im.pre oracle (args.map (Operand.eval s.frame)) s.mem s.world) :
    s.world.events <+: s'.world.events := by
  unfold ostep at hs
  split at hs
  · cases hs; exact List.prefix_refl _
  rename_i hw
  have hw' : s.world.halted = false := by simpa using hw
  cases hi : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    rw [hi] at hs; cases hs
    obtain ⟨-, g, -, -, hg⟩ := impAt_eq_some.1 hi
    exact hI g im hg _ _ _ _ hw' (hpre hw' im args d hi)
  | none => rw [hi] at hs; exact (Lin.sem_mono costModel P).events oracle s s' hs

/-- Along an open run whose calls of imports meet their preconditions, with imports that extend the
events, the events of a state are a prefix of the events of every later state, by `ostep_events`
step by step. -/
theorem CallsMeet.events {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ u : State} {a : Nat} (hI : ImpsExtend I) (hC : CallsMeet costModel P I oracle s₀)
    (hu : (osem costModel P I).run oracle s₀ a = some u) :
    ∀ b v, (osem costModel P I).run oracle s₀ (a + b) = some v → u.world.events <+: v.world.events
  | 0, v, hv => by rw [Nat.add_zero, hu] at hv; cases hv; exact List.prefix_refl _
  | b + 1, v, hv => by
    rw [← Nat.add_assoc, Sem.run_succ_right] at hv
    cases hx : (osem costModel P I).run oracle s₀ (a + b) with
    | none => rw [hx] at hv; cases hv
    | some x =>
      rw [hx] at hv
      exact (CallsMeet.events hI hC hu b x hx).trans
        (ostep_events hI hv fun hw im args d hi => hC _ x im args d hx hw hi)

/-- A step of Lin that does not stutter fetches an instruction whose memory access lies in a
reachable block and executes it. -/
theorem step_inv {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    (hw : s.world.halted = false) (h : Lin.step costModel P oracle s = some s') :
    ∃ fn i, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some i ∧ i.memOk s.blocks s.frame = true ∧
      Lin.exec costModel oracle P fn i s = some s' := by
  unfold Lin.step at h
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · rename_i fn hf
    split at h
    · cases h
    · rename_i i hi
      split at h
      · exact ⟨fn, i, hf, hi, by assumption, h⟩
      · cases h

/-! ## Calls on top of a stack -/

/-- State `s` with the activations `st` under its own and `c` added to its clock. -/
def lift (st : List Act) (c : Nat) (s : State) : State :=
  { s with stack := s.stack ++ st, clock := s.clock + c }

theorem exec_lift {costModel : CostModel} {oracle : Oracle} {P : Lin.Prog} {fn : Lin.Fn} {i : Instr}
    {s s' : State} (st : List Act) (c : Nat) (h : Lin.exec costModel oracle P fn i s = some s') :
    Lin.exec costModel oracle P fn i (lift st c s) = some (lift st c s') := by
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case ret =>
    split at h
    · cases h
    · rename_i a st' hst
      cases h
      simp [Lin.exec, lift, hst]
  case tick => subst h; simp only [Lin.exec, lift]; congr 2; omega
  all_goals (subst h; rfl)

theorem step_lift {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : State}
    (st : List Act) (c : Nat) (h : Lin.step costModel P oracle s = some s') :
    Lin.step costModel P oracle (lift st c s) = some (lift st c s') := by
  by_cases hw : s.world.halted = true
  · rw [Lin.step_halted _ _ _ _ hw] at h
    cases h
    exact Lin.step_halted _ _ _ _ hw
  · obtain ⟨fn, i, hf, hi, hm, he⟩ := step_inv (Bool.eq_false_iff.2 hw) h
    rw [Lin.step_fetch (s := lift st c s) (Bool.eq_false_iff.2 hw) hf hi hm]
    exact exec_lift st c he

/-! ## Stack accounting -/

/-- The stack bounds of the functions of `P` whose first `I.length` functions are the imports
`I`: an import's is its declared stack, and every other function's is its frame plus the largest
bound of its callees, computed in order. -/
def needsOpen (frameModel : FrameModel) (I : List Imp) (P : Lin.Prog) : List Nat :=
  Lin.needsFrom frameModel (I.map (·.stack)) (P.funs.drop I.length)

/-- The bound of an import is its declared stack. -/
theorem needsOpen_imp (frameModel : FrameModel) {I : List Imp} (P : Lin.Prog) {g : Nat} {im : Imp}
    (h : I[g]? = some im) : (needsOpen frameModel I P).getD g 0 = im.stack := by
  obtain ⟨r, hr⟩ := Lin.needsFrom_prefix frameModel (P.funs.drop I.length) (I.map (·.stack))
  have hg : g < I.length := by
    rcases Nat.lt_or_ge g I.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  simp only [needsOpen, ← hr, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hg)]
  simp [h]

/-- The bound of a function that is not an import is computed from the bounds before it. -/
theorem needsOpen_get (frameModel : FrameModel) {I : List Imp} {P : Lin.Prog} {g : Nat} {fn : Lin.Fn}
    (hg : I.length ≤ g) (h : P.funs[g]? = some fn) :
    (needsOpen frameModel I P)[g]? = some (Lin.fnNeed frameModel ((needsOpen frameModel I P).take g) fn) := by
  have hlt : g < P.funs.length := by
    rcases Nat.lt_or_ge g P.funs.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  have hi : g - I.length < (P.funs.drop I.length).length := by rw [List.length_drop]; omega
  have := Lin.needsFrom_get frameModel (P.funs.drop I.length) (I.map (·.stack)) (g - I.length) hi
  have he : (I.map (·.stack)).length + (g - I.length) = g := by simp; omega
  rw [he] at this
  have hd : (P.funs.drop I.length)[g - I.length]? = some fn := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hg]; exact h
  have hfn : (P.funs.drop I.length)[g - I.length] = fn := by
    simpa [List.getElem?_eq_getElem hi] using hd
  rw [needsOpen, this, hfn]

/-- Calls in the functions of `P` that are not imports go to functions with smaller numbers. -/
def CallsDownOpen (P : Lin.Prog) (I : List Imp) : Prop :=
  ∀ i fn, I.length ≤ i → P.funs[i]? = some fn → ∀ g args d, Instr.call g args d ∈ fn.code → g < i

/-- The stack of a state of the open run: its activations, and the stack of the import it calls,
if any. -/
def odepth (frameModel : FrameModel) (P : Lin.Prog) (I : List Imp) (s : State) : Nat :=
  s.depth frameModel P + match impAt P I s with
    | some (im, _, _) => im.stack
    | none => 0

/-- The stack invariant of an open run from the entry of `root`: walking down from the running
function, each function is not an import and each callee's bound plus its caller's frame fits in
the caller's bound. -/
def OChain (frameModel : FrameModel) (P : Lin.Prog) (I : List Imp) (root : Nat) : Nat → List Act → Prop
  | f, [] => f = root
  | f, a :: st => (needsOpen frameModel I P).getD f 0 + P.frameBytes frameModel a.fn ≤ (needsOpen frameModel I P).getD a.fn 0 ∧
      I.length ≤ a.fn ∧ OChain frameModel P I root a.fn st

theorem ochain_le (frameModel : FrameModel) (P : Lin.Prog) (I : List Imp) (root : Nat) :
    ∀ (st : List Act) (f : Nat), OChain frameModel P I root f st →
      (needsOpen frameModel I P).getD f 0 + (st.map (fun a => P.frameBytes frameModel a.fn)).sum ≤
        (needsOpen frameModel I P).getD root 0
  | [], _, h => by simp only [OChain] at h; subst h; simp
  | a :: st, f, h => by
    have := ochain_le frameModel P I root st a.fn h.2.2
    simp only [List.map_cons, List.sum_cons]
    have := h.1
    omega

/-- A call in the code of a function that is not an import fits in its bound with the caller's
frame. -/
theorem needsOpen_call (frameModel : FrameModel) {I : List Imp} {P : Lin.Prog} {i : Nat} {fn : Lin.Fn}
    (hi : I.length ≤ i) (hf : P.funs[i]? = some fn) {g : Nat} {args : List Operand} {d : Nat}
    (hc : Instr.call g args d ∈ fn.code) (hg : g < i) :
    (needsOpen frameModel I P).getD g 0 + P.frameBytes frameModel i ≤ (needsOpen frameModel I P).getD i 0 := by
  have h₁ := Lin.callMax_ge ((needsOpen frameModel I P).take i) fn.code g args d hc
  have h₂ : ((needsOpen frameModel I P).take i).getD g 0 = (needsOpen frameModel I P).getD g 0 := by
    simp [List.getD_eq_getElem?_getD, hg]
  simp only [List.getD_eq_getElem?_getD, needsOpen_get frameModel hi hf, Option.getD_some, Lin.fnNeed,
    Lin.Prog.frameBytes, hf] at h₁ h₂ ⊢
  omega

/-- The running function's frame and the stack of the import it calls fit in its bound. -/
theorem frame_imp_le (frameModel : FrameModel) {I : List Imp} {P : Lin.Prog} {s : State} (hs : I.length ≤ s.fn) :
    P.frameBytes frameModel s.fn + (match impAt P I s with
      | some (im, _, _) => im.stack
      | none => 0) ≤ (needsOpen frameModel I P).getD s.fn 0 := by
  split
  · rename_i im args d hi
    obtain ⟨fn, g, hf, hc, hI⟩ := impAt_eq_some.1 hi
    have hg : g < I.length := by
      rcases Nat.lt_or_ge g I.length with h' | h'
      · exact h'
      · simp [List.getElem?_eq_none h'] at hI
    have := needsOpen_call frameModel hs hf (List.mem_of_getElem? hc) (by omega)
    rw [needsOpen_imp frameModel P hI] at this
    omega
  · unfold Lin.Prog.frameBytes
    split
    · rename_i fn hf
      simp only [List.getD_eq_getElem?_getD, needsOpen_get frameModel hs hf, Option.getD_some, Lin.fnNeed]
      omega
    · exact Nat.zero_le _

theorem ochain_step (costModel : CostModel) (frameModel : FrameModel) {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) {root : Nat} (oracle : Oracle) {s s' : State}
    (h : ostep costModel P I oracle s = some s') (hs : I.length ≤ s.fn ∧ OChain frameModel P I root s.fn s.stack) :
    I.length ≤ s'.fn ∧ OChain frameModel P I root s'.fn s'.stack := by
  unfold ostep at h
  split at h
  · cases h; exact hs
  · split at h
    · cases h; exact hs
    · rename_i hn
      unfold Lin.step at h
      split at h
      · cases h; exact hs
      · split at h
        · cases h
        · rename_i fn hf
          split at h
          · cases h
          · rename_i i hi
            have hmem : i ∈ fn.code := List.mem_of_getElem? hi
            split at h
            · rename_i hmo
              clear hmo
              cases i <;> simp only [Lin.exec, Option.some.injEq] at h
              case call g args d =>
                subst h
                have hg : I.length ≤ g := by
                  rcases Nat.lt_or_ge g I.length with h' | h'
                  · exfalso
                    obtain ⟨im, him⟩ : ∃ im, I[g]? = some im := ⟨I[g], by simp [h']⟩
                    have : impAt P I s = some (im, args, d) :=
                      impAt_eq_some.2 ⟨fn, g, hf, hi, him⟩
                    rw [hn] at this; cases this
                  · exact h'
                exact ⟨hg, needsOpen_call frameModel hs.1 hf hmem (hP _ _ hs.1 hf _ _ _ hmem), hs.1, hs.2⟩
              case ret =>
                split at h
                · cases h
                · rename_i a st hst
                  cases h
                  have hc := hs.2
                  rw [hst] at hc
                  exact ⟨hc.2.1, hc.2.2⟩
              all_goals (subst h; exact hs)
            · cases h

/-- The stack bound of a module's function. From the entry of a function that is not an import,
every state of the open run has its activations and the stack of the import it calls within the
function's computed bound, when calls go only to functions with smaller numbers. -/
theorem odepth_le (costModel : CostModel) (frameModel : FrameModel) {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) (oracle : Oracle) {g : Nat} (hg : I.length ≤ g) (f : Frame) (h : Heap)
    (w : World) (b : Blocks) (n : Nat) (s : State)
    (hr : (osem costModel P I).run oracle (linEntry g f h w b) n = some s) :
    odepth frameModel P I s ≤ (needsOpen frameModel I P).getD g 0 := by
  suffices ∀ n (s₀ s : State), I.length ≤ s₀.fn ∧ OChain frameModel P I g s₀.fn s₀.stack →
      (osem costModel P I).run oracle s₀ n = some s → I.length ≤ s.fn ∧ OChain frameModel P I g s.fn s.stack by
    have hc := this n (linEntry g f h w b) s ⟨hg, rfl⟩ hr
    have h₁ := ochain_le frameModel P I g s.stack s.fn hc.2
    have h₂ := frame_imp_le frameModel (P := P) hc.1
    unfold odepth Lin.State.depth
    omega
  intro n
  induction n with
  | zero => intro s₀ s hc h; cases h; exact hc
  | succ n ih =>
    intro s₀ s hc h
    rw [Sem.run_succ] at h
    cases hs : ostep costModel P I oracle s₀ with
    | none => simp [hs] at h
    | some s₁ =>
      simp only [hs, Option.bind_some] at h
      exact ih s₁ s (ochain_step costModel frameModel hP oracle hs hc) h

/-- `needsFrom` over two lists of functions continues from the needs of the first. -/
theorem needsFrom_append (frameModel : FrameModel) :
    ∀ (fs gs : List Lin.Fn) (acc : List Nat),
      Lin.needsFrom frameModel acc (fs ++ gs) = Lin.needsFrom frameModel (Lin.needsFrom frameModel acc fs) gs
  | [], _, _ => rfl
  | _ :: fs, gs, _ => needsFrom_append frameModel fs gs _

/-- Splitting a program into its first `I.length` functions, taken as imports whose declared
stacks are their own bounds, and the rest gives the bounds of the whole program. -/
theorem needsOpen_split (frameModel : FrameModel) (P : Lin.Prog) (I : List Imp) (hI : I.length ≤ P.funs.length)
    (hs : I.map (·.stack) = (Lin.needs frameModel P.funs).take I.length) :
    needsOpen frameModel I P = Lin.needs frameModel P.funs := by
  have hsplit : Lin.needs frameModel P.funs =
      Lin.needsFrom frameModel (Lin.needs frameModel (P.funs.take I.length)) (P.funs.drop I.length) := by
    have := needsFrom_append frameModel (P.funs.take I.length) (P.funs.drop I.length) []
    rwa [List.take_append_drop] at this
  have htake : Lin.needs frameModel (P.funs.take I.length) = (Lin.needs frameModel P.funs).take I.length := by
    obtain ⟨r, hr⟩ := Lin.needsFrom_prefix frameModel (P.funs.drop I.length)
      (Lin.needs frameModel (P.funs.take I.length))
    have hl : (Lin.needs frameModel (P.funs.take I.length)).length = I.length := by
      rw [Lin.needs_length]; simp [hI]
    rw [hsplit, ← hr, List.take_left' hl]
  rw [needsOpen, hs, ← htake, ← hsplit]

end Millipede.Comp.X64
