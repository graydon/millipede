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

When every import is a function of the same program and its meaning is its Lin call, the open run
is the closed run with each call of an import collapsed into one step. `orun_closed` shows that
each state of the open run is a state of the closed run, or both are halted with the same world,
memory and clock, and `neverStuck_open` shows that the open run never gets stuck when the closed
run never does.

The stack of a module's function is its frame plus the largest stack of the functions it calls,
where an import's stack is the constant `Imp.stack` declared with it. `needsOpen` computes it
function by function in the module's order, from the imports' constants, as `Lin.needs` does for
a whole program. `odepth_le` proves that every state of an open run from a function's entry has a
stack within the function's computed bound, the stack of an import that the state calls included,
and `needsOpen_split` that splitting a program into imports and the rest gives the whole
program's bounds when the imports' constants are their own bounds.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-- The Lin state at the entry of function `g` with frame `f`, heap `h` and world `w`, called from
outside the program, so that no activation is suspended. -/
def linEntry (g : Nat) (f : Frame) (h : Heap) (w : World) : State :=
  ⟨g, 0, f, [], h, w, 0⟩

/-- The Lin call of function `g` of `P` from frame `f`, heap `h` and world `w` ends with outcome
`o` after ticks worth `clk`: it reaches either a halted world or `ret` of the function it entered,
with nothing suspended, and `o` holds the returned words, the heap and the world there. -/
def LinReturns (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (oracle : Oracle) (g : Nat) (f : Frame)
    (h : Heap) (w : World) (o : Outcome) (clk : Nat) : Prop :=
  ∃ n s, (Lin.sem costModel D P).run oracle (linEntry g f h w) n = some s ∧ s.clock = clk ∧ s.mem = o.bytes ∧
    s.world = o.world ∧
    (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧
      fn.code[s.pc]? = some .ret ∧ o.rets = fn.ret.map (·.eval s.frame))

/-- A function a module imports, as its open semantics sees it: its meaning, its cost in clock
units as a function of the oracle, the region base, the argument words, the memory and the world
at entry, and its stack, counted as a Lin activation's stack is, its return address included.
Its precondition says which entries its meaning and cost describe: the open semantics runs the
meaning at every call, and what a call outside the precondition does is not the callee's. -/
structure Imp where
  mean : Meaning
  cost : Oracle → UInt64 → List UInt64 → Heap → World → Nat
  stack : Nat
  pre : Oracle → UInt64 → List UInt64 → Heap → World → Prop := fun _ _ _ _ _ => True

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
step, with the region base `D`. -/
def Imp.exec (im : Imp) (D : UInt64) (oracle : Oracle) (args : List Operand) (d : Nat) (s : State) :
    State :=
  let vs := args.map (Operand.eval s.frame)
  let o := im.mean oracle D vs s.mem s.world
  { s with pc := s.pc + 1, frame := s.frame.writes d o.rets, mem := o.bytes, world := o.world,
           clock := s.clock + im.cost oracle D vs s.mem s.world }

/-- One transition of the open semantics: a halted state stutters, a call of an import runs its
meaning, and every other state steps as in Lin. -/
def ostep (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s : State) :
    Option State :=
  if s.world.halted then some s
  else
    match impAt P I s with
    | some (im, args, d) => some (im.exec D oracle args d s)
    | none => Lin.step costModel D P oracle s

/-- The open semantics of program `P` with the imports `I`. -/
abbrev osem (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) : Sem where
  State := State
  step oracle s := ostep costModel D P I oracle s
  events s := s.world.events
  clock s := s.clock

/-- The open run of a halted state stays at that state. -/
theorem ostep_run_halted {costModel : CostModel} {D : UInt64} {oracle : Oracle} {P : Lin.Prog} {I : ImpMap}
    {s : State} (hh : s.world.halted = true) :
    ∀ n, (osem costModel D P I).run oracle s n = some s
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ]
    show (ostep costModel D P I oracle s).bind _ = _
    simp only [ostep, hh, ite_true, Option.bind_some]
    exact ostep_run_halted hh n

/-- The open call of function `g` of `P` with the imports `I` from frame `f`, heap `h` and world `w`
ends with outcome `o` after ticks worth `clk`, as `LinReturns` says of a Lin call. -/
def OReturns (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (g : Nat)
    (f : Frame) (h : Heap) (w : World) (o : Outcome) (clk : Nat) : Prop :=
  ∃ n s, (osem costModel D P I).run oracle (linEntry g f h w) n = some s ∧ s.clock = clk ∧ s.mem = o.bytes ∧
    s.world = o.world ∧
    (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧
      fn.code[s.pc]? = some .ret ∧ o.rets = fn.ret.map (·.eval s.frame))

/-- Every call of an import that the open run from `s₀` makes in a running world meets the
import's precondition, with the call's argument words, memory and world. -/
def CallsMeet (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle) (s₀ : State) :
    Prop :=
  ∀ n s im args d, (osem costModel D P I).run oracle s₀ n = some s → s.world.halted = false →
    impAt P I s = some (im, args, d) → im.pre oracle D (args.map (Operand.eval s.frame)) s.mem s.world

/-- The calls of imports that a run makes after a step are calls that the run makes from before
the step. -/
theorem CallsMeet.step {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (h : CallsMeet costModel D P I oracle s) (hs : ostep costModel D P I oracle s = some s') :
    CallsMeet costModel D P I oracle s' :=
  fun n x im args d hx => h (n + 1) x im args d (by
    rw [Sem.run_succ]; simp only [osem] at hs ⊢; rw [hs]; exact hx)

/-- The calls of imports that a run makes after some steps are calls that the run makes from its
start. -/
theorem CallsMeet.run {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' : State} (h : CallsMeet costModel D P I oracle s) {n : Nat}
    (hs : (osem costModel D P I).run oracle s n = some s') : CallsMeet costModel D P I oracle s' :=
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

/-! ## Calls on top of a stack -/

/-- State `s` with the activations `st` under its own and `c` added to its clock. -/
def lift (st : List Act) (c : Nat) (s : State) : State :=
  { s with stack := s.stack ++ st, clock := s.clock + c }

theorem exec_lift {costModel : CostModel} {D : UInt64} {oracle : Oracle} {fn : Lin.Fn} {i : Instr}
    {s s' : State} (st : List Act) (c : Nat) (h : Lin.exec costModel D oracle fn i s = some s') :
    Lin.exec costModel D oracle fn i (lift st c s) = some (lift st c s') := by
  cases i <;> simp only [Lin.exec, Option.some.injEq] at h
  case ret =>
    split at h
    · cases h
    · rename_i a st' hst
      cases h
      simp [Lin.exec, lift, hst]
  case tick => subst h; simp only [Lin.exec, lift]; congr 2; omega
  all_goals (subst h; rfl)

theorem step_lift {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} {s s' : State}
    (st : List Act) (c : Nat) (h : Lin.step costModel D P oracle s = some s') :
    Lin.step costModel D P oracle (lift st c s) = some (lift st c s') := by
  by_cases hw : s.world.halted = true
  · rw [Lin.step_halted _ _ _ _ _ hw] at h
    cases h
    exact Lin.step_halted _ _ _ _ _ hw
  · have hw' := Bool.eq_false_iff.2 hw
    unfold Lin.step at h
    simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i fn hf
      split at h
      · cases h
      · rename_i i hi
        split at h
        · rename_i hm
          rw [Lin.step_fetch (s := lift st c s) hw' hf hi hm]
          exact exec_lift st c h
        · cases h

theorem run_lift {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} (st : List Act) (c : Nat) :
    ∀ (n : Nat) (s s' : State), (Lin.sem costModel D P).run oracle s n = some s' →
      (Lin.sem costModel D P).run oracle (lift st c s) n = some (lift st c s')
  | 0, _, _, h => by cases h; rfl
  | n + 1, s, s', h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : Lin.step costModel D P oracle s with
    | none => simp [hs] at h
    | some s₁ =>
      simp only [hs, Option.bind_some] at h
      simp only [step_lift st c hs, Option.bind_some]
      exact run_lift st c n s₁ s' h

/-! ## The open run is the closed run -/

/-- Import `im`, called as function `g` of `P` with argument words `vs`, memory `h` and world `w`,
has the outcome and the cost of `g`'s Lin call. -/
def Imp.Answers (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (oracle : Oracle) (g : Nat) (im : Imp)
    (vs : List UInt64) (h : Heap) (w : World) : Prop :=
  LinReturns costModel D P oracle g (Frame.ofList vs) h w (im.mean oracle D vs h w) (im.cost oracle D vs h w)

/-- Import `im` is function `g` of `P`: on every running entry it has the outcome and the cost of
`g`'s Lin call. -/
def Imp.IsLin (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (g : Nat) (im : Imp) : Prop :=
  ∀ oracle vs h w, w.halted = false → im.Answers costModel D P oracle g vs h w

/-- Every call of an import that the open run from `s₀` makes has the outcome and the cost of
the imported function's Lin call in `P`. -/
def AnsweredFrom (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₀ : State) : Prop :=
  ∀ k s fn g args d im, (osem costModel D P I).run oracle s₀ k = some s → s.world.halted = false →
    P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g args d) → I g = some im →
    im.Answers costModel D P oracle g (args.map (Operand.eval s.frame)) s.mem s.world

/-- An open state and a closed state show the same: they are equal, or both have halted with the
same world, memory and clock. -/
def Same (s t : State) : Prop :=
  t = s ∨ (s.world.halted = true ∧ t.world = s.world ∧ t.mem = s.mem ∧ t.clock = s.clock)

/-- A call of an import answered by its Lin call runs, in the closed semantics, to the state the
open semantics reaches in one step. The closed run takes at least one step, and every closed state
strictly between has the caller's activation suspended, because it runs inside the callee. -/
theorem imp_closed {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {oracle : Oracle} {s : State}
    {fn : Lin.Fn} {g : Nat} {args : List Operand} {d : Nat} {im : Imp}
    (hw : s.world.halted = false) (hf : P.funs[s.fn]? = some fn)
    (hc : fn.code[s.pc]? = some (.call g args d))
    (ha : im.Answers costModel D P oracle g (args.map (Operand.eval s.frame)) s.mem s.world) :
    ∃ m t, 0 < m ∧ (Lin.sem costModel D P).run oracle s m = some t ∧ Same (im.exec D oracle args d s) t ∧
      ∀ i x, 0 < i → i < m → (Lin.sem costModel D P).run oracle s i = some x → x.stack ≠ [] := by
  obtain ⟨n, t, hr, hclk, hmem, hwo, hend⟩ := ha
  let act : Act := ⟨s.fn, s.pc + 1, s.frame, d⟩
  have h1 : Lin.step costModel D P oracle s =
      some (lift (act :: s.stack) s.clock
        (linEntry g (Frame.ofList (args.map (Operand.eval s.frame))) s.mem s.world)) := by
    rw [Lin.step_fetch hw hf hc rfl]
    simp [Lin.exec, lift, linEntry, act]
  have h2 := run_lift (act :: s.stack) s.clock n _ _ hr
  have h12 : (Lin.sem costModel D P).run oracle s (1 + n) = some (lift (act :: s.stack) s.clock t) := by
    rw [Sem.run_add, Sem.run_one h1]; exact h2
  -- after the call's first step and up to the callee's end, the closed states are lifted
  have hmid : ∀ i x, 0 < i → i ≤ 1 + n → (Lin.sem costModel D P).run oracle s i = some x → x.stack ≠ [] := by
    intro i x hi hin hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (show i - 1 ≤ n by omega) (by rw [hr]; rfl))
    rw [show i = 1 + (i - 1) by omega, Sem.run_add, Sem.run_one h1, Option.bind_some,
      run_lift (act :: s.stack) s.clock (i - 1) _ _ hy] at hx
    cases hx
    simp [lift]
  by_cases hh : t.world.halted = true
  · refine ⟨1 + n, _, by omega, h12, .inr ⟨?_, ?_, ?_, ?_⟩, fun i x hi him => hmid i x hi (by omega)⟩
    · simp only [Imp.exec]; rw [← hwo]; exact hh
    · simp [lift, Imp.exec, hwo]
    · simp [lift, Imp.exec, hmem]
    · simp only [lift, Imp.exec, hclk]; omega
  · obtain ⟨fn', hst, hf', hret, hrets⟩ := hend.resolve_left hh
    have h3 : Lin.step costModel D P oracle (lift (act :: s.stack) s.clock t) =
        some (im.exec D oracle args d s) := by
      rw [Lin.step_fetch (by simpa [lift] using hh) (by simpa [lift] using hf')
        (by simpa [lift] using hret) rfl]
      simp only [Lin.exec, lift, hst, List.nil_append, Imp.exec, Option.some.injEq]
      rw [← hrets, ← hmem, ← hwo, ← hclk, Nat.add_comm t.clock]
    exact ⟨1 + n + 1, _, by omega, by rw [Sem.run_add, h12]; exact Sem.run_one h3, .inl rfl,
      fun i x hi him => hmid i x hi (by omega)⟩

/-- One step of the open run from a state `s` that the closed state `u` shows the same is matched
by at least one closed step from `u`, to a state that shows the same as the next open state, when
a call of an import at `s` is answered by the callee's Lin call. Every closed state strictly
between has an activation suspended. -/
theorem ostep_closed {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s s' u : State} (hst : Same s u)
    (ha : ∀ fn g args d im, s.world.halted = false → P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.call g args d) → I g = some im →
      im.Answers costModel D P oracle g (args.map (Operand.eval s.frame)) s.mem s.world)
    (h : ostep costModel D P I oracle s = some s') :
    ∃ j u', 0 < j ∧ (Lin.sem costModel D P).run oracle u j = some u' ∧ Same s' u' ∧
      ∀ i x, 0 < i → i < j → (Lin.sem costModel D P).run oracle u i = some x → x.stack ≠ [] := by
  unfold ostep at h
  split at h
  · -- a halted state stutters in both runs
    rename_i hw
    cases h
    have hu : u.world.halted = true := by
      rcases hst with rfl | ⟨-, hw', -, -⟩
      · exact hw
      · rw [hw']; exact hw
    exact ⟨1, u, Nat.one_pos, Sem.run_one (Lin.step_halted costModel D P oracle u hu), hst,
      fun i x hi hi1 => absurd hi1 (by omega)⟩
  · rename_i hw
    obtain rfl : u = s := hst.resolve_right fun ⟨hh, _⟩ => hw hh
    split at h
    · rename_i im args d hi
      cases h
      obtain ⟨fn, g, hf, hc, hI⟩ := impAt_eq_some.1 hi
      exact imp_closed (Bool.eq_false_iff.2 hw) hf hc
        (ha fn g args d im (Bool.eq_false_iff.2 hw) hf hc hI)
    · exact ⟨1, s', Nat.one_pos, Sem.run_one h, .inl rfl, fun i x hi hi1 => absurd hi1 (by omega)⟩

/-- Every call of an import that the open run from `s₀` makes before step `N` has the outcome and
the cost of the imported function's Lin call in `P`. -/
def AnsweredBelow (costModel : CostModel) (D : UInt64) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₀ : State) (N : Nat) : Prop :=
  ∀ k s fn g args d im, k < N → (osem costModel D P I).run oracle s₀ k = some s → s.world.halted = false →
    P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g args d) → I g = some im →
    im.Answers costModel D P oracle g (args.map (Operand.eval s.frame)) s.mem s.world

/-- The open run is the closed run up to step `N`. When every call of an import that it makes
before step `N` is answered by the imported function's Lin call in `P`, each state the open run from
`s₀` reaches within `N` steps is reached by the closed run of `P` from `s₀`, or both runs have
halted with the same world, memory and clock. -/
theorem orun_closed_below {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ : State} {N : Nat} (H : AnsweredBelow costModel D P I oracle s₀ N) :
    ∀ (n : Nat) (s : State), n ≤ N → (osem costModel D P I).run oracle s₀ n = some s →
      ∃ m t, (Lin.sem costModel D P).run oracle s₀ m = some t ∧ Same s t
  | 0, s, _, h => by cases h; exact ⟨0, s₀, rfl, .inl rfl⟩
  | n + 1, s', hN, h => by
    rw [Sem.run_succ_right] at h
    cases hn : (osem costModel D P I).run oracle s₀ n with
    | none => simp [hn] at h
    | some s =>
      simp only [hn, Option.bind_some] at h
      obtain ⟨m, t, hm, hst⟩ := orun_closed_below H n s (by omega) hn
      obtain ⟨j, u', -, hj, hs', -⟩ := ostep_closed hst
        (fun fn g args d im hw hf hc hI => H n s fn g args d im (by omega) hn hw hf hc hI) h
      exact ⟨m + j, u', by rw [Sem.run_add_of hm]; exact hj, hs'⟩

/-- The open run is the closed run. When every call of an import that it makes is answered by the
imported function's Lin call in `P`, each state the open run from `s₀` reaches is reached by the
closed run of `P` from `s₀`, or both runs have halted with the same world, memory and clock. -/
theorem orun_closed {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ : State} (H : AnsweredFrom costModel D P I oracle s₀) (n : Nat) (s : State)
    (h : (osem costModel D P I).run oracle s₀ n = some s) :
    ∃ m t, (Lin.sem costModel D P).run oracle s₀ m = some t ∧ Same s t :=
  orun_closed_below (N := n) (fun k s fn g args d im _ => H k s fn g args d im) n s (Nat.le_refl n) h

/-- The open run never gets stuck when the closed run never does and every call of an import
that it makes is answered by the imported function's Lin call. -/
theorem neverStuck_open {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₀ : State} (H : AnsweredFrom costModel D P I oracle s₀) (hN : (Lin.sem costModel D P).NeverStuck oracle s₀) :
    (osem costModel D P I).NeverStuck oracle s₀ := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Sem.run_succ_right]
    cases hn : (osem costModel D P I).run oracle s₀ n with
    | none => simp [hn] at ih
    | some s =>
      obtain ⟨m, t, hm, hst⟩ := orun_closed H n s hn
      simp only [Option.bind_some]
      change (ostep costModel D P I oracle s).isSome
      unfold ostep
      split
      · rfl
      · rename_i hw
        obtain rfl : t = s := hst.resolve_right fun ⟨hh, _⟩ => hw hh
        split
        · rfl
        · have := hN (m + 1)
          rwa [Sem.run_succ_right, hm] at this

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

theorem ochain_step (costModel : CostModel) (D : UInt64) (frameModel : FrameModel) {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) {root : Nat} (oracle : Oracle) {s s' : State}
    (h : ostep costModel D P I oracle s = some s') (hs : I.length ≤ s.fn ∧ OChain frameModel P I root s.fn s.stack) :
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
theorem odepth_le (costModel : CostModel) (D : UInt64) (frameModel : FrameModel) {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) (oracle : Oracle) {g : Nat} (hg : I.length ≤ g) (f : Frame) (h : Heap)
    (w : World) (n : Nat) (s : State) (hr : (osem costModel D P I).run oracle (linEntry g f h w) n = some s) :
    odepth frameModel P I s ≤ (needsOpen frameModel I P).getD g 0 := by
  suffices ∀ n (s₀ s : State), I.length ≤ s₀.fn ∧ OChain frameModel P I g s₀.fn s₀.stack →
      (osem costModel D P I).run oracle s₀ n = some s → I.length ≤ s.fn ∧ OChain frameModel P I g s.fn s.stack by
    have hc := this n (linEntry g f h w) s ⟨hg, rfl⟩ hr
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
    cases hs : ostep costModel D P I oracle s₀ with
    | none => simp [hs] at h
    | some s₁ =>
      simp only [hs, Option.bind_some] at h
      exact ih s₁ s (ochain_step costModel D frameModel hP oracle hs hc) h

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
