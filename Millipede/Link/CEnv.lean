module

public import Millipede.Link.CCallSim
public import Millipede.Target.SelLower

@[expose] public section

/-!
# The environment of a run in which the C code answers its calls

A run of `CStep` answers each call of a C function by the C code, whose own system calls add
events to the world. This module builds the source environment of such a run. Lin's step does not
look at the world beyond its halted flag and the oracle's answer to a call, so the step of a state
with another world, under an oracle that answers as the run's oracle did, is the same step with the
world extended by the same events (`step_swap`).

The environment `CRunData.env` answers, at the collapsed events of each extern call of the run,
what that step's oracle answered: the reply the C code gave at a call of a C function, and the
machine's oracle otherwise. Each extern call adds one collapsed event, so one step of the run has
each such history and the answer is well defined.

## Theorem map

- `cEnv` proves `CEnv.Statement`. It rests on `CRunData.lockstep`, that the closed run is the Lin
  run under the environment, on `CRunData.inv`, that the closed worlds are the run's collapsed and
  the run's clock is the closed clock plus the declared cost of the C calls, and on `lin_sched`,
  the source's schedule of the Lin run taken from `Sel.select_lower_cost`.
- `CRunData.view` describes one step of the run against the closed step, from `CStep.cases'`,
  `step_events` and `step_cCall_world`, and `CRunData.env_answer` rests on `CRunData.ext_unique`.
-/

namespace Millipede.Comp.X64

open Flat (ExtArg Frame Heap)

/-- An extern call from a world `w` with the halted flag of `w₀`, under an oracle that answers at
`w`'s events as `oracle` answers at `w₀`'s, delivers the same word and memory and extends `w` by the
events it adds to `w₀`. -/
theorem extRun_swap {oracle oracle' : Oracle} {sym : String} {nr : Bool} {args : List ExtArg}
    {f : Frame} {h : Heap} {w₀ w : World} (hh : w.halted = w₀.halted)
    (ho : ∀ c, oracle'.answer w.events c = oracle.answer w₀.events c) :
    Flat.extRun oracle' sym nr args f h w =
      ((Flat.extRun oracle sym nr args f h w₀).1, (Flat.extRun oracle sym nr args f h w₀).2.1,
        ⟨w.events ++ (Flat.extRun oracle sym nr args f h w₀).2.2.events.drop w₀.events.length,
          (Flat.extRun oracle sym nr args f h w₀).2.2.halted⟩) := by
  cases w₀; cases w
  simp only at hh ho
  subst hh
  rename_i e₀ ew b
  unfold Flat.extRun
  cases b <;> cases nr <;> rcases Flat.extOutArg args with _ | ⟨a, l⟩ <;>
    rcases Flat.extHiArg args with _ | a2 <;> simp [World.call, World.ask, ho]

/-- Lin state `s` of program `P` is about to make an extern call from a running world. -/
def ExtAt (P : Lin.Prog) (s : Lin.State) : Prop :=
  s.world.halted = false ∧ ∃ fn, P.funs[s.fn]? = some fn ∧
    ∃ sym nr x args n, fn.code[s.pc]? = some (.ext sym nr x args n)

/-- Lin's step of a state whose world is replaced by `w`, with the same halted flag, and whose clock
is replaced by `cl`, under an oracle that answers at `w`'s events as `oracle` answers at the
state's own, is the same step with the world extended by the same events and the clock advanced by
the same amount. -/
theorem step_swap {costModel : CostModel} {P : Lin.Prog} {oracle oracle' : Oracle}
    {s s' : Lin.State} {w : World} {cl : Nat} (hh : w.halted = s.world.halted)
    (ho : ExtAt P s → ∀ c, oracle'.answer w.events c = oracle.answer s.world.events c)
    (h : Lin.step costModel P oracle s = some s') :
    Lin.step costModel P oracle' { s with world := w, clock := cl } =
      some { s' with world := ⟨w.events ++ s'.world.events.drop s.world.events.length, s'.world.halted⟩,
                     clock := cl + (s'.clock - s.clock) } := by
  unfold Lin.step at h ⊢
  simp only [hh]
  split at h
  · cases h; cases w; simp_all
  · rename_i hhalt
    simp only [hhalt, Bool.false_eq_true, ite_false]
    split at h
    · cases h
    · rename_i fn hfn
      split at h
      · cases h
      · rename_i i hi
        by_cases hm : i.memOk s.blocks s.frame = true
        · simp only [hm, ite_true] at h ⊢
          cases i with
          | ext sym nr x args n =>
            simp only [Lin.exec, Option.some.injEq] at h ⊢
            subst h
            rw [extRun_swap (by simpa using hh)
              (ho ⟨by simpa using hhalt, fn, hfn, sym, nr, x, args, n, hi⟩)]
            simp
          | ret =>
            simp only [Lin.exec] at h ⊢
            split at h
            · cases h
            · rename_i a st hst
              simp only [Option.some.injEq] at h ⊢
              subst h; cases w; simp_all
          | tick t =>
            simp only [Lin.exec, Option.some.injEq] at h ⊢
            subst h; cases w; simp_all
          | _ =>
            simp only [Lin.exec, Option.some.injEq] at h ⊢
            subst h; cases w; simp_all
        · simp [hm] at h

/-- Events of the program's own system calls, added to both traces, keep the collapse. -/
theorem CCollapse.append_keep {cSyms : List String} {ms ss : List Event} (h : CCollapse cSyms ms ss)
    {es : List Event} (hes : ∀ e ∈ es, e.sym ∉ cSyms) : CCollapse cSyms (ms ++ es) (ss ++ es) := by
  induction h with
  | nil =>
    simp only [List.nil_append]
    induction es with
    | nil => exact .nil
    | cons e es ih => exact .keep (hes e (by simp)) (ih fun e' he' => hes e' (by simp [he']))
  | keep he _ ih => exact .keep he ih
  | cCall he _ ih => rw [List.append_assoc]; exact .cCall he ih

/-- The events `es` of a C call's run, added to the machine trace, collapse onto its one event `e`. -/
theorem CCollapse.append_cCall {cSyms : List String} {ms ss : List Event} (h : CCollapse cSyms ms ss)
    {e : Event} (he : e.sym ∈ cSyms) (es : List Event) : CCollapse cSyms (ms ++ es) (ss ++ [e]) := by
  induction h with
  | nil => simpa using (CCollapse.cCall (es := es) he .nil : CCollapse cSyms (es ++ []) [e])
  | keep he' _ ih => exact .keep he' ih
  | cCall he' _ ih => rw [List.append_assoc]; exact .cCall he' ih

/-! ## The source's schedule of the closed Lin run -/

/-- The identity simulation of a semantics on the states it reaches from `s₀`, which lets
`FwdSimOn.close` read a fact of the reached states off the related target state. -/
def reachId (S : Sem) (oracle : Oracle) (s₀ : S.State) : FwdSim S S oracle where
  Idx := Unit
  lt _ _ := False
  wf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  R _ s t := s = t ∧ ∃ n, S.run oracle s₀ n = some s
  factor := 1
  events_eq h := by rw [h.1]
  step := by
    rintro _ s t s' ⟨rfl, n, hn⟩ hs
    exact ⟨(), s', 1, Sem.run_one hs, ⟨rfl, n + 1, by rw [Sem.run_add_of hn 1]; exact Sem.run_one hs⟩,
      Or.inl Nat.one_pos, by omega⟩

/-- Every Flat state that the lowered program reaches from `start` keeps its live blocks apart,
when every state of the refined Lin program's run from `start` under the same oracle does. The
relation of Flat to Lin through linearization and the refinement `L` keeps the blocks, so
`FwdSimOn.close` carries the separation back along the run, with `lowerAccIn` giving the accesses
inside live blocks that linearization's step needs. -/
theorem flatSep_of_lin {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p)
    (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) (costModel : CostModel)
    (oracle : Oracle) {start : Millipede.Start} (hroot : start.root.size = p.mainData)
    (hsep : ∀ n u, (Lin.sem costModel P').run oracle (P'.init start) n = some u → u.blocks.Sep) :
    ∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep := by
  let sim := (Lin.linSimOn (Lin.linearize fp p.mainData) oracle costModel).comp
    ((L.sim costModel oracle).comp (reachId (Lin.sem costModel P') oracle (P'.init start)))
  have h₀ : sim.R (((), (L.init start).choose), Lin.measure (fp.init start)) (fp.init start)
      (P'.init start) :=
    ⟨_, ⟨rfl, Lin.rel_init fp p.mainData _⟩, _, (L.init start).choose_spec, rfl, 0, rfl⟩
  have hc := sim.close (Inv := fun s : Flat.State => s.blocks.Sep)
    (fun ⟨_, ⟨_, hrel⟩, _, hL, rfl, n, hn⟩ => by
      rw [← hrel.blocks, ← L.blocks hL]; exact hsep n _ hn)
    (fun s h => Flat.lowerAccIn p fp hlow hH costModel oracle _ hroot s h) h₀
  rintro s ⟨n, rfl⟩
  exact (hc n _ (Flat.run_eq costModel oracle n _)).1

/-- The Lin run of a compiled program from `start`, whose every state keeps its live blocks apart,
reaches at monotone positions `μ (j + 1)` a state at a reactor-step boundary whose events are the
source's after reactor step `j`, with the clock advanced since `μ j` by at most the source's steps
in that reactor step. It is the Lin half of `Sel.select_lower_cost`: the composed simulation of the
source by the Lin program, scheduled. -/
theorem lin_sched {p : Program} {fp : Flat.Prog} {k c : Nat} {P' : Lin.Prog}
    (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p)
    (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) (costModel : CostModel)
    (oracle : Oracle) {start : Millipede.Start} (hroot : start.root.size = p.mainData)
    (hsepL : ∀ n u, (Lin.sem costModel P').run oracle (P'.init start) n = some u → u.blocks.Sep) :
    ∃ μ : Nat → Nat, μ 0 = 0 ∧ ∀ j, μ j ≤ μ (j + 1) ∧
      ∃ u, (Lin.sem costModel P').run oracle (P'.init start) (μ (j + 1)) = some u ∧
        u.world.events = p.events oracle j ∧ AtBoundary P' u ∧
        (Lin.sem costModel P').clockAt oracle (P'.init start) (μ (j + 1)) ≤
          (Lin.sem costModel P').clockAt oracle (P'.init start) (μ j) + p.stepSteps oracle costModel j := by
  have hsep := flatSep_of_lin hlow hH L costModel oracle hroot hsepL
  have hmem : ∀ s, Flat.Reach costModel oracle (fp.init start) s → Lin.MemIn s := by
    rintro s ⟨n, rfl⟩
    refine Flat.lowerAccIn p fp hlow hH costModel oracle _ hroot _ ⟨n, Flat.run_eq .., fun m u _ hu => ?_⟩
    rw [Flat.run_eq] at hu; cases hu; exact hsep _ ⟨m, rfl⟩
  -- the source reactor is simulated by the Lin program with factor 1
  obtain ⟨sim₁, hf₁, ⟨i₁, hR₁⟩, hbd⟩ :=
    Flat.lowerBoundary p fp hlow hH oracle costModel start hroot hsep
  let sim := (sim₁.comp (Lin.linSimI (Lin.linearize fp p.mainData) oracle costModel
    (Flat.Reach costModel oracle (fp.init start)) (fun _ h => Lin.reach_next h) hmem)).comp
    (L.sim costModel oracle)
  have hR0 : sim.R ((L.init start).choose, (Lin.measure (fp.init start), i₁)) (0 : Nat) (P'.init start) :=
    ⟨_, ⟨fp.init start, hR₁, ⟨rfl, Lin.rel_init fp p.mainData _⟩, Flat.Reach.refl _⟩,
      (L.init start).choose_spec⟩
  obtain ⟨μ, hμ0, hμ⟩ := sim.schedule hR0 (p.sem_neverStuck oracle costModel oracle 0)
  refine ⟨μ, hμ0, fun j => ?_⟩
  obtain ⟨hmono, -, hc⟩ := hμ j
  obtain ⟨-, ⟨i, s, u, hs, hu, hR'⟩, -⟩ := hμ (j + 1)
  have hs' : s = j + 1 := by
    rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
  subst hs'
  refine ⟨hmono, u, hu, (sim.events_eq hR').symm, fun hh => ?_, ?_⟩
  · -- a reactor-step boundary of the source is one of Lin
    obtain ⟨u₀, ⟨tf, hRR, ⟨-, hrel⟩, -⟩, hL⟩ := hR'
    have hh₀ : u₀.world.halted = false := by rw [← L.world hL]; exact hh
    obtain ⟨body, hcur, hk⟩ := hbd _ j tf hRR (by rw [← hrel.world]; exact hh₀)
    obtain ⟨h1, h2⟩ := Sel.memBoundary hcur hk hrel
    exact L.boundary hL h1 h2
  · rw [Program.sem_clockAt, Program.sem_clockAt] at hc
    have hfac : sim.factor = 1 := by simp [sim, FwdSim.comp, hf₁]; rfl
    rw [hfac] at hc
    have hcp : p.costPrefix oracle costModel (j + 1) =
      p.costPrefix oracle costModel j + p.stepSteps oracle costModel j := rfl
    omega

/-! ## Lin steps and the events they add -/

/-- An extern call from a running world appends one event, of the call's symbol, and halts the
world exactly when the call does not return. -/
theorem extRun_world {oracle : Oracle} {sym : String} {nr : Bool} {args : List ExtArg} {f : Frame}
    {hp : Heap} {w : World} (hw : w.halted = false) :
    ∃ e, (Flat.extRun oracle sym nr args f hp w).2.2 = ⟨w.events ++ [e], nr⟩ ∧ e.sym = sym := by
  cases w; simp only at hw; subst hw
  rw [Flat.extRun_world_eq]
  cases nr <;> simp [World.call, Call.event]

/-- A Lin step from a running world leaves the events as they were or, at an extern call, appends
one event of the call's symbol. -/
theorem step_events {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    {s s' : Lin.State} (h : Lin.step costModel P oracle s = some s') (hh : s.world.halted = false) :
    s'.world.events = s.world.events ∨ ∃ fn sym nr x args n e, P.funs[s.fn]? = some fn ∧
      fn.code[s.pc]? = some (.ext sym nr x args n) ∧ s'.world.events = s.world.events ++ [e] ∧
      e.sym = sym := by
  unfold Lin.step at h
  simp only [hh, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i fn hfn
    split at h
    · cases h
    · rename_i i hi
      by_cases hm : i.memOk s.blocks s.frame = true
      · simp only [hm, ite_true] at h
        cases i with
        | ext sym nr x args n =>
          simp only [Lin.exec, Option.some.injEq] at h
          subst h
          obtain ⟨e, he, hs⟩ := extRun_world (oracle := oracle) (sym := sym) (nr := nr) (args := args)
            (f := s.frame) (hp := s.mem) hh
          exact .inr ⟨fn, sym, nr, x, args, n, e, hfn, hi, by simp [he], hs⟩
        | ret =>
          left; simp only [Lin.exec] at h
          split at h
          · cases h
          · simp only [Option.some.injEq] at h; subst h; rfl
        | _ =>
          left
          first
            | (simp only [Lin.exec, Option.some.injEq] at h; subst h; rfl)
            | (simp only [Lin.exec] at h; split at h <;> simp only [Option.some.injEq] at h <;> subst h <;> rfl)
            | ((simp only [Lin.exec] at h; repeat' split at h) <;> (try simp only [Option.some.injEq] at h) <;> (try subst h) <;> (try rfl) <;> simp_all)
      · simp [hm] at h

/-- A Lin step at an extern call from a running world appends exactly one event. -/
theorem step_ext_events {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    {s s' : Lin.State} (hx : ExtAt P s) (h : Lin.step costModel P oracle s = some s') :
    ∃ e, s'.world.events = s.world.events ++ [e] := by
  obtain ⟨hw, fn, hfn, sym, nr, x, args, n, hi⟩ := hx
  simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h
  split at h
  · simp only [Lin.exec, Option.some.injEq] at h
    subst h
    obtain ⟨e, he, -⟩ := extRun_world (oracle := oracle) (sym := sym) (nr := nr) (args := args)
      (f := s.frame) (hp := s.mem) hw
    exact ⟨e, by simp [he]⟩
  · cases h

/-- A Lin step at a call of the C function `x` from a running world appends the event of the call
`cCallOf`, and halts the world exactly when `x` does not return. -/
theorem step_cCall_world {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle}
    {s s₁ : Lin.State} {x : CFn} {d : Nat} {args : List ExtArg} {n : Nat}
    (hat : CCallAt P s x d args n) (h : Lin.step costModel P oracle s = some s₁) :
    ∃ r, s₁.world = ⟨s.world.events ++
      [(cCallOf x.sym args s.frame s.mem).event r], x.noreturn⟩ := by
  obtain ⟨hw, fn, hfn, hi⟩ := hat
  simp only [Lin.step, hw, hfn, hi, Bool.false_eq_true, ite_false] at h
  split at h
  · simp only [Lin.exec, Option.some.injEq] at h
    subst h
    simp only [Flat.extRun_world_eq, cCallOf]
    simp only [World.call, hw]; cases x.noreturn <;> exact ⟨_, rfl⟩
  · cases h

/-! ## The steps of a run in which the C code answers -/

/-- The step from `s` to `s'` is a call of a C function of `fns` answered by reply `r`, which is
proof-only evidence of the `cCall` case of `CStep`. -/
def CCallShape (costModel : CostModel) (P : Lin.Prog) (fns : List CFn)
    (s s' : Lin.State) (r : Reply) : Prop :=
  ∃ (x : CFn) (d : Nat) (args : List ExtArg) (n : Nat) (es : List Event) (s₁ : Lin.State),
    x ∈ fns ∧ CCallAt P s x d args n ∧ cSig args = some x.kinds ∧
    Lin.step costModel P (Oracle.const r) s = some s₁ ∧
    s' = { s₁ with world := ⟨s.world.events ++ es, x.noreturn⟩,
                   clock := s₁.clock + x.costAt args s.frame s.mem }

/-- Lin state `s` of program `P` is not a running call of a C symbol of `fns`. -/
def NotC (P : Lin.Prog) (fns : List CFn) (s : Lin.State) : Prop :=
  s.world.halted = false → ∀ fn, P.funs[s.fn]? = some fn → ∀ sym nr d args n,
    fn.code[s.pc]? = some (.ext sym nr d args (some n)) → sym ∉ fns.map CFn.sym

/-- A state that is not a running call of a C symbol makes no C call. -/
theorem NotC.not_shape {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {s s' : Lin.State} (hn : NotC P fns s) : ¬ ∃ r, CCallShape costModel P fns s s' r := by
  rintro ⟨r, x, d, args, n, es, s₁, hx, ⟨hw, fn, hfn, hi⟩, -⟩
  exact hn hw fn hfn _ _ _ _ _ hi (List.mem_map_of_mem hx)

/-- A step of `CStep` is Lin's step at a state that is not a running call of a C symbol, or a call
of a C function answered by some reply. -/
theorem CStep.cases' {costModel : CostModel} {P : Lin.Prog} {fns : List CFn}
    {oracle : Oracle} {s s' : Lin.State} (h : CStep costModel P fns oracle s s') :
    (Lin.step costModel P oracle s = some s' ∧ NotC P fns s) ∨
      ∃ r, CCallShape costModel P fns s s' r := by
  cases h with
  | lin hn hs => exact .inl ⟨hs, hn⟩
  | cCall r es hx hat hk hs => exact .inr ⟨r, _, _, _, _, es, _, hx, hat, hk, hs, rfl⟩

/-- A run of `CStep` and what it is run under, which is data: the cost model, the run's
start, the Lin program, its C functions, the machine's oracle and the run. -/
structure CRunData where
  /-- the cost model of Lin's ticks -/
  costModel : CostModel
  /-- the start of the run: its heap and root block -/
  start : Millipede.Start
  /-- the Lin program -/
  P : Lin.Prog
  /-- the C functions the program calls -/
  fns : List CFn
  /-- the oracle of the machine, which answers the program's own system calls -/
  oracle : Oracle
  /-- the states of the run -/
  run : Nat → Lin.State

namespace CRunData

variable (R : CRunData)

open Classical in
/-- The oracle that step `i` of the run consults: the reply the C code gave, at a call of a C
function, and otherwise the machine's oracle. -/
noncomputable def ans (i : Nat) : Oracle :=
  if h : ∃ r, CCallShape R.costModel R.P R.fns (R.run i) (R.run (i + 1)) r then
    Oracle.const (Classical.choose h) else R.oracle

/-- The state that Lin's step reaches from state `i` under the oracle of step `i`, which records
the C call's one event where the run records the C code's events. -/
noncomputable def next (i : Nat) : Lin.State :=
  (Lin.step R.costModel R.P (R.ans i) (R.run i)).getD (R.run i)

/-- The world of the closed run at position `i`: the events of the run with each C call collapsed
to its one event. -/
noncomputable def W : Nat → World
  | 0 => (R.run 0).world
  | i + 1 => ⟨(W i).events ++ (R.next i).world.events.drop (R.run i).world.events.length,
      (R.run (i + 1)).world.halted⟩

/-- The clock of the closed run at position `i`, which does not count the C calls' costs. -/
noncomputable def K : Nat → Nat
  | 0 => (R.run 0).clock
  | i + 1 => K i + ((R.next i).clock - (R.run i).clock)

/-- State `i` of the closed run: the run's state with the collapsed world and the closed clock. -/
noncomputable def lin (i : Nat) : Lin.State := { R.run i with world := R.W i, clock := R.K i }

open Classical in
/-- The source environment of the run: at the collapsed history of an extern call of the run, the
answer of that step's oracle. Only one step of the run makes an extern call at each collapsed
history (`CRunData.ext_unique`). -/
noncomputable def env : Oracle :=
  ⟨fun h c => if hx : ∃ i, ExtAt R.P (R.run i) ∧ (R.W i).events = h then
    (R.ans (Classical.choose hx)).answer (R.run (Classical.choose hx)).world.events c else ⟨0, [], 0⟩⟩

end CRunData

/-- The declared cost of the C calls among the events `es`, under `sys`. -/
def cCost (cSyms : List String) (sys : SysCost) (es : List Event) : Nat :=
  (es.map fun e => if e.sym ∈ cSyms then sys.event e else 0).sum

theorem cCost_append (cSyms : List String) (sys : SysCost) (es fs : List Event) :
    cCost cSyms sys (es ++ fs) = cCost cSyms sys es + cCost cSyms sys fs := by
  simp [cCost]

theorem cCost_keep {cSyms : List String} {sys : SysCost} :
    ∀ {es : List Event}, (∀ e ∈ es, e.sym ∉ cSyms) → cCost cSyms sys es = 0
  | [], _ => rfl
  | e :: es, h => by
    have := cCost_keep (cSyms := cSyms) (sys := sys) (es := es) fun e' he' => h e' (List.mem_cons_of_mem _ he')
    simp only [cCost, List.map_cons, List.sum_cons] at this ⊢
    simp [h e List.mem_cons_self, this]

theorem cCost_le (cSyms : List String) (sys : SysCost) :
    ∀ es : List Event, cCost cSyms sys es ≤ sys.trace es
  | [] => Nat.le_refl _
  | e :: es => by
    have := cCost_le cSyms sys es
    simp only [cCost, SysCost.trace, List.map_cons, List.sum_cons] at this ⊢
    split <;> omega

/-! ## The closed run follows the run -/

namespace CRunData

variable (R : CRunData)

/-- Lin's step from state `i` under the oracle of step `i` reaches `next i`. -/
theorem step_next (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) (i : Nat) :
    Lin.step R.costModel R.P (R.ans i) (R.run i) = some (R.next i) := by
  rcases CStep.cases' (hrun.2 i) with ⟨hs, hn⟩ | hx
  · have ha : R.ans i = R.oracle := by simp only [ans, hn.not_shape, ↓reduceDIte]
    simp only [next, ha, hs, Option.getD_some]
  · have ha : R.ans i = Oracle.const (Classical.choose hx) := by simp only [ans, hx, ↓reduceDIte]
    obtain ⟨x, d, args, n, es, s₁, -, -, -, hs, -⟩ := Classical.choose_spec hx
    simp only [next, ha, hs, Option.getD_some]

/-- Step `i` of the run and the closed step from state `i` reach states that differ only in world
and clock, with one halted flag. The run's step is the closed step, adding only events of symbols
that are not C symbols, or a C call, where the closed step adds the call's one event and the run
adds the C code's events and the call's declared cost under `sys.withC exts`. -/
theorem view (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {exts : List (String × CExt)}
    (hC : CFnsOf exts R.P R.fns) (sys : SysCost) (i : Nat) :
    (∀ w c, ({ R.run (i + 1) with world := w, clock := c } : Lin.State) =
      { R.next i with world := w, clock := c }) ∧
    (R.run (i + 1)).world.halted = (R.next i).world.halted ∧
    (((R.run (i + 1)).world = (R.next i).world ∧ (R.run (i + 1)).clock = (R.next i).clock ∧
        ∀ e ∈ (R.next i).world.events.drop (R.run i).world.events.length,
          e.sym ∉ R.fns.map CFn.sym) ∨
      ∃ e es, (R.next i).world.events = (R.run i).world.events ++ [e] ∧
        e.sym ∈ R.fns.map CFn.sym ∧ (R.run (i + 1)).world.events = (R.run i).world.events ++ es ∧
        (R.run (i + 1)).clock = (R.next i).clock + (sys.withC exts).event e) := by
  have hst := R.step_next hrun i
  rcases CStep.cases' (hrun.2 i) with ⟨hs, hn⟩ | hx
  · -- Lin's own step under the machine's oracle
    have hnx : R.next i = R.run (i + 1) := by
      rw [show R.ans i = R.oracle by simp only [ans, hn.not_shape, ↓reduceDIte], hs] at hst
      exact (Option.some.inj hst).symm
    rw [hnx]
    refine ⟨fun _ _ => rfl, rfl, .inl ⟨rfl, rfl, ?_⟩⟩
    by_cases hh : (R.run i).world.halted = true
    · simp only [Lin.step, hh, ite_true, Option.some.injEq] at hs
      rw [← hs]; simp
    · rcases step_events hs (by simpa using hh) with he | ⟨fn, sym, nr, x, args, n, e, hfn, hi, he, hes⟩
      · rw [he]; simp
      · rw [he]
        simp only [List.drop_left, List.mem_singleton]
        rintro _ rfl
        rw [hes]
        cases n with
        | none => exact hC.apart fn (List.mem_of_getElem? hfn) sym nr x args (List.mem_of_getElem? hi)
        | some n => exact hn (by simpa using hh) fn hfn sym nr x args n hi
  · -- a C call answered by the reply the run used
    have ha : R.ans i = Oracle.const (Classical.choose hx) := by simp only [ans, hx, ↓reduceDIte]
    obtain ⟨x, d, args, n, es, s₁, hxf, hat, hk, hs, he⟩ := Classical.choose_spec hx
    have hnx : R.next i = s₁ := by simp only [next, ha, hs, Option.getD_some]
    obtain ⟨r', hw⟩ := step_cCall_world hat hs
    obtain ⟨cx, hl, hc, -⟩ := hC.declared x hxf
    rw [hnx, he]
    refine ⟨fun _ _ => rfl, by simp [hw], .inr ⟨_, es, by rw [hw], List.mem_map_of_mem hxf, rfl, ?_⟩⟩
    rw [CFn.cost_event x hl hc]

theorem W_events_succ (i : Nat) : (R.W (i + 1)).events =
    (R.W i).events ++ (R.next i).world.events.drop (R.run i).world.events.length := rfl

/-- The collapsed events only grow along the run. -/
theorem W_prefix {i j : Nat} (h : i ≤ j) : (R.W i).events <+: (R.W j).events := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- An extern call of the run adds exactly one collapsed event. -/
theorem W_ext (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {i : Nat}
    (hx : ExtAt R.P (R.run i)) : (R.W (i + 1)).events.length = (R.W i).events.length + 1 := by
  obtain ⟨e, he⟩ := step_ext_events hx (R.step_next hrun i)
  simp [W_events_succ, he]

/-- At most one step of the run makes an extern call at each collapsed history, because each
extern call adds a collapsed event. -/
theorem ext_unique (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {i j : Nat}
    (hi : ExtAt R.P (R.run i)) (hj : ExtAt R.P (R.run j)) (h : (R.W i).events = (R.W j).events) :
    i = j := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have h1 := (R.W_prefix (i := i + 1) hij).length_le
    have h2 := R.W_ext hrun hi
    rw [h] at h2; omega
  · rfl
  · have h1 := (R.W_prefix (i := j + 1) hij).length_le
    have h2 := R.W_ext hrun hj
    rw [← h] at h2; omega

/-- At the collapsed history of an extern call of the run, the environment answers as the step's
oracle does. -/
theorem env_answer (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {i : Nat}
    (hx : ExtAt R.P (R.run i)) (c : Call) :
    R.env.answer (R.W i).events c = (R.ans i).answer (R.run i).world.events c := by
  have hex : ∃ j, ExtAt R.P (R.run j) ∧ (R.W j).events = (R.W i).events := ⟨i, hx, rfl⟩
  have hc := Classical.choose_spec hex
  have heq : Classical.choose hex = i := R.ext_unique hrun hc.1 hx hc.2
  simp only [env, hex, ↓reduceDIte]
  rw [heq]

/-- Along the run, the closed world has the run's halted flag and its events are the run's
collapsed, and the run's clock is the closed clock plus the declared cost of the C calls made. -/
theorem inv (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {exts : List (String × CExt)}
    (hC : CFnsOf exts R.P R.fns) (sys : SysCost) : ∀ i,
    (R.W i).halted = (R.run i).world.halted ∧
    CCollapse (R.fns.map CFn.sym) (R.run i).world.events (R.W i).events ∧
    (R.run i).clock = R.K i + cCost (R.fns.map CFn.sym) (sys.withC exts) (R.W i).events
  | 0 => by
    refine ⟨rfl, ?_, ?_⟩
    · show CCollapse _ (R.run 0).world.events (R.run 0).world.events
      rw [hrun.1]; exact .nil
    · show _ = (R.run 0).clock + cCost _ _ (R.run 0).world.events
      rw [hrun.1]; rfl
  | i + 1 => by
    obtain ⟨-, h2, h3⟩ := inv hrun hC sys i
    obtain ⟨-, -, hcase⟩ := R.view hrun hC sys i
    have hmono := Lin.step_mono R.costModel R.P (R.ans i) _ _ (R.step_next hrun i)
    obtain ⟨t, ht⟩ := hmono.1
    have hk : R.K (i + 1) = R.K i + ((R.next i).clock - (R.run i).clock) := rfl
    have hm2 := hmono.2
    rcases hcase with ⟨hw, hc, hes⟩ | ⟨e, es, hn, he, hr, hc⟩
    · -- an own step: the same events on both sides, which are no C calls
      have hd : (R.next i).world.events.drop (R.run i).world.events.length = t := by
        rw [← ht]; simp
      rw [hd] at hes
      refine ⟨rfl, ?_, ?_⟩
      · rw [R.W_events_succ, hd, hw, ← ht]; exact h2.append_keep hes
      · rw [R.W_events_succ, hd, cCost_append, cCost_keep hes, hc, hk]; omega
    · -- a C call: the run's events collapse onto the call's one event
      have hd : (R.next i).world.events.drop (R.run i).world.events.length = [e] := by
        rw [hn]; simp
      refine ⟨rfl, ?_, ?_⟩
      · rw [R.W_events_succ, hd, hr]; exact h2.append_cCall he es
      · rw [R.W_events_succ, hd, cCost_append, hc, hk]
        simp only [cCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he, ↓reduceIte] at h3 ⊢
        omega

/-- The closed run is the Lin run of the program under the environment `env`. -/
theorem lockstep (hrun : CRunOf R.costModel R.P R.fns R.oracle R.start R.run) {exts : List (String × CExt)}
    (hC : CFnsOf exts R.P R.fns) :
    ∀ i, (Lin.sem R.costModel R.P).run R.env (R.P.init R.start) i = some (R.lin i)
  | 0 => by
    show some (R.P.init R.start) = some { R.run 0 with world := (R.run 0).world, clock := (R.run 0).clock }
    rw [hrun.1]
  | i + 1 => by
    obtain ⟨hag, hh, -⟩ := R.view hrun hC R.costModel.sys i
    obtain ⟨h1, -, -⟩ := R.inv hrun hC R.costModel.sys i
    have hs := step_swap (oracle' := R.env) (w := R.W i) (cl := R.K i) h1
      (fun hx c => R.env_answer hrun hx c) (R.step_next hrun i)
    rw [Sem.run_add_of (lockstep hrun hC i) 1]
    refine Sem.run_one ?_
    show Lin.step R.costModel R.P R.env { R.run i with world := R.W i, clock := R.K i } =
      some { R.run (i + 1) with world := R.W (i + 1), clock := R.K (i + 1) }
    rw [hs, hag]
    simp only [W, K, hh]

end CRunData

/-- `CEnv.Statement` holds: every run of `CStep` of a compiled program with C calls collapses onto
the source run under the environment `CRunData.env` chosen along it. The closed run under that
environment is the Lin run of the program (`CRunData.lockstep`), whose worlds are the run's
collapsed (`CRunData.inv`), so the Lin run's trace equality with the source and its schedule
(`lin_sched`) carry over, and the run's clock exceeds the closed clock by the declared cost of the
C calls, which the source's bound charges through `SysCost.withC exts`. -/
theorem cEnv : CEnv.Statement := by
  intro p fp k c P' fns exts hm hl hs L hC costModel oracle start run hroot hrun hsep cSyms costModel'
  let R : CRunData := ⟨costModel, start, P', fns, oracle, run⟩
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) hs
  have hlin : ∀ i, (Lin.sem costModel P').run R.env (P'.init start) i = some (R.lin i) :=
    R.lockstep hrun hC
  have hinv := R.inv hrun hC costModel.sys
  -- the closed run's states have the run's blocks, so they stay apart
  have hsepL : ∀ n u, (Lin.sem costModel P').run R.env (P'.init start) n = some u → u.blocks.Sep :=
    fun n u hu => by rw [hlin] at hu; cases hu; exact hsep n
  have hsepF := flatSep_of_lin hl hH L costModel R.env hroot hsepL
  -- the Lin run under the environment has the source's trace
  have hns := Lin.lower_linearize_neverStuck p fp hl hH R.env costModel start hroot hsepF
  have hT := (L.traceEq costModel R.env start hns).symm.trans
    (Lin.lower_linearize_traceEq p fp hl hH R.env costModel start hroot hsepF)
  have htr : ∀ i, (Lin.sem costModel P').traceAt R.env (P'.init start) i = (R.W i).events := fun i => by
    simp only [Sem.traceAt, hlin i]; rfl
  refine ⟨R.env, fun i => ?_, fun j => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hT.1 i
    exact ⟨j, _, (hinv i).2.1, by rw [← htr]; exact hj⟩
  · obtain ⟨i, hi⟩ := hT.2 j
    exact ⟨i, _, by rw [← htr]; exact hi, (hinv i).2.1⟩
  -- the schedule of the Lin run gives the reactor steps' positions
  obtain ⟨μ, hμ0, hμ⟩ := lin_sched hl hH L costModel R.env hroot hsepL
  have hev : ∀ j, (R.W (μ (j + 1))).events = p.events R.env j := fun j => by
    obtain ⟨-, u, hu, he, -⟩ := hμ j
    rw [hlin] at hu; cases hu; exact he
  have hbefore : ∀ j, (R.W (μ j)).events = eventsBefore p R.env j := fun j => by
    cases j with
    | zero => rw [hμ0]; show (run 0).world.events = []; rw [hrun.1]; rfl
    | succ j => exact hev j
  have hclk : ∀ n, (Lin.sem costModel P').clockAt R.env (P'.init start) n = R.K n := fun n => by
    simp only [Sem.clockAt, hlin n]; rfl
  refine ⟨μ, hμ0, fun j => ?_⟩
  obtain ⟨hle, u, hu, -, hbd, hc⟩ := hμ j
  rw [hlin] at hu; cases hu
  rw [hclk, hclk] at hc
  have h1 : (R.W (μ (j + 1))).halted = (run (μ (j + 1))).world.halted := (hinv _).1
  have h3 : (run (μ (j + 1))).clock = R.K (μ (j + 1)) +
      cCost cSyms (costModel.sys.withC exts) (R.W (μ (j + 1))).events := (hinv _).2.2
  have h3' : (run (μ j)).clock = R.K (μ j) +
      cCost cSyms (costModel.sys.withC exts) (R.W (μ j)).events := (hinv _).2.2
  obtain ⟨t, ht⟩ := R.W_prefix hle
  refine ⟨hle, fun hh => hbd (by show (R.W _).halted = false; rw [h1]; exact hh),
    by rw [← hev j]; exact (hinv _).2.1, ?_⟩
  -- the run's clock is the closed clock plus the declared cost of the C calls made
  have e1 : p.events R.env j = eventsBefore p R.env j ++ t := by rw [← hev j, ← ht, hbefore]
  have hst := p.stepSteps_le_stepCost R.env costModel j
  have hcc := cCost_le cSyms (costModel.sys.withC exts) t
  show (run (μ (j + 1))).clock - (run (μ j)).clock ≤ p.stepCost j R.env costModel +
    ((costModel.sys.withC exts).trace (p.events R.env j) -
      (costModel.sys.withC exts).trace (eventsBefore p R.env j))
  rw [h3, h3', hev j, hbefore, e1, SysCost.trace_append, cCost_append]
  omega

end Millipede.Comp.X64
