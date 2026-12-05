module

public import Millipede.Link.EntryTrace
public import Millipede.Link.PassBoundary

@[expose] public section

/-!
# Open runs within a given bound per reactor step

The open run of an entry function runs a source program when it never gets stuck, has the
program's trace and reaches a reactor-step boundary after each of the program's reactor steps
(`OpenRuns`). That predicate charges each reactor step the steps the program itself takes in it.
A root module compiled by interface knows the program it runs only through its events and its
static bounds, so its open run is charged a bound given per reactor step instead, which
`OpenRunsAt` states: the run never gets stuck, has the given events as its trace and reaches a
boundary after each reactor step within the given bound.

## Theorem map

- `OpenRuns.toAt`: an open run of a program is an open run at the program's events and steps.
- `ORuns.openRunsAt` and `ORuns.of_openRunsAt` move between `OpenRunsAt` and the `ORuns` that
  `PassBoundary.chain` carries through the passes, which already takes any bound.
- `EntryCtx.stepsAt`: the machine from the loader's start runs each reactor step within the bound
  of an open run at it. It is `EntryCtx.steps` with the bound given.
- `EntryCtx.soundAt`: the conclusion of `EntrySound` for one start, with the step bound of
  every reactor step at most the program's `stepCost`, from `EntryCtx.run` and `EntryCtx.stepsAt`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The open run of program `P` with the imports `I` from `s₁` runs the events `events` within the
bound `bound` per reactor step (proof-only). It never gets stuck, has `events` as its trace, and it
is at a reactor-step boundary at each of the marks `μ (k + 1)`, with the events `events k`, after an
advance of the open clock since the mark `μ k` of at most `bound k`. -/
structure OpenRunsAt (costModel : CostModel) (P : Lin.Prog) (I : ImpMap) (oracle : Oracle)
    (s₁ : Lin.State) (events : Nat → List Event) (bound : Nat → Nat) : Prop where
  /-- the open run never gets stuck -/
  neverStuck : (osem costModel P I).NeverStuck oracle s₁
  /-- the open run has the trace `events` -/
  trace : TraceEq ((osem costModel P I).traceAt oracle s₁) events
  /-- the marks of the reactor-step boundaries -/
  marks : OMarks costModel P I oracle s₁ events bound

/-- An open run of source program `p` is an open run at `p`'s events and steps per reactor step. -/
theorem OpenRuns.toAt {p : Program} {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {oracle : Oracle} {s₁ : Lin.State} (O : OpenRuns p costModel P I oracle s₁) :
    OpenRunsAt costModel P I oracle s₁ (p.events oracle) (p.stepSteps oracle costModel) :=
  ⟨O.neverStuck, O.trace, O.marks⟩

/-- An open run within a larger bound per reactor step: the marks stay. -/
theorem OpenRunsAt.mono {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₁ : Lin.State} {events : Nat → List Event} {bound bound' : Nat → Nat}
    (O : OpenRunsAt costModel P I oracle s₁ events bound) (hb : ∀ k, bound k ≤ bound' k) :
    OpenRunsAt costModel P I oracle s₁ events bound' := by
  obtain ⟨μ, h0, hμ⟩ := O.marks
  refine ⟨O.neverStuck, O.trace, μ, h0, fun k => ?_⟩
  obtain ⟨hle, s, hs, hev, hbd, hc⟩ := hμ k
  exact ⟨hle, s, hs, hev, hbd, Nat.le_trans hc (Nat.add_le_add_left (hb k) _)⟩

/-- An open run with the marks and the trace bound of `ORuns` runs its events within its bound
(`OpenRunsAt`): its events after every number of steps lie within `events`, and `events k` are the
events at the mark of reactor step `k`. -/
theorem ORuns.openRunsAt {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₁ : Lin.State} {events : Nat → List Event} {bound : Nat → Nat}
    (O : ORuns costModel P I oracle s₁ events bound) :
    OpenRunsAt costModel P I oracle s₁ events bound := by
  refine ⟨fun n => by obtain ⟨u, hu⟩ := O.run n; rw [hu]; rfl, ⟨O.trace, fun m => ?_⟩, O.marks⟩
  obtain ⟨μ, -, hμ⟩ := O.marks
  obtain ⟨-, s, hs, hev, -⟩ := hμ m
  refine ⟨μ (m + 1), ?_⟩
  unfold Sem.traceAt; rw [hs]
  show events m <+: s.world.events
  rw [hev]; exact List.prefix_refl _

/-- An open run at `events` within `bound` that calls each import on its precondition has `ORuns`
at them. -/
theorem ORuns.of_openRunsAt {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {s₁ : Lin.State} {events : Nat → List Event} {bound : Nat → Nat}
    (O : OpenRunsAt costModel P I oracle s₁ events bound) (hC : CallsMeet costModel P I oracle s₁) :
    ORuns costModel P I oracle s₁ events bound :=
  ⟨hC, fun n => Option.isSome_iff_exists.1 (O.neverStuck n), O.marks, O.trace.1⟩

/-- The open run of the entry function of the entry module `T`, from the state that the loader's
start `s₀` relates to Lin's start, at the events `events` within `bound` per reactor step, under
every stack region of the start whose run keeps its blocks apart while its calls of imports meet
their preconditions. This is proof-only. -/
def EntryOpenAt (T : Part) (imps : List Export) (symTab : String → Option UInt64)
    (s₀ : MState Millipede.X64.Regs) (oracle : Oracle) (events : Nat → List Event)
    (bound : Nat → Nat) : Prop :=
  ∀ lo N, Sel.Region s₀.mem lo N →
    OApartWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
        T.selProg (T.symAt symTab) lo N oracle s₀) →
    OpenRunsAt Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
        T.selProg (T.symAt symTab) lo N oracle s₀) events bound

open Millipede.X64 in
/-- The entry module from the loader's start runs each reactor step within `bound` when the open
run of its entry function runs `events` within `bound` (`EntryOpenAt`). This is `EntryCtx.steps`
with the bound given: the marks are the machine times at which the machine reaches states related
to the open run's boundary states. Between two marks the machine's count plus the potential grows by
at most the open clock's advance (`orc_upto`), and the potential is `0` at a boundary. Before the
first mark the entry sequence is paid by `main`'s certified entry potential. -/
theorem EntryCtx.stepsAt {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    {events : Nat → List Event} {bound : Nat → Nat}
    (hopen : EntryOpenAt T imps symTab s₀ oracle events bound) :
    (Machine.run x64Linux s₀ oracle).StepsWithin events bound := by
  obtain ⟨lo, N, hR, S, v, hv, hev⟩ := E.estart
  have H := S.hyp
  let P := viewP T.out T.passes
  let s₁ := mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) P T.selProg (T.symAt symTab) lo N
    oracle s₀
  let O := mainSem T.k P imps costModel
  have hinv : ∀ n x, O.run oracle s₁ n = some x → OInv T.k (Compile.x64C T.o) P imps P.main oracle x :=
    Part.entryInv E.compiled E.top E.len E.shape (E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle))
  obtain ⟨-, -, ⟨μ, hμ0, hμ⟩⟩ := hopen lo N hR (E.apart S oracle)
  -- the chain of boundary states: machine step, machine state and potential
  let Pk : Nat → Nat × M.State × Int → Prop := fun k x =>
    ∃ s, O.run oracle s₁ (μ k) = some s ∧ M.run oracle (s₀, 0) x.1 = some x.2.1 ∧
      ORc T.k (Compile.x64C T.o) T.o.sel P T.selProg (T.symAt symTab) lo N (.fixed T.passes.lv) Ctx
        T.passes.pot.get .main [] [] oracle s₀ s x.2.1 x.2.2 ∧
      OSp T.k (Compile.x64C T.o) P imps (botRoot P .main) lo N x.2.1.1
  have key : ∀ k x, Pk k x → ∃ y, Pk (k + 1) y ∧ x.1 ≤ y.1 ∧
      (y.2.1.2 : Int) + y.2.2 + O.clockAt oracle s₁ (μ k) ≤
        x.2.1.2 + x.2.2 + O.clockAt oracle s₁ (μ (k + 1)) ∧ y.2.2 = 0 := by
    intro k x ⟨s, hs, hx, hRc, hsp⟩
    obtain ⟨hle, s', hs', -, hb, -⟩ := hμ k
    have hd : O.run oracle s (μ (k + 1) - μ k) = some s' := by
      rw [← Sem.run_add_of hs, Nat.add_sub_cancel' hle]; exact hs'
    obtain ⟨e, t', q', hrun, hRc', hle', hall, -⟩ := orc_upto H (by simp) (μ (k + 1) - μ k) hRc hsp
      (fun n y _ hy => ⟨hinv (μ k + n) y (by rw [Sem.run_add_of hs]; exact hy), fun _ => .nil⟩) hd
    have hc : ∀ {j : Nat} {w : Lin.State}, O.run oracle s₁ j = some w → O.clockAt oracle s₁ j = w.clock :=
      fun hw => by simp only [Sem.clockAt, hw]; rfl
    refine ⟨(x.1 + e, t', q'), ⟨s', hs', by rw [Sem.run_add_of hx]; exact hrun, hRc',
      hall e (Nat.le_refl _) t' hrun⟩, Nat.le_add_right _ _, ?_, ORc.zero_of_boundary H hRc' hb⟩
    rw [hc hs, hc hs']
    exact hle'
  -- the start: `main`'s entry sequence, with the potential of `main`'s entry
  obtain ⟨m₁, hst₁, hR₁, hall₁⟩ := S.entry oracle
  have hP0 : Pk 0 (_, (m₁, _), Sel.pot P T.passes.pot.get s₁) :=
    ⟨_, by rw [hμ0]; rfl, hst₁, hR₁, hall₁ _ (Nat.le_refl _) _ hst₁⟩
  have hentry0 : ((counts T.k (Compile.x64C T.o) T.o.sel
      ((RegAlloc.LiveFn.fixed T.passes.lv).live P)).entry P : Int) + Sel.pot P T.passes.pot.get s₁ ≤ 0 := by
    have hne : T.passes.p ≠ [] := by
      obtain ⟨fn, hfn⟩ := Part.top_fn E.compiled.run E.top
      rintro h; simp [h] at hfn
    have hlv : (RegAlloc.LiveFn.fixed T.passes.lv).live P = some T.passes.lv := by
      simp only [P, RegAlloc.LiveFn.fixed, E.compiled.run.viewCheck hne, ite_true]
    rw [hlv, Sel.pot_eq (show T.passes.pot.get s₁.fn s₁.pc = some v from hv)]
    simpa [P, s₁, Sel.stackPot, Lin.Prog.init] using hev
  obtain ⟨f, hentry, hspec⟩ : ∃ f : (k : Nat) → {x : Nat × M.State × Int // Pk k x},
      ((f 0).1.2.1.2 : Int) + (f 0).1.2.2 ≤ 0 ∧ ∀ k, (f k).1.1 ≤ (f (k + 1)).1.1 ∧
      ((f (k + 1)).1.2.1.2 : Int) + (f (k + 1)).1.2.2 + O.clockAt oracle s₁ (μ k) ≤
        (f k).1.2.1.2 + (f k).1.2.2 + O.clockAt oracle s₁ (μ (k + 1)) ∧
      (f (k + 1)).1.2.2 = 0 :=
    let F : (k : Nat) → {x : Nat × M.State × Int // Pk k x} := fun k =>
      @Nat.rec (fun k => {x : Nat × M.State × Int // Pk k x}) ⟨_, hP0⟩
        (fun k ih => ⟨Classical.choose (key k ih.1 ih.2), (Classical.choose_spec (key k ih.1 ih.2)).1⟩) k
    ⟨F, hentry0, fun k => (Classical.choose_spec (key k (F k).1 (F k).2)).2⟩
  -- the machine's clock at each chain state
  have hclk : ∀ k, M.clockAt oracle (s₀, 0) (f k).1.1 = (f k).1.2.1.2 := fun k => by
    obtain ⟨-, -, hx, -⟩ := (f k).2
    simp only [Sem.clockAt, hx]; rfl
  have hO0 : O.clockAt oracle s₁ (μ 0) = 0 := by rw [hμ0]; rfl
  refine Machine.Exec.StepsWithin.of_instrs _ ⟨fun k => match k with
    | 0 => 0
    | k + 1 => (f (k + 1)).1.1, rfl, fun k => ⟨?_, ?_, ?_⟩⟩
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact (hspec (k + 1)).1
  · obtain ⟨s, hs, hx, hRc, -⟩ := (f (k + 1)).2
    obtain ⟨-, s', hs', hev', -⟩ := hμ k
    rw [hs] at hs'; cases hs'
    show M.traceAt oracle (s₀, 0) (f (k + 1)).1.1 = _
    simp only [Sem.traceAt, hx]
    show (f (k + 1)).1.2.1.1.world.events = _
    rw [hRc.world, hev']
  · show M.clockAt oracle (s₀, 0) (f (k + 1)).1.1 - M.clockAt oracle (s₀, 0) _ ≤ _
    have h1 : O.clockAt oracle s₁ (μ (k + 1)) ≤ O.clockAt oracle s₁ (μ k) + bound k := by
      obtain ⟨-, -, -, -, -, h⟩ := hμ k; exact h
    cases k with
    | zero =>
      have h2 : ((f 1).1.2.1.2 : Int) + (f 1).1.2.2 + O.clockAt oracle s₁ (μ 0) ≤
          (f 0).1.2.1.2 + (f 0).1.2.2 + O.clockAt oracle s₁ (μ 1) := (hspec 0).2.1
      have h3 : (f 1).1.2.2 = 0 := (hspec 0).2.2
      have h1' : O.clockAt oracle s₁ (μ 1) ≤ O.clockAt oracle s₁ (μ 0) + bound 0 := h1
      rw [hclk]
      show _ - M.clockAt oracle (s₀, 0) 0 ≤ _
      simp only [Sem.clockAt]
      show (f 1).1.2.1.2 - 0 ≤ _
      omega
    | succ k =>
      have h2 := (hspec (k + 1)).2.1
      have h3 := (hspec k).2.2
      have h4 := (hspec (k + 1)).2.2
      rw [hclk, hclk]
      omega

open Millipede.X64 in
/-- The entry module runs the events `events` from a start that `EntryCtx` describes, when the open
run of its entry function runs them within `bound` per reactor step (`EntryOpenAt`), the entry
function's open bound is within `stack` and `bound` is within `cost`: the machine never gets stuck,
has the trace `events`, keeps its stack within `stack` and runs each reactor step `k` within
`cost k`. The machine runs along the open run (`EntryCtx.run`), whose stack lies within the open
bound below the start's stack pointer, and `EntryCtx.stepsAt` bounds the reactor steps. -/
theorem EntryCtx.soundAt {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    {events : Nat → List Event} {bound cost : Nat → Nat} {stack : Nat}
    (hopen : EntryOpenAt T imps symTab s₀ oracle events bound) (hcost : ∀ k, bound k ≤ cost k)
    (hstack : openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤
      stack) :
    let m := Machine.run x64Linux s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace events ∧ m.StackWithin stack ∧ m.StepsWithin events cost := by
  obtain ⟨lo, N, hR, S, -⟩ := E.estart
  have O := hopen lo N hR (E.apart S oracle)
  -- the machine runs along the open run, which never gets stuck and has the trace `events`
  obtain ⟨h1, h2, h3, -⟩ := orun_main S oracle
    (Part.entryInv E.compiled E.top E.len E.shape
      (E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle))) O.neverStuck
  refine ⟨h1, h2.symm.trans O.trace, fun n t hn => ?_, (E.stepsAt oracle hopen).mono hcost⟩
  -- the stack: within the open bound below the start's stack pointer
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [S.init.sp]
  exact Nat.le_trans (h3 n t ht) hstack

end Millipede.Comp.X64
