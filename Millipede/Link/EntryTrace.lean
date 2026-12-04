module

public import Millipede.Link.EntryStart

@[expose] public section

/-!
# The run of the entry module from its own open run

The module that holds the entry function runs its entry function in its open semantics, where a
call of an import is one step. From the loader's start the machine runs along that open run
(`EntryCtx.run`). This module shows that the machine runs the source program `p` when the open run
does, which `OpenRuns` states: the open run never gets stuck, has `p`'s trace and reaches a
reactor-step boundary after each of `p`'s reactor steps, with an open clock that advances by at
most the source's steps in each reactor step.

Theorem map:
- `chain_of_step`: marks chosen one reactor step at a time.
- `OpenRuns.of_le`: an open run of a program runs every program with its events and no fewer
  steps per reactor step.
- `ORc.zero_of_boundary`: at a reactor-step boundary the potential of a related state is `0`.
- `EntryCtx.steps`: the machine runs each reactor step within the source's steps. Between two
  boundaries the machine's count plus the potential grows by at most the open clock's advance
  (`orc_upto`), and the potential is `0` at a boundary (`ORc.zero_of_boundary`).
- `EntryCtx.sound`: the conclusion of `EntrySound` for one start, from `EntryCtx.run` (never stuck,
  trace, stack) and `EntryCtx.steps`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Marks chosen one at a time: when `Q 0 0` holds and every `Q k a` has a `b ≥ a` with
`Q (k + 1) b`, there is a sequence `μ` from `0` that never decreases with `Q k (μ k)` at every `k`.
Each mark is chosen from the one before it. -/
theorem chain_of_step (Q : Nat → Nat → Prop) (h0 : Q 0 0)
    (hs : ∀ k a, Q k a → ∃ b, a ≤ b ∧ Q (k + 1) b) :
    ∃ μ : Nat → Nat, μ 0 = 0 ∧ ∀ k, μ k ≤ μ (k + 1) ∧ Q k (μ k) := by
  let g : (k : Nat) → {a // Q k a} := fun k => Nat.rec (motive := fun k => {a // Q k a}) ⟨0, h0⟩
    (fun k x => ⟨Classical.choose (hs k x.1 x.2), (Classical.choose_spec (hs k x.1 x.2)).2⟩) k
  exact ⟨fun k => (g k).1, rfl, fun k => ⟨(Classical.choose_spec (hs k (g k).1 (g k).2)).1, (g k).2⟩⟩

/-- An open run that runs program `q` runs every program `p` with `q`'s events whose reactor steps
take at least `q`'s steps, such as a program that `q` optimizes. The marks stay, and each step bound
grows. -/
theorem OpenRuns.of_le {p q : Program} {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {oracle : Oracle} {s₁ : Lin.State} (he : q.events oracle = p.events oracle)
    (hs : ∀ k, q.stepSteps oracle costModel k ≤ p.stepSteps oracle costModel k)
    (O : OpenRuns q costModel P I oracle s₁) : OpenRuns p costModel P I oracle s₁ := by
  obtain ⟨μ, h0, hμ⟩ := O.marks
  refine ⟨O.neverStuck, he ▸ O.trace, μ, h0, fun k => ?_⟩
  obtain ⟨hle, s, hs', hev, hb, hc⟩ := hμ k
  exact ⟨hle, s, hs', by rw [hev, he], hb, Nat.le_trans hc (Nat.add_le_add_left (hs k) _)⟩

section Boundary
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom}
  {avoid : UInt64 → Bool}

/-- At a reactor-step boundary the potential of a state related by `ORc` is `0`: a running state
there has no activation suspended and is at the reactor loop's test `jz 1`, whose certified
potential the budget check sets to `0`, and a halted state has potential `0`. -/
theorem ORc.zero_of_boundary (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    {oracle : Oracle} {m₀ : MState Millipede.X64.Regs} {s : Lin.State}
    {t : Millipede.X64.M.State} {q : Int} {wr : List (UInt64 × Nat)} {lent : List Block}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt wr lent oracle m₀ s t q)
    (hb : AtBoundary P s) : q = 0 := by
  rcases hR with ⟨hM, -, hp, rfl, -⟩ | ⟨-, -, rfl⟩
  · obtain ⟨hst, fn, l, hf, hi⟩ := hb (Sel.pkg_run _ _ _ _ hM.1).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := Sel.funsOk_local H.budget s.fn fn hf s.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [Sel.instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [Sel.pot_eq hv, hst, hok.2]; rfl
  · rfl

end Boundary

open Millipede.X64 in
/-- The entry module from the loader's start runs each reactor step of the source program `p`
within the steps the source semantics takes in it, when the open run of its entry function from
Lin's start runs `p` (`OpenRuns`) as long as it keeps its blocks apart while its calls of imports meet
their preconditions (`OApartWhile`), which the start gives (`EntryCtx.apart`). The marks are the machine times at which the machine reaches
states related to the open run's boundary states. Between two marks the machine's count plus the
potential grows by at most the open clock's advance (`orc_upto`), and the potential is `0` at a
boundary. Before the first mark the entry sequence is paid by `main`'s certified entry potential. -/
theorem EntryCtx.steps {p : Program} {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    (hopen : ∀ lo N, Sel.Region s₀.mem lo N →
      OApartWhile costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
        (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
          T.selProg (T.symAt symTab) lo N oracle s₀) →
      OpenRuns p costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
        (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
          T.selProg (T.symAt symTab) lo N oracle s₀)) :
    (Machine.run x64Linux s₀ oracle).StepsWithin (p.events oracle)
      (fun k => p.stepSteps oracle costModel k) := by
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
    have h1 : O.clockAt oracle s₁ (μ (k + 1)) ≤ O.clockAt oracle s₁ (μ k) + p.stepSteps oracle costModel k := by
      obtain ⟨-, -, -, -, -, h⟩ := hμ k; exact h
    cases k with
    | zero =>
      have h2 : ((f 1).1.2.1.2 : Int) + (f 1).1.2.2 + O.clockAt oracle s₁ (μ 0) ≤
          (f 0).1.2.1.2 + (f 0).1.2.2 + O.clockAt oracle s₁ (μ 1) := (hspec 0).2.1
      have h3 : (f 1).1.2.2 = 0 := (hspec 0).2.2
      have h1' : O.clockAt oracle s₁ (μ 1) ≤ O.clockAt oracle s₁ (μ 0) + p.stepSteps oracle costModel 0 := h1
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
/-- The entry module runs the source program `p` from a start that `EntryCtx` describes, when the
open run of its entry function runs `p` (`OpenRuns`) when it keeps its blocks apart while its calls
of imports meet their preconditions, and the entry function's open bound is within
`p`'s stack: the machine never gets stuck, has `p`'s trace, keeps its stack within `p`'s bound and
runs each reactor step within `p`'s steps. The machine runs along the open run (`EntryCtx.run`),
whose stack lies within the open bound below the start's stack pointer, and `EntryCtx.steps`
bounds the reactor steps. -/
theorem EntryCtx.sound {p : Program} {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    (hopen : ∀ lo N, Sel.Region s₀.mem lo N →
      OApartWhile costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
        (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
          T.selProg (T.symAt symTab) lo N oracle s₀) →
      OpenRuns p costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
        (mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) (viewP T.out T.passes)
          T.selProg (T.symAt symTab) lo N oracle s₀))
    (hstack : openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤
      p.stackOwn x64Linux.frameModel) :
    let m := Machine.run x64Linux s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Linux.costModel) := by
  obtain ⟨lo, N, hR, S, -⟩ := E.estart
  have O := hopen lo N hR (E.apart S oracle)
  -- the machine runs along the open run, which never gets stuck and has `p`'s trace
  obtain ⟨h1, h2, h3, -⟩ := orun_main S oracle
    (Part.entryInv E.compiled E.top E.len E.shape
      (E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle))) O.neverStuck
  refine ⟨h1, h2.symm.trans O.trace, fun n t hn => ?_,
    (E.steps oracle hopen).mono fun k => p.stepSteps_le_stepCost oracle _ k⟩
  -- the stack: within the open bound below the start's stack pointer
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [S.init.sp]
  exact Nat.le_trans (h3 n t ht) hstack
