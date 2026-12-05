module

public import Millipede.Link.EntryStart

@[expose] public section

/-!
# The machine runs the entry module's open run within its marks

The module that holds the entry function runs its entry function in its open semantics, where a
call of an import is one step, and from the loader's start the machine runs along that open run
(`EntryCtx.run`). When the open run never gets stuck, stays within some events and reaches a
reactor-step boundary after each reactor step within a bound (`ORuns`), the machine does the same:
it has those events as its trace and runs each reactor step within the bound.

## Theorem map

- `ORc.zero_of_boundary`: at a reactor-step boundary the potential of a related state is `0`.
- `EntryCtx.steps`: the machine runs each reactor step within the open run's bound. Between two
  marks the machine's count plus the potential grows by at most the open clock's advance
  (`orc_upto`), and the potential is `0` at a boundary (`ORc.zero_of_boundary`).
- `EntryCtx.sound`: the conclusion of `EntryPlacedSound` for one start, from `EntryCtx.run` (never
  stuck, trace, stack), `ORuns.traceEq` and `EntryCtx.steps`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- At a reactor-step boundary the potential of a state related by `ORc` is `0`: a running state
there has no activation suspended and is at the reactor loop's test `jz 1`, whose certified
potential the budget check sets to `0`, and a halted state has potential `0`. -/
theorem ORc.zero_of_boundary {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
    {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom} {avoid : UInt64 → Bool}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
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

/-- The open run of the entry module `T`'s view from every initial state whose root block holds the
entry function's data and whose run keeps its blocks apart while its calls of imports meet their
preconditions and lend bytes of its blocks runs `events` within `bound` per reactor step (`ORuns`).
This is proof-only. -/
def EntryOpen (T : Part) (imps : List Export) (oracle : Oracle) (events : Nat → List Event)
    (bound : Nat → Nat) : Prop :=
  ∀ st : Millipede.Start, st.root.size = (viewP T.out T.passes).mainData →
    OApartSafeWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) [] →
    ORuns Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) events bound

open Millipede.X64 in
/-- The entry module from the loader's start runs each reactor step within `bound` when the open
run of its entry function runs `events` within `bound` (`EntryOpen`). The marks are the machine
times at which the machine reaches states related to the open run's boundary states. Between two
marks the machine's count plus the potential grows by at most the open clock's advance
(`orc_upto`), and the potential is `0` at a boundary. Before the first mark the entry sequence is
paid by `main`'s certified entry potential. -/
theorem EntryCtx.steps {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    {events : Nat → List Event} {bound : Nat → Nat} (hopen : EntryOpen T imps oracle events bound) :
    (Machine.run x64Linux s₀ oracle).StepsWithin events bound := by
  obtain ⟨lo, N, -, S, v, hv, hev⟩ := E.estart
  have H := S.hyp
  let P := viewP T.out T.passes
  let s₁ := mainLin T.k (Compile.x64C T.o) T.o.sel (.fixed T.passes.lv) P T.selProg (T.symAt symTab) lo N
    oracle s₀
  let O := mainSem T.k P imps costModel
  obtain ⟨hmeet, hlend⟩ := E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle)
  have hinv : ∀ n x, O.run oracle s₁ n = some x → OInv T.k (Compile.x64C T.o) P imps P.main oracle x :=
    Part.entryInv E.compiled E.top E.len hmeet hlend
  obtain ⟨μ, hμ0, hμ⟩ := (hopen _ (Sel.calleeFn_main_data _) (E.apart S oracle)).marks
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
  -- the chain, chosen one boundary at a time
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
run of its entry function runs them within `bound` per reactor step (`EntryOpen`), the entry
function's open bound is within `stack` and `bound` is within `cost`: the machine never gets stuck,
has the trace `events`, keeps its stack within `stack` and runs each reactor step `k` within
`cost k`. The machine runs along the open run (`EntryCtx.run`), whose stack lies within the open
bound below the start's stack pointer, and `EntryCtx.steps` bounds the reactor steps. -/
theorem EntryCtx.sound {T : Part} {imps : List Export}
    {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String} {sz : Nat}
    {s₀ : MState Regs} (E : EntryCtx T imps symTab Ctx entry sz s₀) (oracle : Oracle)
    {events : Nat → List Event} {bound cost : Nat → Nat} {stack : Nat}
    (hopen : EntryOpen T imps oracle events bound) (hcost : ∀ k, bound k ≤ cost k)
    (hstack : openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤
      stack) :
    let m := Machine.run x64Linux s₀ oracle
    m.NeverStuck ∧ TraceEq m.trace events ∧ m.StackWithin stack ∧ m.StepsWithin events cost := by
  obtain ⟨lo, N, -, S, -⟩ := E.estart
  obtain ⟨hns, htr⟩ := (hopen _ (Sel.calleeFn_main_data _) (E.apart S oracle)).traceEq
  obtain ⟨hmeet, hlend⟩ := E.calls oracle _ (Sel.calleeFn_main_data _) (E.apart S oracle)
  -- the machine runs along the open run, which never gets stuck and has the trace `events`
  obtain ⟨h1, h2, h3, -⟩ := orun_main S oracle (Part.entryInv E.compiled E.top E.len hmeet hlend) hns
  refine ⟨h1, h2.symm.trans htr, fun n t hn => ?_, (E.steps oracle hopen).mono hcost⟩
  -- the stack: within the open bound below the start's stack pointer
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [S.init.sp]
  exact Nat.le_trans (h3 n t ht) hstack

end Millipede.Comp.X64
