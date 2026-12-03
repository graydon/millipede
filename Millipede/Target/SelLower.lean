module

public import Millipede.Target.SelSim
public import Millipede.Compile.LowerStack
public import Millipede.Compile.LowerFinal

@[expose] public section

/-!
# Selection composed with the lowering

`select_lower_sound` and `select_lower_cost` state the results of `select_sound`, `select_stack`
and the cost argument of `Millipede.Target.SelSim` from the source program, by composing the
selection simulation with the lowering and `linearize`, citing the lowering's headline theorems
`Flat.lowerAccIn`, `Flat.lower_sound` and `Flat.lowerBoundary`, so they hold for every program whose
lowering meets the memory refinement's hypotheses `Flat.MemHyp`.

The lowering's soundness needs every reachable Flat state to keep its live blocks apart, which only
the machine's stack layout guarantees. `lower_sep` gets it by `FwdSimOn.close` applied to the
simulation of Flat by the machine, linearization then the refinement `L` then selection
(`FwdSimOn.comp`): every related Flat state has the blocks of a machine-related Lin state, which
`SimR.sep` keeps apart, and `lowerAccIn` gives the accesses inside live blocks along such a run.
`lower_lin_sim` then composes the lowering's simulation with linearization, and
`select_lower_sound` and `select_lower_cost` follow as before.

See doc/design/compiler.md.
-/

namespace Millipede.Sel

open Flat (Operand)

variable {A : Asm.Arch} {abi : Abi A.isa}

/-! ## Composition with the lowering -/

theorem matchK_nil {P : Lin.Prog} {f : Nat} {k : List Flat.Kont} {pc : Nat} {stk : List Lin.Act}
    (h : Lin.MatchK P f k pc stk) : k = [] → stk = [] := by
  induction h with
  | stop _ => intro; rfl
  | seq _ _ _ => intro h; cases h
  | loop _ _ _ _ => intro h; cases h
  | ret _ _ _ _ _ => intro h; cases h
  | jmp _ _ ih => exact ih

/-- At a reactor-step boundary, where the Flat state runs the reactor loop with nothing pending, Lin
is at the reactor loop's test `jz 1` with an empty stack. -/
theorem memBoundary {P : Lin.Prog} {t : Flat.State} {u : Lin.State} {body : Flat.Stmt}
    (hcur : t.cur = .while .skip (.imm 1) body) (hk : t.kont = []) (hrel : Lin.Rel P t u) :
    u.stack = [] ∧ ∃ fn l, P.funs[u.fn]? = some fn ∧ fn.code[u.pc]? = some (.jz (.imm 1) l) := by
  have hc := hrel.cur
  rw [hcur] at hc
  obtain ⟨-, hjz, -, -⟩ := Lin.Compiled.while hc
  obtain ⟨fn, hf, hi⟩ := hjz.fetch1
  refine ⟨?_, fn, _, hf, by simpa [Lin.Stmt.len] using hi⟩
  have hk2 := hrel.kont
  rw [hk] at hk2
  exact matchK_nil hk2 rfl

theorem linearize_mainData (fp : Flat.Prog) (mainData : Nat) :
    (Lin.linearize fp mainData).mainData = mainData := by
  simp [Lin.Prog.mainData, Lin.linearize_main]

section Pipeline
variable {p : Program} {fp : Flat.Prog} {P' : Lin.Prog} {S' : SimPkg abi P'} {kL cL : Nat}

open RegAlloc (Lock)

/-- Every Flat state that the lowered program reaches from the selection package's start keeps its
live blocks apart and makes its memory access inside a live block. `FwdSimOn.close` applies to the
simulation of Flat by the machine through Lin and its refinement `L`: every related Flat state has
the blocks of a Lin state related to the machine, which `SimR.sep` keeps apart, and `lowerAccIn`
gives the access along a run whose blocks stay apart. -/
theorem lower_sep (hlow : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (L : Lock (Lin.linearize fp p.mainData) P' kL cL) (hS : S'.Laws) {m₀ : MState A.isa.Regs}
    (hI : S'.Init m₀) (oracle : Oracle) (hQ : S'.Q oracle) (costModel : CostModel) :
    ∀ s, Flat.Reach costModel oracle (fp.init (S'.start oracle m₀)) s → s.blocks.Sep ∧ Lin.MemIn s := by
  have hroot : (S'.start oracle m₀).root.size = p.mainData :=
    ((hS.root oracle m₀ hI).1.trans L.mainData).trans (linearize_mainData fp p.mainData)
  let sim := (Lin.linSimOn (Lin.linearize fp p.mainData) oracle costModel).comp
    ((L.sim costModel oracle).comp (selectSim hS oracle m₀ hQ costModel))
  -- the starts are related, with the machine before its entry sequence
  have h₀ : sim.R ((ticksAt P' (P'.init (S'.start oracle m₀)) + 1, (L.init (S'.start oracle m₀)).choose),
      Lin.measure (fp.init (S'.start oracle m₀))) (fp.init (S'.start oracle m₀)) ((m₀, 0) : (Mu abi).State) :=
    ⟨_, ⟨rfl, Lin.rel_init fp p.mainData _⟩, _, (L.init _).choose_spec,
      Or.inr (Or.inr ⟨rfl, rfl, hI, Nat.lt_succ_self _⟩)⟩
  have hc := sim.close (Inv := fun s : Flat.State => s.blocks.Sep)
    (fun ⟨_, ⟨_, hrel⟩, _, hL, hsel⟩ => by rw [← hrel.blocks, ← L.blocks hL]; exact SimR.sep hS hsel)
    (fun s h => Flat.lowerAccIn p fp hlow hH costModel oracle _ hroot s h) h₀
  rintro s ⟨n, rfl⟩
  exact hc n _ (Flat.run_eq costModel oracle n _)

/-- The machine running the selected code of a lowered program never gets stuck, produces the
source program's events, and keeps the stack bound. `P'` is any refinement `L` of the
linearized program that keeps the blocks, such as the checked register allocation or `Lock.id`,
the machine starts from an `Init` state of a selection package for `P'`, and the oracle satisfies
`S'.Q`. -/
theorem select_lower_sound (costModel : CostModel) (hl : A.isa.Laws)
    (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) (L : Lock (Lin.linearize fp p.mainData) P' kL cL)
    (hS : S'.Laws) {m₀ : MState A.isa.Regs} (hI : S'.Init m₀) (oracle : Oracle) (hQ : S'.Q oracle) :
    (M abi).NeverStuck oracle (m₀, 0) ∧ TraceEq ((M abi).traceAt oracle (m₀, 0)) (p.events oracle) ∧
      ∀ n t, (M abi).run oracle (m₀, 0) n = some t → S'.SpOk t.1 := by
  have hroot : (S'.start oracle m₀).root.size = p.mainData :=
    ((hS.root oracle m₀ hI).1.trans L.mainData).trans (linearize_mainData fp p.mainData)
  have hsep := lower_sep hlow hH L hS hI oracle hQ costModel
  -- the source is simulated by the linearized program
  obtain ⟨sim₁, -, i₁, hR₁⟩ :=
    Flat.lower_sound p fp hlow hH oracle costModel (S'.start oracle m₀) hroot fun s h => (hsep s h).1
  let simL := sim₁.comp (Lin.linSimI (Lin.linearize fp p.mainData) oracle costModel
    (Flat.Reach costModel oracle (fp.init (S'.start oracle m₀))) (fun _ h => Lin.reach_next h)
    (fun s h => (hsep s h).2))
  have hR : simL.R (Lin.measure (fp.init (S'.start oracle m₀)), i₁) (0 : Nat)
      ((Lin.linearize fp p.mainData).init (S'.start oracle m₀)) :=
    ⟨_, hR₁, ⟨rfl, Lin.rel_init fp p.mainData _⟩, Flat.Reach.refl _⟩
  have hns := simL.neverStuck hR (p.sem_neverStuck oracle costModel oracle 0)
  have htr := simL.traceEq (Lin.sem_mono costModel _) hR (p.sem_neverStuck oracle costModel oracle 0)
  rw [Program.sem_traceAt] at htr
  -- the refinement and the selection follow
  have hns' := L.neverStuck costModel oracle (S'.start oracle m₀) hns
  obtain ⟨h1, h2⟩ := select_sound hl hS oracle hQ costModel hI hns'
  exact ⟨h1, h2.symm.trans ((L.traceEq costModel oracle (S'.start oracle m₀) hns).symm.trans
    (htr.symm.trans (p.traceEq_traceAfter oracle))),
    fun n t h => select_stack hS hI oracle hQ costModel hns' n t h⟩

/-- A bound on the machine instructions of each reactor step. Take a program that is lowered,
linearized with `main`'s block, refined by `P'` and selected, and whose selected code passes the
budget check `budgetOk counts costModel P' N`. From any `Init` state and for every oracle of `S'.Q`,
there are monotone machine times `marks k` with `marks 0 = 0`, at which the machine's trace is the
source trace after reactor step `k`, and at most `p.stepSteps oracle costModel k` machine
instructions run between `marks k` and `marks (k + 1)`, which are the steps the source semantics
takes in that reactor step and so at most its static bound `p.stepCost k oracle costModel`. -/
theorem select_lower_cost {costModel : CostModel}
    (hlow : Flat.lower p = .ok fp) (hH : Flat.MemHyp p)
    (L : Lock (Lin.linearize fp p.mainData) P' kL cL)
    (hS : S'.Laws) {N : Cert}
    (hb : budgetOk S'.counts costModel P' N = true) {m₀ : MState A.isa.Regs} (hI : S'.Init m₀)
    (oracle : Oracle) (hQ : S'.Q oracle) :
    ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
      (M abi).traceAt oracle (m₀, 0) (marks (k + 1)) = p.events oracle k ∧
      (M abi).clockAt oracle (m₀, 0) (marks (k + 1)) - (M abi).clockAt oracle (m₀, 0) (marks k) ≤
        p.stepSteps oracle costModel k := by
  -- the reactor is simulated by the selected Lin program with factor 1
  have hroot : (S'.start oracle m₀).root.size = p.mainData :=
    ((hS.root oracle m₀ hI).1.trans L.mainData).trans (linearize_mainData fp p.mainData)
  have hsep := lower_sep hlow hH L hS hI oracle hQ costModel
  obtain ⟨sim₁, hf₁, ⟨i₁, hR₁⟩, hbd⟩ :=
    Flat.lowerBoundary p fp hlow hH oracle costModel (S'.start oracle m₀) hroot fun s h => (hsep s h).1
  let sim := (sim₁.comp (Lin.linSimI (Lin.linearize fp p.mainData) oracle costModel
    (Flat.Reach costModel oracle (fp.init (S'.start oracle m₀))) (fun _ h => Lin.reach_next h)
    (fun s h => (hsep s h).2))).comp (L.sim costModel oracle)
  have hR0 : sim.R ((L.init (S'.start oracle m₀)).choose, (Lin.measure (fp.init (S'.start oracle m₀)), i₁))
      (0 : Nat) (P'.init (S'.start oracle m₀)) :=
    ⟨_, ⟨fp.init (S'.start oracle m₀), hR₁, ⟨rfl, Lin.rel_init fp p.mainData _⟩, Flat.Reach.refl _⟩,
      (L.init (S'.start oracle m₀)).choose_spec⟩
  obtain ⟨μ, hμ0, hμ⟩ := sim.schedule hR0 (p.sem_neverStuck oracle costModel oracle 0)
  obtain ⟨⟨v0, hv0, hle0⟩, -⟩ := budgetOk_spec hb
  let Lc := fun n => (Lin.sem costModel P').clockAt oracle (P'.init (S'.start oracle m₀)) n
  let Q : Nat → Nat × (M abi).State × Int → Prop := fun k x =>
    (M abi).run oracle (m₀, 0) x.1 = some x.2.1 ∧ ∃ u,
      (Lin.sem costModel P').run oracle (P'.init (S'.start oracle m₀)) (μ k) = some u ∧ Rc S' N oracle m₀ u x.2.1 x.2.2 ∧ x.2.2 ≤ 0
  have hQ0 : Q 0 (0, (m₀, 0), (S'.counts.entry P') + v0) := by
    refine ⟨rfl, _, by rw [hμ0]; rfl, Or.inr ⟨rfl, rfl, hI, ⟨by simp [Lin.Prog.init, hv0], trivial⟩,
      ?_⟩, by omega⟩
    simp [pot, Lin.Prog.init, hv0, stackPot]
  have key : ∀ k (x : Nat × (M abi).State × Int), Q k x → ∃ y : Nat × (M abi).State × Int,
      Q (k + 1) y ∧ x.1 ≤ y.1 ∧ (y.2.1.2 : Int) + y.2.2 + Lc (μ k) ≤ x.2.1.2 + x.2.2 + Lc (μ (k + 1)) ∧
      x.2.2 ≤ y.2.2 := by
    intro k x ⟨hx, u, hu, hRc, hq⟩
    obtain ⟨hmono, -, -⟩ := hμ k
    obtain ⟨-, ⟨j, s, u', hs, hu', hR'⟩, -⟩ := hμ (k + 1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmono
    rw [hd, Sem.run_add_of hu] at hu'
    obtain ⟨e, t', q', hrun, hRc', hle, h0, hpos⟩ := rc_run hS hb hQ d hRc hu'
    have hq' : q' ≤ 0 ∧ x.2.2 ≤ q' := by
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · rw [h0 hd0]; exact ⟨hq, Int.le_refl _⟩
      · have hs' : s = k + 1 := by
          rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
        subst hs'
        -- a running Lin state at a reactor boundary is at the loop's test
        obtain ⟨u₀, ⟨tf, hRR, ⟨-, hrel⟩, -⟩, hL⟩ := hR'
        have := rcRun_boundary hS hb (hpos hd0) fun hh => by
          have hh₀ : u₀.world.halted = false := by rw [← L.world hL]; exact hh
          obtain ⟨body, hcur, hk⟩ := hbd _ k tf hRR (by rw [← hrel.world]; exact hh₀)
          obtain ⟨h1, h2⟩ := memBoundary hcur hk hrel
          exact L.boundary hL h1 h2
        omega
    refine ⟨(x.1 + e, t', q'), ⟨by rw [Sem.run_add_of hx]; exact hrun, u', ?_, hRc', hq'.1⟩,
      Nat.le_add_right _ _, ?_, hq'.2⟩
    · rw [hd, Sem.run_add_of hu]; exact hu'
    · have e1 : Lc (μ k) = u.clock := by simp only [Lc, Sem.clockAt, hu]
      have e2 : Lc (μ (k + 1)) = u'.clock := by
        simp only [Lc, Sem.clockAt, hd, Sem.run_add_of hu, hu']
      rw [e1, e2]; exact hle
  let f : (k : Nat) → {x : Nat × (M abi).State × Int // Q k x} := fun k =>
    @Nat.rec (fun k => {x : Nat × (M abi).State × Int // Q k x})
      ⟨(0, (m₀, 0), (S'.counts.entry P') + v0), hQ0⟩
      (fun k ih => ⟨Classical.choose (key k ih.1 ih.2),
        (Classical.choose_spec (key k ih.1 ih.2)).1⟩) k
  refine ⟨fun k => (f k).1.1, rfl, fun k => ?_⟩
  have hspec := Classical.choose_spec (key k (f k).1 (f k).2)
  have hf1 : (f (k + 1)).1 = Classical.choose (key k (f k).1 (f k).2) := rfl
  obtain ⟨hle, hclk, hqq⟩ := hspec.2
  rw [← hf1] at hle hclk hqq
  obtain ⟨hxk, -⟩ := (f k).2
  obtain ⟨hxk1, u, hu, hRc, -⟩ := (f (k + 1)).2
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨-, ⟨j, s, u', hs, hu', hR'⟩, -⟩ := hμ (k + 1)
    rw [hu] at hu'; cases hu'
    have hs' : s = k + 1 := by
      rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
    subst hs'
    have he := sim.events_eq hR'
    simp only [Sem.traceAt, hxk1]
    show (f (k + 1)).1.2.1.1.world.events = _
    rw [Rc.world hS hRc]
    exact he.symm
  · obtain ⟨-, -, hc⟩ := hμ k
    rw [Program.sem_clockAt, Program.sem_clockAt] at hc
    have hfac : sim.factor = 1 := by
      show 1 * (1 * sim₁.factor) = 1
      rw [hf₁]
    rw [hfac] at hc
    simp only [Sem.clockAt, hxk, hxk1]
    show (f (k + 1)).1.2.1.2 - (f k).1.2.1.2 ≤ _
    have hcp : p.costPrefix oracle costModel (k + 1) = p.costPrefix oracle costModel k + p.stepSteps oracle costModel k := rfl
    have hL : Lc (μ (k + 1)) ≤ Lc (μ k) + p.stepSteps oracle costModel k := by
      simp only [Lc]; omega
    omega

end Pipeline

end Millipede.Sel
