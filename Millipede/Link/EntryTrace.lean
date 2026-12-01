module

public import Millipede.Link.EntryStart
public import Millipede.Link.LinkEntry

@[expose] public section

/-!
# The run of the entry module of a link

The module that holds the entry function runs its entry function in its open semantics, where a
call of an import is one step. In the program `Q` that the linked modules make together, the same
run is `Q`'s closed run renumbered, with each call of an import running the exporter's code in
`Q`. `Q` refines the source program's linearization in lock step, so its closed run never gets
stuck and has the source program's trace. This module carries both facts back to the open run.

`Follows.sim` turns an open run that follows a closed run into a forward simulation of the open
run by the closed run, which gives the open run the closed run's trace. `EntryLin.events` states
the result for the entry module: with a data region of `Q`'s size at a base that leaves it inside
the address space, the open run of the entry function from its start never gets stuck and has the
source program's trace. `Follows.visit` shows that the open run reaches every closed state at a
reactor-step boundary, so `EntryCtx.steps` bounds the machine's instructions in each reactor step
by the source's steps, through the potential of the open driver, which is `0` at a boundary
(`ORc.zero_of_boundary`).

`entryMachine` assembles these facts with `EntryCtx.run` into `EntryMachine.Statement`, and
`link_sound_compiled` concludes the statement of `compile_sound` for a link of separately compiled
modules, with no hypothesis about the entry module's run.
-/

namespace Millipede.Comp.X64

/-- An open state and a closed state that show the same have one world and one clock, the open
state renumbered. -/
theorem Same.world_clock {s u : Lin.State} {renumbering : Nat → Nat} (h : Same (s.ren renumbering) u) :
    u.world = s.world ∧ u.clock = s.clock := by
  rcases h with rfl | ⟨-, hw, -, hc⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨hw, hc⟩

/-- An open run that follows a closed run, from states that show the same, is simulated by it:
the relation holds of each state the open run reaches and a closed state that shows the same as
it renumbered. Each open step is matched by at least one closed step, and the two clocks are one
at related states. -/
def Follows.sim {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {D : UInt64}
    {Q : Lin.Prog} {renumbering : Nat → Nat} {oracle : Oracle} {s₀ : Lin.State}
    (hF : Follows costModel D P I Q renumbering oracle s₀) : FwdSim (osem costModel D P I) (Lin.sem costModel D Q) oracle where
  Idx := Unit
  lt _ _ := False
  wf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  R _ s u := (∃ n, (osem costModel D P I).run oracle s₀ n = some s) ∧ Same (s.ren renumbering) u
  factor := 1
  events_eq {_ s u} h := by
    show s.world.events = u.world.events
    rw [h.2.world_clock.1]
  step {_ s u s'} h hs := by
    obtain ⟨⟨n, hn⟩, hst⟩ := h
    obtain ⟨j, u', hj, hu', hst', -⟩ := hF n s s' u hn hs hst
    refine ⟨(), u', j, hu', ⟨⟨n + 1, ?_⟩, hst'⟩, .inl hj, ?_⟩
    · rw [Sem.run_succ_right, hn]; exact hs
    · show u'.clock + 1 * s.clock ≤ u.clock + 1 * s'.clock
      rw [hst.world_clock.2, hst'.world_clock.2]
      omega

/-- An open run that follows a closed run from states that show the same, and never gets stuck,
has the closed run's trace. -/
theorem Follows.traceEq {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {D : UInt64}
    {Q : Lin.Prog} {renumbering : Nat → Nat} {oracle : Oracle} {s₀ u₀ : Lin.State}
    (hF : Follows costModel D P I Q renumbering oracle s₀) (h0 : Same (s₀.ren renumbering) u₀)
    (hns : (osem costModel D P I).NeverStuck oracle s₀) :
    TraceEq ((osem costModel D P I).traceAt oracle s₀) ((Lin.sem costModel D Q).traceAt oracle u₀) :=
  hF.sim.traceEq (Lin.sem_mono costModel D Q) (i := ()) ⟨⟨0, rfl⟩, h0⟩ hns

/-- The closed run of the program `Q` of an entry module's link, with its data region at `D`,
never gets stuck and has the source program's trace. `Q` refines in lock step the linearization of
the lowered source program, whose run has both properties. -/
theorem EntryLin.closed_sound {p : Program} {T : Part} {imps : List Export} {Q : Lin.Prog}
    {renumbering : Nat → Nat} {D' : UInt64} (E : EntryLin p T imps Q renumbering D') {D : UInt64}
    (hD : D.toNat + Q.mem < 2 ^ 64) (oracle : Oracle) :
    (Lin.sem Millipede.X64.costModel D Q).NeverStuck oracle Q.init ∧
      TraceEq ((Lin.sem Millipede.X64.costModel D Q).traceAt oracle Q.init) (p.events oracle) := by
  obtain ⟨fp, hl, ⟨L⟩⟩ := E.lock
  have hm := E.checks
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) E.safe
  have hD' : D.toNat + p.memBytes < UInt64.size := by rw [← E.memBytes]; exact hD
  have hns := Lin.lower_linearize_neverStuck p fp hl hH D hD' oracle Millipede.X64.costModel
  exact ⟨L.neverStuck _ D oracle hns, (L.traceEq _ D oracle hns).symm.trans
    (Lin.lower_linearize_traceEq p fp hl hH D hD' oracle Millipede.X64.costModel)⟩

/-- The open run of the entry module's view, with a data region of `Q`'s size at the base `D` that
the imports' contracts name, which leaves it inside the address space, never gets stuck from the
view's start and has the source program's trace. The open run follows `Q`'s closed run from its
start, which never gets stuck and has the source program's trace by `EntryLin.closed_sound`. -/
theorem EntryLin.events {p : Program} {T : Part} {imps : List Export} {Q : Lin.Prog}
    {renumbering : Nat → Nat} {D : UInt64} (E : EntryLin p T imps Q renumbering D) (hD : D.toNat + Q.mem < 2 ^ 64)
    (oracle : Oracle) :
    (osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).NeverStuck oracle
        (T.viewM Q.mem).init ∧
      TraceEq ((osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).traceAt oracle
        (T.viewM Q.mem).init) (p.events oracle) := by
  obtain ⟨hnsQ, htrQ⟩ := E.closed_sound hD oracle
  rw [Part.view_init E.compiled.run E.top Q.mem]
  have hQ : Q.init = linEntry Q.main Flat.Frame.zero (fun _ => 0) World.init := rfl
  rw [hQ] at hnsQ htrQ
  have hns := E.neverStuck oracle hnsQ
  refine ⟨hns, (Follows.traceEq (E.follows oracle) ?_ hns).trans htrQ⟩
  rw [← E.main]
  exact .inl (by simp [linEntry, Lin.State.ren])


/-- An open run that follows a closed run and never gets stuck reaches every closed state that has
no activation suspended or has halted. From an open state at step `n` that a closed state at step
`m` shows the same, renumbered, every such closed state at a later step `m'` shows the same as
an open state at some step from `n` on. The closed states that an open step skips are inside a
call of an import, where an activation is suspended, so the closed state at `m'` is one that an
open step reaches, or it has halted inside the call and the closed run stays there. -/
theorem Follows.visit {costModel : CostModel} {P : Lin.Prog} {I : ImpMap} {D : UInt64}
    {Q : Lin.Prog} {renumbering : Nat → Nat} {oracle : Oracle} {s₀ u₀ : Lin.State}
    (hF : Follows costModel D P I Q renumbering oracle s₀) (hns : (osem costModel D P I).NeverStuck oracle s₀) (d : Nat) :
    ∀ (n m : Nat) (s u : Lin.State), (osem costModel D P I).run oracle s₀ n = some s →
      (Lin.sem costModel D Q).run oracle u₀ m = some u → Same (s.ren renumbering) u →
      ∀ (m' : Nat) (u' : Lin.State), m ≤ m' → m' ≤ m + d → (Lin.sem costModel D Q).run oracle u₀ m' = some u' →
      (u'.stack = [] ∨ u'.world.halted = true) →
      ∃ n' s', n ≤ n' ∧ (osem costModel D P I).run oracle s₀ n' = some s' ∧ Same (s'.ren renumbering) u' := by
  induction d with
  | zero =>
    intro n m s u hn hm hst m' u' h1 h2 hm' _
    obtain rfl : m' = m := by omega
    rw [hm] at hm'; cases hm'
    exact ⟨n, s, Nat.le_refl _, hn, hst⟩
  | succ d ih =>
    intro n m s u hn hm hst m' u' h1 h2 hm' hb
    by_cases he : m' = m
    · subst he; rw [hm] at hm'; cases hm'
      exact ⟨n, s, Nat.le_refl _, hn, hst⟩
    obtain ⟨s', hs'⟩ : ∃ s', (osem costModel D P I).step oracle s = some s' := by
      have := hns (n + 1)
      rw [Sem.run_succ_right, hn, Option.bind_some] at this
      exact Option.isSome_iff_exists.1 this
    obtain ⟨j, uj, hj, huj, hstj, hmid⟩ := hF n s s' u hn hs' hst
    have hn1 : (osem costModel D P I).run oracle s₀ (n + 1) = some s' := by
      rw [Sem.run_succ_right, hn]; exact hs'
    by_cases hle : m + j ≤ m'
    · -- the next aligned closed step is still at or before `m'`
      obtain ⟨n', s'', h, h', h''⟩ := ih (n + 1) (m + j) s' uj hn1
        (by rw [Sem.run_add_of hm]; exact huj) hstj m' u' hle (by omega) hm' hb
      exact ⟨n', s'', by omega, h', h''⟩
    · -- `m'` lies inside the call of an import, where only a halted state has an empty stack
      have hin : (Lin.sem costModel D Q).run oracle u (m' - m) = some u' := by
        rw [← Sem.run_add_of hm, show m + (m' - m) = m' by omega]; exact hm'
      have hh : u'.world.halted = true :=
        hb.resolve_left (hmid (m' - m) u' (by omega) (by omega) hin)
      have huj' : uj = u' := by
        rw [show j = (m' - m) + (m + j - m') by omega, Sem.run_add_of hin,
          lin_run_halted hh] at huj
        exact (Option.some.inj huj).symm
      exact ⟨n + 1, s', by omega, hn1, huj' ▸ hstj⟩

section Boundary
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {bt : Sel.Bottom}

/-- At a reactor-step boundary the potential of a state related by `ORc` is `0`: a running state
there has no activation suspended and is at the reactor loop's test `jz 1`, whose certified
potential the budget check sets to `0`, and a halted state has potential `0`. -/
theorem ORc.zero_of_boundary (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) {s : Lin.State}
    {t : Millipede.X64.M.State} {q : Int} (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt s t q)
    (hb : s.world.halted = false → s.stack = [] ∧
      ∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)) : q = 0 := by
  rcases hR with ⟨hM, hp, rfl, -⟩ | ⟨-, -, rfl⟩
  · obtain ⟨hst, fn, l, hf, hi⟩ := hb (Sel.pkg_run _ _ hM).1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hp.1
    have hok := Sel.funsOk_local H.budget s.fn fn hf s.pc _ hi v hv
    have h1 : ((1 : UInt64) = 0) = False := by decide
    simp only [Sel.instrOk, h1, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [Sel.pot_eq hv, hst, hok.2]; rfl
  · rfl

end Boundary

open Millipede.X64 in
/-- The entry module of a link, from the loader's start, runs each reactor step of the source
program `p` within the steps the source semantics takes in it. The marks are the machine times at
which the open run reaches the states that show the same as `Q`'s closed run at the source's
reactor-step boundaries, which the open run visits by `Follows.visit`. Between two marks the
machine's count plus the potential grows by at most the open clock's advance (`orcRun_all`), the
potential is `0` at a boundary, and the open clock there is `Q`'s clock, which the source's
schedule bounds. Before the first mark the entry sequence is paid by `main`'s certified entry
potential. -/
theorem EntryCtx.steps {p : Program} {T : Part} {imps : List Export} {Q : Lin.Prog}
    {renumbering : Nat → Nat} {symTab : String → Option UInt64} {Ctx : Memory → Prop} {entry : String}
    {sz : Nat} {s₀ : MState Regs} {D : UInt64} (E : EntryCtx T imps D Q.mem symTab Ctx entry sz s₀)
    (EL : EntryLin p T imps Q renumbering D) (oracle : Oracle) :
    (Machine.run x64Linux s₀ oracle).StepsWithin (p.events oracle) (fun k => p.stepSteps oracle costModel k) := by
  have MR := EL.compiled.run
  obtain ⟨D', lo, N, hD', hDlo, hR, S, v, hv, hev⟩ := E.estart
  have hDD : D = D' := (E.region D' hD').symm
  subst hDD
  have H := S.hyp
  have hσD : T.symAt symTab D Sel.memSym = some D := by simp [Part.symAt]
  have hbase : (oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D) = D := by
    rw [Sel.Conv.base_of hσD, conv_absData]; rfl
  have hlt : D.toNat + Q.mem < 2 ^ 64 := by have := hR.top; omega
  -- the open run of the view: never stuck, every state in `OInv`, following `Q`'s closed run
  obtain ⟨hns, -⟩ := EL.events hlt oracle
  have hinv := Part.entryInv EL.compiled EL.top EL.len EL.shape (EL.calls oracle)
  have hF := EL.follows oracle
  have hfn := EL.funs oracle
  rw [← Part.view_init MR EL.top Q.mem] at hF hfn
  have hQi : Q.init = linEntry Q.main Flat.Frame.zero (fun _ => 0) World.init := rfl
  have h00 : Same ((T.viewM Q.mem).init.ren renumbering) Q.init := by
    rw [Part.view_init MR EL.top Q.mem, hQi, ← EL.main]
    exact .inl (by simp [linEntry, Lin.State.ren])
  -- the source program is simulated by `Q`'s closed run, with a schedule of reactor steps
  obtain ⟨fp, hl, ⟨L⟩⟩ := EL.lock
  have hm := EL.checks
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hm; exact hm.2) (checks_lawful hm) EL.safe
  have hD' : D.toNat + p.memBytes < UInt64.size := by rw [← EL.memBytes]; exact hlt
  let sim := lockSim hH hl L hD' oracle
  obtain ⟨μ, hμ0, hμ⟩ := sim.schedule (lockSim_init hH hl L hD' oracle) (p.sem_neverStuck oracle costModel oracle 0)
  -- `Q`'s closed state after each reactor step has the source trace and is at a boundary
  have hQb : ∀ k, ∃ u, (Lin.sem costModel D Q).run oracle Q.init (μ (k + 1)) = some u ∧
      u.world.events = p.events oracle k ∧ (u.world.halted = false → u.stack = [] ∧
        ∃ fn l, Q.funs[u.fn]? = some fn ∧ fn.code[u.pc]? = some (.jz (.imm 1) l)) := by
    intro k
    obtain ⟨-, ⟨j, s, u', hs, hu', hR'⟩, -⟩ := hμ (k + 1)
    have hs' : s = k + 1 := by
      rw [Program.sem_run, Nat.zero_add] at hs; exact (Option.some.inj hs).symm
    subst hs'
    exact ⟨u', hu', (sim.events_eq hR').symm, lockSim_boundary hH hl L hD' oracle hR'⟩
  have hLc : ∀ k, (Lin.sem costModel D Q).clockAt oracle Q.init (μ (k + 1)) ≤
      (Lin.sem costModel D Q).clockAt oracle Q.init (μ k) + p.stepSteps oracle costModel k := by
    intro k
    obtain ⟨-, -, hc⟩ := hμ k
    rw [Program.sem_clockAt, Program.sem_clockAt] at hc
    have hfac : sim.factor = 1 := rfl
    rw [hfac] at hc
    have hcp : p.costPrefix oracle costModel (k + 1) = p.costPrefix oracle costModel k + p.stepSteps oracle costModel k := rfl
    omega
  -- the chain of boundary states: open step, machine step and state, potential
  let O := osem costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))
  let Pk : Nat → Nat × Nat × M.State × Int → Prop := fun k x =>
    ∃ s u, O.run oracle (T.viewM Q.mem).init x.1 = some s ∧
      (Lin.sem costModel D Q).run oracle Q.init (μ k) = some u ∧ Same (s.ren renumbering) u ∧
      M.run oracle (s₀, 0) x.2.1 = some x.2.2.1 ∧
      ORc T.k (Compile.x64C T.o) T.o.selX64 (T.viewM Q.mem) (T.selProg Q.mem) (T.symAt symTab D) lo N
        (.fixed T.passes.lv) Ctx T.passes.pot.get .main s x.2.2.1 x.2.2.2 ∧
      OSp T.k (Compile.x64C T.o) (T.viewM Q.mem) imps (botRoot (T.viewM Q.mem) .main) lo N x.2.2.1.1
  have key : ∀ k x, Pk k x → ∃ y, Pk (k + 1) y ∧ x.2.1 ≤ y.2.1 ∧
      (y.2.2.1.2 : Int) + y.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ k) ≤
        x.2.2.1.2 + x.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ (k + 1)) ∧ y.2.2.2 = 0 := by
    intro k x ⟨s, u, hs, hu, hst, hx, hRc, hsp⟩
    obtain ⟨u', hu', -, hb⟩ := hQb k
    obtain ⟨n', s', hnn, hs', hst'⟩ := hF.visit hns (μ (k + 1) - μ k) x.1 (μ k) s u hs hu hst
      (μ (k + 1)) u' (hμ k).1 (by omega) hu' (by
        cases h : u'.world.halted
        · exact .inl (hb h).1
        · exact .inr rfl)
    have hd : O.run oracle s (n' - x.1) = some s' := by
      rw [← Sem.run_add_of hs, Nat.add_sub_cancel' hnn]; exact hs'
    obtain ⟨e, t', q', hrun, hRc', hle, hall⟩ := orcRun_all H (n' - x.1) hRc hsp
      (fun n y hy => by
        rw [hbase] at hy ⊢
        exact hinv (x.1 + n) y (by rw [Sem.run_add_of hs]; exact hy))
      (by rw [hbase]; exact hd)
    -- at the boundary the potential is `0`
    have hq0 : q' = 0 := by
      refine ORc.zero_of_boundary H hRc' fun hh => ?_
      obtain rfl : u' = s'.ren renumbering := hst'.resolve_right fun ⟨h, _⟩ => by
        simp [Lin.State.ren, hh] at h
      obtain ⟨hstk, fnQ, l, hfQ, hiQ⟩ := hb hh
      obtain ⟨fn, m, hf, hq⟩ := hfn n' s' hs'
      refine ⟨by simpa [Lin.State.ren] using hstk, fn, l, hf, ?_⟩
      rw [show (s'.ren renumbering).fn = renumbering s'.fn from rfl, hq] at hfQ
      cases hfQ
      simp only [Lin.Fn.renN, Lin.State.ren, List.getElem?_map, Option.map_eq_some_iff] at hiQ
      obtain ⟨i0, h0, he⟩ := hiQ
      cases i0 <;> simp [Lin.Instr.ren] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h0
    have hc : ∀ {j : Nat} {w z : Lin.State}, (Lin.sem costModel D Q).run oracle Q.init j = some w →
        Same (z.ren renumbering) w → (Lin.sem costModel D Q).clockAt oracle Q.init j = z.clock := fun hw hz => by
      simp only [Sem.clockAt, hw]; exact hz.world_clock.2
    refine ⟨(n', x.2.1 + e, t', q'), ⟨s', u', hs', hu', hst',
      by rw [Sem.run_add_of hx]; exact hrun, hRc', hall e (Nat.le_refl _) t' hrun⟩,
      Nat.le_add_right _ _, ?_, hq0⟩
    rw [hc hu hst, hc hu' hst']
    exact hle
  -- the start: `main`'s entry sequence, with the potential of `main`'s entry
  obtain ⟨m₁, hst₁, hR₁, hall₁⟩ := S.entry oracle
  have hP0 : Pk 0 (0, _, (m₁, _), Sel.pot (T.viewM Q.mem) T.passes.pot.get (T.viewM Q.mem).init) :=
    ⟨_, _, rfl, by rw [hμ0]; rfl, h00, hst₁, hR₁, hall₁ _ (Nat.le_refl _) _ hst₁⟩
  have hentry0 : ((counts T.k (Compile.x64C T.o) T.o.selX64
      ((RegAlloc.LiveFn.fixed T.passes.lv).live (T.viewM Q.mem))).entry (T.viewM Q.mem) : Int) +
      Sel.pot (T.viewM Q.mem) T.passes.pot.get (T.viewM Q.mem).init ≤ 0 := by
    have hne : T.passes.p ≠ [] := by
      obtain ⟨fn, hfn⟩ := Part.top_fn MR EL.top
      rintro h; simp [h] at hfn
    have hlv : (RegAlloc.LiveFn.fixed T.passes.lv).live (T.viewM Q.mem) = some T.passes.lv := by
      simp only [RegAlloc.LiveFn.fixed, MR.viewCheck hne Q.mem, ite_true]
    rw [hlv, Sel.pot_eq (show T.passes.pot.get (T.viewM Q.mem).init.fn (T.viewM Q.mem).init.pc = some v
      from hv)]
    simpa [Sel.stackPot, Lin.Prog.init] using hev
  obtain ⟨f, hentry, hspec⟩ : ∃ f : (k : Nat) → {x : Nat × Nat × M.State × Int // Pk k x},
      ((f 0).1.2.2.1.2 : Int) + (f 0).1.2.2.2 ≤ 0 ∧ ∀ k, (f k).1.2.1 ≤ (f (k + 1)).1.2.1 ∧
      ((f (k + 1)).1.2.2.1.2 : Int) + (f (k + 1)).1.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ k) ≤
        (f k).1.2.2.1.2 + (f k).1.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ (k + 1)) ∧
      (f (k + 1)).1.2.2.2 = 0 :=
    let F : (k : Nat) → {x : Nat × Nat × M.State × Int // Pk k x} := fun k =>
      @Nat.rec (fun k => {x : Nat × Nat × M.State × Int // Pk k x}) ⟨_, hP0⟩
        (fun k ih => ⟨Classical.choose (key k ih.1 ih.2), (Classical.choose_spec (key k ih.1 ih.2)).1⟩) k
    ⟨F, hentry0, fun k => (Classical.choose_spec (key k (F k).1 (F k).2)).2⟩
  -- the machine's clock at each chain state
  have hclk : ∀ k, M.clockAt oracle (s₀, 0) (f k).1.2.1 = (f k).1.2.2.1.2 := fun k => by
    obtain ⟨-, -, -, -, -, hx, -⟩ := (f k).2
    simp only [Sem.clockAt, hx]; rfl
  have hL0 : (Lin.sem costModel D Q).clockAt oracle Q.init (μ 0) = 0 := by rw [hμ0]; rfl
  refine Machine.Exec.StepsWithin.of_instrs _ ⟨fun k => match k with
    | 0 => 0
    | k + 1 => (f (k + 1)).1.2.1, rfl, fun k => ⟨?_, ?_, ?_⟩⟩
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact (hspec (k + 1)).1
  · obtain ⟨s, u, -, hu, hst, hx, hRc, -⟩ := (f (k + 1)).2
    obtain ⟨u', hu', hev', -⟩ := hQb k
    rw [hu] at hu'; cases hu'
    show M.traceAt oracle (s₀, 0) (f (k + 1)).1.2.1 = _
    simp only [Sem.traceAt, hx]
    show (f (k + 1)).1.2.2.1.1.world.events = _
    rw [hRc.world, ← hst.world_clock.1, hev']
  · show M.clockAt oracle (s₀, 0) (f (k + 1)).1.2.1 - M.clockAt oracle (s₀, 0) _ ≤ _
    have h1 := hLc k
    cases k with
    | zero =>
      have h2 : ((f 1).1.2.2.1.2 : Int) + (f 1).1.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ 0) ≤
          (f 0).1.2.2.1.2 + (f 0).1.2.2.2 + (Lin.sem costModel D Q).clockAt oracle Q.init (μ 1) := (hspec 0).2.1
      have h3 : (f 1).1.2.2.2 = 0 := (hspec 0).2.2
      rw [hclk]
      show _ - M.clockAt oracle (s₀, 0) 0 ≤ _
      simp only [Sem.clockAt]
      show (f 1).1.2.2.1.2 - 0 ≤ _
      have h1' : (Lin.sem costModel D Q).clockAt oracle Q.init (μ 1) ≤
          (Lin.sem costModel D Q).clockAt oracle Q.init (μ 0) + p.stepSteps oracle costModel 0 := h1
      omega
    | succ k =>
      have h2 := (hspec (k + 1)).2.1
      have h3 := (hspec k).2.2
      have h4 := (hspec (k + 1)).2.2
      rw [hclk, hclk]
      omega

open Millipede.X64 in
/-- The machine side of the entry module's run holds: an entry module of which `EntryLin` holds,
entered at its entry function's symbol with a stack that holds the entry function's open bound,
runs `p` when that bound is within `p`'s, so it meets `EntrySound`. From the loader's start the
code runs along the open run of the entry function (`EntryCtx.run`), which never gets stuck and
has `p`'s trace (`EntryLin.events`), and each reactor step runs within the source's steps
(`EntryCtx.steps`). -/
theorem entryMachine : EntryMachine.Statement := by
  intro p T imps Q renumbering entry sz D EL hname hroom hstack symTab Ctx hreg hst hld hholds s₀ hc hS oracle
  have E : EntryCtx T imps D Q.mem symTab Ctx entry sz s₀ :=
    { compiled := EL.compiled, top := EL.top, len := EL.len, shape := EL.shape, region := hreg
      stable := hst, loaded := hld, holds := hholds, ctx := hc, start := hS, name := hname
      room := hroom, calls := EL.calls }
  obtain ⟨D', lo, N, hD', hDlo, hR, S, -⟩ := E.estart
  have hDD : D = D' := (E.region D' hD').symm
  subst hDD
  have hlt : D.toNat + Q.mem < 2 ^ 64 := by have := hR.top; omega
  have hσD : T.symAt symTab D Sel.memSym = some D := by simp [Part.symAt]
  have hbase : (oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D) = D := by
    rw [Sel.Conv.base_of hσD, conv_absData]; rfl
  -- the open run: never stuck, with `p`'s trace, every state in `OInv`
  obtain ⟨hns, htr⟩ := EL.events hlt oracle
  have hinv := Part.entryInv EL.compiled EL.top EL.len EL.shape (EL.calls oracle)
  rw [← hbase] at hns htr hinv
  have hinv' : ∀ n x, (mainSem T.k (Compile.x64C T.o) T.o.selX64 (T.viewM Q.mem) (T.symAt symTab D)
      (.fixed T.passes.lv) imps costModel).run oracle (T.viewM Q.mem).init n = some x →
      OInv T.k (Compile.x64C T.o) (T.viewM Q.mem) imps (botRoot (T.viewM Q.mem) .main)
        ((oC T.k (Compile.x64C T.o) T.o.selX64 (.fixed T.passes.lv) .main).base (T.symAt symTab D)) oracle x :=
    hinv
  obtain ⟨h1, h2, h3, -⟩ := orun_main S oracle hinv' hns
  refine ⟨h1, h2.symm.trans htr, fun n t hn => ?_,
    (E.steps EL oracle).mono fun k => p.stepSteps_le_stepCost oracle _ k⟩
  -- the stack: within the open bound below the start's stack pointer
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (s₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [S.init.sp]
  exact Nat.le_trans (h3 n t ht) hstack

/-- The link theorem for separately compiled x64 modules. Modules `ps` without the entry function,
compiled in link order, and a last module `T` that holds it, which are a split of program `p`,
linked by the linker into an ELF file, give a file with the conclusion of `compile_sound` for `p`.

The hypotheses fall into three classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists)
  and `ht`, `htop` (only `T` holds the entry function).
- The split: `hsp`, the driver's check that the modules' functions, private copies included,
  renumber into `p`'s.
- Link level, each of which the linker checks or establishes: one set of options `ho`, imports that
  resolve (`hres`, `hT`), signatures that agree (`hag`), distinct exported names (`hnd`), the
  program `A` that the objects `objs` assemble, which holds every function of a module whose
  symbol the link defines, the modules' data and a data region of the size the link evaluates
  (`hfuns`, `hdata`, `hreg`), the entry symbol at `T`'s entry function and among `A`'s functions
  (`hname`, `hmain`), a stack of at least the linked program's bound (`hsz`), the linker and
  the ELF writer's runs (`hA`, `hk`, `hw`), and the address `D` that the linker gives the data
  region's symbol, which the modules' contracts name (`hD`). -/
theorem link_sound_compiled {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} {D : UInt64}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hsp : SplitOf p (srcsOf (ps ++ [T])))
    (ho : ∀ P ∈ T :: ps, P.o = o)
    (hres : Resolves D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem
      [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup)
    (hfuns : ∀ M ∈ modulesOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps ++
      [topModule D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T],
      ∀ f ∈ M.asm.funs, ∀ a, Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs f.name = some a → f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem [] ps ++
      [topModule D (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem ps T],
      ∀ d ∈ M.asm.data, d ∈ A.data)
    (hreg : (Sel.memSym, (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem) ∈ A.bss)
    (hname : T.name T.s.fns.length = entry) (hmain : ∃ f ∈ A.funs, f.name = entry)
    (hsz : (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel ≤ sz)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs)
    (hD : Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs Sel.memSym = some D) :
    SoundFor x64Linux p bs := by
  have E := EntryLin.of_parts C ht htop ho hres hT hag hnd (link_bss_fits hA hk hreg hD) hsp
  have hb := (SnocLink.of C ho hres hT hag hnd).openBound_le htop E.main
    (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).mem
  exact link_sound_entry C ht ho hres hT hag hfuns hdata hreg hmain hA hk hw hD
    (entryMachine _ _ _ _ _ _ _ _ E hname (Nat.le_trans hb hsz) (Nat.le_trans hb E.stackBytes_le))

end Millipede.Comp.X64
