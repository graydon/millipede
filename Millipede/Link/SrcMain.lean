module

public import Millipede.Compile.LowerProg
public import Millipede.Link.SrcOpenLower
public import Millipede.Link.SrcLock

@[expose] public section

/-!
# The entry function's open run, one reactor step at a time

The entry function of a program runs its reactor loop for ever, so no lemma about a call that
ends covers the calls of imports that it makes. This file follows the open run of the lowered
reactor from its start one reactor step at a time. Each reactor step of a safe source program is a
run of `step`'s lowered code from a state at the loop's test back to that test, so the open run
reaches every reactor boundary, and every call of an import that it makes on the way meets the
import's precondition.

Theorem map:
- `Flat.stepH_of_hookAt`: a state at no hooked call steps as the closed semantics does.
- `Flat.MReactorRel.erase`: the reactor relation after the first step reads no clock.
- `Flat.reactorH_reach`: the open run of the lowered reactor, in a run setting whose hooks fit
  `init` and `step`, reaches a state related to each reactor step, and every running state before
  it accesses only the program's static memory and meets the precondition of the hook it calls, by
  `mreactor_stepH` per reactor step.
- `Flat.reactorH_hookPre`: every state of that open run meets the precondition of the hook it calls.

- `Part.entryForever`: the allocated view's run from an entry with a zero frame meets `CallsMeet`
  and is never stuck when the run of a program into which its view renumbers does, by
  `OpenRenum.callsMeet`, `OpenRenum.runs` and `Part.passesForever`.

- `Part.entryOfOpen`: the entry module's allocated view from its start meets `CallsMeet` and is
  never stuck when `openProg`'s run from its start does, through the renumbering that keeps the
  entry function (`Mod.openCheck_renumEntry`).
- `openMain_runs`: `openProg`'s open run from its start meets `CallsMeet` and is never stuck when
  its start is related to the lowered reactor's and `init` and `step` lower soundly with the imports
  as hooks, by `Flat.reactorH_hookPre` and `Lin.orel_forever`.
- `rel_init_open`: the start of a lowered program is related to the start of `openProg` when the
  added functions keep the program's functions at their numbers (`Mod.keepsTab`).
- `entryCalls_of_coh`: the entry module's calls of imports meet their preconditions, from
  `openMain_runs`, `rel_init_open` and `Part.entryOfOpen`, given that the optimized program's
  `init` and `step` are coherent with the added functions.

`EntryCalls.Statement` states the same without the coherence of the optimized program and has no
proof yet.
-/

namespace Millipede.Flat

/-- A state at no hooked call takes the step of the closed semantics. -/
theorem stepH_of_hookAt {costModel : CostModel} {D : UInt64} {oracle : Oracle}
    {hooks : Callee → Option CallHook} {s : State} (h : hookAt hooks s = none) :
    stepH costModel D oracle hooks s = next costModel D oracle s := by
  unfold stepH next; split <;> simp [h]

/-- Two states that differ only in their clocks are related at the same reactor step after the
first, because the relation reads no clock. -/
theorem MReactorRel.erase {p : Program} {D : UInt64} {oracle : Oracle} {k : Nat} {a b : State}
    (he : eraseClock a = eraseClock b) (hb : MReactorRel p D oracle (k + 1) b) :
    MReactorRel p D oracle (k + 1) a := by
  have hw : a.world = b.world := by simpa [eraseClock] using congrArg State.world he
  have hc : a.cur = b.cur := by simpa [eraseClock] using congrArg State.cur he
  have hk : a.kont = b.kont := by simpa [eraseClock] using congrArg State.kont he
  have hf : a.frame = b.frame := by simpa [eraseClock] using congrArg State.frame he
  have hm : a.mem = b.mem := by simpa [eraseClock] using congrArg State.mem he
  simp only [MReactorRel] at hb ⊢
  rw [hw, hc, hk, hf, hm]; exact hb

/-- The open run of the lowered reactor of a program `p`, with call hooks `hooks` in whose run
setting the lowerings of `init` and `step` are sound, reaches after `n ≥ k` steps a state related
to reactor step `k`, for every `k`. Every state of the run before it meets the precondition of the
hook it calls, and accesses only the program's static memory when it is running.

The proof is by induction over the reactor steps: the state related to step `k` is at the loop's
test, which calls no hook, so the open run takes the closed step there, and `mreactor_stepH` gives
an open run from that step to a state related to step `k + 1` up to the clock. -/
theorem reactorH_reach (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (D : UInt64) (hmem : D.toNat + p.memBytes < UInt64.size) (hooks : Callee → Option CallHook)
    (hIS : MSoundAt (p.settingH costModel oracle D hmem (some hooks)) p.init)
    (hSS : MSoundAt (p.settingH costModel oracle D hmem (some hooks)) p.step) :
    ∀ k, ∃ n, k ≤ n ∧
      MReactorRel p D oracle k (stepHN costModel (p.span D hmem).base oracle hooks n (lowerProg p).init) ∧
      ∀ m, m < n →
        HookPre hooks (stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init) ∧
        ((stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init).world.halted = false →
          AccIn (p.span D hmem) (stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init))
  | 0 => ⟨0, Nat.le_refl _, rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨n, hkn, hR, hpre⟩ := reactorH_reach p oracle costModel hH D hmem hooks hIS hSS k
    generalize hu : stepHN costModel (p.span D hmem).base oracle hooks n (lowerProg p).init = u at hR hpre
    -- the state related to step `k` steps as the closed run does, calls no hook and accesses no
    -- memory when running
    have hno : stepH costModel (p.span D hmem).base oracle hooks u = next costModel (p.span D hmem).base oracle u ∧
        HookPre hooks u ∧ (u.world.halted = false → AccIn (p.span D hmem) u) := by
      cases hw : u.world.halted
      · have hn : hookAt hooks u = none := by
          cases k with
          | zero => simp only [MReactorRel] at hR; subst hR; rfl
          | succ j =>
            simp only [MReactorRel] at hR
            rcases hR.2 with hh | ⟨hcur, -⟩
            · rw [hw] at hh; cases hh
            · simp only [hookAt, hcur]
        refine ⟨stepH_of_hookAt hn, ⟨fun _ hk args d h => (by rw [hn] at h; cases h), fun _ => ?_⟩⟩
        cases k with
        | zero => simp only [MReactorRel] at hR; subst hR; trivial
        | succ j =>
          simp only [MReactorRel] at hR
          rcases hR.2 with hh | ⟨hcur, -⟩
          · rw [hw] at hh; cases hh
          · simp only [AccIn, hcur]
      · exact ⟨by simp [stepH, next, hw], fun h => (by rw [hw] at h; cases h), fun h => (by cases h)⟩
    -- one reactor step of the open run
    obtain ⟨t', hreach, hR', -⟩ := mreactor_stepH p oracle costModel hH D hmem (some hooks) hIS hSS k u hR
    unfold ReachL at hreach
    obtain ⟨n', he, -, hacc⟩ := hreach
    have hrun : ∀ j, stepHN costModel (p.span D hmem).base oracle hooks (n + (j + 1)) (lowerProg p).init =
        stepHN costModel (p.span D hmem).base oracle hooks j (next costModel (p.span D hmem).base oracle u) := by
      intro j; rw [stepHN_add, hu, stepHN, hno.1]
    refine ⟨n + (n' + 1), by omega, by rw [hrun]; exact MReactorRel.erase he hR', fun m hm => ?_⟩
    rcases Nat.lt_or_ge m n with hmn | hmn
    · exact hpre m hmn
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hmn
    cases e with
    | zero => rw [Nat.add_zero, hu]; exact ⟨hno.2.1, hno.2.2⟩
    | succ j =>
      rw [hrun]
      obtain ⟨ha, hp⟩ := hacc j (by omega)
      exact ⟨hp, fun _ => ha⟩

/-- Every state of the open run of the lowered reactor of a program, with call hooks in whose run
setting the lowerings of `init` and `step` are sound, meets the precondition of the hook it calls
and accesses only the program's static memory when it is running, because the run reaches every
reactor step after at least as many steps (`reactorH_reach`). -/
theorem reactorH_hookPre (p : Program) (oracle : Oracle) (costModel : CostModel) (hH : MemHyp p)
    (D : UInt64) (hmem : D.toNat + p.memBytes < UInt64.size) (hooks : Callee → Option CallHook)
    (hIS : MSoundAt (p.settingH costModel oracle D hmem (some hooks)) p.init)
    (hSS : MSoundAt (p.settingH costModel oracle D hmem (some hooks)) p.step) (m : Nat) :
    HookPre hooks (stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init) ∧
      ((stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init).world.halted = false →
        AccIn (p.span D hmem) (stepHN costModel (p.span D hmem).base oracle hooks m (lowerProg p).init)) := by
  obtain ⟨n, hn, -, h⟩ := reactorH_reach p oracle costModel hH D hmem hooks hIS hSS (m + 1)
  exact h m (by omega)

end Millipede.Flat

namespace Millipede.Comp.X64

/-- The open run of a compiled module's allocated view from function `g`'s entry with a zero frame
is never stuck and calls each import on its precondition when the open run of `g`'s new number in
a program `Q`, into which the view before the passes renumbers with `g` kept, does so too, although
the runs may never end. The imports of the view before the passes are the module's imports `I`
moved back from the allocation's entry maps (`impsBefore`). The renumbering carries the run to the
view before the passes (`OpenRenum.callsMeet`, `OpenRenum.runs`), and the passes carry it to the
allocated view (`Part.passesForever`), whose zero entry frame agrees with the zero frame. -/
theorem Part.entryForever {T : Part} {M : Nat} {I : List Imp} {Q : Lin.Prog} {J : ImpMap}
    {renumbering : Nat → Nat} {keep : Nat → Bool} {D : UInt64} {oracle : Oracle} {g : Nat} {h : Flat.Heap}
    {w : World} (hC : T.Compiled) (hp : T.passes.p ≠ []) (hlen : I.length = T.base)
    (hr : ImpsReadSig T.out.imports I)
    (R : OpenRenum (T.viewPre M) Q (impsBefore T.passes.maps I) J renumbering keep)
    (hk : Lin.Kept keep (linEntry g Flat.Frame.zero h w))
    (hQ : CallsMeet Millipede.X64.costModel D Q J oracle ((linEntry g Flat.Frame.zero h w).ren renumbering))
    (hQrun : ∀ n, ∃ u, (osem Millipede.X64.costModel D Q J).run oracle
      ((linEntry g Flat.Frame.zero h w).ren renumbering) n = some u) :
    CallsMeet Millipede.X64.costModel D (T.viewM M) I oracle (linEntry g Flat.Frame.zero h w) ∧
      ∀ n, ∃ u, (osem Millipede.X64.costModel D (T.viewM M) I).run oracle (linEntry g Flat.Frame.zero h w) n =
        some u :=
  Part.passesForever hC hp (by simp [impsBefore, hlen]) (Part.impsBefore_moved hC M hlen hr)
    (fun _ _ => rfl) (R.runs hk hQrun) (R.callsMeet hk hQ)

/-- The open Lin run of `openProg` from its start, with imports `J` that its calls of imports find
by the callee map `imps` (`Lin.ImpsMatch`), is never stuck and calls each import on its
precondition, when its start is related to the start of the lowered reactor of a program `q` and
the lowerings of `q`'s `init` and `step` are sound with the imports run as hooks. The open Flat run
of the reactor meets every hook's precondition and accesses only static memory while it runs
(`Flat.reactorH_hookPre`), so `Lin.orel_forever` carries it to the Lin run, and each Lin call of an
import is a Flat one with the same arguments, memory and world. -/
theorem openMain_runs {extras : FnTable} {l : Compile.Lowered} {M : Nat} {D : UInt64} {oracle : Oracle}
    {q : Program} {imps : Flat.Callee → Option Imp} {J : ImpMap}
    (hM : Lin.ImpsMatch (openProg extras l M) imps J)
    (h₀ : Lin.Rel (openProg extras l M) (Flat.lowerProg q).init (openProg extras l M).init)
    (hH : Flat.MemHyp q) (hmem : D.toNat + q.memBytes < UInt64.size) (hMq : q.memBytes = M)
    (hIS : Flat.MSoundAt (q.settingH Millipede.X64.costModel oracle D hmem (some (Imp.hooks D oracle imps))) q.init)
    (hSS : Flat.MSoundAt (q.settingH Millipede.X64.costModel oracle D hmem (some (Imp.hooks D oracle imps))) q.step) :
    CallsMeet Millipede.X64.costModel D (openProg extras l M) J oracle (openProg extras l M).init ∧
      ∀ n, ∃ u, (osem Millipede.X64.costModel D (openProg extras l M) J).run oracle
        (openProg extras l M).init n = some u := by
  -- every state of the open Flat run meets its hook's precondition and accesses static memory
  have hR : ∀ m, Flat.HookPre (Imp.hooks D oracle imps)
        (onextN Millipede.X64.costModel D imps oracle m (Flat.lowerProg q).init) ∧
      ((onextN Millipede.X64.costModel D imps oracle m (Flat.lowerProg q).init).world.halted = false →
        Flat.AccIn (q.span D hmem) (onextN Millipede.X64.costModel D imps oracle m (Flat.lowerProg q).init)) := by
    intro m
    have := Flat.reactorH_hookPre q oracle Millipede.X64.costModel hH D hmem _ hIS hSS m
    simp only [Program.span_base] at this
    rw [onextN_eq_stepHN]; exact this
  obtain ⟨hrun, hcall⟩ := Lin.orel_forever (D := D) (oracle := oracle) hM h₀ fun m hw =>
    Lin.memIn_of_accIn (L := q.span D hmem) rfl (by simp [hMq, openProg]) ((hR m).2 hw)
  refine ⟨fun j v im args d hv hw hx => ?_, hrun⟩
  -- a Lin call of an import is a Flat one of the same state
  obtain ⟨i, hi, hrel⟩ := hcall j v (im, args, d) hv hw hx
  have hwi : (onextN Millipede.X64.costModel D imps oracle i (Flat.lowerProg q).init).world.halted = false := by
    rw [← hrel.world]; exact hw
  have hc' := hookAt_hooks D oracle imps (onextN Millipede.X64.costModel D imps oracle i (Flat.lowerProg q).init)
  rw [hi] at hc'
  have := (hR i).1 hwi _ _ _ hc'
  rw [hrel.frame, hrel.mem, hrel.world]
  exact this

/-- The entry module `T` of the driver's split of a program, compiled, calls each import on its
precondition at every step of the open run of its allocated view from the start, and that run is
never stuck, when the open run of `openProg`, the whole program's linearized functions with the
added functions, does so from its start with the view's imports at their new numbers. The driver's
checks renumber the view into `openProg` with the entry function kept and sent to `openProg`'s entry
function (`Mod.openCheck_renumEntry`), so `Part.entryForever` carries the run back. -/
theorem Part.entryOfOpen {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered} {M : Nat}
    {D : UInt64} {oracle : Oracle} {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT) = .ok l)
    (hlen : I.length = T.base) (hr : ImpsReadSig T.out.imports I)
    (hQ : CallsMeet Millipede.X64.costModel D (openProg extras l M)
      (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length (Imp.ofList (impsBefore T.passes.maps I)))
      oracle (openProg extras l M).init)
    (hQrun : ∀ n, ∃ u, (osem Millipede.X64.costModel D (openProg extras l M)
      (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length (Imp.ofList (impsBefore T.passes.maps I)))).run
        oracle (openProg extras l M).init n = some u) :
    CallsMeet Millipede.X64.costModel D (T.viewM M) I oracle (T.viewM M).init ∧
      ∀ n, ∃ u, (osem Millipede.X64.costModel D (T.viewM M) I).run oracle (T.viewM M).init n = some u := by
  -- the driver's two checks of the module
  obtain ⟨l₁, hl₁, hall⟩ := driverSplit_open hsplit
  obtain ⟨l₂, hl₂, hallE⟩ := driverSplit_openEntry hsplit
  rw [hl] at hl₁ hl₂; cases hl₁; cases hl₂
  have hmem : T.s ∈ srcsOf parts := by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hT
  have hck := hall T.s hmem
  have hckE := hallE T.s hmem
  have hbase : T.base = T.s.imports.length := hC.run.base
  -- the entry function is the module's last function
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
  obtain ⟨m, fr, mf⟩ := tp
  have hkE : T.s.lin[T.s.fns.length]? = some ⟨Mod.entrySym, fr, Lin.linT m 0 ++ [.jmp m.len], []⟩ := by
    simp [Mod.Src.lin, htp]
  -- the renumbering into `openProg` that keeps the entry function
  have R := Mod.openCheck_renumEntry (Q := openProg extras l M) (M := M)
    (stub := Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) hck hckE rfl rfl
    (I := Imp.ofList (impsBefore T.passes.maps I)) (fun g' => by
      simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
      rw [← show I.length = T.s.imports.length from hlen.trans hbase]
      by_cases hg : g' < I.length <;> simp [hg]) hkE rfl
  have hv : T.viewPre M = { Mod.view T.s.imports.length
      (Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) T.s.lin with mem := M } := by
    simp only [Part.viewPre, Part.base, hbase]
  rw [← hv] at R
  have hinit := Part.view_init hC.run htop M
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have hp : T.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  rw [hinit, hbase]
  -- the kept entry function's start is `openProg`'s start
  have hren : ∀ r : Nat → Nat,
      (linEntry (T.s.imports.length + T.s.fns.length) Flat.Frame.zero (fun _ => 0) World.init).ren
        (entryRen r (T.s.imports.length + T.s.fns.length) (Mod.withExtras [] extras l).tab.funs.length) =
      (openProg extras l M).init := fun r => by
    simp [linEntry, Lin.State.ren, entryRen, Lin.Prog.init, openProg, Lin.linearizeTab]
  refine Part.entryForever hC hp hlen hr R ⟨by simp [linEntry], by simp [linEntry]⟩ ?_ ?_
  · rw [hren]; exact hQ
  · rw [hren]; exact hQrun

/-- The start of a Flat program `fp` is related to the start of `openProg`, the linearization of
its hoisted form with the added functions `extras`, when the added functions leave the hoisted
functions at their numbers (`Mod.keepsTab`). Then `openProg` holds each hoisted function where the
linearization of `fp` alone does (`agrees_hoist`), and its entry function is the same code of the
same `main`, so the proof of `Lin.rel_init` carries over. -/
theorem rel_init_open (fp : Flat.Prog) (memBytes M : Nat) (extras : FnTable)
    (hk : Mod.keepsTab ⟨Flat.hoist fp, memBytes⟩ (Mod.withExtras [] extras ⟨Flat.hoist fp, memBytes⟩).tab = true) :
    Lin.Rel (openProg extras ⟨Flat.hoist fp, memBytes⟩ M) fp.init
      (openProg extras ⟨Flat.hoist fp, memBytes⟩ M).init := by
  -- the table with the added functions starts with the hoisted functions
  have htake : ((Mod.withExtras [] extras ⟨Flat.hoist fp, memBytes⟩).tab.funs.take
      (Flat.hoist fp).funs.length) = (Flat.hoist fp).funs := by
    simpa [Mod.keepsTab] using hk
  have hget : ∀ i, i < (Flat.hoist fp).funs.length →
      (Mod.withExtras [] extras ⟨Flat.hoist fp, memBytes⟩).tab.funs[i]? = (Flat.hoist fp).funs[i]? := by
    intro i hi
    rw [← htake, List.getElem?_take_of_lt hi]
  have hlen : (Flat.hoist fp).funs.length ≤ (Mod.withExtras [] extras ⟨Flat.hoist fp, memBytes⟩).tab.funs.length := by
    have := congrArg List.length htake
    simp only [List.length_take] at this; omega
  -- `openProg` agrees with the hoisted functions
  have hag : Lin.Agrees (Flat.Tab.hoistS fp.main []).2 (openProg extras ⟨Flat.hoist fp, memBytes⟩ M) := by
    intro i e hi
    obtain ⟨fn, hfn, h1, h2, h3, h4⟩ := Lin.agrees_hoist fp M i e hi
    refine ⟨fn, ?_, h1, h2, h3, h4⟩
    have hi' : i < (Flat.hoist fp).funs.length := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simpa [Flat.hoist, Flat.Tab.nameFns_length] using this
    have hw : i < (Mod.withExtras [] extras ⟨Flat.hoist fp, memBytes⟩).tab.funs.length := by omega
    simp only [Lin.linearize, Lin.linearizeTab] at hfn
    rw [List.getElem?_append_left (by simpa using hi'), List.getElem?_map] at hfn
    simp only [openProg, Lin.linearizeTab]
    rw [List.getElem?_append_left (by simpa using hw), List.getElem?_map, hget i hi']
    exact hfn
  have hmain : (openProg extras ⟨Flat.hoist fp, memBytes⟩ M).funs[(openProg extras ⟨Flat.hoist fp, memBytes⟩ M).main]? =
      some ⟨"main", fp.frame, Lin.linT (Flat.Tab.hoistS fp.main []).1 0 ++ [.jmp (Lin.Stmt.len fp.main)], []⟩ := by
    simp [openProg, Lin.linearizeTab, Mod.withExtras, Flat.hoist, Lin.len_hoistS]
  refine ⟨rfl, rfl, rfl, rfl, ⟨[], hag, _, hmain, _, rfl⟩, ?_⟩
  refine Lin.MatchK.stop ⟨_, hmain, [], ?_⟩
  simp only [Flat.Prog.init, Lin.Prog.init, Nat.zero_add, List.append_nil]
  rw [← Lin.len_hoistS fp.main [], ← Lin.linT_length _ 0]; exact List.drop_left' rfl

/-- The entry module `T` of the driver's split of a safe source program `pT`, whose imports meet
their contracts and whose added functions are coherent, calls each import on its precondition at
every step of the open run of its allocated view from the start, for every oracle, when the
optimized program's `init` and `step` call the added functions by their bodies (`Exp.Coh`).

The optimized program is safe (`Opt.Sim.safe`) and lowers (`Flat.MemHyp.of_checks`); its `init` and
`step` fit the imports' hooks (`Exp.openHooks_of`, `openCallees_fit`), because the driver refuses
reference calls of added functions from them (`Mod.extrasByValue`), so their lowerings are sound
with the imports run as hooks (`lowerM_sound`, `Exp.hookOk_open`). The driver's check `Mod.keepsTab` relates the start of the
lowered reactor to the start of `openProg` (`rel_init_open`). Then `openMain_runs` gives the open
run of `openProg` and `Part.entryOfOpen` carries it to the view. -/
theorem entryCalls_of_coh {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered} {D : UInt64}
    {imps : List Export}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true) (hsafe : pT.Safe)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT) = .ok l) (hD : D.toNat + l.memBytes < 2 ^ 64)
    (hI : ImpsFromSrc T.k D l.memBytes extras T.out.imports (imps.map (Export.imp T.k)))
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D l.memBytes T.k (Compile.x64C T.o) T.out g e)
    (himps : imps.length = T.base) (hcoh : extras.Coh)
    (hci : (Mod.optimized o x64Linux pT).init.Coh extras) (hcs : (Mod.optimized o x64Linux pT).step.Coh extras)
    (oracle : Oracle) :
    CallsMeet Millipede.X64.costModel D (T.viewM l.memBytes) (imps.map (Export.imp T.k))
      oracle (T.viewM l.memBytes).init := by
  -- the imports' hooks fit the added functions
  have hread := impsReadSig_of hshape
  obtain ⟨hhook, hrefs⟩ := openCallees_fit hsplit hT hC hl hI hread
  have hM := openProg_impsMatch (M := l.memBytes) hsplit hT hl (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k))))
  have hlen : (imps.map (Export.imp T.k)).length = T.base := by simp [himps]
  have hE := fun hQ hQrun => Part.entryOfOpen (M := l.memBytes) (oracle := oracle) (D := D) hsplit hT hC htop hl hlen hread hQ hQrun
  -- the driver's checks keep the lowered program's functions in `openProg` and refuse
  -- reference calls of added functions, so of imports, from `init` and `step`
  obtain ⟨l', hl', hk, hbv⟩ := driverSplit_keepsTab hsplit
  rw [hl] at hl'; cases hl'
  have hnone : ∀ name ∈ ((Mod.optimized o x64Linux pT).init.refCallees extras ++
      (Mod.optimized o x64Linux pT).step.refCallees extras), ∀ c : Flat.Callee, c.name = name →
      openCallees modOf top o extras l T.s (impsBefore T.passes.maps (imps.map (Export.imp T.k))) c = none := by
    intro name hn c hcn
    cases hc : openCallees modOf top o extras l T.s (impsBefore T.passes.maps (imps.map (Export.imp T.k))) c with
    | none => rfl
    | some im' =>
      exfalso
      obtain ⟨src, -, -, -, -, hx, -⟩ := hhook c im' hc
      have := List.all_eq_true.1 hbv name hn
      rw [← hcn, hx] at this; simp at this
  have hri := fun name (hn : name ∈ (Mod.optimized o x64Linux pT).init.refCallees extras) =>
    hnone name (List.mem_append_left _ hn)
  have hrs := fun name (hn : name ∈ (Mod.optimized o x64Linux pT).step.refCallees extras) =>
    hnone name (List.mem_append_right _ hn)
  generalize hq : Mod.optimized o x64Linux pT = q at hl hci hcs hri hrs
  have hqs : q.Safe := hq ▸ Opt.Sim.safe (Mod.optimized_sim o x64Linux pT) hsafe
  -- the lowering of the optimized program
  have hlow : Compile.checks q = true ∧ ∃ fp, Flat.lower q = .ok fp ∧ l = ⟨Flat.hoist fp, q.memBytes⟩ := by
    unfold Compile.lowerAt at hl
    split at hl
    · cases hl
    · rename_i hc
      cases hf : Flat.lower q <;> simp [hf, bind, Except.bind, pure, Except.pure] at hl
      exact ⟨by simpa using hc, _, rfl, hl.symm⟩
  obtain ⟨hchk, fp, hfp, rfl⟩ := hlow
  have h₀ : Lin.Rel (openProg extras ⟨Flat.hoist fp, q.memBytes⟩ q.memBytes) (Flat.lowerProg q).init
      (openProg extras ⟨Flat.hoist fp, q.memBytes⟩ q.memBytes).init := by
    have hfp' : fp = Flat.lowerProg q := by
      unfold Flat.lower at hfp; split at hfp
      · cases hfp; rfl
      · cases hfp
    have := rel_init_open fp q.memBytes q.memBytes extras hk
    rw [hfp'] at this ⊢; exact this
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hfp
    (by simp only [Compile.checks, Bool.and_eq_true] at hchk; exact hchk.2) (checks_lawful hchk) hqs
  have hmo : q.init.memOk = true ∧ q.step.memOk = true := by
    unfold Flat.lower at hfp
    split at hfp
    · rename_i hok; simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2⟩
    · cases hfp
  have hmem : D.toNat + q.memBytes < UInt64.size := hD
  have hrun : openRun Millipede.X64.costModel oracle (q.span D hmem)
      (openCallees modOf top o extras ⟨Flat.hoist fp, q.memBytes⟩ T.s
        (impsBefore T.passes.maps (imps.map (Export.imp T.k)))) =
      q.settingH Millipede.X64.costModel oracle D hmem (some (Imp.hooks D oracle
        (openCallees modOf top o extras ⟨Flat.hoist fp, q.memBytes⟩ T.s
          (impsBefore T.passes.maps (imps.map (Export.imp T.k)))))) := by
    simp only [openRun, Program.settingH, Program.span_base]
  have hsound : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.memOk = true → e.Coh extras →
      (∀ name ∈ e.refCallees extras, ∀ c : Flat.Callee, c.name = name →
        openCallees modOf top o extras ⟨Flat.hoist fp, q.memBytes⟩ T.s
          (impsBefore T.passes.maps (imps.map (Export.imp T.k))) c = none) →
      Flat.MSoundAt (q.settingH Millipede.X64.costModel oracle D hmem (some (Imp.hooks D oracle
        (openCallees modOf top o extras ⟨Flat.hoist fp, q.memBytes⟩ T.s
          (impsBefore T.passes.maps (imps.map (Export.imp T.k))))))) e := by
    intro varTypes t e hm he hr
    rw [← hrun]
    exact Flat.lowerM_sound _ e hm (Exp.hookOk_open (by simp) (by simp) e
      (Exp.openHooks_of (k := T.k) (D := D) (M := q.memBytes) hcoh hhook hrefs e he hr))
  -- the open run of `openProg`, carried to the view
  obtain ⟨hQ, hQrun⟩ := openMain_runs hM h₀ hH hmem rfl (hsound q.init hmo.1 hci hri) (hsound q.step hmo.2 hcs hrs)
  exact (hE hQ hQrun).1

/-- The entry module `T` of the driver's split of a safe source program `pT`, whose imports meet
their contracts and whose added functions are coherent, calls each import on its precondition at
every step of the open run of its allocated view from the start, for every oracle, although that
run never ends.

`entryCalls_of_coh` proves it given one more fact, which nothing gives yet: the optimized
program's `init` and `step` call each added function with that function's body (`Exp.Coh`). The
Core passes rewrite the bodies of the functions a program calls, so a body in the optimized
program can differ from the added function of its name, and the driver's checks compare only their
lowered code. -/
def EntryCalls.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (pT : Program)
    (parts : List Part) (T : Part) (l : Compile.Lowered) (D : UInt64) (imps : List Export),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → pT.Safe → Compile.lowerAt (Mod.optimized o x64Linux pT) = .ok l →
    D.toNat + l.memBytes < 2 ^ 64 →
    ImpsFromSrc T.k D l.memBytes extras T.out.imports (imps.map (Export.imp T.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D l.memBytes T.k (Compile.x64C T.o) T.out g e) →
    imps.length = T.base → extras.Coh →
    ∀ oracle : Oracle, CallsMeet Millipede.X64.costModel D (T.viewM l.memBytes) (imps.map (Export.imp T.k))
      oracle (T.viewM l.memBytes).init

end Millipede.Comp.X64
