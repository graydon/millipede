module

public import Millipede.Link.EntryStack
public import Millipede.Link.ModuleReturns

@[expose] public section

/-!
# Calls of imports in a link lie in the callees' domains

An export's precondition is its domain: the entries from which its open call ends while every call
of an import that it makes meets that import's precondition. A module of a link calls exports of
the modules before it, and this file proves, from the link's own facts, that every such call that
the entry module's open run makes from the program's start lies in the callee's domain.

The argument runs on the closed run of the program `Q` that the linked modules make together.
`LinEnds` says that a closed call ends, and `CallsEnd` that every call that a closed run makes
ends. A closed run from a call state is the callee's run with the caller's activations added under
its own until the callee ends (`run_lift_ends`), so a call ends when the run that makes it later
reaches a state with nothing suspended (`LinEnds.of_call`). That gives `CallsEnd` of every call
that ends (`LinEnds.callsEnd`) and of a run that reaches such states arbitrarily late
(`CallsEnd.of_boundaries`). `Q`'s run from its start is one: it refines the source program, each
of whose steps is a reactor step that ends at the reactor loop's test with nothing suspended
(`lock_boundaries`).

A module's open run follows `Q`'s closed run renumbered while its calls of imports are answered,
and its open call ends when the closed call ends (`Glued.oends`). `Layout.callsMeet` shows, step by
step, that every call of an import in a module's open run lies in the callee's domain when the
calls of the closed run it follows end and the exports of earlier modules are called only on
their domains whenever their closed calls end (`Layout.ExpsMeet`). `Layout.expsMeet` proves the
latter by induction over link order, putting the entry in the domain with `Part.dom_of_ends`.
`EntryLin.of_parts` applies `Layout.callsMeet` to the entry module, whose closed run is `Q`'s run
from its start.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)

/-! ## Calls of a closed run end -/

/-- The closed Lin call of function `g` of `Q` from frame `f`, heap `h` and world `w` ends: its run
reaches a halted world or `ret` of the function it entered with nothing suspended. -/
def LinEnds (costModel : CostModel) (D : UInt64) (Q : Lin.Prog) (oracle : Oracle) (g : Nat) (f : Frame)
    (h : Heap) (w : World) : Prop :=
  ∃ n s, (Lin.sem costModel D Q).run oracle (linEntry g f h w) n = some s ∧ OFinal Q s

/-- Every call that the closed run of `Q` from `s₀` makes in a running world ends. -/
def CallsEnd (costModel : CostModel) (D : UInt64) (Q : Lin.Prog) (oracle : Oracle) (s₀ : State) : Prop :=
  ∀ m u fn G args d, (Lin.sem costModel D Q).run oracle s₀ m = some u → u.world.halted = false →
    Q.funs[u.fn]? = some fn → fn.code[u.pc]? = some (.call G args d) →
    LinEnds costModel D Q oracle G (Frame.ofList (args.map (Operand.eval u.frame))) u.mem u.world

/-- A halted Lin state stays where it is. -/
theorem lin_run_halted {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} {u : State}
    (hh : u.world.halted = true) : ∀ n, (Lin.sem costModel D Q).run oracle u n = some u
  | 0 => rfl
  | n + 1 => by
    rw [Sem.run_succ, show (Lin.sem costModel D Q).step oracle u = some u from Lin.step_halted costModel D Q oracle u hh,
      Option.bind_some]
    exact lin_run_halted hh n

/-- A running state at `ret` with nothing suspended takes no Lin step. -/
theorem lin_step_ret {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} {s : State}
    {fn : Lin.Fn} (hw : s.world.halted = false) (hst : s.stack = []) (hf : Q.funs[s.fn]? = some fn)
    (hi : fn.code[s.pc]? = some .ret) : Lin.step costModel D Q oracle s = none := by
  rw [Lin.step_fetch hw hf hi rfl]
  simp [Lin.exec, hst]

/-- A closed run from a state that ends stays there: a halted state stutters, and `ret` with
nothing suspended takes no step. -/
theorem lin_run_from_final {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} {z u : State}
    (hz : OFinal Q z) {e : Nat} (h : (Lin.sem costModel D Q).run oracle z e = some u) : u = z := by
  rcases hz with hh | ⟨fn, hst, hf, hi⟩
  · rw [lin_run_halted hh] at h; exact (Option.some.inj h).symm
  by_cases hh : z.world.halted = true
  · rw [lin_run_halted hh] at h; exact (Option.some.inj h).symm
  cases e with
  | zero => exact (Option.some.inj h).symm
  | succ e =>
    rw [Sem.run_succ] at h
    change (Lin.step costModel D Q oracle z).bind _ = _ at h
    rw [lin_step_ret (Bool.eq_false_iff.2 hh) hst hf hi] at h
    cases h

/-- A state that has not ended steps with activations added under its own as it steps without
them. Only `ret` with nothing suspended steps differently, and it ends the state. -/
theorem step_lift_of_not_final {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle}
    {x : State} (st : List Act) (c : Nat) (hx : ¬ OFinal Q x) :
    Lin.step costModel D Q oracle (lift st c x) = (Lin.step costModel D Q oracle x).map (lift st c) := by
  cases hs : Lin.step costModel D Q oracle x with
  | some x' => exact step_lift st c hs
  | none =>
    have hw : x.world.halted = false := Bool.eq_false_iff.2 fun h => hx (.inl h)
    rw [Option.map_none]
    cases hz : Lin.step costModel D Q oracle (lift st c x) with
    | none => rfl
    | some z =>
      -- the lifted state steps, so the state itself steps unless it is at `ret` with an empty stack
      exfalso
      obtain ⟨fn, i, hf, hi, hm, -⟩ := step_inv (s := lift st c x) hw hz
      have he := Lin.step_fetch (costModel := costModel) (oracle := oracle) hw hf hi hm
      rw [hs] at he
      cases i <;> simp [Lin.exec] at he
      cases hst : x.stack with
      | nil => exact hx (.inr ⟨fn, hst, hf, hi⟩)
      | cons a st' => simp [hst] at he

/-- The run from a state with the activations `st` added under its own is the run without them
until it ends. When the run with them reaches a state with nothing suspended, or a halted one, the
run without them has reached a state that ends: a halted one or `ret` with nothing suspended. -/
theorem run_lift_ends {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} (st : List Act)
    (c : Nat) (hst : st ≠ []) :
    ∀ (n : Nat) (x z : State), (Lin.sem costModel D Q).run oracle (lift st c x) n = some z →
      (z.stack = [] ∨ z.world.halted = true) →
      ∃ k y, (Lin.sem costModel D Q).run oracle x k = some y ∧ OFinal Q y
  | 0, x, z, h, hz => by
    cases h
    refine ⟨0, x, rfl, .inl ?_⟩
    rcases hz with hz | hz
    · exact absurd (List.append_eq_nil_iff.1 hz).2 hst
    · exact hz
  | n + 1, x, z, h, hz => by
    by_cases hx : OFinal Q x
    · exact ⟨0, x, rfl, hx⟩
    rw [Sem.run_succ] at h
    change (Lin.step costModel D Q oracle (lift st c x)).bind _ = _ at h
    rw [step_lift_of_not_final st c hx] at h
    cases hs : Lin.step costModel D Q oracle x with
    | none => rw [hs] at h; cases h
    | some x' =>
      rw [hs, Option.map_some, Option.bind_some] at h
      obtain ⟨k, y, hk, hy⟩ := run_lift_ends st c hst n x' z h hz
      refine ⟨k + 1, y, ?_, hy⟩
      rw [Sem.run_succ]
      change (Lin.step costModel D Q oracle x).bind _ = _
      rw [hs, Option.bind_some]
      exact hk

/-- A call that a closed run makes ends when the run later reaches a state with nothing suspended,
or a halted one. After the call's step the run is the callee's run with the caller's activations
under it, which reach the empty stack only through the callee's `ret`. -/
theorem LinEnds.of_call {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} {s₀ u z : State}
    {m N : Nat} {fn : Lin.Fn} {G : Nat} {args : List Operand} {d : Nat}
    (hu : (Lin.sem costModel D Q).run oracle s₀ m = some u) (hw : u.world.halted = false)
    (hf : Q.funs[u.fn]? = some fn) (hc : fn.code[u.pc]? = some (.call G args d))
    (hz : (Lin.sem costModel D Q).run oracle s₀ N = some z) (hmN : m < N)
    (hb : z.stack = [] ∨ z.world.halted = true) :
    LinEnds costModel D Q oracle G (Frame.ofList (args.map (Operand.eval u.frame))) u.mem u.world := by
  let act : Act := ⟨u.fn, u.pc + 1, u.frame, d⟩
  have h1 : Lin.step costModel D Q oracle u =
      some (lift (act :: u.stack) u.clock
        (linEntry G (Frame.ofList (args.map (Operand.eval u.frame))) u.mem u.world)) := by
    rw [Lin.step_fetch hw hf hc rfl]
    simp [Lin.exec, lift, linEntry, act]
  have hrest : (Lin.sem costModel D Q).run oracle (lift (act :: u.stack) u.clock
      (linEntry G (Frame.ofList (args.map (Operand.eval u.frame))) u.mem u.world)) (N - m - 1) =
      some z := by
    rw [show N = m + (1 + (N - m - 1)) by omega, Sem.run_add_of hu, Sem.run_add,
      Sem.run_one h1, Option.bind_some] at hz
    exact hz
  exact run_lift_ends _ _ (List.cons_ne_nil _ _) _ _ _ hrest hb

/-- Every call that a closed run makes ends when the run reaches states with nothing suspended, or
halted ones, arbitrarily late. -/
theorem CallsEnd.of_boundaries {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle}
    {s₀ : State}
    (hb : ∀ N, ∃ m z, N ≤ m ∧ (Lin.sem costModel D Q).run oracle s₀ m = some z ∧
      (z.stack = [] ∨ z.world.halted = true)) :
    CallsEnd costModel D Q oracle s₀ := by
  intro m u fn G args d hu hw hf hc
  obtain ⟨N, z, hN, hz, hzb⟩ := hb (m + 1)
  exact LinEnds.of_call hu hw hf hc hz (by omega) hzb

/-- Every call that a closed call that ends makes ends. The run reaches its end after every call
it makes, because from a halted state it stays halted and from `ret` with nothing suspended it
takes no step. -/
theorem LinEnds.callsEnd {costModel : CostModel} {D : UInt64} {Q : Lin.Prog} {oracle : Oracle} {g : Nat}
    {f : Frame} {h : Heap} {w : World} (hE : LinEnds costModel D Q oracle g f h w) :
    CallsEnd costModel D Q oracle (linEntry g f h w) := by
  obtain ⟨N, z, hz, hfin⟩ := hE
  intro m u fn G args d hu hw hf hc
  have hzb : z.stack = [] ∨ z.world.halted = true := by
    rcases hfin with h | ⟨-, h, -⟩
    · exact .inr h
    · exact .inl h
  refine LinEnds.of_call hu hw hf hc hz ?_ hzb
  -- the call comes before the end: after the end the run is halted or stuck
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Sem.run_add_of hz] at hu
  obtain rfl := lin_run_from_final hfin hu
  rcases hfin with hh | ⟨fnz, -, hfz, hiz⟩
  · rw [hh] at hw; cases hw
  · rw [hfz] at hf; cases hf
    rw [hiz] at hc; cases hc

/-! ## The closed run of a link reaches reactor-step boundaries -/

section Lock
open Millipede.X64 (costModel)

variable {p : Program} {fp : Flat.Prog} {Q : Lin.Prog} {k c : Nat}

/-- The forward simulation of a safe source program by the closed run of a program `Q` that refines
in lock step the linearization of its lowering, with the data region at `D`: the lowering's, then
the linearization's, then the lock step's. -/
noncomputable def lockSim (hH : Flat.MemHyp p) (hl : Flat.lower p = .ok fp)
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) Q k c) {D : UInt64}
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) : FwdSim (p.sem oracle costModel) (Lin.sem costModel D Q) oracle :=
  ((Flat.lowerSim p oracle costModel hH D hD).comp
    (Lin.linearize_sim fp p.memBytes D oracle costModel (Lin.lowerInBounds p fp hl hH D hD costModel oracle))).comp
    (L.sim costModel D oracle)

/-- The source program's start and `Q`'s start are related by `lockSim`. -/
theorem lockSim_init (hH : Flat.MemHyp p) (hl : Flat.lower p = .ok fp)
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) Q k c) {D : UInt64}
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) :
    (lockSim hH hl L hD oracle).R (L.init.choose, (Lin.measure fp.init, ())) (0 : Nat) Q.init := by
  have hfp : fp = Flat.lowerProg p := by
    unfold Flat.lower at hl
    split at hl
    · exact (Except.ok.inj hl).symm
    · cases hl
  exact ⟨_, ⟨fp.init, show fp.init = (Flat.lowerProg p).init by rw [hfp], rfl,
    Lin.rel_init fp p.memBytes, Flat.Reach.refl _⟩, L.init.choose_spec⟩

/-- A state of `Q` related by `lockSim` to the source program after a reactor step, which has not
halted, is at the reactor loop's test `jz 1` with nothing suspended. -/
theorem lockSim_boundary (hH : Flat.MemHyp p) (hl : Flat.lower p = .ok fp)
    (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) Q k c) {D : UInt64}
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) {i : (lockSim hH hl L hD oracle).Idx}
    {j : Nat} {u : Lin.State} (hR : (lockSim hH hl L hD oracle).R i (j + 1) u)
    (hh : u.world.halted = false) :
    u.stack = [] ∧ ∃ fn l, Q.funs[u.fn]? = some fn ∧ fn.code[u.pc]? = some (.jz (.imm 1) l) := by
  obtain ⟨u₀, ⟨tf, hRR, -, hrel⟩, hL⟩ := hR
  have hh₀ : u₀.world.halted = false := by rw [← L.world hL]; exact hh
  obtain ⟨h1, h2⟩ := Sel.memBoundary hRR hrel.1 hh₀
  exact L.boundary hL h1 h2

/-- The closed run of a program `Q` that refines in lock step the linearization of a safe source
program, with the data region at `D` inside the address space, reaches states with nothing
suspended, or halted ones, arbitrarily late. The source semantics takes one step per reactor step
and never gets stuck, so the simulation reaches related states arbitrarily late, and a related
state after a reactor step that has not halted is at the reactor loop's test with nothing
suspended. -/
theorem lock_boundaries (hchk : Compile.checks p = true) (hsafe : p.Safe)
    (hl : Flat.lower p = .ok fp) (L : RegAlloc.Lock (Lin.linearize fp p.memBytes) Q k c)
    {D : UInt64} (hD : D.toNat + Q.mem < 2 ^ 64) (oracle : Oracle)
    (N : Nat) :
    ∃ m z, N ≤ m ∧ (Lin.sem costModel D Q).run oracle Q.init m = some z ∧
      (z.stack = [] ∨ z.world.halted = true) := by
  have hH : Flat.MemHyp p := Flat.MemHyp.of_checks hl
    (by simp only [Compile.checks, Bool.and_eq_true] at hchk; exact hchk.2) (checks_lawful hchk)
    hsafe
  have hD' : D.toNat + p.memBytes < UInt64.size := by rw [← show Q.mem = p.memBytes from L.mem]; exact hD
  let sim := lockSim hH hl L hD' oracle
  -- one source step, then related states at least `N` target steps later
  obtain ⟨i₁, t₁, m₁, hm₁, hR₁, -, -⟩ := sim.step (lockSim_init hH hl L hD' oracle) (s' := (1 : Nat)) rfl
  obtain ⟨i', s', t', n, m, hs', ht', hR', hNm⟩ :=
    sim.reach N i₁ 1 t₁ hR₁ (p.sem_neverStuck oracle costModel oracle 1)
  have hs1 : s' = n + 1 := by
    rw [Program.sem_run] at hs'; exact (Option.some.inj hs').symm.trans (Nat.add_comm 1 n)
  subst hs1
  refine ⟨m₁ + m, t', by omega, by rw [Sem.run_add_of hm₁]; exact ht', ?_⟩
  cases hh : t'.world.halted
  · exact .inl (lockSim_boundary hH hl L hD' oracle hR' hh).1
  · exact .inr rfl

end Lock

/-! ## An open call ends when the closed call ends -/

namespace Glued

variable {P Q : Lin.Prog} {I : List Imp} {J : ImpMap} {renumbering : Nat → Nat} {D : UInt64}

/-- A state of `P`'s own functions ends in `P` when its renumbered state ends in `Q`, because `Q`
holds each such function renumbered, and renumbering keeps `ret` and the empty stack. -/
theorem final_of_ren (G : Glued P Q I J renumbering) {s : State} (hs : OwnState I s)
    (hf : ∃ fn, P.funs[s.fn]? = some fn) (h : OFinal Q (s.ren renumbering)) : OFinal P s := by
  rcases h with hh | ⟨fnQ, hst, hfQ, hiQ⟩
  · exact .inl hh
  obtain ⟨fn, hfn⟩ := hf
  obtain ⟨m, hq⟩ := G.funs _ _ hs.1 hfn
  rw [show (s.ren renumbering).fn = renumbering s.fn from rfl, hq] at hfQ
  cases hfQ
  simp only [Lin.Fn.renN, Lin.State.ren, List.getElem?_map, Option.map_eq_some_iff] at hiQ
  obtain ⟨i0, h0, he⟩ := hiQ
  cases i0 <;> simp [Lin.Instr.ren] at he
  exact .inr ⟨fn, by simpa [Lin.State.ren] using hst, hfn, h0⟩

/-- The open call of one of `P`'s own functions ends when the closed call of its renumbered
function in `Q` ends and every call of an import in the open run is answered at its renumbered
callee. The open run follows the closed run, and a state of it that has not ended corresponds to a
closed state before the closed call's end, which steps, so the open state steps as well. -/
theorem oends (G : Glued P Q I J renumbering) (hd : CallsDownOpen P I) {costModel : CostModel} {oracle : Oracle}
    {g : Nat} (hg : I.length ≤ g) (hgl : g < P.funs.length) {f : Frame} {h : Heap} {w : World}
    (HV : ∀ k y fn g' args d im, (osem costModel D P I).run oracle (linEntry g f h w) k = some y →
      y.world.halted = false → P.funs[y.fn]? = some fn → fn.code[y.pc]? = some (.call g' args d) →
      J (renumbering g') = some im →
      im.Answers costModel D Q oracle (renumbering g') (args.map (Operand.eval y.frame)) y.mem y.world)
    (hE : LinEnds costModel D Q oracle (renumbering g) f h w) :
    ∃ n s, (osem costModel D P I).run oracle (linEntry g f h w) n = some s ∧ OFinal P s := by
  obtain ⟨N, z, hz, hfin⟩ := hE
  have hF := G.follows hg HV
  have hent : (linEntry g f h w).ren renumbering = linEntry (renumbering g) f h w := by
    simp [linEntry, Lin.State.ren]
  -- one open step from a state that has not ended, matched by closed steps before the end
  have step : ∀ n s m u, (osem costModel D P I).run oracle (linEntry g f h w) n = some s →
      (Lin.sem costModel D Q).run oracle (linEntry (renumbering g) f h w) m = some u → Same (s.ren renumbering) u →
      OFinal P s ∨ (m < N ∧ ∃ s' j u', 0 < j ∧
        (osem costModel D P I).run oracle (linEntry g f h w) (n + 1) = some s' ∧
        (Lin.sem costModel D Q).run oracle (linEntry (renumbering g) f h w) (m + j) = some u' ∧ Same (s'.ren renumbering) u') := by
    intro n s m u hn hm hst
    by_cases hw : s.world.halted = true
    · exact .inl (.inl hw)
    obtain rfl : u = s.ren renumbering := hst.resolve_right fun ⟨hh, _⟩ => hw hh
    obtain ⟨hFn, hO⟩ := G.orun_fnsIn hd hg hgl n s hn
    have hfn : ∃ fn, P.funs[s.fn]? = some fn := ⟨_, List.getElem?_eq_getElem hFn.1⟩
    by_cases hfs : OFinal P s
    · exact .inl hfs
    have hmN : m < N := by
      refine Nat.lt_of_not_le fun hle => ?_
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [Sem.run_add_of hz] at hm
      obtain rfl := lin_run_from_final hfin hm
      exact hfs (G.final_of_ren hO hfn hfin)
    -- the closed state steps, so the open state steps, and the closed run follows
    have hq : (Lin.step costModel D Q oracle (s.ren renumbering)).isSome := by
      have := Sem.run_isSome_of_le (Nat.succ_le_of_lt hmN) (by rw [hz]; rfl)
      rwa [Sem.run_succ_right, hm, Option.bind_some] at this
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (G.ostep_isSome hO hfn hq)
    obtain ⟨j, u', hj, hu', hst', -⟩ := hF n s s' (s.ren renumbering) hn hs' (.inl rfl)
    refine .inr ⟨hmN, s', j, u', hj, ?_, by rw [Sem.run_add_of hm]; exact hu', hst'⟩
    rw [Sem.run_succ_right, hn]; exact hs'
  -- by induction on the closed steps left before the end
  suffices H : ∀ e n s m u, N - m ≤ e → (osem costModel D P I).run oracle (linEntry g f h w) n = some s →
      (Lin.sem costModel D Q).run oracle (linEntry (renumbering g) f h w) m = some u → Same (s.ren renumbering) u →
      ∃ n s, (osem costModel D P I).run oracle (linEntry g f h w) n = some s ∧ OFinal P s from
    H N 0 _ 0 _ (Nat.sub_le _ _) rfl rfl (.inl hent.symm)
  intro e
  induction e with
  | zero =>
    intro n s m u he hn hm hst
    rcases step n s m u hn hm hst with hfs | ⟨hmN, -⟩
    · exact ⟨n, s, hn, hfs⟩
    · omega
  | succ e ih =>
    intro n s m u he hn hm hst
    rcases step n s m u hn hm hst with hfs | ⟨hmN, s', j, u', hj, hn', hm', hst'⟩
    · exact ⟨n, s, hn, hfs⟩
    · exact ih (n + 1) s' (m + j) u' (by omega) hn' hm' hst'

end Glued

/-- An open call whose run reaches a state that ends returns, with that state's memory, world and
clock and, when it has not halted, the words its `ret` returns. -/
theorem oreturns_of_final {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap} {oracle : Oracle}
    {g : Nat} {f : Frame} {h : Heap} {w : World} {n : Nat} {s : State}
    (hn : (osem costModel D P I).run oracle (linEntry g f h w) n = some s) (hs : OFinal P s) :
    ∃ o, OReturns costModel D P I oracle g f h w o s.clock := by
  rcases hs with hh | ⟨fn, hst, hf, hi⟩
  · exact ⟨⟨[], s.mem, s.world⟩, n, s, hn, rfl, rfl, rfl, .inl hh⟩
  · exact ⟨⟨fn.ret.map (·.eval s.frame), s.mem, s.world⟩, n, s, hn, rfl, rfl, rfl,
      .inr ⟨fn, hst, hf, hi, rfl⟩⟩

/-! ## Calls of imports in a link -/

/-- Some frame holds up to six argument words in their pinned locations, because the six argument
locations are distinct. -/
theorem argsAt_exists (k : Nat) (ws : List UInt64) (hl : ws.length ≤ 6) : ∃ f, ArgsAt k ws f := by
  have hinj : ∀ i, i < 6 → ∀ j, j < 6 → Compile.x64Args.getD i 0 = Compile.x64Args.getD j 0 →
      i = j := by decide
  refine ⟨fun x => ws.getD (((List.range ws.length).find?
    fun i => k + Compile.x64Args.getD i 0 == x).getD 0) 0, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, (List.range ws.length).find?
      (fun i => k + Compile.x64Args.getD i 0 == k + Compile.x64Args.getD j 0) = some i :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, List.mem_range.2 hj, by simp⟩)
  have hil : i < ws.length := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  have hij : i = j := hinj i (by omega) j (by omega) (by simpa using List.find?_some hi)
  subst hij
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  simp only [hi, Option.getD_some, List.getElem?_eq_getElem hj]

open Millipede.Mod

namespace Layout

variable {D : UInt64} {ms : List LinkMod} {Q : Lin.Prog} {renumbering : Nat → Nat → Nat}

/-- The exports of the modules before module `m` of a link are called only on their domains when
their closed calls end (proof-only): an export of an earlier module, called in a running world with
words `vs` from an entry whose closed call in `Q` ends, meets its precondition. -/
def ExpsMeet (D : UInt64) (ms : List LinkMod) (Q : Lin.Prog) (renumbering : Nat → Nat → Nat) (oracle : Oracle)
    (m : Nat) : Prop :=
  ∀ m' P' imps', m' < m → ms[m']? = some (P', imps') → ∀ j fn, P'.passes.p[j]? = some fn →
    P'.exported j fn = true → ∀ vs h w, w.halted = false →
    LinEnds Millipede.X64.costModel D Q oracle (renumbering m' (P'.base + j)) (Frame.ofList vs) h w →
    ((P'.exp D Q.mem imps' j fn).imp P'.k).pre oracle D vs h w

/-- Every call of an import that the open run of a function of module `t` makes lies in the
callee's domain, when every call that the closed run of `Q` from the renumbered entry makes ends and
the exports of the modules before `t` are called only on their domains when their closed calls end.

The proof is by induction over the steps of the open run. When every earlier call of an import
meets its precondition, each is answered by the exporter's Lin call (`Layout.answers`), so the open
run up to the step is the closed run renumbered. A call of an import at the step is then a call of
the closed run, which ends, at the number of an earlier module's export. -/
theorem callsMeet (L : Layout D Q.mem ms Q renumbering) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok D Q.mem)
    {t : Nat} {T : Part} {imps : List Export} (ht : ms[t]? = some (T, imps))
    (hI : imps.length = T.base) {oracle : Oracle} (hexps : ExpsMeet D ms Q renumbering oracle t) {g : Nat}
    (hg : T.base ≤ g) {f : Frame} {h : Heap} {w : World}
    (hE : CallsEnd Millipede.X64.costModel D Q oracle (linEntry (renumbering t g) f h w)) :
    CallsMeet Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k)) oracle (linEntry g f h w) := by
  have G := L.glued ht hI
  have htl : t < ms.length := (List.getElem?_eq_some_iff.1 ht).1
  have hgI : Imp.ofList (imps.map (Export.imp T.k)) g = none := by
    simp [hI, hg]
  have h0 : OwnState (imps.map (Export.imp T.k)) (linEntry g f h w) := ⟨hgI, by simp [linEntry]⟩
  have hent : (linEntry g f h w).ren (renumbering t) = linEntry (renumbering t g) f h w := by
    simp [linEntry, Lin.State.ren]
  intro n
  induction n using Nat.strongRecOn with
  | _ n IHn =>
  intro s im args d hs hw hi
  -- every call of an import before step `n` is answered by the exporter's Lin call
  have HV : ∀ k' y fn g' args d im, k' < n →
      (osem Millipede.X64.costModel D (T.viewM Q.mem) (imps.map (Export.imp T.k))).run oracle (linEntry g f h w)
        k' = some y → y.world.halted = false → (T.viewM Q.mem).funs[y.fn]? = some fn →
      fn.code[y.pc]? = some (.call g' args d) → impsAt renumbering t T imps (renumbering t g') = some im →
      im.Answers Millipede.X64.costModel D Q oracle (renumbering t g') (args.map (Operand.eval y.frame)) y.mem
        y.world := by
    intro k' y fn g' args d im hk' hy hyw hf hc hJ
    obtain ⟨e, he, rfl⟩ := L.impsAt_call ht hI hJ
    have hpre := IHn k' hk' y (e.imp T.k) args d hy hyw
      (impAt_eq_some.2 ⟨fn, g', hf, hc, by simp [he]⟩)
    exact L.answered_of hk ht hI
      (fun m' P' imps' hmm hm' j fn hj hex vs h w hw hd => L.answers hk hok m' P' imps' hm'
        (by omega) j fn hj hex oracle vs h w hw hd) hyw hJ hpre
  -- so the state at step `n` is the closed run's state renumbered
  obtain ⟨hown, hq⟩ := G.orun n h0 hs
  rw [hent] at hq
  obtain ⟨m, u, hm, hst⟩ := orun_closed_below (G.answered_below hgI hs HV) n _ (Nat.le_refl n) hq
  obtain rfl : u = s.ren (renumbering t) := hst.resolve_right fun ⟨hh, _⟩ => by
    change s.world.halted = true at hh; rw [hw] at hh; cases hh
  -- the call is a call of the closed run, at the number of an earlier module's export
  obtain ⟨fn, g', hf, hc, hIg⟩ := impAt_eq_some.1 hi
  simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_some_iff] at hIg
  obtain ⟨e, he, rfl⟩ := hIg
  obtain ⟨n0, hq0⟩ := G.funs _ _ hown.1 hf
  have hcQ : (fn.renN (renumbering t) n0).code[(s.ren (renumbering t)).pc]? = some (.call (renumbering t g') args d) := by
    simp [Lin.Fn.renN, Lin.State.ren, hc, Lin.Instr.ren]
  have hE' := hE m _ _ _ _ _ hm hw hq0 hcQ
  obtain ⟨m', P', imps', j', fnE, hmm, hm', hj', hex', rfl, hπ'⟩ := L.imp t T imps ht g' e he
  rw [hπ'] at hE'
  have hkk : T.k = P'.k := (hk t T imps ht).trans (hk m' P' imps' hm').symm
  rw [hkk]
  exact hexps m' P' imps' hmm hm' j' fnE hj' hex' _ _ _ hw hE'

/-- An export of a module before the last of a link, called in a running world with words `vs`
from an entry whose closed call in `Q` ends, meets its precondition: the entry lies in its domain.

The proof is by induction over link order. By `callsMeet` every call of an import in the export's
open run lies in the callee's domain, so each is answered and the open run follows the closed run,
which ends, so the open run ends (`Glued.oends`). That run starts from the frame of the closed
call, which agrees on the locations live at entry with a frame holding the contract's argument
words, from which the open call ends as well (`oreturns_move`), so `Part.dom_of_ends` applies. -/
theorem expsMeet (L : Layout D Q.mem ms Q renumbering) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok D Q.mem) (oracle : Oracle) :
    ∀ m, m < ms.length → ExpsMeet D ms Q renumbering oracle m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
  intro hml m' P imps hmm hm j fn hj hex vs h w hw hE
  have ok := hok m' (P, imps) hm (by omega)
  have C := ok.compiled
  have hI := ok.len
  have G := L.glued hm hI
  have hlen : (imps.map (Export.imp P.k)).length ≤ P.base + j := by simp [hI]
  have hd := Part.callsDown C.run (I := imps.map (Export.imp P.k)) (by simp [hI]) Q.mem
  have hgl : P.base + j < (P.viewM Q.mem).funs.length := by
    have hfn : (P.viewM Q.mem).funs[P.base + j]? = P.passes.p[j]? := viewP_own P.out P.passes _
    exact (List.getElem?_eq_some_iff.1 (hfn.trans hj)).1
  -- the open run from the closed call's frame: its calls meet their preconditions and it ends
  have hC := L.callsMeet hk hok hm hI (IH m' hmm (by omega)) (Nat.le_add_right _ _) hE.callsEnd
  have HV : ∀ k' y fn' g' args d im,
      (osem Millipede.X64.costModel D (P.viewM Q.mem) (imps.map (Export.imp P.k))).run oracle
        (linEntry (P.base + j) (Frame.ofList vs) h w) k' = some y →
      y.world.halted = false → (P.viewM Q.mem).funs[y.fn]? = some fn' →
      fn'.code[y.pc]? = some (.call g' args d) → impsAt renumbering m' P imps (renumbering m' g') = some im →
      im.Answers Millipede.X64.costModel D Q oracle (renumbering m' g') (args.map (Operand.eval y.frame)) y.mem
        y.world := by
    intro k' y fn' g' args d im hy hyw hf hc hJ
    obtain ⟨e, he, rfl⟩ := L.impsAt_call hm hI hJ
    have hpre := hC k' y (e.imp P.k) args d hy hyw
      (impAt_eq_some.2 ⟨fn', g', hf, hc, by simp [he]⟩)
    exact L.answered_of hk hm hI
      (fun m'' P' imps' hmm' hm'' j fn hj hex vs h w hw hd => L.answers hk hok m'' P' imps' hm''
        (by omega) j fn hj hex oracle vs h w hw hd) hyw hJ hpre
  obtain ⟨n, s, hn, hfin⟩ := G.oends hd hlen hgl HV hE
  -- move to a frame holding the contract's argument words
  have har := C.ar j fn hj hex
  obtain ⟨f, hArgs⟩ := argsAt_exists P.k (argWords P.k (P.exp D Q.mem imps j fn).sig D vs)
    (by rw [argWords_length]; exact har.2)
  have hne : P.passes.p ≠ [] := by rintro hp; simp [hp] at hj
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI ok.shape
  have hag : ∀ x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0, Frame.ofList vs x = f x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    rw [hArgs i (by rw [argWords_length]; exact hi), argWords_getElem]
    have hr : (P.exp D Q.mem imps j fn).sig.reads i = true := by
      simpa [Part.exp, Part.sig, List.getD_eq_getElem?_getD] using hx
    simp [hr, Frame.ofList]
  obtain ⟨o, hR⟩ := oreturns_of_final hn hfin
  obtain ⟨⟨n', s', hn', -, -, -, hend⟩, hC'⟩ := oreturns_move hlv hIF hag hR hC
  exact Part.dom_of_ends hArgs hn'
    (hend.imp id fun ⟨fn₁, a, b, c, _⟩ => ⟨fn₁, a, b, c⟩) hC'

end Layout

end Millipede.Comp.X64
