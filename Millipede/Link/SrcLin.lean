module

public import Millipede.Link.OpenLin
public import Millipede.Compile.LinearizeLower
public import Millipede.Compile.LowerSim

@[expose] public section

/-!
# One call from Flat to Lin

The linearization's simulation relates a whole Flat program to its Lin program from their initial
states. A call of one exported function starts instead at the function's entry with an empty Lin
stack, which `LinReturns` runs until the function's `ret`. This module lifts a Flat run of the
function's body to that Lin call. The Flat body runs with one pending return, and the Lin call is
matched by the same call run on top of one extra activation, which returns to the self-jump that
ends `main`. Running Lin on top of an extra activation does what running it alone does, until the
call returns, so the Lin call returns with the Flat run's frame, memory, world and clock.

Theorem map:
- `rel_run`: from related states, `n` Flat steps whose accesses lie in the data region are matched
  by Lin steps to a related state, by `sim_step` step by step.
- `rel_entry`: a Flat state that runs a function's body with one pending return is related to the
  function's Lin entry on top of an activation at a self-jump, from `EntryCode`.
- `step_under_inv` and `run_strip`: Lin run on top of an extra activation is the run without it,
  until the run returns past it, which `jmpSelf_run` shows does not happen when the run ends inside
  the call.
- `call_linReturns`: a Flat run of the body that halts or returns gives `LinReturns` with its
  outcome, from `rel_entry`, `rel_run`, `MatchK.unjmp` and `run_strip`.
- `MSim.linReturns`: the same fed by `MSim`, the lowering's simulation of the body, whose run keeps
  its accesses in its span (`memIn_of_accIn`), so no hypothesis on accesses remains when the span is
  the data region.
- `entryCode_linearizeTab` and `jmpSelf_linearizeTab`: the hypotheses hold for a function of the
  table of a linearized program.
-/

namespace Millipede.Lin

open Flat (Stmt Kont Operand)
open Flat.Tab (hoistS)
open Millipede.Comp.X64 (LinReturns linEntry Outcome)

/-- State `s` with activation `a` added below its stack. This is data. -/
def State.under (s : State) (a : Act) : State := { s with stack := s.stack ++ [a] }

section Run

variable {costModel : CostModel} {D : UInt64} {P : Prog} {oracle : Oracle}

/-- A step on top of an extra activation `a` is the step without it, unless the state returns
past the bottom of its stack, in which case it resumes `a` with an empty stack. -/
theorem step_under_inv {s x : State} (a : Act) (h : step costModel D P oracle (s.under a) = some x) :
    (∃ s1, step costModel D P oracle s = some s1 ∧ x = s1.under a) ∨
      (x.fn = a.fn ∧ x.pc = a.pc ∧ x.stack = [] ∧ x.world = s.world ∧ s.world.halted = false) := by
  unfold step at h ⊢
  simp only [State.under] at h ⊢
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true, Option.some.injEq] at h ⊢
    exact Or.inl ⟨_, rfl, h.symm⟩
  · simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
    cases hf : P.funs[s.fn]? with
    | none => simp [hf] at h
    | some fn =>
      cases hi : fn.code[s.pc]? with
      | none => simp [hf, hi] at h
      | some i =>
        simp only [hf, hi] at h ⊢
        cases hm : i.memOk D P.mem s.frame with
        | false => simp [hm] at h
        | true =>
          simp only [hm, ite_true] at h ⊢
          cases i <;> simp only [exec, Option.some.injEq] at h ⊢
          case ret =>
            cases hs : s.stack with
            | nil =>
              simp only [hs, List.nil_append, Option.some.injEq] at h
              subst h; exact Or.inr ⟨rfl, rfl, rfl, rfl, trivial⟩
            | cons b st =>
              simp only [hs, List.cons_append, Option.some.injEq] at h
              subst h; exact Or.inl ⟨_, rfl, rfl⟩
          all_goals (subst h; exact Or.inl ⟨_, rfl, rfl⟩)

/-- A running state at a self-jump with an empty stack keeps its empty stack and its world. -/
theorem jmpSelf_run {f pc : Nat} (hJ : CodeAt P f pc [.jmp pc]) :
    ∀ (n : Nat) (x u : State), x.fn = f → x.pc = pc → x.stack = [] → x.world.halted = false →
      (sem costModel D P).run oracle x n = some u → u.stack = [] ∧ u.world = x.world
  | 0, x, u, _, _, hs, _, h => by cases h; exact ⟨hs, rfl⟩
  | n + 1, x, u, hf, hp, hs, hw, h => by
    obtain ⟨fn, hfn, hi⟩ := hJ.fetch1
    have h1 : step costModel D P oracle x = some { x with pc := pc } := by
      rw [step_fetch hw (by rw [hf]; exact hfn) (by rw [hp]; exact hi) rfl]; rfl
    rw [Sem.run_succ] at h
    simp only [h1, Option.bind_some] at h
    have hx : ({ x with pc := pc } : State) = x := by subst hp; rfl
    rw [hx] at h
    exact jmpSelf_run hJ n x u hf hp hs hw h

/-- A Lin run on top of an extra activation `a` at a self-jump, which ends with a nonempty stack
or a halted world, is the run without `a`. -/
theorem run_strip {a : Act} (hJ : CodeAt P a.fn a.pc [.jmp a.pc]) :
    ∀ (n : Nat) (s u : State), (sem costModel D P).run oracle (s.under a) n = some u →
      (u.stack ≠ [] ∨ u.world.halted = true) →
      ∃ s', (sem costModel D P).run oracle s n = some s' ∧ u = s'.under a
  | 0, s, u, h, _ => by cases h; exact ⟨s, rfl, rfl⟩
  | n + 1, s, u, h, hu => by
    rw [Sem.run_succ] at h
    cases hx : step costModel D P oracle (s.under a) with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.bind_some] at h
      rcases step_under_inv a hx with ⟨s1, h1, rfl⟩ | ⟨hf, hp, hs, hw, hh⟩
      · obtain ⟨s', h', rfl⟩ := run_strip hJ n s1 u h hu
        exact ⟨s', by rw [Sem.run_succ]; simp only [h1, Option.bind_some]; exact h', rfl⟩
      · -- the run returned past `a` and spins at the self-jump, which contradicts `hu`
        obtain ⟨hs', hw'⟩ := jmpSelf_run hJ n x u hf hp hs (by rw [hw]; exact hh) h
        rw [hw', hw] at hu; simp [hs', hh] at hu

end Run

/-- Flat steps from related states are matched by Lin steps to related states, when each of the
first `n` Flat states makes its memory access in the data region. -/
theorem rel_run (costModel : CostModel) (D : UInt64) (oracle : Oracle) (P : Prog) :
    ∀ (n : Nat) (s : Flat.State) (t : State), Rel P s t →
      (∀ m, m < n → MemIn D P.mem (Flat.nextN costModel D oracle m s)) →
      ∃ k t', Steps costModel D P oracle t k t' ∧ Rel P (Flat.nextN costModel D oracle n s) t'
  | 0, _, t, h, _ => ⟨0, t, rfl, h⟩
  | n + 1, s, t, h, hm => by
    obtain ⟨k1, t1, h1, hr, -⟩ := sim_step costModel D oracle P s t h (hm 0 (Nat.zero_lt_succ _))
    obtain ⟨k2, t2, h2, hr2⟩ := rel_run costModel D oracle P n _ t1 hr fun m hm' => hm (m + 1) (by omega)
    exact ⟨k1 + k2, t2, h1.trans h2, hr2⟩

/-- Function `g` of `P` is `fn`, whose code starts with the compiled Flat statement `body` and has
`ret` right after it. This is proof-only evidence. -/
structure EntryCode (P : Prog) (g : Nat) (fn : Fn) (body : Stmt) : Prop where
  /-- the function is `fn` -/
  fnAt : P.funs[g]? = some fn
  /-- the body is compiled at the start of the function -/
  bodyAt : Compiled P g 0 body
  /-- `ret` follows the body -/
  retAt : CodeAt P g (Stmt.len body) [.ret]

/-- The Flat state that runs `body` from frame `f`, memory `h` and world `w` at clock zero, with one
pending return of the operands `ops` into `saved` at `d`. This is data. -/
def callState (body : Stmt) (ops : List Operand) (d : Nat) (saved : Flat.Frame) (f : Flat.Frame)
    (h : Flat.Heap) (w : World) : Flat.State :=
  ⟨body, [.ret ops d saved], f, h, w, 0⟩

/-- The Flat state that runs a function's body with one pending return is related to the Lin
entry of the function on top of an activation that resumes at a self-jump with the pending
return's frame and destination. -/
theorem rel_entry {P : Prog} {g : Nat} {fn : Fn} {body : Stmt} (E : EntryCode P g fn body)
    {jf jpc : Nat} (hJ : CodeAt P jf jpc [.jmp jpc]) (d : Nat) (saved f : Flat.Frame) (h : Flat.Heap)
    (w : World) :
    Rel P (callState body fn.ret d saved f h w) ((linEntry g f h w).under ⟨jf, jpc, saved, d⟩) :=
  ⟨rfl, rfl, rfl, rfl, E.bodyAt, MatchK.ret E.fnAt rfl (by simp only [State.under, linEntry, callState, Nat.zero_add]; exact E.retAt) (MatchK.stop hJ)⟩

/-- A matched continuation with nothing pending has an empty Lin stack. -/
theorem MatchK.nil_stack {P : Prog} {f : Nat} {k : List Kont} {pc : Nat} {stk : List Act}
    (h : MatchK P f k pc stk) : k = [] → stk = [] := by
  induction h with
  | stop _ => intro _; rfl
  | jmp _ _ ih => exact ih
  | _ => intro h; cases h

/-- A Flat run of a function's body, with its accesses in the data region, that halts or returns
from the function gives the function's Lin call from the same frame, memory and world: the call
ends with the Flat run's memory, world and clock, and, when it returns, with the function's return
operands read in the Flat run's final frame. The proof relates the run to the Lin call on top of
an activation at a self-jump (`rel_entry`, `rel_run`), takes the jumps before the `ret`, and strips
the activation (`run_strip`). -/
theorem call_linReturns {costModel : CostModel} {D : UInt64} {P : Prog} {oracle : Oracle}
    {g : Nat} {fn : Fn} {body : Stmt} (E : EntryCode P g fn body)
    {jf jpc : Nat} (hJ : CodeAt P jf jpc [.jmp jpc]) (d : Nat) (saved f : Flat.Frame)
    (h : Flat.Heap) (w : World) (n : Nat)
    (hmem : ∀ m, m < n → MemIn D P.mem
      (Flat.nextN costModel D oracle m (callState body fn.ret d saved f h w)))
    (hend : (Flat.nextN costModel D oracle n (callState body fn.ret d saved f h w)).world.halted = true ∨
      ((Flat.nextN costModel D oracle n (callState body fn.ret d saved f h w)).cur = .skip ∧
       (Flat.nextN costModel D oracle n (callState body fn.ret d saved f h w)).kont =
         [.ret fn.ret d saved])) :
    let s' := Flat.nextN costModel D oracle n (callState body fn.ret d saved f h w)
    LinReturns costModel D P oracle g f h w ⟨fn.ret.map (·.eval s'.frame), s'.mem, s'.world⟩ s'.clock := by
  intro s'
  -- the Flat run is matched on top of the activation `a`
  let a : Act := ⟨jf, jpc, saved, d⟩
  obtain ⟨k, t', hk, hr⟩ := rel_run costModel D oracle P n _ _ (rel_entry E hJ d saved f h w) hmem
  by_cases hw : s'.world.halted = true
  · -- halted: the Lin run halts too, still above `a`
    obtain ⟨u, hu, rfl⟩ := run_strip (a := a) hJ k _ t' hk (Or.inr (by rw [hr.world]; exact hw))
    exact ⟨k, u, hu, hr.clock, hr.mem, hr.world, Or.inl (by rw [← hr.world] at hw; exact hw)⟩
  · -- returned: take the jumps to the `ret`, whose activation is `a`
    have hkont := hend.resolve_left hw
    have hm := hr.kont
    rw [hkont.2, hkont.1] at hm
    simp only [Stmt.len, Nat.add_zero] at hm
    have hw' : t'.world.halted = false := by rw [hr.world]; simpa using hw
    obtain ⟨j, pc', hj, fn', g', rpc, st, hfn', hret, hcode, hstk, hk'⟩ :=
      MatchK.unjmp hm t' rfl rfl rfl hw'
    have hst := MatchK.nil_stack hk' rfl
    subst hst
    obtain ⟨u, hu, hut⟩ := run_strip (a := a) hJ (k + j) _ { t' with pc := pc' } (hk.trans hj)
      (Or.inl (by rw [hstk]; simp))
    have hus : u.stack = [] := by
      have := congrArg State.stack hut
      simp only [State.under, hstk] at this
      simpa using (congrArg List.length this).symm
    have hfn : u.fn = t'.fn := (congrArg State.fn hut).symm
    have hpc : u.pc = pc' := (congrArg State.pc hut).symm
    have hfr : u.frame = t'.frame := (congrArg State.frame hut).symm
    refine ⟨k + j, u, hu, ?_, ?_, ?_, Or.inr ⟨fn', hus, by rw [hfn]; exact hfn', ?_, ?_⟩⟩
    · rw [← hr.clock]; exact (congrArg State.clock hut).symm
    · rw [← hr.mem]; exact (congrArg State.mem hut).symm
    · rw [← hr.world]; exact (congrArg State.world hut).symm
    · rw [hpc]; obtain ⟨_, hf2, hi⟩ := hcode.fetch1; rw [hfn'] at hf2; cases hf2; exact hi
    · show fn.ret.map (·.eval s'.frame) = fn'.ret.map (·.eval u.frame)
      rw [hret, hfr, hr.frame]

/-- The lowering's simulation `MSim` of a function's body, run with one pending return from the
function's entry, gives the function's Lin call when the simulation's span is the program's data
region: the call ends in the world of the simulated Core result, and when that world is running,
the call returns after the result's ticks with the function's return operands read in a final frame
that, with the final memory, meets the simulation's postcondition `Q`. -/
theorem MSim.linReturns {run : Flat.RunSetting} {P : Prog} {g : Nat} {fn : Fn} {body : Stmt}
    (E : EntryCode P g fn body) {jf jpc : Nat} (hJ : CodeAt P jf jpc [.jmp jpc])
    (d : Nat) (saved f : Flat.Frame) (h : Flat.Heap) (w : World)
    {α : Type} {Q : α → Flat.Frame → Flat.Heap → Prop} {prot : Nat → Prop} {r : Out α}
    {pf : Nat → Prop}
    (hspan : run.span.hi = run.span.lo + P.mem)
    (hsim : Flat.MSim run (callState body fn.ret d saved f h w) [.ret fn.ret d saved] Q prot r pf) :
    ∃ o clk, LinReturns run.costModel run.span.base P run.oracle g f h w o clk ∧ o.world = r.world ∧
      (r.world.halted = true ∨ clk = r.steps ∧ ∃ fr, Q r.val fr o.bytes ∧ o.rets = fn.ret.map (·.eval fr)) := by
  -- the simulation's run keeps its accesses in the span, which is the data region
  obtain ⟨s', ⟨n, hn, hacc⟩, hw, -, hend⟩ := hsim
  subst hn
  have hlo : run.span.lo = run.span.base.toNat := by
    have := run.span.hi_lt
    show run.span.lo = (UInt64.ofNat run.span.lo).toNat
    exact (UInt64.toNat_ofNat_of_lt' (by omega)).symm
  have hmem : ∀ m, m < n → MemIn run.span.base P.mem
      (Flat.nextN run.costModel run.span.base run.oracle m (callState body fn.ret d saved f h w)) :=
    fun m hm => memIn_of_accIn hlo (by rw [hspan, hlo]) (hacc m hm)
  refine ⟨_, _, call_linReturns E hJ d saved f h w n hmem ?_, hw, ?_⟩
  · rcases hend with hh | ⟨h1, h2, -⟩
    · exact Or.inl (by rw [hw]; exact hh)
    · exact Or.inr ⟨h1, h2⟩
  rcases hend with hh | ⟨-, -, hc, -, hq, -⟩
  · exact Or.inl hh
  · exact Or.inr ⟨by rw [hc]; simp [callState], _, hq, rfl⟩

/-- Function `g` of a table program `tp`, whose body is the hoisted form of a Flat statement `s`
against a prefix `fs` of the table that hoisting leaves unchanged, meets `EntryCode` in the
linearized program. -/
theorem entryCode_linearizeTab {tp : Flat.Tab.Prog} {M g : Nat} {e : Flat.Tab.Fn} {s : Stmt}
    {fs : List Flat.Tab.Fn} (he : tp.funs[g]? = some e) (hfs : fs <+: tp.funs)
    (hs : (hoistS s fs).2 = fs) (hb : e.body = (hoistS s fs).1) :
    EntryCode (linearizeTab tp M) g (linFn e) s := by
  have hg : (linearizeTab tp M).funs[g]? = some (linFn e) := by
    have hl : g < tp.funs.length := (List.getElem?_eq_some_iff.1 he).1
    simp only [linearizeTab]
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, he]; rfl
  -- the table agrees with its linearization
  have hag : Agrees tp.funs (linearizeTab tp M) := by
    intro i e' hi
    have hl : i < tp.funs.length := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨linFn e', ?_, rfl, rfl, rfl⟩
    simp only [linearizeTab]
    rw [List.getElem?_append_left (by simpa using hl), List.getElem?_map, hi]; rfl
  refine ⟨hg, ⟨fs, by rw [hs]; exact hag.mono hfs, linFn e, hg, [.ret], by
    simp [linFn, hb]⟩, linFn e, hg, [], ?_⟩
  simp only [linFn, List.append_nil, hb]
  rw [← len_hoistS s fs, ← linT_length _ 0]; exact List.drop_left' rfl

/-- The `main` of a linearized table program ends with a self-jump. -/
theorem jmpSelf_linearizeTab (tp : Flat.Tab.Prog) (M : Nat) :
    CodeAt (linearizeTab tp M) (linearizeTab tp M).main tp.main.len [.jmp tp.main.len] :=
  ⟨⟨"main", tp.frame, linT tp.main 0 ++ [.jmp tp.main.len], []⟩, by simp [linearizeTab], [], by
    simp only [List.append_nil]; rw [← linT_length _ 0]; exact List.drop_left' rfl⟩

end Millipede.Lin
