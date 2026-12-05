module

public import Millipede.Link.BuildISim.FlatLin
public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# The open call of a function from its body's open Flat run

A judgment of the lowering in the open run setting of a module's imports is an open Flat run of
the function's body, which makes each access in a live block and meets each import's
precondition while the live blocks stay apart. `OpenEndsAt` names such a run that ends with the
body finished. The open Lin call of the function keeps its blocks apart when a machine places
them (`OApartWhile`), and this guard of the Lin call gives the Flat run's guard up to its end, so
the run lifts to the Lin call with its outcome and its imports' preconditions met.

## Theorem map

- `ReachLG.onextN`: a judgment of the lowering in the open run setting is an open Flat run.
- `matchK_ret`: a matched continuation that ends with a pending return has a suspended activation
  and sits in a function with a `ret`, so not in the appended self-jump of `Lin.Prog.withSpin`.
- `sepAt_of_rel`: the open Lin guard at a related state gives the Flat guard.
- `OpenEndsAt.sepH`: the open Flat run keeps its blocks apart up to its end when the open Lin call
  does, by induction on the Flat steps with `Lin.orel_run` in `Lin.Prog.withSpin`,
  `Lin.run_strip` and `Lin.withSpin_strip`.
- `OpenEndsAt.oreturns`: the open Lin call ends with the Flat run's outcome and meets its imports'
  preconditions, by `OpenEndsAt.sepH`, `Lin.call_oreturns` and `Lin.call_callsMeet`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- A range of addresses that a live block covers is an access that the block state holds. -/
theorem holds_of_covers {bl : Blocks} {a : UInt64} {n : Nat} (h : bl.Covers a.toNat (a.toNat + n)) :
    bl.holds a n = true := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  exact List.any_eq_true.mpr ⟨blk, hm, by simp only [Lin.inDataN, decide_eq_true_eq]; omega⟩

/-- The buffers of an extern call that lie in live blocks are buffers that Lin allows. -/
theorem extMemOk_of_extAccIn {bl : Blocks} {f : Frame} :
    ∀ (as : List ExtArg), ExtAccIn bl f as → Lin.extMemOk bl f as = true
  | [], _ => rfl
  | .mem _ _ :: as, h | .outMem _ _ :: as, h | .wordOut _ :: as, h => by
    simp only [Lin.extMemOk, Bool.and_eq_true]
    exact ⟨holds_of_covers h.1, extMemOk_of_extAccIn as h.2⟩
  | .word _ :: as, h | .bytes _ :: as, h | .out _ :: as, h => extMemOk_of_extAccIn (f := f) as h

/-- An access that lies in a live block is an access that Lin allows. -/
theorem memIn_of_accIn {s : State} (h : AccIn s) : Lin.MemIn s := by
  obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := s
  cases cur with
  | load w x a off => exact holds_of_covers h
  | store w a off b => exact holds_of_covers h
  | ext _ _ _ args _ => exact extMemOk_of_extAccIn args h
  | _ => simp [Lin.MemIn]


/-- A judgment of the lowering in the open run setting of the imports `imps` is an open Flat run.
Each of its states before the end, if the blocks stayed apart up to it (`Flat.SepH`), accesses
memory in a live block and meets the precondition of the import it calls, and if the blocks stayed
apart up to the end, the end equals a state meeting `P` up to the clock, with a clock at most that
state's. -/
theorem ReachLG.onextN {costModel : CostModel} {oracle : Oracle}
    {imps : Flat.Callee → Option Imp} {s : Flat.State} {P : Flat.State → Prop}
    (h : Flat.ReachLG (openRun costModel oracle imps) s P) :
    ∃ n, (∀ m, m < n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s →
        Flat.AccIn (onextN costModel imps oracle m s) ∧
        ((onextN costModel imps oracle m s).world.halted = false →
          ∀ (im : Imp) (args : List Operand) (d : Nat),
            impCall imps (onextN costModel imps oracle m s) = some (im, args, d) →
            im.pre oracle (args.map (Operand.eval (onextN costModel imps oracle m s).frame))
              (onextN costModel imps oracle m s).mem (onextN costModel imps oracle m s).world)) ∧
      (Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s → ∃ s',
        Flat.eraseClock (onextN costModel imps oracle n s) = Flat.eraseClock s' ∧
        (onextN costModel imps oracle n s).clock ≤ s'.clock ∧ P s') := by
  obtain ⟨n, hm, he⟩ := h
  refine ⟨n, fun m hlt hsep => ?_, fun hsep => ?_⟩
  · -- the hooked run is the open run, and a hooked call is a call of an import
    obtain ⟨hacc, hpre⟩ := hm m hlt hsep
    rw [onextN_eq_stepHN]
    refine ⟨hacc, fun hw im args d hc => ?_⟩
    have hc' := hookAt_hooks oracle imps (Flat.stepHN costModel oracle (Imp.hooks oracle imps) m s)
    rw [hc] at hc'
    exact hpre hw _ _ _ hc'
  · rw [onextN_eq_stepHN]; exact he hsep

/-- The open Flat run from `s₀` of the imports `imps` reaches, after `n` steps, the end of a call
whose pending return writes the operands `ops` into frame `saved` at slot `d`, as long as the live
blocks stay apart (`Flat.SepH`). This is proof-only evidence. -/
structure OpenEndsAt (costModel : CostModel) (imps : Flat.Callee → Option Imp) (oracle : Oracle)
    (s₀ : Flat.State) (ops : List Operand) (d : Nat) (saved : Frame) (n : Nat) : Prop where
  /-- every state before the end makes its memory access, if any, inside a live block -/
  acc : ∀ m, m < n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s₀ →
    Flat.AccIn (onextN costModel imps oracle m s₀)
  /-- every call of an import before the end, in a running world, meets the import's precondition -/
  callsMeet : ∀ m (im : Imp) (args : List Operand) (d' : Nat), m < n →
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m s₀ →
    (onextN costModel imps oracle m s₀).world.halted = false →
    impCall imps (onextN costModel imps oracle m s₀) = some (im, args, d') →
    im.pre oracle (args.map (Operand.eval (onextN costModel imps oracle m s₀).frame))
      (onextN costModel imps oracle m s₀).mem (onextN costModel imps oracle m s₀).world
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s₀ →
    (onextN costModel imps oracle n s₀).world.halted = true ∨
      ((onextN costModel imps oracle n s₀).cur = .skip ∧
        (onextN costModel imps oracle n s₀).kont = [.ret ops d saved])

/-- Popping a block keeps the reachable blocks apart, because they are among those before. -/
theorem Blocks.Sep.pop {b : Blocks} (h : b.Sep) : b.pop.Sep := by
  unfold Blocks.pop
  split
  · exact h
  · rename_i c cs hs
    obtain ⟨hp, hw⟩ := h
    simp only [Blocks.reach, Blocks.live, hs] at hp hw
    refine ⟨?_, fun blk hb => hw blk ?_⟩
    · simp only [Blocks.reach, Blocks.live]
      exact (List.pairwise_cons.1 hp).2
    · simp only [Blocks.reach, Blocks.live, List.mem_cons, List.mem_append] at hb ⊢
      grind

/-- The continuation of a Flat state that runs a function's body ends with the pending return of
the call, or the return has been taken and the state has nothing left to run. -/
def RetTail (ops : List Operand) (d : Nat) (saved : Frame) (s : Flat.State) : Prop :=
  (∃ pre, s.kont = pre ++ [.ret ops d saved]) ∨ (s.kont = [] ∧ s.cur = .skip)

/-- One open Flat step keeps `RetTail`, and a step to an empty continuation either stutters or
takes the pending return, which pops the running block. -/
theorem RetTail.step {costModel : CostModel} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {ops : List Operand} {d : Nat} {saved : Frame} {s : Flat.State} (h : RetTail ops d saved s) :
    RetTail ops d saved (onext costModel imps oracle s) ∧
      ((onext costModel imps oracle s).kont = [] →
        onext costModel imps oracle s = s ∨
          ((onext costModel imps oracle s).cur = .skip ∧
            (onext costModel imps oracle s).blocks = s.blocks.pop)) := by
  unfold Comp.X64.onext
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true]; exact ⟨h, fun _ => by simp⟩
  simp only [hw, Bool.false_eq_true, ite_false]
  cases hc : impCall imps s with
  | some x =>
    -- a hooked call finishes its statement and keeps the continuation
    obtain ⟨im, args, d'⟩ := x
    have hcur : s.cur ≠ .skip := by intro h0; simp [impCall, h0] at hc
    rcases h with ⟨pre, hk⟩ | ⟨-, hk⟩
    · refine ⟨.inl ⟨pre, by simpa [Imp.flatExec] using hk⟩, fun he => ?_⟩
      simp [Imp.flatExec, hk] at he
    · exact absurd hk hcur
  | none =>
    -- a Flat step pushes or pops the head of the continuation
    simp only
    obtain ⟨cur, kont, f, m, w, c, b⟩ := s
    rcases h with ⟨pre, hk⟩ | ⟨hk, hc'⟩ <;> simp only at hk <;> subst hk
    · cases cur <;> rcases pre with _ | ⟨hd, tl⟩ <;> (try cases hd) <;> simp [Flat.exec1, RetTail] <;>
        first | grind | (split <;> simp_all <;> exact ⟨_ :: tl, rfl⟩)
    · simp only at hc'; subst hc'; simp [Flat.exec1, RetTail]

/-- A matched continuation that ends with a pending return has a suspended Lin activation, and its
function has a `ret`. -/
theorem matchK_ret {P : Lin.Prog} {f : Nat} {k : List Kont} {pc : Nat} {stk : List Lin.Act}
    (h : Lin.MatchK P f k pc stk) :
    ∀ {pre : List Kont} {ops : List Operand} {d : Nat} {saved : Frame},
      k = pre ++ [.ret ops d saved] → stk ≠ [] ∧ ∃ pc', Lin.CodeAt P f pc' [.ret] := by
  induction h with
  | stop _ => intro pre _ _ _ hk; cases pre <;> simp at hk
  | seq _ _ ih | loop _ _ _ ih =>
    intro pre _ _ _ hk
    cases pre with
    | nil => simp at hk
    | cons x xs => simp only [List.cons_append, List.cons.injEq] at hk; exact ih hk.2
  | ret _ _ hc => intro _ _ _ _ _; exact ⟨by simp, _, hc⟩
  | jmp _ _ ih => exact ih

/-- The appended self-jump of `Lin.Prog.withSpin` has no `ret`. -/
theorem withSpin_ne_of_ret {P : Lin.Prog} {f pc : Nat} (h : Lin.CodeAt P.withSpin f pc [.ret]) :
    f ≠ P.funs.length := fun he => by
  obtain ⟨fn, hf, post, hp⟩ := h
  rw [he, Lin.withSpin_spin] at hf; cases hf
  rcases pc with _ | pc <;> simp [Lin.spinFn] at hp

/-- The guard `OSepAt` of a state outside the appended self-jump is the same in both programs. -/
theorem osepAt_withSpin {P : Lin.Prog} {I : ImpMap} {s : Lin.State} (hf : s.fn ≠ P.funs.length)
    (h : OSepAt P I s) : OSepAt P.withSpin I s := by
  simpa only [OSepAt, impAt, Lin.withSpin_get hf] using h

/-- A Flat state related to a Lin state that meets the open guard `OSepAt` meets the Flat run's
guard, when every import's stack holds the data block of its function in the program. The blocks
are the same on both sides, and a hooked call is a call of an import at the related Lin state, whose
pushed block is the callee function's data. -/
theorem sepAt_of_rel {P : Lin.Prog} {I : ImpMap} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    (hM : Lin.ImpsMatch P imps I)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    {s : Flat.State} {t : Lin.State} (hR : Lin.Rel P s t) (hS : OSepAt P I t) :
    Flat.SepAt (Imp.hooks oracle imps) s := by
  refine ⟨hR.blocks ▸ hS.1, ?_⟩
  have hc := hR.cur
  unfold Flat.HookSep
  split
  · rename_i name fr body ret args d data hcur
    intro hw hsome
    obtain ⟨im, him⟩ : ∃ im, imps ⟨name, fr, body, ret⟩ = some im := by
      simpa [Imp.hooks, Option.isSome_iff_exists] using hsome
    rw [hcur] at hc
    obtain ⟨g, gf, hcall, hgf, -, -, -, hdat⟩ := hc.call
    have hI : I g = some im := by rw [hM.same _ _ _ _ _ _ _ _ _ _ hc hcall, him]
    obtain ⟨fn', hf', hi'⟩ := hcall.fetch1
    rw [← hR.blocks]
    exact hS.2 (by rw [hR.world]; exact hw) im args d (impAt_eq_some.2 ⟨fn', g, hf', hi', hI⟩) data
      (hdat ▸ hdata g im gf hI hgf)
  · trivial

/-- `Flat.SepH` of the open run setting is the guard at each of the first open Flat states. -/
theorem sepH_open {costModel : CostModel} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {n : Nat} {s : Flat.State} :
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n s ↔
      ∀ k, k ≤ n → Flat.SepAt (Imp.hooks oracle imps) (onextN costModel imps oracle k s) := by
  simp only [Flat.SepH, onextN_eq_stepHN]; rfl

/-- The open Flat run of a function's body keeps the live blocks apart up to its end, when the open
Lin call of the function does: if the open Lin call from the same frame, memory, world and blocks
meets the guard `OSepAt` at every state while its calls of imports meet their preconditions
(`OApartWhile`), and every import's stack holds its function's data block, then the Flat run of an
`OpenEndsAt` meets `Flat.SepH` up to its end.
The proof is by induction on the Flat steps. Up to step `m` the run is guarded, so its accesses lie
in live blocks and the Lin run follows it (`Lin.orel_run`) to a state related to step `m + 1`.
While the body's pending return is still in the continuation, that state is a state of the Lin call
under the extra activation (`run_strip`), every call of an import before it is one the Flat run makes
under its guard, so it meets the import's precondition, and `OApartWhile` gives the guard there,
which `sepAt_of_rel` carries to the Flat state. Once the return is taken, the state only pops a
block or stutters (`RetTail.step`). -/
theorem OpenEndsAt.sepH {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {imps : Flat.Callee → Option Imp} {oracle : Oracle} {g : Nat} {fn : Lin.Fn} {body : Stmt}
    (hM : Lin.ImpsMatch P imps I) (E : Lin.EntryCode P g fn body) {d : Nat} {saved f : Frame}
    {h : Heap} {w : World} {b : Blocks} {n : Nat}
    (R : OpenEndsAt costModel imps oracle (Lin.callState body fn.ret d saved f h w b) fn.ret d saved n)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    (hA : OApartWhile costModel P I oracle (linEntry g f h w b)) :
    Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n
      (Lin.callState body fn.ret d saved f h w b) := by
  let s₀ := Lin.callState body fn.ret d saved f h w b
  let a : Lin.Act := ⟨P.funs.length, 0, saved, d⟩
  have hg : g ≠ P.funs.length := Nat.ne_of_lt (List.getElem?_eq_some_iff.1 E.fnAt).1
  -- the lift runs in `P.withSpin`, whose appended function has no data
  have hdata' : ∀ g im gf, I g = some im → P.withSpin.funs[g]? = some gf → gf.data ≤ im.stack := by
    intro g im gf hI hgf
    by_cases hgl : g = P.funs.length
    · rw [hgl, Lin.withSpin_spin] at hgf; cases hgf; exact Nat.zero_le _
    · rw [Lin.withSpin_get hgl] at hgf; exact hdata g im gf hI hgf
  have hrel := Lin.rel_entry E.spin Lin.spin_codeAt d saved f h w b
  -- every state of the Flat run keeps the pending return or has taken it
  have htail : ∀ i, RetTail fn.ret d saved (onextN costModel imps oracle i s₀) := by
    intro i
    induction i with
    | zero => exact .inl ⟨[], rfl⟩
    | succ i ih => rw [Lin.onextN_succ']; exact ih.step.1
  -- the guard holds at every state up to the end, by induction on the steps
  rw [sepH_open]
  suffices key : ∀ m, m ≤ n → ∀ k, k ≤ m →
      Flat.SepAt (Imp.hooks oracle imps) (onextN costModel imps oracle k s₀) from key n (Nat.le_refl n)
  intro m
  induction m with
  | zero =>
    intro _ k hk
    obtain rfl : k = 0 := by omega
    have hG : OSepAt P I (linEntry g f h w b) :=
      hA 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
    exact sepAt_of_rel hM.spin hdata' hrel (osepAt_withSpin hg hG)
  | succ m ih =>
    intro hm k hk
    have hS := ih (by omega)
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact hS k (by omega)
    obtain rfl : k = m + 1 := by omega
    -- the guard up to step `m` puts the accesses in live blocks, so the Lin call follows the run
    have hsep : ∀ i, i ≤ m → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) i s₀ :=
      fun i hi => sepH_open.2 fun j hj => hS j (by omega)
    have hmem : ∀ i, i < m + 1 → Lin.MemIn (onextN costModel imps oracle i s₀) :=
      fun i hi => memIn_of_accIn (R.acc i (by omega) (hsep i (by omega)))
    obtain ⟨k, u, hu, hR, hcalls⟩ := Lin.orel_run (costModel := costModel) (oracle := oracle) hM.spin
      (m + 1) s₀ _ hrel hmem
    rcases htail (m + 1) with ⟨pre, hk⟩ | ⟨hk, -⟩
    · -- the pending return is still there: the Lin state is one of the call under `a`, outside the
      -- appended function, whose earlier calls of imports are the Flat run's, made under its guard
      obtain ⟨hne, pc', hret⟩ := matchK_ret hR.kont hk
      obtain ⟨v, hv, rfl⟩ := Lin.run_strip (a := a) Lin.spin_codeAt k _ u hu (.inl hne)
      have hvf : v.fn ≠ P.funs.length := withSpin_ne_of_ret hret
      have hG : OSepAt P I v := hA k v (Lin.withSpin_strip k _ v hv (.inl hg) (.inl hvf))
        fun i x im args d' hi hx hxw hix => by
          obtain ⟨j, hj, hc, hRj⟩ := hcalls i (x.under a) (im, args, d') hi
            (Lin.orun_under a i _ x (Lin.withSpin_run i _ x hx)) hxw (Lin.withSpin_impAt hix)
          have hpre := R.callsMeet j im args d' (by omega) (hsep j (by omega))
            (by rw [← hRj.world]; exact hxw) hc
          rw [← hRj.frame, ← hRj.mem, ← hRj.world] at hpre
          exact hpre
      exact sepAt_of_rel hM.spin hdata' hR (osepAt_withSpin hvf hG)
    · -- the return is taken: the state stutters or pops a block
      have hstep := (htail m).step (costModel := costModel) (imps := imps) (oracle := oracle)
      rw [← Lin.onextN_succ'] at hstep
      rcases hstep.2 hk with he | ⟨hc, hb⟩
      · rw [he]; exact hS m (Nat.le_refl m)
      · refine ⟨hb ▸ Blocks.Sep.pop (hS m (Nat.le_refl m)).1, ?_⟩
        unfold Flat.HookSep; rw [hc]; trivial

/-- The open Lin call of a function whose body's open Flat run ends (`OpenEndsAt`) ends with the
Flat run's outcome and clock, and every call of an import that it makes meets the import's
precondition, when the call keeps its blocks apart as `OApartWhile` says and every import's stack
holds its function's data block. `OpenEndsAt.sepH` gives the Flat run's guard up to its end, which
removes the guard from `OpenEndsAt`, and `Lin.call_oreturns` and `Lin.call_callsMeet` lift the run. -/
theorem OpenEndsAt.oreturns {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {imps : Flat.Callee → Option Imp} {oracle : Oracle} {g : Nat} {fn : Lin.Fn} {body : Stmt}
    (hM : Lin.ImpsMatch P imps I) (E : Lin.EntryCode P g fn body) {d : Nat} {saved f : Frame}
    {h : Heap} {w : World} {b : Blocks} {n : Nat}
    (R : OpenEndsAt costModel imps oracle (Lin.callState body fn.ret d saved f h w b) fn.ret d saved n)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    (hA : OApartWhile costModel P I oracle (linEntry g f h w b)) :
    let s' := onextN costModel imps oracle n (Lin.callState body fn.ret d saved f h w b)
    OReturns costModel P I oracle g f h w b ⟨fn.ret.map (·.eval s'.frame), s'.mem, s'.world⟩ s'.clock ∧
      CallsMeet costModel P I oracle (linEntry g f h w b) ∧
      Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) n
        (Lin.callState body fn.ret d saved f h w b) := by
  have hS0 := R.sepH hM E hdata hA
  have hS := sepH_open.1 hS0
  have hsep : ∀ i, i ≤ n → Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) i
      (Lin.callState body fn.ret d saved f h w b) := fun i hi => sepH_open.2 fun j hj => hS j (by omega)
  have hmem := fun i (hi : i < n) => memIn_of_accIn (R.acc i hi (hsep i (by omega)))
  have hend := R.ends (hsep n (Nat.le_refl n))
  exact ⟨Lin.call_oreturns hM E d saved f h w b n hmem hend,
    Lin.call_callsMeet hM E d saved f h w b n hmem hend
      fun i im args d' hi hw hc => R.callsMeet i im args d' hi (hsep i (by omega)) hw hc, hS0⟩

end Millipede.Comp.X64

