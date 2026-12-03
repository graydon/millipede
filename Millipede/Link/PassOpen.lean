module

public import Millipede.Link.OpenForever
public import Millipede.RegAlloc.IdOps
public import Millipede.RegAlloc.Branch
public import Millipede.RegAlloc.EntryCopy

@[expose] public section

/-!
# The passes after linearization keep one open call

The identity-operations pass, the branch pass, the entry copies and register allocation rewrite a
module's functions before selection. Each is an open refinement (`OSim`), so one open call of a
function of the rewritten program does what the call of the original does. The first three keep
every call of an import and are refinements under any imports. Allocation moves the argument words
of each call to the locations of the callee's entry map, so it refines the program under imports
`I` by the allocated one under imports `I'` that read their arguments at those locations
(`Alloc.ImpsMoved`). The relation of each pass is the one its whole-program refinement uses, and
its steps are the same step lemmas.

Theorem map:
- `OSim.id`: a program refines itself with equal states.
- `impAt_idOps` shows that the identity-operations pass keeps every call, so `OSim.idOps`, whose
  relation is equality, follows from `step_idOps`.
- `Branch.osim` is the branch checker's relation with its count of skipped source steps hidden.
  Its steps are `step_sync` and `Hops.step`. A call of an import is the same call in a state with
  no stale slot (`Branch.call_rw`, `Branch.agree_eq`), and a return is the same return
  (`Branch.same_rw`). `Branch.osim_entry` relates the entries of a function.
- `EntryCopy.osim` is the entry-copy pass's relation, under which the target runs the source's
  instruction at a position moved by the copies at its function's entry. Its steps are the pass's
  `step_sim`, whose inner states are at copies and so call no import (`EntryCopy.impAt_rel`,
  `impAt_none_of_noCall`). The target enters a function by running its copies, so
  `EntryCopy.osim_entry` gives that quiet run, from a frame that is zero in each slot in which every
  call of the function passes zero, to a state related to the source's entry; `OSim.oreturns_pre` and
  `OSim.callsMeet_pre` start from it.
- `Alloc.osim` is the allocation checker's relation, or both states halted. Its steps are the
  checker's `step_sim`, and a call of an import is the moved import's call, whose arguments agree
  under the callee's entry map and whose results land where the next position's map expects them
  (`Alloc.call_target`, `Alloc.call_source`). `Alloc.osim_entry` relates the entries of a function
  whose frames agree under its entry map.
-/

namespace Millipede.Comp.X64

open Lin (State Instr)
open Flat (Operand Frame Heap)

variable {costModel : CostModel}

/-- Every program is an open refinement of itself, whose relation is equality. -/
def OSim.id (P : Lin.Prog) (I : ImpMap) : OSim costModel P P I I where
  R := Eq
  world h := h ▸ rfl
  mem h := h ▸ rfl
  calls h := h ▸ rfl
  step {oracle s t s'} h hw hi hs := by
    subst h
    exact ⟨s', 1, Sem.run_one (by show ostep _ _ _ _ _ = _; rw [ostep_of_quiet fun _ => hi]; exact hs),
      fun m hm u hu _ => by obtain rfl : m = 0 := by omega
                            cases hu; exact hi, rfl, by omega⟩
  call {oracle s t im args d} h _ hi := by subst h; exact ⟨im, args, d, hi, fun _ => rfl, by omega, fun h => h⟩
  ret {s t fn} h _ hst hf hi := by subst h; exact ⟨fn, hst, hf, hi, rfl⟩

/-! ## Identity operations -/

/-- The identity-operations pass keeps every call and makes no other instruction a call, so the
same import is called at the same state. -/
theorem impAt_idOps (P : Lin.Prog) (I : ImpMap) (s : State) :
    impAt (RegAlloc.idOps P) I s = impAt P I s := by
  unfold impAt
  simp only [RegAlloc.idOps, List.getElem?_map]
  cases P.funs[s.fn]? with
  | none => rfl
  | some fn =>
    simp only [Option.map_some, RegAlloc.idOpsFn, List.getElem?_map]
    cases fn.code[s.pc]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some]
      cases i with
      | bin op x a b =>
        cases b with
        | imm w => by_cases h : op.rightId w <;> simp [RegAlloc.idOp, h]
        | slot => rfl
      | _ => rfl

/-- The identity-operations pass is an open refinement whose relation is equality: the rewritten
program steps as the original from every state (`step_idOps`) and calls the same imports. -/
def OSim.idOps (P : Lin.Prog) (I : ImpMap) : OSim costModel P (RegAlloc.idOps P) I I where
  R := Eq
  world h := h ▸ rfl
  mem h := h ▸ rfl
  calls h := h ▸ rfl
  step {oracle s t s'} h hw hi hs := by
    subst h
    have hi' : impAt (RegAlloc.idOps P) I s = none := by rw [impAt_idOps]; exact hi
    refine ⟨s', 1, Sem.run_one ?_, fun m hm u hu _ => ?_, rfl, by omega⟩
    · show ostep _ _ _ _ _ = _
      rw [ostep_of_quiet fun _ => hi', RegAlloc.step_idOps]; exact hs
    · obtain rfl : m = 0 := by omega
      cases hu; exact hi'
  call {oracle s t im args d} h _ hi := by
    subst h; exact ⟨im, args, d, by rw [impAt_idOps]; exact hi, fun _ => rfl, by omega, fun h => h⟩
  ret {s t fn} h _ hst hf hi := by
    subst h
    exact ⟨RegAlloc.idOpsFn fn, hst, by simp [RegAlloc.idOps, hf],
      by simp [RegAlloc.idOpsFn, hi, RegAlloc.idOp], rfl⟩

/-! ## The branch pass -/

/-- The identity refinement matches every step by one step. -/
def OSim.Progress.id (P : Lin.Prog) (I : ImpMap) : (OSim.id (costModel := costModel) P I).Progress :=
  .ofPos _ fun h _ hi hs => by
    subst h; obtain ⟨hr, hq⟩ := orun_one hi hs; exact ⟨_, 1, hr, hq, rfl, Nat.one_pos⟩

/-- The identity operations match every step by one step. -/
def OSim.Progress.idOps (P : Lin.Prog) (I : ImpMap) :
    (OSim.idOps (costModel := costModel) P I).Progress :=
  .ofPos _ fun h _ hi hs => by
    subst h
    obtain ⟨hr, hq⟩ := orun_one (P := RegAlloc.idOps P) (by rw [impAt_idOps]; exact hi)
      (by rw [RegAlloc.step_idOps]; exact hs)
    exact ⟨_, 1, hr, hq, rfl, Nat.one_pos⟩

namespace Branch

open RegAlloc RegAlloc.Branch

variable {P P' : Lin.Prog} {FS : Array (Array (List Fact))}

/-- A call of the rewritten code is the same call of the original. -/
theorem call_rw {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) {pc g : Nat}
    {args : List Operand} {d : Nat} (hc : fn'.code[pc]? = some (.call g args d)) :
    fn.code[pc]? = some (.call g args d) := by
  obtain ⟨-, -, -, hl, hk⟩ := fnOk_spec h
  have hlt : pc < fn.code.length := by rw [← hl]; exact (List.getElem?_eq_some_iff.1 hc).1
  obtain ⟨ins', h1, h2, -⟩ := hk pc _ (List.getElem?_eq_getElem hlt)
  rw [hc] at h1; cases h1
  rw [List.getElem?_eq_getElem hlt]
  cases hi : fn.code[pc] <;> rw [hi] at h2 <;> simp_all [instrRw]

/-- An instruction of the original that is a call or a return is the same instruction of the
rewritten code, which reads no stale slot. -/
theorem same_rw {i : Nat} {fn fn' : Lin.Fn} (h : fnOk FS i fn fn' = true) {pc : Nat} {ins : Instr}
    (hc : fn.code[pc]? = some ins) (hk : ins = .ret ∨ ∃ g args d, ins = .call g args d) :
    fn'.code[pc]? = some ins ∧ clean (factsOf FS i pc) fn'.ret ins = true ∧
      succOkN FS i pc ins = true := by
  obtain ⟨ins', h1, h2, h3, h4⟩ := (fnOk_spec h).2.2.2.2 pc ins hc
  have e : ins' = ins := by
    rcases hk with rfl | ⟨g, args, d, rfl⟩ <;> cases ins' <;> simp_all [instrRw]
  subst e; exact ⟨h1, h3, h4⟩

/-- The relation of the branch checker's refinement with its count of skipped source steps
hidden: the source runs ahead by jumps it skips to a state at which the facts hold, and the
target agrees with that state off the slots stale there. -/
def Rel (P : Lin.Prog) (FS : Array (Array (List Fact))) (s t : State) : Prop :=
  ∃ n u, Hops P n s u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t

/-- A state at a call or a return skips no step. -/
theorem hops_zero {n : Nat} {s u : State} {fn : Lin.Fn} {ins : Instr} (hH : Hops P n s u)
    (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some ins)
    (hk : ins = .ret ∨ ∃ g args d, ins = .call g args d) : u = s := by
  cases hH with
  | refl => rfl
  | hop _ hf' hi' hj _ =>
    rw [hf] at hf'; cases hf'; rw [hi] at hi'; cases hi'
    rcases hk with rfl | ⟨g, args, d, rfl⟩ <;> simp [silent] at hj

/-- The target agrees everywhere with a state whose facts name no stale slot, so they differ in
the clock at most. -/
theorem agree_eq {F : List Fact} {u t : State} (hA : Agree (StaleIn F) u t) (hn : anyStale F = false) :
    t = { u with clock := t.clock } := by
  have hfr := hA.frame_eq hn
  cases t; cases u
  simp only at hA hfr ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hA
  subst h1 h2 h3 h4 h5 h6 hfr; rfl

/-- A step of the source that calls no import, from states related with `n` skipped source steps,
is matched by a quiet run of the target that takes a step, or by none with fewer skipped steps. -/
theorem step_idx (hc : Checked P P' FS) (I : ImpMap) {oracle : Oracle} {n : Nat} {s t s' : State}
    (hR : ∃ u, Hops P n s u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t)
    (hi : impAt P I s = none) (hs : Lin.step costModel P oracle s = some s') :
    ∃ t' k m, (osem costModel P' I).run oracle t k = some t' ∧ Quiet costModel P' I oracle t k ∧
      (∃ u, Hops P m s' u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t') ∧
      t'.clock + s.clock ≤ t.clock + s'.clock ∧ (0 < k ∨ m < n) := by
  obtain ⟨u, hH, hI, hA⟩ := hR
  cases n with
  | succ n =>
    -- the source skips a jump, which the target does not take
    exact ⟨t, 0, n, rfl, Quiet.zero _, ⟨_, hH.step hs, hI,
      ⟨hA.fn, hA.pc, hA.stack, hA.mem, hA.world, hA.blocks, hA.frame⟩⟩,
      by have := (Lin.step_mono costModel P oracle s s' hs).2; omega, .inr (by omega)⟩
  | zero =>
    cases hH
    obtain ⟨m, w, t', ht, hm, hI', hA', hclk⟩ := step_sync hc hI hA hs
    -- the target's instruction is no call of an import, because the source's is none
    have hq : impAt P' I t = none := by
      unfold impAt at hi ⊢
      rw [hA.fn]
      cases hf' : P'.funs[s.fn]? with
      | none => rfl
      | some fn' =>
        simp only
        rw [hA.pc]
        cases hc' : fn'.code[s.pc]? with
        | none => rfl
        | some ins' =>
          cases ins' with
          | call g args d =>
            obtain ⟨fn, hf, hok⟩ : ∃ fn, P.funs[s.fn]? = some fn ∧ fnOk FS s.fn fn fn' = true := by
              cases hf : P.funs[s.fn]? with
              | none =>
                have : P'.funs[s.fn]? = none := by
                  rw [List.getElem?_eq_none_iff] at hf ⊢; rw [hc.len]; exact hf
                rw [this] at hf'; cases hf'
              | some fn =>
                obtain ⟨fn'', h'', hok⟩ := hc.fn _ _ hf
                rw [hf'] at h''; cases h''; exact ⟨fn, rfl, hok⟩
            rw [hf] at hi; simp only [call_rw hok hc'] at hi; exact hi
          | _ => rfl
    exact ⟨t', 1, m, Sem.run_one (by
        show ostep _ _ _ _ _ = _; rw [ostep_of_quiet fun _ => hq]; exact ht),
      fun m hm x hx _ => by obtain rfl : m = 0 := by omega
                            cases hx; exact hq,
      ⟨w, hm, hI', hA'⟩, by omega, .inl (by omega)⟩

/-- The branch pass, when its checker accepts it, is an open refinement under any imports. -/
def osim (hc : Checked P P' FS) (I : ImpMap) : OSim costModel P P' I I where
  R := Rel P FS
  world := fun ⟨_, _, hH, _, hA⟩ => by have e := congrArg State.world hH.same; exact hA.world.trans e
  mem := fun ⟨_, _, hH, _, hA⟩ => by have e := congrArg State.mem hH.same; exact hA.mem.trans e
  calls := fun ⟨_, _, hH, _, hA⟩ => by
    have e := congrArg (·.blocks.calls) hH.same; rw [hA.blocks]; exact e
  step {oracle s t s'} hR hw hi hs := by
    obtain ⟨n, hR⟩ := hR
    obtain ⟨t', k, m, hr, hq, hR', hc', -⟩ := step_idx hc I hR hi hs
    exact ⟨t', k, hr, hq, ⟨m, hR'⟩, hc'⟩
  call {oracle s t im args d} hR hw hi := by
    obtain ⟨n, u, hH, hI, hA⟩ := hR
    obtain ⟨g, fn, hf, hc'⟩ : ∃ g fn, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.call g args d) := by
      unfold impAt at hi
      split at hi
      · cases hi
      · rename_i fn hf
        split at hi
        · rename_i g a d' hc'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi
          obtain ⟨_, -, -, rfl, rfl⟩ := hi
          exact ⟨_, fn, hf, hc'⟩
        · cases hi
    have hu := hops_zero hH hf hc' (.inr ⟨_, _, _, rfl⟩); subst u
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
    obtain ⟨hc'', hcl, hsucc⟩ := same_rw hok hc' (.inr ⟨_, _, _, rfl⟩)
    have hn : anyStale (factsOf FS s.fn s.pc) = false := by simpa [clean] using hcl
    have ht := agree_eq hA hn
    -- the target is the source up to its clock, so it calls the same import
    have hit : impAt P' I t = some (im, args, d) := by
      rw [ht]; unfold impAt at hi ⊢; rw [hf] at hi; rw [hf']; simpa [hc', hc''] using hi
    have hsame := Imp.exec_same (oracle := oracle) (im := im) (args := args) (d := d) (d' := d)
      (s := s) (t := t) (by rw [ht]) (by rw [ht]) (by rw [ht])
    refine ⟨im, args, d, hit, fun _ => ⟨0, _, .refl _, ⟨fun fn₁ hf₁ => ?_, hI.2⟩, ?_⟩, hsame.1, hsame.2⟩
    · -- the facts after a call are none
      have hF := hI.1 fn hf
      replace hsucc : succOk FS s.fn s.pc (.call g args d) = true := by
        simp only [succOkN, Bool.or_eq_true] at hsucc
        exact hsucc.resolve_left fun h => by simpa [Fact.holds] using hF _ (List.contains_iff_mem.1 h)
      have he : factsOf FS s.fn (s.pc + 1) = [] := by simpa [succOk] using hsucc
      simp only [Imp.exec]; rw [he]; exact holds_nil _
    · rw [ht]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  ret {s t fn} hR hw hst hf hi := by
    obtain ⟨n, u, hH, hI, hA⟩ := hR
    have hu := hops_zero hH hf hi (.inl rfl); subst u
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
    obtain ⟨hc'', hcl, -⟩ := same_rw hok hi (.inl rfl)
    refine ⟨fn', hA.stack.trans hst, hA.fn ▸ hf', hA.pc ▸ hc'', ?_⟩
    rw [(fnOk_spec hok).2.1] at hcl ⊢
    simp only [clean, List.all_eq_true, Bool.not_eq_true'] at hcl
    exact List.map_congr_left fun o ho => hA.eval (hcl o ho)

/-- The entries of a function in the two programs are related: the facts at a function's entry
are none, and no activation is suspended. -/
theorem osim_entry (hc : Checked P P' FS) (g : Nat) (f : Frame) (h : Heap) (w : World) (b : Blocks) :
    Rel P FS (linEntry g f h w b) (linEntry g f h w b) :=
  ⟨0, _, .refl _, ⟨fun fn hf => by
      obtain ⟨_, -, hok⟩ := hc.fn _ _ hf
      rw [show (linEntry g f h w b).pc = 0 from rfl, (fnOk_spec hok).2.2.1]; exact holds_nil _,
    fun _ h => by cases h⟩, Agree.refl _ _⟩

/-- The branch pass's progress index is its count of skipped source steps. -/
def progress (hc : Checked P P' FS) (I : ImpMap) : (osim (costModel := costModel) hc I).Progress where
  idx n s t := ∃ u, Hops P n s u ∧ Inv P FS u ∧ Agree (StaleIn (factsOf FS u.fn u.pc)) u t
  of_R h := h
  to_R h := ⟨_, h⟩
  step hR _ hi hs := by
    obtain ⟨t', k, m, hr, hq, hR', -, hk⟩ := step_idx hc I hR hi hs
    exact ⟨t', k, m, hr, hq, hR', hk⟩

end Branch

namespace EntryCopy

open RegAlloc.EntryCopy

variable {cp : Nat → List Nat} {zs : List (List Nat)} {P : Lin.Prog}

/-- A state at an instruction that is not a call calls no import. -/
theorem impAt_none_of_noCall {Q : Lin.Prog} {I : ImpMap} {u : State} (h : NoCall Q u) :
    impAt Q I u = none := by
  unfold impAt
  cases hf : Q.funs[u.fn]? with
  | none => rfl
  | some fn =>
    simp only
    cases hc : fn.code[u.pc]? with
    | none => rfl
    | some ins => cases ins <;> first | exact absurd hc (h fn _ _ _ hf) | rfl

/-- Related states call the same import, if any, with the same operands. -/
theorem impAt_rel {I : ImpMap} {s t : State} (hR : Rel cp zs P s t) :
    impAt (insert cp zs P) I t = impAt P I s := by
  unfold impAt
  rw [funs_insert, hR.fn]
  cases hf : P.funs[s.fn]? with
  | none => rfl
  | some fn =>
    simp only [Option.map_some]
    rw [hR.pc, off_of hf, code_shift]
    cases fn.code[s.pc]? with
    | none => rfl
    | some ins => cases ins <;> rfl

/-- A step of the source that calls no import is matched by a quiet run of at least one step of
the program with the entry copies: the source's instruction, then the copies after it. -/
theorem step_pos {I : ImpMap} {oracle : Oracle} {s t s' : State} (hR : Rel cp zs P s t)
    (hi : impAt P I s = none) (hs : Lin.step costModel P oracle s = some s') :
    ∃ t' n, (osem costModel (insert cp zs P) I).run oracle t n = some t' ∧
      Quiet costModel (insert cp zs P) I oracle t n ∧ Rel cp zs P s' t' ∧ 0 < n := by
  obtain ⟨t', n, hn, ht, hR', hin⟩ := step_sim hR hs
  -- the first state is at the source's instruction, the others at copies
  obtain ⟨ho, hq⟩ := orun_of_lin n ht fun m hm u hu _ => by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · cases hu; rw [impAt_rel hR]; exact hi
    · exact impAt_none_of_noCall (hin m u h0 hm hu)
  exact ⟨t', n, ho, hq, hR', hn⟩

/-- The entry-copy pass is an open refinement under any imports, whose relation is the pass's. -/
def osim (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    OSim costModel P (insert cp zs P) I I where
  R := Rel cp zs P
  world h := h.world
  mem h := h.mem
  calls h := by rw [h.blocks]
  step {oracle s t s'} hR _ hi hs := by
    obtain ⟨t', n, ho, hq, hR', -⟩ := step_pos hR hi hs
    exact ⟨t', n, ho, hq, hR', by rw [hR'.clock, hR.clock]; omega⟩
  call {oracle s t im args d} hR hw hi := by
    have hsame := Imp.exec_same (oracle := oracle) (im := im) (args := args) (d := d) (d' := d)
      (s := s) (t := t) hR.mem hR.world (by rw [hR.frame])
    refine ⟨im, args, d, by rw [impAt_rel hR]; exact hi, fun _ => ?_, hsame.1, hsame.2⟩
    obtain ⟨hfn, hpc, hfr, hst, hm, hw', hc, hb⟩ := hR
    exact ⟨hfn, by simp [Imp.exec, hpc, hfn]; omega, by simp [Imp.exec, hfr, hm, hw'], hst,
      by simp [Imp.exec, hfr, hm, hw'], by simp [Imp.exec, hfr, hm, hw'],
      by simp [Imp.exec, hfr, hm, hw', hc], by simp [Imp.exec, hb]⟩
  ret {s t fn} hR hw hst hf hi := by
    refine ⟨fnWith (preOf cp (zerosOk P zs) zs P s.fn fn) fn, ?_, by rw [funs_insert, hR.fn, hf]; rfl,
      by rw [hR.pc, off_of hf, code_shift, hi]; rfl, by simp [fnWith, hR.frame]⟩
    have := hR.stack; rw [hst] at this
    cases ht : t.stack <;> simp_all [StackRel]

/-- The open run of the program with the entry copies, from the entry of function `g` in a running
world and a frame that is zero in each slot in which every call of `g` passes zero, runs the copies
without calling an import or ticking, to a state related to the entry of `g` without them. -/
theorem osim_entry {I : ImpMap} {oracle : Oracle} (g : Nat) (f : Frame) (h : Heap) (w : World)
    (b : Blocks) (hw : w.halted = false) (hz : ∀ y ∈ zs.getD g [], argsZero P g y = true → f y = 0) :
    ∃ t₁, (osem costModel (insert cp zs P) I).run oracle (linEntry g f h w b) (off cp zs P g) = some t₁ ∧
      Quiet costModel (insert cp zs P) I oracle (linEntry g f h w b) (off cp zs P g) ∧ t₁.clock = 0 ∧
      Rel cp zs P (linEntry g f h w b) t₁ := by
  obtain ⟨t₁, h₁, hR, hin⟩ := enter (cp := cp) (zs := zs) (costModel := costModel) (oracle := oracle)
    (s := linEntry g f h w b) (t := linEntry g f h w b) rfl rfl rfl rfl trivial rfl rfl rfl rfl hw hz
  obtain ⟨ho, hq⟩ := orun_of_lin (I := I) _ h₁ fun m hm u hu _ => impAt_none_of_noCall (hin m u hm hu)
  exact ⟨t₁, ho, hq, hR.clock, hR⟩

/-- The entry copies match every step by at least one step. -/
def progress (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (osim (costModel := costModel) cp zs P I).Progress :=
  .ofPos _ fun hR _ hi hs => step_pos hR hi hs

end EntryCopy

/-! ## The allocation -/

namespace Alloc

open RegAlloc

variable {P P' : Lin.Prog} {maps : Array (Array LocMap)}

/-- An import `im'` of the allocated program is the import `im` of the program before allocation
moved to the locations of the callee's entry map `E`: on argument words that agree under `E` it
has the same meaning and cost, its precondition holds when `im`'s does, and a call from a running
world that meets `im`'s precondition and leaves the world running returns `n` words, the callee's
count in the program before allocation. This is proof-only. -/
def ImpMoved (E : LocMap) (n : Nat) (im im' : Imp) : Prop :=
  ∀ oracle (vs vs' : List UInt64) h w, Agree E (Frame.ofList vs) (Frame.ofList vs') →
    im'.mean oracle vs' h w = im.mean oracle vs h w ∧ im'.cost oracle vs' h w = im.cost oracle vs h w ∧
    (im.pre oracle vs h w → im'.pre oracle vs' h w) ∧
    (w.halted = false → im.pre oracle vs h w → (im.mean oracle vs h w).world.halted = false →
      (im.mean oracle vs h w).rets.length = n)

/-- The imports `I'` of the allocated program `P'` are the imports `I` of `P` moved to the entry
maps `maps` of the allocation, function by function. This is proof-only. -/
structure ImpsMoved (P : Lin.Prog) (maps : Array (Array LocMap)) (I I' : ImpMap) : Prop where
  /-- a function that is no import of `P` is none of `P'` -/
  none : ∀ g, I g = none → I' g = none
  /-- an import of `P` is an import of `P'` moved to the callee's entry map -/
  some : ∀ g im, I g = some im → ∃ im', I' g = some im' ∧ ImpMoved (mapOf maps g 0) (retLen P g) im im'

/-- The relation of the open refinement by the allocation: the checker's relation, or both states
halted with one world, memory, clock and block state. -/
def Rel (P : Lin.Prog) (maps : Array (Array LocMap)) (s t : State) : Prop :=
  RegAlloc.Rel P maps s t ∨ (s.world.halted = true ∧ t.world = s.world ∧ t.mem = s.mem ∧ t.clock = s.clock ∧
    t.blocks = s.blocks)

/-- A call in the program before allocation is a call of the same function in the allocated one, at
the same position, whose arguments serve the callee's entry map and whose results land where the
next position's map expects them. -/
theorem call_target (hc : Checked P P' maps) {i pc g : Nat} {fn : Lin.Fn} {args : List Operand} {d : Nat}
    (hf : P.funs[i]? = some fn) (hi : fn.code[pc]? = some (.call g args d)) :
    ∃ fn' args' d', P'.funs[i]? = some fn' ∧ fn'.code[pc]? = some (.call g args' d') ∧
      argsOk (mapOf maps i pc) (mapOf maps g 0) args args' = true ∧
      resOk (mapOf maps i pc) (mapOf maps i (pc + 1)) d d' (retLen P g) = true := by
  obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
  obtain ⟨ins', hi', hins⟩ := (fnOk_spec hok).2.2.2 _ _ hi
  cases ins' <;> simp only [instrOk, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hins
  rename_i g' args' d'
  obtain ⟨⟨rfl, ha⟩, hr⟩ := hins
  exact ⟨fn', args', d', hf', hi', ha, hr⟩

/-- A call in the allocated program is a call of the same function in the program before
allocation, at the same position. -/
theorem call_source (hc : Checked P P' maps) {i pc g : Nat} {fn' : Lin.Fn} {args' : List Operand} {d' : Nat}
    (hf' : P'.funs[i]? = some fn') (hi' : fn'.code[pc]? = some (.call g args' d')) :
    ∃ fn args d, P.funs[i]? = some fn ∧ fn.code[pc]? = some (.call g args d) := by
  obtain ⟨fn, hf⟩ : ∃ fn, P.funs[i]? = some fn := by
    cases h : P.funs[i]? with
    | none =>
      have : P'.funs[i]? = none := by
        rw [List.getElem?_eq_none_iff] at h ⊢; rw [hc.len]; exact h
      rw [this] at hf'; cases hf'
    | some fn => exact ⟨fn, rfl⟩
  obtain ⟨fn'', hf'', hok⟩ := hc.fn _ _ hf
  rw [hf'] at hf''; cases hf''
  obtain ⟨-, -, hlen, hcode⟩ := fnOk_spec hok
  obtain ⟨ins, hins⟩ : ∃ ins, fn.code[pc]? = some ins := by
    have : pc < fn'.code.length := (List.getElem?_eq_some_iff.1 hi').1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨ins', hi'', hok'⟩ := hcode _ _ hins
  rw [hi'] at hi''; cases hi''
  cases ins <;> simp only [instrOk, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hok'
  rename_i g₀ args d
  obtain ⟨⟨rfl, -⟩, -⟩ := hok'
  exact ⟨fn, args, d, hf, hins⟩

/-- A state related to one that calls no import calls no import. -/
theorem impAt_none (hc : Checked P P' maps) {I I' : ImpMap} (hI : ImpsMoved P maps I I') {s t : State}
    (hR : RegAlloc.Rel P maps s t) (hi : impAt P I s = none) : impAt P' I' t = none := by
  unfold impAt
  rw [hR.fn, hR.pc]
  cases hf' : P'.funs[s.fn]? with
  | none => rfl
  | some fn' =>
    simp only
    cases hc' : fn'.code[s.pc]? with
    | none => rfl
    | some ins' =>
      cases ins' with
      | call g args' d' =>
        obtain ⟨fn, args, d, hf, hci⟩ := call_source hc hf' hc'
        have hg : I g = none := by
          unfold impAt at hi; rw [hf] at hi; simp only [hci] at hi
          cases h : I g <;> simp_all
        simp [hI.none g hg]
      | _ => rfl

/-- A step of the source that calls no import is matched by one step of the allocated program. -/
theorem step_pos (hc : Checked P P' maps) {I I' : ImpMap} (hI : ImpsMoved P maps I I') {oracle : Oracle}
    {s t s' : State} (hR : Rel P maps s t) (hw : s.world.halted = false) (hi : impAt P I s = none)
    (hs : Lin.step costModel P oracle s = some s') :
    ∃ t' n, (osem costModel P' I').run oracle t n = some t' ∧ Quiet costModel P' I' oracle t n ∧
      Rel P maps s' t' ∧ t'.clock + s.clock ≤ t.clock + s'.clock ∧ 0 < n := by
  rcases hR with hR | ⟨hh, -⟩
  · obtain ⟨t', ht, hR'⟩ := step_sim hc hR hs
    have hq := impAt_none hc hI hR hi
    exact ⟨t', 1, Sem.run_one (by
        show ostep _ _ _ _ _ = _; rw [ostep_of_quiet fun _ => hq]; exact ht),
      fun m hm x hx _ => by obtain rfl : m = 0 := by omega
                            cases hx; exact hq,
      .inl hR', by rw [hR'.clock, hR.clock]; omega, Nat.one_pos⟩
  · rw [hh] at hw; cases hw

/-- The allocation accepted by the checker is an open refinement when the imports of the allocated
program are those of the program before it moved to their entry maps. Each step that calls no
import is the checker's lock step (`step_sim`); a call of an import passes argument words that
agree under the callee's entry map (`argsOk_agree`), so the moved import returns the same words,
which land where the next position's map expects them (`resOk_agree`). -/
def osim (hc : Checked P P' maps) {I I' : ImpMap} (hI : ImpsMoved P maps I I') :
    OSim costModel P P' I I' where
  R := Rel P maps
  world h := h.elim (·.world) (·.2.1)
  mem h := h.elim (·.mem) (·.2.2.1)
  calls h := h.elim (fun h => by rw [h.blocks]) (fun h => by rw [h.2.2.2.2])
  step hR hw hi hs := by
    obtain ⟨t', n, hr, hq, hR', hc', -⟩ := step_pos hc hI hR hw hi hs
    exact ⟨t', n, hr, hq, hR', hc'⟩
  call {oracle s t im args d} hR hw hi := by
    replace hR : RegAlloc.Rel P maps s t := hR.resolve_right fun h => by rw [h.1] at hw; cases hw
    -- the source calls import `g` at its position
    obtain ⟨g, fn, hf, hci, hg⟩ : ∃ g fn, P.funs[s.fn]? = some fn ∧
        fn.code[s.pc]? = some (.call g args d) ∧ I g = some im := by
      unfold impAt at hi
      split at hi
      · cases hi
      · rename_i fn hf
        split at hi
        · rename_i g a d' hc'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi
          obtain ⟨im₀, hg, rfl, rfl, rfl⟩ := hi
          exact ⟨g, fn, hf, hc', hg⟩
        · cases hi
    obtain ⟨fn', args', d', hf', hci', ha, hr⟩ := call_target hc hf hci
    obtain ⟨im', hg', hmv⟩ := hI.some g im hg
    have hA := argsOk_agree hR.frame ha
    obtain ⟨hmean, hcost, hpre, hlen⟩ := hmv oracle _ _ s.mem s.world hA
    have hit : impAt P' I' t = some (im', args', d') := by
      unfold impAt; rw [hR.fn, hf', hR.pc]; simp [hci', hg']
    refine ⟨im', args', d', hit, fun hp => ?_, ?_, ?_⟩
    · -- after the call: halted in both, or related by the next position's map
      have hlen' := hlen hw hp
      simp only [Imp.exec, hR.mem, hR.world, hmean, hcost]
      cases hh : (im.mean oracle (args.map (Operand.eval s.frame)) s.mem s.world).world.halted
      · exact .inl ⟨by simp [hR.fn], by simp [hR.pc], rfl, rfl, by simp [hR.clock],
          resOk_agree hR.frame hr _ (hlen' hh), hR.stack, by simp [hR.blocks]⟩
      · exact .inr ⟨hh, rfl, rfl, by simp [hR.clock], by simp [hR.blocks]⟩
    · simp only [Imp.exec, hR.mem, hR.world, hmean, hcost, hR.clock]; omega
    · rw [hR.mem, hR.world]; exact hpre
  ret {s t fn} hR hw hst hf hi := by
    replace hR : RegAlloc.Rel P maps s t := hR.resolve_right fun h => by rw [h.1] at hw; cases hw
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
    obtain ⟨ins', hi', hins⟩ := (fnOk_spec hok).2.2.2 _ _ hi
    cases ins' <;> simp only [instrOk, Bool.false_eq_true] at hins
    have hst' := hR.stack; rw [hst] at hst'
    refine ⟨fn', ?_, by rw [hR.fn]; exact hf', by rw [hR.pc]; exact hi', opsOk_eval hR.frame hins⟩
    cases h : t.stack with
    | nil => rfl
    | cons _ _ => rw [h] at hst'; exact hst'.elim

/-- The entries of a function in the two programs are related when the allocated entry frame holds
each slot of the function's entry map at its location. -/
theorem osim_entry {g : Nat} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    (hA : Agree (mapOf maps g 0) f f') : Rel P maps (linEntry g f h w b) (linEntry g f' h w b) :=
  .inl ⟨rfl, rfl, rfl, rfl, rfl, hA, trivial, rfl⟩

/-- The allocation matches every step by one step. -/
def progress (hc : Checked P P' maps) {I I' : ImpMap} (hI : ImpsMoved P maps I I') :
    (osim (costModel := costModel) hc hI).Progress :=
  .ofPos _ fun hR hw hi hs => by
    obtain ⟨t', n, hr, hq, hR', -, hn⟩ := step_pos hc hI hR hw hi hs
    exact ⟨t', n, hr, hq, hR', hn⟩

end Alloc

end Millipede.Comp.X64
