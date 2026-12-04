module

public import Millipede.Link.SrcPass
public import Millipede.Link.PassOpen
public import Millipede.Link.OpenForever
public import Millipede.Link.LinkShape

@[expose] public section

/-!
# One call of an export through the passes after linearization

A module runs its linearized functions through the passes that end in register allocation, and its
contract is stated on the allocated view `viewP`, where an export starts in a frame that holds its
argument words in their pinned locations. The source proof runs the export in the view before the
passes `Part.viewPre`, where the export starts in a frame that holds the same words in its
parameter slots. Allocation moves the argument words of each call of an import to the locations of
the callee's entry map, so the imports of the allocated view are those of the view before the
passes moved to these locations (`Alloc.ImpsMoved`).

The passes are open refinements (`OSim`), whose relations keep the block state, and each call of an
import is matched by a call of an import whose stack is no smaller (`OSim.KeepsBlocks`). An open
refinement of that kind carries the guard `OApartWhile` backwards, from the allocated view, where
the contract assumes it of the machine's placement of the blocks, to the view before the passes,
where the source proof uses it (`OSim.apartBack`).

Theorem map:
- `Part.viewAt_q`: the view after the entry instructions is `EntryCopy.insert` of the view after
  the branch pass, with the slots `Part.copiesAt` copied and `Part.zerosAt` zeroed; `Part.zerosOk`
  gives the pass's check that no call passes a word in a zeroed slot, and `Part.zerosAt_outside`
  says that a function zeroes only fixed slots and slots past its argument words.
- `OSim.KeepsBlocks.trans` and one instance per pass (`OSim.keeps_id`, `OSim.keeps_idOps`,
  `Branch.keeps`, `EntryCopy.keeps`, `Alloc.keeps`).
- `OSim.followUpTo`: `OSim.follow` for a run whose calls of imports meet their preconditions only
  up to its end; `OSim.apartBack` from it.
- `Part.passesEntry`: the composed refinement of the four passes relates an entry before the passes
  to a state that the allocated entry reaches by a quiet run, from `Part.front_osim`,
  `EntryCopy.osim_entry` and `OSim.steps`.
- `Part.allocCall`: an open call that ends before the passes ends in the allocated view, by
  `OSim.oreturns_pre` and `OSim.callsMeet_pre`; `Part.apartPre`: the allocated view's guard gives
  the guard before the passes, by `OSim.apartBack`.
- `Part.viewP_data`: the allocated view keeps each function's block size, from each pass's
  `data_eq`.
- `Part.passesForever`: a run that may never end, through the passes one at a time.
-/

namespace Millipede.Comp.X64

open Millipede.Flat
open Millipede.Mod

variable {costModel : CostModel}

/-! ## The entry copies of a module's view -/

/-- The slots copied at the entry of function `g` of a module's view: none for an import or for a
function that starts with a conditional jump, and the module's copies otherwise. This is data. -/
def Part.copiesAt (P : Part) (g : Nat) : List Nat :=
  if g < P.base then []
  else if (P.passes.qb[g - P.base]?).any startsJz then [] else P.passes.cs.getD g []

/-- The slots zeroed at the entry of function `g` of a module's view: none for an import or for a
function that starts with a conditional jump, and the module's zeroed slots otherwise. This is
data. -/
def Part.zerosAt (P : Part) : List (List Nat) :=
  List.replicate P.base [] ++
    P.passes.qb.mapIdx fun j fn => if startsJz fn then [] else P.passes.zs.getD j []

theorem Part.zerosAt_get (P : Part) (g : Nat) :
    P.zerosAt.getD g [] = if g < P.base then [] else
      ((P.passes.qb[g - P.base]?).map fun fn => if startsJz fn then [] else
        P.passes.zs.getD (g - P.base) []).getD [] := by
  simp only [Part.zerosAt, List.getD_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left (by simpa using ‹g < P.base›)]; simp [*]
  · rw [List.getElem?_append_right (by simp; omega)]; simp [List.getElem?_mapIdx]

/-- A slot zeroed at function `g` of a module's view is one of the module's zeroed slots of its
own function `g`. -/
theorem Part.zerosAt_sub {P : Part} {g y : Nat} (hy : y ∈ P.zerosAt.getD g []) :
    ¬ g < P.base ∧ y ∈ P.passes.zs.getD (g - P.base) [] := by
  rw [Part.zerosAt_get] at hy
  split at hy
  · cases hy
  · refine ⟨‹_›, ?_⟩
    revert hy
    cases P.passes.qb[g - P.base]? with
    | none => intro hy; cases hy
    | some fn =>
      simp only [Option.map_some, Option.getD_some]
      split
      · intro hy; cases hy
      · exact id

/-- No call of the view after the branch pass passes anything in a zeroed slot of its callee,
because the compile checks that each call of the module passes zero in the slots its callee
zeroes, and an import's stub has no code. -/
theorem Part.zerosOk {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) :
    RegAlloc.EntryCopy.zerosOk (P.viewAt P.passes.qb) P.zerosAt = true := by
  simp only [RegAlloc.EntryCopy.zerosOk, List.all_eq_true]
  intro fn hfn ins hins
  obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hfn
  have hv := view_get P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.passes.qb g
  simp only [Part.viewAt] at hg
  rw [hg] at hv
  split at hv
  · -- an import's stub has no code
    cases hv
    rw [stubAt_code] at hins; cases hins
  · -- an own function: the compile's check of its calls
    have hchk := (Part.facts run).zeroCalls
    simp only [callsPassZeros, List.all_eq_true] at hchk
    have hc := hchk fn (List.mem_of_getElem? hv.symm) ins hins
    split
    · rename_i c args d
      simp only [List.all_eq_true] at hc ⊢
      intro y hy
      apply hc y
      obtain ⟨hcb, hy⟩ := Part.zerosAt_sub hy
      simp only [zerosAtView]
      rw [ite_eq_right_iff.2 fun h => absurd h hcb]; exact hy
    · rfl

/-- The slots that a module's function `j` zeroes at its entry are fixed slots or lie past its
argument words, because the passes zero only such slots. -/
theorem Part.zerosAt_outside {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {j y : Nat}
    (hy : y ∈ P.zerosAt.getD (P.base + j) []) :
    y < Flat.FR ∨ argWordsAt P.s.words P.base (P.base + j) ≤ y := by
  obtain ⟨-, -, -, -, -, hz, -⟩ := passes_ok run.passes
  have hy := (Part.zerosAt_sub hy).2
  rw [Nat.add_sub_cancel_left, hz] at hy
  by_cases hj : j < P.passes.qb.length
  · simp only [zerosOwn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq] at hy
    exact hy.2
  · simp [zerosOwn, hj] at hy

/-- The view after the entry instructions is the entry pass `EntryCopy.insert` on the view after
the branch pass, with the slots `Part.copiesAt` copied and the slots `Part.zerosAt` zeroed. -/
theorem Part.viewAt_q {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) :
    P.viewAt P.passes.q = RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt (P.viewAt P.passes.qb) := by
  rw [(Part.facts run).qc]
  simp only [RegAlloc.EntryCopy.insert, Part.zerosOk run]
  simp only [Part.viewAt, view, withCopies_length]
  congr 1
  apply List.ext_getElem?
  intro g
  have hv := view_get P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0))
    (withCopies P.base P.passes.cs P.passes.zs P.passes.qb) g
  have hv' := view_get P.base (stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.passes.qb g
  simp only [view] at hv hv'
  rw [hv, List.getElem?_mapIdx, hv']
  split
  · -- an import's stub gets nothing
    rename_i hg
    have hc := stubAt_code (fun x => P.out.imports.toArray[x]?) (fun x => x.frame0) g
    have hz : P.zerosAt.getD g [] = [] := by rw [Part.zerosAt_get, ite_eq_left hg]
    simp only [RegAlloc.EntryCopy.preOf, RegAlloc.EntryCopy.copyPre, RegAlloc.EntryCopy.zeroPre,
      Part.copiesAt, hg, ite_true, hz, List.filter_nil, List.map_nil, List.nil_append, ite_self,
      Option.map_some, Option.some.injEq]
    revert hc
    generalize stubAt (fun x => P.out.imports.toArray[x]?) (fun x => x.frame0) g = sfn
    intro hc; cases sfn; simp_all [RegAlloc.EntryCopy.fnWith]
  · -- an own function gets its module's zeros and copies, none when it starts with a conditional
    -- jump
    rename_i hg
    rw [withCopies_get]
    cases hq : P.passes.qb[g - P.base]? with
    | none => rfl
    | some fn =>
      simp only [Option.map_some, Option.some.injEq]
      have hgb : P.base + (g - P.base) = g := by omega
      have hlt := (List.getElem?_eq_some_iff.1 hq).1
      have hz : P.zerosAt.getD g [] = if startsJz fn then [] else P.passes.zs.getD (g - P.base) [] := by
        rw [Part.zerosAt_get, ite_eq_right hg, hq]; rfl
      congr 1
      unfold RegAlloc.EntryCopy.preOf entryPre
      simp only [RegAlloc.EntryCopy.zeroPre, ite_true, hz, Part.copiesAt, hg, ite_false, hq,
        Option.any_some, hgb]
      by_cases hm : g = P.base + P.passes.qb.length - 1
      · simp only [eq_true hm, ite_true]
        rw [mainJumps_of (fn := fn) (by
          show (_ ++ _)[P.base + P.passes.qb.length - 1]? = some fn
          rw [← hm, hv']; simp only [hg, ite_false, hq])]
        cases startsJz fn <;> simp [RegAlloc.EntryCopy.copyPre]
      · simp only [eq_false hm, ite_false]
        cases startsJz fn <;> simp [RegAlloc.EntryCopy.copyPre]

/-- An import returns as many words in the view of any functions before allocation. -/
theorem Part.retLen_viewAt (P : Part) (fs fs' : List Lin.Fn) {g : Nat} (hg : g < P.base) :
    RegAlloc.retLen (P.viewAt fs) g = RegAlloc.retLen (P.viewAt fs') g := by
  simp [RegAlloc.retLen, Part.viewAt, Mod.view_get, hg]

/-! ## Refinements that keep the block state -/

/-- An open refinement keeps the block state: related states have the same blocks, and a call of an
import of the source is matched by a call of an import whose stack is no smaller. This is
proof-only evidence. -/
structure OSim.KeepsBlocks {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I') :
    Prop where
  /-- related states have the same blocks -/
  blocks : ∀ {s t}, L.R s t → t.blocks = s.blocks
  /-- the target's import at a call has a stack at least the source's -/
  stack : ∀ {s t im args d im' args' d'}, L.R s t → s.world.halted = false →
    impAt P I s = some (im, args, d) → impAt P' I' t = some (im', args', d') → im.stack ≤ im'.stack

/-- Two refinements that keep the block state compose to one. -/
theorem OSim.KeepsBlocks.trans {P P' P'' : Lin.Prog} {I I' I'' : ImpMap}
    {L₁ : OSim costModel P P' I I'} {L₂ : OSim costModel P' P'' I' I''}
    (K₁ : L₁.KeepsBlocks) (K₂ : L₂.KeepsBlocks) : (L₁.trans L₂).KeepsBlocks where
  blocks := fun ⟨_, h₁, h₂⟩ => (K₂.blocks h₂).trans (K₁.blocks h₁)
  stack := fun ⟨_, h₁, h₂⟩ hw hi hi'' => by
    obtain ⟨_, _, _, hi', -⟩ := L₁.call (oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩) h₁ hw hi
    exact Nat.le_trans (K₁.stack h₁ hw hi hi') (K₂.stack h₂ (by rw [L₁.world h₁]; exact hw) hi' hi'')

/-- Two calls at one state of one program call one import. -/
theorem impAt_same {P : Lin.Prog} {I : ImpMap} {s : Lin.State} {im im' : Imp} {args args' : List Operand}
    {d d' : Nat} (h : impAt P I s = some (im, args, d)) (h' : impAt P I s = some (im', args', d')) :
    im.stack ≤ im'.stack := by
  rw [h] at h'; cases h'; exact Nat.le_refl _

theorem OSim.keeps_id (P : Lin.Prog) (I : ImpMap) : (OSim.id (costModel := costModel) P I).KeepsBlocks where
  blocks h := h ▸ rfl
  stack h _ hi hi' := by subst h; exact impAt_same hi hi'

theorem OSim.keeps_idOps (P : Lin.Prog) (I : ImpMap) :
    (OSim.idOps (costModel := costModel) P I).KeepsBlocks where
  blocks h := h ▸ rfl
  stack h _ hi hi' := by subst h; rw [impAt_idOps] at hi'; exact impAt_same hi hi'

/-- The branch pass keeps the block state: a related state at a call is the source state up to its
clock, so it calls the same import. -/
theorem Branch.keeps {P P' : Lin.Prog} {FS : Array (Array (List RegAlloc.Branch.Fact))}
    (hc : RegAlloc.Branch.Checked P P' FS) (I : ImpMap) :
    (Branch.osim (costModel := costModel) hc I).KeepsBlocks where
  blocks := fun ⟨_, _, hH, _, hA⟩ => hA.blocks.trans (by rw [hH.same])
  stack := fun {s t im args d im' args' d'} ⟨_, u, hH, _, hA⟩ _ hi hi' => by
    obtain ⟨fn, g, hf, hc', -⟩ := impAt_eq_some.1 hi
    have hu := Branch.hops_zero hH hf hc' (.inr ⟨_, _, _, rfl⟩); subst u
    obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
    obtain ⟨hc'', hcl, -⟩ := Branch.same_rw hok hc' (.inr ⟨_, _, _, rfl⟩)
    have ht := Branch.agree_eq hA (by simpa [RegAlloc.Branch.clean] using hcl)
    -- the target is the source up to its clock, at the same call
    have hit : impAt P' I t = some (im, args, d) := by
      rw [ht]; unfold impAt at hi ⊢; rw [hf] at hi; rw [hf']; simpa [hc', hc''] using hi
    exact impAt_same hit hi'

/-- The entry copies keep the block state, and related states call the same import. -/
theorem EntryCopy.keeps (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (EntryCopy.osim (costModel := costModel) cp zs P I).KeepsBlocks where
  blocks h := h.blocks
  stack h _ hi hi' := by rw [EntryCopy.impAt_rel h] at hi'; exact impAt_same hi hi'

/-- Allocation keeps the block state when each moved import has a stack at least the original's,
because a call of an import is a call of the same function at the same position. -/
theorem Alloc.keeps {P P' : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)}
    (hc : RegAlloc.Checked P P' maps) {I I' : ImpMap} (hI : Alloc.ImpsMoved P maps I I')
    (hS : ∀ g im im', I g = some im → I' g = some im' → im.stack ≤ im'.stack) :
    (Alloc.osim (costModel := costModel) hc hI).KeepsBlocks where
  blocks h := h.elim (fun h => by rw [h.blocks]) (·.2.2.2.2)
  stack := fun {s t im args d im' args' d'} hR hw hi hi' => by
    replace hR : RegAlloc.Rel P maps s t := hR.resolve_right fun h => by rw [h.1] at hw; cases hw
    obtain ⟨fn, g, hf, hci, hg⟩ := impAt_eq_some.1 hi
    obtain ⟨fn', a', d₀, hf', hci', -⟩ := Alloc.call_target hc hf hci
    obtain ⟨fn₂, g₂, hf₂, hc₂, hg₂⟩ := impAt_eq_some.1 hi'
    rw [hR.fn, hf'] at hf₂; cases hf₂
    rw [hR.pc, hci'] at hc₂; cases hc₂
    exact hS g im im' hg hg₂

/-! ## The guard carried backwards -/

namespace OSim

variable {P P' : Lin.Prog} {I I' : ImpMap} {oracle : Oracle}

/-- `OSim.follow` for a run of `P` whose calls of imports meet their preconditions before its end
only: the state the run of `P` reaches is related to one that the run of `P'` reaches, whose calls
of imports before it meet theirs. -/
theorem followUpTo (L : OSim costModel P P' I I') {s₀ t₀ : Lin.State} (h₀ : L.R s₀ t₀) :
    ∀ (k : Nat) {s : Lin.State}, (osem costModel P I).run oracle s₀ k = some s →
      (∀ m x im args d, m < k → (osem costModel P I).run oracle s₀ m = some x →
        x.world.halted = false → impAt P I x = some (im, args, d) →
        im.pre oracle (args.map (Operand.eval x.frame)) x.mem x.world) →
      ∃ t N, (osem costModel P' I').run oracle t₀ N = some t ∧ L.R s t ∧ Covered costModel P' I' oracle t₀ N
  | 0, s, h, _ => by
    cases h
    exact ⟨t₀, 0, rfl, h₀, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1, s', h, hC => by
    rw [Sem.run_succ_right] at h
    cases hk : (osem costModel P I).run oracle s₀ k with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk] at h
      change ostep costModel P I oracle s = some s' at h
      obtain ⟨t, N, hr, hR, hcov⟩ := followUpTo L h₀ k hk fun m x im args d hm => hC m x im args d (by omega)
      cases hw : s.world.halted
      · cases hi : impAt P I s with
        | some x =>
          -- a call of an import: `P'` makes the matching call
          obtain ⟨im, args, d⟩ := x
          obtain ⟨im', args', d', hi', hR', -, hp⟩ := L.call hR hw hi
          have htw : t.world.halted = false := by rw [L.world hR]; exact hw
          simp only [ostep, hw, hi, Bool.false_eq_true, ite_false] at h; cases h
          have hto : ostep costModel P' I' oracle t = some (im'.exec oracle args' d' t) := by
            simp [ostep, htw, hi']
          have hpk := hC k s im args d (Nat.lt_succ_self k) hk hw hi
          refine ⟨_, N + 1, by rw [Sem.run_add_of hr]; exact Sem.run_one hto, hR' hpk, ?_⟩
          intro m hm u im₂ args₂ d₂ hu huw hiu
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
          · exact hcov m hm u im₂ args₂ d₂ hu huw hiu
          · rw [hr] at hu; cases hu
            rw [hi'] at hiu; cases hiu
            exact hp hpk
        | none =>
          -- any other step: a quiet run of `P'`
          rw [ostep_of_quiet (fun _ => hi)] at h
          obtain ⟨t', n, hr', hq, hR', -⟩ := L.step hR hw hi h
          refine ⟨t', N + n, by rw [Sem.run_add_of hr]; exact hr', hR', ?_⟩
          intro m hm u im₂ args₂ d₂ hu huw hiu
          by_cases hlt : m < N
          · exact hcov m hlt u im₂ args₂ d₂ hu huw hiu
          · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
            rw [Sem.run_add_of hr] at hu
            rw [hq e (by omega) u hu huw] at hiu; cases hiu
      · -- a halted state stutters
        simp [ostep, hw] at h; subst h
        exact ⟨t, N, hr, hR, hcov⟩

/-- A refinement that keeps the block state carries the guard `OApartWhile` from a state of `P'`
back to a related state of `P`. A state of the run of `P` whose earlier calls of imports meet their
preconditions is related to a state of the run of `P'` whose earlier calls meet theirs
(`followUpTo`), where the guard holds; the two have the same blocks, and a call of an import of `P`
there is matched by one of `P'` whose stack is no smaller. -/
theorem apartBack (L : OSim costModel P P' I I') (K : L.KeepsBlocks) {s₀ t₀ : Lin.State}
    (h₀ : L.R s₀ t₀) (hA : OApartWhile costModel P' I' oracle t₀) :
    OApartWhile costModel P I oracle s₀ := by
  intro n s hs hpre
  obtain ⟨t, N, ht, hR, hcov⟩ := L.followUpTo h₀ n hs hpre
  have hG := hA N t ht fun m x im args d hm hx hxw hix => hcov m hm x im args d hx hxw hix
  refine ⟨K.blocks hR ▸ hG.1, fun hw im args d hi data hd => ?_⟩
  obtain ⟨im', args', d', hi', -⟩ := L.call (oracle := oracle) hR hw hi
  have hp := hG.2 (by rw [L.world hR]; exact hw) im' args' d' hi' data
    (Nat.le_trans hd (K.stack hR hw hi hi'))
  rwa [K.blocks hR] at hp

end OSim

/-- The guard `OApartWhile` from a state holds after a quiet run from it, because the quiet run
calls no import. -/
theorem OApartWhile.of_quiet {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {t₀ t₁ : Lin.State} {a : Nat}
    (hr : (osem costModel P I).run oracle t₀ a = some t₁) (hq : Quiet costModel P I oracle t₀ a)
    (hA : OApartWhile costModel P I oracle t₀) : OApartWhile costModel P I oracle t₁ := by
  intro n s hs hpre
  refine hA (a + n) s (by rw [Sem.run_add_of hr]; exact hs) fun m x im args d hm hx hxw hix => ?_
  by_cases hlt : m < a
  · rw [hq m hlt x hx hxw] at hix; cases hix
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Sem.run_add_of hr] at hx
    exact hpre e x im args d (by omega) hx hxw hix

/-! ## The passes of a compiled module -/

/-- The identity operations and the branch pass of a compiled module with a function of its own are
an open refinement of the view before the passes by the view after the branch pass, under any
imports, which keeps the block state and whose relation holds between the entries of any function
in the same frame, heap, world and blocks. -/
theorem Part.front_osim {P : Part} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hne : P.s.lin ≠ []) (I : ImpMap) :
    ∃ L : OSim costModel P.viewPre (P.viewAt P.passes.qb) I I, L.KeepsBlocks ∧
      ∀ g f h w b, L.R (linEntry g f h w b) (linEntry g f h w b) := by
  -- the identity operations
  obtain ⟨L₁, k₁, e₁⟩ : ∃ L : OSim costModel (P.viewAt P.s.lin) (P.viewAt P.passes.f1) I I,
      L.KeepsBlocks ∧ ∀ g f h w b, L.R (linEntry g f h w b) (linEntry g f h w b) := by
    have e := Part.viewAt_f1 hC
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact ⟨OSim.id _ _, OSim.keeps_id _ _, fun _ _ _ _ _ => rfl⟩
    · exact ⟨OSim.idOps _ _, OSim.keeps_idOps _ _, fun _ _ _ _ _ => rfl⟩
  -- the branch pass
  obtain ⟨L₂, k₂, e₂⟩ : ∃ L : OSim costModel (P.viewAt P.passes.f1) (P.viewAt P.passes.qb) I I,
      L.KeepsBlocks ∧ ∀ g f h w b, L.R (linEntry g f h w b) (linEntry g f h w b) := by
    cases hb : Mod.branchesOn P.o
    · rw [(Part.facts hC).noBranch hb]
      exact ⟨OSim.id _ _, OSim.keeps_id _ _, fun _ _ _ _ _ => rfl⟩
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC hb hne)
      exact ⟨Branch.osim hc I, Branch.keeps hc I, fun g f h w b => Branch.osim_entry hc g f h w b⟩
  exact ⟨L₁.trans L₂, k₁.trans k₂, fun g f h w b => ⟨_, e₁ g f h w b, e₂ g f h w b⟩⟩

/-- The allocation's check holds from the view after the entry copies, and the imports of the
view before the passes, moved to the allocation's entry maps, are moved for that view too. -/
theorem Part.allocMoved {P : Part} {I I' : List Imp} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hp : P.passes.p ≠ [])
    (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I') :
    RegAlloc.Checked (RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt (P.viewAt P.passes.qb))
        (viewP P.out P.passes) P.passes.maps ∧
      Alloc.ImpsMoved (RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt (P.viewAt P.passes.qb)) P.passes.maps I I' := by
  let Vb := P.viewAt P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt Vb
  refine ⟨RegAlloc.checked_of (by have hc := P.alloc_check hC hp; rwa [Part.viewAt_q hC] at hc),
    hI.none, fun g im hg => ?_⟩
  obtain ⟨im', h', hm⟩ := hI.some g im hg
  have hgb : g < P.base := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.1 (by simpa using hg)).1
  refine ⟨im', h', ?_⟩
  have hr : RegAlloc.retLen Vq g = RegAlloc.retLen P.viewPre g := by
    rw [Part.viewPre_eq, ← P.retLen_viewAt P.passes.qb P.s.lin hgb]
    simp [Vq, RegAlloc.retLen, RegAlloc.EntryCopy.funs_insert, RegAlloc.EntryCopy.fnWith]
    cases Vb.funs[g]? <;> rfl
  rw [hr]; exact hm

/-- The passes relate the entry of function `g` before the passes, in a running world, to a state
that the allocated entry reaches by a quiet run without ticking, through one open refinement of the
view before the passes by the allocated view that keeps the block state. The entry frames agree
under `g`'s entry map, and the frame before the passes is zero in each slot that `g` zeroes at its
entry. The entry instructions run first at the allocated entry (`EntryCopy.osim_entry`),
and the allocation carries that run from entries that its relation holds of (`OSim.steps`). -/
theorem Part.passesEntry {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {G f : Frame}
    {h : Heap} {w : World} {b : Blocks} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hp : P.passes.p ≠ [])
    (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) G f)
    (hz : ∀ y ∈ P.zerosAt.getD g [], G y = 0) (hw : w.halted = false) :
    ∃ (L : OSim costModel P.viewPre (viewP P.out P.passes) I I') (t : Lin.State) (n : Nat),
      L.KeepsBlocks ∧ (osem costModel (viewP P.out P.passes) I').run oracle (linEntry g f h w b) n = some t ∧
      Quiet costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) n ∧ t.clock = 0 ∧
      L.R (linEntry g G h w b) t := by
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := (Part.facts hC).lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  let Vb := P.viewAt P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt Vb
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC hp hlen hI
  obtain ⟨Lf, kf, ef⟩ := Part.front_osim (costModel := costModel) hC hlin I
  let L₄ : OSim costModel Vq (viewP P.out P.passes) I I' := Alloc.osim hck hI'
  -- the entry copies run first
  obtain ⟨t₁, hr₁, hq₁, hc₁, hR₁⟩ := EntryCopy.osim_entry (costModel := costModel)
    (cp := P.copiesAt) (zs := P.zerosAt) (P := Vb) (I := I) (oracle := oracle) g G h w b hw (fun y hy _ => hz y hy)
  -- the allocation carries that run from the related entries
  obtain ⟨t₂, n₂, hr₂, hq₂, hR₂, hc₂⟩ := L₄.steps _ (Alloc.osim_entry (P := Vq) hA : L₄.R _ _) hr₁ hq₁
  refine ⟨Lf.trans ((EntryCopy.osim P.copiesAt P.zerosAt Vb I).trans L₄), t₂, n₂,
    kf.trans ((EntryCopy.keeps _ _ _ _).trans (Alloc.keeps hck hI' hS)), hr₂, hq₂,
    by simp only [linEntry] at hc₂; omega, ⟨_, ef _ _ _ _ _, t₁, hR₁, hR₂⟩⟩

/-- The passes keep one open call of a function of a compiled module. Let the imports `I'` of the
allocated view be the imports `I` of the view before the passes moved to the allocation's entry
maps, with stacks no smaller, and let the frame `f` agree with the frame `G` under function `g`'s
entry map, where `G` is zero in each slot that `g` zeroes at its entry. When the open call of `g` before the passes from `G` ends and every call of an import
that it makes meets the import's precondition, then the open call of `g` in the allocated view from
`f`, with the same heap, world and blocks, ends with the same outcome, after ticks worth no more,
and every call of an import that it makes meets the import's precondition too. A halted world stops
both calls at their entry; otherwise `Part.passesEntry` gives the related states. -/
theorem Part.allocCall {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {G f : Frame}
    {h : Heap} {w : World} {b : Blocks} {o : Outcome} {clk : Nat} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (hp : P.passes.p ≠ []) (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) G f)
    (hz : ∀ y ∈ P.zerosAt.getD g [], G y = 0)
    (hret : OReturns costModel P.viewPre I oracle g G h w b o clk)
    (hmeet : CallsMeet costModel P.viewPre I oracle (linEntry g G h w b)) :
    ∃ clk', clk' ≤ clk ∧ OReturns costModel (viewP P.out P.passes) I' oracle g f h w b o clk' ∧
      CallsMeet costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) := by
  cases hw : w.halted
  case true =>
    obtain ⟨h₁, h₂⟩ := oreturns_halted (P' := viewP P.out P.passes) (I' := I') (g' := g) (f' := f) hw hret
    exact ⟨clk, Nat.le_refl _, h₁, h₂⟩
  obtain ⟨L, t, n, -, hr, hq, hc, h₀⟩ := Part.passesEntry (oracle := oracle) (b := b) hC hp hlen hI hS hA hz hw
  obtain ⟨clk', hle, hO⟩ := L.oreturns_pre hr hc h₀ hret hmeet
  exact ⟨clk', hle, hO, L.callsMeet_pre hr hq h₀ hret hmeet⟩

/-- The guard of the allocated view gives the guard of the view before the passes: under the
hypotheses of `Part.allocCall`, when the open run of `g` in the allocated view from `f` satisfies
`OApartWhile`, so does the open run of `g` before the passes from `G`. A halted world stops the run
at its entry, whose blocks are the same in both; otherwise `OSim.apartBack` carries the guard from
the state that `Part.passesEntry` relates to the entry. -/
theorem Part.apartPre {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {G f : Frame}
    {h : Heap} {w : World} {b : Blocks} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (hp : P.passes.p ≠ []) (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) G f)
    (hz : ∀ y ∈ P.zerosAt.getD g [], G y = 0)
    (hG : OApartWhile costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b)) :
    OApartWhile costModel P.viewPre I oracle (linEntry g G h w b) := by
  cases hw : w.halted
  case true =>
    -- both runs stay at their entries, which have the same blocks
    have h0 := hG 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)
    intro n s hs _
    rw [ostep_run_halted (by simpa [linEntry] using hw) n] at hs; cases hs
    exact ⟨h0.1, fun hw' => by simp [linEntry, hw] at hw'⟩
  obtain ⟨L, t, n, K, hr, hq, -, h₀⟩ := Part.passesEntry (oracle := oracle) (b := b) hC hp hlen hI hS hA hz hw
  exact L.apartBack K h₀ (OApartWhile.of_quiet hr hq hG)

/-- The allocated view gives every function the block size it has in the view before the passes,
because no pass changes a function's block size: the identity operations and the entry copies
rewrite only code, and the branch pass and the allocation check that a function keeps its block
(`Branch.data_eq`, `RegAlloc.data_eq`). -/
theorem Part.viewP_data {P : Part} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hp : P.passes.p ≠ []) (g : Nat) :
    ((viewP P.out P.passes).funs[g]?.map (·.data)).getD 0 = (P.viewPre.funs[g]?.map (·.data)).getD 0 := by
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := (Part.facts hC).lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- the identity operations
  have h₁ : ((P.viewAt P.passes.f1).funs[g]?.map (·.data)).getD 0 =
      (P.viewPre.funs[g]?.map (·.data)).getD 0 := by
    rw [Part.viewAt_f1 hC, Part.viewPre_eq]
    split
    · simp only [RegAlloc.idOps, List.getElem?_map, Option.map_map]; rfl
    · rfl
  -- the branch pass
  have h₂ : ((P.viewAt P.passes.qb).funs[g]?.map (·.data)).getD 0 =
      ((P.viewAt P.passes.f1).funs[g]?.map (·.data)).getD 0 := by
    cases hb : Mod.branchesOn P.o
    · rw [(Part.facts hC).noBranch hb]
    · exact RegAlloc.Branch.data_eq (RegAlloc.Branch.checked_of (P.branch_check hC hb hlin)) g
  -- the entry copies and the allocation
  have hck : RegAlloc.Checked (RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt (P.viewAt P.passes.qb))
      (viewP P.out P.passes) P.passes.maps :=
    RegAlloc.checked_of (by have hc := P.alloc_check hC hp; rwa [Part.viewAt_q hC] at hc)
  rw [RegAlloc.data_eq hck g, RegAlloc.EntryCopy.data_insert, h₂, h₁]

/-- The passes keep a run of a compiled module that may never end. Let the imports `I'` of the
allocated view be the imports `I` of the view before the passes moved to the allocation's entry
maps. When the open run of function `g` of the view before the passes, from frame `f`, is never
stuck and every call of an import that it makes meets the import's precondition, then the same
holds of the open run of `g` in the allocated view from every frame `f'` that agrees with `f` under
`g`'s entry map, when `f` is zero in each slot that `g` zeroes at its entry.

The proof carries the run through the passes one at a time with `OSim.forever`, which each pass's
progress index allows. The allocated entry first runs the entry copies, a quiet prefix
(`forever_of_prefix`), and a halted world stops every run at its entry (`forever_halted`). -/
theorem Part.passesForever {P : Part} {I I' : List Imp} {g : Nat}
    {oracle : Oracle} {f f' : Frame} {h : Heap} {w : World} {b : Blocks}
    (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hp : P.passes.p ≠ []) (hlen : I.length = P.base)
    (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) f f')
    (hz : ∀ y ∈ P.zerosAt.getD g [], f y = 0)
    (hrun : ∀ k, ∃ s, (osem costModel P.viewPre I).run oracle (linEntry g f h w b) k = some s)
    (hmeet : CallsMeet costModel P.viewPre I oracle (linEntry g f h w b)) :
    CallsMeet costModel (viewP P.out P.passes) I' oracle (linEntry g f' h w b) ∧
      ∀ k, ∃ t, (osem costModel (viewP P.out P.passes) I').run oracle (linEntry g f' h w b) k = some t := by
  cases hw : w.halted
  case true => exact forever_halted (by simpa [linEntry] using hw)
  have hlin : P.s.lin ≠ [] := by
    obtain ⟨-, -, hl, -, -⟩ := (Part.facts hC).lengths
    rintro h0; rw [h0] at hl; exact hp (List.eq_nil_of_length_eq_zero hl)
  -- the identity operations
  have h₁ : CallsMeet costModel (P.viewAt P.passes.f1) I oracle (linEntry g f h w b) ∧
      ∀ k, ∃ t, (osem costModel (P.viewAt P.passes.f1) I).run oracle (linEntry g f h w b) k =
        some t := by
    rw [Part.viewPre_eq] at hrun hmeet
    have e := Part.viewAt_f1 hC
    cases hid : P.o.idOps <;> simp only [hid] at e <;> rw [e]
    · exact (OSim.id _ _).forever (OSim.Progress.id _ _) rfl hmeet hrun
    · exact (OSim.idOps _ _).forever (OSim.Progress.idOps _ _) rfl hmeet hrun
  -- the branch pass
  have h₂ : CallsMeet costModel (P.viewAt P.passes.qb) I oracle (linEntry g f h w b) ∧
      ∀ k, ∃ t, (osem costModel (P.viewAt P.passes.qb) I).run oracle (linEntry g f h w b) k =
        some t := by
    cases hb : Mod.branchesOn P.o
    · rw [(Part.facts hC).noBranch hb]
      exact (OSim.id _ _).forever (OSim.Progress.id _ _) rfl h₁.1 h₁.2
    · have hc := RegAlloc.Branch.checked_of (P.branch_check hC hb hlin)
      exact (Branch.osim hc I).forever (Branch.progress hc I) (Branch.osim_entry hc g f h w b) h₁.1 h₁.2
  -- the entry instructions: a quiet prefix, then a run related to the one without them
  let Vb := P.viewAt P.passes.qb
  let Vq := RegAlloc.EntryCopy.insert P.copiesAt P.zerosAt Vb
  obtain ⟨t₁, hr₁, hq₁, -, hR₁⟩ := EntryCopy.osim_entry (costModel := costModel)
    (cp := P.copiesAt) (zs := P.zerosAt) (P := Vb) (I := I) (oracle := oracle) g f h w b hw (fun y hy _ => hz y hy)
  have h₃ := (EntryCopy.osim P.copiesAt P.zerosAt Vb I).forever (EntryCopy.progress P.copiesAt P.zerosAt Vb I) hR₁ h₂.1 h₂.2
  have h₃' := forever_of_prefix hr₁ hq₁ h₃.1 h₃.2
  -- the allocation
  obtain ⟨hck, hI'⟩ := Part.allocMoved hC hp hlen hI
  exact (Alloc.osim hck hI').forever (Alloc.progress hck hI') (Alloc.osim_entry (P := Vq) hA) h₃'.1 h₃'.2

end Millipede.Comp.X64
