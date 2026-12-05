module

public import Millipede.Link.BuildISim.PassView
public import Millipede.Link.BuildISim.PassOpen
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
import is matched by a call of an import whose stack is no smaller and that is lent bytes of the
blocks when the source's call is (`OSim.KeepsBlocks`). An open refinement of that kind carries the
guard `OApartSafeWhile` backwards, from the allocated view, where the contract assumes it of the
machine's placement of the blocks, to the view before the passes, where the source proof uses it
(`OSim.apartBack`), and carries the lending of the calls forwards (`OSim.callsLend_pre`).

Theorem map:
- `Part.viewAt_q`: the view after the entry instructions is `EntryCopy.insert` of the view after
  the branch pass, with the slots `Part.copiesAt` copied and `Part.zerosAt` zeroed; `Part.zerosOk`
  gives the pass's check that no call passes a word in a zeroed slot, and `Part.zerosAt_outside`
  says that a function zeroes only fixed slots and slots past its argument words.
- `OSim.KeepsBlocks.trans` and one instance per pass (`OSim.keeps_id`, `OSim.keeps_idOps`,
  `Branch.keeps`, `EntryCopy.keeps`, `Alloc.keeps`).
- `OSim.followUpTo`: `OSim.follow` for a run whose calls of imports meet their preconditions only
  up to its end, with each call of the target matched by one of the source (`OSim.Matched`), whose
  lending `OSim.Matched.lends` carries; `OSim.apartBack` and `OSim.callsLend_pre` from it.
- `OApartSafeWhile.apart`: the machine's guard gives the plain guard of a run that lends bytes of its
  blocks and writes no byte of the guard's ranges; `OApartSafeWhile.of_quiet` moves the guard past
  a quiet prefix.
- `Part.passesEntry`: the composed refinement of the four passes relates an entry before the passes
  to a state that the allocated entry reaches by a quiet run, from `Part.front_osim`,
  `EntryCopy.osim_entry` and `OSim.steps`.
- `Part.allocCall`: an open call that ends before the passes ends in the allocated view, by
  `OSim.oreturns_pre`, `OSim.callsMeet_pre` and `OSim.callsLend_pre`; `Part.apartPre`: the
  allocated view's guard gives the guard before the passes, by `OSim.apartBack`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat
open Millipede.Mod

variable {costModel : CostModel}

/-! ## The entry copies of a module's view -/

/-- The entry jumps of a program whose main function is `fn` are those of `fn`. -/
theorem mainJumps_of {P : Lin.Prog} {fn : Lin.Fn} (h : P.funs[P.main]? = some fn) :
    RegAlloc.EntryCopy.mainJumps P = Mod.startsJz fn := by
  unfold RegAlloc.EntryCopy.mainJumps Mod.startsJz; rw [h]; rfl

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
import of the source is matched by a call of an import whose stack is no smaller and that is lent
bytes of the blocks when the source's call is. This is proof-only evidence. -/
structure OSim.KeepsBlocks {P P' : Lin.Prog} {I I' : ImpMap} (L : OSim costModel P P' I I') :
    Prop where
  /-- related states have the same blocks -/
  blocks : ∀ {s t}, L.R s t → t.blocks = s.blocks
  /-- the target's import at a call has a stack at least the source's -/
  stack : ∀ {s t im args d im' args' d'}, L.R s t → s.world.halted = false →
    impAt P I s = some (im, args, d) → impAt P' I' t = some (im', args', d') → im.stack ≤ im'.stack
  /-- the target's import at a call is lent bytes of the blocks when the source's is -/
  lends : ∀ {s t im args d im' args' d'}, L.R s t → s.world.halted = false →
    impAt P I s = some (im, args, d) → impAt P' I' t = some (im', args', d') →
    im.LendsIn (args.map (Operand.eval s.frame)) s.blocks →
    im'.LendsIn (args'.map (Operand.eval t.frame)) t.blocks

/-- An import lent the same ranges on other words is lent bytes of the same blocks. -/
theorem Imp.LendsIn.of_eq {im im' : Imp} {vs vs' : List UInt64} {b : Blocks}
    (hd : im'.data vs' = im.data vs) (hs : im'.shared vs' = im.shared vs) (h : im.LendsIn vs b) :
    im'.LendsIn vs' b :=
  ⟨by simpa only [Imp.Lent, Imp.Owned, hd, hs] using h.inBlocks,
    by simpa only [Imp.Owned, hd, hs] using h.apart⟩

/-- Two calls at one state of one program call one import on the same operands, so the call from a
state with the same frame and blocks is lent bytes of them when the other is. -/
theorem impAt_lends {P : Lin.Prog} {I : ImpMap} {u s t : Lin.State} {im im' : Imp} {args args' : List Operand}
    {d d' : Nat} (h : impAt P I u = some (im, args, d)) (h' : impAt P I u = some (im', args', d'))
    (hf : t.frame = s.frame) (hb : t.blocks = s.blocks)
    (hl : im.LendsIn (args.map (Operand.eval s.frame)) s.blocks) :
    im'.LendsIn (args'.map (Operand.eval t.frame)) t.blocks := by
  rw [h] at h'; cases h'; rwa [hf, hb]

/-- Two refinements that keep the block state compose to one. -/
theorem OSim.KeepsBlocks.trans {P P' P'' : Lin.Prog} {I I' I'' : ImpMap}
    {L₁ : OSim costModel P P' I I'} {L₂ : OSim costModel P' P'' I' I''}
    (K₁ : L₁.KeepsBlocks) (K₂ : L₂.KeepsBlocks) : (L₁.trans L₂).KeepsBlocks where
  blocks := fun ⟨_, h₁, h₂⟩ => (K₂.blocks h₂).trans (K₁.blocks h₁)
  stack := fun ⟨_, h₁, h₂⟩ hw hi hi'' => by
    obtain ⟨_, _, _, hi', -⟩ := L₁.call (oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩) h₁ hw hi
    exact Nat.le_trans (K₁.stack h₁ hw hi hi') (K₂.stack h₂ (by rw [L₁.world h₁]; exact hw) hi' hi'')
  lends := fun ⟨_, h₁, h₂⟩ hw hi hi'' hl => by
    obtain ⟨_, _, _, hi', -⟩ := L₁.call (oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩) h₁ hw hi
    exact K₂.lends h₂ (by rw [L₁.world h₁]; exact hw) hi' hi'' (K₁.lends h₁ hw hi hi' hl)

/-- Two calls at one state of one program call one import. -/
theorem impAt_same {P : Lin.Prog} {I : ImpMap} {s : Lin.State} {im im' : Imp} {args args' : List Operand}
    {d d' : Nat} (h : impAt P I s = some (im, args, d)) (h' : impAt P I s = some (im', args', d')) :
    im.stack ≤ im'.stack := by
  rw [h] at h'; cases h'; exact Nat.le_refl _

theorem OSim.keeps_id (P : Lin.Prog) (I : ImpMap) : (OSim.id (costModel := costModel) P I).KeepsBlocks where
  blocks h := h ▸ rfl
  stack h _ hi hi' := by subst h; exact impAt_same hi hi'
  lends h _ hi hi' hl := by subst h; exact impAt_lends hi hi' rfl rfl hl

theorem OSim.keeps_idOps (P : Lin.Prog) (I : ImpMap) :
    (OSim.idOps (costModel := costModel) P I).KeepsBlocks where
  blocks h := h ▸ rfl
  stack h _ hi hi' := by subst h; rw [impAt_idOps] at hi'; exact impAt_same hi hi'
  lends h _ hi hi' hl := by subst h; rw [impAt_idOps] at hi'; exact impAt_lends hi hi' rfl rfl hl

/-- A state of the branch pass related to a source state at a call of an import is the source
state up to its clock, so it makes the same call. -/
theorem Branch.callSame {P P' : Lin.Prog} {FS : Array (Array (List RegAlloc.Branch.Fact))}
    (hc : RegAlloc.Branch.Checked P P' FS) {I : ImpMap} {s t : Lin.State} {im : Imp} {args : List Operand}
    {d : Nat} (hR : (Branch.osim (costModel := costModel) hc I).R s t) (hi : impAt P I s = some (im, args, d)) :
    impAt P' I t = some (im, args, d) ∧ t = { s with clock := t.clock } := by
  obtain ⟨_, u, hH, _, hA⟩ := hR
  obtain ⟨fn, g, hf, hc', -⟩ := impAt_eq_some.1 hi
  have hu := Branch.hops_zero hH hf hc' (.inr ⟨_, _, _, rfl⟩); subst u
  obtain ⟨fn', hf', hok⟩ := hc.fn _ _ hf
  obtain ⟨hc'', hcl, -⟩ := Branch.same_rw hok hc' (.inr ⟨_, _, _, rfl⟩)
  have ht := Branch.agree_eq hA (by simpa [RegAlloc.Branch.clean] using hcl)
  refine ⟨?_, ht⟩
  rw [ht]; unfold impAt at hi ⊢; rw [hf] at hi; rw [hf']; simpa [hc', hc''] using hi

/-- The branch pass keeps the block state: a related state at a call is the source state up to its
clock, so it calls the same import. -/
theorem Branch.keeps {P P' : Lin.Prog} {FS : Array (Array (List RegAlloc.Branch.Fact))}
    (hc : RegAlloc.Branch.Checked P P' FS) (I : ImpMap) :
    (Branch.osim (costModel := costModel) hc I).KeepsBlocks where
  blocks := fun ⟨_, _, hH, _, hA⟩ => hA.blocks.trans (by rw [hH.same])
  stack := fun hR _ hi hi' => by
    obtain ⟨hit, -⟩ := Branch.callSame hc hR hi
    exact impAt_same hit hi'
  lends := fun hR _ hi hi' hl => by
    obtain ⟨hit, ht⟩ := Branch.callSame hc hR hi
    exact impAt_lends hit hi' (by rw [ht]) (by rw [ht]) hl

/-- The entry copies keep the block state, and related states call the same import. -/
theorem EntryCopy.keeps (cp : Nat → List Nat) (zs : List (List Nat)) (P : Lin.Prog) (I : ImpMap) :
    (EntryCopy.osim (costModel := costModel) cp zs P I).KeepsBlocks where
  blocks h := h.blocks
  stack h _ hi hi' := by rw [EntryCopy.impAt_rel h] at hi'; exact impAt_same hi hi'
  lends h _ hi hi' hl := by rw [EntryCopy.impAt_rel h] at hi'; exact impAt_lends hi hi' h.frame h.blocks hl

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
  lends := fun {s t im args d im' args' d'} hR hw hi hi' hl => by
    replace hR : RegAlloc.Rel P maps s t := hR.resolve_right fun h => by rw [h.1] at hw; cases hw
    obtain ⟨fn, g, hf, hci, hg⟩ := impAt_eq_some.1 hi
    obtain ⟨fn', a', d₀, hf', hci', ha, -⟩ := Alloc.call_target hc hf hci
    obtain ⟨fn₂, g₂, hf₂, hc₂, hg₂⟩ := impAt_eq_some.1 hi'
    rw [hR.fn, hf'] at hf₂; cases hf₂
    rw [hR.pc, hci'] at hc₂; cases hc₂
    -- the moved import is lent the same ranges on the moved words
    obtain ⟨im₂, hg₂', hmv⟩ := hI.some g im hg
    rw [hg₂] at hg₂'; cases hg₂'
    obtain ⟨-, -, -, -, hd, hs⟩ := hmv ⟨fun _ _ => ⟨0, [], 0⟩⟩ _ _ s.mem s.world (RegAlloc.argsOk_agree hR.frame ha)
    rw [hR.blocks]; exact hl.of_eq hd hs

/-! ## The guard carried backwards -/

/-- A run writes no byte of no range. -/
theorem WritesApartWhile.nil {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State} {d : Nat} :
    WritesApartWhile costModel P I oracle s₀ [] d := fun _ _ _ _ _ => ⟨by simp, by simp⟩

/-- The guard that a machine's placement gives implies the plain guard of a run that lends bytes of
its blocks at each call of an import and writes no byte of the ranges `sh`, because those are the
two clauses by which the machine's guard is weaker. -/
theorem OApartSafeWhile.apart {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State}
    {sh : List (UInt64 × Nat)} (hG : OApartSafeWhile costModel P I oracle s₀ sh)
    (hL : CallsLend costModel P I oracle s₀) (hW : ∀ d, WritesApartWhile costModel P I oracle s₀ sh d) :
    OApartWhile costModel P I oracle s₀ :=
  fun n s hr hpre => hG n s hr hpre (fun m x _ hx hw => hL m x hx hw) (hW n)

namespace OSim

variable {P P' : Lin.Prog} {I I' : ImpMap} {oracle : Oracle}

/-- Each call of an import that the open run of `P'` from `t₀` makes in a running world in its first
`N` steps is related to a call of an import that the open run of `P` from `s₀` makes in a running
world in its first `k` steps (proof-only). -/
def Matched (L : OSim costModel P P' I I') (oracle : Oracle) (s₀ t₀ : Lin.State) (k N : Nat) : Prop :=
  ∀ m < N, ∀ u im' args' d', (osem costModel P' I').run oracle t₀ m = some u → u.world.halted = false →
    impAt P' I' u = some (im', args', d') →
    ∃ j < k, ∃ x im args d, (osem costModel P I).run oracle s₀ j = some x ∧ x.world.halted = false ∧
      impAt P I x = some (im, args, d) ∧ L.R x u

/-- Under a refinement that keeps the block state, the matched calls of `P'` lend bytes of their
blocks when the calls of `P` in the first `k` steps do. -/
theorem Matched.lends {L : OSim costModel P P' I I'} (K : L.KeepsBlocks) {s₀ t₀ : Lin.State} {k N : Nat}
    (hM : L.Matched oracle s₀ t₀ k N)
    (hL : ∀ j x, j < k → (osem costModel P I).run oracle s₀ j = some x → x.world.halted = false → LendsAt P I x) :
    ∀ m u, m < N → (osem costModel P' I').run oracle t₀ m = some u → u.world.halted = false →
      LendsAt P' I' u := fun m u hm hu huw im' args' d' hi' => by
  obtain ⟨j, hj, x, im, args, d, hx, hxw, hi, hR⟩ := hM m hm u im' args' d' hu huw hi'
  exact K.lends hR hxw hi hi' (hL j x hj hx hxw im args d hi)

/-- `OSim.follow` for a run of `P` whose calls of imports meet their preconditions before its end
only: the state the run of `P` reaches is related to one that the run of `P'` reaches, whose calls
of imports before it meet theirs and are matched by calls of `P` before its end. -/
theorem followUpTo (L : OSim costModel P P' I I') {s₀ t₀ : Lin.State} (h₀ : L.R s₀ t₀) :
    ∀ (k : Nat) {s : Lin.State}, (osem costModel P I).run oracle s₀ k = some s →
      (∀ m x im args d, m < k → (osem costModel P I).run oracle s₀ m = some x →
        x.world.halted = false → impAt P I x = some (im, args, d) →
        im.pre oracle (args.map (Operand.eval x.frame)) x.mem x.world) →
      ∃ t N, (osem costModel P' I').run oracle t₀ N = some t ∧ L.R s t ∧
        Covered costModel P' I' oracle t₀ N ∧ L.Matched oracle s₀ t₀ k N
  | 0, s, h, _ => by
    cases h
    exact ⟨t₀, 0, rfl, h₀, fun m hm => absurd hm (Nat.not_lt_zero _), fun m hm => absurd hm (Nat.not_lt_zero _)⟩
  | k + 1, s', h, hC => by
    rw [Sem.run_succ_right] at h
    cases hk : (osem costModel P I).run oracle s₀ k with
    | none => rw [hk] at h; cases h
    | some s =>
      rw [hk] at h
      change ostep costModel P I oracle s = some s' at h
      obtain ⟨t, N, hr, hR, hcov, hM⟩ := followUpTo L h₀ k hk fun m x im args d hm => hC m x im args d (by omega)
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
          refine ⟨_, N + 1, by rw [Sem.run_add_of hr]; exact Sem.run_one hto, hR' hpk, ?_, ?_⟩
          · intro m hm u im₂ args₂ d₂ hu huw hiu
            rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
            · exact hcov m hm u im₂ args₂ d₂ hu huw hiu
            · rw [hr] at hu; cases hu
              rw [hi'] at hiu; cases hiu
              exact hp hpk
          · -- the new call is matched by the source's call at step `k`
            intro m hm u im₂ args₂ d₂ hu huw hiu
            rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
            · obtain ⟨j, hj, H⟩ := hM m hm u im₂ args₂ d₂ hu huw hiu
              exact ⟨j, by omega, H⟩
            · rw [hr] at hu; cases hu
              exact ⟨k, Nat.lt_succ_self k, s, im, args, d, hk, hw, hi, hR⟩
        | none =>
          -- any other step: a quiet run of `P'`
          rw [ostep_of_quiet (fun _ => hi)] at h
          obtain ⟨t', n, hr', hq, hR', -⟩ := L.step hR hw hi h
          -- the quiet run makes no call
          have hnew : ∀ m, N ≤ m → m < N + n → ∀ u, (osem costModel P' I').run oracle t₀ m = some u →
              u.world.halted = false → impAt P' I' u = none := fun m h1 h2 u hu huw => by
            obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h1
            rw [Sem.run_add_of hr] at hu
            exact hq e (by omega) u hu huw
          refine ⟨t', N + n, by rw [Sem.run_add_of hr]; exact hr', hR', fun m hm u im₂ args₂ d₂ hu huw hiu => ?_,
            fun m hm u im₂ args₂ d₂ hu huw hiu => ?_⟩
          · by_cases hlt : m < N
            · exact hcov m hlt u im₂ args₂ d₂ hu huw hiu
            · rw [hnew m (by omega) hm u hu huw] at hiu; cases hiu
          · by_cases hlt : m < N
            · obtain ⟨j, hj, H⟩ := hM m hlt u im₂ args₂ d₂ hu huw hiu
              exact ⟨j, by omega, H⟩
            · rw [hnew m (by omega) hm u hu huw] at hiu; cases hiu
      · -- a halted state stutters
        simp [ostep, hw] at h; subst h
        exact ⟨t, N, hr, hR, hcov, fun m hm u im₂ args₂ d₂ hu huw hiu => by
          obtain ⟨j, hj, H⟩ := hM m hm u im₂ args₂ d₂ hu huw hiu
          exact ⟨j, by omega, H⟩⟩

/-- A refinement that keeps the block state carries the guard `OApartSafeWhile` with no ranges
from a state of `P'` back to a related state of `P`. A state of the run of `P` whose earlier calls of
imports meet their preconditions and lend bytes of their blocks is related to a state of the run of
`P'` whose earlier calls meet theirs (`followUpTo`) and lend bytes of theirs, because each is
matched by a call of `P` (`Matched.lends`), so the guard holds there; the two states have the same
blocks, and a call of an import of `P` there is matched by one of `P'` whose stack is no smaller. -/
theorem apartBack (L : OSim costModel P P' I I') (K : L.KeepsBlocks) {s₀ t₀ : Lin.State}
    (h₀ : L.R s₀ t₀) (hA : OApartSafeWhile costModel P' I' oracle t₀ []) :
    OApartSafeWhile costModel P I oracle s₀ [] := by
  intro n s hs hpre hlend _
  obtain ⟨t, N, ht, hR, hcov, hM⟩ := L.followUpTo h₀ n hs hpre
  have hG := hA N t ht (fun m x im args d hm hx hxw hix => hcov m hm x im args d hx hxw hix)
    (hM.lends K hlend) WritesApartWhile.nil
  refine ⟨K.blocks hR ▸ hG.1, fun hw im args d hi data hd => ?_⟩
  obtain ⟨im', args', d', hi', -⟩ := L.call (oracle := oracle) hR hw hi
  have hp := hG.2 (by rw [L.world hR]; exact hw) im' args' d' hi' data
    (Nat.le_trans hd (K.stack hR hw hi hi'))
  rwa [K.blocks hR] at hp

/-- From related states, a refinement that keeps the block state carries the lending of the calls
of imports forward over a run that starts with a quiet run of `P'` and ends: when the open call of
`P` ends and its calls of imports meet their preconditions and lend bytes of their blocks, the calls
of `P'` lend bytes of theirs. Up to the end each call of `P'` is matched by a call of `P`
(`followUpTo`), and after it the run of `P'` stays where it stopped. -/
theorem callsLend_pre (L : OSim costModel P P' I I') (K : L.KeepsBlocks) {g g' : Nat} {f f' : Frame}
    {h : Heap} {w : World} {b : Blocks} {o : Outcome} {clk n₀ : Nat} {t₁ : Lin.State}
    (hpre : (osem costModel P' I').run oracle (linEntry g' f' h w b) n₀ = some t₁)
    (hq : Quiet costModel P' I' oracle (linEntry g' f' h w b) n₀)
    (h₀ : L.R (linEntry g f h w b) t₁)
    (hret : OReturns costModel P I oracle g f h w b o clk)
    (hC : CallsMeet costModel P I oracle (linEntry g f h w b))
    (hL : CallsLend costModel P I oracle (linEntry g f h w b)) :
    CallsLend costModel P' I' oracle (linEntry g' f' h w b) := by
  obtain ⟨n, s, hr, -, -, -, hend⟩ := hret
  obtain ⟨t, N, hr', hR, -, hM⟩ := L.followUpTo h₀ n hr fun m x im args d _ hx hxw hix => hC m x im args d hx hxw hix
  have hft : OFinal P' t := L.final hR (hend.imp _root_.id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩)
  intro m u hu huw im args d hiu
  -- the quiet start calls no import
  by_cases hm0 : m < n₀
  · rw [hq m hm0 u hu huw] at hiu; cases hiu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm0)
  rw [Sem.run_add_of hpre] at hu
  by_cases hlt : m < N
  · exact hM.lends K (fun j x _ hx hxw => hL j x hx hxw) m u hlt hu huw im args d hiu
  · -- past the end the run of `P'` stays at a state where it stops, which calls no import
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Sem.run_add_of hr'] at hu
    obtain rfl := orun_from_final hft hu
    rcases hft with hh | ⟨fn, -, hf, hi⟩
    · rw [hh] at huw; cases huw
    · simp [impAt, hf, hi] at hiu

end OSim

/-- The guard `OApartSafeWhile` from a state whose run writes no byte of the ranges `sh` holds with
no ranges after a quiet run from it, because the quiet run calls no import. -/
theorem OApartSafeWhile.of_quiet {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {t₀ t₁ : Lin.State} {a : Nat}
    {sh : List (UInt64 × Nat)} (hr : (osem costModel P I).run oracle t₀ a = some t₁)
    (hq : Quiet costModel P I oracle t₀ a) (hA : OApartSafeWhile costModel P I oracle t₀ sh)
    (hW : ∀ d, WritesApartWhile costModel P I oracle t₀ sh d) : OApartSafeWhile costModel P I oracle t₁ [] := by
  intro n s hs hpre hlend _
  refine hA (a + n) s (by rw [Sem.run_add_of hr]; exact hs) (fun m x im args d hm hx hxw hix => ?_)
    (fun m x hm hx hxw im args d hix => ?_) (hW _)
  all_goals
    by_cases hlt : m < a
    · rw [hq m hlt x hx hxw] at hix; cases hix
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
    rw [Sem.run_add_of hr] at hx
  · exact hpre e x im args d (by omega) hx hxw hix
  · exact hlend e x (by omega) hx hxw im args d hix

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

/-- The open run of a halted entry makes no call of an import in a running world, so it lends
bytes of its blocks at every call. -/
theorem callsLend_halted {P : Lin.Prog} {I : ImpMap} {oracle : Oracle} {g : Nat} {f : Frame} {h : Heap}
    {w : World} {b : Blocks} (hw : w.halted = true) : CallsLend costModel P I oracle (linEntry g f h w b) :=
  fun n s hs hsw => by
    rw [ostep_run_halted (by simpa [linEntry] using hw) n] at hs; cases hs
    simp [linEntry, hw] at hsw

/-- The passes keep one open call of a function of a compiled module. Let the imports `I'` of the
allocated view be the imports `I` of the view before the passes moved to the allocation's entry
maps, with stacks no smaller, and let the frame `f` agree with the frame `G` under function `g`'s
entry map, where `G` is zero in each slot that `g` zeroes at its entry. When the open call of `g`
before the passes from `G` ends and every call of an import that it makes meets the import's
precondition and lends bytes of its blocks, then the open call of `g` in the allocated view from
`f`, with the same heap, world and blocks, ends with the same outcome, after ticks worth no more,
and every call of an import that it makes meets the import's precondition and lends bytes of its
blocks too. A halted world stops both calls at their entry; otherwise `Part.passesEntry` gives the
related states. -/
theorem Part.allocCall {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {G f : Frame}
    {h : Heap} {w : World} {b : Blocks} {o : Outcome} {clk : Nat} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (hp : P.passes.p ≠ []) (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) G f)
    (hz : ∀ y ∈ P.zerosAt.getD g [], G y = 0)
    (hret : OReturns costModel P.viewPre I oracle g G h w b o clk)
    (hmeet : CallsMeet costModel P.viewPre I oracle (linEntry g G h w b))
    (hlend : CallsLend costModel P.viewPre I oracle (linEntry g G h w b)) :
    ∃ clk', clk' ≤ clk ∧ OReturns costModel (viewP P.out P.passes) I' oracle g f h w b o clk' ∧
      CallsMeet costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) ∧
      CallsLend costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) := by
  cases hw : w.halted
  case true =>
    obtain ⟨h₁, h₂⟩ := oreturns_halted (P' := viewP P.out P.passes) (I' := I') (g' := g) (f' := f) hw hret
    exact ⟨clk, Nat.le_refl _, h₁, h₂, callsLend_halted hw⟩
  obtain ⟨L, t, n, K, hr, hq, hc, h₀⟩ := Part.passesEntry (oracle := oracle) (b := b) hC hp hlen hI hS hA hz hw
  obtain ⟨clk', hle, hO⟩ := L.oreturns_pre hr hc h₀ hret hmeet
  exact ⟨clk', hle, hO, L.callsMeet_pre hr hq h₀ hret hmeet, L.callsLend_pre K hr hq h₀ hret hmeet hlend⟩

/-- The guard of the allocated view gives the guard of the view before the passes: under the
hypotheses of `Part.allocCall`, when the open run of `g` in the allocated view from `f` satisfies
`OApartSafeWhile` for the ranges `sh` and writes no byte of them, the open run of `g` before the
passes from `G` satisfies `OApartSafeWhile` with no ranges. A halted world stops the run at its
entry, whose blocks are the same in both; otherwise `OSim.apartBack` carries the guard from the
state that `Part.passesEntry` relates to the entry, past the quiet entry instructions
(`OApartSafeWhile.of_quiet`). -/
theorem Part.apartPre {P : Part} {I I' : List Imp} {g : Nat} {oracle : Oracle} {G f : Frame}
    {h : Heap} {w : World} {b : Blocks} {sh : List (UInt64 × Nat)} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (hp : P.passes.p ≠ []) (hlen : I.length = P.base) (hI : Alloc.ImpsMoved P.viewPre P.passes.maps I I')
    (hS : ∀ g im im', Imp.ofList I g = some im → Imp.ofList I' g = some im' → im.stack ≤ im'.stack)
    (hA : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps g 0) G f)
    (hz : ∀ y ∈ P.zerosAt.getD g [], G y = 0)
    (hG : OApartSafeWhile costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) sh)
    (hW : ∀ d, WritesApartWhile costModel (viewP P.out P.passes) I' oracle (linEntry g f h w b) sh d) :
    OApartSafeWhile costModel P.viewPre I oracle (linEntry g G h w b) [] := by
  cases hw : w.halted
  case true =>
    -- both runs stay at their entries, which have the same blocks
    have h0 := hG 0 _ rfl (fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
      (fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)) (hW 0)
    intro n s hs _ _ _
    rw [ostep_run_halted (by simpa [linEntry] using hw) n] at hs; cases hs
    exact ⟨h0.1, fun hw' => by simp [linEntry, hw] at hw'⟩
  obtain ⟨L, t, n, K, hr, hq, -, h₀⟩ := Part.passesEntry (oracle := oracle) (b := b) hC hp hlen hI hS hA hz hw
  exact L.apartBack K h₀ (OApartSafeWhile.of_quiet hr hq hG hW)

end Millipede.Comp.X64
