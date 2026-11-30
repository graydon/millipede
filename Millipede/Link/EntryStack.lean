module

public import Millipede.Link.LinkLayout
public import Millipede.Link.EntryStart

@[expose] public section

/-!
# The stack bound of the entry module

A module compiled on its own bounds the stack of each of its functions by its open bound
`needsOpen`, in which a call of an import counts the stack that the import's contract declares,
rounded up to whole words. The contract of a compiled export declares the export's own open bound,
which is a whole number of words and counts the export's return address in its frame, as the
program the modules make together counts it. This module shows that the open bound of every own
function of every module of a link is within the bound of the same function in the linked program,
because every import resolves to an export of a module before it.

The theorem map:
- `callMax_ren_le` compares the deepest callee of a function with that of its renumbered copy.
- `LinkOrder.of_run` shows that the renumbering of a link keeps the order of the modules and of
  each module's own functions.
- `Layout.needsOpen_le` is the bound for every own function of every module, by induction over the
  modules and then over each module's functions, from the two lemmas above.
- `Layout.openBound_le` specializes it to the entry function of the module that holds it.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

variable {D : UInt64} {M : Nat}

/-- The deepest callee of a function's code under the needs `acc` is at most the deepest callee of
its renumbered code under the needs `acc'`, when the need of each callee under `acc` is at most
the need of its renumbered callee under `acc'`. -/
theorem callMax_ren_le {acc acc' : List Nat} {renumbering : Nat → Nat} :
    ∀ code : List Lin.Instr,
      (∀ g args d, Lin.Instr.call g args d ∈ code → acc.getD g 0 ≤ acc'.getD (renumbering g) 0) →
      Lin.callMax acc code ≤ Lin.callMax acc' (code.map (Lin.Instr.ren renumbering))
  | [], _ => Nat.zero_le _
  | i :: is, h => by
    have ih := callMax_ren_le is fun g args d hc => h g args d (List.mem_cons_of_mem _ hc)
    cases i with
    | call g args d =>
      have := h g args d List.mem_cons_self
      simp only [List.map_cons, Lin.Instr.ren, Lin.callMax]
      omega
    | ext => simp only [List.map_cons, Lin.Instr.ren, Lin.callMax]; omega
    | _ => simpa only [List.map_cons, Lin.Instr.ren, Lin.callMax] using ih

/-- The renumbering `renumbering` of the modules `ms` keeps their order (proof-only): an own
function of an earlier module, or an earlier own function of the same module, gets a smaller number.
-/
def LinkOrder (ms : List LinkMod) (renumbering : Nat → Nat → Nat) : Prop :=
  ∀ m P imps m' P' imps' j j', ms[m]? = some (P, imps) → ms[m']? = some (P', imps') →
    j < P.passes.p.length → j' < P'.passes.p.length → (m' < m ∨ (m' = m ∧ j' < j)) →
    renumbering m' (P'.base + j') < renumbering m (P.base + j)

/-- The renumbering of a link of the modules of a run of the module compiles keeps the order of
the modules and of each module's own functions, because module `m`'s own function `j` gets the
number of the functions of the modules before it plus `j`. -/
theorem LinkOrder.of_run {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Mod.Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {parts : List Part}
    (H : PartsOf srcs outs pss parts) : LinkOrder (linkMods D M parts) (linkRen srcs) := by
  -- the module of a link entry and the number of its own function `j`
  have hget : ∀ {m : Nat} {P : Part} {imps : List Export}, (linkMods D M parts)[m]? = some (P, imps) →
      parts[m]? = some P := by
    intro m P imps h
    rw [linkMods_get, Option.map_eq_some_iff] at h
    obtain ⟨P', hP, he⟩ := h
    cases he
    exact hP
  have hown : ∀ {m : Nat} {P : Part}, parts[m]? = some P → ∀ j, linkRen srcs m (P.base + j) =
      offAt Src.len srcs m + j := by
    intro m P hP j
    obtain ⟨hs, ho, hp⟩ := H.get m P hP
    rw [show linkRen srcs m = atM srcs m P.s by simp [linkRen, hs],
      show P.base = P.s.imports.length from (R.run m _ _ _ hs ho hp).base, atM_own]
  intro m P imps m' P' imps' j j' hm hm' hj hj' hlt
  have hP := hget hm
  have hP' := hget hm'
  rw [hown hP, hown hP']
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · -- module `m'` and its functions come before module `m`
    obtain ⟨hs', -, hp'⟩ := H.get m' P' hP'
    have hlen : P'.passes.p.length = P'.s.len := R.lens_p m' _ _ hs' hp'
    have := offAt_mono Src.len srcs (Nat.succ_le_of_lt hlt)
    rw [offAt_succ Src.len hs'] at this
    omega
  · omega

/-- The open bound of each own function of each module of a link is at most the bound of the same
function in the program the modules make together. The modules lie in that program as `Layout`
states, its renumbering keeps their order, every module reads the frame model `frameModel`, imports
one contract per signature, calls only functions before the caller, and has open bounds of whole
words for its own functions.

The proof is by induction over the modules and then over each module's own functions. An own
function's bound is its frame plus its deepest callee's bound, as is its copy's in the program. A
callee that is an own function of the module comes before the caller, so its bound is covered by
the inner induction. A callee that is an import counts the declared stack of an export of an
earlier module `m'` rounded up to whole words; that stack is the export's own open bound, a whole
number of words, which is at most the program's bound by the outer induction. -/
theorem Layout.needsOpen_le {ms : List LinkMod} {Q : Lin.Prog} {renumbering : Nat → Nat → Nat}
    (L : Layout D M ms Q renumbering) (O : LinkOrder ms renumbering) {frameModel : FrameModel}
    (hφ : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.frameModel = frameModel)
    (hshape : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      imps.length = P.base ∧
      CallsDownOpen (viewP P.out P.passes) (imps.map (Export.imp P.k)) ∧
      ∀ j fn, P.passes.p[j]? = some fn → ∃ w,
        (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0 = 8 * (w + 1)) :
    ∀ m P imps, ms[m]? = some (P, imps) → ∀ j, j < P.passes.p.length →
      (needsOpen frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0 ≤
        (Lin.needs frameModel Q.funs).getD (renumbering m (P.base + j)) 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro P imps hm j
  induction j using Nat.strongRecOn with
  | _ j ihj =>
  intro hj
  obtain ⟨hI, hcd, -⟩ := hshape m P imps hm
  have hI' : (imps.map (Export.imp P.k)).length = P.base := by simp [hI]
  obtain ⟨fn, hfn⟩ : ∃ fn, P.passes.p[j]? = some fn := ⟨_, List.getElem?_eq_getElem hj⟩
  have hfv : (viewP P.out P.passes).funs[P.base + j]? = some fn := (viewP_own _ _ _).trans hfn
  -- the open bound and the program's bound, each a frame plus a deepest callee
  have hO := needsOpen_get frameModel (I := imps.map (Export.imp P.k)) (by omega) hfv
  obtain ⟨n, hQf⟩ := L.own m P imps hm j fn hfn
  have hQ := Lin.needs_get frameModel Q.funs _ _ hQf
  simp only [List.getD_eq_getElem?_getD, hO, hQ, Option.getD_some, Lin.fnNeed, Lin.Fn.renN]
  suffices Lin.callMax ((needsOpen frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).take (P.base + j))
      fn.code ≤ Lin.callMax ((Lin.needs frameModel Q.funs).take (renumbering m (P.base + j)))
        (fn.code.map (Lin.Instr.ren (renumbering m))) by omega
  refine callMax_ren_le _ fun g args d hc => ?_
  have hg : g < P.base + j := hcd (P.base + j) fn (by omega) hfv g args d hc
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hg, ite_true]
  rcases Nat.lt_or_ge g P.base with hgb | hgb
  · -- a call of an import: an export of an earlier module, whose declared stack is its open bound,
    -- a whole number of words
    obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨m', P', imps', j', fn', hlt, hm', hj', -, rfl, hπ⟩ := L.imp m P imps hm g e he
    have hj'l : j' < P'.passes.p.length := (List.getElem?_eq_some_iff.1 hj').1
    have hstk := needsOpen_imp frameModel (viewP P.out P.passes)
      (show (imps.map (Export.imp P.k))[g]? = some ((P'.exp D M imps' j' fn').imp P.k) by simp [he])
    have hrec := ihm m' hlt P' imps' hm' j' hj'l
    have hlt' := O m P imps m' P' imps' j j' hm hm' hj hj'l (.inl hlt)
    obtain ⟨w, hw⟩ := (hshape m' P' imps' hm').2.2 j' fn' hj'
    rw [hφ m' P' imps' hm'] at hw
    have hsig : ((P'.exp D M imps' j' fn').imp P.k).stack =
        (needsOpen frameModel (imps'.map (Export.imp P'.k)) (viewP P'.out P'.passes)).getD (P'.base + j') 0 := by
      have e : (P'.exp D M imps' j' fn').sig.stack =
          (needsOpen frameModel (imps'.map (Export.imp P'.k)) (viewP P'.out P'.passes)).getD (P'.base + j') 0 := by
        rw [← hφ m' P' imps' hm']; rfl
      simp only [Export.imp, e, hw]
      omega
    simp only [List.getD_eq_getElem?_getD] at hstk hrec hsig
    rw [hπ, ite_eq_left hlt', hstk, hsig]
    omega
  · -- a call of an own function before the caller
    obtain ⟨j'', rfl⟩ := Nat.exists_eq_add_of_le hgb
    have hlt' := O m P imps m P imps j j'' hm hm hj (by omega) (.inr ⟨rfl, by omega⟩)
    have hrec := ihj j'' (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hrec
    rw [ite_eq_left hlt']
    omega

/-- The open bound of the entry function of the module at position `t` of a link, which holds it,
is at most the bound of the same function in the program the modules make together, under the
hypotheses of `Layout.needsOpen_le`. -/
theorem Layout.openBound_le {ms : List LinkMod} {Q : Lin.Prog} {renumbering : Nat → Nat → Nat}
    (L : Layout D M ms Q renumbering) (O : LinkOrder ms renumbering) {frameModel : FrameModel}
    (hφ : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.frameModel = frameModel)
    (hshape : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) →
      imps.length = P.base ∧
      CallsDownOpen (viewP P.out P.passes) (imps.map (Export.imp P.k)) ∧
      ∀ j fn, P.passes.p[j]? = some fn → ∃ w,
        (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0 = 8 * (w + 1))
    {t : Nat} {T : Part} {imps : List Export} (ht : ms[t]? = some (T, imps))
    (M : ModRun (x64Tgt T.o) T.o T.s T.out T.passes) (htop : T.s.top.isSome = true) (mm : Nat) :
    openBound T.k (Compile.x64C T.o) (T.viewM mm) imps (T.viewM mm).main ≤
      (Lin.needs frameModel Q.funs).getD (renumbering t (T.base + T.s.fns.length)) 0 := by
  obtain ⟨fn, hfn⟩ := Part.top_fn M htop
  have h := L.needsOpen_le O hφ hshape t T imps ht T.s.fns.length
    (List.getElem?_eq_some_iff.1 hfn).1
  rw [← hφ t T imps ht] at h ⊢
  rw [Part.view_main M htop mm]
  exact h

end Millipede.Comp.X64
