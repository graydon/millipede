module

public import Millipede.Compile.BorrowSoundInv

/-!
# A good visit keeps the guarantee

`cvisits` lists exactly the visits of a run, `mem_fnCVisits`, and a good visit keeps the
borrow checker's guarantee, `good_sound`. Together they give `statement_of_preserved`, which
proves `Borrow.NoAlias.Statement` from `Borrow.NoAlias.Preserved`.

At a call, every argument variable is live, so two that hold conflicting references are linked
by a loan, which the checker refuses to pass (`GoodCall.not_linked`), and one variable passed
twice is refused when its type is exclusive (`GoodCall.pair_ok`).
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## `cvisits` follows `visits` -/

theorem visitIterate_map {α β : Type} (φ : α → β) (visitBody : Nat → State → List α)
    (body : Nat → State → Option Outcome) :
    ∀ count counter st, (visitIterate visitBody body count counter st).map φ =
      visitIterate (fun i s => (visitBody i s).map φ) body count counter st
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [visitIterate, List.map_append]
    split <;> simp [visitIterate_map φ visitBody body count]

mutual
theorem cvisits_map (ctx : Ctx) :
    ∀ (g : Ghost) (e : Exp) (st : State), (cvisits ctx g e st).map (·.visit) = visits ctx e st
  | _, .atom _, _ | _, .bin .., _ | _, .checked .., _ | _, .un .., _ | _, .read _, _
  | _, .borrow .., _ | _, .borrow2 .., _ | _, .slice .., _ | _, .len _, _ | _, .mk .., _
  | _, .ctor .., _ | _, .call .., _ | _, .brk, _ | _, .cont, _ | _, .ret _, _ => by
    simp [cvisits, visits]
  | g, .letIn ty bound body, st => by
    simp only [cvisits, visits, List.map_cons, List.map_append, cvisits_map ctx _ bound]
    split <;> simp_all [cvisits_map ctx _ body]
  | g, .assign p rhs, st => by simp [cvisits, visits, cvisits_map ctx _ rhs]
  | g, .seq first second, st => by
    simp only [cvisits, visits, List.map_cons, List.map_append, cvisits_map ctx _ first]
    split <;> simp_all [cvisits_map ctx _ second]
  | g, .ite cond a b, st => by
    simp only [cvisits, visits, List.map_cons]
    split <;> simp_all [cvisits_map ctx _ a, cvisits_map ctx _ b]
  | g, .matchEnum scrut arms, st => by
    simp only [cvisits, visits, List.map_cons]
    split <;> (try split) <;> simp_all [cvisitArm_map ctx _ arms]
  | g, .switch scrut cases arms dflt, st => by
    simp only [cvisits, visits, List.map_cons]
    split <;> (try split) <;> simp_all [cvisitArm_map ctx _ arms, cvisits_map ctx _ dflt]
  | g, .loop ty lo hi limit body, st => by
    simp only [cvisits, visits, List.map_cons]
    split <;> (try split) <;> simp_all [visitIterate_map, cvisits_map ctx _ body] <;> (intro; omega)
theorem cvisitArm_map (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      (cvisitArm ctx armGhost arms k st).map (·.visit) = visitArm ctx arms k st
  | _, .nil, _, _ => by simp [cvisitArm, visitArm]
  | armGhost, .cons arm rest, k, st => by
    cases k <;> simp [cvisitArm, visitArm, cvisits_map ctx _ arm, cvisitArm_map ctx _ rest]
end

/-- Every visit of a run of a function is the visit of one of its visits with the checker's
state. -/
theorem mem_fnCVisits (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) (visit : Visit) (h : visit ∈ fnVisits ctx f args world) :
    ∃ cv ∈ fnCVisits ctx callable f args world, cv.visit = visit := by
  unfold fnVisits at h
  unfold fnCVisits
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at h
  | some entry =>
    simpa [hentry, ← cvisits_map ctx (Ghost.entry ctx.width callable f entry.targets.length)]
      using h

/-! ## The checks at a call -/

/-- A loop over a list whose body never stops it early succeeds only when its body succeeds
on every element. -/
theorem forIn_ok {α : Type} {xs : List α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (h : forIn xs PUnit.unit f = .ok PUnit.unit)
    (hf : ∀ x, f x PUnit.unit ≠ .ok (.done PUnit.unit)) :
    ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    rcases hx : f x PUnit.unit with _ | _ | _ <;> simp_all [bind, Except.bind]

/-- An access that the checker accepts conflicts with no loan of a live holder other than the
place's root on an overlapping place of the root, unless the loan is shared and the access is a
read. -/
theorem access_ok {ctx : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {p : Place} (h : access ctx loans live write p = .ok ()) :
    ∀ loan ∈ loans, (live.contains loan.holder && loan.holder != (rootPath ctx p).1 &&
      loan.target.root == (rootPath ctx p).1 && overlap loan.target.path (rootPath ctx p).2 &&
      (loan.target.exclusive || write)) = false := by
  unfold access at h
  generalize rootPath ctx p = rp at h ⊢
  simp only [bind, Except.bind] at h
  split at h; · cases h
  intro loan hl
  have := forIn_ok ‹_› (fun x => by split <;> simp [throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure]) loan hl
  revert this
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- An access to a variable that the checker accepts conflicts with no live loan on that
variable of another holder, unless the loan is shared and the access is a read. -/
theorem access_var_ok {ctx : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {idx : Nat} (h : access ctx loans live write (.var idx) = .ok ()) :
    ∀ loan ∈ loans, live.contains loan.holder = true → loan.holder ≠ level ctx idx →
      loan.target.root = level ctx idx → (loan.target.exclusive || write) = false := by
  intro loan hl hlive hne hroot
  have := access_ok h loan hl
  have hover : ∀ path, overlap path [] = true := by intro path; cases path <;> simp [overlap]
  simp_all [rootPath]

/-- A sequence of two steps succeeds only when the first does. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- An atom the types accept as of type `t` has type `t`. -/
theorem expectAtom_ok {ctx : Check.Ctx} {a : Atom} {t : Ty} {what : String} {u : Unit}
    (h : Check.expectAtom ctx a t what = .ok u) : Check.atomTy ctx a = .ok t := by
  simp only [Check.expectAtom, bind, Except.bind] at h
  split at h <;> (try split at h) <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- The arguments of a call the types accept have their parameters' types. -/
theorem checkArgs_ok {ctx : Check.Ctx} :
    ∀ {tys : List Ty} {args : List Atom}, Check.checkArgs ctx tys args = .ok () →
      tys.length = args.length ∧ ∀ p ∈ tys.zip args, Check.atomTy ctx p.2 = .ok p.1
  | [], [], _ => by simp
  | t :: ts, a :: as, h => by
    obtain ⟨_, hexp, h⟩ := bind_eq_ok h
    have hrest := checkArgs_ok h
    simp only [List.length_cons, hrest.1, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨trivial, expectAtom_ok hexp, hrest.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Check.checkArgs] at h

/-- A call the types accept passes arguments of its parameters' types. -/
theorem typeOf_call_ok {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok t) :
    Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  (repeat' split at h) <;> cases h <;> rename_i hc <;> exact hc

/-- A call the checker accepts passes no exclusive variable twice. -/
theorem distinctExclusive_ok {ctx : Check.Ctx} {args : List Atom}
    (h : distinctExclusive ctx args = .ok ()) :
    ∀ idx ∈ args.filterMap atomVar, ((varTy ctx idx).map Ty.isExclusive).getD false = true →
      (args.filterMap atomVar).count idx ≤ 1 := by
  intro idx hidx hex
  simp only [distinctExclusive, bind, Except.bind] at h
  split at h; · cases h
  have := forIn_ok ‹_› (fun x => by split <;> simp [throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure]) idx hidx
  revert this
  split <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- A call the checker accepts passes no variable twice when it is exclusive, and passes each
argument with an access that conflicts with no live loan. -/
theorem borrowExp_call_ok {ctx : Check.Ctx} {loans : List Loan} {liveAfter : List Nat}
    {callee : Callee} {sig : Sig} {args : List Atom} {targets : List Target}
    (h : borrowExp ctx loans liveAfter (.call callee sig args) = .ok targets) :
    distinctExclusive ctx args = .ok () ∧ ∀ p ∈ args.zip sig.params,
      accessArg ctx loans (liveAfter ++ atomLevels ctx args) p.2 p.1 = .ok () := by
  simp only [borrowExp] at h
  obtain ⟨⟨⟩, hd, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟩, hfor, _⟩ := bind_eq_ok h
  refine ⟨hd, fun p hp => ?_⟩
  have := forIn_ok hfor (fun x hx => by
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx; simp [pure, Except.pure] at hx) p hp
  obtain ⟨⟨⟩, hw, _⟩ := bind_eq_ok this
  exact hw

/-! ## No two arguments of a good call conflict -/

/-- Two spans that overlap touch. -/
theorem Span.touches_of_overlaps {a b : Span} (h : a.overlaps b = true) : a.touches b = true := by
  have below : ∀ x y : Span, x.meetBelow y = true → x.touchBelow y = true := by
    intro x y hxy
    unfold Span.meetBelow Span.meetAtPath at hxy
    unfold Span.touchBelow Span.touchAtPath
    split at hxy <;> rename_i hd <;> simp only [hd] <;> (try split at hxy) <;> simp_all
  simp only [Span.overlaps, Span.touches, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  grind

/-- `apart` says that a list is pairwise apart. -/
theorem apart_iff (spans : List (Span × Bool)) :
    apart spans = true ↔
      spans.Pairwise fun a b => (!(a.2 || b.2) || !a.1.overlaps b.1) = true := by
  induction spans <;> simp_all [apart]

/-- The span an argument passes, with whether its parameter is exclusive, given its parameter's
type and the atom passed. -/
def argSpan (width : Width) (cells : List Val) (p : Ty × Atom) : Option (Span × Bool) :=
  if p.1.isByRef then ((p.2.eval width cells).bind Span.ofVal).map (·, p.1.isExclusive) else none

theorem argSpans_eq (width : Width) (cells : List Val) :
    ∀ (tys : List Ty) (args : List Atom) (vals : List Val),
      args.mapM (Atom.eval width cells) = some vals →
      argSpans tys vals = (tys.zip args).filterMap (argSpan width cells)
  | [], _, _, _ => by cases ‹List Val› <;> simp [argSpans]
  | _ :: _, [], vals, h => by simp at h; subst h; simp [argSpans]
  | ty :: tys, a :: args, vals, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp only [argSpans, List.zip_cons_cons, List.filterMap_cons, argSpan, hv, Option.bind_some,
      argSpans_eq width cells tys args vs hvs]
    split <;> cases Span.ofVal v <;> simp_all

/-- The references a reference or slice value holds are itself. -/
theorem held_of_ofVal {v : Val} {span : Span} (h : Span.ofVal v = some span) :
    held v = [⟨[], span⟩] := by
  cases v <;> simp_all [Span.ofVal, held]

/-- The cell of the variable with index `idx` is at its level above the base. -/
theorem cellAt_var {g : Ghost} {st : State} {idx : Nat}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hidx : idx < g.ctx.vars.length) :
    st.cellAt (g.base + level g.ctx idx) = st.cells[idx]? := by
  unfold State.cellAt level
  grind

theorem mem_heldAt {g : Ghost} {st : State} {h : Nat} {v : Val} {x : Held}
    (hh : h < g.ctx.vars.length) (hv : st.cellAt (g.base + h) = some v) (hx : x ∈ held v) :
    (h, x) ∈ g.heldAt st := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range]
  exact ⟨h, hh, by simp [hv, hx]⟩

theorem atomTy_var {ctx : Check.Ctx} {idx : Nat} {t : Ty}
    (h : Check.atomTy ctx (.var idx) = .ok t) : ∃ v, ctx.vars[idx]? = some v ∧ v.ty = t := by
  simp only [Check.atomTy, Check.Ctx.var] at h
  cases hv : ctx.vars[idx]? with
  | none => simp [hv, bind, Except.bind] at h
  | some v => simp_all [bind, Except.bind, pure, Except.pure]

theorem mem_zip_swap {α β : Type} :
    ∀ {l1 : List α} {l2 : List β} {a : α} {b : β}, (a, b) ∈ l1.zip l2 → (b, a) ∈ l2.zip l1
  | _ :: _, _ :: _, _, _, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    exact h.imp (fun h => ⟨h.2, h.1⟩) mem_zip_swap
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-- A call visit that is good, taken apart. This is proof-only evidence. -/
structure GoodCall (g : Ghost) (st : State) (sig : Sig) (args : List Atom) : Prop where
  /-- the invariant, with the live variables of the call -/
  inv : g.inv (g.liveAfter ++ atomLevels g.ctx args) st = true
  /-- the arguments have the parameters' types -/
  typed : Check.checkArgs g.ctx sig.params args = .ok ()
  /-- no exclusive variable is passed twice -/
  distinct : distinctExclusive g.ctx args = .ok ()
  /-- each argument is passed with an access that conflicts with no live loan -/
  access : ∀ p ∈ args.zip sig.params,
    accessArg g.ctx g.loans (g.liveAfter ++ atomLevels g.ctx args) p.2 p.1 = .ok ()

/-- An argument that passes a span is a variable whose cell holds a reference or slice. -/
theorem argSpan_var {width : Width} {cells : List Val} {t : Ty} {a : Atom} {b : Span × Bool}
    (h : b ∈ argSpan width cells (t, a)) :
    ∃ idx v, a = .var idx ∧ cells[idx]? = some v ∧ Span.ofVal v = some b.1 ∧
      b.2 = t.isExclusive ∧ t.isByRef = true := by
  simp only [argSpan] at h
  split at h
  · cases a with
    | var idx =>
      simp only [Atom.eval, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨s, ⟨v, hv, hs⟩, rfl⟩ := h
      exact ⟨idx, v, rfl, hv, hs, rfl, ‹_›⟩
    | lit ty value => simp only [Atom.eval] at h; split at h <;> simp [Span.ofVal] at h
    | unit => simp [Atom.eval, Span.ofVal] at h
  · simp at h

theorem Ghost.varTy_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) : g.varTy (level g.ctx idx) = some var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  simp only [Ghost.varTy, level]
  grind

theorem exclusiveAt_var {g : Ghost} {idx : Nat} {var : Check.Var} {span : Span}
    (hvar : g.ctx.vars[idx]? = some var) (hby : var.ty.isByRef = true) :
    g.exclusiveAt (level g.ctx idx) ⟨[], span⟩ = var.ty.isExclusive := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_level hvar]
  cases h : var.ty <;> simp_all [slotExclusive, Ty.isExclusive, Ty.isByRef]

theorem mem_atomLevels {ctx : Check.Ctx} {args : List Atom} {idx : Nat}
    (h : Atom.var idx ∈ args) : level ctx idx ∈ atomLevels ctx args :=
  List.mem_filterMap.mpr ⟨.var idx, h, rfl⟩

/-- An argument variable has no loan on another argument variable passed for a reference or
slice parameter, because the checker would have refused passing the second. -/
theorem GoodCall.not_linked {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) {x y : Nat} {var' : Check.Var} {span span' : Span}
    {sel : List Nat} (hx : Atom.var x ∈ args)
    (hmem' : (var'.ty, Atom.var y) ∈ sig.params.zip args) (hvar' : g.ctx.vars[y]? = some var')
    (hby' : var'.ty.isByRef = true) (hne : level g.ctx x ≠ level g.ctx y) :
    g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩ = false := by
  have hacc := hc.access (Atom.var y, var'.ty) (mem_zip_swap hmem')
  simp only [accessArg] at hacc
  cases hl : g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩; · rfl
  simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨loan, hloan, ⟨⟨⟨⟨hholder, hroot⟩, _⟩, _⟩, hk⟩⟩ := hl
  have := access_var_ok hacc loan hloan (by simp [hholder, mem_atomLevels hx]) (hholder ▸ hne)
    hroot
  rw [exclusiveAt_var hvar' hby'] at hk
  simp_all

/-- Two arguments of a good call that pass spans do not conflict: they do not overlap or both
are shared. -/
theorem GoodCall.pair_ok {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) (width : Width) :
    ∀ {p q : Ty × Atom}, List.Sublist [p, q] (sig.params.zip args) →
      ∀ b ∈ argSpan width st.cells p, ∀ b' ∈ argSpan width st.cells q,
        (!(b.2 || b'.2) || !b.1.overlaps b'.1) = true := by
  intro ⟨t, a⟩ ⟨t', a'⟩ hsub b hb b' hb'
  obtain ⟨x, v, rfl, hv, hs, hb2, hby⟩ := argSpan_var hb
  obtain ⟨y, v', rfl, hv', hs', hb2', hby'⟩ := argSpan_var hb'
  have hmem : (t, Atom.var x) ∈ sig.params.zip args := hsub.subset (by simp)
  have hmem' : (t', Atom.var y) ∈ sig.params.zip args := hsub.subset (by simp)
  have hxa : Atom.var x ∈ args := (List.of_mem_zip hmem).2
  have hya : Atom.var y ∈ args := (List.of_mem_zip hmem').2
  obtain ⟨hlenTA, htys⟩ := checkArgs_ok hc.typed
  obtain ⟨var, hvar, rfl⟩ := atomTy_var (htys _ hmem)
  obtain ⟨var', hvar', rfl⟩ := atomTy_var (htys _ hmem')
  rw [hb2, hb2']
  by_cases hxy : x = y
  · -- one variable passed twice is passed for one type, which is not exclusive
    subst hxy
    obtain rfl : var = var' := Option.some.inj (hvar.symm.trans hvar')
    cases hex : var.ty.isExclusive; · simp
    have hsub2 := hsub.map Prod.snd
    rw [List.map_snd_zip (by omega)] at hsub2
    have hcount := (hsub2.filterMap atomVar).count_le x
    have hle := distinctExclusive_ok hc.distinct x (List.mem_filterMap.mpr ⟨_, hxa, rfl⟩)
      (by simp [varTy, hvar, hex])
    simp [atomVar] at hcount
    omega
  · -- two variables passed are not linked, so the invariant says that they do not conflict
    have hinv := Ghost.inv_iff.mp hc.inv
    have hx : x < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
    have hy : y < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar').1
    have hne : level g.ctx x ≠ level g.ctx y := by unfold level; omega
    have hpair := hinv.pairs _
      (mem_heldAt (h := level g.ctx x) (x := ⟨[], b.1⟩) (by unfold level; omega)
        (by rw [cellAt_var hinv.len hx]; exact hv) (by simp [held_of_ofVal hs])) _
      (mem_heldAt (h := level g.ctx y) (x := ⟨[], b'.1⟩) (by unfold level; omega)
        (by rw [cellAt_var hinv.len hy]; exact hv') (by simp [held_of_ofVal hs']))
    simp only [Ghost.pairOk, hc.not_linked hxa hmem' hvar' hby' hne,
      hc.not_linked hya hmem hvar hby hne.symm, exclusiveAt_var hvar hby,
      exclusiveAt_var hvar' hby', Bool.or_false, Bool.not_and] at hpair
    cases hov : b.1.overlaps b'.1
    · simp
    · have := Span.touches_of_overlaps hov
      simp_all [mem_atomLevels hxa, mem_atomLevels hya]

/-! ## The guarantee -/

theorem isSome_toOption {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok a => exact ⟨a, rfl⟩

/-- A good visit keeps the borrow checker's guarantee. -/
theorem good_sound (width : Width) (cv : CVisit) (h : cv.good = true) :
    cv.visit.sound width = true := by
  simp only [CVisit.good, Bool.and_eq_true] at h
  obtain ⟨⟨hinv, htyped⟩, hborrow⟩ := h
  simp only [Visit.sound, Bool.and_eq_true]
  refine ⟨(Ghost.inv_iff.mp hinv).down, ?_⟩
  split <;> try rfl
  rename_i callee sig args hexp
  split <;> try rfl
  rename_i vals hvals
  rw [hexp] at hinv htyped hborrow
  obtain ⟨_, htyped⟩ := isSome_toOption htyped
  obtain ⟨_, hborrow⟩ := isSome_toOption hborrow
  have hc : GoodCall cv.ghost cv.visit.state sig args :=
    ⟨by simpa [usedLevels] using hinv, typeOf_call_ok htyped, (borrowExp_call_ok hborrow).1,
      (borrowExp_call_ok hborrow).2⟩
  rw [argSpans_eq width _ _ _ _ hvals, apart_iff, List.pairwise_filterMap,
    List.pairwise_iff_forall_sublist]
  exact hc.pair_ok width

/-- The borrow checker's guarantee holds when every visit of a run of a checked function is
good. -/
theorem statement_of_preserved (h : Preserved) : Statement := by
  intro ctx callable f args world hprem visit hvisit
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ctx callable f args world visit hvisit
  exact good_sound ctx.width cv (h ctx callable f args world hprem cv hcv)

end Millipede.Borrow.NoAlias
