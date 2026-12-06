module

public import Millipede.Compile.BorrowSoundInv

/-!
# A good visit keeps the guarantee

This file proves that `cvisits` lists exactly the visits of a run, each with the checker's
state at it, and that a good visit keeps the borrow checker's guarantee. Together they give
`statement_of_preserved`, which proves `Borrow.NoAlias.Statement` from
`Borrow.NoAlias.Preserved`.

At a call, the invariant says that two live variables holding overlapping references, one of
them exclusive, are linked by a loan of one on the other. Every argument variable is live at
the call, and the checker refuses passing a variable on which a live loan conflicts with the
use, so no two such variables are passed. One variable passed twice is refused when its type
is exclusive.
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
    have hb := fun g st => cvisits_map ctx g bound st
    have hd := fun g st => cvisits_map ctx g body st
    simp only [cvisits, visits, List.map_cons, List.map_append, hb]
    split <;> simp_all
  | g, .assign p rhs, st => by
    have hr := fun g st => cvisits_map ctx g rhs st
    simp [cvisits, visits, hr]
  | g, .seq first second, st => by
    have ha := fun g st => cvisits_map ctx g first st
    have hb := fun g st => cvisits_map ctx g second st
    simp only [cvisits, visits, List.map_cons, List.map_append, ha]
    split <;> simp_all
  | g, .ite cond a b, st => by
    have ha := fun g st => cvisits_map ctx g a st
    have hb := fun g st => cvisits_map ctx g b st
    simp only [cvisits, visits, List.map_cons]
    split <;> simp_all
  | g, .matchEnum scrut arms, st => by
    have harms := fun armGhost k st => cvisitArm_map ctx armGhost arms k st
    simp only [cvisits, visits, List.map_cons]
    split
    · split <;> simp_all
    · simp_all
  | g, .switch scrut cases arms dflt, st => by
    have harms := fun armGhost k st => cvisitArm_map ctx armGhost arms k st
    have hd := fun g st => cvisits_map ctx g dflt st
    simp only [cvisits, visits, List.map_cons]
    split
    · split <;> simp_all
    · simp_all
  | g, .loop ty lo hi limit body, st => by
    have hb := fun g st => cvisits_map ctx g body st
    simp only [cvisits, visits, List.map_cons]
    split
    · split
      · simp_all [visitIterate_map]
      · simp_all
        intro
        omega
    · simp_all
theorem cvisitArm_map (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      (cvisitArm ctx armGhost arms k st).map (·.visit) = visitArm ctx arms k st
  | _, .nil, _, _ => by simp [cvisitArm, visitArm]
  | armGhost, .cons arm rest, k, st => by
    have ha := fun g st => cvisits_map ctx g arm st
    have hr := fun armGhost k st => cvisitArm_map ctx armGhost rest k st
    cases k <;> simp [cvisitArm, visitArm, ha, hr]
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
    simp only [hentry] at h ⊢
    rw [← cvisits_map ctx (Ghost.entry ctx.width callable f entry.targets.length)] at h
    simpa using h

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
    simp only [List.forIn_cons] at h
    intro y hy
    cases hx : f x PUnit.unit with
    | error e => simp [hx] at h; cases h
    | ok step =>
      cases step with
      | done b => exact absurd hx (hf x)
      | yield b =>
        simp [hx] at h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ih h y hy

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
  obtain ⟨root, path⟩ := rp
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hfor
    intro loan hl
    have := forIn_ok hfor (by intro x; split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]) loan hl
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
  simp only [Check.typeOf] at h
  repeat' split at h
  all_goals
    obtain ⟨u, hc, _⟩ := bind_eq_ok h
    first
    | (cases u; exact hc)
    | simp [throw, throwThe, MonadExceptOf.throw] at hc

/-- A call the checker accepts passes no exclusive variable twice. -/
theorem distinctExclusive_ok {ctx : Check.Ctx} {args : List Atom}
    (h : distinctExclusive ctx args = .ok ()) :
    ∀ idx ∈ args.filterMap atomVar, ((varTy ctx idx).map Ty.isExclusive).getD false = true →
      (args.filterMap atomVar).count idx ≤ 1 := by
  intro idx hidx hex
  unfold distinctExclusive at h
  simp only [] at h
  obtain ⟨u, hfor, _⟩ := bind_eq_ok h
  cases u
  have := forIn_ok hfor (by
    intro x
    split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind,
      Except.bind]) idx hidx
  revert this
  split
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · rename_i hno
    intro _
    simp only [hex, Bool.true_and, decide_eq_true_eq] at hno
    omega

/-- A call the checker accepts passes no variable twice when it is exclusive, and passes each
argument with an access that conflicts with no live loan. -/
theorem borrowExp_call_ok {ctx : Check.Ctx} {loans : List Loan} {liveAfter : List Nat}
    {callee : Callee} {sig : Sig} {args : List Atom} {targets : List Target}
    (h : borrowExp ctx loans liveAfter (.call callee sig args) = .ok targets) :
    distinctExclusive ctx args = .ok () ∧ ∀ p ∈ args.zip sig.params,
      accessArg ctx loans (liveAfter ++ atomLevels ctx args) p.2 p.1 = .ok () := by
  simp only [borrowExp] at h
  obtain ⟨u, hd, h⟩ := bind_eq_ok h
  obtain ⟨v, hfor, _⟩ := bind_eq_ok h
  refine ⟨by cases u; exact hd, ?_⟩
  intro p hp
  cases v
  have := forIn_ok hfor (by
    intro x
    obtain ⟨a, ty⟩ := x
    intro hx
    obtain ⟨_, _, hx⟩ := bind_eq_ok hx
    simp [pure, Except.pure] at hx) p hp
  revert this
  obtain ⟨a, ty⟩ := p
  simp only
  intro this
  obtain ⟨w, hw, _⟩ := bind_eq_ok this
  cases w
  exact hw

/-! ## No two arguments of a good call conflict -/

/-- Two spans that overlap touch. -/
theorem Span.touches_of_overlaps {a b : Span} (h : a.overlaps b = true) : a.touches b = true := by
  have below : ∀ x y : Span, x.meetBelow y = true → x.touchBelow y = true := by
    intro x y hxy
    unfold Span.meetBelow at hxy
    unfold Span.touchBelow
    split at hxy
    · rename_i hd
      rw [hd]
      unfold Span.meetAtPath at hxy
      unfold Span.touchAtPath
      split at hxy <;> simp_all
    · rename_i i rest hd
      rw [hd]
      simp only [Bool.and_eq_true] at hxy
      exact hxy.1
  simp only [Span.overlaps, Span.touches, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨hr, (⟨hp, hm⟩ | ⟨hp, hm⟩)⟩
  · exact ⟨hr, .inl ⟨hp, below _ _ hm⟩⟩
  · exact ⟨hr, .inr ⟨hp, below _ _ hm⟩⟩



/-- `apart` says that a list is pairwise apart. -/
theorem apart_iff (spans : List (Span × Bool)) :
    apart spans = true ↔
      spans.Pairwise fun a b => (!(a.2 || b.2) || !a.1.overlaps b.1) = true := by
  induction spans with
  | nil => simp [apart]
  | cons x rest ih =>
    simp only [apart, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons, ih]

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
    have ih := argSpans_eq width cells tys args vs hvs
    simp only [argSpans, List.zip_cons_cons, List.filterMap_cons, argSpan, hv, Option.bind_some]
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
  split
  · congr 1
    omega
  · omega

theorem mem_heldAt {g : Ghost} {st : State} {h : Nat} {v : Val} {x : Held}
    (hh : h < g.ctx.vars.length) (hv : st.cellAt (g.base + h) = some v) (hx : x ∈ held v) :
    (h, x) ∈ g.heldAt st := by
  simp only [Ghost.heldAt, List.mem_flatMap, List.mem_range]
  exact ⟨h, hh, by simp [hv, hx]⟩

/-- What the invariant gives at a call: the store's size, that references point down, and that
no two references of live variables conflict without a loan. -/
theorem Ghost.inv_parts {g : Ghost} {live : List Nat} {st : State} (h : g.inv live st = true) :
    st.cells.length = g.base + g.ctx.vars.length ∧ pointsDown st = true ∧
      ∀ a ∈ g.heldAt st, ∀ b ∈ g.heldAt st, g.pairOk live a b = true :=
  have h := Ghost.inv_iff.mp h
  ⟨h.len, h.down, h.pairs⟩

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
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (mem_zip_swap h)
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
  · rename_i hby
    cases a with
    | var idx =>
      simp only [Atom.eval, Option.mem_def, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨s, ⟨v, hv, hs⟩, rfl⟩ := h
      exact ⟨idx, v, rfl, hv, hs, rfl, hby⟩
    | lit ty value =>
      simp only [Atom.eval] at h
      split at h <;> simp [Span.ofVal] at h
    | unit => simp [Atom.eval, Span.ofVal] at h
  · simp at h

theorem exclusiveAt_var {g : Ghost} {idx : Nat} {var : Check.Var} {span : Span}
    (hvar : g.ctx.vars[idx]? = some var) (hby : var.ty.isByRef = true) :
    g.exclusiveAt (level g.ctx idx) ⟨[], span⟩ = var.ty.isExclusive := by
  have hidx : idx < g.ctx.vars.length := by
    rcases List.getElem?_eq_some_iff.mp hvar with ⟨h, _⟩
    exact h
  have hlvl : g.ctx.vars.length - 1 - level g.ctx idx = idx := by unfold level; omega
  have hlt : level g.ctx idx < g.ctx.vars.length := by unfold level; omega
  have hty : g.varTy (level g.ctx idx) = some var.ty := by simp [Ghost.varTy, hlt, hlvl, hvar]
  simp only [Ghost.exclusiveAt, hty]
  cases h : var.ty <;> simp_all [slotExclusive, Ty.isExclusive, Ty.isByRef]

theorem mem_atomLevels {ctx : Check.Ctx} {args : List Atom} {idx : Nat}
    (h : Atom.var idx ∈ args) : level ctx idx ∈ atomLevels ctx args := by
  simp only [atomLevels, List.mem_filterMap]
  exact ⟨.var idx, h, rfl⟩

/-- An argument variable has no loan on another argument variable passed for a reference or
slice parameter, because the checker would have refused passing the second. -/
theorem GoodCall.not_linked {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) {x y : Nat} {t' : Ty} {var' : Check.Var} {span span' : Span}
    {sel : List Nat}
    (hx : Atom.var x ∈ args) (hmem' : (t', Atom.var y) ∈ sig.params.zip args)
    (hvar' : g.ctx.vars[y]? = some var') (hvt' : var'.ty = t') (hby' : t'.isByRef = true)
    (hne : level g.ctx x ≠ level g.ctx y) :
    g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩ = false := by
  have hacc := hc.access (Atom.var y, t') (mem_zip_swap hmem')
  simp only [accessArg] at hacc
  cases hl : g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩
  · rfl
  · exfalso
    simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨loan, hloan, ⟨⟨⟨⟨hholder, hroot⟩, _⟩, _⟩, hk⟩⟩ := hl
    have hlive : (g.liveAfter ++ atomLevels g.ctx args).contains loan.holder = true := by
      simp [hholder, mem_atomLevels hx]
    have := access_var_ok hacc loan hloan hlive (by rw [hholder]; exact hne) hroot
    rw [exclusiveAt_var hvar' (by rw [hvt']; exact hby'), hvt'] at hk
    simp_all

/-- Two arguments of a good call that pass spans do not conflict: they do not overlap or both
are shared. -/
theorem GoodCall.pair_ok {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) (width : Width) :
    ∀ {p q : Ty × Atom}, List.Sublist [p, q] (sig.params.zip args) →
      ∀ b ∈ argSpan width st.cells p, ∀ b' ∈ argSpan width st.cells q,
        (!(b.2 || b'.2) || !b.1.overlaps b'.1) = true := by
  intro p q hsub b hb b' hb'
  obtain ⟨t, a⟩ := p
  obtain ⟨t', a'⟩ := q
  obtain ⟨x, v, rfl, hv, hs, hb2, hby⟩ := argSpan_var hb
  obtain ⟨y, v', rfl, hv', hs', hb2', hby'⟩ := argSpan_var hb'
  have hmem : (t, Atom.var x) ∈ sig.params.zip args := hsub.subset (by simp)
  have hmem' : (t', Atom.var y) ∈ sig.params.zip args := hsub.subset (by simp)
  have hxa : Atom.var x ∈ args := (List.of_mem_zip hmem).2
  have hya : Atom.var y ∈ args := (List.of_mem_zip hmem').2
  obtain ⟨hlenTA, htys⟩ := checkArgs_ok hc.typed
  obtain ⟨var, hvar, hvt⟩ := atomTy_var (htys _ hmem)
  obtain ⟨var', hvar', hvt'⟩ := atomTy_var (htys _ hmem')
  simp only at hvt hvt'
  by_cases hxy : x = y
  · subst hxy
    have htt : t = t' := by
      rw [hvar] at hvar'
      cases hvar'
      rw [← hvt, ← hvt']
    subst htt
    cases hex : t.isExclusive
    · simp [hb2, hb2', hex]
    · exfalso
      have hsub2 : List.Sublist [Atom.var x, Atom.var x] args := by
        have := hsub.map Prod.snd
        rwa [List.map_snd_zip (by omega)] at this
      have hcount := (hsub2.filterMap atomVar).count_le x
      have hin : x ∈ args.filterMap atomVar := List.mem_filterMap.mpr ⟨_, hxa, rfl⟩
      have hle := distinctExclusive_ok hc.distinct x hin (by simp [varTy, hvar, hvt, hex])
      simp [atomVar] at hcount
      omega
  · obtain ⟨hlen, -, hpairs⟩ := Ghost.inv_parts hc.inv
    have hx : x < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
    have hy : y < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar').1
    have hne : level g.ctx x ≠ level g.ctx y := by unfold level; omega
    have hlx : level g.ctx x < g.ctx.vars.length := by unfold level; omega
    have hly : level g.ctx y < g.ctx.vars.length := by unfold level; omega
    have hcx : st.cellAt (g.base + level g.ctx x) = some v := by rw [cellAt_var hlen hx]; exact hv
    have hcy : st.cellAt (g.base + level g.ctx y) = some v' := by
      rw [cellAt_var hlen hy]; exact hv'
    have hheld := mem_heldAt (x := ⟨[], b.1⟩) hlx hcx (by rw [held_of_ofVal hs]; simp)
    have hheld' := mem_heldAt (x := ⟨[], b'.1⟩) hly hcy (by rw [held_of_ofVal hs']; simp)
    have hpair := hpairs _ hheld _ hheld'
    have hl := hc.not_linked hxa hmem' hvar' hvt' hby' hne (sel := []) (span := b.1)
      (span' := b'.1)
    have hl' := hc.not_linked hya hmem hvar hvt hby hne.symm (sel := []) (span := b'.1)
      (span' := b.1)
    have hex := exclusiveAt_var hvar (by rw [hvt]; exact hby) (span := b.1)
    have hex' := exclusiveAt_var hvar' (by rw [hvt']; exact hby') (span := b'.1)
    have hlive : ∀ z, Atom.var z ∈ args →
        (g.liveAfter ++ atomLevels g.ctx args).contains (level g.ctx z) = true := by
      intro z hz
      simp [mem_atomLevels hz]
    simp only [Ghost.pairOk, hl, hl', hex, hex', hvt, hvt', hlive x hxa, hlive y hya,
      Bool.or_false, Bool.not_and] at hpair
    rw [hb2, hb2']
    cases hov : b.1.overlaps b'.1
    · simp_all
    · have htouch := Span.touches_of_overlaps hov
      simp_all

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
  refine ⟨(Ghost.inv_parts hinv).2.1, ?_⟩
  split
  · rename_i callee sig args hexp
    split
    · rename_i vals hvals
      rw [hexp] at hinv htyped hborrow
      obtain ⟨_, htyped⟩ := isSome_toOption htyped
      obtain ⟨_, hborrow⟩ := isSome_toOption hborrow
      have hc : GoodCall cv.ghost cv.visit.state sig args :=
        { inv := by simpa [usedLevels] using hinv
          typed := typeOf_call_ok htyped
          distinct := (borrowExp_call_ok hborrow).1
          access := fun p hp => (borrowExp_call_ok hborrow).2 p hp }
      rw [argSpans_eq width _ _ _ _ hvals, apart_iff, List.pairwise_filterMap,
        List.pairwise_iff_forall_sublist]
      intro p q hsub b hb b' hb'
      exact hc.pair_ok width hsub b hb b' hb'
    · rfl
  · rfl

/-- The borrow checker's guarantee holds when every visit of a run of a checked function is
good. -/
theorem statement_of_preserved (h : Preserved) : Statement := by
  intro ctx callable f args world hprem visit hvisit
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ctx callable f args world visit hvisit
  exact good_sound ctx.width cv (h ctx callable f args world hprem cv hcv)

end Millipede.Borrow.NoAlias
