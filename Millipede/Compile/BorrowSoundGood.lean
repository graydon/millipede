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

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## `cvisits` follows `visits` -/

private theorem visitIterate_map {α β : Type} (φ : α → β) (visitBody : Nat → State → List α)
    (body : Nat → State → Option Outcome) :
    ∀ count counter st,
      (visitIterate visitBody body count counter st).map φ =
        visitIterate (fun i s => (visitBody i s).map φ) body count counter st
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [visitIterate, List.map_append];
    split <;> simp [visitIterate_map φ visitBody body count]

mutual
private theorem cvisits_map (ctx : Ctx) :
    ∀ (g : Ghost) (e : Exp) (st : State), (cvisits ctx g e st).map (·.visit) = visits ctx e st
  | _, .atom _, _ | _, .bin .., _ | _, .checked .., _ | _, .un .., _ | _, .read _, _ | _,
    .borrow .., _ | _, .borrow2 .., _ | _, .slice .., _ | _, .len _, _ | _, .mk .., _ | _, .ctor ..,
    _ | _, .call .., _ | _, .brk, _ | _, .cont, _ | _, .ret _, _ => rfl
  | g, .letIn _ b body, st | g, .seq b body, st => by
    simp only [cvisits, visits];
    split <;> simp_all only [List.map_cons, List.map_append, List.append_nil, cvisits_map ctx]
  | g, .assign _ rhs, st => by simp only [cvisits, visits, List.map_cons, cvisits_map ctx _ rhs]
  | g, .ite _ a b, st => by
    simp only [cvisits, visits];
    split <;> simp_all only [List.map_cons, List.map_nil, cvisits_map ctx]
  | g, .matchEnum _ arms, st | g, .switch _ _ arms _, st => by
    simp only [cvisits, visits]; split <;> simp_all only [List.map_cons, List.map_nil]
    split <;> simp_all only [List.map_nil, cvisitArm_map ctx, cvisits_map ctx]
  | g, .loop _ _ _ _ body, st => by
    simp only [cvisits, visits]; split <;> simp_all only [List.map_cons, List.map_nil]
    split <;> simp_all only [List.map_nil, visitIterate_map, cvisits_map ctx _ body]
private theorem cvisitArm_map (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      (cvisitArm ctx armGhost arms k st).map (·.visit) = visitArm ctx arms k st
  | _, .nil, _, _ => rfl
  | armGhost, .cons arm rest, k, st => by
    cases k <;> simp only [cvisitArm, visitArm, cvisits_map ctx _ arm, cvisitArm_map ctx _ rest]
end

/-- Every visit of a function's run is the visit of one of its visits with the checker's state. -/
public theorem mem_fnCVisits (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World) (visit : Visit) (h : visit ∈ fnVisits ctx f args world) :
    ∃ cv ∈ fnCVisits ctx callable f args world, cv.visit = visit := by
  unfold fnVisits at h; unfold fnCVisits
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at h
  | some entry =>
    simpa [hentry, ← cvisits_map ctx (Ghost.entry ctx.width callable f entry.targets.length)] using
      h

/-! ## The checks at a call -/

/-- A loop whose body never stops it early succeeds only when its body succeeds on each element. -/
private theorem forIn_ok {α : Type} {xs : List α} {f : α → PUnit → Except String (ForInStep PUnit)}
    (h : forIn xs PUnit.unit f = .ok PUnit.unit)
    (hf : ∀ x, f x PUnit.unit ≠ .ok (.done PUnit.unit)) :
    ∀ x ∈ xs, f x PUnit.unit = .ok (.yield PUnit.unit) := by
  induction xs with
  | nil => simp
  | cons x _ ih =>
    simp only [List.forIn_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    rcases hx : f x PUnit.unit with _ | _ | _ <;> simp_all [bind, Except.bind]

private theorem forIn_guard {α : Type} {xs : List α} {p : α → Bool}
    {f : α → PUnit → Except String (ForInStep PUnit)} (h : forIn xs PUnit.unit f = .ok PUnit.unit)
    (hdone : ∀ x, f x PUnit.unit ≠ .ok (.done PUnit.unit))
    (herr : ∀ x, p x = true → f x PUnit.unit ≠ .ok (.yield PUnit.unit)) : ∀ x ∈ xs, p x = false :=
  fun x hx => Bool.eq_false_iff.mpr fun hp => herr x hp (forIn_ok h hdone x hx)

/-- An access that the checker accepts conflicts with no loan of a live holder other than the
place's root on an overlapping place of the root, unless the loan is shared and the access is a
read. -/
public theorem access_ok {ctx : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool} {p : Place}
    (h : access ctx loans live write p = .ok ()) :
    ∀ loan ∈ loans,
      (live.contains loan.holder && loan.holder != (rootPath ctx p).1 &&
          loan.target.root == (rootPath ctx p).1 &&
          overlap loan.target.path (rootPath ctx p).2 &&
          (loan.target.exclusive || write)) =
        false := by
  unfold access at h; simp only [bind, Except.bind] at h; split at h; · cases h
  exact
    forIn_guard ‹_›
      (fun _ => by split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure])
      (fun _ hx => by
        simp only [hx, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]; exact nofun)

/-- An access to a variable that the checker accepts conflicts with no live loan on that
variable of another holder, unless the loan is shared and the access is a read. -/
public theorem access_var_ok {ctx : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {idx : Nat} (h : access ctx loans live write (.var idx) = .ok ()) :
    ∀ loan ∈ loans,
      live.contains loan.holder = true →
        loan.holder ≠ level ctx idx →
        loan.target.root = level ctx idx → (loan.target.exclusive || write) = false := by
  intro loan hl _ _ _
  have hacc := access_ok h loan hl
  have hov : overlap loan.target.path [] = true := by cases loan.target.path <;> rfl
  simp_all [rootPath]

/-- A sequence of two steps succeeds only when the first does. -/
public theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  match x, h with
  | .ok a, h => ⟨a, rfl, h⟩

/-- An atom the types accept as of type `t` has type `t`. -/
public theorem expectAtom_ok {ctx : Check.Ctx} {a : Atom} {t : Ty} {what : String} {u : Unit}
    (h : Check.expectAtom ctx a t what = .ok u) : Check.atomTy ctx a = .ok t := by
  simp only [Check.expectAtom, bind, Except.bind] at h
  split at h <;> (try split at h) <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- The arguments of a call the types accept have their parameters' types. -/
public theorem checkArgs_ok {ctx : Check.Ctx} :
    ∀ {tys : List Ty} {args : List Atom},
      Check.checkArgs ctx tys args = .ok () →
        tys.length = args.length ∧ ∀ p ∈ tys.zip args, Check.atomTy ctx p.2 = .ok p.1
  | [], [], _ => by simp
  | _ :: _, _ :: _, h => by
    obtain ⟨_, hexp, h⟩ := bind_eq_ok h; have hrest := checkArgs_ok h
    simp only [List.length_cons, hrest.1, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨trivial, expectAtom_ok hexp, hrest.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Check.checkArgs] at h

/-- A call the types accept passes arguments of its parameters' types. -/
public theorem typeOf_call_ok {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok t) :
    Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h; · cases h
  cases callee <;> dsimp only at h <;> (repeat' split at h) <;> cases h <;> exact ‹_›

/-- A call the checker accepts passes no exclusive variable twice. -/
private theorem distinctExclusive_ok {ctx : Check.Ctx} {args : List Atom}
    (h : distinctExclusive ctx args = .ok ()) :
    ∀ idx ∈ args.filterMap atomVar,
      ((varTy ctx idx).map Ty.isExclusive).getD false = true →
        (args.filterMap atomVar).count idx ≤ 1 := by
  intro idx hidx hex
  simp only [distinctExclusive, bind, Except.bind] at h; split at h; · cases h
  have :=
    forIn_guard (p := fun idx =>
      ((varTy ctx idx).map Ty.isExclusive).getD false &&
        decide ((args.filterMap atomVar).count idx > 1))
      ‹_› (fun _ => by split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure])
      (fun _ hx => by
        simp only [hx, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]; exact nofun)
      idx hidx
  simp only [hex, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at this; exact this

/-- A call the checker accepts passes no exclusive variable twice and no argument against a loan. -/
private theorem borrowExp_call_ok {ctx : Check.Ctx} {loans : List Loan} {liveAfter : List Nat}
    {callee : Callee} {sig : Sig} {args : List Atom} {targets : List Target}
    (h : borrowExp ctx loans liveAfter (.call callee sig args) = .ok targets) :
    distinctExclusive ctx args = .ok () ∧
      ∀ p ∈ args.zip sig.params,
        accessArg ctx loans (liveAfter ++ atomLevels ctx args) p.2 p.1 = .ok () := by
  simp only [borrowExp] at h; obtain ⟨⟨⟩, hd, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟩, hfor, _⟩ := bind_eq_ok h
  exact
    ⟨hd, fun p hp =>
      (bind_eq_ok
          (forIn_ok hfor
            (fun x hx => by
              obtain ⟨_, _, hx⟩ := bind_eq_ok hx; simp [pure, Except.pure] at hx)
            p hp)).choose_spec.1⟩

/-! ## No two arguments of a good call conflict -/

private theorem touchBelow_of_meetBelow {a b : Span} (h : a.meetBelow b = true) :
    a.touchBelow b = true := by
  simp only [Span.meetBelow, Span.meetAtPath] at h; simp only [Span.touchBelow, Span.touchAtPath]
  cases heq : b.path.sel.drop a.path.sel.length with
  | nil =>
    rw [heq] at h;
    cases ha : a.run <;> cases hb : b.run <;>
      simp only [ha, hb, Span.nonempty, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
      exact h
  | cons _ _ =>
    rw [heq] at h; exact (Bool.and_eq_true .. |>.mp h).1

/-- Two spans that overlap touch. -/
private theorem Span.touches_of_overlaps {a b : Span} (h : a.overlaps b = true) : a.touches b = true := by
  simp only [Span.overlaps, Span.touches, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact
    ⟨h.1,
      h.2.imp (fun ⟨hp, hm⟩ => ⟨hp, touchBelow_of_meetBelow hm⟩) fun ⟨hp, hm⟩ =>
        ⟨hp, touchBelow_of_meetBelow hm⟩⟩

/-- `apart` says that a list is pairwise apart. -/
private theorem apart_iff (spans : List (Span × Bool)) :
    apart spans = true ↔ spans.Pairwise fun a b => (!(a.2 || b.2) || !a.1.overlaps b.1) = true := by
  induction spans <;> simp_all [apart]

/-- The span an argument passes and whether its parameter is exclusive, given that parameter. -/
public def argSpan (width : Width) (cells : List Val) (p : Ty × Atom) : Option (Span × Bool) :=
  if p.1.isByRef then ((p.2.eval width cells).bind Span.ofVal).map (·, p.1.isExclusive) else none

private theorem argSpans_eq (width : Width) (cells : List Val) :
    ∀ (tys : List Ty) (args : List Atom) (vals : List Val),
      args.mapM (Atom.eval width cells) = some vals →
        argSpans tys vals = (tys.zip args).filterMap (argSpan width cells)
  | [], _, _, _ => by cases ‹List Val› <;> simp [argSpans]
  | _ :: _, [], _, h => by
    simp at h; subst h; simp [argSpans]
  | _ :: _, _ :: _, _, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, _, hvs, rfl⟩ := h
    simp only [argSpans, List.zip_cons_cons, List.filterMap_cons, argSpan, hv, Option.bind_some,
      argSpans_eq width cells _ _ _ hvs]
    split <;> cases Span.ofVal v <;> simp_all

/-- The references a reference or slice value holds are itself. -/
private theorem held_of_ofVal {v : Val} {span : Span} (h : Span.ofVal v = some span) :
    held v = [⟨[], span⟩] := by
  cases v <;> simp only [Span.ofVal, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The cell of the variable with index `idx` is at its level above the base. -/
public theorem cellAt_var {g : Ghost} {st : State} {idx : Nat}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hidx : idx < g.ctx.vars.length) :
    st.cellAt (g.base + level g.ctx idx) = st.cells[idx]? := by
  simp only [State.cellAt, level, hlen,
    show g.base + (g.ctx.vars.length - 1 - idx) < g.base + g.ctx.vars.length by omega, ↓reduceIte];
  congr 1; omega

public theorem mem_heldAt {g : Ghost} {st : State} {h : Nat} {v : Val} {x : Held}
    (hh : h < g.ctx.vars.length) (hv : st.cellAt (g.base + h) = some v) (hx : x ∈ held v) :
    (h, x) ∈ g.heldAt st :=
  List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hh, by simp [hv, hx]⟩

public theorem atomTy_var {ctx : Check.Ctx} {idx : Nat} {t : Ty}
    (h : Check.atomTy ctx (.var idx) = .ok t) : ∃ v, ctx.vars[idx]? = some v ∧ v.ty = t := by
  cases hv : ctx.vars[idx]? <;>
    simp_all [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure]

private theorem mem_zip_swap {α β : Type} :
    ∀ {l1 : List α} {l2 : List β} {a : α} {b : β}, (a, b) ∈ l1.zip l2 → (b, a) ∈ l2.zip l1
  | _ :: _, _ :: _, _, _, h =>
    (List.mem_cons.mp h).elim
      (fun h => by
        cases h; exact .head _)
      fun h => .tail _ (mem_zip_swap h)
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-- A call visit that is good, taken apart. This is proof-only evidence. -/
private structure GoodCall (g : Ghost) (st : State) (sig : Sig) (args : List Atom) : Prop where
  /-- the invariant, with the live variables of the call -/
  inv : g.inv (g.liveAfter ++ atomLevels g.ctx args) st = true
  /-- the arguments have the parameters' types -/
  typed : Check.checkArgs g.ctx sig.params args = .ok ()
  /-- no exclusive variable is passed twice -/
  distinct : distinctExclusive g.ctx args = .ok ()
  /-- each argument is passed with an access that conflicts with no live loan -/
  access :
    ∀ p ∈ args.zip sig.params,
      accessArg g.ctx g.loans (g.liveAfter ++ atomLevels g.ctx args) p.2 p.1 = .ok ()

/-- An argument that passes a span is a variable whose cell holds a reference or slice. -/
private theorem argSpan_var {width : Width} {cells : List Val} {t : Ty} {a : Atom} {b : Span × Bool}
    (h : b ∈ argSpan width cells (t, a)) :
    ∃ idx v,
      a = .var idx ∧
        cells[idx]? = some v ∧
        Span.ofVal v = some b.1 ∧ b.2 = t.isExclusive ∧ t.isByRef = true := by
  cases a <;> simp only [argSpan, Atom.eval] at h <;> split at h <;> (try split at h) <;>
    simp_all [Span.ofVal, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  obtain ⟨v, hv, s, hs, rfl⟩ := h; exact ⟨v, hv, hs, rfl⟩

public theorem Ghost.varTy_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) : g.varTy (level g.ctx idx) = some var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  simp only [Ghost.varTy, level, show g.ctx.vars.length - 1 - idx < g.ctx.vars.length by omega,
    ↓reduceIte, show g.ctx.vars.length - 1 - (g.ctx.vars.length - 1 - idx) = idx by omega, hvar]
  rfl

private theorem exclusiveAt_var {g : Ghost} {idx : Nat} {var : Check.Var} {span : Span}
    (hvar : g.ctx.vars[idx]? = some var) (hby : var.ty.isByRef = true) :
    g.exclusiveAt (level g.ctx idx) ⟨[], span⟩ = var.ty.isExclusive := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_level hvar]
  cases h : var.ty <;> simp_all [slotExclusive, Ty.isExclusive, Ty.isByRef]

private theorem mem_atomLevels {ctx : Check.Ctx} {args : List Atom} {idx : Nat} (h : Atom.var idx ∈ args) :
    level ctx idx ∈ atomLevels ctx args :=
  List.mem_filterMap.mpr ⟨.var idx, h, rfl⟩

/-- An argument variable has no loan on another argument variable passed for a reference or
slice parameter, because the checker would have refused passing the second. -/
private theorem GoodCall.not_linked {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) {x y : Nat} {var' : Check.Var} {span span' : Span}
    {sel : List Nat} (hx : Atom.var x ∈ args) (hmem' : (var'.ty, Atom.var y) ∈ sig.params.zip args)
    (hvar' : g.ctx.vars[y]? = some var') (hby' : var'.ty.isByRef = true)
    (hne : level g.ctx x ≠ level g.ctx y) :
    g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩ = false := by
  have hacc := hc.access (Atom.var y, var'.ty) (mem_zip_swap hmem')
  cases hl : g.linked (level g.ctx x) (level g.ctx y) ⟨sel, span⟩ ⟨[], span'⟩; · rfl
  simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨loan, hloan, ⟨⟨⟨⟨hholder, hroot⟩, _⟩, _⟩, hk⟩⟩ := hl
  have := access_var_ok hacc loan hloan (by simp [hholder, mem_atomLevels hx]) (hholder ▸ hne) hroot
  simp_all [exclusiveAt_var hvar' hby']

/-- Two arguments of a good call that pass spans do not conflict: they are apart or both shared. -/
private theorem GoodCall.pair_ok {g : Ghost} {st : State} {sig : Sig} {args : List Atom}
    (hc : GoodCall g st sig args) (width : Width) :
    ∀ {p q : Ty × Atom},
      List.Sublist [p, q] (sig.params.zip args) →
        ∀ b ∈ argSpan width st.cells p,
          ∀ b' ∈ argSpan width st.cells q, (!(b.2 || b'.2) || !b.1.overlaps b'.1) = true := by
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
  rw [hb2, hb2']; by_cases hxy : x = y
  · subst hxy; obtain rfl : var = var' := Option.some.inj (hvar.symm.trans hvar')
    cases hex : var.ty.isExclusive; · simp
    have hsub2 := hsub.map Prod.snd; rw [List.map_snd_zip (by omega)] at hsub2
    have hcount := (hsub2.filterMap atomVar).count_le x
    have :=
      distinctExclusive_ok hc.distinct x (List.mem_filterMap.mpr ⟨_, hxa, rfl⟩)
        (by simp [varTy, hvar, hex])
    simp [atomVar] at hcount; omega
  · have hinv := Ghost.inv_iff.mp hc.inv
    have hx := (List.getElem?_eq_some_iff.mp hvar).1;
    have hy := (List.getElem?_eq_some_iff.mp hvar').1
    have hne : level g.ctx x ≠ level g.ctx y := by
      unfold level; omega
    let mk :=
      fun {x : Nat} {v : Val} {s : Span} (hx : x < g.ctx.vars.length) (hv : st.cells[x]? = some v)
        (hs : Span.ofVal v = some s) =>
      mem_heldAt
        (by
          unfold level; omega)
        (cellAt_var hinv.len hx ▸ hv)
        (by
          rw [held_of_ofVal hs]; exact .head _)
    have hpair := hinv.pairs _ (mk hx hv hs) _ (mk hy hv' hs')
    simp only [Ghost.pairOk, hc.not_linked hxa hmem' hvar' hby' hne,
      hc.not_linked hya hmem hvar hby hne.symm, exclusiveAt_var hvar hby,
      exclusiveAt_var hvar' hby', Bool.or_false, Bool.not_and] at hpair
    by_cases hov : b.1.overlaps b'.1 = true
    · have := Span.touches_of_overlaps hov; simp_all [mem_atomLevels hxa, mem_atomLevels hya]
    · simp [hov]

/-! ## The guarantee -/

public theorem isSome_toOption {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by cases x <;> simp_all [Except.toOption]

/-- A good visit keeps the borrow checker's guarantee. -/
private theorem good_sound (width : Width) (cv : CVisit) (h : cv.good = true) :
    cv.visit.sound width = true := by
  simp only [CVisit.good, Bool.and_eq_true, Visit.sound] at h ⊢
  refine ⟨(Ghost.inv_iff.mp h.1.1).down, ?_⟩
  split <;> try rfl
  rename_i _ sig args hexp; split <;> try rfl
  rename_i vals hvals; rw [hexp] at h
  obtain ⟨_, htyped⟩ := isSome_toOption h.1.2; obtain ⟨_, hborrow⟩ := isSome_toOption h.2
  rw [argSpans_eq width _ _ _ _ hvals, apart_iff, List.pairwise_filterMap,
    List.pairwise_iff_forall_sublist]
  have hb := borrowExp_call_ok hborrow
  exact fun {p q} hs => GoodCall.pair_ok ⟨h.1.1, typeOf_call_ok htyped, hb.1, hb.2⟩ width hs

/-- The borrow checker's guarantee holds when every visit of a run of a checked function is good. -/
public theorem statement_of_preserved (h : Preserved) : Statement :=
  fun ctx callable f args world hp v hv =>
  let ⟨cv, hcv, hc⟩ := mem_fnCVisits ctx callable f args world v hv
  hc ▸ good_sound ctx.width cv (h ctx callable f args world hp cv hcv)

end Millipede.Borrow.NoAlias
