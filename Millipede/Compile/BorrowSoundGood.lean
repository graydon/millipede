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

/-- Mapping a function over `visitIterate` is equivalent to mapping it over each iteration's
visit list. -/
private theorem visitIterate_map {α β : Type} (φ : α → β) (visitBody : Nat → State → List α)
    (body : Nat → State → Option Outcome) :
    ∀ count counter st,
      (visitIterate visitBody body count counter st).map φ =
        visitIterate (fun i s => (visitBody i s).map φ) body count counter st
  | 0, _, _ => rfl
  | count + 1, counter, st => by
    simp only [visitIterate, List.map_append]
    split <;> simp [visitIterate_map φ visitBody body count]

mutual
/-- Projecting the underlying visits from `cvisits` yields `visits`. -/
private theorem cvisits_map (ctx : Ctx) :
    ∀ (g : Ghost) (e : Exp) (st : State), (cvisits ctx g e st).map (·.visit) = visits ctx e st
  | _, .atom _, _ | _, .bin .., _ | _, .checked .., _ | _, .un .., _ | _, .read _, _ | _,
    .borrow .., _ | _, .borrow2 .., _ | _, .slice .., _ | _, .len _, _ | _, .mk .., _ | _, .ctor ..,
    _ | _, .call .., _ | _, .brk, _ | _, .cont, _ | _, .ret _, _ => rfl
  | g, .letIn _ b body, st | g, .seq b body, st => by
    simp only [cvisits, visits]
    split <;> simp_all only [List.map_cons, List.map_append, List.append_nil, cvisits_map ctx]
  | g, .assign _ rhs, st => by simp only [cvisits, visits, List.map_cons, cvisits_map ctx _ rhs]
  | g, .ite _ a b, st => by
    simp only [cvisits, visits]
    split <;> simp_all only [List.map_cons, List.map_nil, cvisits_map ctx]
  | g, .matchEnum _ arms, st | g, .switch _ _ arms _, st => by
    simp only [cvisits, visits]
    split <;> simp_all only [List.map_cons, List.map_nil]
    split <;> simp_all only [List.map_nil, cvisitArm_map ctx, cvisits_map ctx]
  | g, .loop _ty _lo _hi _limit body, st => by
    simp only [cvisits, visits]
    split <;> simp_all only [List.map_cons, List.map_nil]
    split <;> simp_all only [List.map_nil, visitIterate_map, cvisits_map ctx _ body]
/-- Projecting the underlying visits from `cvisitArm` yields `visitArm`. -/
private theorem cvisitArm_map (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      (cvisitArm ctx armGhost arms k st).map (·.visit) = visitArm ctx arms k st
  | _, .nil, _, _ => rfl
  | armGhost, .cons arm rest, k, st => by
    cases k <;> simp only [cvisitArm, visitArm, cvisits_map ctx _ arm, cvisitArm_map ctx _ rest]
end

/-- Every visit of a function's run is the visit of one of its visits with the checker's state. -/
public theorem mem_fnCVisits (run : FnRun) {visit : Visit}
    (h : visit ∈ fnVisits run.ctx run.fn run.args run.world) :
    ∃ cv ∈ fnCVisits run.ctx run.callable run.fn run.args run.world, cv.visit = visit := by
  unfold fnVisits at h
  unfold fnCVisits
  cases hentry : entryCells run.fn.sig.params run.args 0 with
  | none => simp [hentry] at h
  | some entry =>
    simpa [hentry,
      ←
        cvisits_map run.ctx
          (Ghost.entry run.ctx.width run.callable run.fn entry.targets.length)] using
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

/-- Proof-only evidence that a `forIn` loop succeeds without early exit and rejects every element
satisfying a bad predicate `p`. -/
private structure ForInGuard {α : Type} (xs : List α) (p : α → Bool)
    (f : α → PUnit → Except String (ForInStep PUnit)) : Prop where
  /-- the loop succeeds over all elements -/
  ran : forIn xs PUnit.unit f = .ok PUnit.unit
  /-- no iteration terminates early with `done` -/
  noDone : ∀ x, f x PUnit.unit ≠ .ok (.done PUnit.unit)
  /-- any element satisfying `p` fails to yield -/
  rejects : ∀ x, p x = true → f x PUnit.unit ≠ .ok (.yield PUnit.unit)

/-- When a `forIn` loop meets `ForInGuard`, the rejected predicate is false on every element. -/
private theorem forIn_guard {α : Type} {xs : List α} {p : α → Bool}
    {f : α → PUnit → Except String (ForInStep PUnit)} (guard : ForInGuard xs p f) :
    ∀ x ∈ xs, p x = false := fun x hx =>
  Bool.eq_false_iff.mpr fun hp => guard.rejects x hp (forIn_ok guard.ran guard.noDone x hx)

/-- An access that the checker accepts conflicts with no loan of a live holder other than the
place's root on an overlapping place of the root, unless the loan is shared and the access is a
read. -/
public theorem access_ok {ctx : Check.Ctx} {loans : List Loan} {live : List Nat} {write : Bool}
    {p : Place} (h : access ctx loans live write p = .ok ()) :
    ∀ loan ∈ loans,
      (live.contains loan.holder && loan.holder != (rootPath ctx p).1 &&
          loan.target.root == (rootPath ctx p).1 &&
          overlap loan.target.path (rootPath ctx p).2 &&
          (loan.target.exclusive || write)) =
        false := by
  unfold access at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  exact
    forIn_guard
      { ran := ‹_›
        noDone := fun _ => by
          split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        rejects := fun _ hx => by
          simp only [hx, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact nofun }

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
    obtain ⟨_, hexp, h⟩ := bind_eq_ok h
    have hrest := checkArgs_ok h
    simp only [List.length_cons, hrest.1, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨trivial, expectAtom_ok hexp, hrest.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [Check.checkArgs] at h

/-- A call the types accept passes arguments of its parameters' types. -/
public theorem typeOf_call_ok {ctx : Check.Ctx} {callee : Callee} {sig : Sig} {args : List Atom}
    {t : Option Ty} (h : Check.typeOf ctx (.call callee sig args) = .ok t) :
    Check.checkArgs ctx sig.params args = .ok () := by
  simp only [Check.typeOf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  cases callee <;> dsimp only at h <;> (repeat' split at h) <;> cases h <;> exact ‹_›

/-- A call the checker accepts passes no exclusive variable twice. -/
private theorem distinctExclusive_ok {ctx : Check.Ctx} {args : List Atom}
    (h : distinctExclusive ctx args = .ok ()) :
    ∀ idx ∈ args.filterMap atomVar,
      ((varTy ctx idx).map Ty.isExclusive).getD false = true →
        (args.filterMap atomVar).count idx ≤ 1 := by
  intro idx hidx hex
  simp only [distinctExclusive, bind, Except.bind] at h
  split at h
  · cases h
  have hguard :=
    forIn_guard (p := fun idx =>
      ((varTy ctx idx).map Ty.isExclusive).getD false &&
        decide ((args.filterMap atomVar).count idx > 1))
      { ran := ‹_›
        noDone := fun _ => by
          split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]
        rejects := fun _ hx => by
          simp only [hx, ↓reduceIte, throw, throwThe, MonadExceptOf.throw]
          exact nofun }
      idx hidx
  simp only [hex, Bool.true_and, decide_eq_false_iff_not, Nat.not_lt] at hguard
  exact hguard

/-- A call the checker accepts passes no exclusive variable twice and no argument against a loan. -/
private theorem borrowExp_call_ok {g : Ghost} {callee : Callee} {sig : Sig} {args : List Atom}
    {targets : List Target}
    (h : borrowExp g.borrowCtx g.loans g.liveAfter (.call callee sig args) = .ok targets) :
    distinctExclusive g.borrowCtx args = .ok () ∧
      ∀ p ∈ args.zip sig.params,
        accessArg g.borrowCtx g.loans (g.liveAfter ++ atomLevels g.borrowCtx args) p.2 p.1 =
          .ok () := by
  simp only [borrowExp] at h
  obtain ⟨⟨⟩, hd, h⟩ := bind_eq_ok h
  obtain ⟨⟨⟩, hfor, _⟩ := bind_eq_ok h
  refine ⟨hd, fun p hp => ?_⟩
  have hyield :=
    forIn_ok hfor
      (fun x hx => by
        obtain ⟨_, _, hx⟩ := bind_eq_ok hx
        simp [pure, Except.pure] at hx)
      p hp
  exact (bind_eq_ok hyield).choose_spec.1

/-! ## No two arguments of a good call conflict -/

/-- Meeting below a path implies touching below that path. -/
private theorem touchBelow_of_meetBelow {a b : Span} (h : a.meetBelow b = true) :
    a.touchBelow b = true := by
  simp only [Span.meetBelow, Span.meetAtPath] at h
  simp only [Span.touchBelow, Span.touchAtPath]
  cases heq : b.path.sel.drop a.path.sel.length with
  | nil =>
    rw [heq] at h
    cases ha : a.run <;> cases hb : b.run <;>
      simp only [ha, hb, Span.nonempty, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
      exact h
  | cons _ _ =>
    rw [heq] at h
    exact (Bool.and_eq_true .. |>.mp h).1

/-- Two spans that overlap touch. -/
private theorem Span.touches_of_overlaps {a b : Span} (h : a.overlaps b = true) :
    a.touches b = true := by
  simp only [Span.overlaps, Span.touches, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact
    ⟨h.1,
      h.2.imp (fun ⟨hp, hm⟩ => ⟨hp, touchBelow_of_meetBelow hm⟩) fun ⟨hp, hm⟩ =>
        ⟨hp, touchBelow_of_meetBelow hm⟩⟩

/-- `apart` says that a list is pairwise apart. -/
private theorem apart_iff (spans : List (Span × Bool)) :
    apart spans = true ↔ spans.Pairwise fun a b => (!(a.2 || b.2) || !a.1.overlaps b.1) = true := by
  induction spans <;> simp_all [apart]

/-- Proof-only evidence that mapping `f` over a non-empty list `a :: as` succeeded with head
result `v` and tail results `vs`. -/
public structure MapMCons {α β : Type} (f : α → Option β) (a : α) (as : List α) (out : List β)
    (v : β) (vs : List β) : Prop where
  /-- the head element maps to `v` -/
  head : f a = some v
  /-- the tail maps to `vs` -/
  tail : as.mapM f = some vs
  /-- the output list is `v :: vs` -/
  eq : out = v :: vs

/-- A `List.mapM` over a non-empty list succeeds only when both its head and tail succeed. -/
public theorem mapM_cons_ok {α β : Type} {f : α → Option β} {a : α} {as : List α} {out : List β}
    (h : (a :: as).mapM f = some out) : ∃ v vs, MapMCons f a as out v vs := by
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨v, hv, htail⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vs, hvs, heq⟩ := Option.bind_eq_some_iff.mp htail
  exact ⟨v, vs, ⟨hv, hvs, (Option.some.inj heq).symm⟩⟩

/-- The span an argument passes and whether its parameter is exclusive, given that parameter. -/
public def argSpan (width : Width) (cells : List Val) (p : Ty × Atom) : Option (Span × Bool) :=
  if p.1.isByRef then ((p.2.eval width cells).bind Span.ofVal).map (·, p.1.isExclusive) else none

/-- Computing `argSpans` on evaluated argument values matches filtering `tys.zip args` with
`argSpan`. -/
private theorem argSpans_eq (width : Width) (cells : List Val) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      args.mapM (Atom.eval width cells) = some vals →
        argSpans tys vals = (tys.zip args).filterMap (argSpan width cells)
  | [], _, _, _ => by cases ‹List Val› <;> simp [argSpans]
  | _ :: _, [], _, h => by
    simp at h
    subst h
    simp [argSpans]
  | _ :: _, _ :: _, _, h => by
    obtain ⟨v, vs, hcons⟩ := mapM_cons_ok h
    rw [hcons.eq]
    simp only [argSpans, List.zip_cons_cons, List.filterMap_cons, argSpan, hcons.head,
      Option.bind_some, argSpans_eq width cells hcons.tail]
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
    show g.base + (g.ctx.vars.length - 1 - idx) < g.base + g.ctx.vars.length by omega, ↓reduceIte]
  congr 1
  omega

/-- Proof-only evidence that variable `h` is in scope and its cell holds reference `x`. -/
public structure VarHeld (g : Ghost) (st : State) (h : Nat) (x : Held) : Prop where
  /-- the variable level lies in scope -/
  inScope : h < g.ctx.vars.length
  /-- the variable's cell exists and holds `x` -/
  atCell : ∃ v, st.cellAt (g.base + h) = some v ∧ x ∈ held v

/-- A reference held in an in-scope variable's cell appears in `Ghost.heldAt`. -/
public theorem mem_heldAt {g : Ghost} {st : State} {h : Nat} {x : Held} (ok : VarHeld g st h x) :
    (h, x) ∈ g.heldAt st := by
  obtain ⟨v, hv, hx⟩ := ok.atCell
  exact List.mem_flatMap.mpr ⟨h, List.mem_range.mpr ok.inScope, by simp [hv, hx]⟩

/-- Typing a variable atom yields the corresponding variable entry in the context. -/
public theorem atomTy_var {ctx : Check.Ctx} {idx : Nat} {t : Ty}
    (h : Check.atomTy ctx (.var idx) = .ok t) : ∃ v, ctx.vars[idx]? = some v ∧ v.ty = t := by
  cases hv : ctx.vars[idx]? <;>
    simp_all [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure]

/-- Swapping the order of two zipped lists swaps every pair belonging to the zip. -/
private theorem mem_zip_swap {α β : Type} :
    ∀ {l1 : List α} {l2 : List β} {a : α} {b : β}, (a, b) ∈ l1.zip l2 → (b, a) ∈ l2.zip l1
  | _ :: _, _ :: _, _, _, h =>
    (List.mem_cons.mp h).elim
      (fun h => by
        cases h
        exact .head _)
      fun h => .tail _ (mem_zip_swap h)
  | [], _, _, _, h | _ :: _, [], _, _, h => by simp at h

/-- Inputs describing one call site at a visit. This is data. -/
private structure CallCtx where
  /-- the checker's state at the call -/
  ghost : Ghost
  /-- the store at the call -/
  state : State
  /-- the callee signature -/
  sig : Sig
  /-- the argument atoms -/
  args : List Atom

/-- A call visit that is good, taken apart. This is proof-only evidence. -/
private structure GoodCall (call : CallCtx) : Prop where
  /-- the invariant, with the live variables of the call -/
  inv :
    call.ghost.inv (call.ghost.liveAfter ++ atomLevels call.ghost.ctx call.args) call.state = true
  /-- the arguments have the parameters' types -/
  typed : Check.checkArgs call.ghost.ctx call.sig.params call.args = .ok ()
  /-- no exclusive variable is passed twice -/
  distinct : distinctExclusive call.ghost.ctx call.args = .ok ()
  /-- each argument is passed with an access that conflicts with no live loan -/
  access :
    ∀ p ∈ call.args.zip call.sig.params,
      accessArg call.ghost.ctx call.ghost.loans
          (call.ghost.liveAfter ++ atomLevels call.ghost.ctx call.args) p.2 p.1 =
        .ok ()

/-- Proof-only evidence that an argument passing span `b` evaluates variable `idx` to `v`. -/
private structure ArgSpanVar (cells : List Val) (t : Ty) (a : Atom) (b : Span × Bool) (idx : Nat)
    (v : Val) : Prop where
  /-- the argument atom is variable `idx` -/
  isVar : a = .var idx
  /-- the cell of variable `idx` holds `v` -/
  cell : cells[idx]? = some v
  /-- the span of `v` is `b.1` -/
  span : Span.ofVal v = some b.1
  /-- the exclusiveness flag matches the parameter type -/
  exclusive : b.2 = t.isExclusive
  /-- the parameter is passed by reference -/
  byRef : t.isByRef = true

/-- An argument that passes a span is a variable whose cell holds a reference or slice. -/
private theorem argSpan_var {width : Width} {cells : List Val} {t : Ty} {a : Atom} {b : Span × Bool}
    (h : b ∈ argSpan width cells (t, a)) : ∃ idx v, ArgSpanVar cells t a b idx v := by
  cases a <;> simp only [argSpan, Atom.eval] at h <;> split at h <;> (try split at h) <;>
    simp_all [Span.ofVal]
  obtain ⟨v, hv, hspan⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hspan
  exact ⟨_, v, ⟨rfl, hv, hs, rfl, ‹_›⟩⟩

/-- Looking up a variable's type by its level returns the type stored at its index. -/
public theorem Ghost.varTy_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) : g.varTy (level g.ctx idx) = some var.ty := by
  have hidx : idx < g.ctx.vars.length := (List.getElem?_eq_some_iff.mp hvar).1
  simp only [Ghost.varTy, level, show g.ctx.vars.length - 1 - idx < g.ctx.vars.length by omega,
    ↓reduceIte, show g.ctx.vars.length - 1 - (g.ctx.vars.length - 1 - idx) = idx by omega, hvar]
  rfl

/-- For a by-reference variable, `exclusiveAt` at the root selector equals `Ty.isExclusive`. -/
private theorem exclusiveAt_var {g : Ghost} {idx : Nat} {var : Check.Var} {span : Span}
    (hvar : g.ctx.vars[idx]? = some var) (hby : var.ty.isByRef = true) :
    g.exclusiveAt (level g.ctx idx) ⟨[], span⟩ = var.ty.isExclusive := by
  simp only [Ghost.exclusiveAt, Ghost.varTy_level hvar]
  cases h : var.ty <;> simp_all [slotExclusive, Ty.isExclusive, Ty.isByRef]

/-- A variable occurring in an argument list has its level in `atomLevels`. -/
private theorem mem_atomLevels {ctx : Check.Ctx} {args : List Atom} {idx : Nat}
    (h : Atom.var idx ∈ args) : level ctx idx ∈ atomLevels ctx args :=
  List.mem_filterMap.mpr ⟨.var idx, h, rfl⟩

/-- Two argument variables of a call used to show no loan links the first to the second. This is
data. -/
private structure LinkedArgCase where
  /-- index of the first argument variable -/
  idxX : Nat
  /-- index of the second argument variable -/
  idxY : Nat
  /-- context entry of the second argument variable -/
  varY : Check.Var
  /-- span held by the first variable -/
  spanX : Span
  /-- span held by the second variable -/
  spanY : Span
  /-- selector path inside the first variable -/
  selX : List Nat

/-- Proof-only evidence that two arguments in `LinkedArgCase` are distinct variables of `call`
with the second passed by reference. -/
private structure LinkedArgOk (call : CallCtx) (pair : LinkedArgCase) : Prop where
  /-- the first variable appears in the argument list -/
  memX : Atom.var pair.idxX ∈ call.args
  /-- the second variable is zipped with its parameter type -/
  memY : (pair.varY.ty, Atom.var pair.idxY) ∈ call.sig.params.zip call.args
  /-- the second variable's entry in the context -/
  varAtY : call.ghost.ctx.vars[pair.idxY]? = some pair.varY
  /-- the second variable's type is passed by reference -/
  byRefY : pair.varY.ty.isByRef = true
  /-- the two variables occupy distinct levels -/
  diffLevel : level call.ghost.ctx pair.idxX ≠ level call.ghost.ctx pair.idxY

/-- An argument variable has no loan on another argument variable passed for a reference or
slice parameter, because the checker would have refused passing the second. -/
private theorem GoodCall.not_linked {call : CallCtx} (hc : GoodCall call) {pair : LinkedArgCase}
    (ok : LinkedArgOk call pair) :
    call.ghost.linked (level call.ghost.ctx pair.idxX) (level call.ghost.ctx pair.idxY)
        ⟨pair.selX, pair.spanX⟩ ⟨[], pair.spanY⟩ =
      false := by
  have hacc := hc.access (Atom.var pair.idxY, pair.varY.ty) (mem_zip_swap ok.memY)
  cases hl :
    call.ghost.linked (level call.ghost.ctx pair.idxX) (level call.ghost.ctx pair.idxY)
      ⟨pair.selX, pair.spanX⟩ ⟨[], pair.spanY⟩
  · rfl
  obtain ⟨loan, hloan, link⟩ := Ghost.linked_iff.mp hl
  have hne : loan.holder ≠ level call.ghost.ctx pair.idxY := by
    rw [link.holder]
    exact ok.diffLevel
  have hfree :=
    access_var_ok hacc loan hloan (by simp [link.holder, mem_atomLevels ok.memX]) hne
      link.targetRoot
  have hexcl := exclusiveAt_var ok.varAtY ok.byRefY (span := pair.spanY)
  have htarget := link.targetExcl
  simp_all

/-- A by-reference argument variable in a good call satisfies `VarHeld`. -/
private theorem GoodCall.varHeld {call : CallCtx} (hc : GoodCall call) {idx : Nat} {s : Span}
    (hidx : idx < call.ghost.ctx.vars.length)
    (hs : ∃ v, call.state.cells[idx]? = some v ∧ Span.ofVal v = some s) :
    VarHeld call.ghost call.state (level call.ghost.ctx idx) ⟨[], s⟩ := by
  obtain ⟨v, hv, hspan⟩ := hs
  have hinv := Ghost.inv_iff.mp hc.inv
  refine
    ⟨by
      unfold level
      omega, v, ?_, ?_⟩
  · rw [cellAt_var hinv.len hidx]
    exact hv
  · rw [held_of_ofVal hspan]
    exact .head _

/-- Two arguments of a good call that pass spans do not conflict: they are apart or both shared. -/
private theorem GoodCall.pair_ok {call : CallCtx} (hc : GoodCall call) (width : Width) :
    ∀ {p q : Ty × Atom},
      List.Sublist [p, q] (call.sig.params.zip call.args) →
        ∀ b ∈ argSpan width call.state.cells p,
          ∀ b' ∈ argSpan width call.state.cells q,
            (!(b.2 || b'.2) || !b.1.overlaps b'.1) = true := by
  intro ⟨t, a⟩ ⟨t', a'⟩ hsub b hb b' hb'
  obtain ⟨x, v, argX⟩ := argSpan_var hb
  obtain ⟨y, v', argY⟩ := argSpan_var hb'
  have haX := argX.isVar
  have haY := argY.isVar
  subst haX
  subst haY
  have hmem : (t, Atom.var x) ∈ call.sig.params.zip call.args := hsub.subset (by simp)
  have hmem' : (t', Atom.var y) ∈ call.sig.params.zip call.args := hsub.subset (by simp)
  have hxa : Atom.var x ∈ call.args := (List.of_mem_zip hmem).2
  have hya : Atom.var y ∈ call.args := (List.of_mem_zip hmem').2
  obtain ⟨hlenTA, htys⟩ := checkArgs_ok hc.typed
  obtain ⟨var, hvar, rfl⟩ := atomTy_var (htys _ hmem)
  obtain ⟨var', hvar', rfl⟩ := atomTy_var (htys _ hmem')
  rw [argX.exclusive, argY.exclusive]
  by_cases hxy : x = y
  · -- Same variable passed twice: exclusive types are forbidden by `distinctExclusive`.
    subst hxy
    obtain rfl : var = var' := Option.some.inj (hvar.symm.trans hvar')
    cases hex : var.ty.isExclusive
    · simp
    have hsub2 := hsub.map Prod.snd
    rw [List.map_snd_zip (by omega)] at hsub2
    have hcount := (hsub2.filterMap atomVar).count_le x
    have hle :=
      distinctExclusive_ok hc.distinct x (List.mem_filterMap.mpr ⟨_, hxa, rfl⟩)
        (by simp [varTy, hvar, hex])
    simp [atomVar] at hcount
    omega
  · -- Distinct variables: invariant pairs and absence of loans rule out overlap.
    have hinv := Ghost.inv_iff.mp hc.inv
    have hx := (List.getElem?_eq_some_iff.mp hvar).1
    have hy := (List.getElem?_eq_some_iff.mp hvar').1
    have hne : level call.ghost.ctx x ≠ level call.ghost.ctx y := by
      unfold level
      omega
    have hmemX := mem_heldAt (hc.varHeld hx ⟨v, argX.cell, argX.span⟩)
    have hmemY := mem_heldAt (hc.varHeld hy ⟨v', argY.cell, argY.span⟩)
    have hpair := hinv.pairs _ hmemX _ hmemY
    have hnlXY :=
      hc.not_linked ⟨hxa, hmem', hvar', argY.byRef, hne⟩ (pair := ⟨x, y, var', b.1, b'.1, []⟩)
    have hnlYX :=
      hc.not_linked ⟨hya, hmem, hvar, argX.byRef, hne.symm⟩ (pair := ⟨y, x, var, b'.1, b.1, []⟩)
    simp only [Ghost.pairOk, hnlXY, hnlYX, exclusiveAt_var hvar argX.byRef,
      exclusiveAt_var hvar' argY.byRef, Bool.or_false, Bool.not_and] at hpair
    by_cases hov : b.1.overlaps b'.1 = true
    · have htouch := Span.touches_of_overlaps hov
      simp_all [mem_atomLevels hxa, mem_atomLevels hya]
    · simp [hov]

/-! ## The guarantee -/

/-- An `Except` whose `toOption` is `some` is an `ok` value. -/
public theorem isSome_toOption {ε α : Type} {x : Except ε α} (h : x.toOption.isSome = true) :
    ∃ a, x = .ok a := by cases x <;> simp_all [Except.toOption]

/-- A good visit keeps the borrow checker's guarantee. -/
private theorem good_sound (width : Width) (cv : CVisit) (h : cv.good = true) :
    cv.visit.sound width = true := by
  simp only [CVisit.good, Bool.and_eq_true, Visit.sound] at h ⊢
  refine ⟨(Ghost.inv_iff.mp h.1.1).down, ?_⟩
  split <;> try rfl
  rename_i _ sig args hexp
  split <;> try rfl
  rename_i vals hvals
  rw [hexp] at h
  obtain ⟨_, htyped⟩ := isSome_toOption h.1.2
  obtain ⟨_, hborrow⟩ := isSome_toOption h.2
  rw [argSpans_eq width _ hvals, apart_iff, List.pairwise_filterMap,
    List.pairwise_iff_forall_sublist]
  have hb := borrowExp_call_ok hborrow
  exact fun {p q} hs =>
    GoodCall.pair_ok (call := ⟨cv.ghost, cv.visit.state, sig, args⟩)
      ⟨h.1.1, typeOf_call_ok htyped, hb.1, hb.2⟩ width hs

/-- The borrow checker's guarantee holds when every visit of a run of a checked function is good. -/
public theorem statement_of_preserved (h : Preserved) : Statement := by
  intro ctx callable f args world hp v hv
  obtain ⟨cv, hcv, hc⟩ := mem_fnCVisits ⟨ctx, callable, f, args, world⟩ hv
  rw [← hc]
  exact good_sound ctx.width cv (h ctx callable f args world hp cv hcv)

end Millipede.Borrow.NoAlias
