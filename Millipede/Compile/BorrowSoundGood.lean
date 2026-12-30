module

public import Millipede.Compile.BorrowSoundInv
public import Millipede.Core.SemProofs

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

/-- A `forIn` guard loop that throws whenever `p x = true` ensures `p x = false` for every
element of `xs`. -/
private theorem forIn_rejects {α : Type} {xs : List α} {p : α → Bool} {msg : α → String} {u : PUnit}
    (ran :
      forIn xs PUnit.unit
          (fun x _ =>
            if p x = true then
              match (throw (msg x) : Except String Unit) with
              | .error err => .error err
              | .ok _ => pure (ForInStep.yield PUnit.unit)
            else pure (ForInStep.yield PUnit.unit)) =
        Except.ok u) :
    ∀ x ∈ xs, p x = false := fun x hx =>
  Bool.eq_false_iff.mpr fun hp => by
    have hy :=
      forIn_ok ran
        (fun y => by split <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure]) x hx
    simp [hp, throw, throwThe, MonadExceptOf.throw] at hy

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
  simp only [access, bind, Except.bind] at h
  split at h
  · cases h
  exact forIn_rejects ‹_›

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
    exact ⟨by simp [hrest.1], List.forall_mem_cons.mpr ⟨expectAtom_ok hexp, hrest.2⟩⟩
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
  have hg := forIn_rejects ‹_› idx hidx
  simp_all

/-- A call the checker accepts passes no exclusive variable twice and no argument against a loan. -/
private theorem borrowExp_call_ok {g : Ghost} {callee : Callee} {sig : Sig} {args : List Atom}
    {targets : List Target}
    (h : borrowExp g.borrowCtx g.loans g.liveAfter (.call callee sig args) = .ok targets) :
    distinctExclusive g.borrowCtx args = .ok () ∧
      ∀ p ∈ args.zip sig.params,
        accessArg g.borrowCtx g.loans (g.liveAfter ++ atomLevels g.borrowCtx args) p.2 p.1 =
          .ok () := by
  obtain ⟨⟨⟩, hd, h⟩ := bind_eq_ok (by simpa only [borrowExp] using h)
  obtain ⟨⟨⟩, hfor, _⟩ := bind_eq_ok h
  refine ⟨hd, fun p hp => (bind_eq_ok (forIn_ok hfor (fun x hx => ?_) p hp)).choose_spec.1⟩
  obtain ⟨_, _, hx⟩ := bind_eq_ok hx
  simp [pure, Except.pure] at hx

/-! ## No two arguments of a good call conflict -/

/-- Meeting below a path implies touching below that path. -/
private theorem touchBelow_of_meetBelow {a b : Span} (h : a.meetBelow b = true) :
    a.touchBelow b = true := by
  simp only [Span.meetBelow, Span.meetAtPath, Span.touchBelow, Span.touchAtPath] at h ⊢
  cases heq : b.path.sel.drop a.path.sel.length <;> rw [heq] at h
  · cases ha : a.run <;> cases hb : b.run <;> simp_all [Span.nonempty]
  · exact (Bool.and_eq_true .. |>.mp h).1

/-- Two spans that overlap touch. -/
private theorem Span.touches_of_overlaps {a b : Span} (h : a.overlaps b = true) :
    a.touches b = true := by
  simp only [Span.overlaps, Span.touches, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact
    ⟨h.1,
      h.2.imp (fun p => ⟨p.1, touchBelow_of_meetBelow p.2⟩)
        (fun p => ⟨p.1, touchBelow_of_meetBelow p.2⟩)⟩

/-- `apart` says that a list is pairwise apart. -/
private theorem apart_iff (spans : List (Span × Bool)) :
    apart spans = true ↔ spans.Pairwise fun a b => (!(a.2 || b.2) || !a.1.overlaps b.1) = true := by
  induction spans <;> simp_all [apart]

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
  | _ :: _, [], _, h => by simp_all [argSpans]
  | _ :: _, _ :: _, [], h => by grind [mapM_option_length h]
  | _ :: _, _ :: _, v :: vs, h => by
    obtain ⟨hv, hvs⟩ := mapM_option_cons_inv.mp h
    simp only [argSpans, List.zip_cons_cons, List.filterMap_cons, argSpan, hv, Option.bind_some,
      argSpans_eq width cells hvs]
    split <;> cases Span.ofVal v <;> simp_all

/-- The references a reference or slice value holds are itself. -/
private theorem held_of_ofVal {v : Val} {span : Span} (h : Span.ofVal v = some span) :
    held v = [⟨[], span⟩] := by
  cases v <;> simp only [Span.ofVal, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The cell of the variable with index `idx` is at its level above the base. -/
public theorem cellAt_var {g : Ghost} {st : State} {idx : Nat}
    (hlen : st.cells.length = g.base + g.ctx.vars.length) (hidx : idx < g.ctx.vars.length) :
    st.cellAt (g.base + level g.ctx idx) = st.cells[idx]? := by
  unfold State.cellAt level
  grind

/-- A reference held in an in-scope variable's cell appears in `Ghost.heldAt`. -/
public theorem mem_heldAt {g : Ghost} {st : State} {h : Nat} {x : Held}
    (hlt : h < g.ctx.vars.length) (hcell : ∃ v, st.cellAt (g.base + h) = some v ∧ x ∈ held v) :
    (h, x) ∈ g.heldAt st := by
  obtain ⟨v, hv, hx⟩ := hcell
  exact List.mem_flatMap.mpr ⟨h, List.mem_range.mpr hlt, by simp [hv, hx]⟩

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

/-- Proof-only witness for a span extracted from an argument atom. -/
private structure ArgSpanVar (cells : List Val) (t : Ty) (a : Atom) (b : Span × Bool) (idx : Nat) :
    Prop where
  /-- the atom is the variable `idx` -/
  isVar : a = .var idx
  /-- exclusivity matches the parameter type -/
  isExcl : b.2 = t.isExclusive
  /-- the parameter type is by-reference -/
  isByRef : t.isByRef = true
  /-- the cell at `idx` holds a value with span `b.1` -/
  hasSpan : ∃ v, cells[idx]? = some v ∧ Span.ofVal v = some b.1

/-- An argument that passes a span is a variable whose cell holds a reference or slice. -/
private theorem argSpan_var {width : Width} {cells : List Val} {t : Ty} {a : Atom} {b : Span × Bool}
    (h : b ∈ argSpan width cells (t, a)) : ∃ idx, ArgSpanVar cells t a b idx := by
  cases a <;> simp only [argSpan, Atom.eval] at h <;> split at h <;> (try split at h) <;>
    simp_all [Span.ofVal]
  obtain ⟨v, hv, hspan⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp hspan
  exact ⟨_, rfl, rfl, ‹_›, v, hv, hs⟩

/-- Looking up a variable's type by its level returns the type stored at its index. -/
public theorem Ghost.varTy_level {g : Ghost} {idx : Nat} {var : Check.Var}
    (hvar : g.ctx.vars[idx]? = some var) : g.varTy (level g.ctx idx) = some var.ty := by
  have hidx := (List.getElem?_eq_some_iff.mp hvar).1
  unfold Ghost.varTy level
  grind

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

/-- Proof-only evidence that argument variable `x` and by-reference argument variable `y` are
distinct variables passed in `call`. -/
private structure LinkedArgPair (call : CallCtx) (x y : Nat) (varY : Check.Var) : Prop where
  /-- variable `x` appears among the call's arguments -/
  xMem : Atom.var x ∈ call.args
  /-- variable `y` is passed for a parameter of type `varY.ty` -/
  yZip : (varY.ty, Atom.var y) ∈ call.sig.params.zip call.args
  /-- variable `y` has binding `varY` in the checker context -/
  varAt : call.ghost.ctx.vars[y]? = some varY
  /-- parameter `y` is passed by reference -/
  byRef : varY.ty.isByRef = true
  /-- variables `x` and `y` have distinct levels -/
  ne : level call.ghost.ctx x ≠ level call.ghost.ctx y

/-- An argument variable has no loan on another argument variable passed for a reference or
slice parameter, because the checker would have refused passing the second. -/
private theorem GoodCall.not_linked {call : CallCtx} {x y : Nat} {varY : Check.Var}
    {spanX spanY : Span} (hc : GoodCall call) (hp : LinkedArgPair call x y varY) :
    call.ghost.linked (level call.ghost.ctx x) (level call.ghost.ctx y) ⟨[], spanX⟩ ⟨[], spanY⟩ =
      false := by
  have hacc := hc.access (Atom.var y, varY.ty) (mem_zip_swap hp.yZip)
  cases hl :
    call.ghost.linked (level call.ghost.ctx x) (level call.ghost.ctx y) ⟨[], spanX⟩ ⟨[], spanY⟩
  · rfl
  obtain ⟨loan, hloan, link⟩ := Ghost.linked_iff.mp hl
  have hfree :=
    access_var_ok hacc loan hloan (by simp [link.holder, mem_atomLevels hp.xMem])
      (by grind [link.holder, hp.ne]) link.targetRoot
  have hexcl := exclusiveAt_var hp.varAt hp.byRef (span := spanY)
  have := link.targetExcl
  simp_all

/-- A by-reference argument variable in a good call appears in `Ghost.heldAt`. -/
private theorem GoodCall.varHeld {call : CallCtx} (hc : GoodCall call) {idx : Nat} {s : Span}
    (hidx : idx < call.ghost.ctx.vars.length)
    (hs : ∃ v, call.state.cells[idx]? = some v ∧ Span.ofVal v = some s) :
    (level call.ghost.ctx idx, ⟨[], s⟩) ∈ call.ghost.heldAt call.state := by
  obtain ⟨v, hv, hspan⟩ := hs
  exact
    mem_heldAt (by grind [level])
      ⟨v, by rwa [cellAt_var (Ghost.inv_iff.mp hc.inv).len hidx], by
        rw [held_of_ofVal hspan]
        exact .head _⟩

/-- Two arguments of a good call that pass spans do not conflict: they are apart or both shared. -/
private theorem GoodCall.pair_ok {call : CallCtx} (hc : GoodCall call) (width : Width) :
    ∀ {p q : Ty × Atom},
      List.Sublist [p, q] (call.sig.params.zip call.args) →
        ∀ b ∈ argSpan width call.state.cells p,
          ∀ b' ∈ argSpan width call.state.cells q,
            (!(b.2 || b'.2) || !b.1.overlaps b'.1) = true := by
  intro ⟨t, a⟩ ⟨t', a'⟩ hsub b hb b' hb'
  obtain ⟨x, hxV⟩ := argSpan_var hb
  obtain ⟨y, hyV⟩ := argSpan_var hb'
  cases hxV.isVar
  cases hyV.isVar
  have hmem : (t, .var x) ∈ call.sig.params.zip call.args := hsub.subset (by simp)
  have hmem' : (t', .var y) ∈ call.sig.params.zip call.args := hsub.subset (by simp)
  have hxa : Atom.var x ∈ call.args := (List.of_mem_zip hmem).2
  have hya : Atom.var y ∈ call.args := (List.of_mem_zip hmem').2
  obtain ⟨hlenTA, htys⟩ := checkArgs_ok hc.typed
  obtain ⟨var, hvar, rfl⟩ := atomTy_var (htys _ hmem)
  obtain ⟨var', hvar', rfl⟩ := atomTy_var (htys _ hmem')
  rw [hxV.isExcl, hyV.isExcl]
  by_cases hxy : x = y
  · subst hxy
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
  · have hx := (List.getElem?_eq_some_iff.mp hvar).1
    have hy := (List.getElem?_eq_some_iff.mp hvar').1
    have hne : level call.ghost.ctx x ≠ level call.ghost.ctx y := by grind [level]
    have hpair :=
      (Ghost.inv_iff.mp hc.inv).pairs _ (hc.varHeld hx hxV.hasSpan) _ (hc.varHeld hy hyV.hasSpan)
    have hnlXY := hc.not_linked (spanX := b.1) (spanY := b'.1) ⟨hxa, hmem', hvar', hyV.isByRef, hne⟩
    have hnlYX :=
      hc.not_linked (spanX := b'.1) (spanY := b.1) ⟨hya, hmem, hvar, hxV.isByRef, hne.symm⟩
    simp only [Ghost.pairOk, hnlXY, hnlYX, exclusiveAt_var hvar hxV.isByRef,
      exclusiveAt_var hvar' hyV.isByRef, Bool.or_false, Bool.not_and] at hpair
    cases hov : b.1.overlaps b'.1
    · simp
    · simp_all [Span.touches_of_overlaps hov, mem_atomLevels hxa, mem_atomLevels hya]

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
public theorem statement_of_preserved (h : Preserved) : Statement :=
  fun ctx callable f args world hp _ hv =>
  let ⟨cv, hcv, hc⟩ := mem_fnCVisits ⟨ctx, callable, f, args, world⟩ hv
  by simpa [← hc] using good_sound ctx.width cv (h ctx callable f args world hp cv hcv)

end Millipede.Borrow.NoAlias
