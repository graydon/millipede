module

public import Millipede.Opt.Rewrite

@[expose] public section

/-!
# A call with one `&mut` argument as a borrow

A call `let x := f(&mut p, a₁, …); k` whose other arguments are owned atoms means the same as the
mutable borrow `let x := { let r = &mut p; body }; k`, where `body` is `f`'s body with its `&mut`
parameter replaced by the borrow's binder `r` and its owned parameters by the argument atoms. The
callee hands back a tuple `(y, (m, ()))` of its result and the final value of the parameter, while
a borrow's body hands back the pair `(y, m)`, so each tail constructor of the body is replaced by
the constructor of that pair, `Ctor.untup`. `RArgs.oneMut?` recognises such arguments,
`Exp.retail` replaces the tail constructors, and `inline` uses both at each call with references.
An owned argument that is the root of the borrowed place is refused, because the borrow makes the
root unreadable.

## Theorem map

`RArgs.oneMut?_good` says that `RArgs.oneMut?` gives a right `OneMut` (`OneMut.Good`).
`Exp.retail_denote`, `Exp.retail_safe` and `Exp.retail_steps` say that replacing the tail
constructors keeps the meaning, the obligations and the steps, and Rules.lean combines them into
`refBody_denote` and `refBody_safe`.
-/

namespace Millipede.Opt

open Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} {varTypes : List Ty}

/-! ## The substitution of the parameters -/

/-- Maps a callee's first parameter to the atom `a`, never written, and the others by `substMap`. -/
def Sub.own {scopeTypes ps : List Ty} {s : Ty} (a : Atom scopeTypes s) (substMap : Sub ps scopeTypes) : Sub (s :: ps) scopeTypes where
  atomOf := fun {_} m => match m with
    | .here => some a
    | .there m => substMap.atomOf m
  varOf := fun {_} m => match m with
    | .here => none
    | .there m => substMap.varOf m
  atomOf_var := fun m x h => by
    cases m with
    | here => cases h
    | there m => exact substMap.atomOf_var m x h

/-- The substitution of no parameters. -/
def Sub.empty {scopeTypes : List Ty} : Sub [] scopeTypes where
  atomOf := nofun
  varOf := nofun
  atomOf_var := nofun

/-- Maps a callee's first parameter, passed `&mut`, to the binder of a mutable borrow, where it is
read and written, and the others by `substMap`. -/
def Sub.mutHere {ps : List Ty} {t : Ty} (substMap : Sub ps (t :: varTypes)) : Sub (t :: ps) (t :: varTypes) where
  atomOf := fun {_} m => match m with
    | .here => some (.var .here)
    | .there m => substMap.atomOf m
  varOf := fun {_} m => match m with
    | .here => some .here
    | .there m => substMap.varOf m
  atomOf_var := fun m x h => by
    cases m with
    | here => cases h; rfl
    | there m => exact substMap.atomOf_var m x h

/-- Whether an atom reads variable `x`. -/
def _root_.Millipede.Atom.reads {t : Ty} (x : Nat) : Atom varTypes t → Bool
  | .var m => m.idx == x
  | .lit _ => false

/-- When every argument is owned and none reads variable `x`, the substitution of the parameters
by the argument atoms under one more binder `s`. -/
def _root_.Millipede.RArgs.ownSub (s : Ty) (x : Nat) :
    {ps os : List Ty} → RArgs varTypes ps os → Option (Sub ps (s :: varTypes) ×' (os = []))
  | _, _, .nil => some ⟨Sub.empty, rfl⟩
  | _, _, .own a as =>
    if a.reads x then none else (as.ownSub s x).map fun substMap => ⟨Sub.own a.shift substMap.1, substMap.2⟩
  | _, _, .shr _ _ => none
  | _, _, .mut _ _ => none

/-- The arguments of a call with one `&mut` argument, the place `p` of type `t`, and owned
others, with the substitution of the callee's parameters into the body of a borrow of `p`. This
is data with one proof, `hos`. -/
structure OneMut (varTypes ps os : List Ty) where
  /-- the type of the borrowed place -/
  t : Ty
  /-- the call hands back one value, of type `t` -/
  hos : os = [t]
  /-- the place the call borrows mutably -/
  p : Place varTypes t
  /-- the substitution of the callee's parameters into the borrow's body -/
  substMap : Sub ps (t :: varTypes)

/-- Whether values of the type are views, which have the shape of `Slots`. A view is used only
through its elements inside a borrow, while a callee may pass its view parameter on whole. -/
def _root_.Millipede.Ty.slotsShape (t : Ty) : Bool :=
  match t.data.shape with
  | .slots _ _ => true
  | _ => false

/-- The arguments when exactly one is `&mut` and not a view, the others are owned, and no owned
argument is the root of the borrowed place. -/
def _root_.Millipede.RArgs.oneMut? : {ps os : List Ty} → RArgs varTypes ps os → Option (OneMut varTypes ps os)
  | _, _, .nil => none
  | _, _, .own a as => as.oneMut?.bind fun om =>
    if a.reads om.p.root then none else some ⟨om.t, om.hos, om.p, Sub.own a.shift om.substMap⟩
  | _, _, .shr _ _ => none
  | _, _, .mut (t := t) p as =>
    if t.slotsShape then none
    else (as.ownSub _ p.root).map fun substMap => ⟨_, by rw [substMap.2], p, Sub.mutHere substMap.1⟩

theorem _root_.Millipede.RArgs.ownSub_spec {s : Ty} {x : Nat} : ∀ {ps os : List Ty}
    (as : RArgs varTypes ps os) (substMap : Sub ps (s :: varTypes) ×' (os = [])), as.ownSub s x = some substMap →
    (∀ {u : Ty} (m : Mem u ps), substMap.1.varOf m = none) ∧
    (∀ {u : Ty} (m : Mem u ps) (y : Mem u (s :: varTypes)), substMap.1.atomOf m = some (.var y) → y.idx ≠ 0) ∧
    (∀ env v, substMap.1.Rel (as.denote env) (.cons v env)) ∧
    (∀ env vs, as.writeBack env vs = env)
  | _, _, .nil, substMap, h => by
    cases h
    refine ⟨fun m => ?_, fun m => ?_, fun _ _ _ m => ?_, fun _ _ => rfl⟩ <;> cases m
  | _, _, .own a as, substMap, h => by
    simp only [RArgs.ownSub] at h
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨substMap', h', rfl⟩ := h
      obtain ⟨hg, hf, hr, hw⟩ := as.ownSub_spec substMap' h'
      refine ⟨fun m => ?_, fun m y hy => ?_, fun env v => ?_, fun env vs => hw env vs⟩
      · cases m with
        | here => rfl
        | there m => exact hg m
      · cases m with
        | here =>
          cases a <;> simp only [Sub.own, Atom.shift, Option.some.injEq, Atom.var.injEq,
            reduceCtorEq] at hy
          subst hy; simp [Mem.idx]
        | there m => exact hf m y hy
      · intro u m b hb
        cases m with
        | here => cases hb; cases a <;> rfl
        | there m => exact hr env v m b hb
  | _, _, .shr _ _, _, h => by cases h
  | _, _, .mut _ _, _, h => by cases h

/-- What `RArgs.oneMut?` gives is right: the substitution relates the parameter values to the
borrow's environment and writes only the binder, the write-back of the call is the write of the
place, and the place's obligations and costs are among the call's. This is proof-only evidence. -/
structure OneMut.Good {ps os : List Ty} (om : OneMut varTypes ps os) (args : RArgs varTypes ps os) : Prop where
  /-- a variable that a parameter is mapped to is read by no other parameter -/
  inj : om.substMap.Inj
  /-- the only variable a parameter is mapped to is the borrow's binder -/
  gz : ∀ {u : Ty} (m : Mem u ps) (x : Mem u (om.t :: varTypes)), om.substMap.varOf m = some x → x.idx = 0
  /-- the substitution relates the parameter values to the borrow's environment -/
  rel : ∀ env, om.substMap.Rel (args.denote env) (.cons (om.p.get env) env)
  /-- the call's write-back is the write of the place -/
  back : ∀ env vs, args.writeBack env vs =
    om.p.set env (cast (congrArg (fun os => (Ty.tup os).carrier) om.hos) vs).1
  /-- the place's obligations hold where the call's do -/
  ok : ∀ env, args.ok env → om.p.ok env
  /-- the place is no deeper than the call's arguments -/
  depth : om.p.depth ≤ args.depth
  /-- the call has at least one reference argument -/
  refs : 1 ≤ args.refs

theorem _root_.Millipede.RArgs.oneMut?_good : ∀ {ps os : List Ty} (args : RArgs varTypes ps os)
    (om : OneMut varTypes ps os), args.oneMut? = some om → om.Good args
  | _, _, .nil, _, h => by cases h
  | _, _, .shr _ _, _, h => by cases h
  | _, _, .own a as, om, h => by
    simp only [RArgs.oneMut?, Option.bind_eq_some_iff] at h
    obtain ⟨om', h', h⟩ := h
    split at h
    · cases h
    · cases h
      have g := as.oneMut?_good om' h'
      refine ⟨fun m₁ m₂ x y h₁ h₂ he => ?_, fun m x hx => ?_, fun env => ?_, g.back, g.ok,
        g.depth, g.refs⟩
      · cases m₁ with
        | here => cases h₁
        | there m₁ =>
          cases m₂ with
          | here =>
            have := g.gz m₁ x h₁
            cases a <;> simp only [Sub.own, Atom.shift, Option.some.injEq, Atom.var.injEq,
              reduceCtorEq] at h₂
            subst h₂; simp [Mem.idx] at he; omega
          | there m₂ =>
            have := g.inj m₁ m₂ x y h₁ h₂ he
            simp only [Mem.idx]; omega
      · cases m with
        | here => cases hx
        | there m => exact g.gz m x hx
      · intro u m b hb
        cases m with
        | here => cases hb; cases a <;> rfl
        | there m => exact g.rel env m b hb
  | _, _, .mut p as, om, h => by
    simp only [RArgs.oneMut?] at h
    split at h
    · cases h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨substMap, hσ, rfl⟩ := h
    obtain ⟨hg, hf, hr, hw⟩ := as.ownSub_spec substMap hσ
    obtain ⟨substMap, hn⟩ := substMap
    subst hn
    refine ⟨fun m₁ m₂ x y h₁ h₂ he => ?_, fun m x hx => ?_, fun env => ?_, fun env vs => ?_,
      fun env h => h.1, by simp [RArgs.depth], by simp [RArgs.refs]⟩
    · cases m₁ with
      | here =>
        cases h₁
        cases m₂ with
        | here => rfl
        | there m₂ => exact absurd he.symm (hf m₂ y h₂)
      | there m₁ => exact nomatch h₁.symm.trans (hg m₁)
    · cases m with
      | here => cases hx; rfl
      | there m => exact nomatch hx.symm.trans (hg m)
    · intro u m b hb
      cases m with
      | here => cases hb; rfl
      | there m => exact hr env _ m b hb
    · simp only [RArgs.writeBack, hw]; rfl

/-! ## The hand-back of a borrow -/

/-- The pair `(a, m)` of a tuple `(a, (m, ()))`. -/
def untupV {r m : Ty} (x : (Ty.pair r (Ty.tup [m])).carrier) : (Ty.pair r m).carrier :=
  (x.1, x.2.1)

/-- The term with each tail constructor `c` of a tuple `(a, (m, ()))` replaced by `c.untup`, which
builds the pair `(a, m)`, or `none` when some tail is not a tuple constructor with a law. -/
def _root_.Millipede.Exp.retail {r m : Ty} :
    {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → t = .pair r (.tup [m]) → Option (Exp fnSigs varTypes (.pair r m))
  | _, _, .mk c args, h =>
    if c.kind = .tuple ∧ c.law.isSome then some (.mk (h ▸ c).untup args) else none
  | _, _, .let_ e₁ e₂, h => (e₂.retail h).map (.let_ e₁)
  | _, _, .ite c e₁ e₂, h => (e₁.retail h).bind fun a => (e₂.retail h).map (.ite c a)
  | _, _, .match_ s eE eO, h => (eE.retail h).bind fun a => (eO.retail h).map (.match_ s a)
  | _, _, .extMut sig args k, h => (k.retail h).map (.extMut sig args)
  | _, _, .assign p a k, h => (k.retail h).map (.assign p a)
  | _, _, .case s sp eP eQ, h => (eP.retail h).bind fun a => (eQ.retail h).map (.case s sp a)
  | _, _, .put p i a k, h => (k.retail h).map (.put p i a)
  | _, _, .take (dflt := _) p i k, h => (k.retail h).map (.take p i)
  | _, _, .borrowShr p b k, h => (k.retail h).map (.borrowShr p b)
  | _, _, .borrowMut p b k, h => (k.retail h).map (.borrowMut p b)
  | _, _, .borrowMut2 p b k, h => (k.retail h).map (.borrowMut2 p b)
  | _, _, .callRefB n req b args k, h => (k.retail h).map (.callRefB n req b args)
  | _, _, .loop n cs init c b k, h => (k.retail h).map (.loop n cs init c b)
  | _, _, _, _ => none

theorem _root_.Millipede.Exp.retail_denote (oracle : Oracle) {r m : Ty} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : ∀ (h : t = .pair r (.tup [m])) {e' : Exp fnSigs varTypes (.pair r m)}, e.retail h = some e' →
      ∀ env w, e'.denote oracle calleeSems env w =
        (untupV (cast (congrArg Ty.carrier h) (e.denote oracle calleeSems env w).1), (e.denote oracle calleeSems env w).2) := by
  induction e <;> intro h e' he env w <;> simp only [Exp.retail, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at he
  case mk c args =>
    split at he
    · cases he; subst h; rfl
    · cases he
  all_goals first
    | (obtain ⟨k', hk, rfl⟩ := he; subst h; simp only [Exp.denote, *]; done)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h; simp only [Exp.denote, *]; done)
    | (cases he; done)
    | skip
  case ite c _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.denote]; cases c.denote env <;> simp only [ih₁ _ ha, ih₂ _ hb]
  case match_ s _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.denote]; cases s.denote env <;> simp only [Except.elim, ih₁ _ ha, ih₂ _ hb]
  case case s sp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.denote]; cases sp.split (s.denote env) <;> simp only [Sum.elim, ih₁ _ ha, ih₂ _ hb]

theorem _root_.Millipede.Exp.retail_safe (oracle : Oracle) {r m : Ty} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) : ∀ (h : t = .pair r (.tup [m])) {e' : Exp fnSigs varTypes (.pair r m)}, e.retail h = some e' →
      ∀ env w, e.safe oracle calleeSems env w → e'.safe oracle calleeSems env w := by
  induction e <;> intro h e' he env w hs <;> simp only [Exp.retail, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at he
  case mk c args =>
    split at he
    · cases he; trivial
    · cases he
  all_goals first
    | (cases he; done)
    | (obtain ⟨k', hk, rfl⟩ := he; subst h; simp only [Exp.safe] at hs ⊢; grind)
    | skip
  case ite c _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    exact ⟨fun hc => ih₁ _ ha env w (hs.1 hc), fun hc => ih₂ _ hb env w (hs.2 hc)⟩
  case match_ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    exact ⟨fun x hx => ih₁ _ ha _ w (hs.1 x hx), fun x hx => ih₂ _ hb _ w (hs.2 x hx)⟩
  case case ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    exact ⟨fun x hx => ih₁ _ ha _ w (hs.1 x hx), fun x hx => ih₂ _ hb _ w (hs.2 x hx)⟩

/-- A term with its tails replaced takes the steps of the original in the mode `split`, where a
tail constructor writes only its first argument. -/
theorem _root_.Millipede.Exp.retail_steps (oracle : Oracle) (costModel : CostModel) {r m : Ty} {varTypes : List Ty}
    {t : Ty} (e : Exp fnSigs varTypes t) : ∀ (h : t = .pair r (.tup [m])) {e' : Exp fnSigs varTypes (.pair r m)},
      e.retail h = some e' → ∀ env w,
        (e'.exec oracle calleeSems costModel calleeCosts .split env w).steps = (e.exec oracle calleeSems costModel calleeCosts .split env w).steps := by
  induction e <;> intro h e' he env w <;> simp only [Exp.retail, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at he
  case mk c args =>
    split at he
    · cases he; subst h; rfl
    · cases he
  all_goals first
    | (cases he; done)
    | (obtain ⟨k', hk, rfl⟩ := he; subst h; simp only [Exp.exec, Hb.up_split, *]; done)
    | skip
  case ite c _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.exec]; cases c.denote env <;> simp only [ih₁ _ ha, ih₂ _ hb]
  case match_ s _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.exec]; cases s.denote env <;> simp only [Hb.up_split, ih₁ _ ha, ih₂ _ hb]
  case case s sp _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, b, hb, rfl⟩ := he; subst h
    simp only [Exp.exec]; cases sp.split (s.denote env) <;> simp only [Hb.up_split, ih₁ _ ha, ih₂ _ hb]

end Millipede.Opt
