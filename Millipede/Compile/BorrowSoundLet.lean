module

public import Millipede.Compile.BorrowSoundDrop

/-!
# Bindings keep the invariant

A `let` binds the value of its first term as a new variable, runs its body, and drops the
variable, and an enum `match` binds the payload of the matched constructor and runs that arm.
`letIn_keeps` and `matchEnum_keeps` prove that both keep the invariant when their parts do.

The variable is dropped from under the body's value by `Ghost.Inv.drop`, which needs the value
to hold no reference into the variable's cell. `noRef_of_escape` proves it from the check
`Borrow.escape` makes: a reference into the cell would be covered by a loan rooted at the
variable, which `escape` refuses unless the variable holds references, and no reference points
into a cell that holds references. `letIn_below` states the same of a run of a `let`, in the
form the lowering proof uses.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## No reference into a dropped variable -/

/-- `Borrow.escape` keeps every place not rooted at the variable going out of scope. -/
theorem escape_keep {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) : ∀ x ∈ targets, x.root ≠ lvl → x ∈ t := by
  unfold escape at h
  split at h
  · cases h; intro x hx _; exact hx
  · split at h
    · cases h; intro x hx hne; simp [List.mem_filter, hx, hne]
    · cases h

/-- When the places a value points at pass `Borrow.escape` at a variable pushed below the value,
the value holds no reference into that variable's cell. -/
theorem noRef_of_escape {g : Ghost} {p q : Pushed} {live : List Nat} {st : State}
    {binder : String} {t' : List Target}
    (hinv : ((g.pushed p).pushed q).Inv live ((st.push p.v).push q.v))
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (hesc : escape g.ctx.vars.length p.ty binder q.targets = .ok t') :
    ∀ x ∈ held q.v, x.span.path.root ≠ st.cells.length := by
  intro x hx heq
  have hlen : st.cells.length = g.base + g.ctx.vars.length := by
    have := hinv.len
    simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at this
    omega
  have hlen1 : (st.push p.v).cells.length =
      (g.pushed p).base + (g.pushed p).ctx.vars.length := by
    simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hlen]; omega
  have hmem : (g.ctx.vars.length + 1, x) ∈
      ((g.pushed p).pushed q).heldAt ((st.push p.v).push q.v) := by
    have h1 : ((g.pushed p).pushed q).heldAt ((st.push p.v).push q.v) =
        ((g.pushed p).pushVar q.ty q.binder).heldAt ((st.push p.v).push q.v) := rfl
    rw [h1, Ghost.heldAt_push _ _ hlen1]
    simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, hx]
  have hc := hinv.covered _ hmem
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hc
  have hb : ((g.pushed p).pushed q).base = g.base := rfl
  rw [hb] at hc
  rcases hc with h1 | ⟨l, hl, ⟨⟨⟨hh, hroot⟩, _⟩, _⟩⟩
  · omega
  · -- the loan is one of the value's, on a place rooted at the dropped variable
    simp only [Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons, List.mem_append,
      List.mem_map] at hl
    rcases hl with ⟨t, ht, rfl⟩ | ⟨t, _, rfl⟩ | hl
    · have hroot' : t.root = g.ctx.vars.length := by simp at hroot; omega
      unfold escape at hesc
      split at hesc
      · rename_i hall
        have := List.all_eq_true.mp hall t ht
        simp [hroot'] at this
      · split at hesc
        · -- the dropped variable holds references, so no reference points into its cell
          rename_i hr
          have hcell := (hinv.cells q.v (by simp [State.push])).2 x hx
          have hat : ((st.push p.v).push q.v).cellAt st.cells.length = some p.v := by
            rw [cellAt_push, cellAt_push]; simp [State.push]
          rw [heq, hat] at hcell
          have hshape := hinv.shapes g.ctx.vars.length p.ty p.v
            (by
              have := Ghost.varTy_pushVar (g.pushed p) q.ty q.binder (h := g.ctx.vars.length)
                (by simp [Ghost.pushed, Ghost.pushVar, Check.Ctx.push])
              rw [show ((g.pushed p).pushed q).varTy g.ctx.vars.length =
                ((g.pushed p).pushVar q.ty q.binder).varTy g.ctx.vars.length from rfl, this]
              exact Ghost.varTy_pushed_top g p)
            (by rw [hb, ← hlen, hat])
          have := holdsRef_of_shapeOk hshape (by simpa using hcell)
          simp_all
        · cases hesc
    · simp at hh
    · have := hscope l hl; omega

/-! ## Leaving a variable's scope -/

/-- A term that binds a variable and runs `body` with it in scope, as the checks see it: the
term is accepted, the places the body's value points at, once the variable goes out of scope,
are among the term's, and the term's type is the body's. This is proof-only evidence. -/
structure Scoped (g : Ghost) (e body : Exp) (p : Pushed) (targets : List Target) : Prop where
  /-- every loan's holder is in scope and no younger than its place's root -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- the borrow checker accepts the term -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets
  /-- the places of the body's value that `Borrow.escape` keeps are among the term's -/
  escapes : ∀ tV, borrowExp (g.pushed p).borrowCtx (g.pushed p).loans g.liveAfter body = .ok tV →
    ∃ what t, escape g.ctx.vars.length p.ty what tV = .ok t ∧ ∀ x ∈ t, x ∈ targets
  /-- the term has the type of the body's value -/
  typed : ∀ ty, Check.typeOf (g.pushed p).ctx body = .ok (some ty) →
    Check.typeOf g.ctx e = .ok (some ty)

/-- The outcome of the body of a term that binds a variable keeps the invariant for the term
once the variable is popped: a value is pushed in place of the variable by `Ghost.Inv.drop`,
whose value holds no reference into the variable's cell by `noRef_of_escape`, and an early exit
drops the variable with its loans. -/
theorem Scoped.post {g : Ghost} {e body : Exp} {p : Pushed} {targets : List Target}
    (hs : Scoped g e body p targets) {out : Outcome} (h : (g.pushed p).post body out = true) :
    g.post e out.pop = true := by
  obtain ⟨sig, st⟩ := out
  have hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length := fun l hl => (hs.scope l hl).1
  cases sig with
  | normal w =>
    obtain ⟨tyw, tW, htyw, hW, hinv⟩ := post_normal.mp h
    obtain ⟨_, _, hesc, hsub⟩ := hs.escapes tW hW
    refine post_normal.mpr ⟨tyw, targets, hs.typed tyw htyw, hs.borrowed, ?_⟩
    have hlen := hinv.len
    cases hc : st.cells with
    | nil =>
      simp [State.push, hc, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen
      omega
    | cons u rest =>
      rw [State.eq_push_pop hc] at hinv
      have hinv' : ((g.pushed { p with v := u }).pushed ⟨tyw, .local, tW, w⟩).Inv
          (g.liveAfter ++ [g.ctx.vars.length + 1]) ((st.pop.push u).push w) :=
        Ghost.Inv.congr hinv rfl rfl rfl
      exact Ghost.Inv.drop (d := ⟨st.pop, { p with v := u }, ⟨tyw, .local, tW, w⟩, targets⟩)
        { inv := hinv'
          scope := hscope
          noRef := noRef_of_escape hinv' hscope hesc
          keep := fun x hx hne => hsub x (escape_keep hesc x hx hne)
          rooted := fun x hx => Nat.le_trans
            (borrowExp_le e (fun l hl => (hs.scope l hl).2) hs.borrowed x hx) (Nat.sub_le _ _)
          live := fun h hh => by simp at hh ⊢; grind }
  | brk | cont | ret r =>
    rw [post_exit (by simp)] at h
    rw [post_exit (by simp [Outcome.pop])]
    have hinv := Ghost.inv_iff.mp h
    have hlen := hinv.len
    cases hc : st.cells with
    | nil => simp [hc, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen
    | cons u rest =>
      rw [State.eq_push_pop hc] at hinv
      exact Ghost.inv_iff.mpr (Ghost.inv_pop (by simp) hscope hinv)

/-! ## `let` -/

theorem typeOf_letIn {c : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf c (.letIn ty bound body) = .ok t) :
    ∃ tb, Check.typeOf c bound = .ok tb ∧
      ∀ tyb, tb = some tyb → tyb = ty ∧ Check.typeOf (c.push ty .local) body = .ok t := by
  simp only [Check.typeOf] at h
  split at h
  · split at h
    · obtain ⟨_, h, _⟩ := bind_eq_ok h
      exact absurd h throw_ne_ok
    · obtain ⟨tb, htb, h⟩ := bind_eq_ok h
      refine ⟨tb, htb, fun tyb htyb => ?_⟩
      subst htyb
      simp only at h
      split at h
      · rename_i heq
        exact ⟨eq_of_beq heq, h⟩
      · obtain ⟨_, h, _⟩ := bind_eq_ok h
        exact absurd h throw_ne_ok
  · first
    | exact absurd h throw_ne_ok
    | (obtain ⟨_, h, _⟩ := bind_eq_ok h; exact absurd h throw_ne_ok)

theorem borrowExp_letIn {c : Check.Ctx} {loans : List Loan} {live : List Nat} {ty : Ty}
    {bound body : Exp} {t : List Target}
    (h : borrowExp c loans live (.letIn ty bound body) = .ok t) :
    ∃ tB tV, borrowExp c loans (live ++ usedLevels (c.push ty .local) body) bound = .ok tB ∧
      borrowExp (c.push ty .local) (tB.map (⟨c.vars.length, ·⟩) ++ loans) live body = .ok tV ∧
      escape c.vars.length ty "a `let`" tV = .ok t := by
  simp only [borrowExp] at h
  obtain ⟨tB, hB, h⟩ := bind_eq_ok h
  obtain ⟨tV, hV, h⟩ := bind_eq_ok h
  have hn : (c.push ty .local).vars.length - 1 = c.vars.length := by simp [Check.Ctx.push]
  rw [hn] at hV h
  exact ⟨tB, tV, hB, hV, h⟩

/-- The checker's state at a `let`'s body, as `cvisits` gives it. -/
theorem cvisits_letIn (ctx : Ctx) (g : Ghost) (ty : Ty) (bound body : Exp) (st : State)
    {tB : List Target}
    (hB : borrowExp g.borrowCtx g.loans (g.liveAfter ++ usedLevels (g.ctx.push ty .local) body)
      bound = .ok tB) :
    cvisits ctx g (.letIn ty bound body) st =
      ⟨⟨.letIn ty bound body, st⟩, g⟩ ::
        cvisits ctx { g with liveAfter := g.liveAfter ++ usedLevels (g.ctx.push ty .local) body }
          bound st.tick ++
        match bound.eval ctx st.tick with
        | some ⟨.normal v, st'⟩ =>
          cvisits ctx (g.pushed ⟨ty, .local, tB, v⟩) body (st'.push v)
        | _ => [] := by
  rw [cvisits]
  simp only [hB, Except.toOption, Option.getD_some]
  rfl

/-- A `let` keeps the invariant when its bound term and its body do: the bound term runs with
the body's variables live after it, its value is pushed as the new variable with the places it
points at as loans, and the body's value is pushed in place of the variable when the body
finishes. -/
theorem letIn_keeps (ctx : Ctx) (ty : Ty) (bound body : Exp) (hkb : Keeps ctx bound)
    (hkd : Keeps ctx body) : Keeps ctx (.letIn ty bound body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tb, htb, hbody⟩ := typeOf_letIn ht
  obtain ⟨tB, tV, hB, hV, hesc⟩ := borrowExp_letIn hb
  rw [usedLevels_congr body (c := g.borrowCtx.push ty .local) (c' := g.ctx.push ty .local)
    rfl] at hB
  -- the bound term runs with the body's variables live after it
  let gb : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels (g.ctx.push ty .local) body }
  have hgoodB : CVisit.good ⟨⟨bound, st.tick⟩, gb⟩ = true := by
    refine good_iff.mpr ⟨(hgood.inv.tick.mono ?_).withLive _, ⟨tb, htb⟩, ⟨tB, hB⟩⟩
    intro x hx
    simp only [gb, usedLevels, List.mem_append] at hx ⊢
    rcases hx with (h | h) | h <;> simp [h]
  obtain ⟨hvisB, hpostB⟩ := hkb gb st.tick
    (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls) hgoodB
  -- after the bound term, the body runs from a good visit with the new variable
  have hstart : ∀ v st', bound.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      Check.typeOf (g.ctx.push ty .local) body = .ok t ∧
      (∀ cv ∈ cvisits ctx (g.pushed ⟨ty, .local, tB, v⟩) body (st'.push v), cv.good = true) ∧
        ∀ out, body.eval ctx (st'.push v) = some out →
          (g.pushed ⟨ty, .local, tB, v⟩).post body out = true := by
    intro v st' hev
    obtain ⟨tyb, tB', htyb, hB', hinv⟩ := post_normal.mp (hpostB _ hev)
    cases hB'.symm.trans hB
    rw [htb] at htyb
    obtain ⟨rfl, hbody'⟩ := hbody tyb (by cases htyb; rfl)
    refine ⟨hbody', hkd _ _ (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls)
      (good_iff.mpr ⟨Ghost.Inv.congr (hinv.mono ?_) rfl rfl rfl, ⟨t, hbody'⟩, ⟨tV, hV⟩⟩)⟩
    intro x hx
    simp only [gb, List.mem_append, List.mem_singleton] at hx ⊢
    exact .inl hx
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits_letIn ctx g ty bound body st hB] at hcv
    simp only [List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisB cv hcv
    · split at hcv
      · exact (hstart _ _ ‹_›).2.1 cv hcv
      · simp at hcv
  · simp only [Exp.eval] at hout
    split at hout
    · rename_i v st' hev
      obtain ⟨o, hbev, rfl⟩ := Option.map_eq_some_iff.mp hout
      refine Scoped.post (p := ⟨ty, .local, tB, v⟩) ⟨hgood.inv.scope, hb, fun tW hW => ?_,
        fun tyw htyw => ht.trans ((hstart v st' hev).1.symm.trans htyw)⟩
        ((hstart v st' hev).2.2 o hbev)
      cases hW.symm.trans hV
      exact ⟨_, _, hesc, fun _ => id⟩
    · rename_i sig st' hne hev
      cases hout
      have hnorm : ∀ v, sig ≠ .normal v := fun v h => hne v (by subst h; rfl)
      have := hpostB _ hev
      rw [post_exit hnorm] at this ⊢
      exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono (fun x hx => by
        simp only [gb, List.mem_append]; exact .inl hx)).ofWithLive
    · simp at hout

/-! ## Enum `match` -/

/-- The arm of an enum `match` the types accept has a payload type and a type, which is the
`match`'s when it finishes normally. -/
theorem armsTy_at {c : Check.Ctx} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.armsTy c payloads arms = .ok r → armAt arms k = some arm →
      ∃ pty, payloads.get? k = some pty ∧ (∃ t, Check.typeOf (c.push pty .payload) arm = .ok t) ∧
        ∀ ty, Check.typeOf (c.push pty .payload) arm = .ok (some ty) → r = some ty
  | .nil, _, _, _, _, h, _ => by cases ‹ExpList› <;> simp [Check.armsTy] at h
  | .cons _ _, .nil, _, _, _, _, hat => by simp [armAt] at hat
  | .cons t ts, .cons a rest, k, arm, r, h, hat => by
    cases rest with
    | nil =>
      cases k with
      | zero =>
        simp [armAt] at hat; subst hat
        cases ts with
        | nil =>
          simp only [Check.armsTy] at h
          exact ⟨t, rfl, ⟨r, h⟩, fun ty hty => by rw [h] at hty; cases hty; rfl⟩
        | cons t' ts' =>
          simp only [Check.armsTy] at h
          obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
          exact ⟨t, rfl, ⟨t1, ht1⟩, fun ty hty => (join_ok h).1 ty
            (by rw [ht1] at hty; cases hty; rfl)⟩
      | succ k => simp [armAt] at hat
    | cons a' rest' =>
      simp only [Check.armsTy] at h
      obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
      obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
      have hj := join_ok h
      cases k with
      | zero =>
        simp [armAt] at hat; subst hat
        exact ⟨t, rfl, ⟨t1, ht1⟩, fun ty hty => hj.1 ty (by rw [ht1] at hty; cases hty; rfl)⟩
      | succ k =>
        obtain ⟨pty, hp, h1, h2⟩ := armsTy_at ht2 hat
        exact ⟨pty, hp, h1, fun ty hty => hj.2 ty (h2 ty hty)⟩

/-- The arm of an enum `match` the borrow checker accepts is accepted with its payload bound, and
the places its value points at, once the payload goes out of scope, are among the `match`'s. -/
theorem borrowArms_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty} {ts : List Target},
      borrowArms c loans live payloads arms = .ok ts → armAt arms k = some arm →
      payloads.get? k = some pty →
      ∃ tk tk', borrowExp (c.push pty .payload) loans live arm = .ok tk ∧
        escape c.vars.length pty "a `match` arm" tk = .ok tk' ∧ ∀ x ∈ tk', x ∈ ts
  | _, .nil, _, _, _, _, _, hat, _ => by simp [armAt] at hat
  | .nil, .cons _ _, _, _, _, _, h, _, _ => by simp [borrowArms] at h
  | .cons t ts, .cons a rest, k, arm, pty, ts', h, hat, hp => by
    simp only [borrowArms] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    obtain ⟨t3, ht3, h⟩ := bind_eq_ok h
    have h := pure_eq_ok h
    subst h
    cases k with
    | zero =>
      simp [armAt] at hat; subst hat
      simp [TyList.get?] at hp; subst hp
      exact ⟨t1, t2, ht1, ht2, fun x hx => List.mem_append_left _ hx⟩
    | succ k =>
      obtain ⟨tk, tk', h1, h2, h3⟩ := borrowArms_at ht3 hat hp
      exact ⟨tk, tk', h1, h2, fun x hx => List.mem_append_right _ (h3 x hx)⟩

/-- An enum `match` keeps the invariant when its arms do: the matched constructor's payload,
which holds no reference because the enum's type holds none, is pushed as the arm's variable, and
dropped from under the arm's value when the arm finishes. -/
theorem matchEnum_keeps (ctx : Ctx) (scrut : Place) (arms : ExpList) (hka : KeepsArms ctx arms) :
    Keeps ctx (.matchEnum scrut arms) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  -- the scrutinee is an enum, and the checks accept the arms
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨sty, hpt, ht'⟩ := bind_eq_ok ht'
  split at ht'
  rotate_left
  · exact absurd ht' throw_ne_ok
  rename_i _ payloads lin
  have hbA : borrowArms g.borrowCtx g.loans g.liveAfter payloads arms = .ok targets := by
    simp only [borrowExp] at hb
    obtain ⟨ty, hty, hb⟩ := bind_eq_ok (bind_unit_ok hb)
    rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl scrut, hpt] at hty
    cases hty
    exact hb
  -- the arm of the constructor found at the scrutinee runs with its payload bound
  have harm : ∀ path tag payload, scrut.resolve ctx.width st = some path →
      st.get path = some (.enum tag payload) → ∀ arm, armAt arms tag = some arm →
      (∀ cv ∈ cvisits ctx (g.arm payloads tag) arm (st.tick.push payload), cv.good = true) ∧
        ∀ out, arm.eval ctx (st.tick.push payload) = some out →
          g.post (.matchEnum scrut arms) out.pop = true := by
    intro path tag payload hres hget arm hat
    obtain ⟨pty, hpty, htyA, hsameTy⟩ := armsTy_at ht' hat
    obtain ⟨tk, tk', hbk, hesc, hsub⟩ := borrowArms_at hbA hat hpty
    -- the payload holds no reference, because the enum's type holds none
    have hplace := resolve_placeAt (width := ctx.width) hgood.inv hpt hres
    have hfree := hplace.ty.enum
    have hpay : refFree payload = true := by
      simpa [refFree, pointsBelow] using refFree_of_shapeOk hfree (hplace.shape _ hget)
    have hgarm : g.arm payloads tag = g.pushVar pty .payload := by
      simp [Ghost.arm, Ghost.pushVar, hpty]
    rw [hgarm]
    have hgoodA : Good (g.pushVar pty .payload) arm (st.tick.push payload) := by
      refine ⟨hgood.inv.tick.pushRefFree hpay
        (holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hfree) hpty) .payload _ ?_,
        htyA, ⟨tk, hbk⟩⟩
      intro x hx hlt
      simp only [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact .inl hx
      · right
        simp only [usedLevels, List.mem_append]
        right
        refine usedArms_at hat x ?_
        rw [usedLevels_congr arm (c' := g.ctx.push pty .payload) (by simp [Check.Ctx.push])]
        exact hx
    obtain ⟨hvis, hpost⟩ := keepsArms_at hka hat _ _ (callsRefFree_of_sub
      (fun s hs => by simp only [Exp.callees]; exact callees_at hat s hs) hcalls)
      (good_iff.mpr hgoodA)
    refine ⟨hvis, fun out hout => Scoped.post (p := ⟨pty, .payload, [], .unit⟩)
      ⟨hgood.inv.scope, hb, fun tW hW => ?_, fun tyw htyw => by rw [ht, hsameTy tyw htyw]⟩
      (hpost out hout)⟩
    cases hW.symm.trans hbk
    exact ⟨_, _, hesc, hsub⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits] at hcv
    simp only [hpt, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv
      · rename_i path hres
        split at hcv
        · rename_i tag payload hget
          rw [cvisitArm_eq] at hcv
          split at hcv
          · rename_i arm hat
            exact (harm path tag payload hres hget arm hat).1 cv hcv
          · simp at hcv
        · simp at hcv
      · simp at hcv
  · simp only [Exp.eval] at hout
    split at hout
    · rename_i path hres
      split at hout
      · rename_i tag payload hget
        rw [evalArm_eq] at hout
        simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hout
        obtain ⟨o, ⟨arm, hat, hev⟩, rfl⟩ := hout
        exact (harm path tag payload hres hget arm hat).2 o hev
      · simp at hout
    · simp at hout

end Millipede.Borrow.NoAlias
