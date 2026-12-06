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

/-- What a `let` needs of its parts. This is proof-only evidence. -/
structure LetParts (ctx : Ctx) (bound body : Exp) : Prop where
  /-- the bound term keeps the invariant -/
  keepsBound : Keeps ctx bound
  /-- the body keeps the invariant -/
  keepsBody : Keeps ctx body
  /-- the functions the bound term calls give back no reference -/
  callsBound : CallsRefFree ctx bound
  /-- the functions the body calls give back no reference -/
  callsBody : CallsRefFree ctx body

/-- A `let` keeps the invariant when its bound term and its body do: the bound term runs with
the body's variables live after it, its value is pushed as the new variable with the places it
points at as loans, and the body's value is pushed in place of the variable when the body
finishes. Also, the body's value holds no reference into the variable's cell. -/
theorem letIn_run {ctx : Ctx} {g : Ghost} {ty : Ty} {bound body : Exp} {st : State}
    (hp : LetParts ctx bound body) (hgood : Good g (.letIn ty bound body) st) :
    (∀ cv ∈ cvisits ctx g (.letIn ty bound body) st, cv.good = true) ∧
      (∀ out, (Exp.letIn ty bound body).eval ctx st = some out →
        g.post (.letIn ty bound body) out = true) ∧
      ∀ v st', bound.eval ctx st.tick = some ⟨.normal v, st'⟩ → ∀ w st'',
        body.eval ctx (st'.push v) = some ⟨.normal w, st''⟩ →
          pointsBelow st'.cells.length w = true := by
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tb, htb, hbody⟩ := typeOf_letIn ht
  obtain ⟨tB, tV, hB, hV, hesc⟩ := borrowExp_letIn hb
  have hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length :=
    fun l hl => (hgood.inv.scope l hl).1
  have hinner : usedLevels (g.borrowCtx.push ty .local) body =
      usedLevels (g.ctx.push ty .local) body := usedLevels_congr body rfl
  rw [hinner] at hB
  -- the bound term's type is the variable's
  have hbodyTy : ∀ tyb, Check.typeOf g.ctx bound = .ok (some tyb) → tyb = ty ∧
      Check.typeOf (g.ctx.push ty .local) body = .ok t := by
    intro tyb h
    rw [htb] at h
    exact hbody tyb (by cases h; rfl)
  -- the bound term runs with the body's variables live after it
  let gb : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels (g.ctx.push ty .local) body }
  have hgoodB : CVisit.good ⟨⟨bound, st.tick⟩, gb⟩ = true := by
    refine good_iff.mpr ⟨(hgood.inv.tick.mono ?_).withLive _, ⟨tb, htb⟩, ⟨tB, hB⟩⟩
    intro x hx
    simp only [gb, usedLevels, List.mem_append] at hx ⊢
    rcases hx with (h | h) | h <;> simp [h]
  obtain ⟨hvisB, hpostB⟩ := hp.keepsBound gb st.tick hp.callsBound hgoodB
  -- after the bound term, the body runs from a good visit with the new variable
  have hstart : ∀ v st', bound.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      Good (g.pushed ⟨ty, .local, tB, v⟩) body (st'.push v) := by
    intro v st' hev
    obtain ⟨tyb, tB', htyb, hB', hinv⟩ := post_normal.mp (hpostB _ hev)
    have hB'' : tB' = tB := Except.ok.inj (hB'.symm.trans hB)
    subst hB''
    obtain ⟨hty, hbody'⟩ := hbodyTy tyb htyb
    rw [hty] at hinv
    refine ⟨Ghost.Inv.congr (hinv.mono ?_) rfl rfl rfl, ⟨t, hbody'⟩, ⟨tV, hV⟩⟩
    intro x hx
    simp only [gb, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr hx)
  -- the body's run
  have hbodyRun : ∀ v st', bound.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      (∀ cv ∈ cvisits ctx (g.pushed ⟨ty, .local, tB, v⟩) body (st'.push v), cv.good = true) ∧
      ∀ out, body.eval ctx (st'.push v) = some out →
        (g.pushed ⟨ty, .local, tB, v⟩).post body out = true :=
    fun v st' hev => hp.keepsBody _ _ hp.callsBody (good_iff.mpr (hstart v st' hev))
  -- when the body finishes normally, its value holds no reference into the variable's cell
  have hnoRef : ∀ v st', bound.eval ctx st.tick = some ⟨.normal v, st'⟩ → ∀ w st'',
      body.eval ctx (st'.push v) = some ⟨.normal w, st''⟩ →
      ∃ u, st'' = st''.pop.push u ∧ st''.pop.cells.length = st'.cells.length ∧
        ∃ tyw, Check.typeOf (g.ctx.push ty .local) body = .ok (some tyw) ∧
          ((g.pushed ⟨ty, .local, tB, u⟩).pushed ⟨tyw, .local, tV, w⟩).Inv
            (g.liveAfter ++ [g.ctx.vars.length + 1]) ((st''.pop.push u).push w) ∧
          ∀ x ∈ held w, x.span.path.root ≠ st''.pop.cells.length := by
    intro v st' hev w st'' hbev
    obtain ⟨tyw, tW, htyw, hW, hinv⟩ := post_normal.mp ((hbodyRun v st' hev).2 _ hbev)
    have hW' : tW = tV := Except.ok.inj (hW.symm.trans hV)
    subst hW'
    have hlen : st''.cells.length = g.base + g.ctx.vars.length + 1 := by
      have := hinv.len
      simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at this
      omega
    have hlen' : st'.cells.length = g.base + g.ctx.vars.length := by
      have := (hstart v st' hev).inv.len
      simp [State.push, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at this
      omega
    cases hc : st''.cells with
    | nil => rw [hc] at hlen; simp at hlen
    | cons u rest =>
      have heq := State.eq_push_pop hc
      refine ⟨u, heq, ?_, tyw, htyw, ?_, ?_⟩
      · simp [State.pop, hc] at hlen ⊢
        omega
      · rw [heq] at hinv
        exact Ghost.Inv.congr hinv rfl rfl rfl
      · rw [heq] at hinv
        exact noRef_of_escape (p := ⟨ty, .local, tB, u⟩) (q := ⟨tyw, .local, tW, w⟩)
          (Ghost.Inv.congr hinv rfl rfl rfl) hscope hesc
  refine ⟨?_, ?_, ?_⟩
  · -- the visits
    intro cv hcv
    rw [cvisits_letIn ctx g ty bound body st hB] at hcv
    simp only [List.mem_cons, List.mem_append] at hcv
    rcases hcv with (hcv | hcv) | hcv
    · subst hcv
      exact good_iff.mpr hgood
    · exact hvisB cv hcv
    · split at hcv
      · rename_i v st' hev
        exact (hbodyRun v st' hev).1 cv hcv
      · simp at hcv
  · -- the outcome
    intro out hout
    simp only [Exp.eval] at hout
    split at hout
    · rename_i v st' hev
      simp only [Option.map_eq_some_iff] at hout
      obtain ⟨o, hbev, rfl⟩ := hout
      obtain ⟨sig, st''⟩ := o
      cases sig with
      | normal w =>
        obtain ⟨u, hst, hlen, tyw, htyw, hinv, hno⟩ := hnoRef v st' hev w st'' hbev
        refine post_normal.mpr ⟨tyw, targets, ?_, hb, ?_⟩
        · obtain ⟨tyb, _, htyb, _, _⟩ := post_normal.mp (hpostB _ hev)
          obtain ⟨_, hbody'⟩ := hbodyTy tyb htyb
          rw [ht]
          rw [hbody'] at htyw
          exact htyw
        · -- the variable is dropped from under the body's value
          have hroots := borrowExp_le (.letIn ty bound body)
            (fun l hl => (hgood.inv.scope l hl).2) hb
          exact Ghost.Inv.drop (d := ⟨st''.pop, ⟨ty, .local, tB, u⟩, ⟨tyw, .local, tV, w⟩,
              targets⟩)
            { inv := hinv
              scope := hscope
              noRef := hno
              keep := escape_keep hesc
              rooted := fun x hx => Nat.le_trans (hroots x hx) (Nat.sub_le _ _)
              live := fun h hh => ⟨fun hlt => by
                  simp only [List.mem_append, List.mem_singleton] at hh ⊢
                  rcases hh with hh | hh
                  · exact .inl hh
                  · omega,
                fun _ => by simp⟩ }
      | brk | cont | ret r =>
        -- the body leaves early: the variable is dropped with its loans
        have hp' := (hbodyRun v st' hev).2 _ hbev
        rw [post_exit (by simp)] at hp'
        rw [post_exit (by simp [Outcome.pop])]
        have hinv := Ghost.inv_iff.mp hp'
        have hlen := hinv.len
        cases hc : st''.cells with
        | nil => simp [hc, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen
        | cons u rest =>
          have heq := State.eq_push_pop hc
          rw [heq] at hinv
          exact Ghost.inv_iff.mpr (Ghost.inv_pop (extra := tB.map (⟨g.ctx.vars.length, ·⟩))
            (by simp) hscope (g := g) (ty := ty) (binder := .local)
            (Ghost.Inv.congr hinv rfl rfl rfl))
    · rename_i sig st' hne hev
      cases hout
      have hnorm : ∀ v, sig ≠ .normal v := fun v h => hne v (by subst h; rfl)
      have := hpostB _ hev
      rw [post_exit hnorm] at this ⊢
      exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono (fun x hx => by
        simp only [gb, List.mem_append]; exact .inl hx)).ofWithLive
    · simp at hout
  · -- the body's value points below the variable's cell
    intro v st' hev w st'' hbev
    obtain ⟨u, hst, hlen, tyw, _, hinv, hno⟩ := hnoRef v st' hev w st'' hbev
    have hd := hinv.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
    have := hd (st''.pop.cells.length + 1) (by simp [State.push])
    rw [cellAt_push] at this
    simp only [State.push, List.length_cons, ↓reduceIte] at this
    rw [← hlen]
    exact pointsBelow_of_held fun x hx => by
      have h1 := held_root_lt w this x hx
      have h2 := hno x hx
      omega

/-- A `let` keeps the invariant when its bound term and its body do. -/
theorem letIn_keeps (ctx : Ctx) (ty : Ty) (bound body : Exp) (hkb : Keeps ctx bound)
    (hkd : Keeps ctx body) : Keeps ctx (.letIn ty bound body) := by
  intro g st hcalls hgood
  have hp : LetParts ctx bound body :=
    { keepsBound := hkb, keepsBody := hkd
      callsBound := callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls
      callsBody := callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls }
  have h := letIn_run hp (good_iff.mp hgood)
  exact ⟨h.1, h.2.1⟩

/-! ## Enum `match` -/

/-- The type of a place depends only on the variables and the word's width. -/
theorem placeTy_congr {c c' : Check.Ctx} (hv : c.vars = c'.vars) (hw : c.width = c'.width) :
    ∀ p, Check.placeTy c p = Check.placeTy c' p
  | .var idx => by simp [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var, hv]
  | .field base k => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih]
  | .index base a => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih, Check.expectAtom, Check.atomTy, Check.Ctx.var, hv,
      hw]
  | .deref base => by
    have ih := placeTy_congr hv hw base
    simp only [Check.placeTy] at ih ⊢
    simp only [Check.placeWritable.placeTy, ih]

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
  have hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length :=
    fun l hl => (hgood.inv.scope l hl).1
  -- the scrutinee is an enum, and the checks accept the arms
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨sty, hpt, ht'⟩ := bind_eq_ok ht'
  split at ht'
  · rename_i _ payloads lin
    have hbA : borrowArms g.borrowCtx g.loans g.liveAfter payloads arms = .ok targets := by
      simp only [borrowExp] at hb
      have hb := bind_unit_ok hb
      obtain ⟨ty, hty, hb⟩ := bind_eq_ok hb
      rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl scrut, hpt] at hty
      cases hty
      exact hb
    have hcvs : cvisits ctx g (.matchEnum scrut arms) st = ⟨⟨.matchEnum scrut arms, st⟩, g⟩ ::
        match scrut.resolve ctx.width st with
        | some path =>
          match st.get path with
          | some (.enum tag payload) =>
            cvisitArm ctx (g.arm payloads) arms tag (st.tick.push payload)
          | _ => []
        | none => [] := by
      rw [cvisits]
      simp only [hpt]
      rfl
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
      have hv := refFree_of_shapeOk hfree (hplace.shape _ hget)
      have hpay : refFree payload = true := by simpa [refFree, pointsBelow] using hv
      have hptyFree : Lower.Ty.holdsRef pty = false :=
        holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hfree) hpty
      have hgarm : g.arm payloads tag = g.pushVar pty .payload := by
        simp [Ghost.arm, Ghost.pushVar, hpty]
      rw [hgarm]
      have hcallsA : CallsRefFree ctx arm := callsRefFree_of_sub
        (fun s hs => by simp only [Exp.callees]; exact callees_at hat s hs) hcalls
      have hgoodA : Good (g.pushVar pty .payload) arm (st.tick.push payload) := by
        refine ⟨hgood.inv.tick.pushRefFree hpay hptyFree .payload _ ?_, htyA, ⟨tk, hbk⟩⟩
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
      obtain ⟨hvis, hpost⟩ := keepsArms_at hka hat _ _ hcallsA (good_iff.mpr hgoodA)
      refine ⟨hvis, fun out hout => ?_⟩
      have hp := hpost out hout
      obtain ⟨sig, st''⟩ := out
      cases sig with
      | normal w =>
        obtain ⟨tyw, tW, htyw, hW, hinv⟩ := post_normal.mp hp
        have hW' : tW = tk := Except.ok.inj (hW.symm.trans hbk)
        subst hW'
        refine post_normal.mpr ⟨tyw, targets, by rw [ht, hsameTy tyw htyw], hb, ?_⟩
        have hlen := hinv.len
        cases hc : st''.cells with
        | nil =>
          rw [State.push, hc] at hlen
          simp [Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen
          omega
        | cons u rest =>
          have heq := State.eq_push_pop hc
          rw [heq] at hinv
          have hroots := borrowExp_le (.matchEnum scrut arms)
            (fun l hl => (hgood.inv.scope l hl).2) hb
          have hinv' : ((g.pushed ⟨pty, .payload, [], u⟩).pushed ⟨tyw, .local, tW, w⟩).Inv
              (g.liveAfter ++ [g.ctx.vars.length + 1]) ((st''.pop.push u).push w) :=
            Ghost.Inv.congr hinv rfl rfl rfl
          exact Ghost.Inv.drop
            (d := ⟨st''.pop, ⟨pty, .payload, [], u⟩, ⟨tyw, .local, tW, w⟩, targets⟩)
            { inv := hinv'
              scope := hscope
              noRef := noRef_of_escape hinv' hscope hesc
              keep := fun x hx hne => hsub x (escape_keep hesc x hx hne)
              rooted := fun x hx => Nat.le_trans (hroots x hx) (Nat.sub_le _ _)
              live := fun h hh => ⟨fun hlt => by
                  simp only [List.mem_append, List.mem_singleton] at hh ⊢
                  rcases hh with hh | hh
                  · exact .inl hh
                  · omega,
                fun _ => by simp⟩ }
      | brk | cont | ret r =>
        rw [post_exit (by simp)] at hp
        rw [post_exit (by simp [Outcome.pop])]
        exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp hp).pop hscope)
    refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
    · rw [hcvs] at hcv
      simp only [List.mem_cons] at hcv
      rcases hcv with hcv | hcv
      · subst hcv
        exact good_iff.mpr hgood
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
  · exact absurd ht' throw_ne_ok


end Millipede.Borrow.NoAlias
