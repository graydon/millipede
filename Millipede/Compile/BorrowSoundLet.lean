module

public import Millipede.Compile.BorrowSoundDrop

/-!
# Bindings keep the invariant

A `let` binds the value of its first term as a new variable, runs its body, and drops the
variable, and an enum `match` binds the payload of the matched constructor and runs that arm.
`letIn_keeps` and `matchEnum_keeps` prove that both keep the invariant when their parts do,
and `Scoped.post` drops the variable when the body finishes, by `Ghost.Inv.drop`.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Leaving a variable's scope -/

/-- A term that binds a variable and runs `body` with it in scope, as the checks see it: the
term is accepted, the places the body's value points at, once the variable goes out of scope,
are among the term's, and the term's type is the body's. This is proof-only evidence. -/
private structure Scoped (g : Ghost) (exp body : Exp) (bound : Pushed) (targets : List Target) :
    Prop where
  /-- every loan's holder is in scope and no younger than its place's root -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- the borrow checker accepts the term -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter exp = .ok targets
  /-- the places of the body's value that `Borrow.escape` keeps are among the term's -/
  escapes :
    ∀ tV,
      borrowExp (g.pushed bound).borrowCtx (g.pushed bound).loans g.liveAfter body = .ok tV →
        ∃ kept, EscapeKept g.ctx.vars.length bound.ty tV targets kept
  /-- the term has the type of the body's value -/
  typed :
    ∀ ty,
      Check.typeOf (g.pushed bound).ctx body = .ok (some ty) →
        Check.typeOf g.ctx exp = .ok (some ty)

/-- The outcome of the body of a term that binds a variable keeps the invariant for the term
once the variable is popped: a value is pushed in place of the variable by `Ghost.Inv.drop`,
and an early exit drops the variable with its loans. -/
private theorem Scoped.post {g : Ghost} {exp body : Exp} {bound : Pushed} {targets : List Target}
    (hs : Scoped g exp body bound targets) :
    ∀ {out : Outcome}, (g.pushed bound).post body out = true → g.post exp out.pop = true := by
  rintro ⟨sig, st⟩ h
  have hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length := fun l hl => (hs.scope l hl).1
  cases sig with
  | normal w =>
    obtain ⟨tyw, tW, post⟩ := post_normal.mp h
    refine post_normal.mpr ⟨tyw, targets, hs.typed tyw post.typed, hs.borrowed, ?_⟩
    have hlen : st.cells.length + 1 = g.base + (g.ctx.vars.length + 2) := post.inv.len
    cases hc : st.cells with
    | nil => grind
    | cons u _ =>
      have hinv' := post.inv
      rw [State.eq_push_pop hc] at hinv'
      exact
        Ghost.Inv.drop (d := ⟨st.pop, { bound with v := u }, ⟨tyw, .local, tW, w⟩, targets⟩)
          ⟨hinv'.congr ⟨rfl, rfl, rfl⟩, hscope, hs.escapes tW post.borrowed, fun x hx =>
            Nat.le_trans (borrowExp_le exp (fun l hl => (hs.scope l hl).2) hs.borrowed x hx)
              (Nat.sub_le _ _)⟩
  | brk
  | cont
  | ret _ =>
    rw [post_exit (by simp)] at h
    rw [post_exit (by simp [Outcome.pop])]
    have hinv := Ghost.inv_iff.mp h
    cases hc : st.cells with
    | nil =>
      have := hinv.len
      simp [hc, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at this
    | cons u _ =>
      rw [State.eq_push_pop hc] at hinv
      exact Ghost.inv_iff.mpr (Ghost.inv_pop (p := { bound with v := u }) hscope hinv)

/-! ## `let` -/

/-- A well-typed `let` expression has a well-typed bound term and a body typed under the bound
variable. -/
private theorem typeOf_letIn {c : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf c (.letIn ty bound body) = .ok t) :
    ∃ tb,
      Check.typeOf c bound = .ok tb ∧
        ∀ tyb, tb = some tyb → tyb = ty ∧ Check.typeOf (c.push ty .local) body = .ok t := by
  simp only [Check.typeOf] at h
  split at h
  · split at h <;> obtain ⟨tb, htb, h⟩ := bind_eq_ok h
    · exact absurd htb throw_ne_ok
    refine ⟨tb, htb, fun tyb htyb => ?_⟩
    subst htyb
    simp only at h
    split at h
    · exact ⟨eq_of_beq ‹_›, h⟩
    · exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok
  · first
    | exact absurd h throw_ne_ok
    | exact absurd (bind_eq_ok h).choose_spec.1 throw_ne_ok

/-- A `let` keeps the invariant when its bound term and its body do: the bound term runs with
the body's variables live after it, its value is pushed as the new variable with the places it
points at as loans, and the body's value is pushed in place of the variable when the body
finishes. -/
public theorem letIn_keeps {ctx : Ctx} (ty : Ty) {bound body : Exp} (hkb : Keeps ctx bound)
    (hkd : Keeps ctx body) : Keeps ctx (.letIn ty bound body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨tb, htb, hbody⟩ := typeOf_letIn ht
  obtain ⟨tB, hB, hb'⟩ := bind_eq_ok (by simpa only [borrowExp] using hb)
  obtain ⟨tV, hV, hesc⟩ := bind_eq_ok hb'
  rw [usedLevels_congr body (c := g.borrowCtx.push ty .local) (c' := g.ctx.push ty .local)
      rfl] at hB
  let gb : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels (g.ctx.push ty .local) body }
  obtain ⟨hvisB, hpostB⟩ :=
    hkb gb st.tick (fun _ hs => hcalls _ (by simp [Exp.callees, hs]))
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by grind [usedLevels]).congr ⟨rfl, rfl, rfl⟩, ⟨tb, htb⟩,
          ⟨tB, hB⟩⟩)
  have hbodyK :
    ∀ {v st'},
      bound.eval ctx st.tick = some ⟨.normal v, st'⟩ →
        (∀ cv ∈ cvisits ctx (g.pushed ⟨ty, .local, tB, v⟩) body (st'.push v), cv.good = true) ∧
          ∀ o,
            body.eval ctx (st'.push v) = some o → g.post (.letIn ty bound body) o.pop = true := by
    intro v st' hev
    let g1 := g.pushed ⟨ty, .local, tB, v⟩
    obtain ⟨tyb, _, postB⟩ := post_normal.mp (hpostB _ hev)
    cases postB.borrowed.symm.trans hB
    obtain ⟨rfl, hbody'⟩ := hbody tyb (Except.ok.inj (htb.symm.trans postB.typed))
    have hV' : borrowExp g1.borrowCtx g1.loans g.liveAfter body = .ok tV := by
      simpa [g1, Ghost.pushed, Ghost.pushVar, Ghost.borrowCtx, Check.Ctx.push] using hV
    have hkd' :=
      hkd g1 (st'.push v) (fun _ hs => hcalls _ (by simp [Exp.callees, hs]))
        (good_iff.mpr
          ⟨(postB.inv.mono fun _ => List.mem_append_left _).congr ⟨rfl, rfl, rfl⟩, ⟨t, hbody'⟩,
            ⟨tV, hV'⟩⟩)
    exact
      ⟨hkd'.1, fun o hbev =>
        Scoped.post (exp := .letIn tyb bound body) (body := body) (bound := ⟨tyb, .local, tB, v⟩)
          ⟨hgood.inv.scope, hb, fun tW hW => by
            cases hW.symm.trans hV'
            exact
              ⟨targets, ⟨⟨_, by simpa [Check.Ctx.push, Ghost.borrowCtx] using hesc⟩, fun _ => id⟩⟩,
            fun _ htyw => ht.trans (hbody'.symm.trans htyw)⟩
          (hkd'.2 o hbev)⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits] at hcv
    simp only [hB, Except.toOption, Option.getD_some, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisB cv hcv
    · split at hcv <;>
        first
        | cases hcv
        | exact (hbodyK ‹_›).1 cv hcv
  · simp only [Exp.eval] at hout
    split at hout
    · obtain ⟨o, hbev, rfl⟩ := Option.map_eq_some_iff.mp hout
      exact (hbodyK ‹_›).2 o hbev
    · rename_i _ _ hne hev
      cases hout
      exact Ghost.post_exit_mono (fun v h => hne v (by grind)) (hpostB _ hev)
    · cases hout

/-! ## Enum `match` -/

/-- Proof-only evidence extracted from a well-typed enum `match` arm at index `k`. -/
private structure ArmTyOk (c : Check.Ctx) (payloads : TyList) (k : Nat) (arm : Exp) (r : Option Ty)
    (pty : Ty) : Prop where
  /-- constructor `k` carries payload type `pty` -/
  payloadAt : payloads.get? k = some pty
  /-- the arm type-checks with `pty` pushed as payload -/
  typed : ∃ t, Check.typeOf (c.push pty .payload) arm = .ok t
  /-- any normal type of the arm equals the joined match type `r` -/
  sameResult : ∀ ty, Check.typeOf (c.push pty .payload) arm = .ok (some ty) → r = some ty

/-- The arm of an enum `match` the types accept has a payload type and a type, which is the
`match`'s when it finishes normally. -/
private theorem armsTy_at {c : Check.Ctx} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.armsTy c payloads arms = .ok r →
        armAt arms k = some arm → ∃ pty, ArmTyOk c payloads k arm r pty
  | .nil, _, _, _, _, h, _ => by cases ‹ExpList› <;> simp [Check.armsTy] at h
  | .cons _ _, .nil, _, _, _, _, hat => by cases hat
  | .cons t ts, .cons _ rest, 0, arm, r, h, hat => by
    cases hat
    cases rest <;> cases ts <;> simp only [Check.armsTy] at h <;>
      first
      | exact ⟨t, rfl, ⟨r, h⟩, fun _ hty => Except.ok.inj (h.symm.trans hty)⟩
      | ( obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          exact
            ⟨t, rfl, ⟨t1, ht1⟩, fun ty hty =>
              (join_ok h).1 ty (Except.ok.inj (ht1.symm.trans hty))⟩)
  | .cons _ _, .cons _ rest, _ + 1, _, _, h, hat => by
    cases rest
    · cases hat
    obtain ⟨_, _, h⟩ := bind_eq_ok (by simpa only [Check.armsTy] using h)
    obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    obtain ⟨pty, armOk⟩ := armsTy_at ht2 hat
    exact
      ⟨pty, armOk.payloadAt, armOk.typed, fun ty hty => (join_ok h).2 ty (armOk.sameResult ty hty)⟩

/-- Proof-only evidence extracted from a borrow-checked enum `match` arm. -/
private structure BorrowArmOk (c : Check.Ctx) (loans : List Loan) (live : List Nat) (arm : Exp)
    (pty : Ty) (ts tk tk' : List Target) : Prop where
  /-- the arm borrow-checks with targets `tk` -/
  borrowed : borrowExp (c.push pty .payload) loans live arm = .ok tk
  /-- escaping the payload variable leaves targets `tk'` -/
  escaped : escape c.vars.length pty "a `match` arm" tk = .ok tk'
  /-- every escaped target belongs to the match targets `ts` -/
  subset : ∀ x ∈ tk', x ∈ ts

/-- The arm of an enum `match` the borrow checker accepts is accepted with its payload bound, and
the places its value points at, once the payload goes out of scope, are among the `match`'s. -/
private theorem borrowArms_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty} {ts : List Target},
      borrowArms c loans live payloads arms = .ok ts →
        armAt arms k = some arm →
        payloads.get? k = some pty → ∃ tk tk', BorrowArmOk c loans live arm pty ts tk tk'
  | _, .nil, _, _, _, _, _, hat, _ => by cases hat
  | .nil, .cons _ _, _, _, _, _, h, _, _ => by cases h
  | .cons _ _, .cons _ _, k, _, _, _, h, hat, hp => by
    simp only [borrowArms] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    obtain ⟨_, ht3, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    cases k with
    | zero =>
      cases hat
      cases hp
      exact ⟨t1, t2, ⟨ht1, ht2, fun _ => List.mem_append_left _⟩⟩
    | succ _ =>
      obtain ⟨tk, tk', armOk⟩ := borrowArms_at ht3 hat hp
      exact
        ⟨tk, tk',
          ⟨armOk.borrowed, armOk.escaped, fun _ hx => List.mem_append_right _ (armOk.subset _ hx)⟩⟩

/-- Evaluation context, ghost state, runtime state, scrutinee, arms, payloads, result type, and
borrow targets of an enum `match`. This is data. -/
private structure MatchEnv where
  /-- evaluation context -/
  ctx : Ctx
  /-- ghost state at the `match` -/
  ghost : Ghost
  /-- runtime state at the `match` -/
  state : State
  /-- scrutinee place -/
  scrut : Place
  /-- match arm expressions -/
  arms : ExpList
  /-- payload types of the scrutinee enum -/
  payloads : TyList
  /-- result type of the `match` -/
  ty : Option Ty
  /-- borrow targets of the `match` -/
  targets : List Target

/-- Selected arm data for one runtime enum `match` step. This is data. -/
private structure MatchArm where
  /-- matched constructor tag -/
  tag : Nat
  /-- matched constructor payload value -/
  payload : Val
  /-- arm expression at `tag` -/
  arm : Exp

/-- Proof-only evidence extracted from a well-checked enum `match` expression at a good visit. -/
private structure MatchChecked (m : MatchEnv) : Prop where
  /-- the match starts at a good visit -/
  good : Good m.ghost (.matchEnum m.scrut m.arms) m.state
  /-- the match has type `m.ty` -/
  typed : Check.typeOf m.ghost.ctx (.matchEnum m.scrut m.arms) = .ok m.ty
  /-- the scrutinee has enum type with payload list `m.payloads` -/
  scrutTy : ∃ lin, Check.placeTy m.ghost.ctx m.scrut = .ok (.enum m.payloads lin)
  /-- the arms type-check to `m.ty` -/
  armsTy : Check.armsTy m.ghost.ctx m.payloads m.arms = .ok m.ty
  /-- the match borrow-checks to `m.targets` -/
  borrowed :
    borrowExp m.ghost.borrowCtx m.ghost.loans m.ghost.liveAfter (.matchEnum m.scrut m.arms) =
      .ok m.targets
  /-- the arms borrow-check to `m.targets` -/
  armsBorrow :
    borrowArms m.ghost.borrowCtx m.ghost.loans m.ghost.liveAfter m.payloads m.arms = .ok m.targets

/-- Proof-only evidence that evaluating an enum `match` scrutinee selects arm `a`. -/
private structure MatchPick (m : MatchEnv) (a : MatchArm) : Prop where
  /-- the scrutinee place resolves and holds `.enum a.tag a.payload` -/
  scrutEval :
    ∃ path,
      m.scrut.resolve m.ctx.width m.state = some path ∧
        m.state.get path = some (.enum a.tag a.payload)
  /-- `a.arm` is the arm at index `a.tag` -/
  armAt : armAt m.arms a.tag = some a.arm

/-- Evaluating any selected arm of a checked enum `match` produces good visits and a valid
post-state after popping the payload variable. -/
private theorem matchEnum_arm_keeps {m : MatchEnv} {a : MatchArm} (hka : KeepsArms m.ctx m.arms)
    (hcalls : CallsRefFree m.ctx (.matchEnum m.scrut m.arms)) (chk : MatchChecked m)
    (pick : MatchPick m a) :
    (∀ cv ∈ cvisits m.ctx (m.ghost.arm m.payloads a.tag) a.arm (m.state.tick.push a.payload),
        cv.good = true) ∧
      ∀ out,
        a.arm.eval m.ctx (m.state.tick.push a.payload) = some out →
          m.ghost.post (.matchEnum m.scrut m.arms) out.pop = true := by
  obtain ⟨path, hres, hget⟩ := pick.scrutEval
  obtain ⟨_, hpt⟩ := chk.scrutTy
  obtain ⟨pty, armTy⟩ := armsTy_at chk.armsTy pick.armAt
  obtain ⟨tk, tk', armBr⟩ := borrowArms_at chk.armsBorrow pick.armAt armTy.payloadAt
  have hplace := resolve_placeAt ⟨m.ghost, _, m.state, m.ctx.width, chk.good.inv⟩ hpt hres
  have hfree := hplace.ty.enum
  rw [show m.ghost.arm m.payloads a.tag = m.ghost.pushVar pty .payload by
      simp [Ghost.arm, Ghost.pushVar, armTy.payloadAt]]
  have hpush :=
    chk.good.inv.tick.pushRefFree (p := ⟨pty, .payload, [], a.payload⟩) (live' :=
      (m.ghost.pushVar pty .payload).liveAfter ++
        usedLevels (m.ghost.pushVar pty .payload).ctx a.arm)
      ⟨by simpa [refFree, pointsBelow] using refFree_of_shapeOk hfree (hplace.shape _ hget),
        holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hfree) armTy.payloadAt, fun x hx _ =>
        by
        simp only [Ghost.pushVar, List.mem_append] at hx
        rw [usedLevels_congr a.arm (c := m.ghost.ctx.push pty .payload) (c' :=
            m.ghost.ctx.push .unit .payload) rfl] at hx
        exact
          List.mem_append.mpr
            (hx.imp_right fun hx => by
              simp [usedLevels,
                ExpList.mem_of_armAt (fs := usedArms m.ghost.ctx) (fun _ _ => rfl) pick.armAt hx])⟩
  obtain ⟨hvis, hpost⟩ :=
    hka.at pick.armAt _ _ (fun s hs => hcalls s (by simp [Exp.callees, callees_at pick.armAt s hs]))
      (good_iff.mpr ⟨hpush, armTy.typed, ⟨tk, armBr.borrowed⟩⟩)
  refine
    ⟨hvis, fun out hout =>
      Scoped.post (exp := .matchEnum m.scrut m.arms) (body := a.arm) (bound :=
        ⟨pty, .payload, [], .unit⟩) (targets := m.targets)
        ⟨chk.good.inv.scope, chk.borrowed, fun tW hW => by
          cases hW.symm.trans armBr.borrowed
          exact ⟨tk', ⟨⟨_, armBr.escaped⟩, armBr.subset⟩⟩, fun tyw htyw => by
          rw [chk.typed, armTy.sameResult tyw htyw]⟩
        (hpost out hout)⟩

/-- An enum `match` keeps the invariant when its arms do: the matched constructor's payload,
which holds no reference because the enum's type holds none, is pushed as the arm's variable, and
dropped from under the arm's value when the arm finishes. -/
public theorem matchEnum_keeps (ctx : Ctx) (scrut : Place) (arms : ExpList)
    (hka : KeepsArms ctx arms) : Keeps ctx (.matchEnum scrut arms) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨sty, hpt, ht'⟩ := bind_eq_ok (by simpa only [Check.typeOf] using ht)
  split at ht'
  rotate_left
  exact absurd ht' throw_ne_ok
  rename_i _ payloads lin
  have hbA : borrowArms g.borrowCtx g.loans g.liveAfter payloads arms = .ok targets := by
    obtain ⟨_, hty, hb⟩ := bind_eq_ok (bind_unit_ok (by simpa only [borrowExp] using hb))
    rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl scrut, hpt] at hty
    cases hty
    exact hb
  let env : MatchEnv := ⟨ctx, g, st, scrut, arms, payloads, t, targets⟩
  have chk : MatchChecked env :=
    { good := hgood
      typed := ht
      scrutTy := ⟨lin, hpt⟩
      armsTy := ht'
      borrowed := hb
      armsBorrow := hbA }
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits] at hcv
    simp only [hpt, List.mem_cons, cvisitArm_eq] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> (try split at hcv) <;> (try split at hcv)
      all_goals
        first
        | exact (matchEnum_arm_keeps (a := ⟨_, _, _⟩) hka hcalls chk ⟨⟨_, ‹_›, ‹_›⟩, ‹_›⟩).1 cv hcv
        | cases hcv
  · simp only [Exp.eval, ExpList.evalArm_eq] at hout
    split at hout <;> (try split at hout) <;> try cases hout
    obtain ⟨o, hbind, rfl⟩ := Option.map_eq_some_iff.mp hout
    obtain ⟨arm, hat, hev⟩ := Option.bind_eq_some_iff.mp hbind
    exact (matchEnum_arm_keeps (a := ⟨_, _, arm⟩) hka hcalls chk ⟨⟨_, ‹_›, ‹_›⟩, hat⟩).2 o hev

end Millipede.Borrow.NoAlias
