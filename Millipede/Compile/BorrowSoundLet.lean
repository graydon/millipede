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

/-- Data describing a scoped term that binds `bound`, evaluates `body`, and produces `targets`.
This is data. -/
public structure ScopedTerm where
  /-- the enclosing binding expression -/
  exp : Exp
  /-- the body evaluated with the bound variable in scope -/
  body : Exp
  /-- the bound variable pushed while evaluating `body` -/
  bound : Pushed
  /-- the borrow targets of the enclosing expression -/
  targets : List Target

/-- A term that binds a variable and runs `body` with it in scope, as the checks see it: the
term is accepted, the places the body's value points at, once the variable goes out of scope,
are among the term's, and the term's type is the body's. This is proof-only evidence. -/
public structure Scoped (g : Ghost) (term : ScopedTerm) : Prop where
  /-- every loan's holder is in scope and no younger than its place's root -/
  scope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder
  /-- the borrow checker accepts the term -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter term.exp = .ok term.targets
  /-- the places of the body's value that `Borrow.escape` keeps are among the term's -/
  escapes :
    ∀ tV,
      borrowExp (g.pushed term.bound).borrowCtx (g.pushed term.bound).loans g.liveAfter term.body =
          .ok tV →
        ∃ kept, EscapeKept g.ctx.vars.length term.bound.ty tV term.targets kept
  /-- the term has the type of the body's value -/
  typed :
    ∀ ty,
      Check.typeOf (g.pushed term.bound).ctx term.body = .ok (some ty) →
        Check.typeOf g.ctx term.exp = .ok (some ty)

/-- The outcome of the body of a term that binds a variable keeps the invariant for the term
once the variable is popped: a value is pushed in place of the variable by `Ghost.Inv.drop`,
and an early exit drops the variable with its loans. -/
public theorem Scoped.post {g : Ghost} {term : ScopedTerm} (hs : Scoped g term) {out : Outcome}
    (h : (g.pushed term.bound).post term.body out = true) : g.post term.exp out.pop = true := by
  obtain ⟨sig, st⟩ := out
  have hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length := fun l hl => (hs.scope l hl).1
  cases sig with
  | normal w =>
    obtain ⟨tyw, tW, post⟩ := post_normal.mp h
    refine post_normal.mpr ⟨tyw, term.targets, hs.typed tyw post.typed, hs.borrowed, ?_⟩
    have hlen : st.cells.length + 1 = g.base + (g.ctx.vars.length + 2) := post.inv.len
    cases hc : st.cells with
    | nil =>
      simp [hc] at hlen
      omega
    | cons u _ =>
      have hinv' := post.inv
      rw [State.eq_push_pop hc] at hinv'
      exact
        Ghost.Inv.drop (d :=
          ⟨st.pop, { term.bound with v := u }, ⟨tyw, .local, tW, w⟩, term.targets⟩)
          ⟨Ghost.Inv.congr hinv' ⟨rfl, rfl, rfl⟩, hscope, hs.escapes tW post.borrowed, fun x hx =>
            Nat.le_trans (borrowExp_le term.exp (fun l hl => (hs.scope l hl).2) hs.borrowed x hx)
              (Nat.sub_le _ _)⟩
  | brk
  | cont
  | ret _ =>
    rw [post_exit (by simp)] at h
    rw [post_exit (by simp [Outcome.pop])]
    have hinv := Ghost.inv_iff.mp h
    have hlen := hinv.len
    cases hc : st.cells with
    | nil => simp [hc, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at hlen
    | cons u _ =>
      rw [State.eq_push_pop hc] at hinv
      exact
        Ghost.inv_iff.mpr
          (Ghost.inv_pop (frame :=
            ⟨term.bound.ty, term.bound.binder, term.bound.targets.map (⟨g.ctx.vars.length, ·⟩), u⟩)
            ⟨by simp, hscope⟩ hinv)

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

/-- Proof-only evidence extracted from a borrow-checked `let` expression. -/
private structure LetBorrowOk (g : Ghost) (ty : Ty) (bound body : Exp)
    (targets tB tV : List Target) : Prop where
  /-- the bound expression borrow-checks with targets `tB` -/
  boundOk :
    borrowExp g.borrowCtx g.loans (g.liveAfter ++ usedLevels (g.ctx.push ty .local) body) bound =
      .ok tB
  /-- the body borrow-checks with targets `tV` -/
  bodyOk :
    borrowExp (g.borrowCtx.push ty .local) (tB.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans) g.liveAfter
        body =
      .ok tV
  /-- escaping the bound variable yields `targets` -/
  escaped : escape g.ctx.vars.length ty "a `let`" tV = .ok targets

/-- A borrow-checked `let` expression satisfies `LetBorrowOk` for its bound, body, and escape
targets. -/
private theorem borrowExp_letIn_ok {g : Ghost} {ty : Ty} {bound body : Exp} {targets : List Target}
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter (.letIn ty bound body) = .ok targets) :
    ∃ tB tV, LetBorrowOk g ty bound body targets tB tV := by
  simp only [borrowExp] at hb
  obtain ⟨tB, hB, hb⟩ := bind_eq_ok hb
  obtain ⟨tV, hV, hesc⟩ := bind_eq_ok hb
  rw [usedLevels_congr body (c := g.borrowCtx.push ty .local) (c' := g.ctx.push ty .local)
      rfl] at hB
  exact
    ⟨tB, tV,
      ⟨hB, by simpa [Check.Ctx.push, Ghost.borrowCtx] using hV, by
        simpa [Check.Ctx.push, Ghost.borrowCtx] using hesc⟩⟩

/-- Static context for continuing from a bound expression's normal result into a `let` body.
This is data. -/
private structure LetBodyCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- checker state outside the `let` -/
  ghost : Ghost
  /-- type of the bound variable -/
  ty : Ty
  /-- the bound expression -/
  bound : Exp
  /-- the body expression -/
  body : Exp
  /-- inferred result type of the `let` -/
  resTy : Option Ty
  /-- inferred type of the bound expression -/
  boundTy : Option Ty
  /-- borrow targets of the bound expression -/
  boundTargets : List Target
  /-- borrow targets of the body expression -/
  bodyTargets : List Target
  /-- full targets of the `let` -/
  targets : List Target

/-- Proof-only evidence that the bound expression and body of a `let` are checked and keep the
invariant. -/
private structure LetBodySetup (c : LetBodyCtx) : Prop where
  /-- the bound expression has type `c.boundTy` -/
  boundTyped : Check.typeOf c.ghost.ctx c.bound = .ok c.boundTy
  /-- any normal bound type equals `c.ty` and types the body to `c.resTy` -/
  bodyTyped :
    ∀ tyb,
      c.boundTy = some tyb →
        tyb = c.ty ∧ Check.typeOf (c.ghost.ctx.push c.ty .local) c.body = .ok c.resTy
  /-- the `let` borrow-checks into `c.boundTargets`, `c.bodyTargets`, and `c.targets` -/
  borrowed : LetBorrowOk c.ghost c.ty c.bound c.body c.targets c.boundTargets c.bodyTargets
  /-- the body keeps the invariant -/
  keepsBody : Keeps c.ctx c.body
  /-- callees of the `let` return reference-free values -/
  calls : CallsRefFree c.ctx (.letIn c.ty c.bound c.body)

/-- Starting the body of a `let` after the bound expression finishes normally yields good visits
and a valid body post-state. -/
private theorem letIn_body_start {c : LetBodyCtx} (setup : LetBodySetup c) {st' : State} {v : Val}
    (hpost :
      ({ c.ghost with
                liveAfter :=
                  c.ghost.liveAfter ++ usedLevels (c.ghost.ctx.push c.ty .local) c.body } :
              Ghost).post
          c.bound ⟨.normal v, st'⟩ =
        true) :
    Check.typeOf (c.ghost.ctx.push c.ty .local) c.body = .ok c.resTy ∧
      (∀ cv ∈ cvisits c.ctx (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩) c.body (st'.push v),
        cv.good = true) ∧
      ∀ out,
        c.body.eval c.ctx (st'.push v) = some out →
          (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).post c.body out = true := by
  obtain ⟨tyb, tB', postB⟩ := post_normal.mp hpost
  cases postB.borrowed.symm.trans setup.borrowed.boundOk
  have htbEq : c.boundTy = some tyb := by
    have htyB := postB.typed
    rw [setup.boundTyped] at htyB
    exact Except.ok.inj htyB
  obtain ⟨rfl, hbody'⟩ := setup.bodyTyped tyb htbEq
  have hinvBody :
    (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).Inv
      ((c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).liveAfter ++
        usedLevels (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).ctx c.body)
      (st'.push v) :=
    Ghost.Inv.congr
      (postB.inv.mono (live' :=
        c.ghost.liveAfter ++ usedLevels (c.ghost.ctx.push c.ty .local) c.body) fun _ hx => by
        simp only [List.mem_append, List.mem_singleton] at hx ⊢
        exact .inl hx)
      ⟨rfl, rfl, rfl⟩
  have hbrBody :
    borrowExp (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).borrowCtx
        (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).loans
        (c.ghost.pushed ⟨c.ty, .local, c.boundTargets, v⟩).liveAfter c.body =
      .ok c.bodyTargets := by
    simpa [Ghost.pushed, Ghost.pushVar, Ghost.borrowCtx, Check.Ctx.push] using setup.borrowed.bodyOk
  exact
    ⟨hbody',
      setup.keepsBody _ _ (fun s hs => setup.calls s (by simp [Exp.callees, hs]))
        (good_iff.mpr ⟨hinvBody, ⟨c.resTy, hbody'⟩, ⟨c.bodyTargets, hbrBody⟩⟩)⟩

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
  obtain ⟨tB, tV, lbr⟩ := borrowExp_letIn_ok hb
  let gb : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels (g.ctx.push ty .local) body }
  obtain ⟨hvisB, hpostB⟩ :=
    hkb gb st.tick (fun s hs => hcalls s (by simp [Exp.callees, hs]))
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by
                simp only [gb, usedLevels, List.mem_append] at hx ⊢
                rcases hx with (hx | hx) | hx <;> simp [hx]).withLive
            _,
          ⟨tb, htb⟩, ⟨tB, lbr.boundOk⟩⟩)
  have hsetup : LetBodySetup ⟨ctx, g, ty, bound, body, t, tb, tB, tV, targets⟩ :=
    ⟨htb, hbody, lbr, hkd, hcalls⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits] at hcv
    simp only [lbr.boundOk, Except.toOption, Option.getD_some, List.mem_cons,
      List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisB cv hcv
    · split at hcv <;>
        first
        | cases hcv
        | exact (letIn_body_start hsetup (hpostB _ ‹_›)).2.1 cv hcv
  · simp only [Exp.eval] at hout
    split at hout
    · rename_i v st' hev
      obtain ⟨o, hbev, rfl⟩ := Option.map_eq_some_iff.mp hout
      have hst := letIn_body_start hsetup (hpostB _ hev)
      refine
        Scoped.post (term := ⟨.letIn ty bound body, body, ⟨ty, .local, tB, v⟩, targets⟩)
          ⟨hgood.inv.scope, hb, fun tW hW => ?_, fun tyw htyw => ht.trans (hst.1.symm.trans htyw)⟩
          (hst.2.2 o hbev)
      cases hW.symm.trans lbr.bodyOk
      exact ⟨targets, ⟨⟨_, lbr.escaped⟩, fun _ => id⟩⟩
    · rename_i sig st' hne hev
      cases hout
      exact
        Ghost.post_exit_mono
          (fun v h =>
            hne v
              (by
                subst h
                rfl))
          (hpostB _ hev)
    · cases hout

/-! ## Enum `match` -/

/-- Proof-only evidence extracted from a well-typed enum `match` arm at index `k`. -/
public structure ArmTyOk (c : Check.Ctx) (payloads : TyList) (k : Nat) (arm : Exp) (r : Option Ty)
    (pty : Ty) : Prop where
  /-- constructor `k` carries payload type `pty` -/
  payloadAt : payloads.get? k = some pty
  /-- the arm type-checks with `pty` pushed as payload -/
  typed : ∃ t, Check.typeOf (c.push pty .payload) arm = .ok t
  /-- any normal type of the arm equals the joined match type `r` -/
  sameResult : ∀ ty, Check.typeOf (c.push pty .payload) arm = .ok (some ty) → r = some ty

/-- The arm of an enum `match` the types accept has a payload type and a type, which is the
`match`'s when it finishes normally. -/
public theorem armsTy_at {c : Check.Ctx} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.armsTy c payloads arms = .ok r →
        armAt arms k = some arm → ∃ pty, ArmTyOk c payloads k arm r pty
  | .nil, _, _, _, _, h, _ => by cases ‹ExpList› <;> simp [Check.armsTy] at h
  | .cons _ _, .nil, _, _, _, _, hat => by cases hat
  | .cons t ts, .cons _ rest, 0, arm, r, h, hat => by
    cases hat
    cases rest <;> cases ts <;> simp only [Check.armsTy] at h <;>
      first
      | exact ⟨t, rfl, ⟨r, h⟩, fun ty hty => Except.ok.inj (h.symm.trans hty)⟩
      | ( obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
          obtain ⟨_, _, h⟩ := bind_eq_ok h
          exact
            ⟨t, rfl, ⟨t1, ht1⟩, fun ty hty =>
              (join_ok h).1 ty (Except.ok.inj (ht1.symm.trans hty))⟩)
  | .cons _ _, .cons _ rest, _ + 1, _, _, h, hat => by
    cases rest
    · cases hat
    simp only [Check.armsTy] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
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

/-- Context for proving one matched arm of an enum `match` keeps the invariant. This is data. -/
private structure MatchArmCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- checker state at the match -/
  ghost : Ghost
  /-- store at the match -/
  state : State
  /-- the scrutinee place -/
  scrut : Place
  /-- constructor payload types of the scrutinee enum -/
  payloads : TyList
  /-- whether the scrutinee enum is linear -/
  linear : Bool
  /-- match arm list -/
  arms : ExpList
  /-- inferred result type of the match -/
  resTy : Option Ty
  /-- borrow targets of the match -/
  targets : List Target

/-- Proof-only evidence that the enclosing enum `match` in `m` is well-typed, borrow-checked, and
starts at a good visit with `KeepsArms`. -/
private structure MatchArmSetup (m : MatchArmCtx) : Prop where
  /-- the match starts at a good visit -/
  good : Good m.ghost (.matchEnum m.scrut m.arms) m.state
  /-- every arm keeps the invariant -/
  keeps : KeepsArms m.ctx m.arms
  /-- callees of the match return reference-free values -/
  calls : CallsRefFree m.ctx (.matchEnum m.scrut m.arms)
  /-- the match has type `m.resTy` -/
  typed : Check.typeOf m.ghost.ctx (.matchEnum m.scrut m.arms) = .ok m.resTy
  /-- the scrutinee has enum type `.enum m.payloads m.linear` -/
  scrutTy : Check.placeTy m.ghost.ctx m.scrut = .ok (.enum m.payloads m.linear)
  /-- the arms type-check to `m.resTy` -/
  armsTy : Check.armsTy m.ghost.ctx m.payloads m.arms = .ok m.resTy
  /-- the match borrow-checks to `m.targets` -/
  borrowed :
    borrowExp m.ghost.borrowCtx m.ghost.loans m.ghost.liveAfter (.matchEnum m.scrut m.arms) =
      .ok m.targets
  /-- the arms borrow-check to `m.targets` -/
  armsBorrow :
    borrowArms m.ghost.borrowCtx m.ghost.loans m.ghost.liveAfter m.payloads m.arms = .ok m.targets

/-- Runtime scrutinee value and selected arm of an enum `match`. This is data. -/
private structure MatchArmEval where
  /-- resolved path of the scrutinee place -/
  path : Path
  /-- matched constructor tag -/
  tag : Nat
  /-- payload carried by the matched constructor -/
  payload : Val
  /-- arm expression selected for `tag` -/
  arm : Exp

/-- Proof-only evidence that evaluating the scrutinee in `m` selects `e`. -/
private structure MatchArmEvalOk (m : MatchArmCtx) (e : MatchArmEval) : Prop where
  /-- the scrutinee place resolves to `e.path` -/
  resolved : m.scrut.resolve m.ctx.width m.state = some e.path
  /-- the store holds `.enum e.tag e.payload` at `e.path` -/
  got : m.state.get e.path = some (.enum e.tag e.payload)
  /-- `e.arm` is the arm at index `e.tag` -/
  armAt : armAt m.arms e.tag = some e.arm

/-- Evaluating any selected arm of a checked enum `match` produces good visits and a valid
post-state after popping the payload variable. -/
private theorem matchEnum_arm_keeps {m : MatchArmCtx} (setup : MatchArmSetup m) {e : MatchArmEval}
    (ev : MatchArmEvalOk m e) :
    (∀ cv ∈ cvisits m.ctx (m.ghost.arm m.payloads e.tag) e.arm (m.state.tick.push e.payload),
        cv.good = true) ∧
      ∀ out,
        e.arm.eval m.ctx (m.state.tick.push e.payload) = some out →
          m.ghost.post (.matchEnum m.scrut m.arms) out.pop = true := by
  obtain ⟨pty, armTy⟩ := armsTy_at setup.armsTy ev.armAt
  obtain ⟨tk, tk', armBr⟩ := borrowArms_at setup.armsBorrow ev.armAt armTy.payloadAt
  have hplace := resolve_placeAt (width := m.ctx.width) setup.good.inv setup.scrutTy ev.resolved
  have hfree := hplace.ty.enum
  have hpay : refFree e.payload = true := by
    simpa [refFree, pointsBelow] using refFree_of_shapeOk hfree (hplace.shape _ ev.got)
  rw [show m.ghost.arm m.payloads e.tag = m.ghost.pushVar pty .payload by
      simp [Ghost.arm, Ghost.pushVar, armTy.payloadAt]]
  have hpush :=
    setup.good.inv.tick.pushRefFree (p := ⟨pty, .payload, e.payload⟩) (live' :=
      (m.ghost.pushVar pty .payload).liveAfter ++
        usedLevels (m.ghost.pushVar pty .payload).ctx e.arm)
      { valRefFree := hpay
        tyRefFree := holdsRef_get_false (by simpa [Lower.Ty.holdsRef] using hfree) armTy.payloadAt
        liveSub := fun x hx _ => by
          simp only [Ghost.pushVar, List.mem_append] at hx
          rw [usedLevels_congr e.arm (c := m.ghost.ctx.push pty .payload) (c' :=
              m.ghost.ctx.push .unit .payload) rfl] at hx
          simp only [usedLevels, List.mem_append]
          exact hx.imp_right fun hx => .inr (usedArms_at ev.armAt x hx) }
  obtain ⟨hvis, hpost⟩ :=
    keepsArms_at setup.keeps ev.armAt _ _
      (fun s hs =>
        setup.calls s
          (by
            simp only [Exp.callees]
            exact callees_at ev.armAt s hs))
      (good_iff.mpr ⟨hpush, armTy.typed, ⟨tk, armBr.borrowed⟩⟩)
  refine
    ⟨hvis, fun out hout =>
      Scoped.post (term :=
        ⟨.matchEnum m.scrut m.arms, e.arm, ⟨pty, .payload, [], .unit⟩, m.targets⟩)
        ⟨setup.good.inv.scope, setup.borrowed, fun tW hW => ?_, fun tyw htyw => by
          rw [setup.typed, armTy.sameResult tyw htyw]⟩
        (hpost out hout)⟩
  cases hW.symm.trans armBr.borrowed
  exact ⟨tk', ⟨⟨_, armBr.escaped⟩, armBr.subset⟩⟩

/-- An enum `match` keeps the invariant when its arms do: the matched constructor's payload,
which holds no reference because the enum's type holds none, is pushed as the arm's variable, and
dropped from under the arm's value when the arm finishes. -/
public theorem matchEnum_keeps (ctx : Ctx) (scrut : Place) (arms : ExpList)
    (hka : KeepsArms ctx arms) : Keeps ctx (.matchEnum scrut arms) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨sty, hpt, ht'⟩ := bind_eq_ok ht'
  split at ht'
  rotate_left
  exact absurd ht' throw_ne_ok
  rename_i _ payloads lin
  have hbA : borrowArms g.borrowCtx g.loans g.liveAfter payloads arms = .ok targets := by
    simp only [borrowExp] at hb
    obtain ⟨ty, hty, hb⟩ := bind_eq_ok (bind_unit_ok hb)
    rw [placeTy_congr (c := g.borrowCtx) (c' := g.ctx) rfl rfl scrut, hpt] at hty
    cases hty
    exact hb
  have hsetup : MatchArmSetup ⟨ctx, g, st, scrut, payloads, lin, arms, t, targets⟩ :=
    ⟨hgood, hka, hcalls, ht, hpt, ht', hb, hbA⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rw [cvisits] at hcv
    simp only [hpt, List.mem_cons, cvisitArm_eq] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv
      · rename_i path hres
        split at hcv
        · rename_i tag payload hget
          split at hcv
          · rename_i arm hat
            exact
              (matchEnum_arm_keeps hsetup (e := ⟨path, tag, payload, arm⟩) ⟨hres, hget, hat⟩).1 cv
                hcv
          · cases hcv
        · cases hcv
      · cases hcv
  · simp only [Exp.eval, evalArm_eq] at hout
    split at hout
    · rename_i path hres
      split at hout
      · rename_i tag payload hget
        obtain ⟨o, hbind, rfl⟩ := Option.map_eq_some_iff.mp hout
        obtain ⟨arm, hat, hev⟩ := Option.bind_eq_some_iff.mp hbind
        exact
          (matchEnum_arm_keeps hsetup (e := ⟨path, tag, payload, arm⟩) ⟨hres, hget, hat⟩).2 o hev
      · cases hout
    · cases hout

end Millipede.Borrow.NoAlias
