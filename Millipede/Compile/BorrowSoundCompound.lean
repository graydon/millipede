module

public import Millipede.Compile.BorrowSoundPush

/-!
# Compound terms keep the invariant

The compound terms whose parts run in the term's state keep the invariant of
`Millipede.Compile.BorrowSoundInv` when their parts do: `seq_keeps`, `ite_keeps`, `switch_keeps`
and `loop_keeps`, the last by `visitIterate_inv` and `Core.Exp.iterate_inv`. By `Branch.keeps`, a
branch whose type and places are among the term's keeps the invariant for the term via
`Ghost.Inv.widenLoans`; the places of a branch that does not run are rooted at variables in scope
by `borrowExp_le`.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## What the checker computes depends only on the number of variables -/

/-- The levels the checker computes depend only on how many variables are in scope. -/
private theorem level_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) (idx : Nat) :
    level c idx = level c' idx := by simp [level, h]

/-- `placeLevels` depends only on the number of variables in scope. -/
public theorem placeLevels_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) :
    ∀ p, placeLevels c p = placeLevels c' p
  | .var _ => by simp [placeLevels, level_congr h]
  | .field base _ | .deref base => by simp [placeLevels, placeLevels_congr h base]
  | .index base a => by cases a <;> simp [placeLevels, placeLevels_congr h base, level_congr h]

mutual
/-- `usedLevels` depends only on the number of variables in scope. -/
public theorem usedLevels_congr :
    ∀ (e : Exp) {c c' : Check.Ctx},
      c.vars.length = c'.vars.length → usedLevels c e = usedLevels c' e
  | e, c, c', h => by
    have hp : ∀ ty b, (c.push ty b).vars.length = (c'.push ty b).vars.length := by
      simp [Check.Ctx.push, h]
    cases e <;> simp only [usedLevels, atomLevels, level_congr h, placeLevels_congr h] <;>
      simp only [usedLevels_congr _ h, usedLevels_congr _ (hp _ _), (usedArms_congr _ h).1,
        (usedArms_congr _ h).2]
/-- `usedArms` and `usedCases` depend only on the number of variables in scope. -/
private theorem usedArms_congr :
    ∀ (arms : ExpList) {c c' : Check.Ctx},
      c.vars.length = c'.vars.length →
        usedArms c arms = usedArms c' arms ∧ usedCases c arms = usedCases c' arms
  | arms, c, c', h => by
    have hp : (c.push .unit .payload).vars.length = (c'.push .unit .payload).vars.length := by
      simp [Check.Ctx.push, h]
    cases arms <;> simp only [usedArms, usedCases] <;>
      simp only [usedLevels_congr _ h, usedLevels_congr _ hp, (usedArms_congr _ h).1,
        (usedArms_congr _ h).2, and_self]
end

/-- `usedLevels` on `g.borrowCtx` matches `usedLevels` on `g.ctx`. -/
public theorem Ghost.usedLevels_borrowCtx (g : Ghost) (e : Exp) :
    usedLevels g.borrowCtx e = usedLevels g.ctx e :=
  usedLevels_congr e rfl

/-! ## Good visits and outcomes, taken apart -/

/-- A good visit, taken apart. This is proof-only evidence. -/
public structure Good (g : Ghost) (e : Exp) (st : State) : Prop where
  /-- the invariant holds with the variables used at the term or after it live -/
  inv : g.Inv (g.liveAfter ++ usedLevels g.ctx e) st
  /-- the types accept the term -/
  typed : ∃ t, Check.typeOf g.ctx e = .ok t
  /-- the borrow checker accepts the term -/
  borrowed : ∃ targets, borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets

/-- `CVisit.good` holds iff the structured `Good` bundle holds. -/
public theorem good_iff {g : Ghost} {e : Exp} {st : State} :
    CVisit.good ⟨⟨e, st⟩, g⟩ = true ↔ Good g e st := by
  simp only [CVisit.good, Bool.and_eq_true, Ghost.inv_iff]
  exact
    ⟨fun ⟨⟨hi, ht⟩, hb⟩ => ⟨hi, isSome_toOption ht, isSome_toOption hb⟩,
      fun ⟨hi, ⟨_, ht⟩, ⟨_, hb⟩⟩ =>
      ⟨⟨hi, by simp [ht, Except.toOption]⟩, by simp [hb, Except.toOption]⟩⟩

/-- Proof-only evidence that a normal outcome of `e` satisfies `Ghost.post` with inferred type
`ty` and borrow targets `targets`. -/
public structure PostNormal (g : Ghost) (e : Exp) (v : Val) (st : State) (ty : Ty)
    (targets : List Target) : Prop where
  /-- the term type-checks with result type `ty` -/
  typed : Check.typeOf g.ctx e = .ok (some ty)
  /-- the borrow checker accepts the term with `targets` -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets
  /-- the invariant holds after pushing `v` as a live variable with loans for `targets` -/
  inv : (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v)

/-- The checker's state after a value of type `ty` that points at `targets` is pushed as a new
variable. -/
public theorem post_normal {g : Ghost} {e : Exp} {v : Val} {st : State} :
    g.post e ⟨.normal v, st⟩ = true ↔ ∃ ty targets, PostNormal g e v st ty targets := by
  simp only [Ghost.post]
  split
  · rename_i ty targets ht hb
    simp only [Ghost.inv_iff]
    refine ⟨fun hinv => ⟨ty, targets, ⟨ht, hb, hinv⟩⟩, fun ⟨ty', targets', post⟩ => ?_⟩
    cases ht.symm.trans post.typed
    cases hb.symm.trans post.borrowed
    exact post.inv
  · rename_i hfail
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro ty targets post
    exact hfail ty targets post.typed post.borrowed

/-- For any non-normal signal, `Ghost.post` reduces to the invariant on `g.liveAfter`. -/
public theorem post_exit {g : Ghost} {e : Exp} {sig : Signal} {st : State}
    (hsig : ∀ v, sig ≠ .normal v) : g.post e ⟨sig, st⟩ = g.inv g.liveAfter st := by
  cases sig <;>
    first
    | exact absurd rfl (hsig _)
    | rfl

/-- Two terms that the checks see alike have alike outcomes. -/
public theorem post_congr {g : Ghost} {e e' : Exp} (out : Outcome)
    (ht : Check.typeOf g.ctx e' = Check.typeOf g.ctx e)
    (hb :
      borrowExp g.borrowCtx g.loans g.liveAfter e' = borrowExp g.borrowCtx g.loans g.liveAfter e) :
    g.post e' out = g.post e out := by simp only [Ghost.post, ht, hb]

/-- Proof-only evidence that evaluating `e` in `st` to a reference-free value `val` of a
reference-free type satisfies `Ghost.post` from a valid invariant covering `g.liveAfter`. -/
public structure RefFreePost (g : Ghost) (live : List Nat) (st : State) (e : Exp) (val : Val) :
    Prop where
  /-- the ghost invariant holds on `live` in `st` -/
  inv : g.Inv live st
  /-- every variable live after `e` is covered by `live` -/
  liveSub : ∀ x ∈ g.liveAfter, x ∈ live
  /-- `e` has a reference-free type -/
  typed : ∃ ty, Check.typeOf g.ctx e = .ok (some ty) ∧ Lower.Ty.holdsRef ty = false
  /-- the borrow checker accepts `e` with no targets -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter e = .ok []
  /-- the result value holds no reference -/
  valFree : refFree val = true

/-- A reference-free value of a reference-free type satisfies `Ghost.post` from any valid
invariant state covering `g.liveAfter`. -/
public theorem RefFreePost.post {g : Ghost} {live : List Nat} {st : State} {e : Exp} {val : Val}
    (ok : RefFreePost g live st e val) : g.post e ⟨.normal val, st⟩ = true := by
  obtain ⟨ty, ht, hty⟩ := ok.typed
  exact
    post_normal.mpr
      ⟨ty, [], ht, ok.borrowed,
        (ok.inv.pushRefFree (p := ⟨ty, .local, [], val⟩) (live' :=
              g.liveAfter ++ [g.ctx.vars.length])
              ⟨ok.valFree, hty, fun x hx hlt =>
                ok.liveSub x ((List.mem_append.mp hx).resolve_right (by grind))⟩).congr
          ⟨rfl, by simp [Ghost.value, Ghost.pushed, Ghost.pushVar], rfl⟩⟩

/-- `CallsRefFree` transfers to any subterm whose callees are a subset of the outer term's. -/
private theorem callsRefFree_of_sub {ctx : Ctx} {e e' : Exp}
    (hsub : ∀ s ∈ e'.callees, s ∈ e.callees) (h : CallsRefFree ctx e) : CallsRefFree ctx e' :=
  fun s hs => h s (hsub s hs)

/-- A term whose run visits only itself keeps the invariant when its outcomes do. -/
public theorem keeps_one {ctx : Ctx} {e : Exp} (hv : ∀ g st, cvisits ctx g e st = [⟨⟨e, st⟩, g⟩])
    (h :
      ∀ g st out,
        CallsRefFree ctx e → Good g e st → e.eval ctx st = some out → g.post e out = true) :
    Keeps ctx e := fun g st hcalls hgood =>
  ⟨by simp [hv, hgood], fun out hout => h g st out hcalls (good_iff.mp hgood) hout⟩

/-! ## Sequences -/

/-- A well-typed sequence has a well-typed first term and matches the type of its second term
whenever the first term has a value type. -/
public theorem typeOf_seq {c : Check.Ctx} {a b : Exp} {t : Option Ty}
    (h : Check.typeOf c (.seq a b) = .ok t) :
    (∃ ta, Check.typeOf c a = .ok ta) ∧
      ∀ ta, Check.typeOf c a = .ok (some ta) → Check.typeOf c (.seq a b) = Check.typeOf c b := by
  simp only [Check.typeOf, bind, Except.bind] at h ⊢
  split at h <;> simp_all
  rintro ta rfl hlin
  simp [hlin, throw, throwThe, MonadExceptOf.throw] at h

/-- An early-exit outcome in a context with extra live variables keeps the invariant with fewer
live variables. -/
public theorem Ghost.post_exit_mono {g : Ghost} {e e' : Exp} {extra : List Nat} {out : Outcome}
    (hsig : ∀ v, out.signal ≠ .normal v)
    (h : ({ g with liveAfter := g.liveAfter ++ extra } : Ghost).post e' out = true) :
    g.post e out = true := by
  cases out with
  | mk sig st =>
    rw [post_exit hsig] at h ⊢
    exact Ghost.inv_mono (fun _ => List.mem_append_left _) h

/-- A sequence keeps the invariant when its two parts do: the first runs with the variables of
the second live after it, and its value is popped before the second runs. -/
public theorem seq_keeps (ctx : Ctx) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.seq a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨⟨ta, hta⟩, hseqT⟩ := typeOf_seq ht
  have hseqB :
    borrowExp g.borrowCtx g.loans g.liveAfter (.seq a b) =
      borrowExp g.borrowCtx g.loans g.liveAfter b :=
    let ⟨_, htb, _⟩ := bind_eq_ok hb
    by simp [borrowExp, htb, bind, Except.bind]
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels g.ctx b }
  obtain ⟨hvisA, hpostA⟩ :=
    hka ga st.tick (callsRefFree_of_sub (fun _ hs => by simp [Exp.callees, hs]) hcalls)
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by grind [usedLevels]).congr ⟨rfl, rfl, rfl⟩, ⟨ta, hta⟩,
          by
          simpa [ga, borrowExp, ← Ghost.usedLevels_borrowCtx, Ghost.borrowCtx] using
            (bind_eq_ok hb).imp fun _ h => h.1⟩)
  have hsecond :
    ∀ {v st'},
      a.eval ctx st.tick = some ⟨.normal v, st'⟩ →
        (∀ cv ∈ cvisits ctx g b st', cv.good = true) ∧
          ∀ out, b.eval ctx st' = some out → g.post (.seq a b) out = true := by
    intro v st' hev
    obtain ⟨ty, tgs, postA⟩ := post_normal.mp (hpostA _ hev)
    have hkb' :=
      hkb g st' (callsRefFree_of_sub (fun _ hs => by simp [Exp.callees, hs]) hcalls)
        (good_iff.mpr
          ⟨((Ghost.inv_pop (g := ga) (p := ⟨ty, .local, tgs, v⟩)
                      (fun l hl => (hgood.inv.scope l hl).1) postA.inv).mono
                  fun _ => List.mem_append_left _).congr
              ⟨rfl, rfl, rfl⟩,
            ⟨t, (hseqT ty postA.typed).symm.trans ht⟩, ⟨targets, hseqB.symm.trans hb⟩⟩)
    exact
      ⟨hkb'.1, fun out hout => by
        simpa [post_congr out (hseqT ty postA.typed) hseqB] using hkb'.2 out hout⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisA cv hcv
    · split at hcv <;>
        first
        | exact (hsecond ‹_›).1 cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout
    · exact (hsecond ‹_›).2 out hout
    · rename_i _ _ hne hev
      cases hout
      exact Ghost.post_exit_mono (fun v h => hne v (by grind)) (hpostA _ hev)
    · cases hout

/-! ## The places a value points at are rooted at variables in scope -/

/-- The places that `Borrow.escape` keeps are rooted at variables older than the one going out
of scope, when those it is given are rooted at it or older ones: it keeps none rooted at it. -/
private theorem escape_le {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) (hle : ∀ x ∈ targets, x.root ≤ lvl) :
    ∀ x ∈ t, x.root ≤ lvl - 1 := by
  intro x hx
  have hm : x ∈ targets ∧ x.root ≠ lvl := by
    unfold escape at h
    split at h <;> (try split at h) <;> cases h <;> simp_all [List.all_eq_true]
  exact Nat.le_pred_of_lt (Nat.lt_of_le_of_ne (hle x hm.1) hm.2)

/-- Every place's root variable lies within the current scope. -/
private theorem rootPath_le (c : Check.Ctx) : ∀ p : Place, (rootPath c p).1 ≤ c.vars.length - 1
  | .var idx => by simp [rootPath, level]
  | .field base _ | .index base _ | .deref base => by simpa [rootPath] using rootPath_le c base

/-- Every target returned by `heldBy loans r` is rooted at most at `r`. -/
public theorem heldBy_le {loans : List Loan} (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {r : Nat}
    {x : Target} (hx : x ∈ heldBy loans r) : x.root ≤ r := by
  simp only [heldBy, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨l, hlm, rfl⟩ := hx
  grind [hl l hlm.1]

/-- Every target returned by `borrowTargets` is rooted at a variable in scope. -/
private theorem borrowTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {ex : Bool} {p : Place} :
    ∀ x ∈ borrowTargets c loans ex p, x.root ≤ c.vars.length - 1 := fun x hx =>
  (List.mem_cons.mp hx).elim (by grind [rootPath_le c p]) fun hx =>
    Nat.le_trans (heldBy_le hl hx) (rootPath_le c p)

/-- Every target returned by `readChecked` is rooted at a variable in scope. -/
private theorem readChecked_le {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) :
    ∀ {p : Place} {t : List Target},
      readChecked c loans live p = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1 := by
  intro p t h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ty, _, h⟩ := bind_eq_ok h
  intro x hx
  cases hf : Lower.Ty.holdsRef ty <;>
    simp only [hf, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at h <;>
    subst h
  · cases hx
  · rcases List.mem_append.mp hx with hx | hx
    · split at hx <;> simp_all [rootPath_le c p]
    · exact Nat.le_trans (heldBy_le hl hx) (rootPath_le c p)

/-- A sequence of a step without a result and a second step succeeds only when the second does. -/
public theorem bind_unit_ok {α : Type} {x : Except String Unit} {f : Unit → Except String α} {b : α}
    (h : (x >>= f) = .ok b) : f () = .ok b :=
  let ⟨⟨⟩, _, h⟩ := bind_eq_ok h
  h

/-- Proof-only evidence that two borrow-check computations both succeed and append to `t`. -/
private structure AppendSplit (y z : Except String (List Target)) (t ta tb : List Target) :
    Prop where
  /-- the first computation produces `ta` -/
  left : y = .ok ta
  /-- the second computation produces `tb` -/
  right : z = .ok tb
  /-- the combined list is `ta ++ tb` -/
  eq : t = ta ++ tb

/-- A check followed by two steps whose places are joined succeeds only when both steps do. -/
private theorem bind_append_ok {x : Except String Unit} {y z : Except String (List Target)}
    {t : List Target} (h : (x >>= fun _ => y >>= fun a => z >>= fun b => pure (a ++ b)) = .ok t) :
    ∃ ta tb, AppendSplit y z t ta tb := by
  obtain ⟨ta, ha, h⟩ := bind_eq_ok (bind_unit_ok h)
  obtain ⟨tb, hb, h⟩ := bind_eq_ok h
  exact ⟨ta, tb, ⟨ha, hb, pure_eq_ok h⟩⟩

mutual
/-- Every place the borrow checker says a value points at is rooted at a variable in scope, when
every loan is rooted at a variable no younger than its holder. -/
public theorem borrowExp_le :
    ∀ (e : Exp) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowExp c loans live e = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .letIn ty bound body, c, loans, _, _, hl, h => by
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    obtain ⟨tv, hv, h⟩ := bind_eq_ok h
    have hbl := borrowExp_le bound hl hb
    have hloans : ∀ l ∈ tb.map (⟨c.vars.length, ·⟩) ++ loans, l.target.root ≤ l.holder :=
      fun l hm =>
      (List.mem_append.mp hm).elim (fun hm => by grind [Nat.sub_le c.vars.length 1]) (hl _)
    simpa [Check.Ctx.push] using
      escape_le h
        (by simpa [Check.Ctx.push] using borrowExp_le body (c := c.push ty .local) hloans hv)
  | .seq _ b, _, _, _, _, hl, h => borrowExp_le b hl (bind_eq_ok h).choose_spec.2
  | .matchEnum _ arms, _, _, _, _, hl, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (bind_unit_ok h)
    split at h <;>
      first
      | exact borrowArms_le arms hl h
      | cases h
  | .ite _ a b, _, _, _, _, hl, h => by
    obtain ⟨_, _, sp⟩ := bind_append_ok h
    rw [sp.eq]
    exact List.forall_mem_append.mpr ⟨borrowExp_le a hl sp.left, borrowExp_le b hl sp.right⟩
  | .switch _ _ arms b, _, _, _, _, hl, h => by
    obtain ⟨_, _, sp⟩ := bind_append_ok h
    rw [sp.eq]
    exact List.forall_mem_append.mpr ⟨borrowCases_le arms hl sp.left, borrowExp_le b hl sp.right⟩
  | .atom (.var _), _, _, _, _, hl, h | .read _, _, _, _, _, hl, h => readChecked_le hl h
  | .borrow .., _, _, _, _, hl, h => by
    have h' := bind_unit_ok h
    simpa [pure_eq_ok h'] using borrowTargets_le hl
  | .slice .., _, _, _, _, hl, h => by
    have h' := bind_unit_ok (bind_unit_ok (bind_unit_ok h))
    simpa [pure_eq_ok h'] using borrowTargets_le hl
  | .borrow2 .., _, _, _, _, hl, h => by
    simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h <;> try cases h)
    exact List.forall_mem_append.mpr ⟨borrowTargets_le hl, borrowTargets_le hl⟩
  | .atom (.lit ..), _, _, _, _, _, h | .atom .unit, _, _, _, _, _, h | .brk, _, _, _, _, _, h |
    .cont, _, _, _, _, _, h | .un .., _, _, _, _, _, h | .ctor .., _, _, _, _, _, h | .ret _, _, _,
    _, _, _, h | .len _, _, _, _, _, _, h | .mk .., _, _, _, _, _, h | .bin .., _, _, _, _, _, h |
    .checked .., _, _, _, _, _, h | .call .., _, _, _, _, _, h | .assign .., _, _, _, _, _, h |
    .loop .., _, _, _, _, _, h => by
    simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h <;> try cases h)
    simp_all
/-- Every target produced by `borrowArms` is rooted at a variable in scope. -/
private theorem borrowArms_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {tys : TyList}
      {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowArms c loans live tys arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, _, h => by simp_all [borrowArms]
  | .cons .., _, _, _, .nil, _, _, h => by simp [borrowArms] at h
  | .cons arm rest, c, loans, _, .cons ty _, _, hl, h => by
    obtain ⟨_, ha, h⟩ := bind_eq_ok h
    obtain ⟨_, he, h⟩ := bind_eq_ok h
    obtain ⟨_, hr, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact
      List.forall_mem_append.mpr
        ⟨escape_le he
            (by simpa [Check.Ctx.push] using borrowExp_le arm (c := c.push ty .payload) hl ha),
          borrowArms_le rest hl hr⟩
/-- Every target produced by `borrowCases` is rooted at a variable in scope. -/
private theorem borrowCases_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowCases c loans live arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, h => by simp_all [borrowCases]
  | .cons .., _, _, _, _, hl, h => by
    obtain ⟨_, ha, h⟩ := bind_eq_ok h
    obtain ⟨_, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowExp_le _ hl ha, borrowCases_le _ hl hb⟩
end

/-! ## Branches -/

/-- Context, ghost state, runtime state, enclosing term, branch term, and targets for a branch
check. This is data. -/
private structure BranchSite where
  /-- evaluation context -/
  ctx : Ctx
  /-- ghost state at the enclosing term -/
  ghost : Ghost
  /-- runtime state at the enclosing term -/
  state : State
  /-- enclosing branching term -/
  exp : Exp
  /-- branch subterm -/
  branch : Exp
  /-- borrow targets of the branch -/
  branchTargets : List Target
  /-- borrow targets of the enclosing term -/
  expTargets : List Target

/-- What a branch of a term shares with the term, as the checks see them. This is proof-only
evidence. -/
private structure Branch (b : BranchSite) : Prop where
  /-- the types accept the branch, and a type it gives is the term's -/
  typed :
    ∃ t,
      Check.typeOf b.ghost.ctx b.branch = .ok t ∧
        ∀ ty, t = some ty → Check.typeOf b.ghost.ctx b.exp = .ok (some ty)
  /-- the borrow checker accepts the branch with `branchTargets` -/
  branchOk :
    borrowExp b.ghost.borrowCtx b.ghost.loans b.ghost.liveAfter b.branch = .ok b.branchTargets
  /-- the borrow checker accepts the enclosing term with `expTargets` -/
  expOk : borrowExp b.ghost.borrowCtx b.ghost.loans b.ghost.liveAfter b.exp = .ok b.expTargets
  /-- every target of the branch belongs to the enclosing term's targets -/
  sub : ∀ x ∈ b.branchTargets, x ∈ b.expTargets
  /-- the branch uses only variables that the term uses -/
  used : ∀ x ∈ usedLevels b.ghost.ctx b.branch, x ∈ usedLevels b.ghost.ctx b.exp

/-- A branch that keeps the invariant, run from a good visit of the term, has good visits and an
outcome that keeps it after the term, whose places are rooted in scope by `borrowExp_le`. -/
private theorem Branch.keeps {b : BranchSite} (spec : Branch b) (hkb : Keeps b.ctx b.branch)
    (hcalls : CallsRefFree b.ctx b.branch) (hgood : Good b.ghost b.exp b.state) :
    (∀ cv ∈ cvisits b.ctx b.ghost b.branch b.state.tick, cv.good = true) ∧
      ∀ out, b.branch.eval b.ctx b.state.tick = some out → b.ghost.post b.exp out = true := by
  obtain ⟨tB, htB, hsame⟩ := spec.typed
  obtain ⟨hvis, hpost⟩ :=
    hkb b.ghost b.state.tick hcalls
      (good_iff.mpr
        ⟨hgood.inv.tick.mono fun x hx =>
            List.mem_append.mpr ((List.mem_append.mp hx).imp_right (spec.used x)),
          ⟨tB, htB⟩, ⟨b.branchTargets, spec.branchOk⟩⟩)
  refine ⟨hvis, fun ⟨sig, st'⟩ hout => ?_⟩
  have h := hpost _ hout
  cases sig with
  | normal _ =>
    obtain ⟨ty, _, post⟩ := post_normal.mp h
    cases post.typed.symm.trans htB
    cases post.borrowed.symm.trans spec.branchOk
    have hold := hgood.inv.scope
    have hroots := borrowExp_le b.exp (fun l hl => (hold l hl).2) spec.expOk
    refine
      post_normal.mpr ⟨ty, b.expTargets, hsame ty rfl, spec.expOk, post.inv.widenLoans ⟨?_, ?_⟩⟩
    · simp only [Ghost.value, Ghost.pushed, List.mem_append, List.mem_map]
      exact fun _ hl => hl.imp_left fun ⟨x, hx, heq⟩ => ⟨x, spec.sub x hx, heq⟩
    · intro l hl
      rcases List.mem_append.mp hl with hm | hl
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
        exact ⟨Nat.lt_succ_self _, Nat.le_trans (hroots t ht) (Nat.sub_le _ 1)⟩
      · exact ⟨Nat.lt_succ_of_lt (hold l hl).1, (hold l hl).2⟩
  | brk
  | cont
  | ret _ => exact h

/-- Joining two branch types yields the non-diverging type of either branch. -/
public theorem join_ok {a b r : Option Ty} {what : String} (h : Check.join a b what = .ok r) :
    (∀ ty, a = some ty → r = some ty) ∧ (∀ ty, b = some ty → r = some ty) := by
  unfold Check.join at h
  split at h <;> (try split at h) <;> cases h <;> try simp
  obtain rfl := eq_of_beq ‹_›
  simp

/-! ## `if` -/

/-- An `if` keeps the invariant when its branches, each a `Branch` of it, do. -/
public theorem ite_keeps {ctx : Ctx} (cond : Atom) {a b : Exp} (hka : Keeps ctx a)
    (hkb : Keeps ctx b) : Keeps ctx (.ite cond a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ta, hta, ht'⟩ := bind_eq_ok (bind_unit_ok ht)
  obtain ⟨tb, htb, hj⟩ := bind_eq_ok ht'
  have hj := join_ok hj
  obtain ⟨xa, xb, sp⟩ := bind_append_ok hb
  have ka :=
    Branch.keeps (b := ⟨ctx, g, st, .ite cond a b, a, xa, targets⟩)
      ⟨⟨ta, hta, fun ty h => by rw [ht, hj.1 ty h]⟩, sp.left, hb, fun _ hx => by
        simpa [sp.eq] using List.mem_append_left _ hx, fun _ hx => by simp [usedLevels, hx]⟩
      hka (callsRefFree_of_sub (fun _ hs => by simp [Exp.callees, hs]) hcalls) hgood
  have kb :=
    Branch.keeps (b := ⟨ctx, g, st, .ite cond a b, b, xb, targets⟩)
      ⟨⟨tb, htb, fun ty h => by rw [ht, hj.2 ty h]⟩, sp.right, hb, fun _ hx => by
        simpa [sp.eq] using List.mem_append_right _ hx, fun _ hx => by simp [usedLevels, hx]⟩
      hkb (callsRefFree_of_sub (fun _ hs => by simp [Exp.callees, hs]) hcalls) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rcases List.mem_cons.mp (by simpa only [cvisits] using hcv) with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;>
        first
        | exact ka.1 cv hcv
        | exact kb.1 cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;>
      first
      | exact ka.2 out hout
      | exact kb.2 out hout
      | cases hout

/-! ## Arms -/

/-- Arm `k` of a list of arms. -/
public abbrev armAt : ExpList → Nat → Option Exp :=
  ExpList.armAt

/-- Collecting checked visits of arm `k` matches looking up `armAt arms k`. -/
public theorem cvisitArm_eq (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      cvisitArm ctx armGhost arms k st =
        match armAt arms k with
        | some arm => cvisits ctx (armGhost k) arm st
        | none => []
  | _, .nil, _, _ => by simp [cvisitArm, armAt, ExpList.armAt]
  | _, .cons _ _, 0, _ => by simp [cvisitArm, armAt, ExpList.armAt]
  | armGhost, .cons _ rest, k + 1, st => by
    simp [cvisitArm, armAt, ExpList.armAt, cvisitArm_eq ctx (fun i => armGhost (i + 1)) rest k st]

/-- Every callee of an arm is a callee of the arm list. -/
public theorem callees_at {arms : ExpList} {k : Nat} {arm : Exp} (h : armAt arms k = some arm) :
    ∀ s ∈ arm.callees, s ∈ arms.callees := fun _ hs =>
  ExpList.mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) h hs

/-- An arm indexed from a well-typed `switch` arm list is well-typed and matches the joined type. -/
public theorem casesTy_at {c : Check.Ctx} :
    ∀ {n : Nat} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.casesTy c n arms = .ok r →
        armAt arms k = some arm → ∃ t, Check.typeOf c arm = .ok t ∧ ∀ ty, t = some ty → r = some ty
  | _, .nil, _, _, _, _, h => by cases h
  | 0, .cons _ _, _, _, _, h, _ => by cases h
  | _ + 1, .cons _ _, 0, _, _, h, hat => by
    cases hat
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact ⟨t1, ht1, (join_ok h).1⟩
  | _ + 1, .cons _ _, _ + 1, _, _, h, hat => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    exact
      (casesTy_at ht2 hat).imp fun _ ⟨ht, hs⟩ => ⟨ht, fun ty hty => (join_ok h).2 ty (hs ty hty)⟩

/-- An arm indexed from a borrow-checked `switch` arm list is borrow-checked with targets among
the list's targets. -/
public theorem borrowCases_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {ts : List Target},
      borrowCases c loans live arms = .ok ts →
        armAt arms k = some arm → ∃ t, borrowExp c loans live arm = .ok t ∧ ∀ x ∈ t, x ∈ ts
  | .nil, _, _, _, _, h => by cases h
  | .cons _ _, 0, _, _, h, hat => by
    cases hat
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact ⟨t1, ht1, fun _ => List.mem_append_left _⟩
  | .cons _ _, _ + 1, _, _, h, hat => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact
      (borrowCases_at ht2 hat).imp fun _ ⟨ht, hs⟩ =>
        ⟨ht, fun x hx => List.mem_append_right _ (hs x hx)⟩

/-! ## `match` on numerals -/

/-- The scrutinee and case literals of a numeric `switch`. This is data. -/
public structure SwitchHeader where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the case literal values -/
  cases : List Nat

/-- A well-typed numeric `switch` yields checked arm and default types that both join to `t`. -/
private theorem typeOf_switch_ok {c : Check.Ctx} {hdr : SwitchHeader} {arms : ExpList} {dflt : Exp}
    {t : Option Ty} (ht : Check.typeOf c (.switch hdr.scrut hdr.cases arms dflt) = .ok t) :
    (∃ armsT,
        Check.casesTy c hdr.cases.length arms = .ok armsT ∧ ∀ ty, armsT = some ty → t = some ty) ∧
      ∃ dT, Check.typeOf c dflt = .ok dT ∧ ∀ ty, dT = some ty → t = some ty := by
  obtain ⟨_, _, ht'⟩ := bind_eq_ok ht
  split at ht'
  · split at ht'
    · obtain ⟨armsT, harmsT, ht'⟩ := bind_eq_ok ht'
      obtain ⟨dT, hd, hj⟩ := bind_eq_ok ht'
      have hj := join_ok hj
      exact ⟨⟨armsT, harmsT, hj.1⟩, ⟨dT, hd, hj.2⟩⟩
    · exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  · exact absurd ht' throw_ne_ok

/-- A `match` on numerals keeps the invariant when its arms and default, its `Branch`es, do. -/
public theorem switch_keeps {ctx : Ctx} (hdr : SwitchHeader) {arms : ExpList} {dflt : Exp}
    (harms : KeepsArms ctx arms) (hkd : Keeps ctx dflt) :
    Keeps ctx (.switch hdr.scrut hdr.cases arms dflt) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have hsw := typeOf_switch_ok ht
  obtain ⟨armsT, harmsOk, hjoinA⟩ := hsw.1
  obtain ⟨dT, hdOk, hjoinD⟩ := hsw.2
  obtain ⟨xa, xd, sp⟩ := bind_append_ok hb
  have kd :=
    Branch.keeps (b := ⟨ctx, g, st, .switch hdr.scrut hdr.cases arms dflt, dflt, xd, targets⟩)
      ⟨⟨dT, hdOk, fun ty h => by rw [ht, hjoinD ty h]⟩, sp.right, hb, fun _ hx => by
        simpa [sp.eq] using List.mem_append_right _ hx, fun _ hx => by simp [usedLevels, hx]⟩
      hkd (callsRefFree_of_sub (fun _ hs => by simp [Exp.callees, hs]) hcalls) hgood
  have karm :
    ∀ k arm,
      armAt arms k = some arm →
        (∀ cv ∈ cvisits ctx g arm st.tick, cv.good = true) ∧
          ∀ out,
            arm.eval ctx st.tick = some out →
              g.post (.switch hdr.scrut hdr.cases arms dflt) out = true :=
    fun k arm hat =>
    let ⟨tk, htk, hs⟩ := casesTy_at harmsOk hat
    let ⟨xk, hxk, hsub⟩ := borrowCases_at sp.left hat
    Branch.keeps (b := ⟨ctx, g, st, .switch hdr.scrut hdr.cases arms dflt, arm, xk, targets⟩)
      ⟨⟨tk, htk, fun ty h => by rw [ht, hjoinA ty (hs ty h)]⟩, hxk, hb, fun x hx => by
        simpa [sp.eq] using List.mem_append_left _ (hsub x hx), fun x hx => by
        simp [usedLevels, ExpList.mem_of_armAt (fs := usedCases g.ctx) (fun _ _ => rfl) hat hx]⟩
      (harms.at hat)
      (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, callees_at hat s hs]) hcalls) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rcases List.mem_cons.mp (by simpa only [cvisits] using hcv) with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> (try split at hcv) <;>
        (try
            rw [cvisitArm_eq] at hcv
            split at hcv)
      all_goals
        first
        | exact (karm _ _ ‹_›).1 cv hcv
        | exact kd.1 cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      try simp only [ExpList.evalArm_eq, Option.bind_eq_some_iff] at hout
    · exact (karm _ _ hout.choose_spec.1).2 out hout.choose_spec.2
    · exact kd.2 out hout
    · cases hout

/-! ## Loops -/

/-- The counter type, bounds, and iteration limit of a `loop`. This is data. -/
public structure LoopHeader where
  /-- the scalar type of the loop counter -/
  ty : Scalar
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom
  /-- the static iteration limit -/
  limit : Nat

/-- A well-typed loop has type `some .unit` and a well-typed body in the loop context. -/
private theorem typeOf_loop_ok {c : Check.Ctx} {hdr : LoopHeader} {body : Exp} {t : Option Ty}
    (ht : Check.typeOf c (.loop hdr.ty hdr.lo hdr.hi hdr.limit body) = .ok t) :
    t = some .unit ∧
      ∃ tb,
        Check.typeOf { c.push (.scalar hdr.ty) .counter with inLoop := true } body = .ok tb := by
  have ht' := bind_unit_ok (bind_unit_ok ht)
  split at ht'
  · obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
    refine ⟨?_, tb, htb⟩
    split at ht' <;> (try split at ht') <;>
      first
      | exact pure_eq_ok ht'
      | exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  · exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok

/-- Evaluation context, ghost state, header, and body of a `loop`. This is data. -/
private structure LoopSite where
  /-- evaluation context -/
  ctx : Ctx
  /-- ghost state at the loop -/
  ghost : Ghost
  /-- loop header -/
  hdr : LoopHeader
  /-- loop body -/
  body : Exp

/-- The Core loop expression for a `LoopSite`. -/
private def LoopSite.exp (l : LoopSite) : Exp :=
  .loop l.hdr.ty l.hdr.lo l.hdr.hi l.hdr.limit l.body

/-- Live variable levels preserved across iterations of a loop. -/
private def LoopSite.live (l : LoopSite) : List Nat :=
  l.ghost.liveAfter ++ usedLevels l.ghost.ctx l.exp

/-- Ghost state at the start of one loop body iteration. -/
private def LoopSite.bodyGhost (l : LoopSite) : Ghost :=
  { l.ghost with
    ctx := { l.ghost.ctx.push (.scalar l.hdr.ty) .counter with inLoop := true },
    liveAfter := l.live }

/-- Proof-only evidence that a loop body keeps the invariant, calls only reference-free callees,
and passes type and borrow checking in the loop context. -/
private structure LoopStep (l : LoopSite) : Prop where
  /-- the loop body keeps the invariant -/
  keeps : Keeps l.ctx l.body
  /-- every callee in the loop returns reference-free values -/
  calls : CallsRefFree l.ctx l.exp
  /-- the loop body type-checks in `bodyGhost` -/
  typed : ∃ tb, Check.typeOf l.bodyGhost.ctx l.body = .ok tb
  /-- the loop body borrow-checks in `bodyGhost` -/
  borrowed : ∃ xb, borrowExp l.bodyGhost.borrowCtx l.ghost.loans l.live l.body = .ok xb

/-- One iteration of a loop body pushes the scalar counter, runs the body from a good visit, and
restores the loop invariant after popping the counter and any normal result. -/
private theorem loop_step_keeps {l : LoopSite} (step : LoopStep l) (i : Nat) (s : State)
    (hs : l.ghost.Inv l.live s) :
    (∀ cv ∈ cvisits l.ctx l.bodyGhost l.body (s.push (.scalar l.hdr.ty i)), cv.good = true) ∧
      ∀ out,
        (l.body.eval l.ctx (s.push (.scalar l.hdr.ty i))).map Outcome.pop = some out →
          l.ghost.Inv l.live out.state := by
  have hpush :
    l.bodyGhost.Inv (l.live ++ usedLevels l.bodyGhost.ctx l.body) (s.push (.scalar l.hdr.ty i)) :=
    (hs.pushRefFree (p := ⟨.scalar l.hdr.ty, .counter, [], .scalar l.hdr.ty i⟩)
          ⟨rfl, rfl, fun x hx _ => by
            rw [usedLevels_congr l.body (c := l.bodyGhost.ctx) (c' :=
                l.ghost.ctx.push (.scalar l.hdr.ty) .counter) rfl] at hx
            grind [LoopSite.live, LoopSite.exp, usedLevels]⟩).congr
      ⟨rfl, rfl, rfl⟩
  obtain ⟨hvis, hpost⟩ :=
    step.keeps l.bodyGhost _
      (callsRefFree_of_sub (fun _ hs => by simp [LoopSite.exp, Exp.callees, hs]) step.calls)
      (good_iff.mpr ⟨hpush, step.typed, step.borrowed⟩)
  refine ⟨hvis, fun out hev => ?_⟩
  obtain ⟨outB, hran, rfl⟩ := Option.map_eq_some_iff.mp hev
  have hp := hpost _ hran
  have hscope : ∀ loan ∈ l.ghost.loans, loan.holder < l.ghost.ctx.vars.length := fun loan hl =>
    (hs.scope loan hl).1
  refine
    Ghost.Inv.pop (v := ⟨.scalar l.hdr.ty, .counter⟩) hscope
      (Ghost.Inv.congr (g := l.bodyGhost) ?_ ⟨rfl, rfl, rfl⟩)
  cases outB with
  | mk sig st' =>
    cases sig with
    | normal v =>
      obtain ⟨ty, tgs, post⟩ := post_normal.mp hp
      exact
        (Ghost.inv_pop (g := l.bodyGhost) (p := ⟨ty, .local, tgs, v⟩)
              (fun loan hl => Nat.lt_succ_of_lt (hscope loan hl)) post.inv).mono
          fun _ => List.mem_append_left _
    | brk
    | cont
    | ret _ =>
      rw [post_exit (by simp)] at hp
      exact Ghost.inv_iff.mp hp

/-- A loop keeps the invariant when its body does, by `visitIterate_inv` and `Core.Exp.iterate_inv`:
each iteration pushes the counter, which holds no reference, and pops it and the body's value
afterwards. -/
public theorem loop_keeps {ctx : Ctx} (hdr : LoopHeader) {body : Exp} (hkb : Keeps ctx body) :
    Keeps ctx (.loop hdr.ty hdr.lo hdr.hi hdr.limit body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨rfl, tb, htb⟩ := typeOf_loop_ok ht
  obtain ⟨xb, hxb, hb'⟩ := bind_eq_ok (bind_unit_ok (bind_unit_ok hb))
  cases pure_eq_ok hb'
  let site : LoopSite := ⟨ctx, g, hdr, body⟩
  have hstep :=
    loop_step_keeps (l := site)
      ⟨hkb, hcalls, ⟨tb, htb⟩,
        ⟨xb, by
          show borrowExp (g.borrowCtx.push (.scalar hdr.ty) .counter) g.loans site.live body = _
          simpa only [site, LoopSite.live, LoopSite.exp, ← Ghost.usedLevels_borrowCtx] using hxb⟩⟩
  have hdone : ∀ s, g.Inv site.live s → g.post site.exp ⟨.normal .unit, s⟩ = true := fun s hs =>
    RefFreePost.post ⟨hs, fun _ => List.mem_append_left _, ⟨.unit, ht, rfl⟩, hb, rfl⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · rcases List.mem_cons.mp (by simpa only [cvisits] using hcv) with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> (try split at hcv) <;>
        first
        | exact visitIterate_inv hstep hgood.inv.tick cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      first
      |
        exact
          Exp.iterate_inv (inv := fun _ _ s => g.Inv site.live s) (post :=
            (g.post site.exp · = true))
            ⟨hdone _, fun h ran _ => (hstep _ _ h).2 _ ran, fun h ran =>
              hdone _ ((hstep _ _ h).2 _ ran), fun h ran => by
              rw [post_exit (by simp)]
              exact
                Ghost.inv_iff.mpr (((hstep _ _ h).2 _ ran).mono fun _ => List.mem_append_left _)⟩
            hgood.inv.tick hout
      | cases hout

end Millipede.Borrow.NoAlias
