module

public import Millipede.Compile.BorrowSoundPush

/-!
# Compound terms keep the invariant

This file proves that the compound terms whose parts run in the state of the term keep the
invariant of `Millipede.Compile.BorrowSoundInv` when their parts do: `seq_keeps` for a sequence,
`ite_keeps` for an `if`, `switch_keeps` for a `match` on numerals and `loop_keeps` for a loop,
by induction over its iterations.

`Good` restates a good visit. `Ghost.inv_pop` proves that the invariant after a value is pushed
as a new variable gives the invariant before the push, which a sequence needs after its first
part and a loop after each iteration. A `Branch` of a term is a part that the checks see as the term: its type is the term's and the
places its value points at are among the term's, so by `Branch.keeps` a branch that keeps the
invariant keeps it for the term too. The places of a branch that does not run are rooted at
variables in scope by `borrowExp_le`, so they are loans in scope.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Popping a variable -/

/-- A reference covered in one state of the checker is covered in another that has the same
loans of its holder and the same exclusiveness for it. -/
theorem Ghost.covered_restrict {g g' : Ghost} {h : Nat} {x : Held}
    (hc : g'.covered h x = true) (hbase : g'.base = g.base)
    (hloans : ∀ l ∈ g'.loans, l.holder = h → l ∈ g.loans)
    (hex : g'.exclusiveAt h x = g.exclusiveAt h x) : g.covered h x = true := by
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    hex, hbase] at hc ⊢
  grind

/-- The invariant after a variable is pushed, with loans added for it, gives the invariant
before the push when the old loans' holders are old variables: the popped cell is the youngest,
so no other cell points at it, and the loans added are held by the popped variable. -/
theorem Ghost.inv_pop {g : Ghost} {ty : Ty} {binder : Check.Binder} {extra : List Loan}
    {live : List Nat} {st : State} {v : Val}
    (hextra : ∀ l ∈ extra, l.holder = g.ctx.vars.length)
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).Inv live (st.push v)) :
    g.Inv live st := by
  have hlen : st.cells.length = g.base + g.ctx.vars.length := by
    have := h.len
    simp [State.push, Ghost.pushVar, Check.Ctx.push] at this
    omega
  have hold : ∀ lvl, lvl ≠ st.cells.length → (st.push v).cellAt lvl = st.cellAt lvl :=
    fun lvl hl => by simp [cellAt_push, hl]
  have hmem : ∀ a ∈ g.heldAt st,
      a ∈ ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).heldAt (st.push v) :=
    fun a ha => by
      show a ∈ (g.pushVar ty binder).heldAt _
      rw [Ghost.heldAt_push ty binder hlen]; exact List.mem_append_left _ ha
  -- the loans of an old variable are old, and so is its exclusiveness
  have hloan : ∀ l ∈ extra ++ g.loans, l.holder < g.ctx.vars.length → l ∈ g.loans := by
    intro l hl hh
    rcases List.mem_append.mp hl with hl | hl
    · exact absurd (hextra l hl) (by omega)
    · exact hl
  have hex : ∀ h', h' < g.ctx.vars.length → ∀ x, ({ g.pushVar ty binder with loans := extra ++
      g.loans } : Ghost).exclusiveAt h' x = g.exclusiveAt h' x :=
    fun h' hh x => Ghost.exclusiveAt_pushVar g ty binder hh x
  refine ⟨hlen, ?_, fun lvl hl => hold lvl (by omega) ▸ h.targets lvl hl, fun w hw => ?_,
    fun h' t w ht hw => ?_, fun l hl => ⟨hscope l hl, (h.scope l (by simp [hl])).2⟩,
    fun a ha => ?_, fun a ha b hb => ?_⟩
  · have := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at this ⊢
    exact fun lvl hl => hold lvl (by omega) ▸ this lvl (by simp [State.push]; omega)
  · obtain ⟨hapart, hpoint⟩ := h.cells w (by simp [State.push, hw])
    refine ⟨hapart, fun x hx => ?_⟩
    by_cases hr : x.span.path.root = st.cells.length
    · simp [State.cellAt, hr]
    · exact hold _ hr ▸ hpoint x hx
  · have hh := Ghost.varTy_lt ht
    exact h.shapes h' t w (by rw [← ht]; exact Ghost.varTy_pushVar g ty binder hh)
      (by show (st.push v).cellAt (g.base + h') = some w; rw [hold _ (by omega)]; exact hw)
  · have hlt := mem_heldAt_lt ha
    exact Ghost.covered_restrict (h.covered a (hmem a ha)) rfl
      (fun l hl hh => hloan l hl (hh ▸ hlt)) (hex _ hlt _)
  · -- a link of old holders is a loan of an old holder
    obtain ⟨ha1, x1⟩ := a
    obtain ⟨hb1, x2⟩ := b
    have hla := mem_heldAt_lt ha
    have hlb := mem_heldAt_lt hb
    have := h.pairs _ (hmem _ ha) _ (hmem _ hb)
    simp only [Ghost.pairOk, Ghost.linked, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, hex _ hla, hex _ hlb] at this hla hlb ⊢
    grind

/-! ## What the checker computes depends only on the number of variables -/

/-- What the checker computes about the levels of variables depends only on how many are in
scope. -/
theorem level_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) (idx : Nat) :
    level c idx = level c' idx := by
  simp [level, h]

theorem placeLevels_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) :
    ∀ p, placeLevels c p = placeLevels c' p
  | .var _ => by simp [placeLevels, level_congr h]
  | .field base _ | .deref base => by simp [placeLevels, placeLevels_congr h base]
  | .index base a => by cases a <;> simp [placeLevels, placeLevels_congr h base, level_congr h]

mutual
theorem usedLevels_congr : ∀ (e : Exp) {c c' : Check.Ctx}, c.vars.length = c'.vars.length →
    usedLevels c e = usedLevels c' e
  | e, c, c', h => by
    have hp : ∀ ty b, (c.push ty b).vars.length = (c'.push ty b).vars.length := by
      simp [Check.Ctx.push, h]
    cases e <;> simp [usedLevels, atomLevels, level_congr h, placeLevels_congr h,
      usedLevels_congr _ h, usedLevels_congr _ (hp _ _), (usedArms_congr _ h).1,
      (usedArms_congr _ h).2]
theorem usedArms_congr : ∀ (arms : ExpList) {c c' : Check.Ctx}, c.vars.length = c'.vars.length →
    usedArms c arms = usedArms c' arms ∧ usedCases c arms = usedCases c' arms
  | arms, c, c', h => by
    have hp : (c.push .unit .payload).vars.length = (c'.push .unit .payload).vars.length := by
      simp [Check.Ctx.push, h]
    cases arms <;> simp [usedArms, usedCases, usedLevels_congr _ h, usedLevels_congr _ hp,
      (usedArms_congr _ h).1, (usedArms_congr _ h).2]
end

theorem Ghost.usedLevels_borrowCtx (g : Ghost) (e : Exp) :
    usedLevels g.borrowCtx e = usedLevels g.ctx e := usedLevels_congr e rfl

/-! ## Good visits and outcomes, taken apart -/

/-- A good visit, taken apart. This is proof-only evidence. -/
structure Good (g : Ghost) (e : Exp) (st : State) : Prop where
  /-- the invariant holds with the variables used at the term or after it live -/
  inv : g.Inv (g.liveAfter ++ usedLevels g.ctx e) st
  /-- the types accept the term -/
  typed : ∃ t, Check.typeOf g.ctx e = .ok t
  /-- the borrow checker accepts the term -/
  borrowed : ∃ targets, borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets

theorem good_iff {g : Ghost} {e : Exp} {st : State} :
    CVisit.good ⟨⟨e, st⟩, g⟩ = true ↔ Good g e st := by
  simp only [CVisit.good, Bool.and_eq_true, Ghost.inv_iff]
  exact ⟨fun ⟨⟨hinv, ht⟩, hb⟩ => ⟨hinv, isSome_toOption ht, isSome_toOption hb⟩,
    fun ⟨hinv, ⟨_, ht⟩, ⟨_, hb⟩⟩ => ⟨⟨hinv, by simp [ht, Except.toOption]⟩, by
      simp [hb, Except.toOption]⟩⟩

/-- The checker's state after a value of type `ty` that points at `targets` is pushed as a new
variable. -/
theorem post_normal {g : Ghost} {e : Exp} {v : Val} {st : State} :
    g.post e ⟨.normal v, st⟩ = true ↔ ∃ ty targets, Check.typeOf g.ctx e = .ok (some ty) ∧
      borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets ∧
      (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  unfold Ghost.post
  simp only
  split <;> simp_all [← Ghost.inv_iff, Ghost.value, Ghost.pushed, Ghost.pushVar]

theorem post_exit {g : Ghost} {e : Exp} {sig : Signal} {st : State}
    (hsig : ∀ v, sig ≠ .normal v) : g.post e ⟨sig, st⟩ = g.inv g.liveAfter st := by
  cases sig <;> first | exact absurd rfl (hsig _) | rfl

/-- Two terms that the checks see alike have alike outcomes. -/
theorem post_congr {g : Ghost} {e e' : Exp} (out : Outcome)
    (ht : Check.typeOf g.ctx e' = Check.typeOf g.ctx e)
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter e' =
      borrowExp g.borrowCtx g.loans g.liveAfter e) :
    g.post e' out = g.post e out := by
  simp only [Ghost.post, ht, hb]

theorem Ghost.Inv.withLive {g : Ghost} {live : List Nat} {st : State} (l : List Nat)
    (h : g.Inv live st) : ({ g with liveAfter := l } : Ghost).Inv live st :=
  Ghost.Inv.congr h rfl rfl rfl

theorem Ghost.Inv.ofWithLive {g : Ghost} {live : List Nat} {st : State} {l : List Nat}
    (h : ({ g with liveAfter := l } : Ghost).Inv live st) : g.Inv live st :=
  Ghost.Inv.congr h rfl rfl rfl

theorem Ghost.Inv.mono {g : Ghost} {live live' : List Nat} {st : State}
    (h : g.Inv live st) (hsub : ∀ x ∈ live', x ∈ live) : g.Inv live' st :=
  Ghost.inv_iff.mp (Ghost.inv_mono hsub (Ghost.inv_iff.mpr h))

theorem Ghost.Inv.tick {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    g.Inv live st.tick := Ghost.inv_iff.mp (Ghost.inv_iff.mpr h : g.inv live st = true)

theorem callsRefFree_of_sub {ctx : Ctx} {e e' : Exp} (hsub : ∀ s ∈ e'.callees, s ∈ e.callees)
    (h : CallsRefFree ctx e) : CallsRefFree ctx e' :=
  fun s hs => h s (hsub s hs)

/-! ## Sequences -/

theorem typeOf_seq {c : Check.Ctx} {a b : Exp} {t : Option Ty}
    (h : Check.typeOf c (.seq a b) = .ok t) :
    (∃ ta, Check.typeOf c a = .ok ta) ∧
      ∀ ta, Check.typeOf c a = .ok (some ta) → Check.typeOf c (.seq a b) = Check.typeOf c b := by
  simp only [Check.typeOf, bind, Except.bind] at h ⊢
  split at h <;> simp_all
  rintro ta rfl hlin; simp [hlin, throw, throwThe, MonadExceptOf.throw] at h

/-- A sequence keeps the invariant when its two parts do. The first part runs with the
variables of the second live after it, and its value, pushed by `Ghost.post`, is popped before
the second part runs. -/
theorem seq_keeps (ctx : Ctx) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.seq a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨⟨ta, hta⟩, hseqT⟩ := typeOf_seq ht
  have hseqB : borrowExp g.borrowCtx g.loans g.liveAfter (.seq a b) =
      borrowExp g.borrowCtx g.loans g.liveAfter b := by
    simp only [borrowExp] at hb ⊢
    obtain ⟨tb, htb, _⟩ := bind_eq_ok hb
    simp [htb, bind, Except.bind]
  -- the first part runs with the variables of the second live after it
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels g.ctx b }
  obtain ⟨hvisA, hpostA⟩ := hka ga st.tick (callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls)
    (good_iff.mpr ⟨(hgood.inv.tick.mono (by simp [ga, usedLevels]; grind)).withLive _, ⟨ta, hta⟩,
      by simpa [ga, borrowExp, ← Ghost.usedLevels_borrowCtx, Ghost.borrowCtx] using
        (bind_eq_ok hb).imp fun _ h => h.1⟩)
  -- after the first part finishes normally, the second runs from a good visit
  have hsecond : ∀ v st', a.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      (∀ cv ∈ cvisits ctx g b st', cv.good = true) ∧
        ∀ out, b.eval ctx st' = some out → g.post (.seq a b) out = true := by
    intro v st' hev
    obtain ⟨ty, tgs, htyA, _, hinv⟩ := post_normal.mp (hpostA _ hev)
    have hpop : ga.Inv (ga.liveAfter ++ [g.ctx.vars.length]) st' :=
      Ghost.inv_pop (g := ga) (extra := tgs.map (⟨g.ctx.vars.length, ·⟩)) (by simp [ga])
        (fun l hl => (hgood.inv.scope l hl).1) hinv
    have := hkb g st' (callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls)
      (good_iff.mpr ⟨(hpop.mono (by simp [ga]; grind)).ofWithLive, ⟨t, hseqT ty htyA ▸ ht⟩,
        ⟨targets, hseqB ▸ hb⟩⟩)
    exact ⟨this.1, fun out hout => post_congr out (hseqT ty htyA) hseqB ▸ this.2 out hout⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisA cv hcv
    · split at hcv
      · exact (hsecond _ _ (by assumption)).1 cv hcv
      · simp at hcv
  · simp only [Exp.eval] at hout
    split at hout
    · exact (hsecond _ _ (by assumption)).2 out hout
    · rename_i sig st' hne hev
      cases hout
      have := hpostA _ hev
      rw [post_exit (fun v h => hne v (by subst h; rfl))] at this ⊢
      exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono fun _ => List.mem_append_left _).ofWithLive
    · simp at hout

/-! ## The places a value points at are rooted at variables in scope -/

/-- The places that `Borrow.escape` keeps are among those it is given, and none is rooted at the
variable going out of scope. -/
theorem escape_sub {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) : ∀ x ∈ t, x ∈ targets ∧ x.root ≠ lvl := by
  unfold escape at h
  split at h <;> (try split at h) <;> cases h <;> simp_all [List.all_eq_true]

theorem rootPath_le (c : Check.Ctx) : ∀ p : Place, (rootPath c p).1 ≤ c.vars.length - 1
  | .var idx => by simp [rootPath, level]
  | .field base _ | .index base _ | .deref base => by simpa [rootPath] using rootPath_le c base

theorem heldBy_le {loans : List Loan} (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {r : Nat}
    {x : Target} (hx : x ∈ heldBy loans r) : x.root ≤ r := by
  simp only [heldBy, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  grind

theorem borrowTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {ex : Bool} {p : Place} :
    ∀ x ∈ borrowTargets c loans ex p, x.root ≤ c.vars.length - 1 := by
  have := rootPath_le c p
  simp only [borrowTargets, List.mem_cons]
  exact fun x hx => hx.elim (· ▸ this) fun hx => Nat.le_trans (heldBy_le hl hx) this

theorem readChecked_le {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {p : Place} {t : List Target}
    (h : readChecked c loans live p = .ok t) : ∀ x ∈ t, x.root ≤ c.vars.length - 1 := by
  have hheld := fun x (hx : x ∈ heldBy loans (rootPath c p).1) =>
    Nat.le_trans (heldBy_le hl hx) (rootPath_le c p)
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [readTargets, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try cases h)
  all_goals (intro x hx; simp at hx) <;> grind [rootPath_le]

/-- A sequence of a step without a result and a second step succeeds only when the second does. -/
theorem bind_unit_ok {α : Type} {x : Except String Unit} {f : Unit → Except String α} {b : α}
    (h : (x >>= f) = .ok b) : f () = .ok b := by
  obtain ⟨⟨⟩, _, h⟩ := bind_eq_ok h
  exact h

mutual
/-- Every place the borrow checker says a value points at is rooted at a variable in scope, when
every loan is rooted at a variable no younger than its holder. -/
theorem borrowExp_le : ∀ (e : Exp) {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    {t : List Target}, (∀ l ∈ loans, l.target.root ≤ l.holder) →
    borrowExp c loans live e = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .atom (.var _), _, _, _, _, hl, h | .read _, _, _, _, _, hl, h => readChecked_le hl h
  | .atom (.lit ..), _, _, _, _, _, h | .atom .unit, _, _, _, _, _, h => by
    simp [borrowExp, pure, Except.pure] at h; subst h; simp
  | .borrow .., _, _, _, _, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok h; cases pure_eq_ok h
    exact borrowTargets_le hl
  | .slice .., _, _, _, _, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok (bind_unit_ok (bind_unit_ok h)); cases pure_eq_ok h
    exact borrowTargets_le hl
  | .borrow2 p q, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases h
    · have h := bind_unit_ok (bind_unit_ok h); cases pure_eq_ok h
      exact List.forall_mem_append.mpr ⟨borrowTargets_le hl, borrowTargets_le hl⟩
  | .letIn ty bound body, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    obtain ⟨tv, hv, h⟩ := bind_eq_ok h
    have hbl := borrowExp_le bound hl hb
    have hvl := borrowExp_le body (c := c.push ty .local) (fun l hl' => by
      simp only [List.mem_append, List.mem_map, Check.Ctx.push] at hl' ⊢
      grind) hv
    intro x hx
    have := escape_sub h x hx
    have := hvl x this.1
    simp only [Check.Ctx.push, List.length_cons] at *
    omega
  | .seq a b, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    exact borrowExp_le b hl (bind_eq_ok h).choose_spec.2
  | .ite cond a b, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok (bind_unit_ok h)
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowExp_le a hl ha, borrowExp_le b hl hb⟩
  | .matchEnum p arms, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨ty, _, h⟩ := bind_eq_ok (bind_unit_ok h)
    split at h
    · exact borrowArms_le arms hl h
    · cases h
  | .switch a cases arms dflt, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok (bind_unit_ok h)
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowCases_le arms hl ha, borrowExp_le dflt hl hb⟩
  | .bin .., _, _, _, t, _, h | .checked .., _, _, _, t, _, h | .un .., _, _, _, t, _, h
  | .ctor .., _, _, _, t, _, h | .ret _, _, _, _, t, _, h | .mk .., _, _, _, t, _, h
  | .call .., _, _, _, t, _, h | .len _, _, _, _, t, _, h | .assign .., _, _, _, t, _, h
  | .loop .., _, _, _, t, _, h | .brk, _, _, _, t, _, h | .cont, _, _, _, t, _, h => by
    have : t = [] := by
      simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try cases h)
      all_goals (try cases h) <;> rfl
    simp [this]
theorem borrowArms_le : ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    {tys : TyList} {t : List Target}, (∀ l ∈ loans, l.target.root ≤ l.holder) →
    borrowArms c loans live tys arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, c, loans, live, tys, t, hl, h => by simp [borrowArms] at h; subst h; simp
  | .cons arm rest, c, loans, live, .nil, t, hl, h => by simp [borrowArms] at h
  | .cons arm rest, c, loans, live, .cons ty tys, t, hl, h => by
    simp only [borrowArms] at h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨te, he, h⟩ := bind_eq_ok h
    obtain ⟨tr, hr, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    have hal := borrowExp_le arm (c := c.push ty .payload) hl ha
    refine List.forall_mem_append.mpr ⟨fun x hx => ?_, borrowArms_le rest hl hr⟩
    have := hal x (escape_sub he x hx).1
    have := (escape_sub he x hx).2
    simp only [Check.Ctx.push, List.length_cons] at *
    omega
theorem borrowCases_le : ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan}
    {live : List Nat} {t : List Target}, (∀ l ∈ loans, l.target.root ≤ l.holder) →
    borrowCases c loans live arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, c, loans, live, t, hl, h => by simp [borrowCases] at h; subst h; simp
  | .cons arm rest, c, loans, live, t, hl, h => by
    simp only [borrowCases] at h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨tr, hr, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowExp_le arm hl ha, borrowCases_le rest hl hr⟩
end

/-! ## Branches -/

/-- What a branch of a term shares with the term: the checks accept the branch, a type it gives
is the term's, and the places its value points at are among the term's. This is proof-only
evidence. -/
structure Branch (g : Ghost) (e branch : Exp) : Prop where
  /-- the types accept the branch, and a type it gives is the term's -/
  typed : ∃ t, Check.typeOf g.ctx branch = .ok t ∧
    ∀ ty, t = some ty → Check.typeOf g.ctx e = .ok (some ty)
  /-- the borrow checker accepts the branch and the term, and the places the branch's value
  points at are among the term's -/
  borrowed : ∃ t t', borrowExp g.borrowCtx g.loans g.liveAfter branch = .ok t ∧
    borrowExp g.borrowCtx g.loans g.liveAfter e = .ok t' ∧ ∀ x ∈ t, x ∈ t'
  /-- the branch uses only variables that the term uses -/
  used : ∀ x ∈ usedLevels g.ctx branch, x ∈ usedLevels g.ctx e

/-- An outcome that keeps the invariant after a branch keeps it after the term: the term's
places are more loans of the value, rooted at variables in scope by `borrowExp_le`. -/
theorem Branch.post {g : Ghost} {e branch : Exp} (hb : Branch g e branch) {out : Outcome}
    (h : g.post branch out = true) : g.post e out = true := by
  obtain ⟨sig, st'⟩ := out
  cases sig with
  | normal v =>
    obtain ⟨ty, targets, hty, hbr, hinv⟩ := post_normal.mp h
    obtain ⟨_, htB, hsame⟩ := hb.typed
    obtain ⟨_, t', hxB, ht', hsub⟩ := hb.borrowed
    cases hty.symm.trans htB
    cases hbr.symm.trans hxB
    refine post_normal.mpr ⟨ty, t', hsame ty rfl, ht', ?_⟩
    have hold : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length + 1 ∧ l.target.root ≤ l.holder := by
      intro l hl
      simpa [Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] using
        hinv.scope l (by simp [Ghost.value, Ghost.pushed, hl])
    have hroots := borrowExp_le e (fun l hl => (hold l hl).2) ht'
    have hloans : ∀ l ∈ (g.value ty targets).loans, l ∈ (g.value ty t').loans := by
      simp only [Ghost.value, Ghost.pushed, List.mem_append, List.mem_map]
      exact fun l => Or.imp_left fun ⟨x, hx, hl⟩ => ⟨x, hsub x hx, hl⟩
    refine ⟨hinv.len, hinv.down, hinv.targets, hinv.cells, hinv.shapes, fun l hl => ?_,
      fun a ha => Ghost.covered_restrict (hinv.covered a ha) rfl (fun l hl _ => hloans l hl) rfl,
      fun a ha b hb => Ghost.pairOk_transfer (hinv.pairs a ha b hb) hloans rfl rfl (⟨·, ·⟩)⟩
    simp only [Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, Ghost.borrowCtx,
      List.length_cons, List.mem_append, List.mem_map] at hl hroots ⊢
    rcases hl with ⟨x, hx, rfl⟩ | hl
    · exact ⟨Nat.lt_succ_self _, Nat.le_trans (hroots x hx) (Nat.sub_le _ _)⟩
    · exact hold l hl
  | brk | cont | ret v => rw [post_exit (by simp)] at h ⊢; exact h

/-- A branch that keeps the invariant, run from the state of a good visit of the term, has good
visits and an outcome that keeps the invariant after the term. -/
theorem Branch.keeps {ctx : Ctx} {g : Ghost} {e branch : Exp} {st : State}
    (hb : Branch g e branch) (hk : Keeps ctx branch) (hcalls : CallsRefFree ctx branch)
    (hgood : Good g e st) :
    (∀ cv ∈ cvisits ctx g branch st.tick, cv.good = true) ∧
      ∀ out, branch.eval ctx st.tick = some out → g.post e out = true := by
  obtain ⟨t, ht, _⟩ := hb.typed
  obtain ⟨tB, _, htB, _⟩ := hb.borrowed
  obtain ⟨hvis, hpost⟩ := hk g st.tick hcalls (good_iff.mpr ⟨hgood.inv.tick.mono fun x hx => by
    simp only [List.mem_append] at hx ⊢; exact hx.imp_right (hb.used x), ⟨t, ht⟩, ⟨tB, htB⟩⟩)
  exact ⟨hvis, fun out hout => hb.post (hpost out hout)⟩

theorem join_ok {a b r : Option Ty} {what : String} (h : Check.join a b what = .ok r) :
    (∀ ty, a = some ty → r = some ty) ∧ (∀ ty, b = some ty → r = some ty) := by
  unfold Check.join at h
  split at h <;> (try split at h) <;> cases h <;> try simp
  obtain rfl := eq_of_beq ‹_›; simp

theorem expectAtom_bind {c : Check.Ctx} {a : Atom} {ty : Ty} {what : String} {α : Type}
    {k : Unit → Except String α} {r : α} (h : (Check.expectAtom c a ty what >>= k) = .ok r) :
    k () = .ok r := bind_unit_ok h

/-! ## `if` -/

/-- An `if` keeps the invariant when its branches do, because each branch is a `Branch` of
it. -/
theorem ite_keeps (ctx : Ctx) (cond : Atom) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.ite cond a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  -- the checks of an `if` are those of its branches, joined
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨ta, hta, ht'⟩ := bind_eq_ok (expectAtom_bind ht')
  obtain ⟨tb, htb, hj⟩ := bind_eq_ok ht'
  have hj := join_ok hj
  have hb' := hb
  simp only [borrowExp] at hb'
  obtain ⟨xa, hxa, hb'⟩ := bind_eq_ok (bind_unit_ok hb')
  obtain ⟨xb, hxb, hb'⟩ := bind_eq_ok hb'
  cases pure_eq_ok hb'
  have ka := Branch.keeps (e := .ite cond a b) ⟨⟨ta, hta, fun ty h => by rw [ht, hj.1 ty h]⟩,
    ⟨xa, _, hxa, hb, fun _ => List.mem_append_left _⟩, fun x hx => by simp [usedLevels, hx]⟩ hka
    (callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls) hgood
  have kb := Branch.keeps (e := .ite cond a b) ⟨⟨tb, htb, fun ty h => by rw [ht, hj.2 ty h]⟩,
    ⟨xb, _, hxb, hb, fun _ => List.mem_append_right _⟩, fun x hx => by simp [usedLevels, hx]⟩ hkb
    (callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> first | exact ka.1 cv hcv | exact kb.1 cv hcv | simp at hcv
  · simp only [Exp.eval] at hout
    split at hout <;> first | exact ka.2 out hout | exact kb.2 out hout | simp at hout

/-! ## Arms -/

/-- Arm `k` of a list of arms. -/
def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

theorem evalArm_eq (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k st = (armAt arms k).bind fun arm => arm.eval ctx st
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => by simp [ExpList.evalArm, armAt]
  | .cons _ rest, k + 1, st => by simp [ExpList.evalArm, armAt, evalArm_eq ctx rest k st]

theorem cvisitArm_eq (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      cvisitArm ctx armGhost arms k st =
        match armAt arms k with
        | some arm => cvisits ctx (armGhost k) arm st
        | none => []
  | _, .nil, _, _ => by simp [cvisitArm, armAt]
  | _, .cons _ _, 0, _ => by simp [cvisitArm, armAt]
  | armGhost, .cons _ rest, k + 1, st => by
    simp [cvisitArm, armAt, cvisitArm_eq ctx (fun i => armGhost (i + 1)) rest k st]

theorem keepsArms_at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, KeepsArms ctx arms → armAt arms k = some arm →
      Keeps ctx arm
  | .nil, _, _, _, h => by simp [armAt] at h
  | .cons _ _, 0, _, hk, h => by simp [armAt] at h; subst h; exact hk.1
  | .cons _ _, _ + 1, _, hk, h => keepsArms_at hk.2 h

/-- What a function of the arms gives for one arm, when it gives the arms' values one after the
other, is among what it gives for the arms. -/
theorem mem_of_armAt {α : Type} {f : Exp → List α} {fs : ExpList → List α}
    (hcons : ∀ arm rest, fs (.cons arm rest) = f arm ++ fs rest) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm → ∀ x ∈ f arm, x ∈ fs arms
  | .nil, _, _, h => by simp [armAt] at h
  | .cons _ _, 0, _, h => fun x hx => by
    simp only [armAt, Option.some.injEq] at h; subst h; simp [hcons, hx]
  | .cons _ rest, k + 1, _, h => fun x hx => by simp [hcons, mem_of_armAt hcons (k := k) h x hx]

theorem callees_at {arms : ExpList} {k : Nat} {arm : Exp} (h : armAt arms k = some arm) :
    ∀ s ∈ arm.callees, s ∈ arms.callees :=
  mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) h

theorem usedArms_at {c : Check.Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (h : armAt arms k = some arm) :
    ∀ x ∈ usedLevels (c.push .unit .payload) arm, x ∈ usedArms c arms :=
  mem_of_armAt (fs := usedArms c) (fun _ _ => rfl) h

theorem casesTy_at {c : Check.Ctx} :
    ∀ {n : Nat} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.casesTy c n arms = .ok r → armAt arms k = some arm →
      ∃ t, Check.typeOf c arm = .ok t ∧ ∀ ty, t = some ty → r = some ty
  | _, .nil, _, _, _, _, h => by simp [armAt] at h
  | 0, .cons _ _, _, _, _, h, _ => by simp [Check.casesTy] at h
  | n + 1, .cons arm rest, k, a, r, h, hat => by
    simp only [Check.casesTy] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    cases k with
    | zero => simp only [armAt, Option.some.injEq] at hat; subst hat; exact ⟨t1, ht1, (join_ok h).1⟩
    | succ k =>
      obtain ⟨t, ht, hsame⟩ := casesTy_at ht2 hat
      exact ⟨t, ht, fun ty hty => (join_ok h).2 ty (hsame ty hty)⟩

theorem borrowCases_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {ts : List Target},
      borrowCases c loans live arms = .ok ts → armAt arms k = some arm →
      ∃ t, borrowExp c loans live arm = .ok t ∧ ∀ x ∈ t, x ∈ ts
  | .nil, _, _, _, _, h => by simp [armAt] at h
  | .cons arm rest, k, a, ts, h, hat => by
    simp only [borrowCases] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    cases k with
    | zero =>
      simp only [armAt, Option.some.injEq] at hat; subst hat
      exact ⟨t1, ht1, fun x => List.mem_append_left _⟩
    | succ k =>
      obtain ⟨t, ht, hsub⟩ := borrowCases_at ht2 hat
      exact ⟨t, ht, fun x hx => List.mem_append_right _ (hsub x hx)⟩

/-! ## `match` on numerals -/

/-- Each arm and the default of a `match` on numerals are `Branch`es of it. -/
theorem switch_branch {g : Ghost} {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    {st : State} (hgood : Good g (.switch scrut cases arms dflt) st) :
    (∀ k arm, armAt arms k = some arm → Branch g (.switch scrut cases arms dflt) arm) ∧
      Branch g (.switch scrut cases arms dflt) dflt := by
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  obtain ⟨s, hs, ht'⟩ := bind_eq_ok ht'
  split at ht'
  · split at ht'
    case isFalse => exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
    obtain ⟨armsT, harms, ht'⟩ := bind_eq_ok ht'
    obtain ⟨dT, hd, hj⟩ := bind_eq_ok ht'
    have hj := join_ok hj
    have hb' := hb
    simp only [borrowExp] at hb'
    obtain ⟨xa, hxa, hb'⟩ := bind_eq_ok (bind_unit_ok hb')
    obtain ⟨xd, hxd, hb'⟩ := bind_eq_ok hb'
    cases pure_eq_ok hb'
    refine ⟨fun k arm hat => ?_, ⟨dT, hd, fun ty h => by rw [ht, hj.2 ty h]⟩,
      ⟨xd, _, hxd, hb, fun _ => List.mem_append_right _⟩, fun x hx => by simp [usedLevels, hx]⟩
    obtain ⟨tk, htk, hsame⟩ := casesTy_at harms hat
    obtain ⟨xk, hxk, hsub⟩ := borrowCases_at hxa hat
    exact ⟨⟨tk, htk, fun ty h => by rw [ht, hj.1 ty (hsame ty h)]⟩,
      ⟨xk, _, hxk, hb, fun x hx => List.mem_append_left _ (hsub x hx)⟩, fun x hx => by
        simp [usedLevels, mem_of_armAt (fs := usedCases g.ctx) (fun _ _ => rfl) hat x hx]⟩
  · exact absurd ht' throw_ne_ok

/-- A `match` on numerals keeps the invariant when its arms and its default do, because each of
them is a `Branch` of it. -/
theorem switch_keeps (ctx : Ctx) (scrut : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp)
    (harms : KeepsArms ctx arms) (hkd : Keeps ctx dflt) :
    Keeps ctx (.switch scrut cases arms dflt) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨hbArm, hbDflt⟩ := switch_branch hgood
  have kd := hbDflt.keeps hkd (callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls) hgood
  have karm := fun k arm (hat : armAt arms k = some arm) => (hbArm k arm hat).keeps
    (keepsArms_at harms hat)
    (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, callees_at hat s hs]) hcalls) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    split at hcv <;> (try split at hcv) <;> (try rw [cvisitArm_eq] at hcv; split at hcv)
    all_goals first | exact (karm _ _ ‹_›).1 cv hcv | exact kd.1 cv hcv | simp at hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      try simp only [evalArm_eq, Option.bind_eq_some_iff] at hout
    · obtain ⟨arm, hat, hout⟩ := hout
      exact (karm _ _ hat).2 out hout
    · exact kd.2 out hout
    · simp at hout

/-! ## Loops -/

theorem State.eq_push_pop {st : State} {v : Val} {rest : List Val} (h : st.cells = v :: rest) :
    st = st.pop.push v := by
  cases st
  simp_all [State.pop, State.push]

/-- The invariant of a ghost with one more variable, its last, gives the invariant without it
on the state with the youngest cell popped. -/
theorem Ghost.Inv.pop {g : Ghost} {ty : Ty} {binder : Check.Binder} {live : List Nat}
    {st : State} (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.pushVar ty binder).Inv live st) : g.Inv live st.pop := by
  have hlen := h.len
  cases hc : st.cells with
  | nil => simp [hc, Ghost.pushVar, Check.Ctx.push] at hlen
  | cons v rest =>
    rw [State.eq_push_pop hc] at h
    exact Ghost.inv_pop (extra := []) (by simp) hscope (g := g) (ty := ty) (binder := binder)
      (Ghost.Inv.congr h rfl (by simp [Ghost.pushVar]) rfl)

/-- A loop keeps the invariant when its body does. Each iteration starts from the invariant
with the variables the loop uses live, pushes the counter, which holds no reference, and pops it
and the body's value afterwards, by induction over the iterations. -/
theorem loop_keeps (ctx : Ctx) (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp)
    (hkb : Keeps ctx body) : Keeps ctx (.loop ty lo hi limit body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  have hcb : CallsRefFree ctx body := callsRefFree_of_sub (by simp_all [Exp.callees]) hcalls
  -- the checks of a loop check its body, with the counter pushed, and give `()` and no places
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := ht
  simp only [Check.typeOf] at ht'
  have ht' := expectAtom_bind (expectAtom_bind ht')
  split at ht'
  case isFalse => exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
  obtain rfl : t = some .unit := by
    split at ht' <;> (try split at ht') <;> first | exact pure_eq_ok ht' |
      exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  have hb' := hb
  simp only [borrowExp] at hb'
  obtain ⟨xb, hxb, hb'⟩ := bind_eq_ok (bind_unit_ok (bind_unit_ok hb'))
  cases pure_eq_ok hb'
  let e : Exp := .loop ty lo hi limit body
  let live : List Nat := g.liveAfter ++ usedLevels g.ctx e
  let bodyGhost : Ghost :=
    { g with ctx := { g.ctx.push (.scalar ty) .counter with inLoop := true },
             liveAfter := live }
  -- an iteration starts from a good visit of the body
  have hstart : ∀ s i, g.Inv live s →
      CVisit.good ⟨⟨body, s.push (.scalar ty i)⟩, bodyGhost⟩ = true := by
    intro s i hs
    have hp := hs.pushRefFree (v := .scalar ty i) rfl (ty := .scalar ty) rfl .counter
      (bodyGhost.liveAfter ++ usedLevels bodyGhost.ctx body) (fun x hx _ => by
        rw [usedLevels_congr body (c := bodyGhost.ctx) (c' := g.ctx.push (.scalar ty) .counter)
          rfl] at hx
        simp only [live, e, bodyGhost, usedLevels, List.mem_append] at hx ⊢
        rcases hx with hx | hx <;> simp [hx])
    refine good_iff.mpr ⟨Ghost.Inv.congr hp rfl rfl rfl, ⟨tb, htb⟩, ⟨xb, ?_⟩⟩
    show borrowExp (g.borrowCtx.push (.scalar ty) .counter) g.loans live body = _
    simp only [live, ← Ghost.usedLevels_borrowCtx]
    exact hxb
  -- a loop that finishes normally pushes `()`
  have hdone : ∀ s, g.Inv live s → g.post e ⟨.normal .unit, s⟩ = true := by
    intro s hs
    refine post_normal.mpr ⟨.unit, [], ht, hb, ?_⟩
    have := hs.pushRefFree (v := .unit) rfl (ty := .unit) rfl .local
      (g.liveAfter ++ [g.ctx.vars.length]) (fun x hx hlt => by simp at hx; grind)
    exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
  -- after an iteration the invariant holds again, with its value and the counter popped
  have hnext : ∀ s i sig st', g.Inv live s →
      (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some ⟨sig, st'⟩ →
      g.Inv live st' := by
    intro s i sig st' hs hev
    simp only [Option.map_eq_some_iff] at hev
    obtain ⟨⟨sig', st''⟩, hev, hpop⟩ := hev
    simp only [Outcome.pop, Outcome.mk.injEq] at hpop
    rw [← hpop.2]
    have hp := (hkb bodyGhost _ hcb (hstart s i hs)).2 _ hev
    have hbody : bodyGhost.Inv live st'' := by
      cases sig' with
      | normal v =>
        obtain ⟨tyv, tgs, _, _, hinv⟩ := post_normal.mp hp
        exact (Ghost.inv_pop (g := bodyGhost) (extra := tgs.map (⟨_, ·⟩)) (by simp)
          (fun l hl => Nat.lt_succ_of_lt (hs.scope l hl).1) (ty := tyv) (binder := .local)
          hinv).mono (fun x hx => List.mem_append_left _ hx)
      | _ => rw [post_exit (by simp)] at hp; exact Ghost.inv_iff.mp hp
    exact (Ghost.Inv.congr hbody rfl rfl rfl : (g.pushVar (.scalar ty) .counter).Inv live st'').pop
      (fun l hl => (hs.scope l hl).1)
  -- the iterations, by induction
  have hiter : ∀ count i s, g.Inv live s →
      (∀ cv ∈ visitIterate (fun i s => cvisits ctx bodyGhost body (s.push (.scalar ty i)))
          (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop) count i s,
        cv.good = true) ∧
      ∀ out, Exp.iterate (fun i s => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop)
          count i s = some out → g.post e out = true := by
    intro count
    induction count with
    | zero =>
      intro i s hs
      refine ⟨by simp [visitIterate], fun out hout => ?_⟩
      cases hout
      exact hdone s hs
    | succ count ih =>
      intro i s hs
      refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
      · simp only [visitIterate, List.mem_append] at hcv
        rcases hcv with hcv | hcv
        · exact ((hkb bodyGhost _ hcb (hstart s i hs)).1) cv hcv
        · split at hcv <;> first | exact (ih _ _ (hnext s i _ _ hs ‹_›)).1 cv hcv | simp at hcv
      · simp only [Exp.iterate] at hout
        split at hout <;> (try cases hout) <;>
          first
          | exact (ih _ _ (hnext s i _ _ hs ‹_›)).2 out hout
          | exact hdone _ (hnext s i _ _ hs ‹_›)
          | rw [post_exit (by simp)]
            exact Ghost.inv_iff.mpr ((hnext s i _ _ hs ‹_›).mono fun _ => List.mem_append_left _)
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    split at hcv <;> (try split at hcv) <;>
      first | exact (hiter _ _ _ hgood.inv.tick).1 cv hcv | simp at hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      first | exact (hiter _ _ _ hgood.inv.tick).2 out hout | simp at hout

end Millipede.Borrow.NoAlias
