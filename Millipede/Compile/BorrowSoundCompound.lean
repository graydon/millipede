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
part and a loop after each iteration, and `Ghost.Inv.loans` that more loans in scope keep it. A
`Branch` of a term is a part that the checks see as the term: its type is the term's and the
places its value points at are among the term's, so by `Branch.keeps` a branch that keeps the
invariant keeps it for the term too. The places of a branch that does not run are rooted at
variables in scope by `borrowExp_le`, so they are loans in scope.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## More loans, and popping a variable -/

/-- The invariant still holds with more loans in scope, because loans only cover references and
link holders. -/
theorem Ghost.Inv.loans {g : Ghost} {live : List Nat} {st : State} {loans : List Loan}
    (h : g.Inv live st) (hsub : ∀ l ∈ g.loans, l ∈ loans)
    (hscope : ∀ l ∈ loans, l.holder < g.ctx.vars.length ∧ l.target.root ≤ l.holder) :
    ({ g with loans } : Ghost).Inv live st := by
  have hex : ∀ h x, ({ g with loans } : Ghost).exclusiveAt h x = g.exclusiveAt h x :=
    fun _ _ => rfl
  refine ⟨h.len, h.down, h.targets, h.cells, h.shapes, hscope, fun a ha => ?_,
    fun a ha b hb => ?_⟩
  · have := h.covered a ha
    simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, hex] at this ⊢
    rcases this with h1 | ⟨l, hl, h2⟩
    · exact .inl h1
    · exact .inr ⟨l, hsub l hl, h2⟩
  · exact Ghost.pairOk_transfer (h.pairs a ha b hb) hsub (hex _ _) (hex _ _)
      (fun h1 h2 => ⟨h1, h2⟩)

/-- A reference covered in one state of the checker is covered in another that has the same
loans of its holder and the same exclusiveness for it. -/
theorem Ghost.covered_restrict {g g' : Ghost} {h : Nat} {x : Held}
    (hc : g'.covered h x = true) (hbase : g'.base = g.base)
    (hloans : ∀ l ∈ g'.loans, l.holder = h → l ∈ g.loans)
    (hex : g'.exclusiveAt h x = g.exclusiveAt h x) : g.covered h x = true := by
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    hex, hbase] at hc ⊢
  rcases hc with h1 | ⟨l, hl, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩
  · exact .inl h1
  · exact .inr ⟨l, hloans l hl h2, ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩⟩

/-- A link in one state of the checker is a link in another that has the same loans of its
holder and the same exclusiveness for its two holders. -/
theorem Ghost.linked_restrict {g g' : Ghost} {h h' : Nat} {x x' : Held}
    (hl : g'.linked h h' x x' = true) (hloans : ∀ l ∈ g'.loans, l.holder = h → l ∈ g.loans)
    (hex : g'.exclusiveAt h x = g.exclusiveAt h x)
    (hex' : g'.exclusiveAt h' x' = g.exclusiveAt h' x') : g.linked h h' x x' = true := by
  simp only [Ghost.linked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, hex, hex'] at hl ⊢
  obtain ⟨l, hl, hc⟩ := hl
  exact ⟨l, hloans l hl hc.1.1.1.1, hc⟩

/-- A pair that is fine in one state of the checker is fine in another that has the same loans
of its two holders and the same exclusiveness for them. -/
theorem Ghost.pairOk_restrict {g g' : Ghost} {live : List Nat} {a b : Nat × Held}
    (h : g'.pairOk live a b = true)
    (hloans : ∀ l ∈ g'.loans, (l.holder = a.1 ∨ l.holder = b.1) → l ∈ g.loans)
    (hexa : g'.exclusiveAt a.1 a.2 = g.exclusiveAt a.1 a.2)
    (hexb : g'.exclusiveAt b.1 b.2 = g.exclusiveAt b.1 b.2) : g.pairOk live a b = true := by
  obtain ⟨h1, x1⟩ := a
  obtain ⟨h2, x2⟩ := b
  simp only at hexa hexb hloans
  simp only [Ghost.pairOk, Bool.or_eq_true] at h ⊢
  rw [hexa, hexb] at h
  rcases h with (h0 | hl) | hl
  · exact .inl (.inl h0)
  · exact .inl (.inr (Ghost.linked_restrict hl (fun l hl hh => hloans l hl (.inl hh)) hexa hexb))
  · exact .inr (Ghost.linked_restrict hl (fun l hl hh => hloans l hl (.inr hh)) hexb hexa)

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
  have hold : ∀ lvl, lvl ≠ st.cells.length → (st.push v).cellAt lvl = st.cellAt lvl := by
    intro lvl hl
    simp [cellAt_push, hl]
  have hheld : ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).heldAt (st.push v)
      = g.heldAt st ++ (held v).map (g.ctx.vars.length, ·) := Ghost.heldAt_push ty binder hlen
  have hex : ∀ h' x, h' < g.ctx.vars.length →
      ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).exclusiveAt h' x =
        g.exclusiveAt h' x :=
    fun h' x hh => Ghost.exclusiveAt_pushVar g ty binder hh x
  have hloan : ∀ (l : Loan) (h' : Nat), h' < g.ctx.vars.length → l ∈ extra ++ g.loans →
      l.holder = h' → l ∈ g.loans := by
    intro l h' hh hl hhold
    rcases List.mem_append.mp hl with hl | hl
    · have := hextra l hl
      omega
    · exact hl
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at this ⊢
    intro lvl hl
    have h1 := this lvl (by simp [State.push]; omega)
    rwa [hold lvl (by omega)] at h1
  · intro lvl hl
    have := h.targets lvl hl
    rwa [hold lvl (by omega)] at this
  · intro w hw
    obtain ⟨hapart, hpoint⟩ := h.cells w (by simp [State.push, hw])
    refine ⟨hapart, fun x hx => ?_⟩
    have := hpoint x hx
    by_cases hr : x.span.path.root = st.cells.length
    · simp [State.cellAt, hr]
    · rwa [hold _ hr] at this
  · intro h' t w ht hw
    have hh := Ghost.varTy_lt ht
    exact h.shapes h' t w (by rw [← ht]; exact Ghost.varTy_pushVar g ty binder hh)
      (by show (st.push v).cellAt (g.base + h') = some w; rw [hold _ (by omega)]; exact hw)
  · intro l hl
    exact ⟨hscope l hl, (h.scope l (List.mem_append_right _ hl)).2⟩
  · intro a ha
    have hlt := mem_heldAt_lt ha
    exact Ghost.covered_restrict (h.covered a (by rw [hheld]; exact List.mem_append_left _ ha))
      rfl (fun l hl hh => hloan l a.1 hlt hl hh) (hex _ _ hlt)
  · intro a ha b hb
    have hla := mem_heldAt_lt ha
    have hlb := mem_heldAt_lt hb
    refine Ghost.pairOk_restrict (h.pairs a (by rw [hheld]; exact List.mem_append_left _ ha)
      b (by rw [hheld]; exact List.mem_append_left _ hb)) (fun l hl hh => ?_) (hex _ _ hla)
      (hex _ _ hlb)
    rcases hh with hh | hh
    · exact hloan l a.1 hla hl hh
    · exact hloan l b.1 hlb hl hh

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

theorem atomLevels_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) (atoms : List Atom) :
    atomLevels c atoms = atomLevels c' atoms := by
  simp [atomLevels, level_congr h]

theorem push_vars {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) (ty : Ty)
    (binder : Check.Binder) : (c.push ty binder).vars.length = (c'.push ty binder).vars.length := by
  simp [Check.Ctx.push, h]

mutual
theorem usedLevels_congr : ∀ (e : Exp) {c c' : Check.Ctx}, c.vars.length = c'.vars.length →
    usedLevels c e = usedLevels c' e
  | .atom _, _, _, h | .un .., _, _, h | .ctor .., _, _, h | .ret _, _, _, h
  | .bin .., _, _, h | .checked .., _, _, h | .mk .., _, _, h | .call .., _, _, h
  | .brk, _, _, h | .cont, _, _, h => by simp [usedLevels, atomLevels_congr h]
  | .read _, _, _, h | .borrow .., _, _, h | .len _, _, _, h | .borrow2 .., _, _, h
  | .slice .., _, _, h => by simp [usedLevels, placeLevels_congr h, atomLevels_congr h]
  | .letIn ty bound body, _, _, h => by
    simp [usedLevels, usedLevels_congr bound h, usedLevels_congr body (push_vars h ty .local)]
  | .assign p rhs, _, _, h => by simp [usedLevels, placeLevels_congr h, usedLevels_congr rhs h]
  | .seq a b, _, _, h => by simp [usedLevels, usedLevels_congr a h, usedLevels_congr b h]
  | .ite _ a b, _, _, h => by
    simp [usedLevels, atomLevels_congr h, usedLevels_congr a h, usedLevels_congr b h]
  | .matchEnum _ arms, _, _, h => by
    simp [usedLevels, placeLevels_congr h, usedArms_congr arms h]
  | .switch _ _ arms dflt, _, _, h => by
    simp [usedLevels, atomLevels_congr h, usedCases_congr arms h, usedLevels_congr dflt h]
  | .loop ty _ _ _ body, _, _, h => by
    simp [usedLevels, atomLevels_congr h, usedLevels_congr body (push_vars h (.scalar ty) .counter)]
theorem usedArms_congr : ∀ (arms : ExpList) {c c' : Check.Ctx}, c.vars.length = c'.vars.length →
    usedArms c arms = usedArms c' arms
  | .nil, _, _, _ => rfl
  | .cons arm rest, _, _, h => by
    simp [usedArms, usedLevels_congr arm (push_vars h .unit .payload), usedArms_congr rest h]
theorem usedCases_congr : ∀ (arms : ExpList) {c c' : Check.Ctx}, c.vars.length = c'.vars.length →
    usedCases c arms = usedCases c' arms
  | .nil, _, _, _ => rfl
  | .cons arm rest, _, _, h => by
    simp [usedCases, usedLevels_congr arm h, usedCases_congr rest h]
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
  constructor
  · rintro ⟨⟨hinv, ht⟩, hb⟩
    exact ⟨hinv, isSome_toOption ht, isSome_toOption hb⟩
  · rintro ⟨hinv, ⟨t, ht⟩, ⟨b, hb⟩⟩
    exact ⟨⟨hinv, by simp [ht, Except.toOption]⟩, by simp [hb, Except.toOption]⟩

/-- The checker's state after a value of type `ty` that points at `targets` is pushed as a new
variable. -/
theorem post_normal {g : Ghost} {e : Exp} {v : Val} {st : State} :
    g.post e ⟨.normal v, st⟩ = true ↔ ∃ ty targets, Check.typeOf g.ctx e = .ok (some ty) ∧
      borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets ∧
      (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  unfold Ghost.post
  simp only
  split
  · rename_i ty targets ht hb
    simp only [ht, hb, Except.ok.injEq, Option.some.injEq, exists_and_left, exists_eq_left',
      ← Ghost.inv_iff]
    exact Iff.rfl
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro ty targets ht hb
    exact absurd (hne ty targets ht hb) (by simp)

theorem post_exit {g : Ghost} {e : Exp} {sig : Signal} {st : State}
    (hsig : ∀ v, sig ≠ .normal v) : g.post e ⟨sig, st⟩ = g.inv g.liveAfter st := by
  unfold Ghost.post
  cases sig with
  | normal v => exact absurd rfl (hsig v)
  | _ => rfl

/-- Two terms that the checks see alike have alike outcomes. -/
theorem post_congr {g : Ghost} {e e' : Exp} (out : Outcome)
    (ht : Check.typeOf g.ctx e' = Check.typeOf g.ctx e)
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter e' = borrowExp g.borrowCtx g.loans g.liveAfter e) :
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
  simp only [Check.typeOf] at h ⊢
  obtain ⟨ta, hta, _⟩ := bind_eq_ok h
  refine ⟨⟨ta, hta⟩, fun ta' hta' => ?_⟩
  rw [hta'] at hta ⊢
  cases hta
  simp only [bind, Except.bind] at h ⊢
  cases hlin : ta'.isLinear
  · simp
  · rw [hta'] at h
    simp [hlin, throw, throwThe, MonadExceptOf.throw] at h

theorem borrowExp_seq {c : Check.Ctx} {loans : List Loan} {live : List Nat} {a b : Exp}
    {t : List Target} (h : borrowExp c loans live (.seq a b) = .ok t) :
    (∃ ta, borrowExp c loans (live ++ usedLevels c b) a = .ok ta) ∧
      borrowExp c loans live (.seq a b) = borrowExp c loans live b := by
  simp only [borrowExp] at h ⊢
  obtain ⟨ta, hta, _⟩ := bind_eq_ok h
  refine ⟨⟨ta, hta⟩, ?_⟩
  simp [hta, bind, Except.bind]

/-- A sequence keeps the invariant when its two parts do. The first part runs with the
variables of the second live after it, and its value, pushed by `Ghost.post`, is popped before
the second part runs. -/
theorem seq_keeps (ctx : Ctx) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.seq a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  have hca : CallsRefFree ctx a :=
    callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls
  have hcb : CallsRefFree ctx b :=
    callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨⟨ta, hta⟩, hseqT⟩ := typeOf_seq ht
  obtain ⟨⟨tb, htb⟩, hseqB⟩ := borrowExp_seq hb
  -- the first part runs with the variables of the second live after it
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels g.ctx b }
  have hgoodA : CVisit.good ⟨⟨a, st.tick⟩, ga⟩ = true := by
    refine good_iff.mpr ⟨(hgood.inv.tick.mono ?_).withLive _, ⟨ta, hta⟩, ⟨tb, ?_⟩⟩
    · intro x hx
      simp only [ga, usedLevels, List.mem_append] at hx ⊢
      rcases hx with (h | h) | h <;> simp [h]
    · show borrowExp g.borrowCtx g.loans (g.liveAfter ++ usedLevels g.ctx b) a = _
      rw [← Ghost.usedLevels_borrowCtx]
      exact htb
  obtain ⟨hvisA, hpostA⟩ := hka ga st.tick hca hgoodA
  -- after the first part finishes normally, the second runs from a good visit
  have hsecond : ∀ v st', a.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      Good g b st' ∧ Check.typeOf g.ctx (.seq a b) = Check.typeOf g.ctx b := by
    intro v st' hev
    obtain ⟨ty, tgs, htyA, _, hinv⟩ := post_normal.mp (hpostA _ hev)
    have hpop : ga.Inv (ga.liveAfter ++ [g.ctx.vars.length]) st' :=
      Ghost.inv_pop (g := ga) (ty := ty) (binder := .local)
        (extra := tgs.map (⟨g.ctx.vars.length, ·⟩)) (by simp; intros; rfl)
        (fun l hl => (hgood.inv.scope l hl).1) hinv
    refine ⟨⟨(hpop.mono ?_).ofWithLive, ?_, ⟨targets, ?_⟩⟩, hseqT ty htyA⟩
    · intro x hx
      simp only [ga, List.mem_append] at hx ⊢
      rcases hx with h | h <;> simp [h]
    · rw [← hseqT ty htyA]; exact ⟨t, ht⟩
    · rw [← hseqB]; exact hb
  refine ⟨?_, ?_⟩
  · intro cv hcv
    simp only [cvisits, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisA cv hcv
    · split at hcv
      · rename_i v st' hev
        obtain ⟨hgb, _⟩ := hsecond v st' hev
        exact (hkb g st' hcb (good_iff.mpr hgb)).1 cv hcv
      · simp at hcv
  · intro out hout
    simp only [Exp.eval] at hout
    split at hout
    · rename_i v st' hev
      obtain ⟨hgb, hT⟩ := hsecond v st' hev
      rw [post_congr out hT hseqB]
      exact (hkb g st' hcb (good_iff.mpr hgb)).2 out hout
    · rename_i sig st' hne hev
      cases hout
      have hnorm : ∀ v, sig ≠ .normal v := fun v h => hne v (by subst h; rfl)
      have := hpostA _ hev
      rw [post_exit hnorm] at this ⊢
      exact Ghost.inv_iff.mpr ((Ghost.inv_iff.mp this).mono (fun x hx => by
        simp only [ga, List.mem_append]; exact .inl hx)).ofWithLive
    · simp at hout

/-! ## The places a value points at are rooted at variables in scope -/

/-- The places that `Borrow.escape` keeps are among those it is given, and none is rooted at the
variable going out of scope. -/
theorem escape_sub {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) : ∀ x ∈ t, x ∈ targets ∧ x.root ≠ lvl := by
  unfold escape at h
  split at h
  · rename_i hall
    cases h
    intro x hx
    exact ⟨hx, by simpa using List.all_eq_true.mp hall x hx⟩
  · split at h
    · cases h
      intro x hx
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
      exact ⟨hx.1, hx.2⟩
    · cases h

theorem rootPath_le (c : Check.Ctx) : ∀ p : Place, (rootPath c p).1 ≤ c.vars.length - 1
  | .var idx => by simp [rootPath, level]
  | .field base _ | .index base _ | .deref base => by simpa [rootPath] using rootPath_le c base

theorem heldBy_le {loans : List Loan} (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {r : Nat}
    {x : Target} (hx : x ∈ heldBy loans r) : x.root ≤ r := by
  simp only [heldBy, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  obtain ⟨l, ⟨hl', rfl⟩, rfl⟩ := hx
  exact hl l hl'

theorem borrowTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {ex : Bool} {p : Place} :
    ∀ x ∈ borrowTargets c loans ex p, x.root ≤ c.vars.length - 1 := by
  intro x hx
  simp only [borrowTargets, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact rootPath_le c p
  · exact Nat.le_trans (heldBy_le hl hx) (rootPath_le c p)

theorem readTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {p : Place} {t : List Target}
    (h : readTargets c loans p = .ok t) : ∀ x ∈ t, x.root ≤ c.vars.length - 1 := by
  unfold readTargets at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h; simp
    · cases h
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · split at hx
        · simp at hx; rw [hx]; exact rootPath_le c p
        · simp at hx
      · exact Nat.le_trans (heldBy_le hl hx) (rootPath_le c p)

theorem readChecked_le {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {p : Place} {t : List Target}
    (h : readChecked c loans live p = .ok t) : ∀ x ∈ t, x.root ≤ c.vars.length - 1 := by
  unfold readChecked at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact readTargets_le hl h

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
  | .atom a, c, loans, live, t, hl, h => by
    cases a with
    | var idx => exact readChecked_le hl h
    | _ => simp [borrowExp, pure, Except.pure] at h; subst h; simp
  | .read p, c, loans, live, t, hl, h => readChecked_le hl h
  | .borrow ex p, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok h
    cases pure_eq_ok h
    exact borrowTargets_le hl
  | .slice ex p lo hi, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok (bind_unit_ok (bind_unit_ok h))
    cases pure_eq_ok h
    exact borrowTargets_le hl
  | .borrow2 p q, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases h
    · have h := bind_unit_ok (bind_unit_ok h)
      cases pure_eq_ok h
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact borrowTargets_le hl x hx
      · exact borrowTargets_le hl x hx
  | .letIn ty bound body, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    obtain ⟨tv, hv, h⟩ := bind_eq_ok h
    have hbl := borrowExp_le bound hl hb
    have hvl := borrowExp_le body (c := c.push ty .local) (by
      intro l hl'
      rcases List.mem_append.mp hl' with hl' | hl'
      · simp only [List.mem_map] at hl'
        obtain ⟨x, hx, rfl⟩ := hl'
        have := hbl x hx
        simp only [Check.Ctx.push, List.length_cons]
        omega
      · exact hl l hl') hv
    intro x hx
    obtain ⟨hx, hne⟩ := escape_sub h x hx
    have := hvl x hx
    simp only [Check.Ctx.push, List.length_cons] at this hne
    omega
  | .seq a b, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact borrowExp_le b hl h
  | .ite cond a b, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact borrowExp_le a hl ha x hx
    · exact borrowExp_le b hl hb x hx
  | .matchEnum p arms, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok h
    obtain ⟨ty, _, h⟩ := bind_eq_ok h
    split at h
    · exact borrowArms_le arms hl h
    · cases h
  | .switch a cases arms dflt, c, loans, live, t, hl, h => by
    simp only [borrowExp] at h
    have h := bind_unit_ok h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact borrowCases_le arms hl ha x hx
    · exact borrowExp_le dflt hl hb x hx
  | .bin .., _, _, _, t, _, h | .checked .., _, _, _, t, _, h | .un .., _, _, _, t, _, h
  | .ctor .., _, _, _, t, _, h | .ret _, _, _, _, t, _, h | .mk .., _, _, _, t, _, h
  | .call .., _, _, _, t, _, h | .len _, _, _, _, t, _, h | .assign .., _, _, _, t, _, h
  | .loop .., _, _, _, t, _, h | .brk, _, _, _, t, _, h | .cont, _, _, _, t, _, h => by
    have : t = [] := by
      simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
      repeat' (split at h <;> try cases h)
      all_goals (try cases h) <;> rfl
    subst this
    simp
theorem borrowArms_le : ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    {tys : TyList} {t : List Target}, (∀ l ∈ loans, l.target.root ≤ l.holder) →
    borrowArms c loans live tys arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, c, loans, live, tys, t, hl, h => by simp [borrowArms] at h; subst h; simp
  | .cons arm rest, c, loans, live, tys, t, hl, h => by
    cases tys with
    | nil => simp [borrowArms] at h
    | cons ty tys =>
      simp only [borrowArms] at h
      obtain ⟨ta, ha, h⟩ := bind_eq_ok h
      obtain ⟨te, he, h⟩ := bind_eq_ok h
      obtain ⟨tr, hr, h⟩ := bind_eq_ok h
      cases pure_eq_ok h
      have hal := borrowExp_le arm (c := c.push ty .payload) hl ha
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨hx, hne⟩ := escape_sub he x hx
        have := hal x hx
        simp only [Check.Ctx.push, List.length_cons] at this
        omega
      · exact borrowArms_le rest hl hr x hx
theorem borrowCases_le : ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan}
    {live : List Nat} {t : List Target}, (∀ l ∈ loans, l.target.root ≤ l.holder) →
    borrowCases c loans live arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, c, loans, live, t, hl, h => by simp [borrowCases] at h; subst h; simp
  | .cons arm rest, c, loans, live, t, hl, h => by
    simp only [borrowCases] at h
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨tr, hr, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact borrowExp_le arm hl ha x hx
    · exact borrowCases_le rest hl hr x hx
end

/-! ## Branches -/

/-- What a branch of a term shares with the term: the checks accept the branch, a type it gives
is the term's, and the places its value points at are among the term's. This is proof-only
evidence. -/
structure Branch (g : Ghost) (e branch : Exp) : Prop where
  /-- the types accept the branch -/
  typed : ∃ t, Check.typeOf g.ctx branch = .ok t
  /-- a type the branch gives is the term's -/
  sameTy : ∀ ty, Check.typeOf g.ctx branch = .ok (some ty) → Check.typeOf g.ctx e = .ok (some ty)
  /-- the borrow checker accepts the branch -/
  borrowed : ∃ t, borrowExp g.borrowCtx g.loans g.liveAfter branch = .ok t
  /-- the places the branch's value points at are among the term's -/
  targets : ∃ t', borrowExp g.borrowCtx g.loans g.liveAfter e = .ok t' ∧
    ∀ t, borrowExp g.borrowCtx g.loans g.liveAfter branch = .ok t → ∀ x ∈ t, x ∈ t'
  /-- the branch uses only variables that the term uses -/
  used : ∀ x ∈ usedLevels g.ctx branch, x ∈ usedLevels g.ctx e

/-- An outcome that keeps the invariant after a branch keeps it after the term. -/
theorem Branch.post {g : Ghost} {e branch : Exp} (hb : Branch g e branch) {out : Outcome}
    (h : g.post branch out = true) : g.post e out = true := by
  obtain ⟨sig, st'⟩ := out
  cases sig with
  | normal v =>
    obtain ⟨ty, targets, hty, hbr, hinv⟩ := post_normal.mp h
    obtain ⟨t', ht', hsub⟩ := hb.targets
    refine post_normal.mpr ⟨ty, t', hb.sameTy ty hty, ht', ?_⟩
    -- the old loans are in scope, so the term's places are rooted at variables in scope
    have hold : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length + 1 ∧ l.target.root ≤ l.holder := by
      intro l hl
      have := hinv.scope l (by simp [Ghost.value, Ghost.pushed, hl])
      simpa [Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] using this
    have hroots := borrowExp_le e (fun l hl => (hold l hl).2) ht'
    refine Ghost.Inv.congr
      (hinv.loans (loans := t'.map (⟨g.ctx.vars.length, ·⟩) ++ g.loans) ?_ ?_) rfl rfl rfl
    · intro l hl
      simp only [Ghost.value, Ghost.pushed, List.mem_append, List.mem_map] at hl ⊢
      rcases hl with ⟨x, hx, rfl⟩ | hl
      · exact .inl ⟨x, hsub targets hbr x hx, rfl⟩
      · exact .inr hl
    · intro l hl
      simp only [Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, List.length_cons,
        List.mem_append, List.mem_map] at hl ⊢
      rcases hl with ⟨x, hx, rfl⟩ | hl
      · have := hroots x hx
        simp only [Ghost.borrowCtx] at this
        exact ⟨Nat.lt_succ_self _, Nat.le_trans this (Nat.sub_le _ _)⟩
      · exact hold l hl
  | brk | cont | ret v =>
    rw [post_exit (by simp)] at h ⊢
    exact h

/-- A branch that keeps the invariant, run from the state of a good visit of the term, has good
visits and an outcome that keeps the invariant after the term. -/
theorem Branch.keeps {ctx : Ctx} {g : Ghost} {e branch : Exp} {st : State}
    (hb : Branch g e branch) (hk : Keeps ctx branch) (hcalls : CallsRefFree ctx branch)
    (hgood : Good g e st) :
    (∀ cv ∈ cvisits ctx g branch st.tick, cv.good = true) ∧
      ∀ out, branch.eval ctx st.tick = some out → g.post e out = true := by
  have hg : CVisit.good ⟨⟨branch, st.tick⟩, g⟩ = true := by
    refine good_iff.mpr ⟨hgood.inv.tick.mono ?_, hb.typed, hb.borrowed⟩
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact .inl h
    · exact .inr (hb.used x h)
  obtain ⟨hvis, hpost⟩ := hk g st.tick hcalls hg
  exact ⟨hvis, fun out hout => hb.post (hpost out hout)⟩

theorem join_ok {a b r : Option Ty} {what : String} (h : Check.join a b what = .ok r) :
    (∀ ty, a = some ty → r = some ty) ∧ (∀ ty, b = some ty → r = some ty) := by
  unfold Check.join at h
  split at h
  · cases h; simp
  · cases h; simp
  · split at h
    · cases h
      rename_i s t _ heq
      have := eq_of_beq heq
      subst this
      simp
    · cases h

theorem bind_ok_iff {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind]
  | ok a => simp [bind, Except.bind]

theorem expectAtom_bind {c : Check.Ctx} {a : Atom} {ty : Ty} {what : String} {α : Type}
    {k : Unit → Except String α} {r : α} (h : (Check.expectAtom c a ty what >>= k) = .ok r) :
    k () = .ok r := by
  obtain ⟨⟨⟩, _, h⟩ := bind_eq_ok h
  exact h

/-! ## `if` -/

theorem typeOf_ite {c : Check.Ctx} {cond : Atom} {a b : Exp} {t : Option Ty}
    (h : Check.typeOf c (.ite cond a b) = .ok t) :
    ∃ ta tb, Check.typeOf c a = .ok ta ∧ Check.typeOf c b = .ok tb ∧
      Check.join ta tb "the branches of an `if`" = .ok t := by
  simp only [Check.typeOf] at h
  have h := expectAtom_bind h
  obtain ⟨ta, hta, h⟩ := bind_eq_ok h
  obtain ⟨tb, htb, h⟩ := bind_eq_ok h
  exact ⟨ta, tb, hta, htb, h⟩

theorem borrowExp_ite {c : Check.Ctx} {loans : List Loan} {live : List Nat} {cond : Atom}
    {a b : Exp} {t : List Target} (h : borrowExp c loans live (.ite cond a b) = .ok t) :
    ∃ ta tb, borrowExp c loans live a = .ok ta ∧ borrowExp c loans live b = .ok tb ∧
      t = ta ++ tb := by
  simp only [borrowExp] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ta, hta, h⟩ := bind_eq_ok h
  obtain ⟨tb, htb, h⟩ := bind_eq_ok h
  exact ⟨ta, tb, hta, htb, (pure_eq_ok h)⟩

theorem ite_branches {g : Ghost} {cond : Atom} {a b : Exp} {st : State}
    (hgood : Good g (.ite cond a b) st) :
    Branch g (.ite cond a b) a ∧ Branch g (.ite cond a b) b := by
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ta, tb, hta, htb, hj⟩ := typeOf_ite ht
  obtain ⟨xa, xb, hxa, hxb, rfl⟩ := borrowExp_ite hb
  have hj' := join_ok hj
  refine ⟨⟨⟨ta, hta⟩, fun ty h => ?_, ⟨xa, hxa⟩, ⟨_, hb, fun t' h' x hx => ?_⟩, fun x hx => ?_⟩,
    ⟨⟨tb, htb⟩, fun ty h => ?_, ⟨xb, hxb⟩, ⟨_, hb, fun t' h' x hx => ?_⟩, fun x hx => ?_⟩⟩
  · rw [ht, hj'.1 ty (by rw [hta] at h; cases h; rfl)]
  · rw [hxa] at h'; cases h'; exact List.mem_append_left _ hx
  · simp [usedLevels, hx]
  · rw [ht, hj'.2 ty (by rw [htb] at h; cases h; rfl)]
  · rw [hxb] at h'; cases h'; exact List.mem_append_right _ hx
  · simp [usedLevels, hx]

/-- An `if` keeps the invariant when its branches do, because each branch is a `Branch` of
it. -/
theorem ite_keeps (ctx : Ctx) (cond : Atom) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.ite cond a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨hba, hbb⟩ := ite_branches hgood
  have ka := hba.keeps hka (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls) hgood
  have kb := hbb.keeps hkb (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls) hgood
  refine ⟨?_, ?_⟩
  · intro cv hcv
    simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv
      · exact ka.1 cv hcv
      · exact kb.1 cv hcv
      · simp at hcv
  · intro out hout
    simp only [Exp.eval] at hout
    split at hout
    · exact ka.2 out hout
    · exact kb.2 out hout
    · simp at hout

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

theorem callees_at :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm →
      ∀ s ∈ arm.callees, s ∈ arms.callees
  | .nil, _, _, h => by simp [armAt] at h
  | .cons _ _, 0, _, h => by
    simp [armAt] at h; subst h; intro s hs; simp [ExpList.callees, hs]
  | .cons _ rest, k + 1, _, h => by
    intro s hs; simp only [ExpList.callees, List.mem_append]
    exact .inr (callees_at (arms := rest) (k := k) h s hs)

theorem casesTy_at {c : Check.Ctx} :
    ∀ {n : Nat} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.casesTy c n arms = .ok r → armAt arms k = some arm →
      (∃ t, Check.typeOf c arm = .ok t) ∧
        ∀ ty, Check.typeOf c arm = .ok (some ty) → r = some ty
  | _, .nil, _, _, _, _, h => by simp [armAt] at h
  | 0, .cons _ _, _, _, _, h, _ => by simp [Check.casesTy] at h
  | n + 1, .cons arm rest, k, a, r, h, hat => by
    simp only [Check.casesTy] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    have hj := join_ok h
    cases k with
    | zero =>
      simp [armAt] at hat; subst hat
      exact ⟨⟨t1, ht1⟩, fun ty hty => hj.1 ty (by rw [ht1] at hty; cases hty; rfl)⟩
    | succ k =>
      obtain ⟨h1, h2⟩ := casesTy_at ht2 hat
      exact ⟨h1, fun ty hty => hj.2 ty (h2 ty hty)⟩

theorem borrowCases_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {ts : List Target},
      borrowCases c loans live arms = .ok ts → armAt arms k = some arm →
      ∃ t, borrowExp c loans live arm = .ok t ∧ ∀ x ∈ t, x ∈ ts
  | .nil, _, _, _, _, h => by simp [armAt] at h
  | .cons arm rest, k, a, ts, h, hat => by
    simp only [borrowCases] at h
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨t2, ht2, h⟩ := bind_eq_ok h
    have h := pure_eq_ok h
    subst h
    cases k with
    | zero =>
      simp [armAt] at hat; subst hat
      exact ⟨t1, ht1, fun x hx => List.mem_append_left _ hx⟩
    | succ k =>
      obtain ⟨t, ht, hsub⟩ := borrowCases_at ht2 hat
      exact ⟨t, ht, fun x hx => List.mem_append_right _ (hsub x hx)⟩

theorem usedArms_at {c : Check.Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm →
      ∀ x ∈ usedLevels (c.push .unit .payload) arm, x ∈ usedArms c arms
  | .nil, _, _, h => by simp [armAt] at h
  | .cons _ _, 0, _, h => by
    simp [armAt] at h; subst h; intro x hx; simp [usedArms, hx]
  | .cons _ rest, k + 1, _, h => by
    intro x hx; simp only [usedArms, List.mem_append]
    exact .inr (usedArms_at (arms := rest) (k := k) h x hx)

theorem usedCases_at {c : Check.Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm →
      ∀ x ∈ usedLevels c arm, x ∈ usedCases c arms
  | .nil, _, _, h => by simp [armAt] at h
  | .cons _ _, 0, _, h => by
    simp [armAt] at h; subst h; intro x hx; simp [usedCases, hx]
  | .cons _ rest, k + 1, _, h => by
    intro x hx; simp only [usedCases, List.mem_append]
    exact .inr (usedCases_at (arms := rest) (k := k) h x hx)

/-! ## `match` on numerals -/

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
    case isFalse =>
      obtain ⟨_, h, _⟩ := bind_eq_ok ht'
      exact absurd h throw_ne_ok
    obtain ⟨armsT, harms, ht'⟩ := bind_eq_ok ht'
    obtain ⟨dT, hd, hj⟩ := bind_eq_ok ht'
    have hj' := join_ok hj
    have hb' := hb
    simp only [borrowExp] at hb'
    obtain ⟨_, _, hb'⟩ := bind_eq_ok hb'
    obtain ⟨xa, hxa, hb'⟩ := bind_eq_ok hb'
    obtain ⟨xd, hxd, hb'⟩ := bind_eq_ok hb'
    have hb' := pure_eq_ok hb'
    subst hb'
    refine ⟨fun k arm hat => ?_, ⟨dT, hd⟩, fun ty h => ?_, ⟨xd, hxd⟩,
      ⟨_, hb, fun t' h' x hx => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨hty, hsame⟩ := casesTy_at harms hat
      obtain ⟨xk, hxk, hsub⟩ := borrowCases_at hxa hat
      refine ⟨hty, fun ty h => ?_, ⟨xk, hxk⟩, ⟨_, hb, fun t' h' x hx => ?_⟩, fun x hx => ?_⟩
      · rw [ht, hj'.1 ty (hsame ty h)]
      · rw [hxk] at h'; cases h'; exact List.mem_append_left _ (hsub x hx)
      · simp [usedLevels, usedCases_at hat x hx]
    · rw [ht, hj'.2 ty (by rw [hd] at h; cases h; rfl)]
    · rw [hxd] at h'; cases h'; exact List.mem_append_right _ hx
    · simp [usedLevels, hx]
  · exact absurd ht' throw_ne_ok

/-- A `match` on numerals keeps the invariant when its arms and its default do, because each of
them is a `Branch` of it. -/
theorem switch_keeps (ctx : Ctx) (scrut : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp)
    (harms : KeepsArms ctx arms) (hkd : Keeps ctx dflt) :
    Keeps ctx (.switch scrut cases arms dflt) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨hbArm, hbDflt⟩ := switch_branch hgood
  have kd := hbDflt.keeps hkd
    (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls) hgood
  have karm : ∀ k arm, armAt arms k = some arm →
      (∀ cv ∈ cvisits ctx g arm st.tick, cv.good = true) ∧
        ∀ out, arm.eval ctx st.tick = some out → g.post (.switch scrut cases arms dflt) out = true :=
    fun k arm hat => (hbArm k arm hat).keeps (keepsArms_at harms hat)
      (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, callees_at hat s hs]) hcalls) hgood
  refine ⟨?_, ?_⟩
  · intro cv hcv
    simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv
      · split at hcv
        · rw [cvisitArm_eq] at hcv
          split at hcv
          · exact (karm _ _ (by assumption)).1 cv hcv
          · simp at hcv
        · exact kd.1 cv hcv
      · simp at hcv
  · intro out hout
    simp only [Exp.eval] at hout
    split at hout
    · split at hout
      · simp only [evalArm_eq, Option.bind_eq_some_iff] at hout
        obtain ⟨arm, hat, hout⟩ := hout
        exact (karm _ _ hat).2 out hout
      · exact kd.2 out hout
    · simp at hout

/-! ## Loops -/

theorem typeOf_loop {c : Check.Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    {t : Option Ty} (h : Check.typeOf c (.loop ty lo hi limit body) = .ok t) :
    t = some .unit ∧
      ∃ tb, Check.typeOf { c.push (.scalar ty) .counter with inLoop := true } body = .ok tb := by
  simp only [Check.typeOf] at h
  have h := expectAtom_bind h
  have h := expectAtom_bind h
  split at h
  · obtain ⟨tb, htb, h⟩ := bind_eq_ok h
    refine ⟨?_, tb, htb⟩
    split at h
    · split at h
      · obtain ⟨_, h, _⟩ := bind_eq_ok h
        exact absurd h throw_ne_ok
      · exact (pure_eq_ok h)
    · exact (pure_eq_ok h)
  · obtain ⟨_, h, _⟩ := bind_eq_ok h
    exact absurd h throw_ne_ok

theorem borrowExp_loop {c : Check.Ctx} {loans : List Loan} {live : List Nat} {ty : Scalar}
    {lo hi : Atom} {limit : Nat} {body : Exp} {t : List Target}
    (h : borrowExp c loans live (.loop ty lo hi limit body) = .ok t) :
    t = [] ∧ ∃ tb, borrowExp (c.push (.scalar ty) .counter) loans
      (live ++ usedLevels c (.loop ty lo hi limit body)) body = .ok tb := by
  simp only [borrowExp] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨tb, htb, h⟩ := bind_eq_ok h
  exact ⟨pure_eq_ok h, tb, htb⟩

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
    have heq := State.eq_push_pop hc
    rw [heq] at h
    exact Ghost.inv_pop (extra := []) (by simp) hscope (g := g) (ty := ty) (binder := binder)
      (Ghost.Inv.congr h rfl (by simp [Ghost.pushVar]) rfl)

/-- A loop keeps the invariant when its body does. Each iteration starts from the invariant
with the variables the loop uses live, pushes the counter, which holds no reference, and pops it
and the body's value afterwards, by induction over the iterations. -/
theorem loop_keeps (ctx : Ctx) (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp)
    (hkb : Keeps ctx body) : Keeps ctx (.loop ty lo hi limit body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  have hcb : CallsRefFree ctx body :=
    callsRefFree_of_sub (fun s hs => by simpa [Exp.callees] using hs) hcalls
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨rfl, tb, htb⟩ := typeOf_loop ht
  obtain ⟨rfl, xb, hxb⟩ := borrowExp_loop hb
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
      (bodyGhost.liveAfter ++ usedLevels bodyGhost.ctx body) (by
        intro x hx hlt
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hx
        · simp only [live, e, usedLevels, List.mem_append]
          right; right
          rwa [usedLevels_congr body (c := bodyGhost.ctx)
            (c' := g.ctx.push (.scalar ty) .counter) rfl] at hx)
    refine good_iff.mpr ⟨Ghost.Inv.congr hp rfl rfl rfl, ⟨tb, htb⟩, ⟨xb, ?_⟩⟩
    show borrowExp (g.borrowCtx.push (.scalar ty) .counter) g.loans live body = _
    simp only [live, ← Ghost.usedLevels_borrowCtx]
    exact hxb
  -- an outcome of the loop that finishes normally pushes `()`
  have hdone : ∀ s, g.Inv live s → g.post e ⟨.normal .unit, s⟩ = true := by
    intro s hs
    refine post_normal.mpr ⟨.unit, [], ht, hb, ?_⟩
    have := hs.pushRefFree (v := .unit) rfl (ty := .unit) rfl .local
      (g.liveAfter ++ [g.ctx.vars.length]) (by
        intro x hx hlt
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact List.mem_append_left _ hx
        · omega)
    exact Ghost.Inv.congr this rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl
  -- after an iteration that goes on, the invariant holds again
  have hnext : ∀ s i out, g.Inv live s →
      body.eval ctx (s.push (.scalar ty i)) = some out →
      ((∀ v, out.signal ≠ .ret v) → g.Inv live out.pop.state) ∧
      (∀ v, out.signal = .ret v → g.inv g.liveAfter out.pop.state = true) := by
    intro s i out hs hev
    have hp := (hkb bodyGhost _ hcb (hstart s i hs)).2 out hev
    obtain ⟨sig, st'⟩ := out
    have hbody : (∀ v, sig ≠ .ret v) → bodyGhost.Inv bodyGhost.liveAfter st' := by
      intro hsig
      cases sig with
      | normal v =>
        obtain ⟨tyv, tgs, _, _, hinv⟩ := post_normal.mp hp
        have := Ghost.inv_pop (g := bodyGhost) (extra := tgs.map (⟨_, ·⟩)) (by simp)
          (fun l hl => Nat.lt_succ_of_lt (hs.scope l hl).1) (ty := tyv) (binder := .local) hinv
        exact this.mono (fun x hx => List.mem_append_left _ hx)
      | ret v => exact absurd rfl (hsig v)
      | brk | cont =>
        rw [post_exit (by simp)] at hp
        exact Ghost.inv_iff.mp hp
    refine ⟨fun hsig => ?_, fun v hsig => ?_⟩
    · have hb := hbody hsig
      have hb' : (g.pushVar (.scalar ty) .counter).Inv live st' := Ghost.Inv.congr hb rfl rfl rfl
      exact hb'.pop (fun l hl => (hs.scope l hl).1)
    · simp only at hsig
      subst hsig
      rw [post_exit (by simp)] at hp
      have hb : (g.pushVar (.scalar ty) .counter).Inv bodyGhost.liveAfter st' :=
        Ghost.Inv.congr (Ghost.inv_iff.mp hp) rfl rfl rfl
      have := hb.pop (fun l hl => (hs.scope l hl).1)
      exact Ghost.inv_iff.mpr (this.mono (fun x hx => List.mem_append_left _ hx))
  -- an iteration that maps to an outcome
  have hstep : ∀ s i st' sig, g.Inv live s → (∀ v, sig ≠ .ret v) →
      (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop = some ⟨sig, st'⟩ →
      g.Inv live st' := by
    intro s i st' sig hs hsig hev
    simp only [Option.map_eq_some_iff] at hev
    obtain ⟨o, hev, hpop⟩ := hev
    have h1 := (hnext s i o hs hev).1 (by
      intro v hv; apply hsig v; rw [← hv]; simp [Outcome.pop] at hpop; rw [← hpop.1])
    rw [hpop] at h1
    exact h1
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
      simp only [Exp.iterate, Option.some.injEq] at hout
      subst hout
      exact hdone s hs
    | succ count ih =>
      intro i s hs
      refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
      · simp only [visitIterate, List.mem_append] at hcv
        rcases hcv with hcv | hcv
        · exact ((hkb bodyGhost _ hcb (hstart s i hs)).1) cv hcv
        · split at hcv
          · rename_i v st' hev
            exact (ih (i + 1) st' (hstep s i st' _ hs (by simp) hev)).1 cv hcv
          · rename_i st' hev
            exact (ih (i + 1) st' (hstep s i st' _ hs (by simp) hev)).1 cv hcv
          · simp at hcv
      · simp only [Exp.iterate] at hout
        split at hout
        · rename_i v st' hev
          exact (ih (i + 1) st' (hstep s i st' _ hs (by simp) hev)).2 out hout
        · rename_i st' hev
          exact (ih (i + 1) st' (hstep s i st' _ hs (by simp) hev)).2 out hout
        · rename_i st' hev
          simp only [Option.some.injEq] at hout
          subst hout
          exact hdone st' (hstep s i st' _ hs (by simp) hev)
        · rename_i v st' hev
          simp only [Option.map_eq_some_iff] at hev
          obtain ⟨o, hev, hpop⟩ := hev
          have := (hnext s i o hs hev).2 v (by simp [Outcome.pop] at hpop; rw [← hpop.1])
          rw [hpop] at this
          simp only [Option.some.injEq] at hout
          subst hout
          rw [post_exit (by simp)]
          exact this
        · simp at hout
  refine ⟨?_, ?_⟩
  · intro cv hcv
    simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv
      · split at hcv
        · exact (hiter _ _ _ hgood.inv.tick).1 cv hcv
        · simp at hcv
      · simp at hcv
  · intro out hout
    simp only [Exp.eval] at hout
    split at hout
    · split at hout
      · exact (hiter _ _ _ hgood.inv.tick).2 out hout
      · simp at hout
    · simp at hout

end Millipede.Borrow.NoAlias
