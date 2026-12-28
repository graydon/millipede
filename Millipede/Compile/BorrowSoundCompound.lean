module

public import Millipede.Compile.BorrowSoundPush

/-!
# Compound terms keep the invariant

The compound terms whose parts run in the term's state keep the invariant of
`Millipede.Compile.BorrowSoundInv` when their parts do: `seq_keeps`, `ite_keeps`, `switch_keeps`
and `loop_keeps`, the last by induction over the iterations. `Ghost.inv_pop` gives the invariant
before a value was pushed, which a sequence needs after its first part and a loop after each
iteration. By `Branch.keeps`, a branch whose type and places are among the term's keeps the
invariant for the term; the places of a branch that does not run are rooted at variables in
scope by `borrowExp_le`.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-! ## Popping a variable -/

/-- A reference covered in one state of the checker is covered in another that has the same
loans of its holder and the same exclusiveness for it. -/
private theorem Ghost.covered_restrict {g g' : Ghost} {h : Nat} {x : Held} (hc : g'.covered h x = true)
    (hbase : g'.base = g.base) (hloans : ∀ l ∈ g'.loans, l.holder = h → l ∈ g.loans)
    (hex : g'.exclusiveAt h x = g.exclusiveAt h x) : g.covered h x = true := by
  simp only [Ghost.covered, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, hex,
    hbase] at hc ⊢
  exact hc.imp_right fun ⟨l, hl, h⟩ => ⟨l, hloans l hl h.1.1.1, h⟩

/-- The invariant after a variable is pushed, with loans added for it, gives the invariant before
the push when the old loans' holders are old variables: no other cell points at the youngest. -/
public theorem Ghost.inv_pop {g : Ghost} {ty : Ty} {binder : Check.Binder} {extra : List Loan}
    {live : List Nat} {st : State} {v : Val} (hextra : ∀ l ∈ extra, l.holder = g.ctx.vars.length)
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).Inv live (st.push v)) :
    g.Inv live st := by
  have hlen : st.cells.length = g.base + g.ctx.vars.length := by
    have := h.len; simp [State.push, Ghost.pushVar, Check.Ctx.push] at this; omega
  have hold : ∀ lvl ≠ st.cells.length, (st.push v).cellAt lvl = st.cellAt lvl := fun lvl hl => by
    simp [cellAt_push, hl]
  have hheld : ∀ a ∈ g.heldAt st, a ∈ (g.pushVar ty binder).heldAt (st.push v) := fun _ ha =>
    Ghost.heldAt_push ty binder hlen ▸ List.mem_append_left _ ha
  have hloan : ∀ l ∈ extra ++ g.loans, l.holder < g.ctx.vars.length → l ∈ g.loans := fun l hl hh =>
    (List.mem_append.mp hl).resolve_left fun he => by have := hextra l he; omega
  have hex : ∀ h' < g.ctx.vars.length, ∀ x,
      ({ g.pushVar ty binder with loans := extra ++ g.loans } : Ghost).exclusiveAt h' x =
        g.exclusiveAt h' x := fun _ hh => Ghost.exclusiveAt_pushVar g ty binder hh
  refine ⟨hlen, ?_, fun lvl hl => hold lvl (by omega) ▸ h.targets lvl hl, fun w hw => ?_,
      fun h' t w ht hw => ?_, fun l hl => ⟨hscope l hl, (h.scope l (by simp [hl])).2⟩, fun a ha =>
      Ghost.covered_restrict (h.covered a (hheld a ha)) rfl
        (fun l hl hh => hloan l hl (hh ▸ mem_heldAt_lt ha)) (hex _ (mem_heldAt_lt ha) _),
      fun ⟨_, _⟩ ha ⟨_, _⟩ hb => ?_⟩
  · have := h.down; simp only [pointsDown, List.all_eq_true, List.mem_range] at this ⊢
    exact fun lvl hl => hold lvl (by omega) ▸ this lvl (by simp [State.push]; omega)
  · obtain ⟨ha, hp⟩ := h.cells w (by simp [State.push, hw])
    exact ⟨ha, fun x hx =>
      if hr : x.span.path.root = st.cells.length then by simp [State.cellAt, hr]
      else hold _ hr ▸ hp x hx⟩
  · exact h.shapes h' t w ((Ghost.varTy_pushVar g ty binder (Ghost.varTy_lt ht)).trans ht)
      (by show (st.push v).cellAt (g.base + h') = some w
          rw [hold _ (by have := Ghost.varTy_lt ht; omega)]; exact hw)
  · have hla := mem_heldAt_lt ha; have hlb := mem_heldAt_lt hb
    have hp := h.pairs _ (hheld _ ha) _ (hheld _ hb)
    simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true, hex _ hla, hex _ hlb] at hp ⊢
    exact hp.imp (fun h => h.imp_right fun ⟨l, hl, hh, hln⟩ => ⟨l, hloan l hl (hh ▸ hla), hh, hln⟩)
      fun ⟨l, hl, hh, hln⟩ => ⟨l, hloan l hl (hh ▸ hlb), hh, hln⟩

/-! ## What the checker computes depends only on the number of variables -/

/-- The levels the checker computes depend only on how many variables are in scope. -/
private theorem level_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) (idx : Nat) :
    level c idx = level c' idx := by simp [level, h]

public theorem placeLevels_congr {c c' : Check.Ctx} (h : c.vars.length = c'.vars.length) :
    ∀ p, placeLevels c p = placeLevels c' p
  | .var _ => by simp [placeLevels, level_congr h]
  | .field base _ | .deref base => by simp [placeLevels, placeLevels_congr h base]
  | .index base a => by cases a <;> simp [placeLevels, placeLevels_congr h base, level_congr h]

mutual
public theorem usedLevels_congr :
    ∀ (e : Exp) {c c' : Check.Ctx},
      c.vars.length = c'.vars.length → usedLevels c e = usedLevels c' e
  | e, c, c', h => by
    have hp : ∀ ty b, (c.push ty b).vars.length = (c'.push ty b).vars.length := by
      simp [Check.Ctx.push, h]
    cases e <;> simp only [usedLevels, atomLevels, level_congr h, placeLevels_congr h] <;>
      simp only [usedLevels_congr _ h, usedLevels_congr _ (hp _ _), (usedArms_congr _ h).1,
        (usedArms_congr _ h).2]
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

public theorem good_iff {g : Ghost} {e : Exp} {st : State} :
    CVisit.good ⟨⟨e, st⟩, g⟩ = true ↔ Good g e st := by
  simp only [CVisit.good, Bool.and_eq_true, Ghost.inv_iff]
  exact
    ⟨fun ⟨⟨hi, ht⟩, hb⟩ => ⟨hi, isSome_toOption ht, isSome_toOption hb⟩,
      fun ⟨hi, ⟨_, ht⟩, ⟨_, hb⟩⟩ =>
      ⟨⟨hi, by simp [ht, Except.toOption]⟩, by simp [hb, Except.toOption]⟩⟩

/-- The checker's state after a value of type `ty` that points at `targets` is pushed as a new
variable. -/
public theorem post_normal {g : Ghost} {e : Exp} {v : Val} {st : State} :
    g.post e ⟨.normal v, st⟩ = true ↔
      ∃ ty targets,
        Check.typeOf g.ctx e = .ok (some ty) ∧
          borrowExp g.borrowCtx g.loans g.liveAfter e = .ok targets ∧
          (g.value ty targets).Inv (g.liveAfter ++ [g.ctx.vars.length]) (st.push v) := by
  simp only [Ghost.post];
  split <;> simp_all [← Ghost.inv_iff, Ghost.value, Ghost.pushed, Ghost.pushVar]

public theorem post_exit {g : Ghost} {e : Exp} {sig : Signal} {st : State} (hsig : ∀ v, sig ≠ .normal v) :
    g.post e ⟨sig, st⟩ = g.inv g.liveAfter st := by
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

public theorem Ghost.Inv.postRefFree {g : Ghost} {e : Exp} {live : List Nat} {st : State} {ty : Ty}
    {v : Val} (h : g.Inv live st) (ht : Check.typeOf g.ctx e = .ok (some ty))
    (hb : borrowExp g.borrowCtx g.loans g.liveAfter e = .ok []) (hv : refFree v = true)
    (hfree : Lower.Ty.holdsRef ty = false) (hlive : ∀ x ∈ g.liveAfter, x ∈ live) :
    g.post e ⟨.normal v, st⟩ = true :=
  post_normal.mpr
    ⟨ty, [], ht, hb,
      Ghost.Inv.congr
        (h.pushRefFree hv hfree .local (g.liveAfter ++ [g.ctx.vars.length]) fun x hx _ =>
          hlive x
            ((List.mem_append.mp hx).resolve_right
              (by
                simp; omega)))
        rfl (by simp [Ghost.value, Ghost.pushed, Ghost.pushVar]) rfl⟩

public theorem Ghost.Inv.popValue {g : Ghost} {ty : Ty} {tgs : List Target} {live : List Nat} {st : State}
    {v : Val} (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.value ty tgs).Inv live (st.push v)) : g.Inv live st :=
  Ghost.inv_pop (by simp) hscope h

public theorem Ghost.Inv.withLive {g : Ghost} {live : List Nat} {st : State} (l : List Nat)
    (h : g.Inv live st) : ({ g with liveAfter := l } : Ghost).Inv live st :=
  Ghost.Inv.congr h rfl rfl rfl

public theorem Ghost.Inv.ofWithLive {g : Ghost} {live : List Nat} {st : State} {l : List Nat}
    (h : ({ g with liveAfter := l } : Ghost).Inv live st) : g.Inv live st :=
  Ghost.Inv.congr h rfl rfl rfl

public theorem Ghost.Inv.mono {g : Ghost} {live live' : List Nat} {st : State} (h : g.Inv live st)
    (hsub : ∀ x ∈ live', x ∈ live) : g.Inv live' st :=
  Ghost.inv_iff.mp (Ghost.inv_mono hsub (Ghost.inv_iff.mpr h))

public theorem Ghost.Inv.tick {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    g.Inv live st.tick :=
  Ghost.inv_iff.mp (Ghost.inv_iff.mpr h : g.inv live st = true)

private theorem callsRefFree_of_sub {ctx : Ctx} {e e' : Exp} (hsub : ∀ s ∈ e'.callees, s ∈ e.callees)
    (h : CallsRefFree ctx e) : CallsRefFree ctx e' := fun s hs => h s (hsub s hs)

/-! ## Sequences -/

public theorem typeOf_seq {c : Check.Ctx} {a b : Exp} {t : Option Ty}
    (h : Check.typeOf c (.seq a b) = .ok t) :
    (∃ ta, Check.typeOf c a = .ok ta) ∧
      ∀ ta, Check.typeOf c a = .ok (some ta) → Check.typeOf c (.seq a b) = Check.typeOf c b := by
  simp only [Check.typeOf, bind, Except.bind] at h ⊢; split at h <;> simp_all
  rintro ta rfl hlin; simp [hlin, throw, throwThe, MonadExceptOf.throw] at h

/-- An early-exit outcome in a context with extra live variables keeps the invariant with fewer
live variables. -/
public theorem Ghost.post_exit_mono {g : Ghost} {e e' : Exp} {extra : List Nat} {sig : Signal}
    {st : State} (hsig : ∀ v, sig ≠ .normal v)
    (h : ({ g with liveAfter := g.liveAfter ++ extra } : Ghost).post e' ⟨sig, st⟩ = true) :
    g.post e ⟨sig, st⟩ = true := by
  rw [post_exit hsig] at h ⊢
  exact Ghost.inv_mono (fun _ => List.mem_append_left _) h

/-- A sequence keeps the invariant when its two parts do: the first runs with the variables of
the second live after it, and its value is popped before the second runs. -/
public theorem seq_keeps (ctx : Ctx) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.seq a b) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨⟨ta, hta⟩, hseqT⟩ := typeOf_seq ht
  have hseqB :
    borrowExp g.borrowCtx g.loans g.liveAfter (.seq a b) =
      borrowExp g.borrowCtx g.loans g.liveAfter b :=
    let ⟨_, htb, _⟩ := bind_eq_ok hb; by simp [borrowExp, htb, bind, Except.bind]
  let ga : Ghost := { g with liveAfter := g.liveAfter ++ usedLevels g.ctx b }
  obtain ⟨hvisA, hpostA⟩ :=
    hka ga st.tick (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls)
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by
                simp only [ga, usedLevels, List.mem_append] at hx ⊢
                rcases hx with (hx | hx) | hx <;> simp [hx]).withLive _,
          ⟨ta, hta⟩, by
          simpa [ga, borrowExp, ← Ghost.usedLevels_borrowCtx, Ghost.borrowCtx] using
            (bind_eq_ok hb).imp fun _ h => h.1⟩)
  have hsecond : ∀ v st', a.eval ctx st.tick = some ⟨.normal v, st'⟩ →
      (∀ cv ∈ cvisits ctx g b st', cv.good = true) ∧
        ∀ out, b.eval ctx st' = some out → g.post (.seq a b) out = true := fun v st' hev => by
    obtain ⟨ty, tgs, htyA, _, hinv⟩ := post_normal.mp (hpostA _ hev)
    have hkb' := hkb g st' (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls)
      (good_iff.mpr
        ⟨((hinv.popValue (g := ga) (fun l hl => (hgood.inv.scope l hl).1)).mono fun _ =>
              List.mem_append_left _).ofWithLive,
          ⟨t, hseqT ty htyA ▸ ht⟩, ⟨targets, hseqB ▸ hb⟩⟩)
    exact ⟨hkb'.1, fun out hout => post_congr out (hseqT ty htyA) hseqB ▸ hkb'.2 out hout⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisA cv hcv
    · split at hcv <;> first | exact (hsecond _ _ ‹_›).1 cv hcv | cases hcv
  · simp only [Exp.eval] at hout; split at hout
    · exact (hsecond _ _ ‹_›).2 out hout
    · rename_i _ _ hne hev; cases hout
      exact Ghost.post_exit_mono (fun v h => hne v (by subst h; rfl)) (hpostA _ hev)
    · cases hout

/-! ## The places a value points at are rooted at variables in scope -/

/-- The places that `Borrow.escape` keeps are rooted at variables older than the one going out
of scope, when those it is given are rooted at it or older ones: it keeps none rooted at it. -/
private theorem escape_le {lvl : Nat} {ty : Ty} {binder : String} {targets t : List Target}
    (h : escape lvl ty binder targets = .ok t) (hle : ∀ x ∈ targets, x.root ≤ lvl) :
    ∀ x ∈ t, x.root ≤ lvl - 1 := by
  intro x hx;
  have hm : x ∈ targets ∧ x.root ≠ lvl := by
    unfold escape at h; split at h <;> (try split at h) <;> cases h <;> simp_all [List.all_eq_true]
  exact Nat.le_pred_of_lt (Nat.lt_of_le_of_ne (hle x hm.1) hm.2)

private theorem rootPath_le (c : Check.Ctx) : ∀ p : Place, (rootPath c p).1 ≤ c.vars.length - 1
  | .var idx => by simp [rootPath, level]
  | .field base _ | .index base _ | .deref base => by simpa [rootPath] using rootPath_le c base

public theorem heldBy_le {loans : List Loan} (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {r : Nat}
    {x : Target} (hx : x ∈ heldBy loans r) : x.root ≤ r := by
  simp only [heldBy, List.mem_map, List.mem_filter, beq_iff_eq] at hx
  rcases hx with ⟨l, ⟨hlm, heq⟩, rfl⟩; exact heq ▸ hl l hlm

private theorem borrowTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {ex : Bool} {p : Place} :
    ∀ x ∈ borrowTargets c loans ex p, x.root ≤ c.vars.length - 1 := by
  have := rootPath_le c p; simp only [borrowTargets, List.mem_cons]
  exact fun x hx => hx.elim (· ▸ this) fun hx => Nat.le_trans (heldBy_le hl hx) this

private theorem bind_pure_eq {α β : Type} {x : Except String α} {b c : β}
    (h : (x >>= fun _ => pure b) = .ok c) : c = b := by
  cases x with
  | error => cases h
  | ok => exact pure_eq_ok h

private theorem readChecked_le {c : Check.Ctx} {loans : List Loan} {live : List Nat}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {p : Place} {t : List Target}
    (h : readChecked c loans live p = .ok t) : ∀ x ∈ t, x.root ≤ c.vars.length - 1 := by
  obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨ty, _, h⟩ := bind_eq_ok h; intro x hx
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
  let ⟨⟨⟩, _, h⟩ := bind_eq_ok h;
  h

/-- A check followed by two steps whose places are joined succeeds only when both steps do. -/
private theorem bind_append_ok {x : Except String Unit} {y z : Except String (List Target)}
    {t : List Target} (h : (x >>= fun _ => y >>= fun a => z >>= fun b => pure (a ++ b)) = .ok t) :
    ∃ ta tb, y = .ok ta ∧ z = .ok tb ∧ t = ta ++ tb :=
  let ⟨ta, ha, h⟩ := bind_eq_ok (bind_unit_ok h);
  let ⟨tb, hb, h⟩ := bind_eq_ok h
  ⟨ta, tb, ha, hb, pure_eq_ok h⟩

mutual
/-- Every place the borrow checker says a value points at is rooted at a variable in scope, when
every loan is rooted at a variable no younger than its holder. -/
public theorem borrowExp_le :
    ∀ (e : Exp) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowExp c loans live e = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .letIn ty bound body, c, loans, live, t, hl, h => by
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h; obtain ⟨tv, hv, h⟩ := bind_eq_ok h
    have hbl := borrowExp_le bound hl hb
    simpa [Check.Ctx.push] using escape_le h <| by
      simpa [Check.Ctx.push] using borrowExp_le body (c := c.push ty .local) (fun l hl' => by
        rcases List.mem_append.mp hl' with hm | hlm
        · obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hm; exact Nat.le_trans (hbl _ hx) (Nat.sub_le _ 1)
        · exact hl _ hlm) hv
  | .seq _ b, _, _, _, _, hl, h => let ⟨_, _, h⟩ := bind_eq_ok h; borrowExp_le b hl h
  | .matchEnum _ arms, _, _, _, _, hl, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok (bind_unit_ok h)
    split at h <;> first | exact borrowArms_le arms hl h | cases h
  | .ite _ a b, _, _, _, _, hl, h =>
    let ⟨_, _, ha, hb, ht⟩ := bind_append_ok h
    ht ▸ List.forall_mem_append.mpr ⟨borrowExp_le a hl ha, borrowExp_le b hl hb⟩
  | .switch _ _ arms b, _, _, _, _, hl, h =>
    let ⟨_, _, ha, hb, ht⟩ := bind_append_ok h
    ht ▸ List.forall_mem_append.mpr ⟨borrowCases_le arms hl ha, borrowExp_le b hl hb⟩
  | .atom (.var _), _, _, _, _, hl, h | .read _, _, _, _, _, hl, h => readChecked_le hl h
  | .atom (.lit ..), _, _, _, _, _, h | .atom .unit, _, _, _, _, _, h | .brk, _, _, _, _, _, h |
    .cont, _, _, _, _, _, h => by cases h; simp
  | .un .., _, _, _, _, _, h | .ctor .., _, _, _, _, _, h | .ret _, _, _, _, _, _, h |
    .len _, _, _, _, _, _, h | .mk .., _, _, _, _, _, h => by cases bind_pure_eq h; simp
  | .bin .., _, _, _, _, _, h | .checked .., _, _, _, _, _, h | .call .., _, _, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h; cases bind_pure_eq h; simp
  | .assign .., _, _, _, _, _, h | .loop .., _, _, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h; cases bind_pure_eq h; simp
  | .borrow .., _, _, _, _, hl, h => by cases bind_pure_eq h; exact borrowTargets_le hl
  | .slice .., _, _, _, _, hl, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases bind_pure_eq h; exact borrowTargets_le hl
  | .borrow2 .., _, _, _, _, hl, h => by
    simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h <;> try cases h)
    exact List.forall_mem_append.mpr ⟨borrowTargets_le hl, borrowTargets_le hl⟩
private theorem borrowArms_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {tys : TyList}
      {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowArms c loans live tys arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, _, h => by
    simp [borrowArms] at h; subst h; simp
  | .cons .., _, _, _, .nil, _, _, h => by simp [borrowArms] at h
  | .cons arm rest, c, loans, live, .cons ty tys, _, hl, h => by
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h; obtain ⟨te, he, h⟩ := bind_eq_ok h
    obtain ⟨tr, hr, h⟩ := bind_eq_ok h; cases pure_eq_ok h
    refine List.forall_mem_append.mpr ⟨escape_le he ?_, borrowArms_le rest hl hr⟩
    simpa [Check.Ctx.push] using borrowExp_le arm (c := c.push ty .payload) hl ha
private theorem borrowCases_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowCases c loans live arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, h => by
    cases h; simp
  | .cons .., _, _, _, _, hl, h => by
    obtain ⟨_, ha, h⟩ := bind_eq_ok h; obtain ⟨_, hb, h⟩ := bind_eq_ok h; cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowExp_le _ hl ha, borrowCases_le _ hl hb⟩
end

/-! ## Branches -/

/-- What a branch of a term shares with the term, as the checks see them. This is proof-only
evidence. -/
public structure Branch (g : Ghost) (e branch : Exp) : Prop where
  /-- the types accept the branch, and a type it gives is the term's -/
  typed :
    ∃ t,
      Check.typeOf g.ctx branch = .ok t ∧ ∀ ty, t = some ty → Check.typeOf g.ctx e = .ok (some ty)
  /-- the borrow checker accepts the branch and the term, and the places the branch's value
  points at are among the term's -/
  borrowed :
    ∃ t t',
      borrowExp g.borrowCtx g.loans g.liveAfter branch = .ok t ∧
        borrowExp g.borrowCtx g.loans g.liveAfter e = .ok t' ∧ ∀ x ∈ t, x ∈ t'
  /-- the branch uses only variables that the term uses -/
  used : ∀ x ∈ usedLevels g.ctx branch, x ∈ usedLevels g.ctx e

/-- A branch that keeps the invariant, run from a good visit of the term, has good visits and an
outcome that keeps it after the term, whose places are rooted in scope by `borrowExp_le`. -/
public theorem Branch.keeps {ctx : Ctx} {g : Ghost} {e branch : Exp} {st : State} (hb : Branch g e branch)
    (hk : Keeps ctx branch) (hcalls : CallsRefFree ctx branch) (hgood : Good g e st) :
    (∀ cv ∈ cvisits ctx g branch st.tick, cv.good = true) ∧
      ∀ out, branch.eval ctx st.tick = some out → g.post e out = true := by
  obtain ⟨tB, htB, hsame⟩ := hb.typed; obtain ⟨xB, t', hxB, ht', hsub⟩ := hb.borrowed
  obtain ⟨hvis, hpost⟩ := hk g st.tick hcalls (good_iff.mpr
    ⟨hgood.inv.tick.mono fun x hx => by simp only [List.mem_append] at hx ⊢; exact hx.imp_right (hb.used x),
      ⟨tB, htB⟩, ⟨xB, hxB⟩⟩)
  refine ⟨hvis, fun ⟨sig, st'⟩ hout => ?_⟩
  have h := hpost _ hout
  cases sig with
  | normal v =>
    obtain ⟨ty, targets, hty, hbr, hinv⟩ := post_normal.mp h
    cases hty.symm.trans htB; cases hbr.symm.trans hxB
    have hold := hgood.inv.scope; have hroots := borrowExp_le e (fun l hl => (hold l hl).2) ht'
    have hloans : ∀ l ∈ (g.value ty xB).loans, l ∈ (g.value ty t').loans := fun l hl => by
      simp only [Ghost.value, Ghost.pushed, List.mem_append, List.mem_map] at hl ⊢
      exact hl.imp_left fun ⟨x, hx, e⟩ => ⟨x, hsub x hx, e⟩
    refine post_normal.mpr ⟨ty, t', hsame ty rfl, ht', hinv.len, hinv.down, hinv.targets, hinv.cells, hinv.shapes,
      fun l hl => ?_, fun a ha => Ghost.covered_restrict (hinv.covered a ha) rfl (fun l hl _ => hloans l hl) rfl,
      fun a ha b hb => Ghost.pairOk_transfer (hinv.pairs a ha b hb) hloans rfl rfl (⟨·, ·⟩)⟩
    rcases List.mem_append.mp hl with hm | hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.lt_succ_self _, Nat.le_trans (hroots t ht) (Nat.sub_le _ 1)⟩
    · exact ⟨Nat.lt_succ_of_lt (hold l hl).1, (hold l hl).2⟩
  | brk | cont | ret _ => rw [post_exit (by simp)] at h ⊢; exact h

public theorem join_ok {a b r : Option Ty} {what : String} (h : Check.join a b what = .ok r) :
    (∀ ty, a = some ty → r = some ty) ∧ (∀ ty, b = some ty → r = some ty) := by
  unfold Check.join at h; split at h <;> (try split at h) <;> cases h <;> try simp
  obtain rfl := eq_of_beq ‹_›; simp

public theorem expectAtom_bind {c : Check.Ctx} {a : Atom} {ty : Ty} {what : String} {α : Type}
    {k : Unit → Except String α} {r : α} (h : (Check.expectAtom c a ty what >>= k) = .ok r) :
    k () = .ok r :=
  bind_unit_ok h

/-! ## `if` -/

/-- An `if` keeps the invariant when its branches, each a `Branch` of it, do. -/
public theorem ite_keeps (ctx : Ctx) (cond : Atom) (a b : Exp) (hka : Keeps ctx a) (hkb : Keeps ctx b) :
    Keeps ctx (.ite cond a b) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ta, hta, ht'⟩ := bind_eq_ok (expectAtom_bind ht)
  obtain ⟨tb, htb, hj⟩ := bind_eq_ok ht'; have hj := join_ok hj
  obtain ⟨xa, xb, hxa, hxb, rfl⟩ := bind_append_ok hb
  have ka := Branch.keeps (e := .ite cond a b)
    ⟨⟨ta, hta, fun ty h => by rw [ht, hj.1 ty h]⟩, ⟨xa, _, hxa, hb, fun _ => List.mem_append_left _⟩,
      fun x hx => by simp [usedLevels, hx]⟩
    hka (fun s hs => hcalls s (by simp [Exp.callees, hs])) hgood
  have kb := Branch.keeps (e := .ite cond a b)
    ⟨⟨tb, htb, fun ty h => by rw [ht, hj.2 ty h]⟩, ⟨xb, _, hxb, hb, fun _ => List.mem_append_right _⟩,
      fun x hx => by simp [usedLevels, hx]⟩
    hkb (fun s hs => hcalls s (by simp [Exp.callees, hs])) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv; exact good_iff.mpr hgood
    split at hcv <;> first | exact ka.1 cv hcv | exact kb.1 cv hcv | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;> first | exact ka.2 out hout | exact kb.2 out hout | cases hout

/-! ## Arms -/

/-- Arm `k` of a list of arms. -/
@[expose] public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

public theorem evalArm_eq (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k st = (armAt arms k).bind fun arm => arm.eval ctx st
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => by simp [ExpList.evalArm, armAt]
  | .cons _ rest, k + 1, st => by simp [ExpList.evalArm, armAt, evalArm_eq ctx rest k st]

public theorem cvisitArm_eq (ctx : Ctx) :
    ∀ (armGhost : Nat → Ghost) (arms : ExpList) (k : Nat) (st : State),
      cvisitArm ctx armGhost arms k st =
        match armAt arms k with
        | some arm => cvisits ctx (armGhost k) arm st
        | none => []
  | _, .nil, _, _ => by simp [cvisitArm, armAt]
  | _, .cons _ _, 0, _ => by simp [cvisitArm, armAt]
  | armGhost, .cons _ rest, k + 1, st => by
    simp [cvisitArm, armAt, cvisitArm_eq ctx (fun i => armGhost (i + 1)) rest k st]

public theorem keepsArms_at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      KeepsArms ctx arms → armAt arms k = some arm → Keeps ctx arm
  | .nil, _, _, _, h => by cases h
  | .cons _ _, 0, _, hk, h => by
    cases h; exact hk.1
  | .cons _ _, _ + 1, _, hk, h => keepsArms_at hk.2 h

/-- What a function of the arms gives for one arm, when it gives the arms' values one after the
other, is among what it gives for the arms. -/
private theorem mem_of_armAt {α : Type} {f : Exp → List α} {fs : ExpList → List α}
    (hcons : ∀ arm rest, fs (.cons arm rest) = f arm ++ fs rest) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm → ∀ x ∈ f arm, x ∈ fs arms
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => fun x hx => by
    cases h; simp [hcons, hx]
  | .cons _ rest, k + 1, _, h => fun x hx => by simp [hcons, mem_of_armAt hcons (k := k) h x hx]

public theorem callees_at {arms : ExpList} {k : Nat} {arm : Exp} (h : armAt arms k = some arm) :
    ∀ s ∈ arm.callees, s ∈ arms.callees :=
  mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) h

public theorem usedArms_at {c : Check.Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (h : armAt arms k = some arm) :
    ∀ x ∈ usedLevels (c.push .unit .payload) arm, x ∈ usedArms c arms :=
  mem_of_armAt (fs := usedArms c) (fun _ _ => rfl) h

public theorem casesTy_at {c : Check.Ctx} :
    ∀ {n : Nat} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.casesTy c n arms = .ok r →
        armAt arms k = some arm → ∃ t, Check.typeOf c arm = .ok t ∧ ∀ ty, t = some ty → r = some ty
  | _, .nil, _, _, _, _, h => by cases h
  | 0, .cons _ _, _, _, _, h, _ => by cases h
  | n + 1, .cons _ _, k, _, _, h, hat => by
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h; obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    cases k with
    | zero =>
      cases hat; exact ⟨t1, ht1, (join_ok h).1⟩
    | succ _ =>
      exact
        (casesTy_at ht2 hat).imp fun _ ⟨ht, hs⟩ => ⟨ht, fun ty hty => (join_ok h).2 ty (hs ty hty)⟩

public theorem borrowCases_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {ts : List Target},
      borrowCases c loans live arms = .ok ts →
        armAt arms k = some arm → ∃ t, borrowExp c loans live arm = .ok t ∧ ∀ x ∈ t, x ∈ ts
  | .nil, _, _, _, _, h => by cases h
  | .cons _ _, k, _, _, h, hat => by
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h; obtain ⟨_, ht2, h⟩ := bind_eq_ok h; cases pure_eq_ok h
    cases k with
    | zero =>
      cases hat; exact ⟨t1, ht1, fun x => List.mem_append_left _⟩
    | succ _ =>
      exact
        (borrowCases_at ht2 hat).imp fun _ ⟨ht, hs⟩ =>
          ⟨ht, fun x hx => List.mem_append_right _ (hs x hx)⟩

/-! ## `match` on numerals -/

/-- A `match` on numerals keeps the invariant when its arms and default, its `Branch`es, do. -/
public theorem switch_keeps (ctx : Ctx) (scrut : Atom) (cases : List Nat) (arms : ExpList) (dflt : Exp)
    (harms : KeepsArms ctx arms) (hkd : Keeps ctx dflt) :
    Keeps ctx (.switch scrut cases arms dflt) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨_, _, ht'⟩ := bind_eq_ok ht
  split at ht'; rotate_left; exact absurd ht' throw_ne_ok
  split at ht'; rotate_left; exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨armsT, harmsT, ht'⟩ := bind_eq_ok ht'
  obtain ⟨dT, hd, hj⟩ := bind_eq_ok ht'; have hj := join_ok hj
  obtain ⟨xa, xd, hxa, hxd, rfl⟩ := bind_append_ok hb
  have kd := Branch.keeps (e := .switch scrut cases arms dflt)
    ⟨⟨dT, hd, fun ty h => by rw [ht, hj.2 ty h]⟩, ⟨xd, _, hxd, hb, fun _ => List.mem_append_right _⟩,
      fun x hx => by simp [usedLevels, hx]⟩
    hkd (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls) hgood
  have karm := fun k arm (hat : armAt arms k = some arm) =>
    let ⟨tk, htk, hs⟩ := casesTy_at harmsT hat; let ⟨xk, hxk, hsub⟩ := borrowCases_at hxa hat
    Branch.keeps (e := .switch scrut cases arms dflt)
      ⟨⟨tk, htk, fun ty h => by rw [ht, hj.1 ty (hs ty h)]⟩,
        ⟨xk, _, hxk, hb, fun x hx => List.mem_append_left _ (hsub x hx)⟩, fun x hx => by
        simp [usedLevels, mem_of_armAt (fs := usedCases g.ctx) (fun _ _ => rfl) hat x hx]⟩
      (keepsArms_at harms hat)
      (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, callees_at hat s hs]) hcalls) hgood
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv; rcases hcv with rfl | hcv; exact good_iff.mpr hgood
    split at hcv <;> (try split at hcv) <;> (try rw [cvisitArm_eq] at hcv; split at hcv)
    all_goals first | exact (karm _ _ ‹_›).1 cv hcv | exact kd.1 cv hcv | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      try simp only [evalArm_eq, Option.bind_eq_some_iff] at hout
    · exact (karm _ _ hout.choose_spec.1).2 out hout.choose_spec.2
    · exact kd.2 out hout
    · cases hout

/-! ## Loops -/

public theorem State.eq_push_pop {st : State} {v : Val} {rest : List Val} (h : st.cells = v :: rest) :
    st = st.pop.push v := by
  cases st; simp_all [State.pop, State.push]

/-- The invariant of a ghost with one more variable, its last, gives the invariant without it
on the state with the youngest cell popped. -/
public theorem Ghost.Inv.pop {g : Ghost} {ty : Ty} {binder : Check.Binder} {live : List Nat} {st : State}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length) (h : (g.pushVar ty binder).Inv live st) :
    g.Inv live st.pop := by
  obtain ⟨_ | ⟨v, cells⟩, world, steps⟩ := st
  · have := h.len; simp [Ghost.pushVar, Check.Ctx.push] at this
  · exact
      Ghost.inv_pop (extra := []) (st := ⟨cells, world, steps⟩) (v := v) (by simp) hscope
        (Ghost.Inv.congr h rfl (by simp [Ghost.pushVar]) rfl)

/-- A loop's iterations keep the invariant when each iteration from a good state does. -/
private theorem loop_iterate_keeps {ctx : Ctx} {g bg : Ghost} {e body : Exp} {ty : Scalar}
    {live : List Nat} {run : Nat → State → Option Outcome}
    (hlive : ∀ x ∈ g.liveAfter, x ∈ live)
    (hstart : ∀ (s : State) (i : Nat), g.Inv live s → CVisit.good ⟨⟨body, s.push (.scalar ty i)⟩, bg⟩ = true)
    (hdone : ∀ s : State, g.Inv live s → g.post e ⟨.normal .unit, s⟩ = true)
    (hnext : ∀ (s : State) (i : Nat) (out : Outcome), g.Inv live s → run i s = some out → g.Inv live out.state)
    (hkb : ∀ (s : State) (i : Nat), CVisit.good ⟨⟨body, s.push (.scalar ty i)⟩, bg⟩ = true →
      ∀ cv ∈ cvisits ctx bg body (s.push (.scalar ty i)), cv.good = true) :
    ∀ count i s, g.Inv live s →
      (∀ cv ∈ visitIterate (fun i s => cvisits ctx bg body (s.push (.scalar ty i))) run count i s,
          cv.good = true) ∧
        ∀ out, Exp.iterate run count i s = some out → g.post e out = true
  | 0, i, s, hs => ⟨by simp [visitIterate], fun _ h => by cases h; exact hdone s hs⟩
  | count + 1, i, s, hs => by
    refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
    · simp only [visitIterate, List.mem_append] at hcv
      rcases hcv with hcv | hcv
      · exact hkb s i (hstart s i hs) cv hcv
      · split at hcv <;> first
        | exact (loop_iterate_keeps hlive hstart hdone hnext hkb count _ _ (hnext s i _ hs ‹_›)).1 cv hcv
        | cases hcv
    · simp only [Exp.iterate] at hout; split at hout <;> (try cases hout) <;>
        first
        | exact (loop_iterate_keeps hlive hstart hdone hnext hkb count _ _ (hnext s i _ hs ‹_›)).2 out hout
        | exact hdone _ (hnext s i _ hs ‹_›)
        | (rw [post_exit (by simp)]
           exact Ghost.inv_iff.mpr ((hnext s i _ hs ‹_›).mono hlive))

/-- A loop keeps the invariant when its body does, by induction over the iterations: each pushes
the counter, which holds no reference, and pops it and the body's value afterwards. -/
public theorem loop_keeps (ctx : Ctx) (ty : Scalar) (lo hi : Atom) (limit : Nat) (body : Exp)
    (hkb : Keeps ctx body) : Keeps ctx (.loop ty lo hi limit body) := by
  intro g st hcalls hgood; have hgood := good_iff.mp hgood
  have hcb : CallsRefFree ctx body := fun s hs => hcalls s (by simp [Exp.callees, hs])
  obtain ⟨t, ht⟩ := hgood.typed; obtain ⟨targets, hb⟩ := hgood.borrowed
  have ht' := expectAtom_bind (expectAtom_bind ht)
  split at ht'; rotate_left; exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
  obtain rfl : t = some .unit := by
    split at ht' <;> (try split at ht') <;>
      first | exact pure_eq_ok ht' | exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨xb, hxb, hb'⟩ := bind_eq_ok (bind_unit_ok (bind_unit_ok hb)); cases pure_eq_ok hb'
  let e : Exp := .loop ty lo hi limit body; let live := g.liveAfter ++ usedLevels g.ctx e
  let bg : Ghost :=
    { g with ctx := { g.ctx.push (.scalar ty) .counter with inLoop := true }, liveAfter := live }
  have hstart : ∀ s i, g.Inv live s → CVisit.good ⟨⟨body, s.push (.scalar ty i)⟩, bg⟩ = true :=
    fun s i hs =>
    good_iff.mpr
      ⟨Ghost.Inv.congr
          (hs.pushRefFree rfl rfl .counter _ fun x hx _ => by
            rw [usedLevels_congr body (c := bg.ctx) (c' := g.ctx.push (.scalar ty) .counter) rfl] at hx
            simp only [live, e, bg, usedLevels, List.mem_append] at hx ⊢
            rcases hx with hx | hx <;> simp [hx])
          rfl rfl rfl,
        ⟨tb, htb⟩,
        ⟨xb, by
          show borrowExp (g.borrowCtx.push (.scalar ty) .counter) g.loans live body = _
          simpa only [live, ← Ghost.usedLevels_borrowCtx] using hxb⟩⟩
  let run := fun i (s : State) => (body.eval ctx (s.push (.scalar ty i))).map Outcome.pop
  have hnext : ∀ s i out, g.Inv live s → run i s = some out → g.Inv live out.state :=
    fun s i out hs hev => by
    obtain ⟨⟨sig, st'⟩, hbody, rfl⟩ := Option.map_eq_some_iff.mp hev
    have hp := (hkb bg _ hcb (hstart s i hs)).2 _ hbody
    refine Ghost.Inv.pop (ty := .scalar ty) (binder := .counter) (fun l hl => (hs.scope l hl).1)
      (Ghost.Inv.congr (g := bg) ?_ rfl rfl rfl)
    cases sig with
    | normal _ =>
      obtain ⟨_, _, _, _, hinv⟩ := post_normal.mp hp
      exact (hinv.popValue (g := bg) (fun l hl => Nat.lt_succ_of_lt (hs.scope l hl).1)).mono
        (live' := live) fun _ => List.mem_append_left _
    | _ => rw [post_exit (by simp)] at hp; exact Ghost.inv_iff.mp hp
  have hiter := loop_iterate_keeps (fun _ => List.mem_append_left _) hstart
    (fun s hs => hs.postRefFree ht hb rfl rfl fun _ => List.mem_append_left _)
    hnext (fun s i hg => (hkb bg _ hcb hg).1)
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv; rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> (try split at hcv) <;>
        first | exact (hiter _ _ _ hgood.inv.tick).1 cv hcv | cases hcv
  · simp only [Exp.eval] at hout; split at hout <;> (try split at hout) <;>
      first | exact (hiter _ _ _ hgood.inv.tick).2 out hout | cases hout

end Millipede.Borrow.NoAlias
