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

/-- Proof-only evidence that loans covering variable `h`'s reference `x` in `g'` also cover it
in `g`. -/
private structure CoverPreserves (g g' : Ghost) (h : Nat) (x : Held) : Prop where
  /-- both checker states share the same target cell base -/
  base : g'.base = g.base
  /-- every loan of `h` in `g'` belongs to `g` -/
  loans : ∀ l ∈ g'.loans, l.holder = h → l ∈ g.loans
  /-- exclusiveness of reference `x` at `h` matches -/
  excl : g'.exclusiveAt h x = g.exclusiveAt h x

/-- A reference covered in one state of the checker is covered in another that has the same
loans of its holder and the same exclusiveness for it. -/
private theorem Ghost.covered_restrict {g g' : Ghost} {h : Nat} {x : Held}
    (hc : g'.covered h x = true) (pres : CoverPreserves g g' h x) : g.covered h x = true := by
  rw [Ghost.covered_iff] at hc ⊢
  refine hc.imp (fun hlt => by rwa [← pres.base]) fun ⟨l, hl, cover⟩ => ?_
  exact
    ⟨l, pres.loans l hl cover.holder,
      ⟨cover.holder, by
        rw [← pres.base]
        exact cover.root, cover.steps, by
        rw [← pres.excl]
        exact cover.exclusive⟩⟩

/-- Data describing a pushed variable frame being popped from the store and checker state. This
is data. -/
public structure PoppedFrame where
  /-- the type of the popped variable -/
  ty : Ty
  /-- the binder kind of the popped variable -/
  binder : Check.Binder
  /-- loans attached to the popped variable -/
  extra : List Loan
  /-- the value stored in the popped cell -/
  val : Val

/-- Proof-only evidence that a popped frame's extra loans belong to the popped level and all old
loans belong to older levels. -/
public structure PopFrameOk (g : Ghost) (frame : PoppedFrame) : Prop where
  /-- every extra loan has the popped variable as its holder -/
  extraHolders : ∀ l ∈ frame.extra, l.holder = g.ctx.vars.length
  /-- every older loan has an older variable as its holder -/
  oldScope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length

/-- Proof-only evidence that two older references are compatible in the pushed frame before a
pop. -/
private structure PopPairOk (g : Ghost) (frame : PoppedFrame) (live : List Nat) (a b : Nat × Held) :
    Prop where
  /-- the two references are compatible before popping the frame -/
  pairOk :
    ({ g.pushVar frame.ty frame.binder with loans := frame.extra ++ g.loans } : Ghost).pairOk live a
        b =
      true
  /-- the first reference belongs to an older variable -/
  inScopeA : a.1 < g.ctx.vars.length
  /-- the second reference belongs to an older variable -/
  inScopeB : b.1 < g.ctx.vars.length

/-- Popping a variable frame preserves `Ghost.pairOk` for any two older held references. -/
private theorem Ghost.pairOk_pop {g : Ghost} {frame : PoppedFrame} {live : List Nat}
    {a b : Nat × Held} (ok : PopFrameOk g frame) (pp : PopPairOk g frame live a b) :
    g.pairOk live a b = true := by
  rcases a with ⟨h1, x1⟩
  rcases b with ⟨h2, x2⟩
  have hloan : ∀ l ∈ frame.extra ++ g.loans, l.holder < g.ctx.vars.length → l ∈ g.loans :=
    fun l hl hh =>
    (List.mem_append.mp hl).resolve_left fun he => by
      have hhd := ok.extraHolders l he
      omega
  have hexA :
    ({ g.pushVar frame.ty frame.binder with loans := frame.extra ++ g.loans } : Ghost).exclusiveAt
        h1 x1 =
      g.exclusiveAt h1 x1 :=
    Ghost.exclusiveAt_pushVar g ⟨frame.ty, frame.binder⟩ pp.inScopeA x1
  have hexB :
    ({ g.pushVar frame.ty frame.binder with loans := frame.extra ++ g.loans } : Ghost).exclusiveAt
        h2 x2 =
      g.exclusiveAt h2 x2 :=
    Ghost.exclusiveAt_pushVar g ⟨frame.ty, frame.binder⟩ pp.inScopeB x2
  have hp := pp.pairOk
  simp only [Ghost.pairOk, Ghost.linked_iff, Bool.or_eq_true, hexA, hexB] at hp ⊢
  rcases hp with (h0 | ⟨l, hl, link⟩) | ⟨l, hl, link⟩
  · exact .inl (.inl h0)
  · refine
      .inl
        (.inr
          ⟨l,
            hloan l hl
              (by
                rw [link.holder]
                exact pp.inScopeA),
            ?_⟩)
    exact
      ⟨link.holder, link.targetRoot, link.reaches, by simpa [hexA] using link.holderExcl, by
        simpa [hexB] using link.targetExcl⟩
  · refine
      .inr
        ⟨l,
          hloan l hl
            (by
              rw [link.holder]
              exact pp.inScopeB),
          ?_⟩
    exact
      ⟨link.holder, link.targetRoot, link.reaches, by simpa [hexB] using link.holderExcl, by
        simpa [hexA] using link.targetExcl⟩

/-- The invariant after a variable is pushed, with loans added for it, gives the invariant before
the push when the old loans' holders are old variables: no other cell points at the youngest. -/
public theorem Ghost.inv_pop {g : Ghost} {frame : PoppedFrame} {live : List Nat} {st : State}
    (ok : PopFrameOk g frame)
    (h :
      ({ g.pushVar frame.ty frame.binder with loans := frame.extra ++ g.loans } : Ghost).Inv live
        (st.push frame.val)) :
    g.Inv live st := by
  have hlen : st.cells.length = g.base + g.ctx.vars.length := by
    have hl := h.len
    simp [State.push, Ghost.pushVar, Check.Ctx.push] at hl
    omega
  have hold : ∀ lvl ≠ st.cells.length, (st.push frame.val).cellAt lvl = st.cellAt lvl :=
    fun lvl hl => by simp [cellAt_push, hl]
  have hheld :
    ∀ a ∈ g.heldAt st, a ∈ (g.pushVar frame.ty frame.binder).heldAt (st.push frame.val) := by
    intro a ha
    rw [Ghost.heldAt_push frame.ty frame.binder hlen]
    exact List.mem_append_left _ ha
  have hloan : ∀ l ∈ frame.extra ++ g.loans, l.holder < g.ctx.vars.length → l ∈ g.loans :=
    fun l hl hh =>
    (List.mem_append.mp hl).resolve_left fun he => by
      have hhd := ok.extraHolders l he
      omega
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdown := h.down
    simp only [pointsDown, List.all_eq_true, List.mem_range] at hdown ⊢
    intro lvl hl
    rw [← hold lvl (by omega)]
    exact
      hdown lvl
        (by
          simp [State.push]
          omega)
  · intro lvl hl
    rw [← hold lvl (by omega)]
    exact h.targets lvl hl
  · intro w hw
    obtain ⟨ha, hp⟩ := h.cells w (by simp [State.push, hw])
    refine ⟨ha, fun x hx => ?_⟩
    by_cases hr : x.span.path.root = st.cells.length
    · simp [State.cellAt, hr]
    · rw [← hold _ hr]
      exact hp x hx
  · intro h' t w ht hw
    have hlt := Ghost.varTy_lt ht
    have hcell : (st.push frame.val).cellAt (g.base + h') = some w := by
      rw [hold _ (by omega)]
      exact hw
    exact h.shapes h' t w ((Ghost.varTy_pushVar g frame.ty frame.binder hlt).trans ht) hcell
  · intro l hl
    exact ⟨ok.oldScope l hl, (h.scope l (by simp [hl])).2⟩
  · intro a ha
    refine
      Ghost.covered_restrict (h.covered a (hheld a ha))
        ⟨rfl, fun l hl hh =>
          hloan l hl
            (by
              rw [hh]
              exact mem_heldAt_lt ha),
          Ghost.exclusiveAt_pushVar g ⟨frame.ty, frame.binder⟩ (mem_heldAt_lt ha) a.2⟩
  · intro a ha b hb
    exact
      Ghost.pairOk_pop ok
        ⟨h.pairs a (hheld a ha) b (hheld b hb), mem_heldAt_lt ha, mem_heldAt_lt hb⟩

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
    constructor
    · intro hinv
      exact ⟨ty, targets, ⟨ht, hb, hinv⟩⟩
    · rintro ⟨ty', targets', post⟩
      have hty := ht.symm.trans post.typed
      have hbr := hb.symm.trans post.borrowed
      cases hty
      cases hbr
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

/-- A reference-free normal result of a term with its type and value. This is data. -/
public structure RefFreeResult where
  /-- the evaluated term -/
  exp : Exp
  /-- the inferred result type -/
  ty : Ty
  /-- the produced value -/
  val : Val

/-- Proof-only evidence that `res` is a reference-free result of `res.exp` valid under `(g, live)`. -/
public structure RefFreeResultOk (g : Ghost) (live : List Nat) (res : RefFreeResult) : Prop where
  /-- the term has type `some res.ty` -/
  typed : Check.typeOf g.ctx res.exp = .ok (some res.ty)
  /-- the borrow checker produces no targets for the term -/
  borrowed : borrowExp g.borrowCtx g.loans g.liveAfter res.exp = .ok []
  /-- the produced value holds no reference -/
  valRefFree : refFree res.val = true
  /-- the inferred type holds no reference -/
  tyRefFree : Lower.Ty.holdsRef res.ty = false
  /-- every variable live after the term is live in `live` -/
  liveSub : ∀ x ∈ g.liveAfter, x ∈ live

/-- A reference-free value of a reference-free type satisfies `Ghost.post` from any valid
invariant state covering `g.liveAfter`. -/
public theorem Ghost.Inv.postRefFree {g : Ghost} {live : List Nat} {st : State}
    {res : RefFreeResult} (h : g.Inv live st) (ok : RefFreeResultOk g live res) :
    g.post res.exp ⟨.normal res.val, st⟩ = true := by
  refine post_normal.mpr ⟨res.ty, [], ok.typed, ok.borrowed, ?_⟩
  have hpush :=
    h.pushRefFree (p := ⟨res.ty, .local, res.val⟩) (live' := g.liveAfter ++ [g.ctx.vars.length])
      { valRefFree := ok.valRefFree
        tyRefFree := ok.tyRefFree
        liveSub := fun x hx hlt =>
          ok.liveSub x
            ((List.mem_append.mp hx).resolve_right
              (by
                simp only [List.mem_singleton]
                omega)) }
  exact Ghost.Inv.congr hpush ⟨rfl, by simp [Ghost.value, Ghost.pushed, Ghost.pushVar], rfl⟩

/-- Popping the temporary value binding from `Ghost.value` restores the outer invariant. -/
public theorem Ghost.Inv.popValue {g : Ghost} {p : Pushed} {live : List Nat} {st : State}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.value p.ty p.targets).Inv live (st.push p.v)) : g.Inv live st :=
  Ghost.inv_pop (frame := ⟨p.ty, .local, p.targets.map (⟨g.ctx.vars.length, ·⟩), p.v⟩)
    ⟨by simp, hscope⟩ h

/-- Changing `liveAfter` on a ghost leaves `Ghost.Inv` unchanged for a fixed `live` set. -/
public theorem Ghost.Inv.withLive {g : Ghost} {live : List Nat} {st : State} (l : List Nat)
    (h : g.Inv live st) : ({ g with liveAfter := l } : Ghost).Inv live st :=
  Ghost.Inv.congr h ⟨rfl, rfl, rfl⟩

/-- Restoring the original `liveAfter` leaves `Ghost.Inv` unchanged for a fixed `live` set. -/
public theorem Ghost.Inv.ofWithLive {g : Ghost} {live : List Nat} {st : State} {l : List Nat}
    (h : ({ g with liveAfter := l } : Ghost).Inv live st) : g.Inv live st :=
  Ghost.Inv.congr h ⟨rfl, rfl, rfl⟩

/-- `Ghost.Inv` is antitonic in the set of live variables. -/
public theorem Ghost.Inv.mono {g : Ghost} {live live' : List Nat} {st : State} (h : g.Inv live st)
    (hsub : ∀ x ∈ live', x ∈ live) : g.Inv live' st :=
  Ghost.inv_iff.mp (Ghost.inv_mono hsub (Ghost.inv_iff.mpr h))

/-- Incrementing the step counter preserves `Ghost.Inv`. -/
public theorem Ghost.Inv.tick {g : Ghost} {live : List Nat} {st : State} (h : g.Inv live st) :
    g.Inv live st.tick :=
  Ghost.inv_iff.mp (Ghost.inv_iff.mpr h : g.inv live st = true)

/-- `CallsRefFree` transfers to any subterm whose callees are a subset of the outer term's. -/
private theorem callsRefFree_of_sub {ctx : Ctx} {e e' : Exp}
    (hsub : ∀ s ∈ e'.callees, s ∈ e.callees) (h : CallsRefFree ctx e) : CallsRefFree ctx e' :=
  fun s hs => h s (hsub s hs)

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

/-- Context for running the second term of a sequence after the first finishes normally. This is
data. -/
private structure SeqSecondCtx where
  /-- evaluation context -/
  ctx : Ctx
  /-- checker state at the sequence -/
  ghost : Ghost
  /-- first term of the sequence -/
  first : Exp
  /-- second term of the sequence -/
  second : Exp
  /-- inferred result type of the sequence -/
  resTy : Option Ty
  /-- borrow targets of the sequence -/
  targets : List Target

/-- Proof-only evidence that the second term of a sequence keeps the invariant and matches the
sequence's checks. -/
private structure SeqSecondSetup (s : SeqSecondCtx) : Prop where
  /-- existing loans belong to in-scope variables -/
  scope : ∀ l ∈ s.ghost.loans, l.holder < s.ghost.ctx.vars.length
  /-- the sequence has type `s.resTy` -/
  typed : Check.typeOf s.ghost.ctx (.seq s.first s.second) = .ok s.resTy
  /-- any normal type of the first term makes the sequence match the second term's type -/
  seqTy :
    ∀ ta,
      Check.typeOf s.ghost.ctx s.first = .ok (some ta) →
        Check.typeOf s.ghost.ctx (.seq s.first s.second) = Check.typeOf s.ghost.ctx s.second
  /-- the sequence borrow-checks to `s.targets` -/
  borrowed :
    borrowExp s.ghost.borrowCtx s.ghost.loans s.ghost.liveAfter (.seq s.first s.second) =
      .ok s.targets
  /-- the sequence's borrow check equals the second term's borrow check -/
  seqBorrow :
    borrowExp s.ghost.borrowCtx s.ghost.loans s.ghost.liveAfter (.seq s.first s.second) =
      borrowExp s.ghost.borrowCtx s.ghost.loans s.ghost.liveAfter s.second
  /-- the second term keeps the invariant -/
  keepsSecond : Keeps s.ctx s.second
  /-- callees of the sequence return reference-free values -/
  calls : CallsRefFree s.ctx (.seq s.first s.second)

/-- Continuing a sequence into its second term after a normal outcome of the first term keeps the
invariant. -/
private theorem seq_second_keeps {s : SeqSecondCtx} (setup : SeqSecondSetup s) {v : Val}
    {st' : State}
    (hpost :
      ({ s.ghost with liveAfter := s.ghost.liveAfter ++ usedLevels s.ghost.ctx s.second } :
              Ghost).post
          s.first ⟨.normal v, st'⟩ =
        true) :
    (∀ cv ∈ cvisits s.ctx s.ghost s.second st', cv.good = true) ∧
      ∀ out,
        s.second.eval s.ctx st' = some out → s.ghost.post (.seq s.first s.second) out = true := by
  let ga : Ghost :=
    { s.ghost with liveAfter := s.ghost.liveAfter ++ usedLevels s.ghost.ctx s.second }
  obtain ⟨ty, tgs, postA⟩ := post_normal.mp hpost
  have hinvB : s.ghost.Inv (s.ghost.liveAfter ++ usedLevels s.ghost.ctx s.second) st' :=
    ((postA.inv.popValue (g := ga) (p := ⟨ty, .local, tgs, v⟩) setup.scope).mono fun _ =>
        List.mem_append_left _).ofWithLive
  have hkb' :=
    setup.keepsSecond s.ghost st'
      (callsRefFree_of_sub (fun sym hs => by simp [Exp.callees, hs]) setup.calls)
      (good_iff.mpr
        ⟨hinvB,
          ⟨s.resTy, by
            rw [← setup.seqTy ty postA.typed]
            exact setup.typed⟩,
          ⟨s.targets, by
            rw [← setup.seqBorrow]
            exact setup.borrowed⟩⟩)
  refine ⟨hkb'.1, fun out hout => ?_⟩
  rw [post_congr out (setup.seqTy ty postA.typed) setup.seqBorrow]
  exact hkb'.2 out hout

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
    hka ga st.tick (callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls)
      (good_iff.mpr
        ⟨(hgood.inv.tick.mono fun _ hx => by
                simp only [ga, usedLevels, List.mem_append] at hx ⊢
                rcases hx with (hx | hx) | hx <;> simp [hx]).withLive
            _,
          ⟨ta, hta⟩, by
          simpa [ga, borrowExp, ← Ghost.usedLevels_borrowCtx, Ghost.borrowCtx] using
            (bind_eq_ok hb).imp fun _ h => h.1⟩)
  have hsetup : SeqSecondSetup ⟨ctx, g, a, b, t, targets⟩ :=
    ⟨fun l hl => (hgood.inv.scope l hl).1, ht, hseqT, hb, hseqB, hkb, hcalls⟩
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons, List.mem_append] at hcv
    rcases hcv with (rfl | hcv) | hcv
    · exact good_iff.mpr hgood
    · exact hvisA cv hcv
    · split at hcv <;>
        first
        | exact (seq_second_keeps hsetup (hpostA _ ‹_›)).1 cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout
    · exact (seq_second_keeps hsetup (hpostA _ ‹_›)).2 out hout
    · rename_i _ _ hne hev
      cases hout
      exact
        Ghost.post_exit_mono
          (fun v h =>
            hne v
              (by
                subst h
                rfl))
          (hpostA _ hev)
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
  rcases hx with ⟨l, ⟨hlm, heq⟩, rfl⟩
  rw [← heq]
  exact hl l hlm

/-- Every target returned by `borrowTargets` is rooted at a variable in scope. -/
private theorem borrowTargets_le {c : Check.Ctx} {loans : List Loan}
    (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) {ex : Bool} {p : Place} :
    ∀ x ∈ borrowTargets c loans ex p, x.root ≤ c.vars.length - 1 := by
  have hroot := rootPath_le c p
  simp only [borrowTargets, List.mem_cons]
  intro x hx
  rcases hx with rfl | hx
  · exact hroot
  · exact Nat.le_trans (heldBy_le hl hx) hroot

/-- A bind followed by `pure b` succeeds only with `b`. -/
private theorem bind_pure_eq {α β : Type} {x : Except String α} {b c : β}
    (h : (x >>= fun _ => pure b) = .ok c) : c = b := by
  cases x with
  | error => cases h
  | ok => exact pure_eq_ok h

/-- Environment inputs for borrow-checking a place or expression. This is data. -/
private structure BorrowEnv where
  /-- the type-checking context -/
  ctx : Check.Ctx
  /-- active loans in scope -/
  loans : List Loan
  /-- variable levels live after the expression -/
  live : List Nat

/-- Every target returned by `readChecked` is rooted at a variable in scope. -/
private theorem readChecked_le {env : BorrowEnv} {p : Place} {t : List Target}
    (hl : ∀ l ∈ env.loans, l.target.root ≤ l.holder)
    (h : readChecked env.ctx env.loans env.live p = .ok t) :
    ∀ x ∈ t, x.root ≤ env.ctx.vars.length - 1 := by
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
    · split at hx <;> simp_all [rootPath_le env.ctx p]
    · exact Nat.le_trans (heldBy_le hl hx) (rootPath_le env.ctx p)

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

/-- Extending the loan list with loans for a new variable at level `n` rooted at most at `n - 1`
preserves the root-at-most-holder property. -/
private theorem loans_push_le {n : Nat} {tb : List Target} {loans : List Loan}
    (hbl : ∀ x ∈ tb, x.root ≤ n - 1) (hl : ∀ l ∈ loans, l.target.root ≤ l.holder) :
    ∀ l ∈ tb.map (⟨n, ·⟩) ++ loans, l.target.root ≤ l.holder := by
  intro l hl'
  rcases List.mem_append.mp hl' with hm | hlm
  · obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hm
    exact Nat.le_trans (hbl _ hx) (Nat.sub_le _ 1)
  · exact hl _ hlm

mutual
/-- Every place the borrow checker says a value points at is rooted at a variable in scope, when
  every loan is rooted at a variable no younger than its holder. -/
public theorem borrowExp_le :
    ∀ (e : Exp) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowExp c loans live e = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .letIn ty bound body, c, loans, live, t, hl, h => by
    obtain ⟨tb, hb, h⟩ := bind_eq_ok h
    obtain ⟨tv, hv, h⟩ := bind_eq_ok h
    have hbl := borrowExp_le bound hl hb
    simpa [Check.Ctx.push] using
      escape_le h
        (by
          simpa [Check.Ctx.push] using
            borrowExp_le body (c := c.push ty .local) (loans_push_le hbl hl) hv)
  | .seq _ b, _, _, _, _, hl, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact borrowExp_le b hl h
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
  | .atom (.var _), c, loans, _, _, hl, h | .read _, c, loans, _, _, hl, h =>
    readChecked_le (env := ⟨c, loans, _⟩) hl h
  | .atom (.lit ..), _, _, _, _, _, h | .atom .unit, _, _, _, _, _, h | .brk, _, _, _, _, _, h |
    .cont, _, _, _, _, _, h => by
    cases h
    simp
  | .un .., _, _, _, _, _, h | .ctor .., _, _, _, _, _, h | .ret _, _, _, _, _, _, h | .len _, _, _,
    _, _, _, h | .mk .., _, _, _, _, _, h => by
    cases bind_pure_eq h
    simp
  | .bin .., _, _, _, _, _, h | .checked .., _, _, _, _, _, h | .call .., _, _, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases bind_pure_eq h
    simp
  | .assign .., _, _, _, _, _, h | .loop .., _, _, _, _, _, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases bind_pure_eq h
    simp
  | .borrow .., _, _, _, _, hl, h => by
    cases bind_pure_eq h
    exact borrowTargets_le hl
  | .slice .., _, _, _, _, hl, h => by
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases bind_pure_eq h
    exact borrowTargets_le hl
  | .borrow2 .., _, _, _, _, hl, h => by
    simp only [borrowExp, bind, Except.bind, pure, Except.pure] at h
    repeat' (split at h <;> try cases h)
    exact List.forall_mem_append.mpr ⟨borrowTargets_le hl, borrowTargets_le hl⟩
/-- Every target produced by `borrowArms` is rooted at a variable in scope. -/
private theorem borrowArms_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {tys : TyList}
      {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowArms c loans live tys arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, _, h => by
    simp [borrowArms] at h
    subst h
    simp
  | .cons .., _, _, _, .nil, _, _, h => by simp [borrowArms] at h
  | .cons arm rest, c, loans, live, .cons ty tys, _, hl, h => by
    obtain ⟨ta, ha, h⟩ := bind_eq_ok h
    obtain ⟨te, he, h⟩ := bind_eq_ok h
    obtain ⟨tr, hr, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    refine List.forall_mem_append.mpr ⟨escape_le he ?_, borrowArms_le rest hl hr⟩
    simpa [Check.Ctx.push] using borrowExp_le arm (c := c.push ty .payload) hl ha
/-- Every target produced by `borrowCases` is rooted at a variable in scope. -/
private theorem borrowCases_le :
    ∀ (arms : ExpList) {c : Check.Ctx} {loans : List Loan} {live : List Nat} {t : List Target},
      (∀ l ∈ loans, l.target.root ≤ l.holder) →
        borrowCases c loans live arms = .ok t → ∀ x ∈ t, x.root ≤ c.vars.length - 1
  | .nil, _, _, _, _, _, h => by
    cases h
    simp
  | .cons .., _, _, _, _, hl, h => by
    obtain ⟨_, ha, h⟩ := bind_eq_ok h
    obtain ⟨_, hb, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    exact List.forall_mem_append.mpr ⟨borrowExp_le _ hl ha, borrowCases_le _ hl hb⟩
end

/-! ## Branches -/

/-- Proof-only evidence that a branch's borrow targets are included in the enclosing term's
targets. -/
public structure BranchTargets (g : Ghost) (e branch : Exp) (t t' : List Target) : Prop where
  /-- the borrow checker accepts the branch with targets `t` -/
  branchOk : borrowExp g.borrowCtx g.loans g.liveAfter branch = .ok t
  /-- the borrow checker accepts the enclosing term with targets `t'` -/
  expOk : borrowExp g.borrowCtx g.loans g.liveAfter e = .ok t'
  /-- every target of the branch belongs to the enclosing term's targets -/
  sub : ∀ x ∈ t, x ∈ t'

/-- What a branch of a term shares with the term, as the checks see them. This is proof-only
evidence. -/
public structure Branch (g : Ghost) (e branch : Exp) : Prop where
  /-- the types accept the branch, and a type it gives is the term's -/
  typed :
    ∃ t,
      Check.typeOf g.ctx branch = .ok t ∧ ∀ ty, t = some ty → Check.typeOf g.ctx e = .ok (some ty)
  /-- the borrow checker accepts the branch and the term, and the places the branch's value
  points at are among the term's -/
  borrowed : ∃ t t', BranchTargets g e branch t t'
  /-- the branch uses only variables that the term uses -/
  used : ∀ x ∈ usedLevels g.ctx branch, x ∈ usedLevels g.ctx e

/-- Proof-only evidence bundling a branch relation, its `Keeps` proof, callee freedom, and a good
entry visit of the enclosing term. -/
public structure BranchRun (ctx : Ctx) (g : Ghost) (e branch : Exp) (st : State) : Prop where
  /-- the branch matches the enclosing term's type, borrow targets, and used variables -/
  spec : Branch g e branch
  /-- the branch keeps the invariant -/
  keeps : Keeps ctx branch
  /-- every callee of the branch returns reference-free values -/
  calls : CallsRefFree ctx branch
  /-- the enclosing term starts at a good visit -/
  good : Good g e st

/-- A branch that keeps the invariant, run from a good visit of the term, has good visits and an
outcome that keeps it after the term, whose places are rooted in scope by `borrowExp_le`. -/
public theorem Branch.keeps {ctx : Ctx} {g : Ghost} {e branch : Exp} {st : State}
    (run : BranchRun ctx g e branch st) :
    (∀ cv ∈ cvisits ctx g branch st.tick, cv.good = true) ∧
      ∀ out, branch.eval ctx st.tick = some out → g.post e out = true := by
  obtain ⟨tB, htB, hsame⟩ := run.spec.typed
  obtain ⟨xB, t', hbr⟩ := run.spec.borrowed
  obtain ⟨hvis, hpost⟩ :=
    run.keeps g st.tick run.calls
      (good_iff.mpr
        ⟨run.good.inv.tick.mono fun x hx => by
            simp only [List.mem_append] at hx ⊢
            exact hx.imp_right (run.spec.used x),
          ⟨tB, htB⟩, ⟨xB, hbr.branchOk⟩⟩)
  refine ⟨hvis, fun ⟨sig, st'⟩ hout => ?_⟩
  have h := hpost _ hout
  cases sig with
  | normal v =>
    obtain ⟨ty, targets, post⟩ := post_normal.mp h
    cases post.typed.symm.trans htB
    cases post.borrowed.symm.trans hbr.branchOk
    have hold := run.good.inv.scope
    have hroots := borrowExp_le e (fun l hl => (hold l hl).2) hbr.expOk
    have hloans : ∀ l ∈ (g.value ty xB).loans, l ∈ (g.value ty t').loans := fun l hl => by
      simp only [Ghost.value, Ghost.pushed, List.mem_append, List.mem_map] at hl ⊢
      exact hl.imp_left fun ⟨x, hx, heq⟩ => ⟨x, hbr.sub x hx, heq⟩
    refine
      post_normal.mpr
        ⟨ty, t', hsame ty rfl, hbr.expOk, post.inv.len, post.inv.down, post.inv.targets,
          post.inv.cells, post.inv.shapes, ?_, fun a ha =>
          Ghost.covered_restrict (post.inv.covered a ha) ⟨rfl, fun l hl _ => hloans l hl, rfl⟩,
          fun a ha b hb =>
          Ghost.pairOk_transfer (post.inv.pairs a ha b hb) ⟨hloans, rfl, rfl, (⟨·, ·⟩)⟩⟩
    intro l hl
    rcases List.mem_append.mp hl with hm | hl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.lt_succ_self _, Nat.le_trans (hroots t ht) (Nat.sub_le _ 1)⟩
    · exact ⟨Nat.lt_succ_of_lt (hold l hl).1, (hold l hl).2⟩
  | brk
  | cont
  | ret _ =>
    rw [post_exit (by simp)] at h ⊢
    exact h

/-- Joining two branch types yields the non-diverging type of either branch. -/
public theorem join_ok {a b r : Option Ty} {what : String} (h : Check.join a b what = .ok r) :
    (∀ ty, a = some ty → r = some ty) ∧ (∀ ty, b = some ty → r = some ty) := by
  unfold Check.join at h
  split at h <;> (try split at h) <;> cases h <;> try simp
  obtain rfl := eq_of_beq ‹_›
  simp

-- readability-allow: binders (public API called by TypeSound.lean)
/-- An `expectAtom` bind succeeds only when its continuation succeeds. -/
public theorem expectAtom_bind {c : Check.Ctx} {a : Atom} {ty : Ty} {what : String} {α : Type}
    {k : Unit → Except String α} {r : α} (h : (Check.expectAtom c a ty what >>= k) = .ok r) :
    k () = .ok r :=
  bind_unit_ok h

/-! ## `if` -/

/-- An `if` keeps the invariant when its branches, each a `Branch` of it, do. -/
public theorem ite_keeps {ctx : Ctx} (cond : Atom) {a b : Exp} (hka : Keeps ctx a)
    (hkb : Keeps ctx b) : Keeps ctx (.ite cond a b) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨ta, hta, ht'⟩ := bind_eq_ok (expectAtom_bind ht)
  obtain ⟨tb, htb, hj⟩ := bind_eq_ok ht'
  have hj := join_ok hj
  obtain ⟨xa, xb, sp⟩ := bind_append_ok hb
  have ka :=
    Branch.keeps (e := .ite cond a b)
      { spec :=
          ⟨⟨ta, hta, fun ty h => by rw [ht, hj.1 ty h]⟩,
            ⟨xa, _,
              ⟨sp.left, hb, fun x hx => by
                rw [sp.eq]
                exact List.mem_append_left _ hx⟩⟩,
            fun x hx => by simp [usedLevels, hx]⟩
        keeps := hka
        calls := fun s hs => hcalls s (by simp [Exp.callees, hs])
        good := hgood }
  have kb :=
    Branch.keeps (e := .ite cond a b)
      { spec :=
          ⟨⟨tb, htb, fun ty h => by rw [ht, hj.2 ty h]⟩,
            ⟨xb, _,
              ⟨sp.right, hb, fun x hx => by
                rw [sp.eq]
                exact List.mem_append_right _ hx⟩⟩,
            fun x hx => by simp [usedLevels, hx]⟩
        keeps := hkb
        calls := fun s hs => hcalls s (by simp [Exp.callees, hs])
        good := hgood }
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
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
@[expose]
public def armAt : ExpList → Nat → Option Exp
  | .nil, _ => none
  | .cons arm _, 0 => some arm
  | .cons _ rest, k + 1 => armAt rest k

/-- Evaluating arm `k` matches looking up `armAt arms k` and evaluating it. -/
public theorem evalArm_eq (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      arms.evalArm ctx k st = (armAt arms k).bind fun arm => arm.eval ctx st
  | .nil, _, _ => rfl
  | .cons _ _, 0, _ => by simp [ExpList.evalArm, armAt]
  | .cons _ rest, k + 1, st => by simp [ExpList.evalArm, armAt, evalArm_eq ctx rest k st]

/-- Collecting checked visits of arm `k` matches looking up `armAt arms k`. -/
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

/-- An arm indexed from a `KeepsArms` list keeps the invariant. -/
public theorem keepsArms_at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      KeepsArms ctx arms → armAt arms k = some arm → Keeps ctx arm
  | .nil, _, _, _, h => by cases h
  | .cons _ _, 0, _, hk, h => by
    cases h
    exact hk.1
  | .cons _ _, _ + 1, _, hk, h => keepsArms_at hk.2 h

/-- What a function of the arms gives for one arm, when it gives the arms' values one after the
other, is among what it gives for the arms. -/
private theorem mem_of_armAt {α : Type} {f : Exp → List α} {fs : ExpList → List α}
    (hcons : ∀ arm rest, fs (.cons arm rest) = f arm ++ fs rest) :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp}, armAt arms k = some arm → ∀ x ∈ f arm, x ∈ fs arms
  | .nil, _, _, h => by cases h
  | .cons _ _, 0, _, h => fun x hx => by
    cases h
    simp [hcons, hx]
  | .cons _ rest, k + 1, _, h => fun x hx => by simp [hcons, mem_of_armAt hcons (k := k) h x hx]

/-- Every callee of an arm is a callee of the arm list. -/
public theorem callees_at {arms : ExpList} {k : Nat} {arm : Exp} (h : armAt arms k = some arm) :
    ∀ s ∈ arm.callees, s ∈ arms.callees :=
  mem_of_armAt (fs := ExpList.callees) (fun _ _ => rfl) h

/-- Every variable used in an enum arm appears in `usedArms`. -/
public theorem usedArms_at {c : Check.Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (h : armAt arms k = some arm) :
    ∀ x ∈ usedLevels (c.push .unit .payload) arm, x ∈ usedArms c arms :=
  mem_of_armAt (fs := usedArms c) (fun _ _ => rfl) h

/-- An arm indexed from a well-typed `switch` arm list is well-typed and matches the joined type. -/
public theorem casesTy_at {c : Check.Ctx} :
    ∀ {n : Nat} {arms : ExpList} {k : Nat} {arm : Exp} {r : Option Ty},
      Check.casesTy c n arms = .ok r →
        armAt arms k = some arm → ∃ t, Check.typeOf c arm = .ok t ∧ ∀ ty, t = some ty → r = some ty
  | _, .nil, _, _, _, _, h => by cases h
  | 0, .cons _ _, _, _, _, h, _ => by cases h
  | n + 1, .cons _ _, k, _, _, h, hat => by
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    cases k with
    | zero =>
      cases hat
      exact ⟨t1, ht1, (join_ok h).1⟩
    | succ _ =>
      exact
        (casesTy_at ht2 hat).imp fun _ ⟨ht, hs⟩ => ⟨ht, fun ty hty => (join_ok h).2 ty (hs ty hty)⟩

/-- An arm indexed from a borrow-checked `switch` arm list is borrow-checked with targets among
the list's targets. -/
public theorem borrowCases_at {c : Check.Ctx} {loans : List Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {ts : List Target},
      borrowCases c loans live arms = .ok ts →
        armAt arms k = some arm → ∃ t, borrowExp c loans live arm = .ok t ∧ ∀ x ∈ t, x ∈ ts
  | .nil, _, _, _, _, h => by cases h
  | .cons _ _, k, _, _, h, hat => by
    obtain ⟨t1, ht1, h⟩ := bind_eq_ok h
    obtain ⟨_, ht2, h⟩ := bind_eq_ok h
    cases pure_eq_ok h
    cases k with
    | zero =>
      cases hat
      exact ⟨t1, ht1, fun x => List.mem_append_left _⟩
    | succ _ =>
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

/-- Proof-only evidence extracted from a well-typed numeric `switch` expression. -/
private structure SwitchTyOk (c : Check.Ctx) (hdr : SwitchHeader) (arms : ExpList) (dflt : Exp)
    (t armsT dT : Option Ty) : Prop where
  /-- the switch arms type-check to `armsT` -/
  armsOk : Check.casesTy c hdr.cases.length arms = .ok armsT
  /-- the default branch type-checks to `dT` -/
  dfltOk : Check.typeOf c dflt = .ok dT
  /-- any normal type of the arms equals `t` -/
  joinArms : ∀ ty, armsT = some ty → t = some ty
  /-- any normal type of the default branch equals `t` -/
  joinDflt : ∀ ty, dT = some ty → t = some ty

/-- A well-typed numeric `switch` yields checked arm and default types that both join to `t`. -/
private theorem typeOf_switch_ok {c : Check.Ctx} {hdr : SwitchHeader} {arms : ExpList} {dflt : Exp}
    {t : Option Ty} (ht : Check.typeOf c (.switch hdr.scrut hdr.cases arms dflt) = .ok t) :
    ∃ armsT dT, SwitchTyOk c hdr arms dflt t armsT dT := by
  obtain ⟨_, _, ht'⟩ := bind_eq_ok ht
  split at ht'
  rotate_left
  exact absurd ht' throw_ne_ok
  split at ht'
  rotate_left
  exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨armsT, harmsT, ht'⟩ := bind_eq_ok ht'
  obtain ⟨dT, hd, hj⟩ := bind_eq_ok ht'
  have hj := join_ok hj
  exact ⟨armsT, dT, ⟨harmsT, hd, hj.1, hj.2⟩⟩

/-- A `match` on numerals keeps the invariant when its arms and default, its `Branch`es, do. -/
public theorem switch_keeps {ctx : Ctx} (hdr : SwitchHeader) {arms : ExpList} {dflt : Exp}
    (harms : KeepsArms ctx arms) (hkd : Keeps ctx dflt) :
    Keeps ctx (.switch hdr.scrut hdr.cases arms dflt) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨armsT, dT, sty⟩ := typeOf_switch_ok ht
  obtain ⟨xa, xd, sp⟩ := bind_append_ok hb
  have kd :=
    Branch.keeps (e := .switch hdr.scrut hdr.cases arms dflt)
      { spec :=
          ⟨⟨dT, sty.dfltOk, fun ty h => by rw [ht, sty.joinDflt ty h]⟩,
            ⟨xd, _,
              ⟨sp.right, hb, fun x hx => by
                rw [sp.eq]
                exact List.mem_append_right _ hx⟩⟩,
            fun x hx => by simp [usedLevels, hx]⟩
        keeps := hkd
        calls := callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls
        good := hgood }
  have karm := fun k arm (hat : armAt arms k = some arm) =>
    let ⟨tk, htk, hs⟩ := casesTy_at sty.armsOk hat
    let ⟨xk, hxk, hsub⟩ := borrowCases_at sp.left hat
    Branch.keeps (e := .switch hdr.scrut hdr.cases arms dflt)
      { spec :=
          ⟨⟨tk, htk, fun ty h => by rw [ht, sty.joinArms ty (hs ty h)]⟩,
            ⟨xk, _,
              ⟨hxk, hb, fun x hx => by
                rw [sp.eq]
                exact List.mem_append_left _ (hsub x hx)⟩⟩,
            fun x hx => by
            simp [usedLevels, mem_of_armAt (fs := usedCases g.ctx) (fun _ _ => rfl) hat x hx]⟩
        keeps := keepsArms_at harms hat
        calls := callsRefFree_of_sub (fun s hs => by simp [Exp.callees, callees_at hat s hs]) hcalls
        good := hgood }
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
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
      try simp only [evalArm_eq, Option.bind_eq_some_iff] at hout
    · exact (karm _ _ hout.choose_spec.1).2 out hout.choose_spec.2
    · exact kd.2 out hout
    · cases hout

/-! ## Loops -/

/-- A non-empty store equals pushing its head onto its popped tail. -/
public theorem State.eq_push_pop {st : State} {v : Val} {rest : List Val}
    (h : st.cells = v :: rest) : st = st.pop.push v := by
  cases st
  simp_all [State.pop, State.push]

/-- The invariant of a ghost with one more variable, its last, gives the invariant without it
on the state with the youngest cell popped. -/
public theorem Ghost.Inv.pop {g : Ghost} {var : BoundVar} {live : List Nat} {st : State}
    (hscope : ∀ l ∈ g.loans, l.holder < g.ctx.vars.length)
    (h : (g.pushVar var.ty var.binder).Inv live st) : g.Inv live st.pop := by
  obtain ⟨_ | ⟨v, cells⟩, world, steps⟩ := st
  · have hl := h.len
    simp [Ghost.pushVar, Check.Ctx.push] at hl
  · exact
      Ghost.inv_pop (frame := ⟨var.ty, var.binder, [], v⟩) (st := ⟨cells, world, steps⟩)
        ⟨by simp, hscope⟩ (Ghost.Inv.congr h ⟨rfl, by simp [Ghost.pushVar], rfl⟩)

/-- Static inputs describing one loop's iteration induction. This is data. -/
private structure LoopStepSpec where
  /-- evaluation context -/
  ctx : Ctx
  /-- checker state outside the loop -/
  ghost : Ghost
  /-- checker state inside the loop body -/
  bodyGhost : Ghost
  /-- the enclosing loop expression -/
  exp : Exp
  /-- the loop body expression -/
  body : Exp
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- live variables preserved across iterations -/
  live : List Nat
  /-- single-iteration runner -/
  run : Nat → State → Option Outcome

/-- Proof-only evidence that each loop iteration preserves the invariant and produces good visits. -/
private structure LoopStepOk (spec : LoopStepSpec) : Prop where
  /-- variables live after the loop are in `spec.live` -/
  liveSub : ∀ x ∈ spec.ghost.liveAfter, x ∈ spec.live
  /-- pushing the loop counter from a valid state yields a good body visit -/
  start :
    ∀ (s : State) (i : Nat),
      spec.ghost.Inv spec.live s →
        CVisit.good ⟨⟨spec.body, s.push (.scalar spec.ty i)⟩, spec.bodyGhost⟩ = true
  /-- finishing normally with `()` satisfies `Ghost.post` -/
  done :
    ∀ s : State, spec.ghost.Inv spec.live s → spec.ghost.post spec.exp ⟨.normal .unit, s⟩ = true
  /-- each completed iteration preserves the loop invariant -/
  next :
    ∀ (s : State) (i : Nat) (out : Outcome),
      spec.ghost.Inv spec.live s → spec.run i s = some out → spec.ghost.Inv spec.live out.state
  /-- every visit inside a good body execution is good -/
  bodyVisits :
    ∀ (s : State) (i : Nat),
      CVisit.good ⟨⟨spec.body, s.push (.scalar spec.ty i)⟩, spec.bodyGhost⟩ = true →
        ∀ cv ∈ cvisits spec.ctx spec.bodyGhost spec.body (s.push (.scalar spec.ty i)),
          cv.good = true

/-- A loop's iterations keep the invariant when each iteration from a good state does. -/
private theorem loop_iterate_keeps {spec : LoopStepSpec} (ok : LoopStepOk spec) :
    ∀ count i s,
      spec.ghost.Inv spec.live s →
        (∀
            cv ∈
              visitIterate
                (fun i s => cvisits spec.ctx spec.bodyGhost spec.body (s.push (.scalar spec.ty i)))
                spec.run count i s,
            cv.good = true) ∧
          ∀ out, Exp.iterate spec.run count i s = some out → spec.ghost.post spec.exp out = true
  | 0, _, s, hs =>
    ⟨by simp [visitIterate], fun _ h => by
      cases h
      exact ok.done s hs⟩
  | count + 1, i, s, hs => by
    refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
    · simp only [visitIterate, List.mem_append] at hcv
      rcases hcv with hcv | hcv
      · exact ok.bodyVisits s i (ok.start s i hs) cv hcv
      · split at hcv <;>
          first
          | exact (loop_iterate_keeps ok count _ _ (ok.next s i _ hs ‹_›)).1 cv hcv
          | cases hcv
    · simp only [Exp.iterate] at hout
      split at hout <;> (try cases hout) <;>
        first
        | exact (loop_iterate_keeps ok count _ _ (ok.next s i _ hs ‹_›)).2 out hout
        | exact ok.done _ (ok.next s i _ hs ‹_›)
        | ( rw [post_exit (by simp)]
            exact Ghost.inv_iff.mpr ((ok.next s i _ hs ‹_›).mono ok.liveSub))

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
  have ht' := expectAtom_bind (expectAtom_bind ht)
  split at ht'
  rotate_left
  exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok
  obtain ⟨tb, htb, ht'⟩ := bind_eq_ok ht'
  refine ⟨?_, tb, htb⟩
  split at ht' <;> (try split at ht') <;>
    first
    | exact pure_eq_ok ht'
    | exact absurd (bind_eq_ok ht').choose_spec.1 throw_ne_ok

/-- Popping the body result and counter from a loop iteration outcome preserves the loop
invariant. -/
private theorem loop_pop_outcome {spec : LoopStepSpec} {outB : Outcome}
    (hscope : ∀ l ∈ spec.ghost.loans, l.holder < spec.ghost.ctx.vars.length)
    (hbg :
      spec.bodyGhost =
        { spec.ghost with
          ctx := { spec.ghost.ctx.push (.scalar spec.ty) .counter with inLoop := true }
          liveAfter := spec.live })
    (hp : spec.bodyGhost.post spec.body outB = true) : spec.ghost.Inv spec.live outB.pop.state := by
  obtain ⟨sig, st'⟩ := outB
  refine
    Ghost.Inv.pop (var := ⟨.scalar spec.ty, .counter⟩) hscope
      (Ghost.Inv.congr (g := spec.bodyGhost) ?_
        ⟨by simp [hbg, Ghost.pushVar], by simp [hbg, Ghost.pushVar], by simp [hbg, Ghost.pushVar]⟩)
  cases sig with
  | normal v =>
    obtain ⟨tyv, tgs, post⟩ := post_normal.mp hp
    have hscopeBg : ∀ l ∈ spec.bodyGhost.loans, l.holder < spec.bodyGhost.ctx.vars.length := by
      intro l hl
      simp only [hbg, Check.Ctx.push, List.length_cons] at hl ⊢
      exact Nat.lt_succ_of_lt (hscope l hl)
    have hpop := post.inv.popValue (g := spec.bodyGhost) (p := ⟨tyv, .local, tgs, v⟩) hscopeBg
    have hsub : ∀ x ∈ spec.live, x ∈ spec.bodyGhost.liveAfter ++ [spec.bodyGhost.ctx.vars.length] :=
      fun x hx => by
      rw [hbg]
      exact List.mem_append_left _ hx
    exact hpop.mono hsub
  | brk
  | cont
  | ret _ =>
    rw [post_exit (by simp)] at hp
    simpa [hbg] using Ghost.inv_iff.mp hp

/-- A loop keeps the invariant when its body does, by induction over the iterations: each pushes
the counter, which holds no reference, and pops it and the body's value afterwards. -/
public theorem loop_keeps {ctx : Ctx} (hdr : LoopHeader) {body : Exp} (hkb : Keeps ctx body) :
    Keeps ctx (.loop hdr.ty hdr.lo hdr.hi hdr.limit body) := by
  intro g st hcalls hgood
  have hgood := good_iff.mp hgood
  have hcb : CallsRefFree ctx body := fun s hs => hcalls s (by simp [Exp.callees, hs])
  obtain ⟨t, ht⟩ := hgood.typed
  obtain ⟨targets, hb⟩ := hgood.borrowed
  obtain ⟨rfl, tb, htb⟩ := typeOf_loop_ok ht
  obtain ⟨xb, hxb, hb'⟩ := bind_eq_ok (bind_unit_ok (bind_unit_ok hb))
  cases pure_eq_ok hb'
  let e : Exp := .loop hdr.ty hdr.lo hdr.hi hdr.limit body
  let live := g.liveAfter ++ usedLevels g.ctx e
  let bg : Ghost :=
    { g with
      ctx := { g.ctx.push (.scalar hdr.ty) .counter with inLoop := true }, liveAfter := live }
  have hstart : ∀ s i, g.Inv live s → CVisit.good ⟨⟨body, s.push (.scalar hdr.ty i)⟩, bg⟩ = true :=
    fun s i hs =>
    good_iff.mpr
      ⟨Ghost.Inv.congr
          (hs.pushRefFree (p := ⟨.scalar hdr.ty, .counter, .scalar hdr.ty i⟩)
            { valRefFree := rfl
              tyRefFree := rfl
              liveSub := fun x hx _ => by
                rw [usedLevels_congr body (c := bg.ctx) (c' := g.ctx.push (.scalar hdr.ty) .counter)
                    rfl] at hx
                simp only [live, e, bg, usedLevels, List.mem_append] at hx ⊢
                rcases hx with hx | hx <;> simp [hx] })
          ⟨rfl, rfl, rfl⟩,
        ⟨tb, htb⟩,
        ⟨xb, by
          show borrowExp (g.borrowCtx.push (.scalar hdr.ty) .counter) g.loans live body = _
          simpa only [live, ← Ghost.usedLevels_borrowCtx] using hxb⟩⟩
  let run := fun i (s : State) => (body.eval ctx (s.push (.scalar hdr.ty i))).map Outcome.pop
  let spec : LoopStepSpec := ⟨ctx, g, bg, e, body, hdr.ty, live, run⟩
  have hnext : ∀ s i out, g.Inv live s → run i s = some out → g.Inv live out.state := by
    intro s i out hs hev
    obtain ⟨outB, hbody, rfl⟩ := Option.map_eq_some_iff.mp hev
    exact
      loop_pop_outcome (spec := spec) (fun l hl => (hs.scope l hl).1) rfl
        ((hkb bg _ hcb (hstart s i hs)).2 _ hbody)
  have hiter :=
    loop_iterate_keeps (spec := spec)
      { liveSub := fun _ => List.mem_append_left _
        start := hstart
        done := fun s hs =>
          hs.postRefFree (res := ⟨e, .unit, .unit⟩)
            ⟨ht, hb, rfl, rfl, fun _ => List.mem_append_left _⟩
        next := hnext
        bodyVisits := fun s i hg => (hkb bg _ hcb hg).1 }
  refine ⟨fun cv hcv => ?_, fun out hout => ?_⟩
  · simp only [cvisits, List.mem_cons] at hcv
    rcases hcv with rfl | hcv
    · exact good_iff.mpr hgood
    · split at hcv <;> (try split at hcv) <;>
        first
        | exact (hiter _ _ _ hgood.inv.tick).1 cv hcv
        | cases hcv
  · simp only [Exp.eval] at hout
    split at hout <;> (try split at hout) <;>
      first
      | exact (hiter _ _ _ hgood.inv.tick).2 out hout
      | cases hout

end Millipede.Borrow.NoAlias
