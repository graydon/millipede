module

public import Millipede.Compile.LowerSimPlace
import Millipede.Compile.LowerSimFn
import Millipede.Meta.ProofTactics

/-!
# The simulation of an assignment

`lower` runs an assignment's right side into a temporary of the place's type, then resolves the
place and copies the temporary there, so the Flat code resolves the place where Core does, after
the right side. `assign_sim` follows these parts: the right side's `ExpSim` with the temporary as
a fresh destination, `resolvePlace_found` in the state after it, `copy_stored`, and
`stored_finish`, which sets the place in Core as `State.set` does.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- How the checker saw an assignment: its place may be written and has a type that holds no
reference, its right side has that type or never finishes normally, and the assignment's value
is `()`. -/
theorem typed_assign {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    Check.placeWritable ctx p = .ok true ∧ ∃ t tyR, Check.placeTy ctx p = .ok t ∧
      Lower.Ty.holdsRef t = false ∧ Check.typeOf ctx rhs = .ok tyR ∧
      (tyR = none → ty = none) ∧ ∀ r, tyR = some r → r = t ∧ ty = some .unit := by
  obtain ⟨u, wr, t, typedP, rest⟩ := by simpa only [Check.typeOf, except_bind_ok] using h
  refine ⟨expectWritable_ok wr, t, ?_⟩
  cases hr : Lower.Ty.holdsRef t <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at rest
  · by_cases ha : Check.assignsOutside 0 rhs
    · simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    · obtain ⟨tyR, htyR, rest⟩ := by
        simpa only [ha, Bool.false_eq_true, ↓reduceIte, except_bind_ok] using rest
      cases tyR with
      | none =>
        simp only [pure, Except.pure, Except.ok.injEq] at rest
        exact ⟨none, typedP, rfl, htyR, fun _ => rest.symm, nofun⟩
      | some r =>
        by_cases eq : r = t
        · subst eq
          simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
          exact ⟨some _, typedP, rfl, htyR, nofun, fun _ h => by cases h; exact ⟨rfl, rest.symm⟩⟩
        · simp [eq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- What storing at a place's home leaves alone is what every term leaves alone: the place is in
a cell that may be written and holds no reference. -/
theorem Keeps.ofPlace {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {path : Path}
    (h : Keeps run scope alloc (some ty) dest fst₀ fst)
    (ok : PlaceDest run scope alloc fst₀ ty dest path) :
    Keeps run scope alloc none .none fst₀ fst where
  slots n lt cells _ := h.slots n lt cells fun hn => by
    have place := ok.home; have noRef := ok.noRef; have fits := ok.fits
    cases dest <;> simp only [destWrites, List.mem_cons, List.not_mem_nil] at hn
    case pair =>
      cases ty <;> simp only [destFits, Lower.Ty.holdsRef, Bool.false_eq_true,
        Bool.true_eq_false] at fits noRef
    case slot =>
      obtain ⟨-, c, hc, head, cty, w⟩ := place
      have inC : n ∈ c.slots := by
        cases hp : c.place <;> simp only [hp, Cell.slots, List.head?_cons, List.head?_nil,
          reduceCtorEq, Option.some.injEq] at head
        all_goals subst head; simp only [or_false] at hn; subst hn; simp [Cell.slots, hp]
      rcases cells c (List.mem_of_getElem? (cellAt_index hc).2) inC with r | r
      · cases ty <;> simp only [Cell.isRef, cty, Lower.Ty.holdsRef, Bool.false_eq_true,
          Bool.true_eq_false] at r noRef
      · rw [w] at r; cases r
  bytes a lo hi cells _ := h.bytes a lo hi cells fun t cell ht hc s hs => by
    simp only [Option.some.injEq] at ht; subst ht
    cases dest <;> simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;> subst hc <;>
      simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
    obtain ⟨⟨addr, home, at_⟩, -⟩ := ok.home
    subst hs
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · simp [Span.contains, zero]
    obtain ⟨j, ty₀, base, cell, lo', hi'⟩ := homeIn_within home
    have := cells _ (List.mem_of_getElem? cell) _ rfl
    simp only at lo' hi'
    simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not, Nat.not_lt] at this ⊢
    rw [at_ pos]
    intro le; have := this (by omega); omega

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
theorem LocAt.placeDest {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope)
    (writable : RootWritable run scope path) (noRef : Lower.Ty.holdsRef ty = false) :
    PlaceDest run scope alloc fst ty loc.dest path := by
  have bits := inv.runOk.bits
  refine ⟨fun n hn => below n (by
      cases loc <;> simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil,
        List.mem_cons] at hn ⊢ <;> exact hn),
    ?_, ?_, noRef, fun a o hd pos => ?_⟩
  · have whole : ∀ {c : Cell}, cellAt (cellsOf run scope) path.root = some c →
        ∃ v, Holds width (homeIn run scope) fst c v := fun hc => by
      obtain ⟨lt, idx⟩ := cellAt_index hc
      exact ⟨_, inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem (by have := inv.cells.1; omega))⟩
    cases loc with
    | mem _ _ =>
      revert noRef; cases ty <;> intro noRef <;>
        simp only [Loc.dest, destFits, Lower.Ty.holdsRef, Bool.true_eq_false] at noRef ⊢
    | none => rfl
    | slot _ =>
      obtain ⟨sel, c, hc, place, cty⟩ := at_; obtain ⟨v, holds⟩ := whole hc
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp only [Holds, ← place] at holds; rcases c with ⟨cty', _, _⟩; dsimp only at cty holds
      obtain ⟨-, w, hw, -⟩ := holds; rw [← cty]
      cases cty' <;> cases v <;>
        simp only [wordOf, Loc.dest, destFits, Ty.isWord, reduceCtorEq] at hw ⊢
    | pair _ =>
      obtain ⟨sel, c, hc, place, cty⟩ := at_; obtain ⟨v, holds⟩ := whole hc
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp only [Holds, ← place] at holds; rcases c with ⟨cty', _, _⟩; dsimp only at cty holds
      cases cty' with
      | slice _ _ => rw [← cty] at noRef; cases noRef
      | _ => cases v <;> cases holds
  · obtain ⟨c, hc, cw⟩ := writable
    cases loc with
    | mem a o =>
      obtain ⟨home, hh, rfl, addr, -, refs⟩ := at_; have fits := (inv.pathValue hh).1
      refine ⟨⟨home.addr, by rw [hh, (RootWritable.home ⟨c, hc, cw⟩ hh :
          home.writable = true).symm], fun pos => ?_⟩, refs⟩
      rw [effectiveAddr_of_fits pos (by rw [addr pos]; exact fits), addr pos]
    | _ =>
      obtain ⟨sel, c', hc', place, cty⟩ := at_; rw [hc, Option.some.injEq] at hc'; subst hc'
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp [Loc.dest, sel, hc, Cell.slots, ← place, cty, cw]
  · cases loc <;> simp only [Loc.dest, reduceCtorEq, Dest.mem.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨home, hh, rfl, addr, -⟩ := at_
    have := (inv.pathValue hh).1
    rw [addr pos]; omega

/-- Setting a value at a path keeps the steps. -/
theorem State.set_steps {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st') :
    st'.steps = st.steps := by
  unfold State.set at h; split at h <;> (try split at h) <;> cases h; rfl

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp_assign, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨r₀, a₁, r₀Ok, ⟨tc, td, ts⟩, a₂, tempOk, c, a₃, cOk, r, a₄, rOk, cc, a₅, ccOk, codeEq,
    rfl⟩ := lowered
  obtain ⟨wr, t, tyR, typedP, noRef, typedR, noneR, someR⟩ := typed_assign before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, borrowR, -⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  have bits := before.inv.runOk.bits
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  have g₁ := grows_resolvePlace _ _ _ _ _ r₀Ok
  have g₂ := grows_tempFor low.scope.width r₀.ty _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ cOk
  have g₄ := grows_resolvePlace _ _ _ _ _ rOk
  have g₅ := grows_copy _ _ _ _ _ _ _ ccOk
  have fitsAll := before.fits
  rw [resolvePlace_ty before.agrees p r₀Ok typedP] at tempOk
  -- the temporary, a fresh destination of the place's type
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  -- the right side runs into the temporary
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some outR =>
  obtain ⟨fstH, temp, stops, normal⟩ := before.intoHome (nv := ⟨t, home, true⟩) g₁ shape
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size fitsAll) codeEq.symm
    (chkP := ⟨chk.ctx, tyR, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx p⟩)
    (fun t' ht => (someR t' ht).1)
    (fun fstH inv dest =>
      { lowered := cOk, fits := Nat.le_trans (g₄.trans g₅).size fitsAll, typed := typedR
        workFits := Nat.le_trans (g₄.trans g₅).work before.workFits
        borrowed := ⟨_, borrowR⟩, agrees := before.agrees
        callees := before.callees.mono (by sites_within), inv, dest
        sound := fun visit mem => before.sound visit (by
          rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ mem) }) simRhs evalR
  rw [evalR] at eval; obtain ⟨signal, stR⟩ := outR
  cases signal with
  | brk | cont | ret v => simp only [Option.some.injEq] at eval; exact eval ▸ stops (by simp)
  | normal v =>
    obtain ⟨fstR, cont, keepsB, invR, slack, htR, unitImp, keptR, holdsR⟩ := normal v rfl
    have chkUnit := (someR t htR).2
    -- Core resolves the place after the right side and sets it
    cases hres : p.resolve run.core.width stR with
    | none => simp [hres] at eval
    | some path =>
    cases hset : stR.set path v with
    | none => simp [hres, hset] at eval
    | some st₃ =>
    simp only [hres, hset, Option.map_some, Option.some.injEq] at eval
    subst eval
    have invR' := invR.realloc (before.inv.allocated.grow (g₁.trans (g₂.trans g₃)))
    obtain ⟨rTy, ⟨fstP, found⟩, writ⟩ := resolvePlace_found invR' before.agrees p
      ⟨rOk, typedP, by rw [sw]; exact hres⟩
    have invP := found.fresh.inv invR'
    have invP' := invP.realloc (invP.allocated.grow g₄)
    have destP := found.at_.placeDest invP' found.below (writ wr) (by rw [rTy]; exact noRef)
    rw [rTy] at destP ccOk
    simp only at ccOk
    rw [before.inv.scopeWidth] at ccOk
    generalize r.loc.dest = dl at ccOk destP
    -- the temporary still holds the value, where its source says
    obtain ⟨srcR, srcIn⟩ := StoreReady.tempSrc (st := stR)
      ⟨invR, temp.dest.reframe keptR, Nat.le_trans (g₃.trans (g₄.trans g₅)).size fitsAll⟩
      srcIs (fun h => by subst h; cases shape; exact ⟨‹_›, unitImp ‹_›⟩) holdsR
    have tempBelow : ∀ n ∈ srcSlots ts, n < a₃.nextSlot := fun n h =>
      Nat.lt_of_lt_of_le (temp.dest.below n (srcIn n h)).1 g₃.slots
    -- the copy to the place's home
    obtain ⟨fstC, charged, le, reachC, stored⟩ := copy_stored (ctx := run.flat)
      { bits, grows := Nat.le_refl _, holds := srcR.fresh found.fresh tempBelow
        srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) g₄.slots
        destBelow := fun n h => (destP.below n (destReads_slots h).1).1, fits := destP.fits
        room := fun b q h pos => by subst h; exact destP.room invP' pos
        pairApart := fun f g hs _ => by
          rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
          cases shape; rw [‹t = .slice _ _›] at noRef; cases noRef
        memApart := fun tSlot o b q hs hd => by
          rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
          subst hd
          obtain ⟨⟨addr, home', at_⟩, -⟩ := destP.home
          have := temp.dest.freshApart home' (y := addr) ⟨Nat.le_refl _, Nat.le_refl _⟩
          rw [← keptR tSlot (by simp [destReads]),
            ← found.fresh.slots tSlot (tempBelow tSlot (by simp [srcSlots]))] at this
          dsimp only at this ⊢
          rcases Nat.eq_zero_or_pos (t.size width) with zero | pos
          · omega
          rw [← at_ pos, effectiveAddr_of_fits pos (destP.room invP' pos).1] at this
          omega } ccOk
    obtain ⟨st₃', set, invC⟩ := stored_place invP' destP stored unitImp
    rw [hset, Option.some.injEq] at set
    subst set
    have keepsAll : Keeps run low.scope low.before none .none fst fstC :=
      (keepsB.then (found.fresh.mono (g₁.trans (g₂.trans g₃)).slots).keeps).trans
        (Keeps.ofPlace (stored.keeps fun n h => (destP.below n (destReads_slots h).1).1) destP)
        (g₁.trans (g₂.trans (g₃.trans g₄)))
        (by simp [destReads])
    obtain ⟨-, fuel, ex⟩ := cont (Reaches.seqs_cons (ss := [cc]) found.reach reachC).ends
    refine ⟨fuel, ?_⟩
    rw [ex, chkUnit]
    -- the copy's word loops are paid for by the room the right side's run left
    have invPaid := (invC.realloc before.inv.allocated).withCost (cost := fstC.cost + charged) (by
      have := g₅.work; have := before.workFits
      simp only [stored.cost, found.fresh.cost, State.set_steps hset] at slack ⊢; omega)
    exact finish_unit invPaid ⟨keepsAll.slots, keepsAll.bytes⟩ (before.dest .unit chkUnit)

end Millipede.Lower.Sim
