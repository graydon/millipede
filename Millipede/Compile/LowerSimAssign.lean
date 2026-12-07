module

public import Millipede.Compile.LowerSimPlace
public import Millipede.Compile.LowerSimFn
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

/-- The type `resolvePlace` gives a place is the checker's. -/
theorem resolvePlace_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) :
    ∀ (p : Core.Place) {a a' : Alloc} {r : Resolved} {t : Ty},
      resolvePlace scope p a = .ok (r, a') → Check.placeTy ctx p = .ok t → r.ty = t
  | .var idx, a, a', r, t, lowered, typed => by
    cases hv : scope.vars[idx]? with
    | none => simp [resolvePlace, hv] at lowered
    | some var =>
    obtain ⟨cv, hc, rfl⟩ : ∃ cv, ctx.vars[idx]? = some cv ∧ cv.ty = t := by
      simp only [Check.placeTy, Check.placeWritable.placeTy, Check.Ctx.var] at typed
      split at typed <;> simp_all [bind, Except.bind, pure, Except.pure]
    have tyEq : cv.ty = var.ty := by simpa [hc, hv] using congrArg (·[idx]?) agrees.vars
    simp only [resolvePlace, hv] at lowered
    rw [tyEq]
    rcases var with ⟨vty, home, w⟩
    cases home <;> (try cases vty) <;> simp only [M.bind_ok, M.pure_ok, freshSlot_ok] at lowered
    all_goals first | (obtain ⟨rfl, -⟩ := lowered; rfl) | (obtain ⟨_, _, -, rfl, -⟩ := lowered; rfl)
  | .field base k, a, a', r, t, lowered, typed => by
    simp only [resolvePlace, M.bind_ok] at lowered
    obtain ⟨r₁, a₁, baseOk, rest⟩ := lowered
    simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
    cases tb : Check.placeWritable.placeTy ctx base with
    | error => simp [tb] at typed
    | ok t₁ =>
    have := resolvePlace_ty agrees base baseOk tb
    rcases r₁ with ⟨_, loc, ty₁⟩
    subst this
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest
    rename_i fields _ _ _
    cases hg : fields.get? k <;> cases ho : (fields.fieldOffsets scope.width)[k]? <;>
      simp_all [pure, Except.pure]
    obtain ⟨rfl, -⟩ := rest; rfl
  | .index base i, a, a', r, t, lowered, typed => by
    simp only [resolvePlace, M.bind_ok] at lowered
    obtain ⟨r₁, a₁, baseOk, _, a₂, -, rest⟩ := lowered
    simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
    cases e : Check.expectAtom ctx i .usize "an index" with
    | error => simp [e] at typed
    | ok =>
    simp only [e] at typed
    cases tb : Check.placeWritable.placeTy ctx base with
    | error => simp [tb] at typed
    | ok t₁ =>
    have := resolvePlace_ty agrees base baseOk tb
    rcases r₁ with ⟨_, loc, ty₁⟩
    subst this
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest
    all_goals simp only [M.bind_ok, tb, pure, Except.pure, Except.ok.injEq] at rest typed
    all_goals obtain ⟨_, _, _, rfl, -⟩ := rest; exact typed
  | .deref base, a, a', r, t, lowered, typed => by
    simp only [resolvePlace, M.bind_ok] at lowered
    obtain ⟨r₁, a₁, baseOk, rest⟩ := lowered
    simp only [Check.placeTy, Check.placeWritable.placeTy, bind, Except.bind] at typed
    cases tb : Check.placeWritable.placeTy ctx base with
    | error => simp [tb] at typed
    | ok t₁ =>
    have := resolvePlace_ty agrees base baseOk tb
    rcases r₁ with ⟨_, loc, ty₁⟩
    subst this
    cases ty₁ <;> cases loc <;> simp only [M.refuse_ok] at rest
    all_goals simp only [M.bind_ok, freshSlot_ok, tb, pure, Except.pure,
      Except.ok.injEq] at rest typed
    · obtain ⟨rfl, -⟩ := rest; exact typed
    · obtain ⟨_, _, -, rfl, -⟩ := rest; exact typed

/-- How the checker saw an assignment: its place may be written and has a type that holds no
reference, its right side has that type or never finishes normally, and the assignment's value
is `()`. -/
theorem typed_assign {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    Check.placeWritable ctx p = .ok true ∧ ∃ t tyR, Check.placeTy ctx p = .ok t ∧
      Lower.Ty.holdsRef t = false ∧ Check.typeOf ctx rhs = .ok tyR ∧
      (tyR = none → ty = none) ∧ ∀ r, tyR = some r → r = t ∧ ty = some .unit := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨u, wr, t, typedP, rest⟩ := h
  refine ⟨expectWritable_ok wr, t, ?_⟩
  split at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  rename_i noRef
  split at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  simp only [except_bind_ok] at rest
  obtain ⟨tyR, typedR, rest⟩ := rest
  refine ⟨tyR, typedP, by simpa using noRef, typedR, fun h => by simp_all [pure, Except.pure],
    fun r hr => ?_⟩
  subst hr
  simp only at rest
  split at rest <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind]

/-- What storing at a place's home leaves alone is what every term leaves alone: the place is in
a cell that may be written and holds no reference. -/
theorem Keeps.ofPlace {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {path : Path}
    (inv : Inv run scope alloc st fst₀) (h : Keeps run scope alloc (some ty) dest fst₀ fst)
    (ok : DestOk run scope alloc fst₀ ty dest (.place path)) :
    Keeps run scope alloc none .none fst₀ fst where
  slots n lt cells _ := h.slots n lt cells fun hn => by
    have place := ok.place path rfl
    have noRef := ok.noRef path rfl
    have fits := ok.fits
    cases dest <;> simp only [destWrites, List.mem_cons,
      List.not_mem_nil] at hn
    case pair => cases ty <;> simp_all [destFits, Lower.Ty.holdsRef]
    case slot =>
      obtain ⟨-, c, hc, head, cty, w⟩ := place
      have inC : n ∈ c.slots := by
        cases hp : c.place <;> simp_all [Cell.slots]
      rcases cells c (List.mem_of_getElem? (cellAt_index hc).2) inC with r | r
      · cases ty <;> simp_all [Cell.isRef, Lower.Ty.holdsRef]
      · simp_all
  bytes a lo hi cells _ := h.bytes a lo hi cells fun t cell ht hc s hs => by
    simp only [Option.some.injEq] at ht; subst ht
    cases dest <;> simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;> subst hc <;>
      simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
    obtain ⟨⟨addr, home, at_⟩, -⟩ := ok.place path rfl
    subst hs
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · simp [Span.contains, zero]
    obtain ⟨j, ty₀, base, cell, lo', hi'⟩ := homeIn_within inv home
    have := cells _ (List.mem_of_getElem? cell) _ rfl
    simp only at lo' hi'
    simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq,
      decide_eq_false_iff_not, Nat.not_lt] at this ⊢
    rw [at_ pos]
    intro le; have := this (by omega); omega

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
theorem LocAt.destOk {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope)
    (writable : RootWritable run scope path) (noRef : Lower.Ty.holdsRef ty = false) :
    DestOk run scope alloc fst ty loc.dest (.place path) := by
  have bits := inv.runOk.bits
  refine ⟨fun n hn => below n (by cases loc <;> simpa [Loc.dest, destSlots, locSlots] using hn),
    ?_, nofun, fun path' h => ?_, fun _ _ => noRef, fun a o hd pos => ?_⟩
  · cases loc with
    | mem a o => cases ty <;> simp_all [Loc.dest, destFits, Lower.Ty.holdsRef]
    | none => rfl
    | _ =>
      obtain ⟨sel, c, hc, place, rfl⟩ := at_
      obtain ⟨lt, idx⟩ := cellAt_index hc
      obtain ⟨v, hv⟩ : ∃ v, st.cells[(cellsOf run scope).length - 1 - path.root]? = some v :=
        ⟨_, List.getElem?_eq_getElem (by have := inv.cells.1; omega)⟩
      have holds := inv.cells.2 _ _ _ idx hv
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp only [Holds, ← place] at holds
      first
      | (obtain ⟨-, w, hw, -⟩ := holds
         cases hty : c.ty <;> simp_all [wordOf, Loc.dest, destFits, Ty.isWord])
      | (cases hty : c.ty <;> simp_all [Loc.dest, destFits, Lower.Ty.holdsRef])
  · cases h
    obtain ⟨c, hc, cw⟩ := writable
    cases loc with
    | mem a o =>
      obtain ⟨home, hh, rfl, addr, -, refs⟩ := at_
      have fits := (inv.pathValue hh).1
      refine ⟨⟨home.addr, by rw [hh, (RootWritable.home ⟨c, hc, cw⟩ hh : home.writable = true).symm], fun pos => ?_⟩, refs⟩
      rw [effectiveAddr_of_fits pos (by rw [addr pos]; exact fits), addr pos]
    | _ =>
      obtain ⟨sel, c', hc', place, cty⟩ := at_
      rw [hc, Option.some.injEq] at hc'
      subst hc'
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp [Loc.dest, sel, hc, Cell.slots, ← place, cty, cw]
  · cases loc <;> simp only [Loc.dest, reduceCtorEq, Dest.mem.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    obtain ⟨home, hh, rfl, addr, -⟩ := at_
    have := (inv.pathValue hh).1
    rw [addr pos]; omega

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok, M.pure_ok] at lowered
  obtain ⟨r₀, a₁, r₀Ok, ⟨tc, td, ts⟩, a₂, tempOk, c, a₃, cOk, r, a₄, rOk, cc, a₅, ccOk, codeEq,
    rfl⟩ := lowered
  obtain ⟨wr, t, tyR, typedP, noRef, typedR, noneR, someR⟩ := typed_assign before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  simp only [Borrow.borrowExp, except_bind_ok] at borrowed
  obtain ⟨_, borrowR, -⟩ := borrowed
  have bits := before.inv.runOk.bits
  have sw : low.scope.width = run.core.width := by
    rw [before.inv.scopeWidth, before.inv.runOk.coreWidth]
  have g₁ := grows_resolvePlace _ _ _ _ _ r₀Ok
  have g₂ := (show Grows (tempFor low.scope.width r₀.ty) by unfold tempFor; grows) _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ cOk
  have g₄ := grows_resolvePlace _ _ _ _ _ rOk
  have g₅ := grows_copy _ _ _ _ _ _ _ ccOk
  have fitsAll := before.fits
  rw [resolvePlace_ty before.agrees p r₀Ok typedP] at tempOk
  -- the temporary, a fresh destination of the place's type
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  have invT := (before.inv.tick 1).realloc (before.inv.allocated.grow g₁)
  obtain ⟨fstH, reachH, freshH, temp⟩ := letHome invT (nv := ⟨t, home, true⟩) shape
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size fitsAll)
  have keepsH : Keeps run low.scope low.before none .none fst fstH :=
    (⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ :
      Keeps run low.scope low.before none .none fst { fst with cost := fst.cost + 1 }).then
      (freshH.mono g₁.slots).keeps
  have keepsR : ∀ {fstB : Flat.State width.bits}, Keeps run low.scope a₂ tyR td fstH fstB →
      Keeps run low.scope low.before none .none fst fstB := fun k =>
    keepsH.then (Keeps.fromFresh k (g₁.trans g₂)
      (fun n h => Nat.le_trans g₁.slots (temp.slotsAbove n h))
      (fun t' cell ht hc s hs pos => by
        obtain ⟨rfl, -⟩ := someR t' ht
        have := temp.bytesAbove cell hc s hs pos; have := g₁.top; omega))
  -- the right side runs into the temporary
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some outR =>
  obtain ⟨fuelR, finR⟩ := simRhs run ⟨low.scope, td, a₂, a₃, c⟩
    ⟨chk.ctx, tyR, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx p⟩ .fresh st.tick fstH
    outR
    { lowered := cOk, fits := Nat.le_trans (g₄.trans g₅).size fitsAll, typed := typedR
      borrowed := ⟨_, borrowR⟩, agrees := before.agrees
      callees := before.callees.mono (by sites_within)
      inv := (freshH.inv invT).realloc (before.inv.allocated.grow (g₁.trans g₂))
      sound := fun visit mem => before.sound visit (by
        rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ mem)
      dest := fun t' ht => by obtain ⟨rfl, -⟩ := someR t' ht; exact temp.dest } evalR
  rw [evalR] at eval
  generalize execR : Flat.exec run.flat fuelR c fstH = flatR at finR
  obtain ⟨signal, stR⟩ := outR
  cases signal with
  | normal v =>
    cases flatR with
    | normal fstR =>
      obtain ⟨keepsB, ⟨t', htR, unitImp⟩, invR, holdsR⟩ := finR
      have tEq : t = t' := (someR t' htR).1.symm
      have chkUnit := (someR t' htR).2
      subst tEq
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
      have destP := found.at_.destOk (invP.realloc (invP.allocated.grow g₄)) found.below
        (writ wr) (by rw [rTy]; exact noRef)
      rw [rTy] at destP ccOk
      have ready : StoreReady run low.scope a₄ stR fstP t r.loc.dest (.place path) :=
        ⟨invP.realloc (invP.allocated.grow g₄), destP, Nat.le_trans g₅.size fitsAll⟩
      simp only at ccOk
      rw [before.inv.scopeWidth] at ccOk
      generalize r.loc.dest = dl at ready ccOk destP
      -- the temporary still holds the value, where its source says
      have tempBelow : ∀ n ∈ destSlots td, n < a₃.nextSlot := fun n h =>
        Nat.lt_of_lt_of_le (temp.dest.below n h).1 g₃.slots
      have kept : ∀ n ∈ destSlots td, fstP.frame.slots n = fstR.frame.slots n := fun n h =>
        found.fresh.slots n (tempBelow n h)
      have keptR : ∀ n ∈ destReads td, fstR.frame.slots n = fstH.frame.slots n := fun n h =>
        keepsB.slots n (temp.dest.below n (destReads_slots h).1).1
          (fun cell hc hn => absurd hn ((temp.dest.fresh rfl).1 n (destReads_slots h).1 cell hc))
          (destReads_slots h).2
      have holdsP : ∀ cell, destCell fstP t td = some cell →
          Holds width (homeIn run low.scope) fstP cell v := fun cell hc => by
        rw [destCell_congr (fun n h => kept n (destReads_slots h).1)] at hc
        refine (holdsR t cell htR hc).congr (fun n hn => kept n ?_) found.fresh.mem
        cases td <;> simp only [destCell, Option.some.injEq, reduceCtorEq] at hc <;> subst hc <;>
          simpa [Cell.slots, destSlots] using hn
      have srcAt : SrcAt (homeIn run low.scope) fstP t v ts := by
        rcases srcIs with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨tSlot, rfl, rfl⟩
        · cases shape; exact ⟨‹_›, unitImp ‹_›⟩
        · simpa [Holds, SrcAt] using holdsP _ rfl
        · exact holdsP _ rfl
        · obtain ⟨bytes, enc, read⟩ := holdsP _ rfl
          have len := Ty.encodeIn_length width _ _ v bytes enc
          rw [show effectiveAddr (fstP.frame.slots tSlot) 0 = (fstP.frame.slots tSlot).toNat by
            simp [effectiveAddr]] at read
          rcases Nat.eq_zero_or_pos (t.size width) with zero | pos
          · rw [List.eq_nil_of_length_eq_zero (len.trans zero)] at enc
            exact ⟨[], enc, by simp, by simp [Memory.readable], by simp [Memory.readBytes]⟩
          obtain ⟨lo, hi, -⟩ := (temp.dest.fresh rfl).2 _ rfl _ rfl pos
          dsimp only at lo hi
          rw [← keptR tSlot (by simp [destReads]), ← kept tSlot (by simp [destSlots])] at lo hi
          simp only [effectiveAddr, BitVec.add_zero] at lo hi
          have top := Nat.le_trans (invR.allocated.top) (Nat.le_trans
            (g₃.trans (g₄.trans g₅)).size fitsAll)
          have blockEnd := invP.runOk.blockEnd
          dsimp only at len top
          exact ⟨bytes, enc, fun _ => by omega, by
            rw [len]; exact (frame_access invP.regions lo (by omega)).1, by simpa using read⟩
      -- the copy to the place's home
      obtain ⟨fstC, reachC, stored⟩ := copy_stored (ctx := run.flat)
        { bits, grows := Nat.le_refl _, holds := srcAt
          srcBelow := fun n h => by
            have : n ∈ destSlots td := by
              rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                simpa [srcSlots, destSlots] using h
            exact Nat.lt_of_lt_of_le (tempBelow n this) g₄.slots
          destBelow := ready.dest.reads, fits := ready.dest.fits
          room := fun b q h pos => by subst h; exact DestOk.room ready pos
          pairApart := fun f g hs _ => by
            rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
            cases shape; simp_all [Lower.Ty.holdsRef]
          memApart := fun tSlot o b q hs hd => by
            rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hs
            rcases Nat.eq_zero_or_pos (t.size width) with zero | pos
            · omega
            obtain ⟨-, -, apart⟩ := (temp.dest.fresh rfl).2 _ rfl _ rfl pos
            rw [← keptR tSlot (by simp [destReads]), ← kept tSlot (by simp [destSlots])] at apart
            subst hd
            obtain ⟨⟨addr, home', at_⟩, -⟩ := destP.place path rfl
            obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within invP home'
            have := apart _ (List.mem_of_getElem? cell) _ rfl
            rw [← at_ pos, effectiveAddr_of_fits pos (DestOk.room ready pos).1] at lo hi
            simp only [effectiveAddr, BitVec.add_zero, Span.disjoint, Bool.or_eq_true,
              beq_iff_eq, decide_eq_true_eq] at this lo hi
            omega } ccOk
      obtain ⟨keepsC, -, st₃', set, invC⟩ := stored_finish ready stored unitImp
      rw [hset, Option.some.injEq] at set
      subst set
      have keepsAll : Keeps run low.scope low.before none .none fst fstC :=
        ((keepsR keepsB).then (found.fresh.mono (g₁.trans (g₂.trans g₃)).slots).keeps).trans
          (Keeps.ofPlace ready.inv keepsC destP) (g₁.trans (g₂.trans (g₃.trans g₄)))
          (by simp [destReads])
      obtain ⟨fuel, ex⟩ : Reaches run.flat low.code fst fstC := by
        rw [← codeEq]
        exact Reaches.seqs_cons (Reaches.tick fst 1) (Reaches.seqs_cons reachH
          (Reaches.seqs_cons ⟨fuelR, execR⟩ (Reaches.seqs_cons found.reach reachC)))
      refine ⟨fuel, ?_⟩
      rw [ex, chkUnit]
      exact finish_unit (invC.realloc before.inv.allocated) keepsAll (before.dest .unit chkUnit)
    | branch _ _ => obtain ⟨-, signal, -⟩ := finR; simp at signal
    | ret _ _ => obtain ⟨_, signal, -⟩ := finR; simp at signal
    | stuck | outOfFuel => exact finR.elim
  | brk | cont | ret v =>
    -- the right side did not finish normally, and neither does the assignment
    simp only [Option.some.injEq] at eval
    subst eval
    obtain ⟨fuel, exec⟩ : ∃ fuel, Flat.exec run.flat fuel low.code fst = flatR := by
      rw [← codeEq]
      exact (Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons reachH (Ends.seqs_stop
        (ys := [r.code, cc]) ⟨finR.fueled, fuelR, execR⟩ fun _ h => by
          subst h; exact finR.2.elim))).2
    refine ⟨fuel, exec ▸ ?_⟩
    cases flatR with
    | branch depth fstB =>
      obtain ⟨keepsB, signal, invB⟩ := finR
      exact ⟨(keepsR keepsB).weaken, signal, invB.realloc before.inv.allocated⟩
    | ret vals fstB =>
      obtain ⟨v', signal, returns, invB⟩ := finR
      exact ⟨v', signal, returns, invB.realloc before.inv.allocated⟩
    | normal _ => exact finR.2.elim
    | stuck | outOfFuel => exact finR.elim

end Millipede.Lower.Sim
