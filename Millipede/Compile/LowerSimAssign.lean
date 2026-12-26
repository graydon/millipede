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

namespace Millipede.Lower.Sim

open Millipede.Core

/-- How the checker saw an assignment: its place may be written and has a type that holds no
reference, its right side has that type or never finishes normally, and the assignment's value
is `()`. -/
public theorem typed_assign {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    Check.placeWritable ctx p = .ok true ∧
      ∃ t tyR,
        Check.placeTy ctx p = .ok t ∧
          Lower.Ty.holdsRef t = false ∧
          Check.typeOf ctx rhs = .ok tyR ∧
          (tyR = none → ty = none) ∧ ∀ r, tyR = some r → r = t ∧ ty = some .unit := by
  obtain ⟨u, wr, t, typedP, rest⟩ := by simpa only [Check.typeOf, except_bind_ok] using h
  refine ⟨expectWritable_ok wr, t, ?_⟩
  cases hr : Lower.Ty.holdsRef t <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at rest
  · by_cases ha : Check.assignsOutside 0 rhs
    · simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    obtain ⟨tyR, htyR, rest⟩ := by
      simpa only [ha, Bool.false_eq_true, ↓reduceIte, except_bind_ok] using rest
    cases tyR with
    | none =>
      cases rest; exact ⟨none, typedP, rfl, htyR, fun _ => rfl, nofun⟩
    | some r =>
      by_cases eq : r = t
      · subst eq;
        simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest
        exact
          ⟨some _, typedP, rfl, htyR, nofun, fun _ h => by
            cases h; exact ⟨rfl, rest.symm⟩⟩
      · simp [eq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- What storing at a place's home leaves alone is what every term leaves alone: the place is in
a cell that may be written and holds no reference. -/
private theorem Keeps.ofPlace {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst₀ fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {path : Path}
    (inv : Inv run scope alloc st fst₀)
    (h : Keeps run scope alloc (some ty) dest fst₀ fst)
    (ok : PlaceDest run scope alloc fst₀ ty dest path) : Keeps run scope alloc none .none fst₀ fst
    where
  slots n lt cells _ :=
    h.slots n lt cells fun hn => by
      have place := ok.home; have noRef := ok.noRef; have fits := ok.fits
      cases dest <;> simp only [destWrites, List.mem_cons, List.not_mem_nil] at hn
      case wide => exact place.elim
      case slot =>
        obtain ⟨-, c, hc, head, cty, w⟩ := place
        have inC : n ∈ c.slots := by
          cases hp : c.place <;>
            simp only [hp, Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
              Option.some.injEq] at head
          all_goals subst head; simp only [or_false] at hn; subst hn; simp [Cell.slots, hp]
        rcases cells c (List.mem_of_getElem? (cellAt_index hc).2) inC with r | r
        · cases ty <;> simp [Cell.isRef, cty, Lower.Ty.holdsRef] at r noRef
        · rw [w] at r; cases r
      case pair =>
        obtain ⟨-, c, hc, head, cty, w⟩ := place
        have hcMem := List.mem_of_getElem? (cellAt_index hc).2
        have ⟨ltRoot, idx⟩ := cellAt_index hc
        have hbd : (cellsOf run scope).length - 1 - path.root < st.cells.length := by
          have := inv.cells.1; omega
        have hholds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
        have hwide : Lower.Ty.isWide width c.ty = true := by
          rw [cty]; cases ty <;> simp [destFits, Lower.Ty.holdsRef, Lower.Ty.isWide] at fits noRef ⊢
          exact fits
        have isPair : ∃ m, c.place = .pair m := by
          rcases c with ⟨cty', cp, _⟩; dsimp only at hwide
          cases cp with
          | pair m => exact ⟨m, rfl⟩
          | slot m =>
            cases cty' with
            | scalar s =>
              simp only [Lower.Ty.isWide, Bool.and_eq_true, decide_eq_true_eq] at hwide
              simp only [Holds, cellPlaceOf] at hholds
              rcases hholds with ⟨hadm, w, hword, -⟩
              cases hval : st.cells[(cellsOf run scope).length - 1 - path.root]'hbd <;>
                simp [hval, Ty.admits, wordOf] at hadm hword
              rcases hadm with ⟨rfl, -⟩
              omega
            | _ => simp [Lower.Ty.isWide] at hwide
          | mem _ | none =>
            simp only [Cell.slots, List.head?_nil, reduceCtorEq] at head
        obtain ⟨m, hm⟩ := isPair
        have inC : n ∈ c.slots := by
          simp only [hm, Cell.slots, List.head?_cons, Option.some.injEq] at head
          subst head
          rcases hn with rfl | rfl | hfalse
          · simp [Cell.slots, hm]
          · simp [Cell.slots, hm]
          · exact hfalse.elim
        rcases cells c hcMem inC with r | r
        · cases ty <;> simp [Cell.isRef, cty, Lower.Ty.holdsRef] at r noRef
        · rw [w] at r; cases r
  bytes a lo hi cells _ :=
    h.bytes a lo hi cells fun t cell ht hc s hs => by
      simp only [Option.some.injEq] at ht; subst ht
      cases dest <;> simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;> subst hc <;>
        simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
      obtain ⟨⟨addr, home, at_⟩, -⟩ := ok.home; subst hs
      rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos; · simp [Span.contains, zero]
      obtain ⟨j, ty₀, base, cell, lo', hi'⟩ := homeIn_within home
      have := cells _ (List.mem_of_getElem? cell) _ rfl
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt] at this ⊢;
      simp only at lo' hi'
      rw [at_ pos]; intro le; have := this (by omega); omega

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
private theorem LocAt.placeDest {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ty : Ty}
    {path : Path} {loc : Loc} (at_ : LocAt run scope fst ty path loc)
    (below : ∀ n ∈ locSlots loc, n < alloc.nextSlot ∧ n ∉ hiddenSlots scope)
    (writable : RootWritable run scope path) (noRef : Lower.Ty.holdsRef ty = false) :
    PlaceDest run scope alloc fst ty loc.dest path := by
  refine
    ⟨fun n hn =>
      below n
        (by
          cases loc <;>
            simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil, List.mem_cons] at hn ⊢ <;>
            exact hn),
      ?_, ?_, noRef, fun a o hd pos => ?_⟩
  · cases loc with
    | mem _ _ =>
      revert noRef;
      cases ty <;> intro noRef <;> simp [Loc.dest, destFits, Lower.Ty.holdsRef] at noRef ⊢
    | none => rfl
    | slot _
    | pair _ =>
      obtain ⟨sel, c, hc, place, cty⟩ := at_; obtain ⟨lt, idx⟩ := cellAt_index hc
      have hbd : (cellsOf run scope).length - 1 - path.root < st.cells.length := by
        have := inv.cells.1; omega
      have holds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
      simp only [cellPlaceOf, Option.some.injEq] at place
      simp only [Holds, ← place] at holds; rcases c with ⟨cty', _, _⟩; dsimp only at cty holds;
      subst cty
      generalize st.cells[(cellsOf run scope).length - 1 - path.root]'hbd = val at holds
      cases cty' <;> cases val <;>
        simp [wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef, Lower.Ty.isWide] at holds noRef ⊢
      all_goals
        simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
        obtain ⟨rfl, _⟩ := holds.1
        first
        | exact holds.2.1
        | (obtain ⟨_, ⟨h, -⟩, -⟩ := holds.2; exact h)
  · obtain ⟨c, hc, cw⟩ := writable
    cases loc with
    | mem a o =>
      obtain ⟨home, hh, rfl, addr, -, refs⟩ := at_; have fits := (inv.pathValue hh).1
      exact
        ⟨⟨home.addr, by rw [hh, (RootWritable.home ⟨c, hc, cw⟩ hh : home.writable = true).symm],
            fun pos => by
            rw [effectiveAddr_of_fits pos
                (by
                  rw [addr pos]; exact fits),
              addr pos]⟩,
          refs⟩
    | _ =>
      obtain ⟨sel, c', hc', place, cty⟩ := at_; rw [hc, Option.some.injEq] at hc'; subst hc'
      simp only [cellPlaceOf, Option.some.injEq] at place;
      simp [Loc.dest, sel, hc, Cell.slots, ← place, cty, cw]
  · cases loc <;> simp only [Loc.dest, reduceCtorEq, Dest.mem.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd; obtain ⟨home, hh, rfl, addr, -⟩ := at_; have := (inv.pathValue hh).1;
    rw [addr pos]; omega

/-- Setting a value at a path keeps the steps. -/
private theorem State.set_steps {st st' : State} {path : Path} {v : Val} (h : st.set path v = some st') :
    st'.steps = st.steps := by
  unfold State.set at h; split at h <;> (try split at h) <;> cases h; rfl

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
public theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk st fst out before eval
  obtain
    ⟨r₀, a₁, r₀Ok, ⟨tc, td, ts⟩, a₂, tempOk, c, a₃, cOk, r, a₄, rOk, cc, a₅, ccOk, codeEq, rfl⟩ :=
    by simpa only [lowerExp_assign, M.bind_ok, M.pure_ok] using before.lowered
  obtain ⟨wr, t, tyR, typedP, noRef, typedR, -, someR⟩ := typed_assign before.typed
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, borrowR, -⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using borrowed
  have sw : low.scope.width = run.core.width :=
    before.inv.scopeWidth.trans before.inv.runOk.coreWidth.symm
  have g₁ := grows_resolvePlace _ _ _ _ _ r₀Ok;
  have g₂ := grows_tempFor low.scope.width r₀.ty _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ cOk; have g₄ := grows_resolvePlace _ _ _ _ _ rOk
  have g₅ := grows_copy _ _ _ _ _ _ _ ccOk
  rw [resolvePlace_ty before.agrees p r₀Ok typedP] at tempOk
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some
    outR =>
    obtain ⟨fstH, temp, stops, normal⟩ :=
      before.intoHome (nv := ⟨t, home, true⟩) g₁ shape
        (Nat.le_trans (g₃.trans (g₄.trans g₅)).size before.fits) codeEq.symm (chkP :=
        ⟨chk.ctx, tyR, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx p⟩)
        (fun t' ht => (someR t' ht).1)
        (fun fstH inv dest =>
          { lowered := cOk, fits := Nat.le_trans (g₄.trans g₅).size before.fits, typed := typedR
            workFits := Nat.le_trans (g₄.trans g₅).work before.workFits, borrowed := ⟨_, borrowR⟩,
            agrees := before.agrees
            callees := before.callees.mono (by sites_within), inv, dest
            sound := fun visit mem =>
              before.sound visit
                (by
                  rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ mem) })
        simRhs evalR
    rw [evalR] at eval; obtain ⟨signal, stR⟩ := outR
    cases signal with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval; exact eval ▸ stops (by simp)
    | normal
      v =>
      obtain ⟨fstR, cont, keepsB, invR, slack, htR, unitImp, keptR, holdsR⟩ := normal v rfl
      have chkUnit := (someR t htR).2
      cases hres : p.resolve run.core.width stR with
      | none => simp [hres] at eval
      | some path =>
        cases hset : stR.set path v with
        | none => simp [hres, hset] at eval
        | some st₃ =>
          simp only [hres, hset, Option.map_some, Option.some.injEq] at eval; subst eval
          have invR' := invR.realloc (before.inv.allocated.grow (g₁.trans (g₂.trans g₃)))
          obtain ⟨rTy, ⟨fstP, found⟩, writ⟩ :=
            resolvePlace_found invR' before.agrees p
              ⟨rOk, typedP, by
                rw [sw]; exact hres⟩
          have invP := found.fresh.inv invR'; have invP' := invP.realloc (invP.allocated.grow g₄)
          have destP :=
            found.at_.placeDest invP' found.below (writ wr)
              (by
                rw [rTy]; exact noRef)
          rw [rTy] at destP ccOk; simp only at ccOk; rw [before.inv.scopeWidth] at ccOk
          generalize r.loc.dest = dl at ccOk destP
          obtain ⟨srcR, srcIn⟩ :=
            StoreReady.tempSrc (st := stR)
              ⟨invR, temp.dest.reframe keptR,
                Nat.le_trans (g₃.trans (g₄.trans g₅)).size before.fits⟩
              (before.inv.scopeWidth ▸ srcIs)
              (fun h => by
                subst h; cases shape; exact ⟨‹_›, unitImp ‹_›⟩)
              holdsR
          have tempBelow : ∀ n ∈ srcSlots ts, n < a₃.nextSlot := fun n h =>
            Nat.lt_of_lt_of_le (temp.dest.below n (srcIn n h)).1 g₃.slots
          obtain ⟨fstC, charged, le, reachC, stored⟩ :=
            copy_stored (ctx := run.flat)
              { grows := Nat.le_refl _, holds := srcR.fresh found.fresh tempBelow
                srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) g₄.slots
                destBelow := fun n h => (destP.below n (destReads_slots h).1).1, fits := destP.fits
                room := fun b q h pos => by
                  subst h; exact destP.room invP' pos
                pairApart :=
                  ⟨fun f g hs hd => by
                    rcases srcIs with
                        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                      cases hs
                    cases hty : t <;>
                      simp only [hty, tempFor, Lower.Ty.holdsRef] at tempOk noRef
                    all_goals
                      try contradiction
                      try (simp only [M.pure_ok, Prod.mk.injEq, reduceCtorEq,
                        false_and, and_false] at tempOk; done)
                      try (simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq,
                        reduceCtorEq, false_and, and_false, exists_false] at tempOk; done)
                    split at tempOk
                    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at tempOk
                      rcases tempOk with ⟨n, a₁', ⟨rfl, rfl⟩, _, a', -, hrest⟩
                      obtain ⟨⟨-, hpair, -⟩, -⟩ := hrest
                      cases hpair; subst hd
                      obtain ⟨-, c, hc, head, cty, _⟩ := destP.home
                      have hcMem := List.mem_of_getElem? (cellAt_index hc).2
                      have gInC : g ∈ c.slots := by
                        rcases c with ⟨_, cp, _⟩; cases cp <;>
                          simp only [Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
                            Option.some.injEq] at head
                        all_goals subst head; simp [Cell.slots]
                      have hgLt : g < low.before.nextSlot :=
                        (before.inv.allocated.slots g (List.mem_flatMap.2 ⟨c, hcMem, gInC⟩)).1
                      have := g₁.slots; omega
                    · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq,
                        reduceCtorEq, false_and, and_false, exists_false] at tempOk,
                  fun lo hi g hs hd => by
                    rcases srcIs with
                        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, wide, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                      cases hs
                    cases hty : t <;> simp [hty, Lower.Ty.isWide] at wide
                    rename_i s
                    have hlt : low.scope.width.bytes < s.bytes low.scope.width := wide
                    simp only [hty, tempFor, hlt, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok,
                      Prod.mk.injEq] at tempOk
                    obtain ⟨lo', a₁', ⟨rfl, rfl⟩, hi', a', ⟨-, rfl⟩, ⟨⟨-, -, hwide⟩, -⟩⟩ := tempOk
                    cases hwide
                    subst hd
                    obtain ⟨-, c, hc, head, cty, _⟩ := destP.home
                    have hcMem := List.mem_of_getElem? (cellAt_index hc).2
                    have cBelow := before.inv.allocated.slots
                    have gInC : g ∈ c.slots := by
                      rcases c with ⟨_, cp, _⟩; cases cp <;>
                        simp only [Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
                          Option.some.injEq] at head
                      all_goals subst head; simp [Cell.slots]
                    have hgLt : g < low.before.nextSlot :=
                      (cBelow g (List.mem_flatMap.2 ⟨c, hcMem, gInC⟩)).1
                    have := g₁.slots
                    intro heq; cases heq; omega,
                  fun a o g hs hd => by
                    rcases srcIs with
                        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                      cases hs
                    have fits := destP.fits; rw [hd] at fits
                    cases hty : t with
                    | scalar s =>
                      simp only [hty, destFits, Lower.Ty.isWide, decide_eq_true_eq] at fits
                      have hlt : low.scope.width.bytes < s.bytes low.scope.width := by
                        rw [before.inv.scopeWidth]; exact fits
                      simp only [hty, tempFor, hlt, ↓reduceIte, M.bind_ok, freshSlot_ok] at tempOk
                      obtain ⟨_, a₁', -, hmap⟩ := tempOk
                      cases hfs : freshSlot a₁' <;>
                        simp [hfs, Functor.map, StateT.map, Except.map, M.pure_ok] at hmap
                    | _ => simp [hty, destFits, Lower.Ty.isWide, Lower.Ty.holdsRef] at fits noRef⟩
                memApart := fun tSlot o b q hs hd => by
                  rcases srcIs with
                      ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
                    cases hs
                  subst hd; obtain ⟨⟨addr, home', at_⟩, -⟩ := destP.home
                  have := temp.dest.freshApart home' (y := addr) ⟨Nat.le_refl _, Nat.le_refl _⟩
                  rw [← keptR tSlot (by simp [destReads]), ←
                    found.fresh.slots tSlot (tempBelow tSlot (by simp [srcSlots]))] at this
                  dsimp only at this ⊢
                  rcases Nat.eq_zero_or_pos (t.size width) with zero | pos
                  · omega
                  · rw [← at_ pos, effectiveAddr_of_fits pos (destP.room invP' pos).1] at this;
                    omega }
              ccOk
          obtain ⟨st₃', set, invC⟩ := stored_place invP' destP stored unitImp
          rw [hset, Option.some.injEq] at set; subst set
          have keepsAll : Keeps run low.scope low.before none .none fst fstC :=
            (keepsB.then (found.fresh.mono (g₁.trans (g₂.trans g₃)).slots).keeps).trans
              (Keeps.ofPlace invP' (stored.keeps fun n h => (destP.below n (destReads_slots h).1).1)
                destP)
              (g₁.trans (g₂.trans (g₃.trans g₄))) (by simp [destReads])
          obtain ⟨-, fuel, ex⟩ := cont (Reaches.seqs_cons (ss := [cc]) found.reach reachC).ends
          refine ⟨fuel, ?_⟩; rw [ex, chkUnit]
          have invPaid :=
            (invC.realloc before.inv.allocated).withCost (cost := fstC.cost + charged)
              (by
                have := g₅.work; have := before.workFits;
                simp only [stored.cost, found.fresh.cost, State.set_steps hset] at slack ⊢; omega)
          exact finish_unit invPaid ⟨keepsAll.slots, keepsAll.bytes⟩ (before.dest .unit chkUnit)

end Millipede.Lower.Sim
