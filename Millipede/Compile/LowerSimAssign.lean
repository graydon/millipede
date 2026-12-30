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

/-- Type-checking consequences for an assignment expression. This is proof-only evidence. -/
public structure TypedAssign (ctx : Check.Ctx) (p : Core.Place) (rhs : Exp) (ty : Option Ty)
    (placeTy : Ty) (rhsTy : Option Ty) : Prop where
  /-- place has type `placeTy` -/
  place : Check.placeTy ctx p = .ok placeTy
  /-- place type holds no reference -/
  noRef : Lower.Ty.holdsRef placeTy = false
  /-- right-hand side has type `rhsTy` -/
  rhs : Check.typeOf ctx rhs = .ok rhsTy
  /-- diverging right-hand side makes the assignment diverge -/
  noneImp : rhsTy = none → ty = none
  /-- normally typed right-hand side matches `placeTy` and yields `Unit` -/
  someImp : ∀ r, rhsTy = some r → r = placeTy ∧ ty = some .unit

/-- A well-typed assignment targets a writable reference-free place, checks its right side at the
same type when normal, and yields `Unit`. -/
public theorem typed_assign {ctx : Check.Ctx} {p : Core.Place} {rhs : Exp} {ty : Option Ty}
    (h : Check.typeOf ctx (.assign p rhs) = .ok ty) :
    Check.placeWritable ctx p = .ok true ∧ ∃ t tyR, TypedAssign ctx p rhs ty t tyR := by
  simp only [Check.typeOf] at h
  obtain ⟨u, hWr⟩ := simExBind_ok h
  obtain ⟨t, hPt⟩ := simExBind_ok hWr.2
  refine ⟨expectWritable_ok hWr.1, t, ?_⟩
  have rest := hPt.2
  cases hr : Lower.Ty.holdsRef t <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at rest
  · by_cases ha : Check.assignsOutside 0 rhs
    · simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at rest
    obtain ⟨tyR, hTyR⟩ := simExBind_ok rest
    have rest' := hTyR.2
    cases tyR with
    | none =>
      cases rest'
      exact ⟨none, hPt.1, hr, hTyR.1, fun _ => rfl, nofun⟩
    | some r =>
      by_cases eq : r = t
      · subst eq
        simp only [beq_self_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at rest'
        exact
          ⟨some _, hPt.1, hr, hTyR.1, nofun, fun _ hEq => by
            cases hEq
            exact ⟨rfl, rest'.symm⟩⟩
      · simp [eq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest'
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-! ## Places as destinations -/

/-- A `.pair` destination of a writable ref-free place cannot be claimed read-only or reference-typed
by `Keeps.slots`. -/
private theorem placeDest_pair_inCell {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {ty : Ty} {path : Path} {m n : Nat},
      PlaceDest c.run c.scope c.alloc c.flatState ty (.pair m) path →
        n ∈ destWrites (.pair m) →
        (∀ cell ∈ cellsOf c.run c.scope,
          n ∈ cell.slots → cell.isRef = true ∨ cell.writable = false) →
        False := by
  intro ty path m n ok hn cells
  have noRef := ok.noRef
  have fits := ok.fits
  obtain ⟨_, cell, hCell⟩ := ok.home
  have hHead := hCell.2.1
  have hTy := hCell.2.2.1
  have hWr := hCell.2.2.2
  have hcMem := List.mem_of_getElem? (cellAt_index hCell.1).2
  have ⟨ltRoot, idx⟩ := cellAt_index hCell.1
  have hbd : (cellsOf c.run c.scope).length - 1 - path.root < c.state.cells.length := by
    have := inv.cells.1
    omega
  have hholds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
  have hwide : Lower.Ty.isWide width cell.ty = true := by
    rw [hTy]
    cases hty : ty <;> simp [hty, destFits, Lower.Ty.holdsRef, Lower.Ty.isWide] at fits noRef ⊢
    exact fits
  have isPair : ∃ p, cell.place = .pair p := by
    rcases cell with ⟨cty', cp, _⟩
    dsimp only at hwide hHead
    cases cp with
    | pair p => exact ⟨p, rfl⟩
    | slot p =>
      cases cty' with
      | scalar s =>
        simp only [Lower.Ty.isWide, decide_eq_true_eq] at hwide
        simp only [Holds] at hholds
        have hadm := hholds.1
        obtain ⟨_, hword, -⟩ := hholds.2
        cases hval : c.state.cells[(cellsOf c.run c.scope).length - 1 - path.root]'hbd <;>
          simp [hval, Ty.admits, wordOf] at hadm hword
        obtain ⟨rfl, -⟩ := hadm
        omega
      | _ => simp [Lower.Ty.isWide] at hwide
    | mem _
    | none => simp only [Cell.slots, List.head?_nil, reduceCtorEq] at hHead
  obtain ⟨p, hp⟩ := isPair
  simp only [hp, Cell.slots, List.head?_cons, Option.some.injEq] at hHead
  subst hHead
  simp only [destWrites, List.mem_cons, List.not_mem_nil] at hn
  have inC : n ∈ cell.slots := by
    rcases hn with rfl | rfl | hfalse
    · simp [Cell.slots, hp]
    · simp [Cell.slots, hp]
    · exact hfalse.elim
  rcases cells cell hcMem inC with r | r
  · cases hty : ty <;> simp [hty, Cell.isRef, hTy, Lower.Ty.holdsRef] at r noRef
  · rw [hWr] at r
    cases r

/-- Storing at a writable reference-free place's home satisfies the general term `Keeps`
condition. -/
private theorem Keeps.ofPlace {width : Width} {c : InvStateCtx width}
    {fstAfter : Flat.State width.bits} (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {ty : Ty} {dest : Dest} {path : Path},
      Keeps c.run c.scope c.alloc (some ty) dest c.flatState fstAfter →
        PlaceDest c.run c.scope c.alloc c.flatState ty dest path →
        Keeps c.run c.scope c.alloc none .none c.flatState fstAfter :=
  fun {ty dest path} h ok =>
  { slots := fun n lt cells _ =>
      h.slots n lt cells fun hn => by
        have noRef := ok.noRef
        cases hd : dest with
        | none
        | mem _ _ => simp [hd, destWrites] at hn
        | wide _ _ =>
          rw [hd] at ok
          exact ok.home.elim
        | slot m =>
          rw [hd] at ok hn
          simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false] at hn
          subst hn
          obtain ⟨_, cell, hCell⟩ := ok.home
          have head := hCell.2.1
          have inC : n ∈ cell.slots := by
            cases hp : cell.place <;>
              simp only [hp, Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
                Option.some.injEq] at head
            all_goals
              subst head
              simp [Cell.slots, hp]
          rcases cells cell (List.mem_of_getElem? (cellAt_index hCell.1).2) inC with r | r
          · cases hty : ty <;> simp [hty, Cell.isRef, hCell.2.2.1, Lower.Ty.holdsRef] at r noRef
          · rw [hCell.2.2.2] at r
            cases r
        | pair m =>
          rw [hd] at ok hn
          exact placeDest_pair_inCell inv ok hn cells
    bytes := fun a lo hi cells _ =>
      h.bytes a lo hi cells fun t cell ht hc s hs => by
        simp only [Option.some.injEq] at ht
        subst ht
        cases hd : dest <;> rw [hd] at hc ok <;>
          simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;>
          subst hc <;>
          simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
        obtain ⟨addr, home, at_⟩ := ok.home.1
        subst hs
        rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
        · simp [Span.contains, zero]
        obtain ⟨root, wv⟩ := RootMemCell.of_homeIn home
        have hOut := cells _ (List.mem_of_getElem? wv.cell) _ rfl
        simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
          Nat.not_lt] at hOut ⊢
        have lo' := wv.lo
        have hi' := wv.hi
        simp only at lo' hi'
        rw [at_ pos]
        intro le
        have := hOut (by omega)
        omega }

/-- A word-held scalar fits within the machine word byte width. -/
private theorem word_scalar_le {width : Width} {s : Core.Scalar} {v : Nat} {P : Nat → Prop}
    (h : ∃ w, (s.bytes width ≤ width.bytes ∧ s.word width v = w) ∧ P w) :
    s.bytes width ≤ width.bytes :=
  let ⟨_, hLe, _⟩ := h
  hLe.1

/-- The destination of a resolved ref-free location satisfies `destFits`. -/
private theorem placeDest_fits {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {ty : Ty} {path : Path} {loc : Loc},
      LocAt c.run c.scope c.flatState ty path loc →
        Lower.Ty.holdsRef ty = false → destFits width ty loc.dest = true := by
  intro ty path loc at_ noRef
  cases hLoc : loc with
  | mem _ _ => cases hty : ty <;> simp [hty, Loc.dest, destFits, Lower.Ty.holdsRef] at noRef ⊢
  | none => rfl
  | slot _
  | pair _ =>
    rw [hLoc] at at_
    obtain ⟨cell, nv⟩ := CellLocInfo.of_locAt (by simp) at_
    obtain ⟨lt, idx⟩ := cellAt_index nv.cellEq
    have hbd : (cellsOf c.run c.scope).length - 1 - path.root < c.state.cells.length := by
      have := inv.cells.1
      omega
    have holds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
    have place := nv.placeEq
    have cty := nv.tyEq
    simp only [cellPlaceOf, Option.some.injEq] at place
    simp only [Holds, ← place] at holds
    rcases cell with ⟨cty', _, _⟩
    dsimp only at cty holds
    subst cty
    generalize c.state.cells[(cellsOf c.run c.scope).length - 1 - path.root]'hbd = val at holds
    cases cty' <;> cases val <;>
      simp [wordOf, Loc.dest, destFits, Ty.isWord, Lower.Ty.holdsRef,
        Lower.Ty.isWide] at holds noRef ⊢
    all_goals
      simp only [Ty.admits, beq_iff_eq, Bool.and_eq_true] at holds
      obtain ⟨hAdm, hPair⟩ := holds
      obtain ⟨rfl, _⟩ := hAdm
      first
      | exact hPair.1
      | exact word_scalar_le hPair

/-- A resolved place that may be written and whose type holds no reference is a destination
that stands for the place. -/
private theorem LocAt.placeDest {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {ty : Ty} {path : Path} {loc : Loc},
      LocAt c.run c.scope c.flatState ty path loc →
        (∀ n ∈ locSlots loc, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope) →
        RootWritable c.run c.scope path →
        Lower.Ty.holdsRef ty = false →
        PlaceDest c.run c.scope c.alloc c.flatState ty loc.dest path := by
  intro ty path loc hAt below writable noRef
  have hFits := placeDest_fits inv hAt noRef
  have hBelow : ∀ n ∈ destSlots loc.dest, n < c.alloc.nextSlot ∧ n ∉ hiddenSlots c.scope :=
    fun n hn =>
    below n
      (by
        cases hLoc : loc <;>
          ( rw [hLoc] at hn
            simp only [Loc.dest, destSlots, locSlots, List.not_mem_nil, List.mem_cons] at hn ⊢
            try exact hn))
  obtain ⟨cell, hc, cw⟩ := writable
  cases hLoc : loc with
  | mem a o =>
    rw [hLoc] at hAt hFits hBelow
    obtain ⟨home, mv⟩ := MemLocInfo.of_locAt hAt
    have fits := (inv.pathValue mv.homeEq).1
    rw [mv.tyEq] at fits
    refine ⟨hBelow, hFits, ?_, noRef, fun a' o' hd pos => ?_⟩
    · refine
        ⟨⟨home.addr, by
            rw [mv.homeEq, (RootWritable.home ⟨cell, hc, cw⟩ mv.homeEq : home.writable = true).symm,
              ← mv.tyEq],
            fun pos => by
            rw [effectiveAddr_of_fits pos (by simpa [mv.addrEq pos] using fits), mv.addrEq pos]⟩,
          mv.refOnly⟩
    · simp only [Loc.dest, Dest.mem.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      rw [mv.addrEq pos]
      omega
  | _ =>
    rw [hLoc] at hAt hFits hBelow
    obtain ⟨cell', nv⟩ := CellLocInfo.of_locAt (by simp) hAt
    have hc' := nv.cellEq
    have place := nv.placeEq
    rw [hc, Option.some.injEq] at hc'
    subst hc'
    simp only [cellPlaceOf, Option.some.injEq] at place
    refine ⟨hBelow, hFits, ?_, noRef, fun a o hd _ => by simp [Loc.dest] at hd⟩
    simp [Loc.dest, nv.selEmpty, hc, Cell.slots, ← place, nv.tyEq, cw]

/-- Setting a value at a path keeps the steps. -/
private theorem State.set_steps {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.steps = st.steps := by
  unfold State.set at h
  split at h <;> (try split at h) <;> cases h
  rfl

/-! ## Unpacking and simulating assignments -/

/-- Unpacked components of a lowered assignment expression. This is data. -/
private structure AssignLowered where
  /-- pre-resolution used to determine the place type -/
  res0 : Resolved
  /-- allocator after pre-resolution -/
  afterPre : Alloc
  /-- temporary address setup statement -/
  tempCode : Flat.Stmt
  /-- temporary destination -/
  tempDest : Dest
  /-- temporary source -/
  tempSrc : Src
  /-- allocator after `tempFor` -/
  afterTemp : Alloc
  /-- lowered right-hand side statement -/
  rhsCode : Flat.Stmt
  /-- allocator after the right-hand side -/
  afterRhs : Alloc
  /-- post-right-hand-side place resolution -/
  res : Resolved
  /-- allocator after post-resolution -/
  afterRes : Alloc
  /-- copy statement from temporary to place -/
  copyCode : Flat.Stmt

/-- Proof obligations linking `AssignLowered` to `lowerExp`. This is proof-only evidence. -/
private structure AssignLoweredOk (low : Lowered) (p : Core.Place) (rhs : Exp) (l : AssignLowered) :
    Prop where
  /-- pre-resolution succeeds -/
  r0Ok : resolvePlace low.scope p low.before = .ok (l.res0, l.afterPre)
  /-- `tempFor` allocates the temporary -/
  tempOk :
    tempFor low.scope.width l.res0.ty l.afterPre =
      .ok ((l.tempCode, l.tempDest, l.tempSrc), l.afterTemp)
  /-- right-hand side lowers into `l.tempDest` -/
  rhsOk : lowerExp low.scope rhs l.tempDest l.afterTemp = .ok (l.rhsCode, l.afterRhs)
  /-- post-right-hand-side place resolution succeeds -/
  rOk : resolvePlace low.scope p l.afterRhs = .ok (l.res, l.afterRes)
  /-- copy from temporary to place lowers -/
  ccOk :
    copy low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes = .ok (l.copyCode, low.after)
  /-- enclosing code sequences tick, temp setup, rhs, place resolution, and copy -/
  codeEq : low.code = seqs [.tick 1, l.tempCode, l.rhsCode, l.res.code, l.copyCode]

/-- Lowering `.assign p rhs` decomposes into `AssignLowered` and `AssignLoweredOk`. -/
private theorem lowered_assign {low : Lowered} {p : Core.Place} {rhs : Exp}
    (h : lowerExp low.scope (.assign p rhs) low.dest low.before = .ok (low.code, low.after)) :
    ∃ l : AssignLowered, AssignLoweredOk low p rhs l := by
  rw [lowerExp_assign] at h
  obtain ⟨r0, afterPre, h1⟩ := simBind_ok h
  obtain ⟨tmp, afterTemp, h2⟩ := simBind_ok h1.2
  obtain ⟨tempCode, tempDest, tempSrc⟩ := tmp
  obtain ⟨rhsCode, afterRhs, h3⟩ := simBind_ok h2.2
  obtain ⟨r, afterRes, h4⟩ := simBind_ok h3.2
  obtain ⟨cc, afterCopy, h5⟩ := simBind_ok h4.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 h5.2
  exact
    ⟨⟨r0, afterPre, tempCode, tempDest, tempSrc, afterTemp, rhsCode, afterRhs, r, afterRes, cc⟩,
      h1.1, h2.1, h3.1, h4.1, h5.1, codeEq.symm⟩

/-- A ref-free temporary is never a `.pair` source. -/
private theorem assign_copy_no_pair_src {width : Width} {ty : Ty} {tempDest : Dest}
    {tempSrc : Src} :
    ∀ {afterPre afterTemp : Alloc} {tempCode : Flat.Stmt} {f : Nat},
      Lower.Ty.holdsRef ty = false →
        tempFor width ty afterPre = .ok ((tempCode, tempDest, tempSrc), afterTemp) →
        TempSrc width ty tempDest tempSrc → tempSrc = .pair f → False := by
  intro afterPre afterTemp tempCode f noRef tempOk srcIs hs
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, hD, hS⟩ | ⟨_, _, _, hS⟩ | ⟨_, _, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  cases hty : ty with
  | unit =>
    simp only [hty, tempFor, M.pure_ok] at tempOk
    cases (Prod.mk.inj (Prod.mk.inj tempOk.1).2).2
  | scalar s =>
    simp only [hty, tempFor] at tempOk
    split at tempOk
    · obtain ⟨_, _, h1⟩ := simBind_ok tempOk
      obtain ⟨_, _, h2⟩ := simBind_ok h1.2
      obtain ⟨hT, -⟩ := M.pure_ok.1 h2.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
    · obtain ⟨_, _, h1⟩ := simBind_ok tempOk
      obtain ⟨hT, -⟩ := M.pure_ok.1 h1.2
      cases (Prod.mk.inj (Prod.mk.inj hT).2).2
  | ref _ _
  | slice _ _ => simp [hty, Lower.Ty.holdsRef] at noRef
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [hty, tempFor] at tempOk
    obtain ⟨_, _, h1⟩ := simBind_ok tempOk
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
    obtain ⟨hT, -⟩ := M.pure_ok.1 h2.2
    cases (Prod.mk.inj (Prod.mk.inj hT).2).2

/-- Wide temporary high slot cannot collide with a `.pair` destination's base slot. -/
private theorem assign_copy_wide_apart {width : Width} {run : Run width} {scope : Scope}
    {before afterPre afterTemp afterRes : Alloc} :
    ∀ {fstPlace : Flat.State width.bits} {ty : Ty} {path : Path} {tempDest : Dest} {tempSrc : Src}
      {tempCode : Flat.Stmt} {lo hi : Flat.Operand} {g : Nat},
      Allocated run scope before →
        Alloc.Grows before afterPre →
        tempFor scope.width ty afterPre = .ok ((tempCode, tempDest, tempSrc), afterTemp) →
        TempSrc scope.width ty tempDest tempSrc →
        PlaceDest run scope afterRes fstPlace ty (.pair g) path →
        tempSrc = .wide lo hi → hi ≠ .slot g := by
  intro fstPlace ty path tempDest tempSrc tempCode lo hi g allocBefore growsPre tempOk srcIs destP
    hs
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, hS⟩ | ⟨n, wide, hD, hS⟩ | ⟨_, _, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  cases hty : ty <;> simp [hty, Lower.Ty.isWide] at wide
  rename_i s
  have hlt : scope.width.bytes < s.bytes scope.width := wide
  simp only [hty, tempFor, hlt, ↓reduceIte] at tempOk
  obtain ⟨lo', a1', h1⟩ := simBind_ok tempOk
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨hi', a2', h2⟩ := simBind_ok h1.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
  obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
  cases (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  obtain ⟨_, cell, hCell⟩ := destP.home
  have head := hCell.2.1
  have gInC : g ∈ cell.slots := by
    rcases cell with ⟨_, cp, _⟩
    cases cp <;>
      simp only [Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
        Option.some.injEq] at head
    all_goals
      subst head
      simp [Cell.slots]
  have hgLt : g < before.nextSlot :=
    (allocBefore.slots g
        (List.mem_flatMap.2 ⟨cell, List.mem_of_getElem? (cellAt_index hCell.1).2, gInC⟩)).1
  have := growsPre.slots
  intro heq
  cases heq
  omega

/-- Pair-apartness obligations for copying a temporary into a ref-free place destination. -/
private theorem assign_copy_pairApart {width : Width} {run : Run width} {scope : Scope}
    {before afterPre afterTemp afterRes : Alloc} :
    ∀ {fstPlace : Flat.State width.bits} {ty : Ty} {path : Path} {tempDest placeDest : Dest}
      {tempSrc : Src} {tempCode : Flat.Stmt},
      Allocated run scope before →
        Alloc.Grows before afterPre →
        Lower.Ty.holdsRef ty = false →
        tempFor scope.width ty afterPre = .ok ((tempCode, tempDest, tempSrc), afterTemp) →
        TempSrc scope.width ty tempDest tempSrc →
        scope.width = width →
        PlaceDest run scope afterRes fstPlace ty placeDest path →
        (∀ f g, tempSrc = .pair f → placeDest = .pair g → g ≠ f + 1) ∧
          (∀ lo hi g, tempSrc = .wide lo hi → placeDest = .pair g → hi ≠ .slot g) ∧
          (∀ a o g, tempSrc = .mem a o → placeDest = .pair g → a ≠ g) := by
  intro fstPlace ty path tempDest placeDest tempSrc tempCode allocBefore growsPre noRef tempOk srcIs
    scopeW destP
  refine
    ⟨fun f _ hs _ => (assign_copy_no_pair_src noRef tempOk srcIs hs).elim, fun lo hi g hs hd =>
      assign_copy_wide_apart allocBefore growsPre tempOk srcIs (by rwa [hd] at destP) hs,
      fun a o g hs hd => ?_⟩
  rcases srcIs with ⟨_, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, hS⟩ | ⟨_, _, _, hS⟩ | ⟨t, hD, hS⟩
  all_goals
    rw [hS] at hs
    cases hs
  rw [hD, hS] at tempOk
  have fits := destP.fits
  rw [hd] at fits
  cases hty : ty with
  | scalar s =>
    simp only [hty, destFits, Lower.Ty.isWide, decide_eq_true_eq] at fits
    have hlt : scope.width.bytes < s.bytes scope.width := by
      rw [scopeW]
      exact fits
    simp only [hty, tempFor, hlt, ↓reduceIte] at tempOk
    obtain ⟨_, a1', h1⟩ := simBind_ok tempOk
    obtain ⟨_, a2', h2⟩ := simBind_ok h1.2
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 h2.2
    cases (Prod.mk.inj (Prod.mk.inj hTriple).2).2
  | _ => simp [hty, destFits, Lower.Ty.isWide, Lower.Ty.holdsRef] at fits noRef

/-- A memory-backed temporary is disjoint from the resolved place's memory home. -/
private theorem assign_copy_memApart {width : Width} {run : Run width} {scope : Scope}
    {afterTemp afterRhs afterRes : Alloc} :
    ∀ {stRhs : State} {fstHome fstRhs fstP : Flat.State width.bits} {ty : Ty} {path : Path}
      {tempDest : Dest} {tempSrc : Src} {res : Resolved},
      TempSrc scope.width ty tempDest tempSrc →
        DestOk run scope afterTemp fstHome ty tempDest →
        (∀ n ∈ destReads tempDest, fstRhs.frame.slots n = fstHome.frame.slots n) →
        OnlyFresh afterRhs fstRhs fstP →
        (∀ n ∈ srcSlots tempSrc, n < afterRhs.nextSlot) →
        Inv run scope afterRes stRhs fstP →
        PlaceDest run scope afterRes fstP ty res.loc.dest path →
        ∀ tSlot o b q,
          tempSrc = .mem tSlot o →
            res.loc.dest = .mem b q →
            (fstP.frame.slots tSlot).toNat + o + ty.size width ≤ (fstP.frame.slots b).toNat + q ∨
              (fstP.frame.slots b).toNat + q + ty.size width ≤ (fstP.frame.slots tSlot).toNat + o ∨
              (fstP.frame.slots tSlot).toNat + o = (fstP.frame.slots b).toNat + q := by
  intro stRhs fstHome fstRhs fstP ty path tempDest tempSrc res srcIs tempDestOk kept freshP
    tempBelow invP destP tSlot o b q hs hd
  rcases srcIs with ⟨hTd, hTs⟩ | ⟨_, hTd, hTs⟩ | ⟨_, hTd, hTs⟩ | ⟨_, _, hTd, hTs⟩ | ⟨_, hTd, hTs⟩
  all_goals
    rw [hTs] at hs
    cases hs
  rw [hd] at destP
  obtain ⟨addr, home', at_⟩ := destP.home.1
  have hTempDest : DestOk run scope afterTemp fstHome ty (.mem tSlot 0) := by
    rwa [hTd] at tempDestOk
  have hAp := hTempDest.freshApart home' (y := addr) ⟨Nat.le_refl _, Nat.le_refl _⟩
  rw [← kept tSlot (by simp [hTd, destReads]), ←
    freshP.slots tSlot (tempBelow tSlot (by simp [hTs, srcSlots]))] at hAp
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · omega
  · rw [← at_ pos, effectiveAddr_of_fits pos (destP.room invP pos).1] at hAp
    omega

/-- Copying the assignment's temporary into the resolved place produces `CopyStoredOut`. -/
private theorem assign_copy_temp {width : Width} {base : ExpSimCtx width} {p : Core.Place}
    {rhs : Exp}
    (before : Before base.run base.low base.chk (.assign p rhs) base.state base.flatState) :
    ∀ {l : AssignLowered} {home : Home} {ty : Ty} {val : Val} {path : Path} {stRhs : State}
      {fstHome fstRhs fstP : Flat.State width.bits},
      AssignLoweredOk base.low p rhs l →
        Lower.Ty.holdsRef ty = false →
        l.res0.ty = ty →
        l.res.ty = ty →
        HomeShape base.low.scope.width ty l.afterPre home l.tempCode l.tempDest l.afterTemp →
        TempSrc base.low.scope.width ty l.tempDest l.tempSrc →
        DestOk base.run base.low.scope l.afterTemp fstHome ty l.tempDest →
        Inv base.run base.low.scope l.afterTemp stRhs fstRhs →
        (∀ n ∈ destReads l.tempDest, fstRhs.frame.slots n = fstHome.frame.slots n) →
        (∀ cell,
          destCell fstRhs ty l.tempDest = some cell →
            Holds width (homeIn base.run base.low.scope) fstRhs cell val) →
        (ty = .unit → val = .unit) →
        OnlyFresh l.afterRhs fstRhs fstP →
        Inv base.run base.low.scope l.afterRes stRhs fstP →
        PlaceDest base.run base.low.scope l.afterRes fstP ty l.res.loc.dest path →
        ∃ fstC charged,
          CopyStoredOut base.run.flat (homeIn base.run base.low.scope) l.afterRes l.afterRes
            base.low.after ty val l.res.loc.dest l.copyCode fstP fstC charged := by
  intro l home ty val path stRhs fstHome fstRhs fstP lOk noRef r0Ty rTy shape srcIs tempDestOk
    invRhs kept holdsRhs unitImp freshP invP destP
  have g1 := grows_resolvePlace base.low.scope p base.low.before l.res0 l.afterPre lOk.r0Ok
  have tempOkT :
    tempFor base.low.scope.width ty l.afterPre =
      .ok ((l.tempCode, l.tempDest, l.tempSrc), l.afterTemp) := by
    rw [← r0Ty]
    exact lOk.tempOk
  have g3 := simGrows_lowerExp lOk.rhsOk
  have g4 := grows_resolvePlace base.low.scope p l.afterRhs l.res l.afterRes lOk.rOk
  have g5 :=
    grows_copy base.low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes l.copyCode
      base.low.after lOk.ccOk
  have ccOkW := lOk.ccOk
  rw [rTy, before.inv.scopeWidth] at ccOkW
  obtain ⟨srcR, srcIn⟩ :=
    StoreReady.tempSrc (c :=
      ⟨base.run, base.low.scope, l.afterTemp, stRhs, fstRhs, ty, l.tempDest, l.tempSrc, val⟩)
      ⟨⟨invRhs, tempDestOk.reframe kept, Nat.le_trans (g3.trans (g4.trans g5)).size before.fits⟩, by
        dsimp only
        simpa [before.inv.scopeWidth] using srcIs, fun h => by
        dsimp only at h ⊢
        rw [h] at shape
        generalize l.tempCode = tc at shape
        generalize l.afterTemp = at_ at shape
        cases shape with
        | none hUnit => exact ⟨hUnit, unitImp hUnit⟩,
        holdsRhs⟩
  dsimp only at srcR srcIn
  have tempBelow : ∀ n ∈ srcSlots l.tempSrc, n < l.afterRhs.nextSlot := fun n h =>
    Nat.lt_of_lt_of_le (tempDestOk.below n (srcIn n h)).1 g3.slots
  exact
    copy_stored_view
      ⟨base.run.flat, homeIn base.run base.low.scope, l.afterRes, base.low.after, ty, val,
        l.tempSrc, l.res.loc.dest, l.copyCode, fstP⟩
      { grows := Nat.le_refl _, holds := srcR.fresh freshP tempBelow
        srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) g4.slots
        destBelow := fun n h => (destP.below n (destReads_slots h).1).1, fits := destP.fits
        room := fun b q h pos => by
          dsimp only at h
          have dP := destP
          rw [h] at dP
          exact dP.room invP pos
        pairApart :=
          assign_copy_pairApart before.inv.allocated g1 noRef tempOkT srcIs before.inv.scopeWidth
            destP
        memApart := assign_copy_memApart srcIs tempDestOk kept freshP tempBelow invP destP } ccOkW

/-- An assignment finishes with `Unit` once its right-hand side finishes normally. -/
private theorem assign_sim_after_rhs {width : Width} {base : ExpSimCtx width} {p : Core.Place}
    {rhs : Exp}
    (before : Before base.run base.low base.chk (.assign p rhs) base.state base.flatState) :
    ∀ {l : AssignLowered} {home : Home} {ty : Ty} {tyRhs : Option Ty} {val : Val} {path : Path}
      {stRhs stOut : State} {fstHome fstRhs : Flat.State width.bits},
      AssignLoweredOk base.low p rhs l →
        Check.placeWritable base.chk.ctx p = .ok true →
        Check.placeTy base.chk.ctx p = .ok ty →
        Lower.Ty.holdsRef ty = false →
        base.chk.ty = some .unit →
        l.res0.ty = ty →
        HomeShape base.low.scope.width ty l.afterPre home l.tempCode l.tempDest l.afterTemp →
        TempSrc base.low.scope.width ty l.tempDest l.tempSrc →
        LetHome base.run base.low.scope l.afterPre l.afterTemp ⟨ty, home, true⟩ l.tempDest fstHome →
        IntoHomeNormal
          ⟨base, .assign p rhs, rhs, ⟨ty, home, true⟩, l.afterPre, l.afterTemp, l.afterRhs,
            l.tempCode, l.rhsCode, l.res.code, [l.copyCode], l.tempDest,
            ⟨base.chk.ctx, tyRhs, base.chk.loans,
              base.chk.liveAfter ++ Borrow.placeLevels base.chk.ctx p⟩,
            ⟨.normal val, stRhs⟩⟩
          fstHome fstRhs val →
        p.resolve base.run.core.width stRhs = some path →
        stRhs.set path val = some stOut →
        ∃ fuel,
          Finish base.run base.low.scope base.low.before base.chk.ty base.low.dest base.flatState
            (.value .unit stOut) (Flat.exec base.run.flat fuel base.low.code base.flatState) := by
  intro l home ty tyRhs val path stRhs stOut fstHome fstRhs lOk writable typedP noRef chkUnit r0Ty
    shape srcIs temp norm resolved setOk
  have g1 := grows_resolvePlace base.low.scope p base.low.before l.res0 _ lOk.r0Ok
  have g2 := grows_tempFor base.low.scope.width ty l.afterPre _ _ (by simpa [r0Ty] using lOk.tempOk)
  have g3 := simGrows_lowerExp lOk.rhsOk
  have g4 := grows_resolvePlace base.low.scope p l.afterRhs l.res _ lOk.rOk
  have g5 :=
    grows_copy base.low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes _ _ lOk.ccOk
  have invR' := norm.inv.realloc (before.inv.allocated.grow (g1.trans (g2.trans g3)))
  have hPlace :=
    resolvePlace_found (c := ⟨base.run, base.low.scope, l.afterRhs, stRhs, fstRhs⟩) invR'
      before.agrees p
      ⟨lOk.rOk, typedP, by simpa [before.inv.scopeWidth, before.inv.runOk.coreWidth] using resolved⟩
  obtain ⟨fstP, found⟩ := hPlace.found
  have invP' := (found.fresh.inv invR').realloc ((found.fresh.inv invR').allocated.grow g4)
  have destP : PlaceDest base.run base.low.scope l.afterRes fstP ty l.res.loc.dest path := by
    have hD :=
      LocAt.placeDest (c := ⟨base.run, base.low.scope, l.afterRes, stRhs, fstP⟩) invP' found.at_
        found.below (hPlace.writable writable) (by simpa [hPlace.ty] using noRef)
    rwa [hPlace.ty] at hD
  obtain ⟨fstC, charged, copyOut⟩ :=
    assign_copy_temp before lOk noRef r0Ty hPlace.ty shape srcIs temp.dest norm.inv norm.kept
      norm.holds norm.unitImp found.fresh invP' destP
  obtain ⟨st3', set, invC⟩ := stored_place invP' destP copyOut.stored norm.unitImp
  rw [setOk, Option.some.injEq] at set
  subst set
  have keepsAll : Keeps base.run base.low.scope base.low.before none .none base.flatState fstC :=
    (norm.keeps.then (found.fresh.mono (g1.trans (g2.trans g3)).slots).keeps).trans
      (Keeps.ofPlace (c := ⟨base.run, base.low.scope, l.afterRes, stRhs, fstP⟩) invP'
        (copyOut.stored.keeps fun n h => (destP.below n (destReads_slots h).1).1) destP)
      (g1.trans (g2.trans (g3.trans g4))) (by simp [destReads])
  obtain ⟨-, fuel, ex⟩ :=
    norm.cont (Reaches.seqs_cons (ss := [l.copyCode]) found.reach copyOut.reach).ends
  refine ⟨fuel, ?_⟩
  rw [ex, chkUnit]
  have invPaid :=
    (invC.realloc before.inv.allocated).withCost (cost := fstC.cost + charged)
      (by
        have := copyOut.workLe
        have := g5.work
        have := before.workFits
        have slack := norm.slack
        simp only [copyOut.stored.cost, found.fresh.cost, State.set_steps setOk] at slack ⊢
        omega)
  exact
    finish_unit (c :=
      ⟨base.run, base.low.scope, base.low.before, stOut, base.flatState,
        { fstC with cost := fstC.cost + charged }, base.low.dest⟩)
      invPaid ⟨keepsAll.slots, keepsAll.bytes⟩ (before.dest .unit chkUnit)

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
public theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk st fst out before eval
  obtain ⟨l, lOk⟩ := lowered_assign before.lowered
  have hTyA := typed_assign before.typed
  obtain ⟨t, tyR, hTyped⟩ := hTyA.2
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, hBorrowR⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using borrowed)
  have g1 := grows_resolvePlace low.scope p low.before l.res0 l.afterPre lOk.r0Ok
  have r0Ty := resolvePlace_ty before.agrees p lOk.r0Ok hTyped.place
  have g3 := simGrows_lowerExp lOk.rhsOk
  have g4 := grows_resolvePlace low.scope p l.afterRhs l.res l.afterRes lOk.rOk
  have g5 := grows_copy low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes _ _ lOk.ccOk
  obtain ⟨home, shape, srcIs⟩ :=
    tempFor_shape ⟨l.tempCode, l.tempDest, l.tempSrc, l.afterTemp⟩
      (by simpa [r0Ty] using lOk.tempOk)
  simp only [Exp.eval] at eval
  cases evalR : rhs.eval run.core st.tick with
  | none => simp [evalR] at eval
  | some
    outR =>
    obtain ⟨fstH, hOut⟩ :=
      Before.intoHome (c :=
        ⟨⟨run, low, chk, st, fst⟩, .assign p rhs, rhs, ⟨t, home, true⟩, l.afterPre, l.afterTemp,
          l.afterRhs, l.tempCode, l.rhsCode, l.res.code, [l.copyCode], l.tempDest,
          ⟨chk.ctx, tyR, chk.loans, chk.liveAfter ++ Borrow.placeLevels chk.ctx p⟩, outR⟩)
        ⟨before, g1, shape, Nat.le_trans (g3.trans (g4.trans g5)).size before.fits, lOk.codeEq,
          fun t' ht => (hTyped.someImp t' ht).1, fun fstH inv dest =>
          { lowered := lOk.rhsOk, fits := Nat.le_trans (g4.trans g5).size before.fits,
            typed := hTyped.rhs, workFits := Nat.le_trans (g4.trans g5).work before.workFits,
            borrowed := ⟨_, hBorrowR.1⟩, agrees := before.agrees,
            callees := before.callees.mono (by sites_within), inv, dest,
            sound := fun visit mem =>
              before.sound visit
                (by
                  rw [Borrow.NoAlias.visits.eq_def]
                  exact List.mem_cons_of_mem _ mem) },
          simRhs, evalR⟩
    rw [evalR] at eval
    obtain ⟨signal, stR⟩ := outR
    cases signal with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval
      rw [← eval]
      exact hOut.stops (by simp)
    | normal v =>
      obtain ⟨fstR, norm⟩ := hOut.normal v rfl
      cases hres : p.resolve run.core.width stR with
      | none => simp [hres] at eval
      | some path =>
        cases hset : stR.set path v with
        | none => simp [hres, hset] at eval
        | some st3 =>
          simp only [hres, hset, Option.map_some, Option.some.injEq] at eval
          subst eval
          exact
            assign_sim_after_rhs (base := ⟨run, low, chk, st, fst⟩) before lOk hTyA.1 hTyped.place
              hTyped.noRef (hTyped.someImp t norm.tyEq).2 r0Ty shape srcIs hOut.home norm hres hset

end Millipede.Lower.Sim
