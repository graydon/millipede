module

public import Millipede.Compile.LowerSimPlace
import Millipede.Compile.LowerSimFn
import Millipede.Meta.ProofTactics

/-!
# The simulation of an assignment

`lower` runs an assignment's right side into a temporary of the place's type, then resolves the
place and copies the temporary there, so the Flat code resolves the place where Core does, after
the right side. `assign_sim` follows these parts: the right side's `ExpSim` with the temporary as
a fresh destination, `resolvePlace_found` in the state after it, `LocAt.toPlaceDest`,
`copy_stored_view`, and `stored_place`, which sets the place in Core as `State.set` does.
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
          ⟨some _, hPt.1, hr, hTyR.1, nofun, fun _ hEq => ⟨(Option.some.inj hEq).symm, rest'.symm⟩⟩
      · simp [eq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest'
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-! ## Places as destinations -/

/-- Context for weakening `Keeps` across a writable ref-free place destination. This is data. -/
private structure PlaceKeepsCtx (width : Width) where
  /-- invariant state context before the store -/
  invCtx : InvStateCtx width
  /-- Flat state after the store -/
  fstAfter : Flat.State width.bits
  /-- stored value type -/
  ty : Ty
  /-- destination representing the place -/
  dest : Dest
  /-- Core path of the place -/
  path : Path

/-- A `.pair` destination for a writable ref-free place owns both slots in a writable non-ref
scope cell, so `n ∈ destWrites c.dest` contradicts `frozen`. -/
private theorem placeDest_pair_not_frozen {width : Width} {c : PlaceKeepsCtx width} {n : Nat}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (ok :
      PlaceDest c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.flatState c.ty c.dest c.path)
    (frozen :
      ∀ cell ∈ cellsOf c.invCtx.run c.invCtx.scope,
        n ∈ cell.slots → cell.isRef = true ∨ cell.writable = false) :
    match c.dest with
    | .pair m => n ∈ destWrites (.pair m) → False
    | _ => True := by
  cases hd : c.dest with
  | none
  | slot _
  | mem _ _
  | wide _ _ => trivial
  | pair m =>
    intro hn
    rw [hd] at ok
    have noRef := ok.noRef
    have fits := ok.fits
    obtain ⟨_, cell, hCell⟩ := ok.home
    obtain ⟨hCellAt, hHead, hTail⟩ := hCell
    obtain ⟨hCellTy, hWr⟩ := hTail
    obtain ⟨_, idx⟩ := cellAt_index hCellAt
    have hbd :
      (cellsOf c.invCtx.run c.invCtx.scope).length - 1 - c.path.root <
        c.invCtx.state.cells.length := by
      have := inv.cells.1
      omega
    have hholds := inv.cells.2 _ _ _ idx (List.getElem?_eq_getElem hbd)
    have hwide : Lower.Ty.isWide width cell.ty = true := by
      rw [hCellTy]
      cases hty : c.ty <;> simp [hty, destFits, Lower.Ty.holdsRef, Lower.Ty.isWide] at fits noRef ⊢
      exact fits
    have isPair : cell.place = .pair m := by
      rcases cell with ⟨cty', cp, _⟩
      dsimp only at hwide hHead hholds
      cases cp with
      | pair p =>
        simp only [Cell.slots, List.head?_cons, Option.some.injEq] at hHead
        rw [hHead]
      | slot p =>
        cases cty' with
        | scalar s =>
          simp only [Lower.Ty.isWide, decide_eq_true_eq] at hwide
          obtain ⟨hAdm, hW⟩ := hholds
          obtain ⟨_, hword, -⟩ := hW
          cases hval :
              c.invCtx.state.cells[(cellsOf c.invCtx.run c.invCtx.scope).length - 1 -
                  c.path.root]'hbd <;>
            simp [hval, Ty.admits, wordOf] at hAdm hword
          obtain ⟨rfl, -⟩ := hAdm
          omega
        | _ => simp [Lower.Ty.isWide] at hwide
      | mem _
      | none => simp only [Cell.slots, List.head?_nil, reduceCtorEq] at hHead
    have inCell : n ∈ cell.slots := by
      simp only [destWrites, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> simp [Cell.slots, isPair]
    rcases frozen cell (List.mem_of_getElem? idx) inCell with r | r
    · cases hty : c.ty <;> simp [hty, Cell.isRef, hCellTy, Lower.Ty.holdsRef] at r noRef
    · simp [hWr] at r

/-- Storing at a writable reference-free place's home satisfies the general term `Keeps`
condition. -/
private theorem Keeps.ofPlace {width : Width} {c : PlaceKeepsCtx width}
    (inv : Inv c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.state c.invCtx.flatState)
    (h :
      Keeps c.invCtx.run c.invCtx.scope c.invCtx.alloc (some c.ty) c.dest c.invCtx.flatState
        c.fstAfter)
    (ok :
      PlaceDest c.invCtx.run c.invCtx.scope c.invCtx.alloc c.invCtx.flatState c.ty c.dest c.path) :
    Keeps c.invCtx.run c.invCtx.scope c.invCtx.alloc none .none c.invCtx.flatState c.fstAfter
    where
  slots n lt cells _ :=
    h.slots n lt cells fun hn => by
      have noRef := ok.noRef
      cases hd : c.dest with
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
        obtain ⟨hCellAt, hHead, hTail⟩ := hCell
        have inC : n ∈ cell.slots := by
          cases hp : cell.place <;>
            simp only [hp, Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
              Option.some.injEq] at hHead
          all_goals
            subst hHead
            simp [Cell.slots, hp]
        rcases cells cell (List.mem_of_getElem? (cellAt_index hCellAt).2) inC with r | r
        · cases hty : c.ty <;> simp [hty, Cell.isRef, hTail.1, Lower.Ty.holdsRef] at r noRef
        · simp [hTail.2] at r
      | pair m =>
        have hNot := placeDest_pair_not_frozen inv ok cells
        rw [hd] at hNot hn
        exact hNot hn
  bytes a lo hi cells _ :=
    h.bytes a lo hi cells fun t cell ht hc s hs => by
      cases ht
      cases hd : c.dest <;> rw [hd] at hc ok <;>
        simp only [destCell, reduceCtorEq, Option.some.injEq] at hc <;>
        subst hc <;>
        simp only [Cell.span, reduceCtorEq, Option.some.injEq] at hs
      obtain ⟨addr, home, at_⟩ := ok.home.1
      subst hs
      rcases Nat.eq_zero_or_pos (c.ty.size width) with zero | pos
      · simp [Span.contains, zero]
      obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell home
      obtain ⟨lo', hi'⟩ := selAddr_within width c.path.sel ty₀ base addr c.ty cellAndSel.2
      have hOut := cells _ (List.mem_of_getElem? (cellAt_index cellAndSel.1).2) _ rfl
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt] at hOut ⊢
      rw [at_ pos]
      intro le
      have := hOut (by omega)
      omega

/-- Setting a value at a path keeps the steps. -/
private theorem State.set_steps {st st' : State} {path : Path} {v : Val}
    (h : st.set path v = some st') : st'.steps = st.steps := by
  unfold State.set at h
  split at h <;> (try split at h) <;> cases h
  rfl

/-! ## Unpacking and simulating assignments -/

/-- Unpacked components and lowering equations of an assignment expression. This is a mix of
lowered code pieces, allocators, and proof evidence. -/
private structure AssignLowered (low : Lowered) (p : Core.Place) (rhs : Exp) where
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
  /-- pre-resolution succeeds -/
  r0Ok : resolvePlace low.scope p low.before = .ok (res0, afterPre)
  /-- `tempFor` allocates the temporary -/
  tempOk : tempFor low.scope.width res0.ty afterPre = .ok ((tempCode, tempDest, tempSrc), afterTemp)
  /-- right-hand side lowers into `tempDest` -/
  rhsOk : lowerExp low.scope rhs tempDest afterTemp = .ok (rhsCode, afterRhs)
  /-- post-right-hand-side place resolution succeeds -/
  rOk : resolvePlace low.scope p afterRhs = .ok (res, afterRes)
  /-- copy from temporary to place lowers -/
  ccOk : copy low.scope.width res.ty tempSrc res.loc.dest afterRes = .ok (copyCode, low.after)
  /-- enclosing code sequences tick, temp setup, rhs, place resolution, and copy -/
  codeEq : low.code = seqs [.tick 1, tempCode, rhsCode, res.code, copyCode]

/-- Allocator growth across the pre-resolution of the assignment place. -/
private theorem AssignLowered.g1 {low : Lowered} {p : Core.Place} {rhs : Exp}
    (l : AssignLowered low p rhs) : Alloc.Grows low.before l.afterPre :=
  grows_resolvePlace low.scope p low.before l.res0 l.afterPre l.r0Ok

/-- Allocator growth across the post-right-hand-side resolution of the assignment place. -/
private theorem AssignLowered.g4 {low : Lowered} {p : Core.Place} {rhs : Exp}
    (l : AssignLowered low p rhs) : Alloc.Grows l.afterRhs l.afterRes :=
  grows_resolvePlace low.scope p l.afterRhs l.res l.afterRes l.rOk

/-- Allocator growth across the final copy from the temporary to the assignment place. -/
private theorem AssignLowered.g5 {low : Lowered} {p : Core.Place} {rhs : Exp}
    (l : AssignLowered low p rhs) : Alloc.Grows l.afterRes low.after :=
  grows_copy low.scope.width l.res.ty l.tempSrc l.res.loc.dest l.afterRes l.copyCode low.after
    l.ccOk

/-- Lowering `.assign p rhs` decomposes into `AssignLowered`. -/
private theorem lowered_assign {low : Lowered} {p : Core.Place} {rhs : Exp}
    (h : lowerExp low.scope (.assign p rhs) low.dest low.before = .ok (low.code, low.after)) :
    Nonempty (AssignLowered low p rhs) := by
  rw [lowerExp_assign] at h
  obtain ⟨r0, afterPre, h1⟩ := simBind_ok h
  obtain ⟨tmp, afterTemp, h2⟩ := simBind_ok h1.2
  obtain ⟨tempCode, tempDest, tempSrc⟩ := tmp
  obtain ⟨rhsCode, afterRhs, h3⟩ := simBind_ok h2.2
  obtain ⟨r, afterRes, h4⟩ := simBind_ok h3.2
  obtain ⟨cc, afterCopy, h5⟩ := simBind_ok h4.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 h5.2
  exact
    ⟨⟨r0, afterPre, tempCode, tempDest, tempSrc, afterTemp, rhsCode, afterRhs, r, afterRes, cc,
        h1.1, h2.1, h3.1, h4.1, h5.1, codeEq.symm⟩⟩

/-- Structural apartness facts for the temporary source allocated by `tempFor` on a
reference-free type. This is proof-only evidence. -/
private structure TempSrcApart (w : Width) (ty : Ty) (a : Alloc) (src : Src) : Prop where
  /-- the temporary source is never a `.pair` -/
  noPair : ∀ f, src ≠ .pair f
  /-- a `.wide` temporary's high operand is `a.nextSlot + 1` -/
  wideHi : ∀ lo hi, src = .wide lo hi → hi = .slot (a.nextSlot + 1)
  /-- a `.mem` temporary only arises when `ty` does not fit in a `.pair` destination -/
  memNoPair : ∀ t o g, src = .mem t o → destFits w ty (.pair g) = false

/-- Proves `TempSrcApart` for the temporary source allocated by `tempFor` on a reference-free
type. -/
private theorem tempFor_src_apart {w : Width} {ty : Ty} {a : Alloc}
    {r : BindRes (Flat.Stmt × Dest × Src)} (hNoRef : Lower.Ty.holdsRef ty = false)
    (hTemp : tempFor w ty a = .ok (r.val, r.mid)) : TempSrcApart w ty a r.val.2.2 := by
  cases ty with
  | unit =>
    obtain ⟨hV, -⟩ := M.pure_ok.1 (by simpa only [tempFor] using hTemp)
    exact ⟨by simp [← hV], by simp [← hV], by simp [← hV]⟩
  | ref _ _
  | slice _ _ => simp [Lower.Ty.holdsRef] at hNoRef
  | scalar s =>
    simp only [tempFor] at hTemp
    split at hTemp
    · obtain ⟨_, a1, h1⟩ := simBind_ok hTemp
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
      obtain ⟨_, a2, h2⟩ := simBind_ok h1.2
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
      obtain ⟨hV, -⟩ := M.pure_ok.1 h2.2
      exact ⟨by simp [← hV], by simp [← hV], by simp [← hV]⟩
    · obtain ⟨_, a1, h1⟩ := simBind_ok hTemp
      obtain ⟨hV, -⟩ := M.pure_ok.1 h1.2
      exact ⟨by simp [← hV], by simp [← hV], by simp [← hV]⟩
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [tempFor] at hTemp
    obtain ⟨_, _, h1⟩ := simBind_ok hTemp
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
    obtain ⟨hV, -⟩ := M.pure_ok.1 h2.2
    exact ⟨by simp [← hV], by simp [← hV], by simp [← hV, destFits, Lower.Ty.isWide]⟩

/-- Context and proof obligations for finishing an assignment once its right-hand side finishes
normally. This is a mix of simulation states, lowered code pieces, and proof evidence. -/
private structure AssignAfterRhs (width : Width) where
  /-- shared expression simulation context for the enclosing assignment -/
  base : ExpSimCtx width
  /-- Core state after the right-hand side -/
  stRhs : State
  /-- Core state after writing the place -/
  stOut : State
  /-- Flat state after temporary address setup -/
  fstHome : Flat.State width.bits
  /-- Flat state after the right-hand side -/
  fstRhs : Flat.State width.bits
  /-- assigned place -/
  place : Core.Place
  /-- resolved Core path -/
  path : Path
  /-- right-hand side expression -/
  rhs : Exp
  /-- place type -/
  ty : Ty
  /-- checked type of the right-hand side -/
  tyRhs : Option Ty
  /-- value computed by the right-hand side -/
  val : Val
  /-- unpacked assignment lowering -/
  lowParts : AssignLowered base.low place rhs
  /-- temporary home -/
  home : Home
  /-- pre-state invariant for the assignment -/
  before : Before base.run base.low base.chk (.assign place rhs) base.state base.flatState
  /-- place is writable -/
  writable : Check.placeWritable base.chk.ctx place = .ok true
  /-- place has type `ty` -/
  typedP : Check.placeTy base.chk.ctx place = .ok ty
  /-- place type holds no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- assignment checked type is `some .unit` -/
  chkUnit : base.chk.ty = some .unit
  /-- pre-resolution type equals `ty` -/
  r0Ty : lowParts.res0.ty = ty
  /-- temporary home shape -/
  shape :
    HomeShape base.low.scope.width ty lowParts.afterPre home lowParts.tempCode lowParts.tempDest
      lowParts.afterTemp
  /-- temporary source matches destination -/
  srcIs : TempSrc base.low.scope.width ty lowParts.tempDest lowParts.tempSrc
  /-- temporary home witness -/
  temp :
    LetHome base.run base.low.scope lowParts.afterPre lowParts.afterTemp ⟨ty, home, true⟩
      lowParts.tempDest fstHome
  /-- normal-exit witness from `Before.intoHome` -/
  norm :
    IntoHomeNormal
      ⟨base, .assign place rhs, rhs, ⟨ty, home, true⟩, lowParts.afterPre, lowParts.afterTemp,
        lowParts.afterRhs, lowParts.tempCode, lowParts.rhsCode, lowParts.res.code,
        [lowParts.copyCode], lowParts.tempDest,
        ⟨base.chk.ctx, tyRhs, base.chk.loans,
          base.chk.liveAfter ++ Borrow.placeLevels base.chk.ctx place⟩,
        ⟨.normal val, stRhs⟩⟩
      fstHome fstRhs val
  /-- place resolves to `path` in `stRhs` -/
  resolved : place.resolve base.run.core.width stRhs = some path
  /-- setting `path` to `val` produces `stOut` -/
  setOk : stRhs.set path val = some stOut

/-- Proof obligations for `assign_copy_temp`. This is proof-only evidence. -/
private structure AssignCopyReady {width : Width} (c : AssignAfterRhs width)
    (fstP : Flat.State width.bits) : Prop where
  /-- resolved place type equals `c.ty` -/
  rTy : c.lowParts.res.ty = c.ty
  /-- place resolution found `fstP` -/
  found :
    PlaceFound c.base.run c.base.low.scope c.lowParts.afterRhs c.lowParts.afterRes c.lowParts.res
      c.fstRhs fstP c.path
  /-- state invariant at `fstP` -/
  invP : Inv c.base.run c.base.low.scope c.lowParts.afterRes c.stRhs fstP
  /-- resolved location stands for `c.path` -/
  destP :
    PlaceDest c.base.run c.base.low.scope c.lowParts.afterRes fstP c.ty c.lowParts.res.loc.dest
      c.path

/-- A memory-backed temporary is disjoint from the resolved place's memory home. -/
private theorem assign_copy_memApart {width : Width} {c : AssignAfterRhs width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP)
    (tempBelow : ∀ n ∈ srcSlots c.lowParts.tempSrc, n < c.lowParts.afterRhs.nextSlot) :
    ∀ tSlot o b q,
      c.lowParts.tempSrc = .mem tSlot o →
        c.lowParts.res.loc.dest = .mem b q →
        (fstP.frame.slots tSlot).toNat + o + c.ty.size width ≤ (fstP.frame.slots b).toNat + q ∨
          (fstP.frame.slots b).toNat + q + c.ty.size width ≤ (fstP.frame.slots tSlot).toNat + o ∨
          (fstP.frame.slots tSlot).toNat + o = (fstP.frame.slots b).toNat + q := by
  intro tSlot o b q hs hd
  rcases c.srcIs with ⟨_, hTs⟩ | ⟨_, _, hTs⟩ | ⟨_, _, hTs⟩ | ⟨_, _, hRest⟩ | ⟨_, hTd, hTs⟩
  · simp [hTs] at hs
  · simp [hTs] at hs
  · simp [hTs] at hs
  · simp [hRest.2] at hs
  rw [hTs] at hs
  cases hs
  have dP := ok.destP
  rw [hd] at dP
  obtain ⟨addr, home', at_⟩ := dP.home.1
  have hAp :=
    (by simpa [hTd] using c.temp.dest :
          DestOk c.base.run c.base.low.scope c.lowParts.afterTemp c.fstHome c.ty
            (.mem tSlot 0)).freshApart
      home' (y := addr) ⟨Nat.le_refl _, Nat.le_refl _⟩
  rw [← c.norm.kept tSlot (by simp [hTd, destReads]), ←
    ok.found.fresh.slots tSlot (tempBelow tSlot (by simp [hTs, srcSlots]))] at hAp
  rcases Nat.eq_zero_or_pos (c.ty.size width) with zero | pos
  · omega
  · rw [← at_ pos, effectiveAddr_of_fits pos (dP.room ok.invP pos).1] at hAp
    omega

/-- Pair-apartness obligations for copying an assignment's temporary into its place destination. -/
private theorem assign_copy_pairApart {width : Width} {c : AssignAfterRhs width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP)
    (g1 : Alloc.Grows c.base.low.before c.lowParts.afterPre) :
    (∀ f g, c.lowParts.tempSrc = .pair f → c.lowParts.res.loc.dest = .pair g → g ≠ f + 1) ∧
      (∀ lo hi g,
        c.lowParts.tempSrc = .wide lo hi → c.lowParts.res.loc.dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, c.lowParts.tempSrc = .mem a o → c.lowParts.res.loc.dest = .pair g → a ≠ g) := by
  have hTemp := c.lowParts.tempOk
  rw [c.before.inv.scopeWidth, c.r0Ty] at hTemp
  have apart := tempFor_src_apart (r := ⟨_, c.lowParts.afterTemp⟩) c.noRef hTemp
  refine ⟨fun f _ hs _ => (apart.noPair f hs).elim, fun lo hi g hs hd => ?_, fun a o g hs hd => ?_⟩
  · have hHi := apart.wideHi lo hi hs
    have dP := ok.destP
    rw [hd] at dP
    obtain ⟨_, cell, hCell⟩ := dP.home
    obtain ⟨hCellAt, hHead, -⟩ := hCell
    have gInC : g ∈ cell.slots := by
      rcases cell with ⟨_, cp, _⟩
      cases cp <;>
        simp only [Cell.slots, List.head?_cons, List.head?_nil, reduceCtorEq,
          Option.some.injEq] at hHead
      all_goals
        subst hHead
        simp [Cell.slots]
    have hgLt :=
      (c.before.inv.allocated.slots g
          (List.mem_flatMap.2 ⟨cell, List.mem_of_getElem? (cellAt_index hCellAt).2, gInC⟩)).1
    have := g1.slots
    intro heq
    rw [hHi] at heq
    cases heq
    omega
  · have fits := ok.destP.fits
    rw [hd, apart.memNoPair a o g hs] at fits
    cases fits

/-- A `HomeShape` with `.none` destination implies the type is `.unit`. -/
private theorem HomeShape.none_ty {width : Width} {ty : Ty} {a a' : Alloc} {h : Home}
    {code : Flat.Stmt} (sh : HomeShape width ty a h code .none a') : ty = .unit := by
  cases sh with
  | none hUnit => exact hUnit

/-- Copying the assignment's temporary into the resolved place produces `CopyStoredOut`. -/
private theorem assign_copy_temp {width : Width} {c : AssignAfterRhs width}
    {fstP : Flat.State width.bits} (ok : AssignCopyReady c fstP) :
    ∃ fstC charged,
      CopyStoredOut c.base.run.flat (homeIn c.base.run c.base.low.scope) c.lowParts.afterRes
        c.lowParts.afterRes c.base.low.after c.ty c.val c.lowParts.res.loc.dest c.lowParts.copyCode
        fstP fstC charged := by
  let b := c.base
  let l := c.lowParts
  have g3 := simGrows_lowerExp l.rhsOk
  have ccOkW := l.ccOk
  rw [ok.rTy, c.before.inv.scopeWidth] at ccOkW
  obtain ⟨srcR, srcIn⟩ :=
    StoreReady.tempSrc (c :=
      ⟨b.run, b.low.scope, l.afterTemp, c.stRhs, c.fstRhs, c.ty, l.tempDest, l.tempSrc, c.val⟩)
      ⟨⟨c.norm.inv,
          DestOk.reframe (d := ⟨b.run, b.low.scope, l.afterTemp, c.fstHome, c.ty, l.tempDest⟩)
            c.temp.dest c.norm.kept,
          Nat.le_trans (g3.trans (l.g4.trans l.g5)).size c.before.fits⟩,
        by simpa [c.before.inv.scopeWidth] using c.srcIs, fun h => by
        dsimp only at h
        have hUnit := HomeShape.none_ty (by simpa [l, h] using c.shape)
        exact ⟨hUnit, c.norm.unitImp hUnit⟩, c.norm.holds⟩
  dsimp only at srcR srcIn
  have tempBelow : ∀ n ∈ srcSlots l.tempSrc, n < l.afterRhs.nextSlot := fun n h =>
    Nat.lt_of_lt_of_le (c.temp.dest.below n (srcIn n h)).1 g3.slots
  exact
    copy_stored_view
      ⟨b.run.flat, homeIn b.run b.low.scope, l.afterRes, b.low.after, c.ty, c.val, l.tempSrc,
        l.res.loc.dest, l.copyCode, fstP⟩
      { grows := Nat.le_refl _, holds := srcR.fresh ok.found.fresh tempBelow
        srcBelow := fun n h => Nat.lt_of_lt_of_le (tempBelow n h) l.g4.slots
        destBelow := fun n h => (ok.destP.below n (destReads_slots h).1).1, fits := ok.destP.fits
        room := fun _ _ h pos => by
          dsimp only at h
          have dP := ok.destP
          rw [h] at dP
          exact dP.room ok.invP pos
        pairApart := assign_copy_pairApart ok l.g1
        memApart := assign_copy_memApart ok tempBelow } ccOkW

/-- An assignment finishes with `Unit` once its right-hand side finishes normally. -/
private theorem assign_sim_after_rhs {width : Width} (c : AssignAfterRhs width) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState (.value .unit c.stOut)
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  let b := c.base
  let l := c.lowParts
  have g2 :=
    grows_tempFor b.low.scope.width c.ty l.afterPre _ _ (by simpa [b, l, c.r0Ty] using l.tempOk)
  have g123 := l.g1.trans (g2.trans (simGrows_lowerExp l.rhsOk))
  have invR' := c.norm.inv.realloc (c.before.inv.allocated.grow g123)
  have hPlace :=
    resolvePlace_found (c := ⟨b.run, b.low.scope, l.afterRhs, c.stRhs, c.fstRhs⟩) invR'
      c.before.agrees c.place
      ⟨l.rOk, c.typedP, by
        simpa [b, c.before.inv.scopeWidth, c.before.inv.runOk.coreWidth] using c.resolved⟩
  obtain ⟨fstP, found⟩ := hPlace.found
  have invP' := (found.fresh.inv invR').realloc ((found.fresh.inv invR').allocated.grow l.g4)
  have destP : PlaceDest b.run b.low.scope l.afterRes fstP c.ty l.res.loc.dest c.path := by
    have hD :=
      LocAt.toPlaceDest (c := ⟨b.run, b.low.scope, l.afterRes, c.stRhs, fstP⟩) (p :=
        ⟨l.res.ty, c.path, l.res.loc⟩)
        ⟨invP', found.at_, found.below, hPlace.writable c.writable, by
          simpa [l, hPlace.ty] using c.noRef⟩
    rwa [hPlace.ty] at hD
  obtain ⟨fstC, charged, copyOut⟩ := assign_copy_temp ⟨hPlace.ty, found, invP', destP⟩
  obtain ⟨st3', set, invC⟩ := stored_place invP' destP copyOut.stored c.norm.unitImp
  rw [c.setOk, Option.some.injEq] at set
  subst set
  have keepsAll : Keeps b.run b.low.scope b.low.before none .none b.flatState fstC :=
    (Keeps.then (env := ⟨b.run, b.low.scope, b.low.before⟩) c.norm.keeps
          (found.fresh.mono g123.slots).keeps).trans
      (Keeps.ofPlace (c :=
        ⟨⟨b.run, b.low.scope, l.afterRes, c.stRhs, fstP⟩, fstC, c.ty, l.res.loc.dest, c.path⟩) invP'
        (copyOut.stored.keeps fun n h => (destP.below n (destReads_slots h).1).1) destP)
      (g123.trans l.g4) (by simp [destReads])
  obtain ⟨-, fuel, ex⟩ :=
    c.norm.cont (Reaches.seqs_cons (ss := [l.copyCode]) found.reach copyOut.reach).ends
  refine ⟨fuel, ?_⟩
  rw [ex, c.chkUnit]
  have invPaid :=
    (invC.realloc c.before.inv.allocated).withCost (cost := fstC.cost + charged)
      (by
        have := copyOut.workLe
        have := l.g5.work
        have := c.before.workFits
        have slack := c.norm.slack
        simp only [copyOut.stored.cost, found.fresh.cost, State.set_steps c.setOk] at slack ⊢
        omega)
  exact
    finish_unit (c :=
      ⟨b.run, b.low.scope, b.low.before, c.stOut, b.flatState,
        { fstC with cost := fstC.cost + charged }, b.low.dest⟩)
      invPaid ⟨keepsAll.slots, keepsAll.bytes⟩ (c.before.dest .unit c.chkUnit)

/-- An assignment simulates when its right side does. The right side runs into a temporary, a
fresh destination as a `let`'s home; when it finishes normally, the place is resolved in the
state after it, the temporary is copied to the place's home, and the place holds the value as
`State.set` says. A right side that does not finish normally ends the assignment the same way. -/
public theorem assign_sim (width : Width) (p : Core.Place) (rhs : Exp) (simRhs : ExpSim width rhs) :
    ExpSim width (.assign p rhs) := by
  intro run low chk st fst out before eval
  obtain ⟨l⟩ := lowered_assign before.lowered
  have hTyA := typed_assign before.typed
  obtain ⟨t, tyR, hTyped⟩ := hTyA.2
  obtain ⟨_, borrowed⟩ := before.borrowed
  obtain ⟨_, hBorrowR⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using borrowed)
  have r0Ty := resolvePlace_ty before.agrees p l.r0Ok hTyped.place
  have g3 := simGrows_lowerExp l.rhsOk
  obtain ⟨home, shape, srcIs⟩ :=
    tempFor_shape ⟨l.tempCode, l.tempDest, l.tempSrc, l.afterTemp⟩ (by simpa [r0Ty] using l.tempOk)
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
        ⟨before, l.g1, shape, Nat.le_trans (g3.trans (l.g4.trans l.g5)).size before.fits, l.codeEq,
          fun t' ht => (hTyped.someImp t' ht).1, fun fstH inv dest =>
          { lowered := l.rhsOk, fits := Nat.le_trans (l.g4.trans l.g5).size before.fits,
            typed := hTyped.rhs, workFits := Nat.le_trans (l.g4.trans l.g5).work before.workFits,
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
            assign_sim_after_rhs
              ⟨⟨run, low, chk, st, fst⟩, stR, st3, fstH, fstR, p, path, rhs, t, tyR, v, l, home,
                before, hTyA.1, hTyped.place, hTyped.noRef, (hTyped.someImp t norm.tyEq).2, r0Ty,
                shape, srcIs, hOut.home, norm, hres, hset⟩

end Millipede.Lower.Sim
