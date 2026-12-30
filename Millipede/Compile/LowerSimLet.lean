module

public import Millipede.Compile.LowerSimLoop
import Millipede.Meta.ProofTactics

/-!
# The simulation of a `let`

`letIn_sim` proves that a `let` simulates when its bound term and its body do. Its value holds
no reference to its variable, which `Before.sound` gives at the `let`'s own visit, from the borrow
variable for the body, and `LetBound.body` drops it from the body's finish.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {nv : Var} {dest : Dest}
  {fst₀ fst fstB : Flat.State width.bits}

/-! ## Monadic unpacking -/

/-- A successful monadic bind in `M` yields an intermediate value, allocator state, and proofs for
both steps. -/
private theorem letBind_ok {α β : Type} {step : M α} {cont : α → M β} {before after : Alloc}
    {result : β} (h : (step >>= cont) before = .ok (result, after)) :
    ∃ value mid, step before = .ok (value, mid) ∧ cont value mid = .ok (result, after) :=
  M.bind_ok.1 h

/-- A successful `freshSlot` bind passes `before.nextSlot` and the incremented allocator to the
continuation. -/
private theorem letFresh_bind_ok {α : Type} {cont : Nat → M α} {before after : Alloc} {result : α}
    (h : (freshSlot >>= cont) before = .ok (result, after)) :
    cont before.nextSlot { before with nextSlot := before.nextSlot + 1 } = .ok (result, after) := by
  obtain ⟨slot, mid, hstep⟩ := M.bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hstep.1
  exact hstep.2

/-- A successful `Except.bind` yields an intermediate value and proofs for both steps. -/
private theorem letExBind_ok {ε α β : Type} {step : Except ε α} {cont : α → Except ε β} {result : β}
    (h : (step >>= cont) = .ok result) : ∃ value, step = .ok value ∧ cont value = .ok result :=
  except_bind_ok.1 h

/-! ## The lowered `let` -/

/-- Typing outcome of a `let` expression. This is proof-only evidence. -/
public structure TypedLet (ctx : Check.Ctx) (ty : Ty) (bound body : Exp) (t tyBound : Option Ty) :
    Prop where
  /-- bound term has type `tyBound` -/
  bound : Check.typeOf ctx bound = .ok tyBound
  /-- diverging bound term makes the whole `let` diverge -/
  noneImp : tyBound = none → t = none
  /-- normally typed bound term matches `ty` and the body has type `t` -/
  someImp : ∀ tb, tyBound = some tb → tb = ty ∧ Check.typeOf (ctx.push ty .local) body = .ok t

/-- How the type checker sees a `let`: the bound term's type, which is the variable's whenever it
is some type, and the body's type in the context with the variable, which is the `let`'s. -/
public theorem typed_let {ctx : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf ctx (.letIn ty bound body) = .ok t) :
    ∃ tyBound, TypedLet ctx ty bound body t tyBound := by
  simp only [Check.typeOf] at h
  (split at h <;> (try split at h)) <;>
    simp only [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, reduceCtorEq] at h
  cases ht : Check.typeOf ctx bound <;> rw [ht] at h
  · simp only [reduceCtorEq] at h
  · refine ⟨_, ht, fun hb => ?_, fun tb hb => ?_⟩
    · subst hb
      simpa [pure, Except.pure] using h.symm
    · subst hb
      dsimp only at h
      split at h
      · exact ⟨beq_iff_eq.1 ‹_›, h⟩
      · cases h

/-! ## The new variable's home -/

/-- The homes `homeFor` and `homeDest` give a variable of type `ty`: nowhere for `Unit`, a new
slot for a word, two new slots for a slice, or new bytes of the data block whose address the
code puts in a new slot. This is proof-only evidence. -/
public inductive HomeShape (width : Width) (ty : Ty) (alloc : Alloc) :
    Home → Flat.Stmt → Dest → Alloc → Prop where
  /-- a variable of `Unit` lives nowhere -/
  | none : ty = .unit → HomeShape width ty alloc .none .skip .none alloc
  /-- a word lives in a new slot -/
  |
  slot :
    Ty.isWord width ty = true →
      Ty.isWide width ty = false →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.slot alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 1 }
  /-- a wide scalar lives in two new slots -/
  |
  wide :
    Ty.isWide width ty = true →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.pair alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 2 }
  /-- a slice lives in two new slots -/
  |
  pair (exclusive : Bool) (elem : Ty) :
    ty = .slice exclusive elem →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.pair alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 2 }
  /-- anything else but a slice lives in new bytes of the data block -/
  |
  frame (off : Nat) (a : Alloc) :
    (∀ e x, ty ≠ .slice e x) →
      ty ≠ .unit →
      allocData width ty alloc = .ok (off, a) →
      HomeShape width ty alloc (.frame off) (.frameAddr a.nextSlot off) (.mem a.nextSlot 0)
        { a with nextSlot := a.nextSlot + 1 }

/-- Inputs for classifying a lowered home and its destination. This is data. -/
private structure HomeDestQuery where
  /-- target machine width -/
  width : Width
  /-- variable type -/
  ty : Ty
  /-- allocator before `homeFor` -/
  alloc : Alloc
  /-- allocator after `homeFor` -/
  allocHome : Alloc
  /-- allocator after `homeDest` -/
  allocDest : Alloc
  /-- lowered variable home -/
  home : Home
  /-- statement computing the home address -/
  homeCode : Flat.Stmt
  /-- destination produced by `homeDest` -/
  homeDest : Dest

/-- Frame allocation metadata for a data-block variable home. This is data. -/
private structure FrameHomeSpec where
  /-- byte offset allocated in the data block -/
  off : Nat
  /-- allocator state after `allocData` -/
  allocOut : Alloc

/-- Premises for a data-block frame home allocated by `allocData`. This is proof-only evidence. -/
private structure FrameHomeIn (width : Width) (ty : Ty) (alloc : Alloc) (spec : FrameHomeSpec) :
    Prop where
  /-- type is not a slice -/
  notSlice : ∀ e x, ty ≠ .slice e x
  /-- type is not `Unit` -/
  notUnit : ty ≠ .unit
  /-- `allocData` placed the variable at `spec.off` -/
  allocOk : allocData width ty alloc = .ok (spec.off, spec.allocOut)

/-- A `.frame off` home lowered by `homeDest` produces a `HomeShape.frame`. -/
private theorem homeDest_frame_shape (query : HomeDestQuery) {off : Nat}
    (inp : FrameHomeIn query.width query.ty query.alloc ⟨off, query.allocHome⟩)
    (destOk :
      Lower.homeDest query.width query.ty (.frame off) query.allocHome =
        .ok ((query.homeCode, query.homeDest), query.allocDest)) :
    HomeShape query.width query.ty query.alloc (.frame off) query.homeCode query.homeDest
      query.allocDest := by
  simp only [Lower.homeDest] at destOk
  have hPure := letFresh_bind_ok destOk
  obtain ⟨hPair, hAlloc⟩ := M.pure_ok.1 hPure
  obtain ⟨hCode, hDest⟩ := Prod.mk.inj hPair
  rw [← hCode, ← hDest, ← hAlloc]
  exact .frame off query.allocHome inp.notSlice inp.notUnit inp.allocOk

/-- A non-borrowed scalar home produces `HomeShape.wide` or `HomeShape.slot`. -/
private theorem homeShape_scalar_unborrowed (query : HomeDestQuery) {s : Core.Scalar}
    (homeOk : homeFor query.width (.scalar s) false query.alloc = .ok (query.home, query.allocHome))
    (destOk :
      Lower.homeDest query.width (.scalar s) query.home query.allocHome =
        .ok ((query.homeCode, query.homeDest), query.allocDest)) :
    HomeShape query.width (.scalar s) query.alloc query.home query.homeCode query.homeDest
      query.allocDest := by
  simp only [homeFor, Bool.false_eq_true, ↓reduceIte] at homeOk
  by_cases hw : query.width.bytes < s.bytes query.width
  · simp only [hw, ↓reduceIte] at homeOk
    have hPure := letFresh_bind_ok (letFresh_bind_ok homeOk)
    obtain ⟨hHome, hAlloc1⟩ := M.pure_ok.1 hPure
    have hwide : Ty.isWide query.width (.scalar s) = true := by simpa [Ty.isWide] using hw
    rw [← hHome] at destOk ⊢
    rw [← hAlloc1] at destOk
    simp only [Lower.homeDest, hwide, ↓reduceIte] at destOk
    obtain ⟨hPair, hAlloc2⟩ := M.pure_ok.1 destOk
    obtain ⟨hCode, hDest⟩ := Prod.mk.inj hPair
    rw [← hCode, ← hDest, ← hAlloc2]
    exact HomeShape.wide hwide
  · simp only [hw, ↓reduceIte] at homeOk
    have hPure := letFresh_bind_ok homeOk
    obtain ⟨hHome, hAlloc1⟩ := M.pure_ok.1 hPure
    have hnot : Ty.isWide query.width (.scalar s) = false := by simpa [Ty.isWide] using hw
    rw [← hHome] at destOk ⊢
    rw [← hAlloc1] at destOk
    simp only [Lower.homeDest, hnot, Bool.false_eq_true, ↓reduceIte] at destOk
    obtain ⟨hPair, hAlloc2⟩ := M.pure_ok.1 destOk
    obtain ⟨hCode, hDest⟩ := Prod.mk.inj hPair
    rw [← hCode, ← hDest, ← hAlloc2]
    exact HomeShape.slot (by simpa [Ty.isWord] using hw) hnot

/-- `homeFor` and `homeDest` give one of the homes `HomeShape` lists. -/
-- readability-allow: binders (public LowerSimLet API called by LowerCtExpr)
public theorem homeShape {width : Width} {ty : Ty} {borrowed : Bool} {alloc a₁ a₂ : Alloc}
    {home : Home} {hc : Flat.Stmt} {hd : Dest}
    (homeOk : homeFor width ty borrowed alloc = .ok (home, a₁))
    (destOk : Lower.homeDest width ty home a₁ = .ok ((hc, hd), a₂)) :
    HomeShape width ty alloc home hc hd a₂ := by
  cases ty with
  | scalar s =>
    cases borrowed with
    | true =>
      simp only [homeFor, ↓reduceIte] at homeOk
      obtain ⟨off, aOff, hData⟩ := letBind_ok homeOk
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hData.2
      exact
        homeDest_frame_shape ⟨width, .scalar s, alloc, aOff, a₂, .frame off, hc, hd⟩
          ⟨by simp, by simp, hData.1⟩ destOk
    | false =>
      exact
        homeShape_scalar_unborrowed ⟨width, .scalar s, alloc, a₁, a₂, home, hc, hd⟩ homeOk destOk
  | unit =>
    simp only [homeFor] at homeOk
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 homeOk
    simp only [Lower.homeDest] at destOk
    obtain ⟨hPair, rfl⟩ := M.pure_ok.1 destOk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    exact .none rfl
  | ref exclusive inner =>
    simp only [homeFor] at homeOk
    cases borrowed with
    | true =>
      simp only [↓reduceIte] at homeOk
      obtain ⟨off, aOff, hData⟩ := letBind_ok homeOk
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hData.2
      exact
        homeDest_frame_shape ⟨width, .ref exclusive inner, alloc, aOff, a₂, .frame off, hc, hd⟩
          ⟨by simp, by simp, hData.1⟩ destOk
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at homeOk
      have hPure := letFresh_bind_ok homeOk
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPure
      simp only [Lower.homeDest, Ty.isWide, Bool.false_eq_true, ↓reduceIte] at destOk
      obtain ⟨hPair, rfl⟩ := M.pure_ok.1 destOk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
      exact .slot (by simp [Ty.isWord]) (by simp [Ty.isWide])
  | slice exclusive elem =>
    simp only [homeFor] at homeOk
    have hPure := letFresh_bind_ok (letFresh_bind_ok homeOk)
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hPure
    simp only [Lower.homeDest] at destOk
    obtain ⟨hPair, rfl⟩ := M.pure_ok.1 destOk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    exact .pair exclusive elem rfl
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [homeFor] at homeOk
    obtain ⟨off, aOff, hData⟩ := letBind_ok homeOk
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hData.2
    exact
      homeDest_frame_shape ⟨width, _, alloc, aOff, a₂, .frame off, hc, hd⟩
        ⟨by simp, by simp, hData.1⟩ destOk

/-- What a new variable's home gives, once the code that computes its destination's address has
run to `fst`: the destination is fresh storage for a value of the variable's type, a value held
there is held by the variable's cell as long as the address slot is kept, the home is a
`FreshHome` from `alloc` to any later allocation state that fits, and the destination's storage
lies above `alloc`. This is proof-only evidence. -/
public structure LetHome {width : Width} (run : Run width) (scope : Scope) (alloc a₂ : Alloc)
    (nv : Var) (hd : Dest) (fst : Flat.State width.bits) : Prop where
  /-- the destination is fresh storage for the variable's value -/
  dest : DestOk run scope a₂ fst nv.ty hd
  /-- a value held at the destination is held by the variable's cell -/
  holds :
    ∀ (homeOf : Path → Option PathHome) (fstB : Flat.State width.bits) (v : Val),
      (∀ n ∈ destReads hd, fstB.frame.slots n = fst.frame.slots n) →
        (nv.ty = .unit → v = .unit) →
        (∀ cell, destCell fstB nv.ty hd = some cell → Holds width homeOf fstB cell v) →
        Holds width homeOf fstB (varCell width run.dataAddr nv) v
  /-- the home is new storage -/
  fresh : ∀ a₃, Alloc.Grows a₂ a₃ → a₃.dataMax ≤ run.dataBytes → FreshHome run alloc a₃ nv
  /-- the destination's slots are new -/
  slotsAbove : ∀ n ∈ destSlots hd, alloc.nextSlot ≤ n
  /-- the destination's bytes are new -/
  bytesAbove :
    ∀ cell,
      destCell fst nv.ty hd = some cell →
        ∀ s, cell.span width = some s → 0 < s.len → run.dataAddr + alloc.dataTop ≤ s.addr

/-- Freshness and `LetHome` invariants established together after running a variable's home
address code. This is proof-only evidence. -/
public structure LetHomeFresh {width : Width} (run : Run width) (scope : Scope) (alloc a₂ : Alloc)
    (nv : Var) (hd : Dest) (fst fst' : Flat.State width.bits) : Prop where
  /-- only temporaries above `alloc` changed -/
  fresh : OnlyFresh alloc fst fst'
  /-- the new variable's home satisfies `LetHome` -/
  home : LetHome run scope alloc a₂ nv hd fst'

/-- Every slot at or above `alloc.nextSlot` is disjoint from every scope cell and hidden slot. -/
private theorem inv_newSlot {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst)
    {n : Nat} (le : alloc.nextSlot ≤ n) :
    (∀ cell ∈ cellsOf run scope, n ∉ cell.slots) ∧ n ∉ hiddenSlots scope :=
  ⟨fun cell hc hn => by
    have := (inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1
    omega, fun hn => by
    have := inv.allocated.hidden n hn
    omega⟩

/-- Every slot of `.slot nextSlot` lies at or above `nextSlot`. -/
private theorem destSlots_slot_ge {nextSlot n : Nat} (hn : n ∈ destSlots (.slot nextSlot)) :
    nextSlot ≤ n := by
  simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

/-- Every slot of `.pair nextSlot` lies at or above `nextSlot`. -/
private theorem destSlots_pair_ge {nextSlot n : Nat} (hn : n ∈ destSlots (.pair nextSlot)) :
    nextSlot ≤ n := by
  simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
  omega

/-- `LetHome` for a single-word slot home. -/
private theorem letHome_slot {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst)
    (homeEq : nv.home = .slot alloc.nextSlot) (hword : Ty.isWord width nv.ty = true)
    (hnot : Ty.isWide width nv.ty = false) :
    LetHome run scope alloc { alloc with nextSlot := alloc.nextSlot + 1 } nv (.slot alloc.nextSlot)
      fst
    where
  dest :=
    ⟨fun n hn =>
      ⟨by
        simp [destSlots] at hn ⊢
        omega, (inv_newSlot inv (destSlots_slot_ge hn)).2⟩,
      by simpa only [destFits] using hword,
      ⟨fun n hn => (inv_newSlot inv (destSlots_slot_ge hn)).1, by simp [destCell, Cell.span]⟩, by
      simp⟩
  holds homeOf fstB val _ _ h := by
    have hcell := h ⟨nv.ty, .slot alloc.nextSlot, true⟩ rfl
    cases hty : nv.ty <;> simp only [hty, Ty.isWord, Bool.false_eq_true] at hword
    all_goals
      simp only [hty] at hnot
      simp only [varCell, homeEq, hty, hnot, Bool.false_eq_true, ↓reduceIte, Holds] at hcell ⊢
      exact hcell
  fresh a₃ grows fitsAll := by
    have hslots : alloc.nextSlot + 1 ≤ a₃.nextSlot := grows.slots
    refine
      ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll, fun n hn =>
        ?_, by simp [homeEq]⟩
    cases hty : nv.ty <;> simp only [hty, Ty.isWord, Bool.false_eq_true] at hword
    all_goals
      simp only [hty] at hnot
      simp only [varCell, homeEq, hty, hnot, Bool.false_eq_true, ↓reduceIte, Cell.slots,
        List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
  slotsAbove := by simp [destSlots]
  bytesAbove := by simp [destCell, Cell.span]

/-- `LetHome` for a wide scalar home occupying two consecutive slots. -/
private theorem letHome_wide {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst)
    (homeEq : nv.home = .slot alloc.nextSlot) (hwide : Ty.isWide width nv.ty = true) :
    LetHome run scope alloc { alloc with nextSlot := alloc.nextSlot + 2 } nv (.pair alloc.nextSlot)
      fst
    where
  dest :=
    ⟨fun n hn =>
      ⟨by
        simp [destSlots] at hn ⊢
        omega, (inv_newSlot inv (destSlots_pair_ge hn)).2⟩,
      by
      cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
      simpa [destFits, hty, Ty.isWide] using hwide,
      ⟨fun n hn => (inv_newSlot inv (destSlots_pair_ge hn)).1, by simp [destCell, Cell.span]⟩, by
      simp⟩
  holds homeOf fstB val _ _ h := by
    have h' := h ⟨nv.ty, .pair alloc.nextSlot, true⟩ rfl
    cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
    simpa [varCell, homeEq, hty, Ty.isWide, hwide, Holds] using h'
  fresh a₃ grows fitsAll := by
    have hslots : alloc.nextSlot + 2 ≤ a₃.nextSlot := grows.slots
    refine
      ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll, fun n hn =>
        ?_, by simp [homeEq]⟩
    cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
    simp only [varCell, homeEq, hty, Ty.isWide, hwide, ↓reduceIte, Cell.slots, List.mem_cons,
      List.not_mem_nil, or_false] at hn
    omega
  slotsAbove := by simp [destSlots]
  bytesAbove := by simp [destCell, Cell.span]

/-- `LetHome` for a slice pair home occupying two consecutive slots. -/
private theorem letHome_pair {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst)
    (homeEq : nv.home = .slot alloc.nextSlot)
    (heq : ∃ exclusive elem, nv.ty = .slice exclusive elem) :
    LetHome run scope alloc { alloc with nextSlot := alloc.nextSlot + 2 } nv (.pair alloc.nextSlot)
      fst
    where
  dest :=
    ⟨fun n hn =>
      ⟨by
        simp [destSlots] at hn ⊢
        omega, (inv_newSlot inv (destSlots_pair_ge hn)).2⟩,
      by
      obtain ⟨_, _, hSlice⟩ := heq
      rw [hSlice]
      rfl, ⟨fun n hn => (inv_newSlot inv (destSlots_pair_ge hn)).1, by simp [destCell, Cell.span]⟩,
      by simp⟩
  holds homeOf fstB val _ _ h := by
    obtain ⟨_, _, hSlice⟩ := heq
    have h' := h ⟨nv.ty, .pair alloc.nextSlot, true⟩ rfl
    simp only [varCell, homeEq, hSlice, Ty.isWide, Bool.false_eq_true, ↓reduceIte, Holds] at h' ⊢
    exact h'
  fresh a₃ grows fitsAll := by
    obtain ⟨_, _, hSlice⟩ := heq
    have hslots : alloc.nextSlot + 2 ≤ a₃.nextSlot := grows.slots
    exact
      ⟨⟨by omega, grows.top, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll, fun n hn =>
        by
        simp [varCell, homeEq, hSlice, Cell.slots] at hn
        omega, by simp [homeEq]⟩
  slotsAbove := by simp [destSlots]
  bytesAbove := by simp [destCell, Cell.span]

/-- Context for proving `letHome` on a frame-allocated variable. This is proof-only evidence. -/
private structure FrameHomeReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst : Flat.State width.bits) (nv : Var) (spec : FrameHomeSpec) : Prop where
  /-- state invariant holds before allocation -/
  inv : Inv run scope alloc st fst
  /-- variable home is `.frame spec.off` -/
  homeEq : nv.home = .frame spec.off
  /-- allocation evidence -/
  inp : FrameHomeIn width nv.ty alloc spec
  /-- allocated frame fits in `run.dataBytes` -/
  fits :
    ({ spec.allocOut with nextSlot := spec.allocOut.nextSlot + 1 } : Alloc).dataMax ≤ run.dataBytes

/-- `DestOk` for a frame-allocated home whose address was stored in `spec.allocOut.nextSlot`. -/
private theorem letHome_frame_dest {alloc : Alloc} {st : State} {spec : FrameHomeSpec}
    (ready : FrameHomeReady run scope alloc st fst nv spec)
    (apart :
      ∀ c ∈ cellsOf run scope,
        ∀ s,
          c.span width = some s →
            Span.disjoint ⟨run.dataAddr + spec.off, nv.ty.size width, nv.writable⟩ s = true) :
    DestOk run scope { spec.allocOut with nextSlot := spec.allocOut.nextSlot + 1 }
      { fst with
        frame :=
          fst.frame.set spec.allocOut.nextSlot
            (BitVec.ofNat width.bits (fst.frame.dataAddr + spec.off)) }
      nv.ty (.mem spec.allocOut.nextSlot 0) := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok ready.inp.allocOk
  have growsA := grows_allocData width nv.ty alloc spec.off spec.allocOut ready.inp.allocOk
  have dataTop : spec.allocOut.dataTop ≤ spec.allocOut.dataMax := growsA.fit ready.inv.allocated.top
  have dataMax : spec.allocOut.dataMax ≤ run.dataBytes := ready.fits
  have blockEnd := ready.inv.runOk.blockEnd
  have dataAddr := ready.inv.dataAddr
  have below : run.dataAddr + spec.off + nv.ty.size width ≤ 2 ^ width.bits := by omega
  have tFresh := inv_newSlot ready.inv (by omega : alloc.nextSlot ≤ spec.allocOut.nextSlot)
  have addrVal :
    0 < nv.ty.size width →
      BitVec.toNat
          ((fst.frame.set spec.allocOut.nextSlot
                (BitVec.ofNat width.bits (fst.frame.dataAddr + spec.off))).slots
            spec.allocOut.nextSlot) =
        run.dataAddr + spec.off :=
    fun pos => by
    simp [dataAddr, Nat.mod_eq_of_lt (show run.dataAddr + spec.off < 2 ^ width.bits by omega)]
  have hiBound :
    run.dataAddr + spec.off + nv.ty.size width ≤
      run.dataAddr +
        ({ spec.allocOut with nextSlot := spec.allocOut.nextSlot + 1 } : Alloc).dataTop := by
    dsimp only
    omega
  refine
    ⟨by simpa [destSlots] using tFresh.2, by
      cases hty : nv.ty <;> simp only [destFits] <;>
        first
        | rfl
        | exact absurd hty ready.inp.notUnit
        | exact absurd hty (ready.inp.notSlice _ _),
      ⟨by simpa [destSlots] using tFresh.1, fun cell hc s hs pos => by
        cases hc
        cases hs
        dsimp only at pos
        rw [effectiveAddr_ofNat (base := run.dataAddr + spec.off) (by omega) (addrVal pos)]
        refine ⟨by simp, hiBound, by simpa [Span.disjoint] using apart⟩⟩,
      fun a' o hd pos => by
      cases hd
      rw [addrVal pos]
      omega⟩

/-- A frame-allocated variable home stays fresh for any later allocator `a₃`. -/
private theorem letHome_frame_fresh {alloc a₃ : Alloc} {st : State} {spec : FrameHomeSpec}
    (ready : FrameHomeReady run scope alloc st fst nv spec)
    (grows : Alloc.Grows { spec.allocOut with nextSlot := spec.allocOut.nextSlot + 1 } a₃)
    (fitsAll : a₃.dataMax ≤ run.dataBytes) : FreshHome run alloc a₃ nv := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok ready.inp.allocOk
  have growsA := grows_allocData width nv.ty alloc spec.off spec.allocOut ready.inp.allocOk
  have vc :
    varCell width run.dataAddr nv = ⟨nv.ty, .mem (run.dataAddr + spec.off), nv.writable⟩ := by
    simp [varCell, ready.homeEq]
  have hSlots := grows.slots
  have hTop := grows.top
  dsimp only at hSlots hTop
  exact
    ⟨growsA.trans ⟨by omega, hTop, grows.size, grows.fit, grows.align, grows.work⟩, fitsAll, by
      simp [vc, Cell.slots], fun off' h => by
      simp only [ready.homeEq, Home.frame.injEq] at h
      omega⟩

/-- `letHome` for a variable placed in the data block via `allocData`. -/
private theorem letHome_frame {alloc : Alloc} {st : State} {spec : FrameHomeSpec}
    (ready : FrameHomeReady run scope alloc st fst nv spec) :
    ∃ fst',
      Reaches run.flat (.frameAddr spec.allocOut.nextSlot spec.off) fst fst' ∧
        LetHomeFresh run scope alloc { spec.allocOut with nextSlot := spec.allocOut.nextSlot + 1 }
          nv (.mem spec.allocOut.nextSlot 0) fst fst' := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok ready.inp.allocOk
  have growsA := grows_allocData width nv.ty alloc spec.off spec.allocOut ready.inp.allocOk
  have dataTop : spec.allocOut.dataTop ≤ spec.allocOut.dataMax := growsA.fit ready.inv.allocated.top
  have dataMax : spec.allocOut.dataMax ≤ run.dataBytes := ready.fits
  have blockEnd := ready.inv.runOk.blockEnd
  have dataAddr := ready.inv.dataAddr
  have below : run.dataAddr + spec.off + nv.ty.size width ≤ 2 ^ width.bits := by omega
  have vc :
    varCell width run.dataAddr nv = ⟨nv.ty, .mem (run.dataAddr + spec.off), nv.writable⟩ := by
    simp [varCell, ready.homeEq]
  let fst' : Flat.State width.bits :=
    { fst with
      frame :=
        fst.frame.set spec.allocOut.nextSlot
          (BitVec.ofNat width.bits (fst.frame.dataAddr + spec.off)) }
  have eff :
    ∀ fstB : Flat.State width.bits,
      fstB.frame.slots spec.allocOut.nextSlot = fst'.frame.slots spec.allocOut.nextSlot →
        0 < nv.ty.size width →
        effectiveAddr (fstB.frame.slots spec.allocOut.nextSlot) 0 = run.dataAddr + spec.off :=
    fun fstB same pos => by
    rw [same]
    exact
      effectiveAddr_ofNat (base := run.dataAddr + spec.off) (by omega)
        (by
          simp [fst', dataAddr,
            Nat.mod_eq_of_lt (show run.dataAddr + spec.off < 2 ^ width.bits by omega)])
  have span :=
    (letHome_frame_fresh ready (Alloc.Grows.refl _) ready.fits).span ready.inv (s :=
      ⟨run.dataAddr + spec.off, nv.ty.size width, nv.writable⟩)
      (by
        rw [vc]
        rfl)
  refine
    ⟨fst', Reaches.frameAddr fst spec.allocOut.nextSlot spec.off, OnlyFresh.set (by omega) _,
      { dest := letHome_frame_dest ready span.1
        holds := fun homeOf fstB v same _ h => by
          rw [vc]
          obtain ⟨bytes, enc, read⟩ := h _ rfl
          refine ⟨bytes, enc, ?_⟩
          have len := Ty.encodeIn_length width homeOf nv.ty v bytes enc
          by_cases pos : 0 < nv.ty.size width
          · rwa [eff fstB (same spec.allocOut.nextSlot (by simp [destReads])) pos] at read
          · rw [show bytes.length = 0 by omega] at read ⊢
            simpa [Memory.readBytes] using read
        fresh := fun a₃ g fa => letHome_frame_fresh ready g fa
        slotsAbove := by
          simp [destSlots]
          omega
        bytesAbove := fun cell hc s hs pos => by
          cases hc
          cases hs
          rw [eff fst' rfl pos]
          simp only
          omega }⟩

/-- A home in slots or nowhere: its code does nothing, and a home in the data block: its code puts
the address of the home's bytes in a new slot. Either way the home is a `LetHome`. -/
-- readability-allow: binders (public LowerSimLet API called by LowerCt, LowerCtExpr)
public theorem letHome {alloc : Alloc} {st : State} (inv : Inv run scope alloc st fst)
    {hc : Flat.Stmt} {hd : Dest} {a₂ : Alloc}
    (shape : HomeShape scope.width nv.ty alloc nv.home hc hd a₂)
    (fits : a₂.dataMax ≤ run.dataBytes) :
    ∃ fst', Reaches run.flat hc fst fst' ∧ LetHomeFresh run scope alloc a₂ nv hd fst fst' := by
  generalize homeEq : nv.home = home at shape
  rw [inv.scopeWidth] at shape
  cases shape with
  | none unit =>
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        { dest := ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩
          holds := fun homeOf fstB val _ isUnit _ => by
            simp only [varCell, homeEq, Holds]
            exact ⟨unit, isUnit unit⟩
          fresh := fun _ grows fitsAll =>
            ⟨grows, fitsAll, by simp [varCell, homeEq, Cell.slots], by simp [homeEq]⟩
          slotsAbove := by simp [destSlots]
          bytesAbove := by simp [destCell] }⟩
  | slot hword hnot =>
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, letHome_slot inv homeEq hword hnot⟩
  | wide hwide => exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, letHome_wide inv homeEq hwide⟩
  | pair ex elem heq =>
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, letHome_pair inv homeEq ⟨ex, elem, heq⟩⟩
  | frame off a notSlice notUnit alloc' =>
    exact letHome_frame (spec := ⟨off, a⟩) ⟨inv, homeEq, ⟨notSlice, notUnit, alloc'⟩, fits⟩

/-! ## Moving between the scopes of a `let` -/

/-- What a term that writes a fresh destination above `a` leaves alone, from a later allocation
state, it leaves alone as a term that writes no destination, from `a`. -/
public theorem Keeps.fromFresh {a b : Alloc} {ty : Option Ty}
    (h : Keeps run scope b ty dest fst₀ fst) (grows : Alloc.Grows a b)
    (slots : ∀ n ∈ destSlots dest, a.nextSlot ≤ n)
    (bytes :
      ∀ t cell,
        ty = some t →
          destCell fst₀ t dest = some cell →
          ∀ s, cell.span width = some s → 0 < s.len → run.dataAddr + a.dataTop ≤ s.addr) :
    Keeps run scope a none .none fst₀ fst
    where
  slots n below cells _ :=
    h.slots n (Nat.lt_of_lt_of_le below grows.slots) cells fun hn => by
      have :=
        slots n
          (by
            cases dest <;>
              simp only [destWrites, destSlots, List.mem_cons, List.not_mem_nil] at hn ⊢ <;>
              exact hn)
      omega
  bytes addr lo hi cells _ :=
    h.bytes addr lo (Nat.lt_of_lt_of_le hi (Nat.add_le_add_left grows.top _)) cells
      fun t' cell ht hc s hs => by
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt]
      by_cases pos : 0 < s.len
      · have := bytes t' cell ht hc s hs pos
        omega
      · omega

/-- Pushing a variable onto the scope preserves `Keeps`. -/
private theorem Keeps.push {a : Alloc} {ty : Option Ty} (h : Keeps run scope a ty dest fst₀ fst) :
    Keeps run (scope.push nv) a ty dest fst₀ fst
    where
  slots n below cells :=
    h.slots n below fun c hc =>
      cells c
        (by
          rw [cellsOf_push]
          exact List.mem_cons_of_mem _ hc)
  bytes addr lo hi cells :=
    h.bytes addr lo hi fun c hc =>
      cells c
        (by
          rw [cellsOf_push]
          exact List.mem_cons_of_mem _ hc)

/-- A destination fresh relative to `scope` stays fresh when pushing a variable with `FreshHome`. -/
public theorem DestOk.push {a b : Alloc} {ty : Ty} (h : DestOk run scope a fst ty dest)
    (home : FreshHome run a b nv) : DestOk run (scope.push nv) a fst ty dest
    where
  below := h.below
  fits := h.fits
  noWrap := h.noWrap
  fresh := by
    obtain ⟨freeSlots, freeBytes⟩ := h.fresh
    simp only [cellsOf_push, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun n hn => ⟨fun inCell => ?_, freeSlots n hn⟩, fun cell hc s hs pos => ?_⟩
    · have := (home.slots n inCell).1
      have := (h.below n hn).1
      omega
    obtain ⟨lo, hi, apart⟩ := freeBytes cell hc s hs pos
    refine ⟨lo, hi, fun t ht => ?_, apart⟩
    obtain ⟨off, hh, rfl⟩ := varCell_span ht
    have := (home.bytes off hh).1
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-! ## Leaving a `let` -/

/-- What the body of a `let`, or an arm of a `match`, starts from once the code before it, from
the state `fst` to the body's `fstB`, has put the value `v` in its variable's new home: that code
kept what every term keeps, the cells lie in storage allocated before it, the variable's storage
is new, the states are related, and the variable's cell holds `v`. This is proof-only evidence. -/
public structure LetBound {width : Width} (run : Run width) (scope : Scope) (before inBody : Alloc)
    (nv : Var) (st : State) (v : Val) (fst fstB : Flat.State width.bits) : Prop where
  /-- the code kept what every term keeps -/
  keeps : Keeps run scope before none .none fst fstB
  /-- the cells lie in storage allocated before the `let` -/
  allocated : Allocated run scope before
  /-- the variable's storage is new -/
  fresh : FreshHome run before inBody nv
  /-- the states are related -/
  inv : Inv run scope before st fstB
  /-- the variable's cell holds the value -/
  holds : Holds width (homeIn run scope) fstB (varCell width run.dataAddr nv) v

/-- Data identifying a `let` body or `match` arm run in a scope extended by one bound variable.
This is data. -/
public structure LetBodyCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- outer lowering scope -/
  scope : Scope
  /-- allocator state before the enclosing term -/
  before : Alloc
  /-- allocator state when entering the body -/
  inBody : Alloc
  /-- allocator state after the body -/
  after : Alloc
  /-- newly bound variable -/
  var : Var
  /-- destination of the enclosing term -/
  dest : Dest
  /-- Core state before pushing the bound value -/
  st : State
  /-- bound Core value -/
  val : Val
  /-- Flat state before the enclosing term -/
  fst : Flat.State width.bits
  /-- Flat state at entry to the body -/
  fstB : Flat.State width.bits
  /-- body Core expression -/
  exp : Exp
  /-- lowered body statement -/
  code : Flat.Stmt
  /-- outer checked metadata -/
  chk : Checked
  /-- body checked metadata -/
  chkB : Checked
  /-- Core outcome of the body -/
  out : Core.Outcome

/-- Proof obligations for running a `let` body or `match` arm via `LetBound.body`. This is
proof-only evidence. -/
public structure LetBodyReady {width : Width} (c : LetBodyCtx width) : Prop where
  /-- pre-body binding invariant -/
  bound : LetBound c.run c.scope c.before c.inBody c.var c.st c.val c.fst c.fstB
  /-- body simulation hypothesis -/
  sim : ExpSim width c.exp
  /-- every visit of the body is sound -/
  sound :
    ∀ visit ∈ Borrow.NoAlias.visits c.run.core c.exp (c.st.push c.val),
      VisitOk width c.run.core visit
  /-- constructor building `Before` for the body from its pushed `Inv` and `DestOk` -/
  mkBefore :
    Inv c.run (c.scope.push c.var) c.inBody (c.st.push c.val) c.fstB →
      (∀ t, c.chkB.ty = some t → DestOk c.run (c.scope.push c.var) c.inBody c.fstB t c.dest) →
      Before c.run ⟨c.scope.push c.var, c.dest, c.inBody, c.after, c.code⟩ c.chkB c.exp
        (c.st.push c.val) c.fstB
  /-- outer destination is valid for the outer checked type -/
  destOk : ∀ t, c.chk.ty = some t → DestOk c.run c.scope c.before c.fst t c.dest
  /-- body checked type implies outer checked type -/
  same : ∀ t, c.chkB.ty = some t → c.chk.ty = some t
  /-- normal body result holds no reference to the bound variable -/
  escape :
    ∀ v',
      c.out.signal = .normal v' →
        Borrow.NoAlias.pointsBelow (cellsOf c.run c.scope).length v' = true
  /-- body evaluates to `c.out` -/
  eval : c.exp.eval c.run.core (c.st.push c.val) = some c.out

/-- The body of a `let` or an arm of a `match`, run in the scope with its variable by `Inv.push`,
finishes as the term around it once the variable is dropped, when its value holds no reference to
the variable. -/
public theorem LetBound.body {c : LetBodyCtx width} (ready : LetBodyReady c) :
    ∃ fuel,
      Finish c.run c.scope c.before c.chk.ty c.dest c.fst c.out.pop
        (Flat.exec c.run.flat fuel c.code c.fstB) := by
  have b := ready.bound
  have destBody := fun t ht =>
    ((ready.destOk t (ready.same t ht)).push b.fresh).keep b.keeps.push b.fresh.grows
  have down := ((Bool.and_eq_true _ _).mp (ready.sound _ (visits_self _ _ _)).1).1
  obtain ⟨fuel, fin⟩ :=
    ready.sim c.run _ c.chkB _ c.fstB c.out
      (ready.mkBefore (b.inv.push b.fresh b.holds down) fun t ht => (destBody t ht).1) ready.eval
  refine ⟨fuel, Finish.retype ?_ ready.same⟩
  have keeps :
    ∀ {fstE : Flat.State width.bits},
      Keeps c.run (c.scope.push c.var) c.inBody c.chkB.ty c.dest c.fstB fstE →
        Keeps c.run c.scope c.before c.chkB.ty c.dest c.fst fstE :=
    fun k =>
    b.keeps.trans
      (keeps_pop (p := ⟨c.run, c.scope, c.before, c.inBody, c.var, c.chkB.ty, c.dest⟩) k b.fresh)
      (Alloc.Grows.refl _) fun t ht => (destBody t ht).2
  have popInv :
    ∀ {st : State} {fstE : Flat.State width.bits},
      Inv c.run (c.scope.push c.var) c.inBody st fstE → Inv c.run c.scope c.before st.pop fstE :=
    fun inv => inv.pop.realloc b.allocated
  generalize Flat.exec c.run.flat fuel c.code c.fstB = o at fin
  match o, fin with
  | .normal fstE, ⟨k, rest⟩ =>
    refine ⟨keeps k, ?_⟩
    revert rest
    simp only [Outcome.pop]
    cases signal : c.out.signal with
    | normal v =>
      rintro ⟨tyOk, inv, holds⟩
      exact
        ⟨tyOk, popInv inv, fun t cell ht hc =>
          (holds t cell ht hc).congrHome
            (fun path lt => by simp only [homeIn, cellsOf_push, pathHome_cons _ lt])
            (ready.escape v signal)⟩
    | _ => exact id
  | .branch depth fstE, ⟨k, signal, inv⟩ => exact ⟨keeps k, signal, popInv inv⟩
  | .ret vals fstE, ⟨v, signal, returns, inv⟩ => exact ⟨v, signal, returns, popInv inv⟩

/-- Data for running a subexpression into a fresh home after the enclosing term's tick. This is
data. -/
public structure IntoHomeCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered enclosing term -/
  low : Lowered
  /-- checked enclosing term -/
  chk : Checked
  /-- Core state before the enclosing term -/
  st : State
  /-- Flat state before the enclosing term -/
  fst : Flat.State width.bits
  /-- enclosing Core expression -/
  exp : Exp
  /-- subexpression evaluated into the home -/
  part : Exp
  /-- variable describing the new home -/
  var : Var
  /-- allocator state before allocating the home -/
  allocHome : Alloc
  /-- allocator state after allocating the home -/
  allocPart : Alloc
  /-- allocator state after lowering `part` -/
  allocEnd : Alloc
  /-- code computing the home's address -/
  homeCode : Flat.Stmt
  /-- lowered statement of `part` -/
  partCode : Flat.Stmt
  /-- first statement after `partCode` -/
  nextStmt : Flat.Stmt
  /-- remaining statements after `nextStmt` -/
  tailStmts : List Flat.Stmt
  /-- destination of the new home -/
  homeDest : Dest
  /-- checked metadata for `part` -/
  chkPart : Checked
  /-- Core outcome of `part` -/
  outPart : Core.Outcome

/-- Proof obligations for `Before.intoHome`. This is proof-only evidence. -/
public structure IntoHomeReady {width : Width} (c : IntoHomeCtx width) : Prop where
  /-- pre-state invariant for the enclosing term -/
  before : Before c.run c.low c.chk c.exp c.st c.fst
  /-- allocator grew from `c.low.before` to `c.allocHome` -/
  grows : Alloc.Grows c.low.before c.allocHome
  /-- home shape matches `c.var` -/
  shape :
    HomeShape c.low.scope.width c.var.ty c.allocHome c.var.home c.homeCode c.homeDest c.allocPart
  /-- data block holds `c.allocPart` -/
  fits : c.allocPart.dataMax ≤ c.run.dataBytes
  /-- enclosing lowered code sequences tick, home address, part, and continuation -/
  code : c.low.code = seqs (.tick 1 :: c.homeCode :: c.partCode :: c.nextStmt :: c.tailStmts)
  /-- any checked type of `part` equals `c.var.ty` -/
  tyIs : ∀ t, c.chkPart.ty = some t → t = c.var.ty
  /-- constructor building `Before` for `part` from `Inv` and `DestOk` -/
  mkBefore :
    ∀ fstH,
      Inv c.run c.low.scope c.allocPart c.st.tick fstH →
        (∀ t, c.chkPart.ty = some t → DestOk c.run c.low.scope c.allocPart fstH t c.homeDest) →
        Before c.run ⟨c.low.scope, c.homeDest, c.allocPart, c.allocEnd, c.partCode⟩ c.chkPart c.part
          c.st.tick fstH
  /-- simulation hypothesis for `part` -/
  sim : ExpSim width c.part
  /-- Core evaluation of `part` produces `c.outPart` -/
  eval : c.part.eval c.run.core c.st.tick = some c.outPart

/-- Normal-exit outcome of `Before.intoHome` at state `fstB`. This is proof-only evidence. -/
public structure IntoHomeNormal {width : Width} (c : IntoHomeCtx width)
    (fstH fstB : Flat.State width.bits) (v : Val) : Prop where
  /-- continuation from `fstB` lifts to the full enclosing code -/
  cont :
    ∀ {o},
      Ends c.run.flat (seqs (c.nextStmt :: c.tailStmts)) fstB o → Ends c.run.flat c.low.code c.fst o
  /-- outer cells were kept from `c.fst` to `fstB` -/
  keeps : Keeps c.run c.low.scope c.low.before none .none c.fst fstB
  /-- state invariant holds at `fstB` -/
  inv : Inv c.run c.low.scope c.allocPart c.outPart.state fstB
  /-- `fstB` has at least `c.run.work` cost slack -/
  slack : fstB.cost + c.run.work ≤ (c.run.work + 1) * c.outPart.state.steps
  /-- checked type of `part` equals `some c.var.ty` -/
  tyEq : c.chkPart.ty = some c.var.ty
  /-- `Unit` type forces `v = .unit` -/
  unitImp : c.var.ty = .unit → v = .unit
  /-- destination read slots kept their values from `fstH` -/
  kept : ∀ n ∈ destReads c.homeDest, fstB.frame.slots n = fstH.frame.slots n
  /-- destination cell holds `v` -/
  holds :
    ∀ cell,
      destCell fstB c.var.ty c.homeDest = some cell →
        Holds width (homeIn c.run c.low.scope) fstB cell v

/-- Combined outcome of `Before.intoHome` at home-address state `fstH`. This is proof-only
evidence. -/
public structure IntoHomeOut {width : Width} (c : IntoHomeCtx width)
    (fstH : Flat.State width.bits) : Prop where
  /-- the allocated home satisfies `LetHome` -/
  home : LetHome c.run c.low.scope c.allocHome c.allocPart c.var c.homeDest fstH
  /-- non-normal exit of `part` finishes the enclosing term directly -/
  stops :
    (∀ v, c.outPart.signal ≠ .normal v) →
      ∃ fuel,
        Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst c.outPart
          (Flat.exec c.run.flat fuel c.low.code c.fst)
  /-- normal exit of `part` reaches `fstB` satisfying `IntoHomeNormal` -/
  normal : ∀ v, c.outPart.signal = .normal v → ∃ fstB, IntoHomeNormal c fstH fstB v

/-- Proof obligations for finishing an enclosing term on a non-normal exit of its subexpression.
This is proof-only evidence. -/
private structure IntoHomeStopsIn {width : Width} (c : IntoHomeCtx width)
    (fstH : Flat.State width.bits) (fuel : Nat) (outFlat : Flat.Outcome width.bits) : Prop where
  /-- execution of `c.partCode` produced `outFlat` -/
  exec : Flat.exec c.run.flat fuel c.partCode fstH = outFlat
  /-- `outFlat` finishes `c.outPart` -/
  fin : Finish c.run c.low.scope c.allocPart c.chkPart.ty c.homeDest fstH c.outPart outFlat
  /-- prefixing `c.partCode` and tail statements yields `c.low.code` -/
  pre :
    ∀ {o},
      Ends c.run.flat (seqs (c.partCode :: c.nextStmt :: c.tailStmts)) fstH o →
        Ends c.run.flat c.low.code c.fst o
  /-- lifting `Keeps` from the part to the enclosing term -/
  keeps :
    ∀ {fstB : Flat.State width.bits},
      Keeps c.run c.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB →
        Keeps c.run c.low.scope c.low.before none .none c.fst fstB
  /-- allocator invariant at term entry -/
  allocOk : Allocated c.run c.low.scope c.low.before
  /-- Core outcome of `c.part` is not normal -/
  stops : ∀ v, c.outPart.signal ≠ .normal v

/-- Non-normal exit of `part` in `Before.intoHome` finishes the enclosing term directly. -/
private theorem intoHome_stops {c : IntoHomeCtx width} {fstH : Flat.State width.bits} {fuel : Nat}
    {outFlat : Flat.Outcome width.bits} (inp : IntoHomeStopsIn c fstH fuel outFlat) :
    ∃ fuel',
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst c.outPart
        (Flat.exec c.run.flat fuel' c.low.code c.fst) := by
  have notNormal : ∀ mid, outFlat ≠ .normal mid := fun mid h => by
    subst h
    obtain ⟨-, r⟩ := inp.fin
    split at r
    · exact absurd ‹_› (inp.stops _)
    · exact r.elim
  obtain ⟨-, fuel', exec'⟩ :=
    inp.pre
      (Ends.seqs_stop (ys := c.nextStmt :: c.tailStmts) ⟨inp.fin.fueled, fuel, inp.exec⟩ notNormal)
  refine ⟨fuel', ?_⟩
  rw [exec']
  match outFlat, inp.fin with
  | .branch _ _, ⟨k, signal, inv⟩ => exact ⟨(inp.keeps k).weaken, signal, inv.realloc inp.allocOk⟩
  | .ret _ _, ⟨v', signal, returns, inv⟩ => exact ⟨v', signal, returns, inv.realloc inp.allocOk⟩
  | .normal mid, _ => exact False.elim (notNormal mid rfl)

/-- A term whose code, after its tick, computes a new home's address and runs a part into the
home: the home is a `LetHome` in the state `fstH` after its code; when the part does not finish
normally, neither does the term; otherwise the code runs on to `fstB`, keeping what every term
keeps, and the home holds the part's value. -/
public theorem Before.intoHome {c : IntoHomeCtx width} (ready : IntoHomeReady c) :
    ∃ fstH, IntoHomeOut c fstH := by
  have invT := (ready.before.inv.tick).realloc (ready.before.inv.allocated.grow ready.grows)
  obtain ⟨fstH, reachH, hHome⟩ := letHome invT ready.shape ready.fits
  have freshH := hHome.fresh
  have home := hHome.home
  have gH := (home.fresh c.allocPart (Alloc.Grows.refl _) ready.fits).grows
  have keeps :
    ∀ {fstB : Flat.State width.bits},
      Keeps c.run c.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB →
        Keeps c.run c.low.scope c.low.before none .none c.fst fstB :=
    fun k =>
    (Keeps.tick.then (freshH.mono ready.grows.slots).keeps).then
      (k.fromFresh (ready.grows.trans gH)
        (fun n h => Nat.le_trans ready.grows.slots (home.slotsAbove n h))
        fun t cell ht hc s hs pos => by
        obtain rfl := ready.tyIs t ht
        have := home.bytesAbove cell hc s hs pos
        have := ready.grows.top
        omega)
  have invV :
    Inv c.run c.low.scope c.allocPart c.st.tick { fstH with cost := fstH.cost + c.run.work } :=
    ((freshH.inv invT).realloc (ready.before.inv.allocated.grow (ready.grows.trans gH))).withCost
      (by
        simpa [freshH.cost, State.tick] using
          charge_le ready.before.inv.cost (Nat.le_refl c.run.work))
  obtain ⟨fuel, ahead⟩ :=
    ready.sim c.run _ c.chkPart c.st.tick _ c.outPart
      (ready.mkBefore _ invV fun t ht => by
        obtain rfl := ready.tyIs t ht
        exact ⟨home.dest.below, home.dest.fits, home.dest.fresh, home.dest.noWrap⟩)
      ready.eval
  rw [exec_addCost] at ahead
  generalize exec : Flat.exec c.run.flat fuel c.partCode fstH = o at ahead
  have fin : Finish c.run c.low.scope c.allocPart c.chkPart.ty c.homeDest fstH c.outPart o :=
    ahead.uncharge.restart rfl rfl
  have pre :
    ∀ {o},
      Ends c.run.flat (seqs (c.partCode :: c.nextStmt :: c.tailStmts)) fstH o →
        Ends c.run.flat c.low.code c.fst o :=
    fun h => by
    rw [ready.code]
    exact Ends.seqs_cons (Reaches.tick c.fst 1) (Ends.seqs_cons reachH h)
  refine
    ⟨fstH, home, fun stops =>
      intoHome_stops ⟨exec, fin, pre, keeps, ready.before.inv.allocated, stops⟩, fun v sig => ?_⟩
  match o, fin, ahead with
  | .normal fstB, ⟨k, r⟩,
    ⟨_, rAhead⟩ =>
    obtain ⟨tyRes, inv, holds⟩ := by simpa only [sig] using r
    obtain ⟨t, ht, unit⟩ := tyRes
    obtain ⟨-, invAhead, -⟩ := by simpa only [sig] using rAhead
    obtain rfl := ready.tyIs t ht
    exact
      ⟨fstB, fun h => pre (Ends.seqs_cons ⟨fuel, exec⟩ h), keeps k, inv, invAhead.cost, ht, unit,
        k.reads home.dest, (holds _ · ht)⟩
  | .branch _ _, ⟨_, signal, _⟩, _ => simp [sig] at signal
  | .ret _ _, ⟨_, signal, _⟩, _ => simp [sig] at signal

/-! ## The `let` -/

/-- Unpacked components of a lowered `let` expression. This is data. -/
private structure LetLowered where
  /-- home assigned to the bound variable -/
  vhome : Home
  /-- allocator state after `homeFor` -/
  aHome : Alloc
  /-- code computing the home's address -/
  hc : Flat.Stmt
  /-- destination of the home -/
  hd : Dest
  /-- allocator state after `homeDest` -/
  aBound : Alloc
  /-- lowered statement of the bound expression -/
  boundCode : Flat.Stmt
  /-- allocator state after the bound expression -/
  aBody : Alloc
  /-- lowered statement of the body -/
  bodyCode : Flat.Stmt
  /-- allocator state after the body -/
  aAfter : Alloc

/-- Proof obligations connecting `LetLowered` to `lowerExp`. This is proof-only evidence. -/
private structure LetLoweredOk (low : Lowered) (ty : Ty) (bound body : Exp) (l : LetLowered) :
    Prop where
  /-- `homeFor` succeeds -/
  homeOk : homeFor low.scope.width ty (borrowsAt 0 body) low.before = .ok (l.vhome, l.aHome)
  /-- `homeDest` succeeds -/
  destOk : Lower.homeDest low.scope.width ty l.vhome l.aHome = .ok ((l.hc, l.hd), l.aBound)
  /-- bound expression lowers into `l.hd` -/
  boundOk : lowerExp low.scope bound l.hd l.aBound = .ok (l.boundCode, l.aBody)
  /-- body expression lowers in the extended scope -/
  bodyOk :
    lowerExp (low.scope.push ⟨ty, l.vhome, true⟩) body low.dest l.aBody = .ok (l.bodyCode, l.aAfter)
  /-- enclosing code is the sequence of tick, home address, bound, and body -/
  codeEq : low.code = seqs [.tick 1, l.hc, l.boundCode, l.bodyCode]
  /-- post-`let` allocator restores `dataTop` -/
  afterEq : low.after = { l.aAfter with dataTop := low.before.dataTop }

/-- Unpack the lowered pieces of a `let` expression. -/
private theorem lowered_letIn {low : Lowered} {ty : Ty} {bound body : Exp}
    (h :
      lowerExp low.scope (.letIn ty bound body) low.dest low.before = .ok (low.code, low.after)) :
    ∃ l : LetLowered, LetLoweredOk low ty bound body l := by
  rw [lowerExp_letIn] at h
  obtain ⟨_, inner, afterEq⟩ := withinScope_ok h
  obtain ⟨vhome, aHome, hHome⟩ := letBind_ok inner
  obtain ⟨hdPair, aBound, hDest⟩ := letBind_ok hHome.2
  obtain ⟨boundCode, aBody, hBound⟩ := letBind_ok hDest.2
  obtain ⟨bodyCode, aAfter, hBody⟩ := letBind_ok hBound.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hBody.2
  exact
    ⟨⟨vhome, aHome, hdPair.1, hdPair.2, aBound, boundCode, aBody, bodyCode, aAfter⟩, hHome.1,
      hDest.1, hBound.1, hBody.1, codeEq.symm, afterEq⟩

/-- Borrow checking a `let` expression implies borrow checking both the bound term and the body. -/
private theorem borrowed_letIn {chk : Checked} {ty : Ty} {bound body : Exp}
    (h :
      ∃ result,
        Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.letIn ty bound body) = .ok result) :
    ∃ targets,
      Borrow.borrowExp chk.ctx chk.loans
            (chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body) bound =
          .ok targets ∧
        ∃ result,
          Borrow.borrowExp (chk.ctx.push ty .local)
              (targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans)
              chk.liveAfter body =
            .ok result := by
  obtain ⟨_, borrowed⟩ := h
  simp only [Borrow.borrowExp] at borrowed
  obtain ⟨targets, h1⟩ := letExBind_ok borrowed
  obtain ⟨rBody, h2⟩ := letExBind_ok h1.2
  exact ⟨targets, h1.1, rBody, h2.1⟩

/-- Context for running the body of a `let` after its bound term finishes normally. This is data. -/
private structure LetSimBodyCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- lowered enclosing `let` -/
  low : Lowered
  /-- checked enclosing `let` -/
  chk : Checked
  /-- Core state before the `let` -/
  st : State
  /-- Core state after the bound term -/
  stBound : State
  /-- bound value -/
  val : Val
  /-- Flat state before the `let` -/
  fst : Flat.State width.bits
  /-- Flat state after home address setup -/
  fstH : Flat.State width.bits
  /-- Flat state after the bound term -/
  fstB : Flat.State width.bits
  /-- bound variable type -/
  ty : Ty
  /-- bound expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- unpacked lowering of the `let` -/
  lowered : LetLowered
  /-- checked type of the bound term -/
  tyBound : Option Ty
  /-- borrow targets of the bound term -/
  targets : List Borrow.Target
  /-- Core outcome of the body -/
  outBody : Core.Outcome

/-- Proof obligations for `letIn_sim_body`. This is proof-only evidence. -/
private structure LetSimBodyReady {width : Width} (c : LetSimBodyCtx width) : Prop where
  /-- pre-state invariant for the `let` -/
  before : Before c.run c.low c.chk (.letIn c.ty c.bound c.body) c.st c.fst
  /-- unpacked lowering evidence -/
  lOk : LetLoweredOk c.low c.ty c.bound c.body c.lowered
  /-- body typechecks -/
  typedBody : Check.typeOf (c.chk.ctx.push c.ty .local) c.body = .ok c.chk.ty
  /-- body borrow-checks -/
  borrowBody :
    ∃ rBody,
      Borrow.borrowExp (c.chk.ctx.push c.ty .local)
          (c.targets.map (⟨(c.chk.ctx.push c.ty .local).vars.length - 1, ·⟩) ++ c.chk.loans)
          c.chk.liveAfter c.body =
        .ok rBody
  /-- home allocation witness -/
  home :
    LetHome c.run c.low.scope c.low.before c.lowered.aBound ⟨c.ty, c.lowered.vhome, true⟩
      c.lowered.hd c.fstH
  /-- normal-exit witness for the bound term -/
  norm :
    IntoHomeNormal
      ⟨c.run, c.low, c.chk, c.st, c.fst, .letIn c.ty c.bound c.body, c.bound,
        ⟨c.ty, c.lowered.vhome, true⟩, c.low.before, c.lowered.aBound, c.lowered.aBody,
        c.lowered.hc, c.lowered.boundCode, c.lowered.bodyCode, [], c.lowered.hd,
        ⟨c.chk.ctx, c.tyBound, c.chk.loans,
          c.chk.liveAfter ++ Borrow.usedLevels (c.chk.ctx.push c.ty .local) c.body⟩,
        ⟨.normal c.val, c.stBound⟩⟩
      c.fstH c.fstB c.val
  /-- simulation hypothesis for the body -/
  simBody : ExpSim width c.body
  /-- bound expression evaluates normally -/
  evalBound : c.bound.eval c.run.core c.st.tick = some ⟨.normal c.val, c.stBound⟩
  /-- body expression evaluates to `c.outBody` -/
  evalBody : c.body.eval c.run.core (c.stBound.push c.val) = some c.outBody
  /-- every visit of the `let` is sound -/
  soundLet :
    ∀
      visit ∈
        (⟨.letIn c.ty c.bound c.body, c.st⟩ ::
          (Borrow.NoAlias.visits c.run.core c.bound c.st.tick ++
            Borrow.NoAlias.visits c.run.core c.body (c.stBound.push c.val))),
      VisitOk width c.run.core visit

/-- Finish a `let` once its bound term has evaluated normally into its fresh home. -/
private theorem letIn_sim_body {width : Width} (c : LetSimBodyCtx width)
    (ready : LetSimBodyReady c) :
    ∃ fuel,
      Finish c.run c.low.scope c.low.before c.chk.ty c.low.dest c.fst c.outBody.pop
        (Flat.exec c.run.flat fuel c.low.code c.fst) := by
  let nv : Var := ⟨c.ty, c.lowered.vhome, true⟩
  have growsBound :=
    lowerExp_grows c.bound c.low.scope c.lowered.hd c.lowered.aBound c.lowered.boundCode
      c.lowered.aBody ready.lOk.boundOk
  have growsBody :=
    lowerExp_grows c.body (c.low.scope.push nv) c.low.dest c.lowered.aBody c.lowered.bodyCode
      c.lowered.aAfter ready.lOk.bodyOk
  have fitsAll : c.lowered.aAfter.dataMax ≤ c.run.dataBytes := by
    simpa [ready.lOk.afterEq] using ready.before.fits
  have workAll : c.lowered.aAfter.work ≤ c.run.work := by
    simpa [ready.lOk.afterEq] using ready.before.workFits
  let chkB : Checked :=
    ⟨c.chk.ctx.push c.ty .local, c.chk.ty,
      c.targets.map (⟨(c.chk.ctx.push c.ty .local).vars.length - 1, ·⟩) ++ c.chk.loans,
      c.chk.liveAfter⟩
  obtain ⟨fuelBody, fin⟩ :=
    LetBound.body (c :=
      ⟨c.run, c.low.scope, c.low.before, c.lowered.aBody, c.lowered.aAfter, nv, c.low.dest,
        c.stBound, c.val, c.fst, c.fstB, c.body, c.lowered.bodyCode, c.chk, chkB, c.outBody⟩)
      ⟨⟨ready.norm.keeps, ready.before.inv.allocated,
          ready.home.fresh c.lowered.aBody growsBound (Nat.le_trans growsBody.size fitsAll),
          ready.norm.inv.realloc ready.before.inv.allocated,
          ready.home.holds _ c.fstB c.val ready.norm.kept ready.norm.unitImp ready.norm.holds⟩,
        ready.simBody, fun v m =>
        ready.soundLet v (List.mem_cons_of_mem _ (List.mem_append_right _ m)), fun inv dest =>
        { lowered := ready.lOk.bodyOk, fits := fitsAll, workFits := workAll,
          typed := ready.typedBody, borrowed := ready.borrowBody,
          agrees := ready.before.agrees.push c.ty c.lowered.vhome rfl,
          callees := ready.before.callees.mono (by sites_within), inv, dest,
          sound := fun v m =>
            ready.soundLet v (List.mem_cons_of_mem _ (List.mem_append_right _ m)) },
        ready.before.dest, fun _ h => h, fun v' sig => by
        rw [← ready.before.inv.cells.1]
        exact
          (ready.soundLet _ List.mem_cons_self).2 v' c.outBody.state.pop
            (by
              dsimp only at sig
              simp [Exp.eval, ready.evalBound, ready.evalBody, Outcome.pop, sig]),
        ready.evalBody⟩
  obtain ⟨-, fuel, exec⟩ := ready.norm.cont ⟨fin.fueled, fuelBody, rfl⟩
  refine ⟨fuel, ?_⟩
  rw [exec]
  exact fin

/-- A `let` simulates when its bound term and its body do; its value holds no reference to its
variable by `Visit.valueBelow` at its visit. The bound term runs into the variable's home, a fresh
destination by `letHome`; when it does not finish normally, neither does the `let`. Otherwise the
home holds the bound value, `Inv.push` binds the variable, the body runs in the scope with it, and
`LetBound.body` drops the variable from the body's finish. -/
public theorem letIn_sim (width : Width) {ty : Ty} {bound body : Exp}
    (simBound : ExpSim width bound) (simBody : ExpSim width body) :
    ExpSim width (.letIn ty bound body) := by
  intro run low chk st fst out before eval
  obtain ⟨l, lOk⟩ := lowered_letIn before.lowered
  let nv : Var := ⟨ty, l.vhome, true⟩
  obtain ⟨tyBound, hTyped⟩ := typed_let before.typed
  obtain ⟨targets, borrowBound, borrowBody⟩ := borrowed_letIn before.borrowed
  have growsBound := lowerExp_grows bound low.scope l.hd l.aBound l.boundCode l.aBody lOk.boundOk
  have growsBody :=
    lowerExp_grows body (low.scope.push nv) low.dest l.aBody l.bodyCode l.aAfter lOk.bodyOk
  have fitsAll : l.aAfter.dataMax ≤ run.dataBytes := by simpa [lOk.afterEq] using before.fits
  have workAll : l.aAfter.work ≤ run.work := by simpa [lOk.afterEq] using before.workFits
  have soundLet := fun visit mem =>
    before.sound visit
      (by
        rw [Borrow.NoAlias.visits.eq_def]
        exact mem)
  dsimp only at soundLet
  simp only [Exp.eval] at eval
  cases evalBound : bound.eval run.core st.tick with
  | none => simp [evalBound] at eval
  | some
    outB =>
    obtain ⟨fstH, hOut⟩ :=
      Before.intoHome (c :=
        ⟨run, low, chk, st, fst, .letIn ty bound body, bound, nv, low.before, l.aBound, l.aBody,
          l.hc, l.boundCode, l.bodyCode, [], l.hd,
          ⟨chk.ctx, tyBound, chk.loans,
            chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body⟩,
          outB⟩)
        ⟨before, Alloc.Grows.refl _, homeShape lOk.homeOk lOk.destOk,
          Nat.le_trans (growsBound.trans growsBody).size fitsAll, lOk.codeEq, fun t ht =>
          (hTyped.someImp t ht).1, fun fstH inv dest =>
          { lowered := lOk.boundOk, fits := Nat.le_trans growsBody.size fitsAll,
            typed := hTyped.bound, workFits := Nat.le_trans growsBody.work workAll,
            borrowed := ⟨targets, borrowBound⟩, agrees := before.agrees,
            callees := before.callees.mono (by sites_within), inv, dest,
            sound := fun v m => soundLet v (List.mem_cons_of_mem _ (List.mem_append_left _ m)) },
          simBound, evalBound⟩
    rw [evalBound] at eval soundLet
    obtain ⟨signal, stB⟩ := outB
    cases signal with
    | brk
    | cont
    | ret v =>
      simp only [Option.some.injEq] at eval
      rw [← eval]
      exact hOut.stops (by simp)
    | normal v =>
      obtain ⟨fstB, norm⟩ := hOut.normal v rfl
      simp only at eval
      cases evalBody : body.eval run.core (stB.push v) with
      | none => simp [evalBody] at eval
      | some outBody =>
        simp only [evalBody, Option.map_some, Option.some.injEq] at eval
        subst eval
        exact
          letIn_sim_body
            ⟨run, low, chk, st, stB, v, fst, fstH, fstB, ty, bound, body, l, tyBound, targets,
              outBody⟩
            ⟨before, lOk, (hTyped.someImp _ norm.tyEq).2, borrowBody, hOut.home, norm, simBody,
              evalBound, evalBody, soundLet⟩

/-- A convention gives the parameters the classes of their types and the result its class. -/
public theorem ofSig_parts {width : Width} {sig : Sig} {conv : Convention}
    (h : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
  simp only [Convention.ofSig] at h
  obtain ⟨params, h1⟩ := letExBind_ok h
  obtain ⟨res, h2⟩ := letExBind_ok h1.2
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  rw [← h2.2]
  exact ⟨h1.1, h2.1⟩

end Millipede.Lower.Sim
