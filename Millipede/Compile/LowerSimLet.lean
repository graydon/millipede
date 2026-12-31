module

public import Millipede.Compile.LowerSimLoop
import Millipede.Meta.ProofTactics

/-!
# The simulation of a `let`

`letIn_sim` proves that a `let` simulates when its bound term and its body do. `homeShape` and
`letHome` classify the fresh storage allocated by `homeFor` and `homeDest`, `Before.intoHome` runs
an initializer expression into that fresh home, which `LowerSimAssign` also reuses, and
`ScopeBracket.run` from `LowerSimScope` pushes the bound variable, executes the body, and pops the
variable back into the enclosing term's `Finish`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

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

/-- A well-typed `let` gives the bound term a type that matches the variable's type when normal,
and gives the body the enclosing `let`'s type in the extended context. -/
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

/-- Classifies the home, setup code, and destination allocated by `homeFor` and `homeDest` for a
variable of type `ty`, covering unit, word, slice, and data-block layouts. This is proof-only
evidence. -/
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
public structure HomeDestQuery where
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

/-- Lowering a `.frame off` home via `homeDest` emits `.frameAddr` and `.mem` and bumps
`nextSlot` by one. -/
private theorem homeDest_frame_eq {q : HomeDestQuery}
    (hFrame :
      (allocData q.width q.ty >>= fun o => pure (Home.frame o)) q.alloc = .ok (q.home, q.allocHome))
    (destOk :
      Lower.homeDest q.width q.ty q.home q.allocHome = .ok ((q.homeCode, q.homeDest), q.allocDest))
    (notSlice : ∀ e x, q.ty ≠ .slice e x) (notUnit : q.ty ≠ .unit) :
    HomeShape q.width q.ty q.alloc q.home q.homeCode q.homeDest q.allocDest := by
  obtain ⟨o, aOff, hData⟩ := simBind_ok hFrame
  obtain ⟨hHome, hAlloc⟩ := M.pure_ok.1 hData.2
  rw [← hHome] at destOk ⊢
  rw [← hAlloc] at destOk
  simp only [Lower.homeDest] at destOk
  have hF := simFresh_bind_ok destOk
  obtain ⟨hPair, hAlloc2⟩ := M.pure_ok.1 hF
  obtain ⟨hCode, hDest⟩ := Prod.mk.inj hPair
  rw [← hCode, ← hDest, ← hAlloc2]
  exact .frame o aOff notSlice notUnit hData.1

/-- Unpacks a `pure (code, dest)` step of `Lower.homeDest`. -/
private theorem homeDest_pure_ok {code code' : Flat.Stmt} {dest dest' : Dest} {a a' : Alloc}
    (h : (pure (code, dest) : M (Flat.Stmt × Dest)) a = .ok ((code', dest'), a')) :
    code = code' ∧ dest = dest' ∧ a = a' := by
  obtain ⟨hPair, rfl⟩ := M.pure_ok.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  exact ⟨rfl, rfl, rfl⟩

/-- `homeFor` and `homeDest` give one of the homes `HomeShape` lists. -/
public theorem homeShape (query : HomeDestQuery) {borrowed : Bool}
    (homeOk : homeFor query.width query.ty borrowed query.alloc = .ok (query.home, query.allocHome))
    (destOk :
      Lower.homeDest query.width query.ty query.home query.allocHome =
        .ok ((query.homeCode, query.homeDest), query.allocDest)) :
    HomeShape query.width query.ty query.alloc query.home query.homeCode query.homeDest
      query.allocDest := by
  cases query with
  | mk width ty alloc allocHome allocDest home homeCode
    homeDest =>
    dsimp only at homeOk destOk ⊢
    cases ty with
    | unit =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 (by simpa [homeFor] using homeOk)
      obtain ⟨rfl, rfl, rfl⟩ := homeDest_pure_ok (by simpa [Lower.homeDest] using destOk)
      exact .none rfl
    | slice exclusive
      elem =>
      have hF1 := simFresh_bind_ok (by simpa only [homeFor] using homeOk)
      have hF2 := simFresh_bind_ok hF1
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF2
      obtain ⟨rfl, rfl, rfl⟩ := homeDest_pure_ok (by simpa [Lower.homeDest] using destOk)
      exact .pair exclusive elem rfl
    | scalar s =>
      cases borrowed with
      | true =>
        exact
          homeDest_frame_eq (q :=
            ⟨width, .scalar s, alloc, allocHome, allocDest, home, homeCode, homeDest⟩)
            (by simpa [homeFor] using homeOk) destOk (by simp) (by simp)
      | false =>
        simp only [homeFor, Bool.false_eq_true, ↓reduceIte] at homeOk
        by_cases hw : width.bytes < s.bytes width
        · simp only [hw, ↓reduceIte] at homeOk
          have hF1 := simFresh_bind_ok homeOk
          have hF2 := simFresh_bind_ok hF1
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF2
          have hwide : Ty.isWide width (.scalar s) = true := by simpa [Ty.isWide] using hw
          obtain ⟨rfl, rfl, rfl⟩ := homeDest_pure_ok (by simpa [Lower.homeDest, hwide] using destOk)
          exact HomeShape.wide hwide
        · simp only [hw, ↓reduceIte] at homeOk
          have hF1 := simFresh_bind_ok homeOk
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF1
          have hnot : Ty.isWide width (.scalar s) = false := by simpa [Ty.isWide] using hw
          obtain ⟨rfl, rfl, rfl⟩ := homeDest_pure_ok (by simpa [Lower.homeDest, hnot] using destOk)
          exact HomeShape.slot (by simpa [Ty.isWord] using hw) hnot
    | ref exclusive inner =>
      cases borrowed with
      | true =>
        exact
          homeDest_frame_eq (q :=
            ⟨width, .ref exclusive inner, alloc, allocHome, allocDest, home, homeCode, homeDest⟩)
            (by simpa [homeFor] using homeOk) destOk (by simp) (by simp)
      | false =>
        simp only [homeFor, Bool.false_eq_true, ↓reduceIte] at homeOk
        have hF1 := simFresh_bind_ok homeOk
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF1
        obtain ⟨rfl, rfl, rfl⟩ :=
          homeDest_pure_ok (by simpa [Lower.homeDest, Ty.isWide] using destOk)
        exact .slot (by simp [Ty.isWord]) (by simp [Ty.isWide])
    | arr _ _
    | struct _ _
    | enum _ _
    | slots _ _ =>
      exact
        homeDest_frame_eq (q := ⟨width, _, alloc, allocHome, allocDest, home, homeCode, homeDest⟩)
          (by simpa [homeFor] using homeOk) destOk (by simp) (by simp)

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

/-- Every slot at or above `ctx.alloc.nextSlot` is disjoint from every scope cell and hidden slot. -/
private theorem inv_newSlot {width : Width} {ctx : InvStateCtx width}
    (inv : Inv ctx.run ctx.scope ctx.alloc ctx.state ctx.flatState) {n : Nat}
    (le : ctx.alloc.nextSlot ≤ n) :
    (∀ cell ∈ cellsOf ctx.run ctx.scope, n ∉ cell.slots) ∧ n ∉ hiddenSlots ctx.scope :=
  ⟨fun cell hc hn => by
    have := (inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1
    omega, fun hn => by
    have := inv.allocated.hidden n hn
    omega⟩

/-- Variable, setup code, destination, and post-allocation state for `letHome`. This is data. -/
public structure LetHomeTarget where
  /-- newly bound variable -/
  var : Var
  /-- home setup statement -/
  code : Flat.Stmt
  /-- destination for the variable's initial value -/
  dest : Dest
  /-- allocator state after `homeDest` -/
  after : Alloc

/-- `LetHome` for a single-word slot variable home. -/
private theorem letHome_slot {width : Width} {c : InvStateCtx width} {nv : Var}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (shape :
      HomeShape width nv.ty c.alloc nv.home .skip (.slot c.alloc.nextSlot)
        { c.alloc with nextSlot := c.alloc.nextSlot + 1 }) :
    LetHome c.run c.scope c.alloc { c.alloc with nextSlot := c.alloc.nextSlot + 1 } nv
      (.slot c.alloc.nextSlot) c.flatState := by
  generalize hHome : nv.home = home at shape
  cases shape with
  | slot hword
    hnot =>
    have vc : varCell width c.run.dataAddr nv = ⟨nv.ty, .slot c.alloc.nextSlot, nv.writable⟩ := by
      cases hty : nv.ty <;> simp only [hty, Ty.isWord, Bool.false_eq_true] at hword
      all_goals
        simp only [hty] at hnot
        simp only [varCell, hHome, hty, hnot, Bool.false_eq_true, ↓reduceIte]
    refine
      { dest :=
          ⟨fun n hn => by
            simp only [destSlots, List.mem_singleton] at hn
            subst hn
            exact ⟨Nat.lt_succ_self _, (inv_newSlot inv (Nat.le_refl _)).2⟩, by
            simpa only [destFits] using hword,
            ⟨fun n hn => by
              simp only [destSlots, List.mem_singleton] at hn
              subst hn
              exact (inv_newSlot inv (Nat.le_refl _)).1, by simp [destCell, Cell.span]⟩,
            by simp⟩
        holds := fun _homeOf _fstB _val _ _ h => by
          simpa only [vc, Holds] using h ⟨nv.ty, .slot c.alloc.nextSlot, true⟩ rfl
        fresh := fun a₃ grows fitsAll =>
          ⟨(Alloc.Grows.bump c.alloc 1).trans grows, fitsAll, fun n hn => by
            have hslots : c.alloc.nextSlot + 1 ≤ a₃.nextSlot := grows.slots
            simp only [vc, Cell.slots, List.mem_singleton] at hn
            omega, by simp [hHome]⟩
        slotsAbove := by simp [destSlots]
        bytesAbove := by simp [destCell, Cell.span] }

/-- `LetHome` for a two-slot wide-scalar or slice variable home. -/
private theorem letHome_pair {width : Width} {c : InvStateCtx width} {nv : Var}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (hHome : nv.home = .slot c.alloc.nextSlot)
    (hPair : Ty.isWide width nv.ty = true ∨ ∃ ex elem, nv.ty = .slice ex elem) :
    LetHome c.run c.scope c.alloc { c.alloc with nextSlot := c.alloc.nextSlot + 2 } nv
      (.pair c.alloc.nextSlot) c.flatState := by
  have vc : varCell width c.run.dataAddr nv = ⟨nv.ty, .pair c.alloc.nextSlot, nv.writable⟩ := by
    rcases hPair with hwide | ⟨_, _, heq⟩
    · cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
      simp only [varCell, hHome, hty, Ty.isWide, hwide, ↓reduceIte]
    · simp only [varCell, hHome, heq, Ty.isWide, Bool.false_eq_true, ↓reduceIte]
  exact
    { dest :=
        ⟨fun n hn => by
          simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl <;>
            exact
              ⟨by
                dsimp only
                omega, (inv_newSlot inv (by omega)).2⟩,
          by
          rcases hPair with hwide | ⟨_, _, heq⟩
          · cases hty : nv.ty <;> simp only [hty, Ty.isWide, Bool.false_eq_true] at hwide
            simpa [destFits, hty, Ty.isWide] using hwide
          · rw [heq]
            rfl,
          ⟨fun n hn => by
            simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl <;> exact (inv_newSlot inv (by omega)).1, by
            simp [destCell, Cell.span]⟩,
          by simp⟩
      holds := fun _homeOf _fstB _val _ _ h => by
        simpa only [vc, Holds] using h ⟨nv.ty, .pair c.alloc.nextSlot, true⟩ rfl
      fresh := fun a₃ grows fitsAll =>
        ⟨(Alloc.Grows.bump c.alloc 2).trans grows, fitsAll, fun n hn => by
          have hslots : c.alloc.nextSlot + 2 ≤ a₃.nextSlot := grows.slots
          simp only [vc, Cell.slots, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl <;> omega, by simp [hHome]⟩
      slotsAbove := by simp [destSlots]
      bytesAbove := by simp [destCell, Cell.span] }

/-- Unpacked data-block home allocation for a variable placed in the frame via `allocData`. This is
a mix of data and proof obligations. -/
private structure FrameHome (width : Width) where
  /-- state invariant context before allocating the home -/
  c : InvStateCtx width
  /-- newly bound variable -/
  nv : Var
  /-- byte offset allocated in the data block -/
  off : Nat
  /-- allocator state after `allocData` -/
  after : Alloc
  /-- variable home is `.frame off` -/
  homeEq : nv.home = .frame off
  /-- variable type is not a slice -/
  notSlice : ∀ e x, nv.ty ≠ .slice e x
  /-- variable type is not `Unit` -/
  notUnit : nv.ty ≠ .unit
  /-- `allocData` succeeded at `off` -/
  allocOk : allocData width nv.ty c.alloc = .ok (off, after)

/-- `DestOk` for a frame-allocated home whose address sits in `fh.after.nextSlot`. -/
private theorem letHome_frame_dest {width : Width} (fh : FrameHome width)
    (inv : Inv fh.c.run fh.c.scope fh.c.alloc fh.c.state fh.c.flatState)
    (fhome :
      FreshHome fh.c.run fh.c.alloc { fh.after with nextSlot := fh.after.nextSlot + 1 } fh.nv)
    (addrVal :
      0 < fh.nv.ty.size width →
        ((fh.c.flatState.frame.set fh.after.nextSlot
                  (BitVec.ofNat width.bits (fh.c.flatState.frame.dataAddr + fh.off))).slots
              fh.after.nextSlot).toNat =
          fh.c.run.dataAddr + fh.off) :
    DestOk fh.c.run fh.c.scope { fh.after with nextSlot := fh.after.nextSlot + 1 }
      { fh.c.flatState with
        frame :=
          fh.c.flatState.frame.set fh.after.nextSlot
            (BitVec.ofNat width.bits (fh.c.flatState.frame.dataAddr + fh.off)) }
      fh.nv.ty (.mem fh.after.nextSlot 0) := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok fh.allocOk
  let br : ScopeBracket width :=
    ⟨fh.c, { fh.after with nextSlot := fh.after.nextSlot + 1 }, fh.nv, .none, .unit, fh.c.flatState⟩
  have span :
    FreshSpan fh.c.run fh.c.scope fh.c.flatState.mem
      ⟨fh.c.run.dataAddr + fh.off, fh.nv.ty.size width, fh.nv.writable⟩ :=
    br.freshSpan inv fhome (by simp [br, varCell, fh.homeEq, Cell.span])
  have tFresh := inv_newSlot inv (by omega : fh.c.alloc.nextSlot ≤ fh.after.nextSlot)
  have endBound := span.endBound
  dsimp only at endBound
  refine ⟨by simpa [destSlots] using tFresh.2, ?_, ⟨by simpa [destSlots] using tFresh.1, ?_⟩, ?_⟩
  · cases hty : fh.nv.ty <;> simp only [destFits] <;>
      first
      | rfl
      | exact absurd hty fh.notUnit
      | exact absurd hty (fh.notSlice _ _)
  · intro cell hc s hs pos
    cases hc
    cases hs
    dsimp only at pos
    rw [effectiveAddr_ofNat (base := fh.c.run.dataAddr + fh.off) (by omega) (addrVal pos)]
    exact
      ⟨by simp, by
        dsimp only
        omega, by simpa [Span.disjoint] using span.apartCells⟩
  · intro _ _ hd pos
    cases hd
    rw [addrVal pos]
    omega

/-- `LetHome` for a variable placed in the data block via `allocData`. -/
private theorem letHome_frame {width : Width} (fh : FrameHome width)
    (inv : Inv fh.c.run fh.c.scope fh.c.alloc fh.c.state fh.c.flatState)
    (fits : fh.after.dataMax ≤ fh.c.run.dataBytes) :
    ∃ fst',
      Reaches fh.c.run.flat (.frameAddr fh.after.nextSlot fh.off) fh.c.flatState fst' ∧
        LetHomeFresh fh.c.run fh.c.scope fh.c.alloc
          { fh.after with nextSlot := fh.after.nextSlot + 1 } fh.nv (.mem fh.after.nextSlot 0)
          fh.c.flatState fst' := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok fh.allocOk
  have growsA := grows_allocData width fh.nv.ty fh.c.alloc fh.off fh.after fh.allocOk
  have dataTop := growsA.fit inv.allocated.top
  have blockEnd := inv.runOk.blockEnd
  have vc :
    varCell width fh.c.run.dataAddr fh.nv =
      ⟨fh.nv.ty, .mem (fh.c.run.dataAddr + fh.off), fh.nv.writable⟩ := by
    simp [varCell, fh.homeEq]
  let fst' : Flat.State width.bits :=
    { fh.c.flatState with
      frame :=
        fh.c.flatState.frame.set fh.after.nextSlot
          (BitVec.ofNat width.bits (fh.c.flatState.frame.dataAddr + fh.off)) }
  have mkFresh :
    ∀ a₃,
      Alloc.Grows { fh.after with nextSlot := fh.after.nextSlot + 1 } a₃ →
        a₃.dataMax ≤ fh.c.run.dataBytes → FreshHome fh.c.run fh.c.alloc a₃ fh.nv :=
    fun a₃ g fa =>
    ⟨(growsA.trans (Alloc.Grows.bump fh.after 1)).trans g, fa, by simp [vc, Cell.slots],
      fun off' h => by
      simp only [fh.homeEq, Home.frame.injEq] at h
      have := g.top
      dsimp only at this
      omega⟩
  have addrVal :
    0 < fh.nv.ty.size width →
      (fst'.frame.slots fh.after.nextSlot).toNat = fh.c.run.dataAddr + fh.off :=
    fun pos => by
    simp [fst', inv.dataAddr,
      Nat.mod_eq_of_lt (show fh.c.run.dataAddr + fh.off < 2 ^ width.bits by omega)]
  have eff :
    ∀ fstB : Flat.State width.bits,
      fstB.frame.slots fh.after.nextSlot = fst'.frame.slots fh.after.nextSlot →
        0 < fh.nv.ty.size width →
        effectiveAddr (fstB.frame.slots fh.after.nextSlot) 0 = fh.c.run.dataAddr + fh.off :=
    fun fstB same pos => by
    rw [same]
    exact effectiveAddr_ofNat (base := fh.c.run.dataAddr + fh.off) (by omega) (addrVal pos)
  refine
    ⟨fst', Reaches.frameAddr fh.c.flatState fh.after.nextSlot fh.off, OnlyFresh.set (by omega) _,
      ⟨letHome_frame_dest fh inv (mkFresh _ (Alloc.Grows.refl _) fits) addrVal,
        fun homeOf fstB v same _ h => by
        rw [vc]
        obtain ⟨bytes, enc, read⟩ := h _ rfl
        have len := Ty.encodeIn_length width homeOf fh.nv.ty v bytes enc
        by_cases pos : 0 < fh.nv.ty.size width
        · exact
            ⟨bytes, enc, by
              rwa [eff fstB (same fh.after.nextSlot (by simp [destReads])) pos] at read⟩
        · exact
            ⟨bytes, enc, by
              rw [show bytes.length = 0 by omega] at read ⊢
              simpa [Memory.readBytes] using read⟩,
        mkFresh, by simp [destSlots, tSlot], fun cell hc s hs pos => by
        cases hc
        cases hs
        rw [eff fst' rfl pos]
        dsimp only
        omega⟩⟩

/-- A home in slots or nowhere runs no setup code, whereas a home in the data block puts its
address in a new slot; either way the resulting home satisfies `LetHome`. -/
public theorem letHome {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (target : LetHomeTarget)
    (shape :
      HomeShape c.scope.width target.var.ty c.alloc target.var.home target.code target.dest
        target.after)
    (fits : target.after.dataMax ≤ c.run.dataBytes) :
    ∃ fst',
      Reaches c.run.flat target.code c.flatState fst' ∧
        LetHomeFresh c.run c.scope c.alloc target.after target.var target.dest c.flatState
          fst' := by
  rw [inv.scopeWidth] at shape
  generalize hHome : target.var.home = home at shape
  generalize hCode : target.code = hc at shape ⊢
  generalize hDest : target.dest = hd at shape ⊢
  generalize hAfter : target.after = a₂ at shape fits ⊢
  cases shape with
  | none unit =>
    exact
      ⟨c.flatState, Reaches.skip c.flatState, OnlyFresh.refl _ _,
        ⟨⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩,
          fun homeOf fstB val _ isUnit _ => by
          simp only [varCell, hHome, Holds]
          exact ⟨unit, isUnit unit⟩, fun _ g fa =>
          ⟨g, fa, by simp [varCell, hHome, Cell.slots], by simp [hHome]⟩, by simp [destSlots], by
          simp [destCell]⟩⟩
  | slot hword
    hnot =>
    have hS :
      HomeShape width target.var.ty c.alloc target.var.home .skip (.slot c.alloc.nextSlot)
        { c.alloc with nextSlot := c.alloc.nextSlot + 1 } := by
      rw [hHome]
      exact .slot hword hnot
    exact ⟨c.flatState, Reaches.skip c.flatState, OnlyFresh.refl _ _, letHome_slot inv hS⟩
  | wide hwide =>
    exact
      ⟨c.flatState, Reaches.skip c.flatState, OnlyFresh.refl _ _,
        letHome_pair inv hHome (.inl hwide)⟩
  | pair ex elem heq =>
    exact
      ⟨c.flatState, Reaches.skip c.flatState, OnlyFresh.refl _ _,
        letHome_pair inv hHome (.inr ⟨ex, elem, heq⟩)⟩
  | frame off a notSlice notUnit allocOk =>
    exact letHome_frame ⟨c, target.var, off, a, hHome, notSlice, notUnit, allocOk⟩ inv fits

/-! ## Moving between the scopes of a `let` -/

/-- Context for restricting `Keeps` from a fresh destination above `env.alloc` back to
`Keeps` with no destination at `env.alloc`. This is data. -/
public structure KeepsFreshCtx (width : Width) where
  /-- run, scope, and earlier allocator state -/
  env : SimEnv width
  /-- fresh destination above `env.alloc` -/
  dest : Dest
  /-- Flat state before the term -/
  fst₀ : Flat.State width.bits
  /-- Flat state after the term -/
  fst : Flat.State width.bits
  /-- later allocator state -/
  after : Alloc
  /-- checked type of the term -/
  ty : Option Ty

/-- What a term that writes a fresh destination above `k.env.alloc` leaves alone from a later
allocation state, it leaves alone as a term that writes no destination from `k.env.alloc`. The
proof restricts the `slots` and `bytes` clauses using `grows` and the freshness bounds. -/
public theorem Keeps.fromFresh {width : Width} {k : KeepsFreshCtx width}
    (h : Keeps k.env.run k.env.scope k.after k.ty k.dest k.fst₀ k.fst)
    (grows : Alloc.Grows k.env.alloc k.after)
    (slots : ∀ n ∈ destSlots k.dest, k.env.alloc.nextSlot ≤ n)
    (bytes :
      ∀ t cell,
        k.ty = some t →
          destCell k.fst₀ t k.dest = some cell →
          ∀ s,
            cell.span width = some s →
              0 < s.len → k.env.run.dataAddr + k.env.alloc.dataTop ≤ s.addr) :
    Keeps k.env.run k.env.scope k.env.alloc none .none k.fst₀ k.fst
    where
  slots n below cells _ :=
    h.slots n (Nat.lt_of_lt_of_le below grows.slots) cells fun hn => by
      have :=
        slots n
          (by
            cases hDest : k.dest <;>
              simp only [hDest, destWrites, destSlots, List.mem_cons, List.not_mem_nil] at hn ⊢ <;>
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

/-! ## Running an initializer into a fresh home -/

/-- Data for running a subexpression into a fresh home after the enclosing term's tick. This is
data. -/
public structure IntoHomeCtx (width : Width) where
  /-- shared expression simulation context for the enclosing term -/
  base : ExpSimCtx width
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
  before : Before c.base.run c.base.low c.base.chk c.exp c.base.state c.base.flatState
  /-- allocator grew from `c.base.low.before` to `c.allocHome` -/
  grows : Alloc.Grows c.base.low.before c.allocHome
  /-- home shape matches `c.var` -/
  shape :
    HomeShape c.base.low.scope.width c.var.ty c.allocHome c.var.home c.homeCode c.homeDest
      c.allocPart
  /-- data block holds `c.allocPart` -/
  fits : c.allocPart.dataMax ≤ c.base.run.dataBytes
  /-- enclosing lowered code sequences tick, home address, part, and continuation -/
  code : c.base.low.code = seqs (.tick 1 :: c.homeCode :: c.partCode :: c.nextStmt :: c.tailStmts)
  /-- any checked type of `part` equals `c.var.ty` -/
  tyIs : ∀ t, c.chkPart.ty = some t → t = c.var.ty
  /-- constructor building `Before` for `part` from `Inv` and `DestOk` -/
  mkBefore :
    ∀ fstH,
      Inv c.base.run c.base.low.scope c.allocPart c.base.state.tick fstH →
        (∀ t,
          c.chkPart.ty = some t →
            DestOk c.base.run c.base.low.scope c.allocPart fstH t c.homeDest) →
        Before c.base.run ⟨c.base.low.scope, c.homeDest, c.allocPart, c.allocEnd, c.partCode⟩
          c.chkPart c.part c.base.state.tick fstH
  /-- simulation hypothesis for `part` -/
  sim : ExpSim width c.part
  /-- Core evaluation of `part` produces `c.outPart` -/
  eval : c.part.eval c.base.run.core c.base.state.tick = some c.outPart

/-- Normal-exit outcome of `Before.intoHome` at state `fstB`. This is proof-only evidence. -/
public structure IntoHomeNormal {width : Width} (c : IntoHomeCtx width)
    (fstH fstB : Flat.State width.bits) (v : Val) : Prop where
  /-- continuation from `fstB` lifts to the full enclosing code -/
  cont :
    ∀ {o},
      Ends c.base.run.flat (seqs (c.nextStmt :: c.tailStmts)) fstB o →
        Ends c.base.run.flat c.base.low.code c.base.flatState o
  /-- outer cells were kept from `c.base.flatState` to `fstB` -/
  keeps : Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstB
  /-- state invariant holds at `fstB` -/
  inv : Inv c.base.run c.base.low.scope c.allocPart c.outPart.state fstB
  /-- `fstB` has at least `c.base.run.work` cost slack -/
  slack : fstB.cost + c.base.run.work ≤ (c.base.run.work + 1) * c.outPart.state.steps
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
        Holds width (homeIn c.base.run c.base.low.scope) fstB cell v

/-- Combined outcome of `Before.intoHome` at home-address state `fstH`. This is proof-only
evidence. -/
public structure IntoHomeOut {width : Width} (c : IntoHomeCtx width)
    (fstH : Flat.State width.bits) : Prop where
  /-- the allocated home satisfies `LetHome` -/
  home : LetHome c.base.run c.base.low.scope c.allocHome c.allocPart c.var c.homeDest fstH
  /-- non-normal exit of `part` finishes the enclosing term directly -/
  stops :
    (∀ v, c.outPart.signal ≠ .normal v) →
      ∃ fuel,
        Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
          c.base.flatState c.outPart
          (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState)
  /-- normal exit of `part` reaches `fstB` satisfying `IntoHomeNormal` -/
  normal : ∀ v, c.outPart.signal = .normal v → ∃ fstB, IntoHomeNormal c fstH fstB v

/-- Proof obligations for early exit from `Before.intoHome`. This is proof-only evidence. -/
private structure IntoHomeStop {width : Width} (c : IntoHomeCtx width)
    (fstH : Flat.State width.bits) (o : Flat.Outcome width.bits) : Prop where
  /-- entry readiness for `Before.intoHome` -/
  ready : IntoHomeReady c
  /-- initializer finishes with Flat outcome `o` -/
  fin : Finish c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH c.outPart o
  /-- any non-normal outcome lifts through the enclosing sequence -/
  lift :
    (∀ mid, o ≠ .normal mid) →
      ∃ fuel', Flat.exec c.base.run.flat fuel' c.base.low.code c.base.flatState = o
  /-- `Keeps` of the initializer weakens to outer `Keeps` -/
  keeps :
    ∀ {fstB},
      Keeps c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB →
        Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstB

/-- Early-exit branch of `Before.intoHome`: when `c.part` stops without returning a value, the
enclosing term finishes directly with the same non-normal outcome. -/
private theorem intoHome_stop {width : Width} {c : IntoHomeCtx width} {fstH : Flat.State width.bits}
    {o : Flat.Outcome width.bits} (h : IntoHomeStop c fstH o)
    (stops : ∀ v, c.outPart.signal ≠ .normal v) :
    ∃ fuel,
      Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
        c.base.flatState c.outPart
        (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  have notNorm : ∀ mid, o ≠ .normal mid := fun mid eq => by
    subst eq
    cases hsig : c.outPart.signal with
    | normal v => exact absurd hsig (stops v)
    | brk
    | cont
    | ret _ => exact (by simpa only [hsig] using h.fin.2 : False)
  obtain ⟨fuel', exec'⟩ := h.lift notNorm
  refine ⟨fuel', ?_⟩
  rw [exec']
  match o, h.fin with
  | .branch _ _, ⟨k, sig', inv⟩ =>
    exact ⟨(h.keeps k).weaken, sig', inv.realloc h.ready.before.inv.allocated⟩
  | .ret _ _, ⟨v', hRet⟩ =>
    exact ⟨v', hRet.1, hRet.2.1, hRet.2.2.realloc h.ready.before.inv.allocated⟩
  | .normal mid, _ => exact False.elim (notNorm mid rfl)

/-- Transports `Keeps` across the leading tick, home-address computation, and fresh home write. -/
private theorem IntoHomeReady.keeps {width : Width} {c : IntoHomeCtx width}
    {fstH fstB : Flat.State width.bits} (ready : IntoHomeReady c)
    (hHome :
      LetHomeFresh c.base.run c.base.low.scope c.allocHome c.allocPart c.var c.homeDest
        { c.base.flatState with cost := c.base.flatState.cost + 1 } fstH)
    (k : Keeps c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB) :
    Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstB := by
  have gH := (hHome.home.fresh c.allocPart (Alloc.Grows.refl _) ready.fits).grows
  let env : SimEnv width := ⟨c.base.run, c.base.low.scope, c.base.low.before⟩
  exact
    Keeps.then (env := env)
      (Keeps.then (env := env) Keeps.tick (hHome.fresh.mono ready.grows.slots).keeps)
      (Keeps.fromFresh (k := ⟨env, c.homeDest, fstH, fstB, c.allocPart, c.chkPart.ty⟩) k
        (ready.grows.trans gH)
        (fun n h => Nat.le_trans ready.grows.slots (hHome.home.slotsAbove n h))
        fun t cell ht hc s hs pos => by
        obtain rfl := ready.tyIs t ht
        exact
          Nat.le_trans (Nat.add_le_add_left ready.grows.top _)
            (hHome.home.bytesAbove cell hc s hs pos))

/-- After ticking and computing a new home's address, running a subexpression into that home
yields `LetHome` at `fstH` and either finishes directly on an early exit or continues at `fstB`
holding the produced value. -/
public theorem Before.intoHome {width : Width} {c : IntoHomeCtx width} (ready : IntoHomeReady c) :
    ∃ fstH, IntoHomeOut c fstH := by
  have invT := ready.before.inv.tick.realloc (ready.before.inv.allocated.grow ready.grows)
  obtain ⟨fstH, reachH, hHome⟩ :=
    letHome (c := ⟨c.base.run, c.base.low.scope, c.allocHome, c.base.state.tick, _⟩) invT
      ⟨c.var, c.homeCode, c.homeDest, c.allocPart⟩ ready.shape ready.fits
  have gH := (hHome.home.fresh c.allocPart (Alloc.Grows.refl _) ready.fits).grows
  have invV :
    Inv c.base.run c.base.low.scope c.allocPart c.base.state.tick
      { fstH with cost := fstH.cost + c.base.run.work } :=
    ((hHome.fresh.inv invT).realloc
          (ready.before.inv.allocated.grow (ready.grows.trans gH))).withCost
      (by
        simpa [hHome.fresh.cost, State.tick] using charge_le ready.before.inv.cost (Nat.le_refl _))
  obtain ⟨fuel, ahead⟩ :=
    ready.sim c.base.run _ c.chkPart c.base.state.tick _ c.outPart
      (ready.mkBefore _ invV fun t ht => by
        obtain rfl := ready.tyIs t ht
        exact
          ⟨hHome.home.dest.below, hHome.home.dest.fits, hHome.home.dest.fresh,
            hHome.home.dest.noWrap⟩)
      ready.eval
  rw [exec_addCost] at ahead
  generalize exec : Flat.exec c.base.run.flat fuel c.partCode fstH = o at ahead
  have fin :
    Finish c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH c.outPart o :=
    ahead.uncharge.restart rfl rfl
  have pre {o} (h : Ends c.base.run.flat (seqs (c.partCode :: c.nextStmt :: c.tailStmts)) fstH o) :
    Ends c.base.run.flat c.base.low.code c.base.flatState o := by
    rw [ready.code]
    exact Ends.seqs_cons (Reaches.tick c.base.flatState 1) (Ends.seqs_cons reachH h)
  refine
    ⟨fstH, hHome.home,
      intoHome_stop
        ⟨ready, fin, fun notNorm =>
          let ⟨_, fuel', exec'⟩ :=
            pre (Ends.seqs_stop (ys := c.nextStmt :: c.tailStmts) ⟨fin.fueled, fuel, exec⟩ notNorm)
          ⟨fuel', exec'⟩,
          fun k => ready.keeps hHome k⟩,
      fun v sig => ?_⟩
  match o, fin, ahead with
  | .normal fstB, ⟨k, r⟩,
    ⟨_, rAhead⟩ =>
    obtain ⟨tyRes, inv, holds⟩ := by simpa only [sig] using r
    obtain ⟨t, ht, unit⟩ := tyRes
    obtain ⟨-, invAhead, -⟩ := by simpa only [sig] using rAhead
    obtain rfl := ready.tyIs t ht
    exact
      ⟨fstB, fun h => pre (Ends.seqs_cons ⟨fuel, exec⟩ h), ready.keeps hHome k, inv, invAhead.cost,
        ht, unit, k.reads hHome.home.dest, (holds _ · ht)⟩
  | .branch _ _, ⟨_, signal, _⟩, _ | .ret _ _, ⟨_, signal, _⟩, _ => simp [sig] at signal

/-! ## The `let` -/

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
  obtain ⟨targets, h1⟩ := simExBind_ok (by simpa only [Borrow.borrowExp] using borrowed)
  obtain ⟨rBody, h2⟩ := simExBind_ok h1.2
  exact ⟨targets, h1.1, rBody, h2.1⟩

/-- Context for dispatching a `let` body after `Before.intoHome`. This is a mix of data and proof
obligations. -/
private structure LetAfterCtx (width : Width) where
  /-- initializer `IntoHomeCtx` -/
  ihCtx : IntoHomeCtx width
  /-- Flat state after computing the home address -/
  fstH : Flat.State width.bits
  /-- allocator state after lowering the body -/
  aAfter : Alloc
  /-- body expression of the `let` -/
  body : Exp
  /-- overall Core outcome of the `let` -/
  out : Core.Outcome
  /-- no trailing statements follow the body -/
  tailNil : ihCtx.tailStmts = []

/-- Dispatches a `let` after `Before.intoHome`: an abrupt initializer stops directly, while a
normal initializer evaluates `body` and runs `ScopeBracket.run` through `norm.cont`. -/
private theorem letIn_after_bound {width : Width} (c : LetAfterCtx width)
    (hOut : IntoHomeOut c.ihCtx c.fstH)
    (eval :
      (match some c.ihCtx.outPart with
        | some ⟨.normal v, stB⟩ => (c.body.eval c.ihCtx.base.run.core (stB.push v)).map Outcome.pop
        | some ⟨sig, stB⟩ => some ⟨sig, stB⟩
        | none => none) =
        some c.out)
    (onNormal :
      ∀ {v stB fstB outBody},
        c.ihCtx.outPart = ⟨.normal v, stB⟩ →
          c.body.eval c.ihCtx.base.run.core (stB.push v) = some outBody →
          IntoHomeNormal c.ihCtx c.fstH fstB v →
          Inv c.ihCtx.base.run c.ihCtx.base.low.scope c.ihCtx.allocPart stB fstB →
          ∃ chkB,
            ScopeBody.Ready
              ⟨⟨⟨c.ihCtx.base.run, c.ihCtx.base.low.scope, c.ihCtx.base.low.before, stB,
                    c.ihCtx.base.flatState⟩,
                  c.ihCtx.allocEnd, c.ihCtx.var, c.ihCtx.base.low.dest, v, fstB⟩,
                c.aAfter, c.body, c.ihCtx.nextStmt, c.ihCtx.base.chk, chkB, outBody⟩) :
    ∃ fuel,
      Finish c.ihCtx.base.run c.ihCtx.base.low.scope c.ihCtx.base.low.before c.ihCtx.base.chk.ty
        c.ihCtx.base.low.dest c.ihCtx.base.flatState c.out
        (Flat.exec c.ihCtx.base.run.flat fuel c.ihCtx.base.low.code c.ihCtx.base.flatState) := by
  cases hPart : c.ihCtx.outPart with
  | mk sig stB =>
    cases sig with
    | brk
    | cont
    | ret _ =>
      simp only [hPart, Option.some.injEq] at eval
      rw [← eval, ← hPart]
      exact hOut.stops (by simp [hPart])
    | normal v =>
      simp only [hPart] at eval
      obtain ⟨fstB, norm⟩ := hOut.normal v (by simp [hPart])
      cases evalBody : c.body.eval c.ihCtx.base.run.core (stB.push v) with
      | none => simp [evalBody] at eval
      | some outBody =>
        simp only [evalBody, Option.map_some, Option.some.injEq] at eval
        rw [← eval]
        have invB : Inv c.ihCtx.base.run c.ihCtx.base.low.scope c.ihCtx.allocPart stB fstB := by
          have hSt := congrArg Outcome.state hPart
          dsimp only at hSt
          rw [← hSt]
          exact norm.inv
        obtain ⟨_, bodyOk⟩ := onNormal hPart evalBody norm invB
        obtain ⟨fuelBody, fin⟩ := ScopeBracket.run bodyOk
        obtain ⟨-, fuel, exec⟩ := norm.cont ⟨fin.fueled, fuelBody, by simp [c.tailNil, seqs]⟩
        exact ⟨fuel, by simpa only [exec] using fin⟩

/-- Context for decomposing borrow-alias visits of a `let` expression. This is data. -/
private structure LetVisitCtx where
  /-- Core execution context -/
  ctx : Core.Ctx
  /-- type of the bound variable -/
  ty : Ty
  /-- bound initializer expression -/
  bound : Exp
  /-- body expression -/
  body : Exp
  /-- Core state before the `let` -/
  st : State

/-- Splits the sound visits of a `let` into visits of its bound term and visits of its body. -/
private theorem letIn_visits {width : Width} {vc : LetVisitCtx} {outB : Core.Outcome}
    (soundLet :
      ∀ visit ∈ Borrow.NoAlias.visits vc.ctx (.letIn vc.ty vc.bound vc.body) vc.st,
        VisitOk width vc.ctx visit)
    (evalBound : vc.bound.eval vc.ctx vc.st.tick = some outB) :
    (∀ visit ∈ Borrow.NoAlias.visits vc.ctx vc.bound vc.st.tick, VisitOk width vc.ctx visit) ∧
      ∀ v stB,
        outB = ⟨.normal v, stB⟩ →
          ∀ visit ∈ Borrow.NoAlias.visits vc.ctx vc.body (stB.push v),
            VisitOk width vc.ctx visit := by
  rw [Borrow.NoAlias.visits.eq_def] at soundLet
  dsimp only at soundLet
  rw [evalBound] at soundLet
  exact
    ⟨fun v m => soundLet v (List.mem_cons_of_mem _ (List.mem_append_left _ m)), fun v stB hEq w m =>
      soundLet w
        (List.mem_cons_of_mem _
          (by
            rw [hEq]
            exact List.mem_append_right _ m))⟩

/-- Observed normal execution of a `let` initializer and body used by `letIn_escape`. This is a
mix of data and proof obligations. -/
private structure LetEscapeObs where
  /-- visit context for the `let` -/
  vc : LetVisitCtx
  /-- value produced by the initializer -/
  val : Val
  /-- Core state after the initializer -/
  stB : State
  /-- Core outcome of the body -/
  outBody : Core.Outcome
  /-- initializer evaluates normally to `(val, stB)` -/
  evalBound : vc.bound.eval vc.ctx vc.st.tick = some ⟨.normal val, stB⟩
  /-- body evaluates to `outBody` -/
  evalBody : vc.body.eval vc.ctx (stB.push val) = some outBody

/-- A normal `let` body value holds no reference to the popped variable, by `Visit.valueBelow`. -/
private theorem letIn_escape {width : Width} {e : LetEscapeObs}
    (soundLet :
      ∀ visit ∈ Borrow.NoAlias.visits e.vc.ctx (.letIn e.vc.ty e.vc.bound e.vc.body) e.vc.st,
        VisitOk width e.vc.ctx visit)
    {v' : Val} (sig : e.outBody.signal = .normal v') :
    Borrow.NoAlias.pointsBelow e.vc.st.cells.length v' = true :=
  (soundLet _ (visits_self _ _ _)).2 v' e.outBody.state.pop
    (by
      simp only [Exp.eval, e.evalBound, e.evalBody, Option.map_some, Option.some.injEq]
      cases hOut : e.outBody
      rw [hOut] at sig
      simp only [Outcome.pop] at sig ⊢
      subst sig
      rfl)

/-- A `let` simulates when its bound term and its body do; its value holds no reference to its
variable by `Visit.valueBelow` at its visit. The bound term runs into the variable's home via
`Before.intoHome`; when it finishes normally, `ScopeBracket.run` binds the variable, runs the body,
and drops it from the body's finish. -/
public theorem letIn_sim (width : Width) {ty : Ty} {bound body : Exp}
    (simBound : ExpSim width bound) (simBody : ExpSim width body) :
    ExpSim width (.letIn ty bound body) := by
  intro run low chk st fst out before eval
  obtain ⟨_, inner, afterEq⟩ := withinScope_ok (by simpa only [lowerExp_letIn] using before.lowered)
  obtain ⟨vhome, aHome, hHome⟩ := simBind_ok inner
  obtain ⟨hdPair, aBound, hDest⟩ := simBind_ok hHome.2
  obtain ⟨boundCode, aBody, hBound⟩ := simBind_ok hDest.2
  obtain ⟨bodyCode, aAfter, hBody⟩ := simBind_ok hBound.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hBody.2
  let nv : Var := ⟨ty, vhome, true⟩
  obtain ⟨tyBound, hTyped⟩ := typed_let before.typed
  obtain ⟨targets, borrowBound, borrowBody⟩ := borrowed_letIn before.borrowed
  have gBound := simGrows_lowerExp hBound.1
  have gBody := simGrows_lowerExp hBody.1
  have fitsAll : aAfter.dataMax ≤ run.dataBytes := by simpa [afterEq] using before.fits
  have workAll : aAfter.work ≤ run.work := by simpa [afterEq] using before.workFits
  simp only [Exp.eval] at eval
  cases evalBound : bound.eval run.core st.tick with
  | none => simp [evalBound] at eval
  | some outB =>
    let vc : LetVisitCtx := ⟨run.core, ty, bound, body, st⟩
    obtain ⟨soundBound, soundBody⟩ := letIn_visits (vc := vc) before.sound evalBound
    have calBound :=
      before.callees.mono (show SitesWithin bound (.letIn ty bound body) by sites_within)
    let ihCtx : IntoHomeCtx width :=
      ⟨⟨run, low, chk, st, fst⟩, .letIn ty bound body, bound, nv, low.before, aBound, aBody,
        hdPair.1, boundCode, bodyCode, [], hdPair.2,
        ⟨chk.ctx, tyBound, chk.loans,
          chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body⟩,
        outB⟩
    obtain ⟨fstH, hOut⟩ :=
      Before.intoHome (c := ihCtx)
        ⟨before, Alloc.Grows.refl _,
          homeShape ⟨low.scope.width, ty, low.before, aHome, aBound, vhome, hdPair.1, hdPair.2⟩
            hHome.1 hDest.1,
          Nat.le_trans (gBound.trans gBody).size fitsAll, codeEq.symm, fun t ht =>
          (hTyped.someImp t ht).1, fun _ inv dest =>
          ⟨hBound.1, Nat.le_trans gBody.size fitsAll, Nat.le_trans gBody.work workAll, hTyped.bound,
            ⟨targets, borrowBound⟩, before.agrees, calBound, inv, soundBound, dest⟩,
          simBound, evalBound⟩
    rw [evalBound] at eval
    exact
      letIn_after_bound ⟨ihCtx, fstH, aAfter, body, out, rfl⟩ hOut eval
        fun hEq evalBody norm invB =>
        ⟨⟨chk.ctx.push ty .local, chk.ty,
            targets.map (fun t => ⟨(chk.ctx.push ty .local).vars.length - 1, t⟩) ++ chk.loans,
            chk.liveAfter⟩,
          ⟨norm.keeps, before.inv.allocated,
            hOut.home.fresh aBody gBound (Nat.le_trans gBody.size fitsAll),
            invB.realloc before.inv.allocated,
            hOut.home.holds _ _ _ norm.kept norm.unitImp norm.holds⟩,
          simBody, soundBody _ _ hEq, fun inv dest =>
          ⟨hBody.1, fitsAll, workAll, (hTyped.someImp _ norm.tyEq).2, borrowBody,
            before.agrees.push nv rfl, before.callees.mono (by sites_within), inv,
            soundBody _ _ hEq, dest⟩,
          before.dest, fun _ h => h, fun v' sig => by
          rw [← before.inv.cells.1]
          exact letIn_escape (e := ⟨vc, _, _, _, by rwa [← hEq], evalBody⟩) before.sound sig,
          evalBody⟩

/-- A convention gives the parameters the classes of their types and the result its class. -/
public theorem ofSig_parts {width : Width} {sig : Sig} {conv : Convention}
    (h : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
  simp only [Convention.ofSig] at h
  obtain ⟨params, h1⟩ := simExBind_ok h
  obtain ⟨res, h2⟩ := simExBind_ok h1.2
  simp only [pure, Except.pure, Except.ok.injEq] at h2
  rw [← h2.2]
  exact ⟨h1.1, h2.1⟩

end Millipede.Lower.Sim
