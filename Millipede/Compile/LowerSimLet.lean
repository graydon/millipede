module

public import Millipede.Compile.LowerSimLoop
import Millipede.Meta.ProofTactics

/-!
# The simulation of a `let`

`letIn_sim` proves that a `let` simulates when its bound term and its body do. `homeShape` and
`letHome` classify the fresh storage allocated by `homeFor` and `homeDest`, `Before.intoHome` runs
an initializer expression into that fresh home (reused by `LowerSimAssign`), and `ScopeBracket.run`
from `LowerSimScope` pushes the bound variable, executes the body, and pops the variable back into
the enclosing term's `Finish`.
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

/-- `LetHome` for a two-slot (wide scalar or slice) variable home. -/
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
private structure FrameHome (width : Width) (nv : Var) (alloc : Alloc) where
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
  allocOk : allocData width nv.ty alloc = .ok (off, after)

section letFrame

-- Shared target width, state invariant context, and newly bound variable for frame-allocated homes.
variable {width : Width} {c : InvStateCtx width} {nv : Var}

/-- `DestOk` for a frame-allocated home whose address sits in `fh.after.nextSlot`. -/
private theorem letHome_frame_dest (inv : Inv c.run c.scope c.alloc c.state c.flatState)
    (fh : FrameHome width nv c.alloc)
    (fhome : FreshHome c.run c.alloc { fh.after with nextSlot := fh.after.nextSlot + 1 } nv)
    (addrVal :
      0 < nv.ty.size width →
        ((c.flatState.frame.set fh.after.nextSlot
                  (BitVec.ofNat width.bits (c.flatState.frame.dataAddr + fh.off))).slots
              fh.after.nextSlot).toNat =
          c.run.dataAddr + fh.off) :
    DestOk c.run c.scope { fh.after with nextSlot := fh.after.nextSlot + 1 }
      { c.flatState with
        frame :=
          c.flatState.frame.set fh.after.nextSlot
            (BitVec.ofNat width.bits (c.flatState.frame.dataAddr + fh.off)) }
      nv.ty (.mem fh.after.nextSlot 0) := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok fh.allocOk
  have span :=
    fhome.span inv (s := ⟨c.run.dataAddr + fh.off, nv.ty.size width, nv.writable⟩)
      (by simp [varCell, fh.homeEq, Cell.span])
  have tFresh := inv_newSlot inv (by omega : c.alloc.nextSlot ≤ fh.after.nextSlot)
  have endBound := span.2.2.1
  dsimp only at endBound
  refine ⟨by simpa [destSlots] using tFresh.2, ?_, ⟨by simpa [destSlots] using tFresh.1, ?_⟩, ?_⟩
  · cases hty : nv.ty <;> simp only [destFits] <;>
      first
      | rfl
      | exact absurd hty fh.notUnit
      | exact absurd hty (fh.notSlice _ _)
  · intro cell hc s hs pos
    cases hc
    cases hs
    dsimp only at pos
    rw [effectiveAddr_ofNat (base := c.run.dataAddr + fh.off) (by omega) (addrVal pos)]
    exact
      ⟨by simp, by
        dsimp only
        omega, by simpa [Span.disjoint] using span.1⟩
  · intro _ _ hd pos
    cases hd
    rw [addrVal pos]
    omega

end letFrame

/-- `LetHome` for a variable placed in the data block via `allocData`. -/
private theorem letHome_frame {width : Width} {c : InvStateCtx width} {nv : Var}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) (fh : FrameHome width nv c.alloc)
    (fits : fh.after.dataMax ≤ c.run.dataBytes) :
    ∃ fst',
      Reaches c.run.flat (.frameAddr fh.after.nextSlot fh.off) c.flatState fst' ∧
        LetHomeFresh c.run c.scope c.alloc { fh.after with nextSlot := fh.after.nextSlot + 1 } nv
          (.mem fh.after.nextSlot 0) c.flatState fst' := by
  obtain ⟨offLe, top, tSlot⟩ := allocData_ok fh.allocOk
  have growsA := grows_allocData width nv.ty c.alloc fh.off fh.after fh.allocOk
  have dataTop := growsA.fit inv.allocated.top
  have blockEnd := inv.runOk.blockEnd
  have vc :
    varCell width c.run.dataAddr nv = ⟨nv.ty, .mem (c.run.dataAddr + fh.off), nv.writable⟩ := by
    simp [varCell, fh.homeEq]
  let fst' : Flat.State width.bits :=
    { c.flatState with
      frame :=
        c.flatState.frame.set fh.after.nextSlot
          (BitVec.ofNat width.bits (c.flatState.frame.dataAddr + fh.off)) }
  have mkFresh :
    ∀ a₃,
      Alloc.Grows { fh.after with nextSlot := fh.after.nextSlot + 1 } a₃ →
        a₃.dataMax ≤ c.run.dataBytes → FreshHome c.run c.alloc a₃ nv :=
    fun a₃ g fa =>
    ⟨(growsA.trans (Alloc.Grows.bump fh.after 1)).trans g, fa, by simp [vc, Cell.slots],
      fun off' h => by
      simp only [fh.homeEq, Home.frame.injEq] at h
      have := g.top
      dsimp only at this
      omega⟩
  have addrVal :
    0 < nv.ty.size width → (fst'.frame.slots fh.after.nextSlot).toNat = c.run.dataAddr + fh.off :=
    fun pos => by
    simp [fst', inv.dataAddr,
      Nat.mod_eq_of_lt (show c.run.dataAddr + fh.off < 2 ^ width.bits by omega)]
  have eff :
    ∀ fstB : Flat.State width.bits,
      fstB.frame.slots fh.after.nextSlot = fst'.frame.slots fh.after.nextSlot →
        0 < nv.ty.size width →
        effectiveAddr (fstB.frame.slots fh.after.nextSlot) 0 = c.run.dataAddr + fh.off :=
    fun fstB same pos => by
    rw [same]
    exact effectiveAddr_ofNat (base := c.run.dataAddr + fh.off) (by omega) (addrVal pos)
  refine
    ⟨fst', Reaches.frameAddr c.flatState fh.after.nextSlot fh.off, OnlyFresh.set (by omega) _,
      ⟨letHome_frame_dest inv fh (mkFresh _ (Alloc.Grows.refl _) fits) addrVal,
        fun homeOf fstB v same _ h => by
        rw [vc]
        obtain ⟨bytes, enc, read⟩ := h _ rfl
        have len := Ty.encodeIn_length width homeOf nv.ty v bytes enc
        by_cases pos : 0 < nv.ty.size width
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
    exact letHome_frame inv ⟨off, a, hHome, notSlice, notUnit, allocOk⟩ fits

/-! ## Moving between the scopes of a `let` -/

/-- What a term that writes a fresh destination above `a` leaves alone, from a later allocation
state, it leaves alone as a term that writes no destination, from `a`. -/
-- readability-allow: binders (public LowerSimLet API called by LowerCtExpr)
public theorem Keeps.fromFresh {width : Width} {run : Run width} {scope : Scope} {dest : Dest}
    {fst₀ fst : Flat.State width.bits} {a b : Alloc} {ty : Option Ty}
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

section intoHomeStop

-- Shared target width, initializer context, home-address state, and initializer outcome.
variable {width : Width} {c : IntoHomeCtx width} {fstH : Flat.State width.bits}
  {o : Flat.Outcome width.bits}

/-- Early-exit branch of `Before.intoHome`: when `c.part` stops without returning a value, the
enclosing term finishes directly with the same non-normal outcome. -/
private theorem intoHome_stop (ready : IntoHomeReady c)
    (fin : Finish c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH c.outPart o)
    (lift :
      (∀ mid, o ≠ .normal mid) →
        ∃ fuel', Flat.exec c.base.run.flat fuel' c.base.low.code c.base.flatState = o)
    (keeps :
      ∀ {fstB},
        Keeps c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB →
          Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstB) :
    (∀ v, c.outPart.signal ≠ .normal v) →
      ∃ fuel,
        Finish c.base.run c.base.low.scope c.base.low.before c.base.chk.ty c.base.low.dest
          c.base.flatState c.outPart
          (Flat.exec c.base.run.flat fuel c.base.low.code c.base.flatState) := by
  intro stops
  have notNorm : ∀ mid, o ≠ .normal mid := fun mid h => by
    subst h
    cases hsig : c.outPart.signal with
    | normal v => exact absurd hsig (stops v)
    | brk
    | cont
    | ret _ => exact (by simpa only [hsig] using fin.2 : False)
  obtain ⟨fuel', exec'⟩ := lift notNorm
  refine ⟨fuel', ?_⟩
  rw [exec']
  match o, fin with
  | .branch _ _, ⟨k, sig', inv⟩ =>
    exact ⟨(keeps k).weaken, sig', inv.realloc ready.before.inv.allocated⟩
  | .ret _ _, ⟨v', hRet⟩ =>
    exact ⟨v', hRet.1, hRet.2.1, hRet.2.2.realloc ready.before.inv.allocated⟩
  | .normal mid, _ => exact False.elim (notNorm mid rfl)

end intoHomeStop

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
  have keeps {fstB : Flat.State width.bits}
    (k : Keeps c.base.run c.base.low.scope c.allocPart c.chkPart.ty c.homeDest fstH fstB) :
    Keeps c.base.run c.base.low.scope c.base.low.before none .none c.base.flatState fstB :=
    (Keeps.tick.then (hHome.fresh.mono ready.grows.slots).keeps).then
      (k.fromFresh (ready.grows.trans gH)
        (fun n h => Nat.le_trans ready.grows.slots (hHome.home.slotsAbove n h))
        fun t cell ht hc s hs pos => by
        obtain rfl := ready.tyIs t ht
        exact
          Nat.le_trans (Nat.add_le_add_left ready.grows.top _)
            (hHome.home.bytesAbove cell hc s hs pos))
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
      intoHome_stop ready fin
        (fun notNorm =>
          let ⟨_, fuel', exec'⟩ :=
            pre (Ends.seqs_stop (ys := c.nextStmt :: c.tailStmts) ⟨fin.fueled, fuel, exec⟩ notNorm)
          ⟨fuel', exec'⟩)
        (fun k => keeps k),
      fun v sig => ?_⟩
  match o, fin, ahead with
  | .normal fstB, ⟨k, r⟩,
    ⟨_, rAhead⟩ =>
    obtain ⟨tyRes, inv, holds⟩ := by simpa only [sig] using r
    obtain ⟨t, ht, unit⟩ := tyRes
    obtain ⟨-, invAhead, -⟩ := by simpa only [sig] using rAhead
    obtain rfl := ready.tyIs t ht
    exact
      ⟨fstB, fun h => pre (Ends.seqs_cons ⟨fuel, exec⟩ h), keeps k, inv, invAhead.cost, ht, unit,
        k.reads hHome.home.dest, (holds _ · ht)⟩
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

section letBody

-- Shared width, initializer context, home and post-initializer states, and body outcome.
variable {width : Width} {ihCtx : IntoHomeCtx width} {fstH fstB : Flat.State width.bits} {v : Val}
  {stB : State} {aAfter : Alloc} {body : Exp} {chkB : Checked} {outBody out : Core.Outcome}
  {ctx : Core.Ctx} {ty : Ty} {bound : Exp} {st : State} {outB : Core.Outcome}

/-- Dispatches a `let` after `Before.intoHome`: an abrupt initializer stops directly, while a
normal initializer evaluates `body` and runs `ScopeBracket.run` through `norm.cont`. -/
private theorem letIn_after_bound (hTail : ihCtx.tailStmts = []) (hOut : IntoHomeOut ihCtx fstH)
    (eval :
      (match some ihCtx.outPart with
        | some ⟨.normal v, stB⟩ => (body.eval ihCtx.base.run.core (stB.push v)).map Outcome.pop
        | some ⟨sig, stB⟩ => some ⟨sig, stB⟩
        | none => none) =
        some out)
    (onNormal :
      ∀ {v stB fstB outBody},
        ihCtx.outPart = ⟨.normal v, stB⟩ →
          body.eval ihCtx.base.run.core (stB.push v) = some outBody →
          IntoHomeNormal ihCtx fstH fstB v →
          ∃ chkB,
            ScopeBody.Ready
              ⟨⟨⟨ihCtx.base.run, ihCtx.base.low.scope, ihCtx.base.low.before, stB,
                    ihCtx.base.flatState⟩,
                  ihCtx.allocEnd, ihCtx.var, ihCtx.base.low.dest, v, fstB⟩,
                aAfter, body, ihCtx.nextStmt, ihCtx.base.chk, chkB, outBody⟩) :
    ∃ fuel,
      Finish ihCtx.base.run ihCtx.base.low.scope ihCtx.base.low.before ihCtx.base.chk.ty
        ihCtx.base.low.dest ihCtx.base.flatState out
        (Flat.exec ihCtx.base.run.flat fuel ihCtx.base.low.code ihCtx.base.flatState) := by
  cases hPart : ihCtx.outPart with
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
      cases evalBody : body.eval ihCtx.base.run.core (stB.push v) with
      | none => simp [evalBody] at eval
      | some outBody =>
        simp only [evalBody, Option.map_some, Option.some.injEq] at eval
        subst eval
        obtain ⟨_, bodyOk⟩ := onNormal hPart evalBody norm
        obtain ⟨fuelBody, fin⟩ := ScopeBracket.run bodyOk
        obtain ⟨-, fuel, exec⟩ := norm.cont ⟨fin.fueled, fuelBody, by simp [hTail, seqs]⟩
        exact ⟨fuel, by simpa only [exec] using fin⟩

/-- Splits the sound visits of a `let` into visits of its bound term and visits of its body. -/
private theorem letIn_visits
    (soundLet :
      ∀ visit ∈ Borrow.NoAlias.visits ctx (.letIn ty bound body) st, VisitOk width ctx visit)
    (evalBound : bound.eval ctx st.tick = some outB) :
    (∀ visit ∈ Borrow.NoAlias.visits ctx bound st.tick, VisitOk width ctx visit) ∧
      ∀ v stB,
        outB = ⟨.normal v, stB⟩ →
          ∀ visit ∈ Borrow.NoAlias.visits ctx body (stB.push v), VisitOk width ctx visit := by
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

/-- A normal `let` body value holds no reference to the popped variable, by `Visit.valueBelow`. -/
private theorem letIn_escape
    (soundLet :
      ∀ visit ∈ Borrow.NoAlias.visits ctx (.letIn ty bound body) st, VisitOk width ctx visit)
    (evalBound : bound.eval ctx st.tick = some ⟨.normal v, stB⟩)
    (evalBody : body.eval ctx (stB.push v) = some outBody) :
    ∀ v', outBody.signal = .normal v' → Borrow.NoAlias.pointsBelow st.cells.length v' = true := by
  intro v' sig
  exact
    (soundLet _ (visits_self _ _ _)).2 v' outBody.state.pop
      (by
        simp only [Exp.eval, evalBound, evalBody, Option.map_some, Option.some.injEq]
        cases outBody
        simp only [Outcome.pop] at sig ⊢
        subst sig
        rfl)

end letBody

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
    obtain ⟨soundBound, soundBody⟩ := letIn_visits before.sound evalBound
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
      letIn_after_bound (ihCtx := ihCtx) (aAfter := aAfter) (body := body) (out := out) rfl hOut
        eval fun hEq evalBody norm =>
        ⟨⟨chk.ctx.push ty .local, chk.ty,
            targets.map (fun t => ⟨(chk.ctx.push ty .local).vars.length - 1, t⟩) ++ chk.loans,
            chk.liveAfter⟩,
          ⟨norm.keeps, before.inv.allocated,
            hOut.home.fresh aBody gBound (Nat.le_trans gBody.size fitsAll), by
            have hSt := congrArg Outcome.state hEq
            dsimp only at hSt ⊢
            rw [← hSt]
            exact norm.inv.realloc before.inv.allocated,
            hOut.home.holds _ _ _ norm.kept norm.unitImp norm.holds⟩,
          simBody, soundBody _ _ hEq, fun inv dest =>
          ⟨hBody.1, fitsAll, workAll, (hTyped.someImp _ norm.tyEq).2, borrowBody,
            before.agrees.push nv rfl, before.callees.mono (by sites_within), inv,
            soundBody _ _ hEq, dest⟩,
          before.dest, fun _ h => h, fun v' sig => by
          rw [← before.inv.cells.1]
          exact letIn_escape before.sound (by rwa [← hEq]) evalBody v' sig, evalBody⟩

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
