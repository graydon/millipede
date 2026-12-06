module

public import Millipede.Compile.LowerSimLoop

/-!
# The simulation of a `let`

`letIn_sim` proves that a `let` simulates when its bound term and its body do, given
`LetEscape.Statement`, which says that a `let`'s value holds no reference to the variable the
`let` binds. `lower` gives the new variable a home with `homeFor`, lowers the bound term into the
home's destination with `homeDest` and lowers the body in the scope with the variable, into the
`let`'s destination.

The proof runs the bound term with the home as a fresh destination, which `letHome` shows it is,
so that the home holds the bound value afterwards, and the home is a `FreshHome`. `Inv.push`
then binds the variable and the body runs in the scope with it. `Finish.leaveLet` turns the
body's finish into the `let`'s: `Inv.pop` drops the variable, `Keeps.pop` carries what the body
kept to the `let`'s scope, and a value the body leaves at a fresh destination is held in the
`let`'s scope because it holds no reference to the variable, which `LetEscape.Statement` gives.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## The lowered `let` -/

/-- The pieces of a `let`'s lowered code. This is data. -/
structure LetCode where
  /-- the new variable's home -/
  home : Home
  /-- the allocation state after the home -/
  afterHome : Alloc
  /-- the code that computes the address of the home's destination -/
  homeCode : Flat.Stmt
  /-- the home's destination -/
  homeDest : Dest
  /-- the allocation state the bound term is lowered from -/
  inBound : Alloc
  /-- the bound term's code -/
  bound : Flat.Stmt
  /-- the allocation state the body is lowered from -/
  inBody : Alloc
  /-- the body's code -/
  body : Flat.Stmt
  /-- the allocation state after the body -/
  afterBody : Alloc

/-- The new variable of a `let` of type `ty`. -/
def LetCode.var (c : LetCode) (ty : Ty) : Var := ⟨ty, c.home, true⟩

/-- What `lower` did with a `let`: the pieces of its code, each lowered from the allocation state
the one before left. This is proof-only evidence. -/
structure LetCode.Ok (ty : Ty) (bound body : Exp) (low : Lowered) (c : LetCode) : Prop where
  /-- the new variable's home -/
  home : homeFor low.scope.width ty (borrowsAt 0 body) low.before = .ok (c.home, c.afterHome)
  /-- the home's destination -/
  dest : Lower.homeDest ty c.home c.afterHome = .ok ((c.homeCode, c.homeDest), c.inBound)
  /-- the bound term, into the home -/
  bound : lowerExp low.scope bound c.homeDest c.inBound = .ok (c.bound, c.inBody)
  /-- the body, in the scope with the variable -/
  body : lowerExp (low.scope.push (c.var ty)) body low.dest c.inBody = .ok (c.body, c.afterBody)
  /-- the allocation state after the `let` gives back the variable's bytes -/
  after : low.after = { c.afterBody with dataTop := low.before.dataTop }
  /-- the `let`'s code -/
  code : low.code = seqs [.tick 1, c.homeCode, c.bound, c.body]

/-- How `lower` lowers a `let`. -/
theorem lowered_let {ty : Ty} {bound body : Exp} {low : Lowered}
    (h : lowerExp low.scope (.letIn ty bound body) low.dest low.before = .ok (low.code, low.after)) :
    ∃ c : LetCode, c.Ok ty bound body low := by
  simp only [lowerExp] at h
  obtain ⟨a₁, inner, after⟩ := withinScope_ok h
  simp only [M.bind_ok] at inner
  obtain ⟨home, a₂, homeOk, ⟨hc, hd⟩, a₃, destOk, b, a₄, boundOk, rest, a₅, bodyOk, pureOk⟩ := inner
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 pureOk
  exact ⟨⟨home, a₂, hc, hd, a₃, b, a₄, rest, _⟩,
    { home := homeOk, dest := destOk, bound := boundOk, body := bodyOk, after := after
      code := codeEq.symm }⟩

/-- How the type checker sees a `let`: the bound term's type, which is the variable's whenever it
is some type, and the body's type in the context with the variable, which is the `let`'s. -/
theorem typed_let {ctx : Check.Ctx} {ty : Ty} {bound body : Exp} {t : Option Ty}
    (h : Check.typeOf ctx (.letIn ty bound body) = .ok t) :
    ∃ tyBound, Check.typeOf ctx bound = .ok tyBound ∧ (tyBound = none → t = none) ∧
      ∀ tb, tyBound = some tb → tb = ty ∧ Check.typeOf (ctx.push ty .local) body = .ok t := by
  simp only [Check.typeOf] at h
  cases hloc : Check.localTyOk ty <;>
    simp only [hloc, Bool.false_eq_true, ite_false, ite_true, pure, Except.pure, bind,
      Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · cases h
  cases hout : Check.assignsOutside 0 bound <;>
    simp only [hout, Bool.false_eq_true, ite_false, ite_true] at h
  · cases typed : Check.typeOf ctx bound with
    | error e => simp [typed] at h
    | ok tyBound =>
      refine ⟨tyBound, rfl, fun none => ?_, fun tb some => ?_⟩
      · subst none; simp_all
      · subst some
        simp only [typed] at h
        split at h
        · next same => exact ⟨by simpa using same, h⟩
        · cases h
  · cases h

/-- How the borrow checker sees a `let`: its bound term with the levels the body uses live after
it, and its body in the context with the variable and the loans of the bound value. -/
theorem borrowed_let {chk : Checked} {ty : Ty} {bound body : Exp}
    (h : ∃ result, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter (.letIn ty bound body) =
      .ok result) :
    ∃ targets, Borrow.borrowExp chk.ctx chk.loans
        (chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body) bound = .ok targets ∧
      ∃ result, Borrow.borrowExp (chk.ctx.push ty .local)
        (targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans)
        chk.liveAfter body = .ok result := by
  obtain ⟨result, h⟩ := h
  simp only [Borrow.borrowExp, except_bind_ok] at h
  obtain ⟨targets, boundOk, value, bodyOk, -⟩ := h
  exact ⟨targets, boundOk, value, bodyOk⟩

/-! ## The new variable's home -/

/-- The homes `homeFor` and `homeDest` give a variable of type `ty`: nowhere for `Unit`, a new
slot for a word, two new slots for a slice, or new bytes of the data block whose address the
code puts in a new slot. This is proof-only evidence. -/
inductive HomeShape (width : Width) (ty : Ty) (alloc : Alloc) :
    Home → Flat.Stmt → Dest → Alloc → Prop where
  /-- a variable of `Unit` lives nowhere -/
  | none : ty = .unit → HomeShape width ty alloc .none .skip .none alloc
  /-- a word lives in a new slot -/
  | slot : Ty.isWord ty = true →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.slot alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 1 }
  /-- a slice lives in two new slots -/
  | pair (exclusive : Bool) (elem : Ty) : ty = .slice exclusive elem →
      HomeShape width ty alloc (.slot alloc.nextSlot) .skip (.pair alloc.nextSlot)
        { alloc with nextSlot := alloc.nextSlot + 2 }
  /-- anything else but a slice lives in new bytes of the data block -/
  | frame (off : Nat) (a : Alloc) : (∀ e x, ty ≠ .slice e x) → ty ≠ .unit →
      allocData width ty alloc = .ok (off, a) →
      HomeShape width ty alloc (.frame off) (.frameAddr a.nextSlot off) (.mem a.nextSlot 0)
        { a with nextSlot := a.nextSlot + 1 }

/-- `homeFor` and `homeDest` give one of the homes `HomeShape` lists. -/
theorem homeShape {width : Width} {ty : Ty} {borrowed : Bool} {alloc a₁ a₂ : Alloc} {home : Home}
    {hc : Flat.Stmt} {hd : Dest} (homeOk : homeFor width ty borrowed alloc = .ok (home, a₁))
    (destOk : Lower.homeDest ty home a₁ = .ok ((hc, hd), a₂)) : HomeShape width ty alloc home hc hd a₂ := by
  -- a home in the data block
  have frame : ∀ off, allocData width ty alloc = .ok (off, a₁) → home = .frame off →
      (∀ e x, ty ≠ .slice e x) → ty ≠ .unit → HomeShape width ty alloc home hc hd a₂ := by
    intro off alloc' rfl notSlice notUnit
    simp only [Lower.homeDest, M.bind_ok] at destOk
    obtain ⟨t, a₃, tOk, pureOk⟩ := destOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 tOk
    obtain ⟨eq, rfl⟩ := M.pure_ok.1 pureOk
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact .frame off a₁ notSlice notUnit alloc'
  cases ty with
  | unit =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 homeOk
    obtain ⟨eq, rfl⟩ := M.pure_ok.1 destOk
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact .none rfl
  | slice exclusive elem =>
    simp only [homeFor, M.bind_ok] at homeOk
    obtain ⟨n, a₃, nOk, m, a₄, mOk, pureOk⟩ := homeOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 nOk
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 mOk
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 pureOk
    obtain ⟨eq, rfl⟩ := M.pure_ok.1 destOk
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact .pair exclusive elem rfl
  | scalar _ | ref _ _ =>
    simp only [homeFor] at homeOk
    split at homeOk
    · simp only [M.bind_ok] at homeOk
      obtain ⟨off, a₃, offOk, pureOk⟩ := homeOk
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 pureOk
      exact frame off offOk rfl (by simp) (by simp)
    · simp only [M.bind_ok] at homeOk
      obtain ⟨n, a₃, nOk, pureOk⟩ := homeOk
      obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 nOk
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 pureOk
      obtain ⟨eq, rfl⟩ := M.pure_ok.1 destOk
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact .slot rfl
  | arr _ _ | struct _ _ | enum _ _ | slots _ _ =>
    simp only [homeFor, M.bind_ok] at homeOk
    obtain ⟨off, a₃, offOk, pureOk⟩ := homeOk
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 pureOk
    exact frame off offOk rfl (by simp) (by simp)

/-- What a new variable's home gives, once the code that computes its destination's address has
run to `fst`: the destination is fresh storage for a value of the variable's type, a value held
there is held by the variable's cell as long as the address slot is kept, the home is a
`FreshHome` from `alloc` to any later allocation state that fits, and the destination's storage
lies above `alloc`. This is proof-only evidence. -/
structure LetHome {width : Width} (run : Run width) (scope : Scope) (alloc a₂ : Alloc) (nv : Var)
    (hd : Dest) (fst : Flat.State width.bits) : Prop where
  /-- the destination is fresh storage for the variable's value -/
  dest : DestOk run scope a₂ fst nv.ty hd .fresh
  /-- a value held at the destination is held by the variable's cell -/
  holds : ∀ (homeOf : Path → Option PathHome) (fstB : Flat.State width.bits) (v : Val),
    (∀ n ∈ destReads hd, fstB.frame.slots n = fst.frame.slots n) → (nv.ty = .unit → v = .unit) →
    (∀ cell, destCell fstB nv.ty hd = some cell → Holds width homeOf fstB cell v) →
    Holds width homeOf fstB (varCell run.dataAddr nv) v
  /-- the home is new storage -/
  fresh : ∀ a₃, Alloc.Grows a₂ a₃ → a₃.dataMax ≤ run.dataBytes → FreshHome run alloc a₃ nv
  /-- the destination's slots are new -/
  slotsAbove : ∀ n ∈ destSlots hd, alloc.nextSlot ≤ n
  /-- the destination's bytes are new -/
  bytesAbove : ∀ cell, destCell fst nv.ty hd = some cell → ∀ s, cell.span width = some s →
    0 < s.len → run.dataAddr + alloc.dataTop ≤ s.addr

/-- A home in slots or nowhere: its code does nothing, and a home in the data block: its code puts
the address of the home's bytes in a new slot. Either way the home is a `LetHome`. -/
theorem letHome {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {nv : Var} {hc : Flat.Stmt} {hd : Dest} {a₂ : Alloc} (writable : nv.writable = true)
    (shape : HomeShape scope.width nv.ty alloc nv.home hc hd a₂) (fits : a₂.dataMax ≤ run.dataBytes) :
    ∃ fst', Reaches run.flat hc fst fst' ∧ OnlyFresh alloc fst fst' ∧
      LetHome run scope alloc a₂ nv hd fst' := by
  have newSlot : ∀ n, alloc.nextSlot ≤ n →
      (∀ cell ∈ cellsOf run scope, n ∉ cell.slots) ∧ n ∉ hiddenSlots scope :=
    fun n le => ⟨fun cell hc hn => by
        have := (inv.allocated.slots n (List.mem_flatMap.2 ⟨cell, hc, hn⟩)).1; omega,
      fun hn => by have := inv.allocated.hidden n hn; omega⟩
  have notFresh : ∀ path, (Target.fresh = .place path) → False := fun _ h => nomatch h
  generalize homeEq : nv.home = home at shape
  cases shape with
  | none unit =>
    refine ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
      { dest := ⟨by simp [destSlots], rfl, fun _ => ⟨by simp [destSlots], by simp [destCell]⟩,
          (fun path h => nomatch h), (fun path h => nomatch h), by simp⟩
        holds := fun homeOf fstB v _ isUnit _ => by
          simp only [varCell, homeEq, Holds]; exact ⟨unit, isUnit unit⟩
        fresh := fun a₃ grows fitsAll => ⟨grows, fitsAll, by simp [varCell, homeEq, Cell.slots],
          by simp [homeEq]⟩
        slotsAbove := by simp [destSlots]
        bytesAbove := by simp [destCell] }⟩
  | slot word =>
    have vc : varCell run.dataAddr nv = ⟨nv.ty, .slot alloc.nextSlot, true⟩ := by
      simp only [varCell, homeEq, writable]; split <;> simp_all [Ty.isWord]
    refine ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
      { dest := ⟨by simpa [destSlots] using (newSlot _ (Nat.le_refl _)).2, by simpa [destFits],
          fun _ => ⟨by simpa [destSlots] using (newSlot _ (Nat.le_refl _)).1,
            by simp [destCell, Cell.span]⟩,
          (fun path h => nomatch h), (fun path h => nomatch h), by simp⟩
        holds := fun homeOf fstB v _ _ h => by rw [vc]; exact h _ (by simp [destCell])
        fresh := fun a₃ grows fitsAll =>
          ⟨(⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩ : Alloc.Grows alloc
              { alloc with nextSlot := alloc.nextSlot + 1 }).trans grows, fitsAll,
            fun n hn => by
              simp only [vc, Cell.slots, List.mem_singleton] at hn
              have := grows.slots; simp only at this; omega,
            by simp [homeEq]⟩
        slotsAbove := by simp [destSlots]
        bytesAbove := by simp [destCell, Cell.span] }⟩
  | pair exclusive elem slice =>
    have vc : varCell run.dataAddr nv = ⟨nv.ty, .pair alloc.nextSlot, true⟩ := by
      simp [varCell, homeEq, writable, slice]
    refine ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
      { dest := ⟨fun n hn => by
            simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl
            · exact ⟨by simp, (newSlot _ (Nat.le_refl _)).2⟩
            · exact ⟨by simp, (newSlot _ (Nat.le_succ _)).2⟩, by simp [destFits, slice],
          fun _ => ⟨fun n hn => by
            simp only [destSlots, List.mem_cons, List.not_mem_nil, or_false] at hn
            rcases hn with rfl | rfl
            · exact (newSlot _ (Nat.le_refl _)).1
            · exact (newSlot _ (Nat.le_succ _)).1, by simp [destCell, Cell.span]⟩,
          (fun path h => nomatch h), (fun path h => nomatch h), by simp⟩
        holds := fun homeOf fstB v _ _ h => by rw [vc]; exact h _ (by simp [destCell])
        fresh := fun a₃ grows fitsAll =>
          ⟨(⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩ : Alloc.Grows alloc
              { alloc with nextSlot := alloc.nextSlot + 2 }).trans grows, fitsAll,
            fun n hn => by
              simp only [vc, Cell.slots, List.mem_cons, List.not_mem_nil, or_false] at hn
              have := grows.slots; simp only at this; omega,
            by simp [homeEq]⟩
        slotsAbove := by simp [destSlots]
        bytesAbove := by simp [destCell, Cell.span] }⟩
  | frame off a notSlice notUnit alloc' =>
    rw [inv.scopeWidth] at alloc'
    obtain ⟨offLe, top, tSlot⟩ := allocData_ok alloc'
    have growsA := grows_allocData _ _ _ _ _ alloc'
    have dataMax : a.dataTop ≤ a.dataMax := growsA.fit inv.allocated.top
    simp only at fits
    have blockEnd := inv.runOk.blockEnd
    have dataAddr : fst.frame.dataAddr = run.dataAddr := inv.dataAddr
    -- the home's bytes end below `2 ^ bits`, and so does their address when there are some
    have below : run.dataAddr + off + nv.ty.size width ≤ 2 ^ width.bits := by omega
    have vc : varCell run.dataAddr nv = ⟨nv.ty, .mem (run.dataAddr + off), true⟩ := by
      simp [varCell, homeEq, writable]
    let fst' : Flat.State width.bits := { fst with frame := (fst.frame.set a.nextSlot
      (BitVec.ofNat width.bits (fst.frame.dataAddr + off))) }
    have eff : ∀ fstB : Flat.State width.bits, fstB.frame.slots a.nextSlot =
        fst'.frame.slots a.nextSlot → 0 < nv.ty.size width →
        effectiveAddr (fstB.frame.slots a.nextSlot) 0 = run.dataAddr + off := fun fstB same pos => by
      rw [same]
      have lt : run.dataAddr + off < 2 ^ width.bits := by omega
      exact effectiveAddr_ofNat (base := run.dataAddr + off) (by omega)
        (by simp [fst', dataAddr, Nat.mod_eq_of_lt lt])
    have home : ∀ a₃, Alloc.Grows { a with nextSlot := a.nextSlot + 1 } a₃ →
        a₃.dataMax ≤ run.dataBytes → FreshHome run alloc a₃ nv := fun a₃ grows fitsAll =>
      ⟨(growsA.trans (⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩ : Alloc.Grows a
          { a with nextSlot := a.nextSlot + 1 })).trans grows, fitsAll,
        by simp [vc, Cell.slots],
        fun off' h => by
          simp only [homeEq, Home.frame.injEq] at h
          subst h
          have := grows.top; simp only at this; omega⟩
    have span := (home _ (Alloc.Grows.refl _) fits).span inv
      (s := ⟨run.dataAddr + off, nv.ty.size width, true⟩) (by rw [vc]; rfl)
    have tFresh := newSlot a.nextSlot (by omega)
    refine ⟨fst', Reaches.frameAddr fst a.nextSlot off, OnlyFresh.set (by omega) _,
      { dest := ⟨by simpa [destSlots] using tFresh.2, ?_, fun _ => ⟨by simpa [destSlots] using tFresh.1,
            fun cell hc s hs pos => ?_⟩, (fun path h => nomatch h), (fun path h => nomatch h),
            fun a' o hd pos => ?_⟩
        holds := fun homeOf fstB v same _ h => ?_
        fresh := home
        slotsAbove := by simp [destSlots]; omega
        bytesAbove := fun cell hc s hs pos => ?_ }⟩
    · cases hty : nv.ty <;> simp_all [destFits]
    · simp only [destCell, Option.some.injEq] at hc
      subst hc
      simp only [Cell.span, Option.some.injEq] at hs
      subst hs
      simp only at pos
      rw [eff fst' rfl pos]
      exact ⟨by simp, by simp; omega, span.1⟩
    · simp only [Dest.mem.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp [fst', dataAddr, Nat.mod_eq_of_lt (show run.dataAddr + off < 2 ^ width.bits by omega)]
      omega
    · -- the home's bytes are where the destination's address slot points
      have holds := h _ rfl
      rw [vc]
      obtain ⟨bytes, enc, read⟩ := holds
      refine ⟨bytes, enc, ?_⟩
      have len := Ty.encodeIn_length width homeOf nv.ty v bytes enc
      by_cases pos : 0 < nv.ty.size width
      · rwa [eff fstB (same a.nextSlot (by simp [destReads])) pos] at read
      · rw [show bytes.length = 0 by omega] at read ⊢
        simp [Memory.readBytes] at read ⊢
        exact read
    · simp only [destCell, Option.some.injEq] at hc
      subst hc
      simp only [Cell.span, Option.some.injEq] at hs
      subst hs
      simp only at pos ⊢
      rw [eff fst' rfl pos]
      omega

/-! ## Moving between the scopes of a `let` -/

/-- What a term that writes a fresh destination above `a` leaves alone, from a later allocation
state, it leaves alone as a term that writes no destination, from `a`. -/
theorem Keeps.fromFresh {width : Width} {run : Run width} {scope : Scope} {a b : Alloc}
    {ty : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run scope b ty dest fst₀ fst)
    (grows : Alloc.Grows a b) (slots : ∀ n ∈ destSlots dest, a.nextSlot ≤ n)
    (bytes : ∀ t cell, ty = some t → destCell fst₀ t dest = some cell → ∀ s,
      cell.span width = some s → 0 < s.len → run.dataAddr + a.dataTop ≤ s.addr) :
    Keeps run scope a none .none fst₀ fst where
  slots n below cells _ := h.slots n (Nat.lt_of_lt_of_le below grows.slots) cells (fun hn => by
    have := slots n (by cases dest <;> simp_all [destWrites, destSlots]); omega)
  bytes addr lo hi cells _ := h.bytes addr lo (Nat.lt_of_lt_of_le hi
      (Nat.add_le_add_left grows.top _)) cells (fun t' cell ht hc s hs => by
    by_cases pos : 0 < s.len
    · have := bytes t' cell ht hc s hs pos
      simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt]
      omega
    · simp only [Span.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
        Nat.not_lt]
      omega)

/-- What a term leaves alone in a scope it leaves alone in the scope with one more variable, which
asks it to keep less. -/
theorem Keeps.push {width : Width} {run : Run width} {scope : Scope} {a : Alloc} {nv : Var}
    {ty : Option Ty} {dest : Dest} {fst₀ fst : Flat.State width.bits}
    (h : Keeps run scope a ty dest fst₀ fst) : Keeps run (scope.push nv) a ty dest fst₀ fst where
  slots n below cells notDest := h.slots n below (fun c hc hn => cells c (by
    rw [cellsOf_push]; exact List.mem_cons_of_mem _ hc) hn) notDest
  bytes addr lo hi cells notDest := h.bytes addr lo hi (fun c hc t ht => cells c (by
    rw [cellsOf_push]; exact List.mem_cons_of_mem _ hc) t ht) notDest

/-- A destination in a scope is one in the scope with one more variable whose storage lies above
the allocation state: its slots and bytes are not the variable's, and a place's home is the
same, because the variable is newer than every place's root. -/
theorem DestOk.push {width : Width} {run : Run width} {scope : Scope} {a : Alloc} {nv : Var}
    {fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {target : Target}
    (h : DestOk run scope a fst ty dest target)
    (slots : ∀ n ∈ (varCell run.dataAddr nv).slots, a.nextSlot ≤ n)
    (bytes : ∀ off, nv.home = .frame off → a.dataTop ≤ off) :
    DestOk run (scope.push nv) a fst ty dest target where
  below := h.below
  fits := h.fits
  fresh fresh := by
    obtain ⟨freeSlots, freeBytes⟩ := h.fresh fresh
    refine ⟨fun n hn cell hc => ?_, fun cell hc s hs pos => ?_⟩
    · rw [cellsOf_push] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · intro inCell
        have := slots n inCell
        have := (h.below n hn).1
        omega
      · exact freeSlots n hn cell hc
    · obtain ⟨lo, hi, apart⟩ := freeBytes cell hc s hs pos
      refine ⟨lo, hi, fun c hc' t ht => ?_⟩
      rw [cellsOf_push] at hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · -- the variable's bytes lie above the top the destination's bytes end below
        cases hh : nv.home with
        | none => simp [varCell, Cell.span, hh] at ht
        | slot n => cases hty : nv.ty <;> simp [varCell, Cell.span, hh, hty] at ht
        | frame off =>
          simp only [varCell, Cell.span, hh, Option.some.injEq] at ht
          subst ht
          have := bytes off hh
          simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          omega
      · exact apart c hc' t ht
  place path isPlace := by
    have place := h.place path isPlace
    -- the path's root is an outer cell, below the new one
    have rootLt : ∀ c, cellAt (cellsOf run scope) path.root = some c →
        cellAt (cellsOf run (scope.push nv)) path.root = some c := fun c hc => by
      rw [cellsOf_push, cellAt_cons _ (cellAt_index hc).1]; exact hc
    cases dest with
    | slot n | pair n =>
      obtain ⟨sel, c, hc, rest⟩ := place
      exact ⟨sel, c, rootLt c hc, rest⟩
    | none =>
      obtain ⟨sel, c, hc, rest⟩ := place
      exact ⟨sel, c, rootLt c hc, rest⟩
    | mem addr off =>
      obtain ⟨home, refs⟩ := place
      have lt : path.root < (cellsOf run scope).length := by
        unfold homeIn pathHome at home
        split at home
        · next hc => exact (cellAt_index hc).1
        · simp at home
      refine ⟨by simp only [homeIn, cellsOf_push, pathHome_cons _ lt]; exact home,
        fun c hc hn => ?_⟩
      rw [cellsOf_push] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · have := slots addr hn
        have := (h.below addr (by simp [destSlots])).1
        omega
      · exact refs c hc hn
  noRef := h.noRef
  noWrap := h.noWrap

/-- Setting an element past the head commutes with dropping the head. -/
theorem list_tail_set {α : Type} (l : List α) (n : Nat) (a : α) :
    (l.set (n + 1) a).tail = l.tail.set n a := by
  cases l <;> rfl

/-- Setting a place below the newest cell commutes with dropping the newest cell. -/
theorem State.set_pop {st st' : Core.State} {path : Path} {v : Val}
    (lt : path.root < st.cells.length - 1) (h : st.set path v = some st') :
    st.pop.set path v = some st'.pop := by
  simp only [State.set, State.cellAt] at h ⊢
  simp only [State.pop, List.length_tail, show path.root < st.cells.length - 1 from lt,
    show path.root < st.cells.length by omega, ite_true] at h ⊢
  rw [List.getElem?_tail, show st.cells.length - 1 - 1 - path.root + 1 =
    st.cells.length - 1 - path.root by omega]
  split at h
  · next cell hcell =>
    split at h
    · next cell' hset =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Option.some.injEq, State.mk.injEq, and_true]
      rw [show st.cells.length - 1 - path.root = (st.cells.length - 1 - 1 - path.root) + 1 by omega,
        list_tail_set]
    · simp at h
  · simp at h

/-- The checker's context with a `let`'s variable describes the scope with it. -/
theorem Agrees.push {scope : Scope} {ctx : Check.Ctx} (h : Agrees scope ctx) (ty : Ty) (home : Home)
    (writable : Bool) (binder : Check.Binder) :
    Agrees (scope.push ⟨ty, home, writable⟩) (ctx.push ty binder) where
  width := h.width
  vars := by simp [Scope.push, Check.Ctx.push, h.vars]
  inLoop := h.inLoop
  result := h.result
  resultClass := h.resultClass

/-! ## Leaving a `let` -/

/-- A place destination's root is a cell of the scope. -/
theorem DestOk.root {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {path : Path}
    (h : DestOk run scope alloc fst ty dest (.place path)) :
    path.root < (cellsOf run scope).length := by
  have place := h.place path rfl
  cases dest with
  | slot n | pair n | none =>
    obtain ⟨-, c, hc, -⟩ := place
    exact (cellAt_index hc).1
  | mem a o =>
    have home := place.1
    unfold homeIn pathHome at home
    split at home
    · next hc => exact (cellAt_index hc).1
    · simp at home

/-- Setting a place keeps the number of cells. -/
theorem State.set_length {st st' : Core.State} {path : Path} {v : Val} (h : st.set path v = some st') :
    st'.cells.length = st.cells.length := by
  simp only [State.set] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; simp
    · simp at h
  · simp at h

/-- What the code of a `let` before its body did, from the `let`'s state `fst` to the body's
state `fstB`: it kept what every term keeps and the slot of the destination's address, the
variable's storage is new, and the `let`'s destination and value are what its body needs. This is
proof-only evidence. -/
structure LetPrefix {width : Width} (run : Run width) (scope : Scope) (before inBody : Alloc)
    (nv : Var) (fst fstB : Flat.State width.bits) : Prop where
  /-- the code kept what every term keeps -/
  keeps : Keeps run scope before none .none fst fstB
  /-- the cells lie in storage allocated before the `let` -/
  allocated : Allocated run scope before
  /-- the variable's storage is new -/
  fresh : FreshHome run before inBody nv

/-- A body's finish in the scope with a `let`'s variable is the `let`'s finish in its own scope
once the variable is dropped, when the body's value holds no reference to the variable. -/
theorem Finish.leaveLet {width : Width} {run : Run width} {scope : Scope} {before inBody : Alloc}
    {nv : Var} {fst fstB : Flat.State width.bits} {ty : Option Ty} {dest : Dest} {target : Target}
    {out : Core.Outcome} {o : Flat.Outcome width.bits}
    (pre : LetPrefix run scope before inBody nv fst fstB)
    (destOk : ∀ t, ty = some t → DestOk run scope before fst t dest target ∧
      ∀ n ∈ destReads dest, fstB.frame.slots n = fst.frame.slots n)
    (escape : ∀ v, out.signal = .normal v → target = .fresh →
      Borrow.NoAlias.pointsBelow (cellsOf run scope).length v = true)
    (h : Finish run (scope.push nv) inBody ty dest target fstB out o) :
    Finish run scope before ty dest target fst out.pop o := by
  have keeps : ∀ {fstE : Flat.State width.bits},
      Keeps run (scope.push nv) inBody ty dest fstB fstE → Keeps run scope before ty dest fst fstE :=
    fun k => pre.keeps.trans (k.pop pre.fresh.grows (fun n hn => (pre.fresh.slots n hn).1)
      (fun off h => (pre.fresh.bytes off h).1)) (Alloc.Grows.refl _)
      (fun t ht => (destOk t ht).2)
  have popInv : ∀ {st : Core.State} {fstE : Flat.State width.bits},
      Inv run (scope.push nv) inBody st fstE → Inv run scope before st.pop fstE :=
    fun inv => inv.pop.realloc pre.allocated
  match o, h with
  | .normal fstE, ⟨k, rest⟩ =>
    refine ⟨keeps k, ?_⟩
    revert rest
    simp only [Outcome.pop]
    cases signal : out.signal with
    | normal v =>
      rintro ⟨tyOk, rest⟩
      refine ⟨tyOk, ?_⟩
      cases target with
      | fresh =>
        obtain ⟨inv, holds⟩ := rest
        refine ⟨popInv inv, fun t cell ht hc => (holds t cell ht hc).congrHome (fun path lt => ?_)
          (escape v signal rfl)⟩
        simp only [homeIn, cellsOf_push, pathHome_cons _ lt]
      | place path =>
        obtain ⟨st', set, inv⟩ := rest
        obtain ⟨t, ht, -⟩ := tyOk
        have root := (destOk t ht).1.root
        have len := inv.cells.1
        rw [cellsOf_push, List.length_cons, State.set_length set] at len
        exact ⟨st'.pop, State.set_pop (by omega) set, popInv inv⟩
    | _ => exact id
  | .branch depth fstE, ⟨k, signal, inv⟩ => exact ⟨keeps k, signal, popInv inv⟩
  | .ret vals fstE, ⟨v, signal, returns, inv⟩ => exact ⟨v, signal, returns, popInv inv⟩

/-! ## The `let` -/

/-- A `let`'s value holds no reference to the variable the `let` binds, so the value outlives the
variable. The borrow checker's escape check refuses a `let` whose body's value borrows its
variable, other than through a reference the variable holds, which points at an older cell. -/
def LetEscape.Statement : Prop :=
  ∀ (width : Width) (run : Run width) (low : Lowered) (chk : Checked) (ty : Ty) (bound body : Exp)
    (target : Target) (st : Core.State) (fst : Flat.State width.bits) (v : Val)
    (st' : Core.State),
    Before run low chk (.letIn ty bound body) target st fst →
    (Exp.letIn ty bound body).eval run.core st = some ⟨.normal v, st'⟩ →
    Borrow.NoAlias.pointsBelow st.cells.length v = true

/-- A slot a destination's address is read from is one of its slots that it does not write. -/
theorem destReads_slots {dest : Dest} {n : Nat} (h : n ∈ destReads dest) :
    n ∈ destSlots dest ∧ n ∉ destWrites dest := by
  cases dest <;> simp_all [destReads, destSlots, destWrites]

/-- A `let` simulates when its bound term and its body do, given that its value holds no
reference to its variable. The bound term runs into the variable's home, a fresh destination
by `letHome`; when it does not finish normally, neither does the `let`. Otherwise the home holds
the bound value, `Inv.push` binds the variable, the body runs in the scope with it, and
`Finish.leaveLet` drops the variable from the body's finish. -/
theorem letIn_sim (width : Width) (escape : LetEscape.Statement) {ty : Ty} {bound body : Exp}
    (simBound : ExpSim width bound) (simBody : ExpSim width body) :
    ExpSim width (.letIn ty bound body) := by
  intro run low chk target st fst out before eval
  obtain ⟨c, codeOk⟩ := lowered_let before.lowered
  obtain ⟨tyBound, typedBound, noneBound, someBound⟩ := typed_let before.typed
  obtain ⟨targets, borrowBound, borrowBody⟩ := borrowed_let before.borrowed
  have growsHome := (grows_homeFor _ _ _ _ _ _ codeOk.home).trans
    (grows_homeDest _ _ _ _ _ codeOk.dest)
  have growsBound := lowerExp_grows _ _ _ _ _ _ codeOk.bound
  have growsBody := lowerExp_grows _ _ _ _ _ _ codeOk.body
  have fitsAll : c.afterBody.dataMax ≤ run.dataBytes := by
    have := before.fits; rw [codeOk.after] at this; exact this
  have fitsBound : c.inBound.dataMax ≤ run.dataBytes :=
    Nat.le_trans (growsBound.trans growsBody).size fitsAll
  have fitsBody : c.inBody.dataMax ≤ run.dataBytes := Nat.le_trans growsBody.size fitsAll
  -- the code of the home's address changes only a temporary
  have invT := before.inv.tick 1
  obtain ⟨fstH, reachH, freshH, home⟩ := letHome invT (nv := c.var ty) rfl
    (homeShape codeOk.home codeOk.dest) fitsBound
  have keepsH : Keeps run low.scope low.before none .none fst fstH :=
    (⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ :
      Keeps run low.scope low.before none .none fst { fst with cost := fst.cost + 1 }).then
      freshH.keeps
  have soundLet : ∀ visit ∈ (⟨.letIn ty bound body, st⟩ :: (Borrow.NoAlias.visits run.core bound
      st.tick ++ match bound.eval run.core st.tick with
        | some ⟨.normal v, st'⟩ => Borrow.NoAlias.visits run.core body (st'.push v)
        | _ => [])), visit.sound width :=
    fun visit mem => before.sound visit (by rw [Borrow.NoAlias.visits.eq_def]; exact mem)
  -- the bound term runs into the home
  simp only [Exp.eval] at eval
  cases evalBound : bound.eval run.core st.tick with
  | none => simp [evalBound] at eval
  | some outB =>
  obtain ⟨fuelB, finB⟩ := simBound run ⟨low.scope, c.homeDest, c.inBound, c.inBody, c.bound⟩
    ⟨chk.ctx, tyBound, chk.loans, chk.liveAfter ++ Borrow.usedLevels (chk.ctx.push ty .local) body⟩
    .fresh st.tick fstH outB
    { lowered := codeOk.bound
      fits := Nat.le_trans growsBody.size fitsAll
      typed := typedBound
      borrowed := ⟨targets, borrowBound⟩
      agrees := before.agrees
      callees := before.callees.mono ⟨fun x h => by simp [callSites, h],
        fun x h => by simp [externSites, h], fun x h => by simp [syscallSites, h]⟩
      inv := (freshH.inv invT).realloc (before.inv.allocated.grow growsHome)
      sound := fun visit mem => soundLet visit (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
      dest := fun t ht => by obtain ⟨rfl, -⟩ := someBound t ht; exact home.dest } evalBound
  rw [evalBound] at eval soundLet
  generalize execB : Flat.exec run.flat fuelB c.bound fstH = flatB at finB
  -- what the bound term kept, as a term with no destination
  have keepsBound : ∀ {fstB : Flat.State width.bits},
      Keeps run low.scope c.inBound tyBound c.homeDest fstH fstB →
      Keeps run low.scope low.before none .none fst fstB := fun k =>
    keepsH.then (Keeps.fromFresh k growsHome home.slotsAbove (fun t cell ht hc => by
      obtain ⟨rfl, -⟩ := someBound t ht; exact home.bytesAbove cell hc))
  have prefixEnds : ∀ o, o ≠ .outOfFuel → (∀ s, o ≠ .normal s) →
      Ends run.flat c.bound fstH o → ∃ fuel, Flat.exec run.flat fuel low.code fst = o := by
    intro o fueled stops ends
    rw [codeOk.code]
    exact (Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons reachH
      (Ends.seqs_stop (ys := [c.body]) ends stops))).2
  obtain ⟨signal, stB⟩ := outB
  cases signal with
  | normal v =>
    -- the bound term fell through, with its value in the home
    cases flatB with
    | normal fstB =>
      obtain ⟨keepsB, ⟨t, htB, unitImp⟩, invB, holdsB⟩ := finB
      obtain ⟨tEq, typedBody⟩ := someBound t htB
      have tyEq := tEq.symm
      subst tyEq
      have pre : LetPrefix run low.scope low.before c.inBody (c.var ty) fst fstB :=
        ⟨keepsBound keepsB, before.inv.allocated, home.fresh c.inBody growsBound fitsBody⟩
      have holdsVar : Holds width (homeIn run low.scope) fstB (varCell run.dataAddr (c.var ty)) v :=
        home.holds _ fstB v (fun n hn => keepsB.slots n (home.dest.below n (destReads_slots hn).1).1
            (fun cell hc hn' => absurd hn' ((home.dest.fresh rfl).1 n (destReads_slots hn).1 cell hc))
            (destReads_slots hn).2)
          unitImp (fun cell hc => holdsB _ cell htB hc)
      have down : Borrow.NoAlias.pointsDown (stB.push v) = true := by
        have := soundLet ⟨body, stB.push v⟩ (List.mem_cons_of_mem _ (List.mem_append_right _
          (visits_self _ _ _)))
        simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true] at this
        exact this.1
      have invBody : Inv run (low.scope.push (c.var ty)) c.inBody (stB.push v) fstB :=
        (invB.realloc before.inv.allocated).push pre.fresh holdsVar down
      -- the `let`'s destination is the body's
      have destBody : ∀ t, chk.ty = some t →
          DestOk run (low.scope.push (c.var ty)) c.inBody fstB t low.dest target ∧
            ∀ n ∈ destReads low.dest, fstB.frame.slots n = fst.frame.slots n := fun t ht =>
        ((before.dest t ht).push (fun n hn => (pre.fresh.slots n hn).1)
          (fun off h => (pre.fresh.bytes off h).1)).keep pre.keeps.push (growsHome.trans growsBound)
      -- the body runs in the scope with the variable
      simp only at eval
      cases evalBody : body.eval run.core (stB.push v) with
      | none => simp [evalBody] at eval
      | some outBody =>
      simp only [evalBody, Option.map_some, Option.some.injEq] at eval
      subst eval
      obtain ⟨fuelBody, finBody⟩ := simBody run
        ⟨low.scope.push (c.var ty), low.dest, c.inBody, c.afterBody, c.body⟩
        ⟨chk.ctx.push ty .local, chk.ty,
          targets.map (⟨(chk.ctx.push ty .local).vars.length - 1, ·⟩) ++ chk.loans, chk.liveAfter⟩
        target (stB.push v) fstB outBody
        { lowered := codeOk.body
          fits := fitsAll
          typed := typedBody
          borrowed := borrowBody
          agrees := before.agrees.push ty c.home true .local
          callees := before.callees.mono ⟨fun x h => by simp [callSites, h],
            fun x h => by simp [externSites, h], fun x h => by simp [syscallSites, h]⟩
          inv := invBody
          sound := fun visit mem => soundLet visit
            (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
          dest := fun t ht => (destBody t ht).1 } evalBody
      -- the body's value holds no reference to the variable
      have noEscape : ∀ v', outBody.signal = .normal v' → target = .fresh →
          Borrow.NoAlias.pointsBelow (cellsOf run low.scope).length v' = true := by
        intro v' sig _
        rw [← before.inv.cells.1]
        refine escape width run low chk ty bound body target st fst v' outBody.state.pop before ?_
        simp only [Exp.eval, evalBound, evalBody, Option.map_some, Outcome.pop, sig]
      have fin := finBody.leaveLet pre (fun t ht => ⟨before.dest t ht, (destBody t ht).2⟩) noEscape
      obtain ⟨fueled, fuel, exec⟩ : Ends run.flat low.code fst
          (Flat.exec run.flat fuelBody c.body fstB) := by
        rw [codeOk.code]
        exact Ends.seqs_cons (Reaches.tick fst 1) (Ends.seqs_cons reachH
          (Ends.seqs_cons (ys := []) ⟨fuelB, execB⟩ ⟨finBody.fueled, fuelBody, rfl⟩))
      exact ⟨fuel, by rw [exec]; exact fin⟩
    | branch _ _ => obtain ⟨-, signal, -⟩ := finB; simp at signal
    | ret _ _ => obtain ⟨_, signal, -⟩ := finB; simp at signal
    | stuck | outOfFuel => exact finB.elim
  | brk | cont | ret v =>
    -- the bound term did not finish normally, and neither does the `let`
    simp only [Option.some.injEq] at eval
    subst eval
    cases flatB with
    | branch depth fstB =>
      obtain ⟨keepsB, signal, invB⟩ := finB
      obtain ⟨fuel, exec⟩ := prefixEnds _ (by simp) (by simp) ⟨by simp, fuelB, execB⟩
      exact ⟨fuel, by rw [exec]; exact ⟨(keepsBound keepsB).weaken, signal,
        invB.realloc before.inv.allocated⟩⟩
    | ret vals fstB =>
      obtain ⟨v', signal, returns, invB⟩ := finB
      obtain ⟨fuel, exec⟩ := prefixEnds _ (by simp) (by simp) ⟨by simp, fuelB, execB⟩
      exact ⟨fuel, by rw [exec]; exact ⟨v', signal, returns, invB.realloc before.inv.allocated⟩⟩
    | normal _ => exact finB.2.elim
    | stuck | outOfFuel => exact finB.elim

end Millipede.Lower.Sim
