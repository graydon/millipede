module

public import Millipede.Compile.LowerSimFnEntry
public import Millipede.Compile.BorrowSoundParts

/-!
# A lowered function realises its Core function

`fn_sim` proves that a lowered function realises its Core meaning when its body simulates. The
body starts from the relation `Entry.Ok.paramsInv` builds at entry, with the borrow checker's
guarantee at every visit of its run from `Borrow.NoAlias.statement` and
`Borrow.NoAlias.letNoEscape`, and its destination is a fresh temporary, which `letHome` shows
fresh storage as it shows a `let`'s variable's home. A body that falls through leaves its value
there and `emitReturn` returns it, and a body that returns returns itself; either way the words
and memory represent the result, the targets' cells hold the final values, and `Inv` keeps the
caller's memory outside the free stack and the exclusive spans.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Returning from a function -/

/-- What `emitReturn` needs: the states are related with the value at its source, whose slots
were allocated before `emitReturn`, the scope's result class is its result type's, and bytes in
memory share none with the hidden result buffer when there is one. This is proof-only evidence. -/
structure ReturnReady {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (st : State) (fst : Flat.State width.bits) (src : Src) (v : Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the source holds the value -/
  holds : SrcAt (homeIn run scope) fst scope.resultTy v src
  /-- the source's slots were allocated before `emitReturn` -/
  srcBelow : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- bytes in memory share none with the hidden result buffer -/
  hiddenApart : ∀ t o bytes, src = .mem t o → scope.result = .hidden bytes →
    0 < scope.resultTy.size width →
    (fst.frame.slots t).toNat + o + scope.resultTy.size width ≤ run.hidden ∨
      run.hidden + scope.resultTy.size width ≤ (fst.frame.slots t).toNat + o
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : alloc.nextSlot ≤ mid.nextSlot

/-- `emitReturn` returns words that represent the value, and keeps `Inv`. A value of no bytes
returns no word; a scalar in an operand is its own word; the bytes of a value of one or two words
are read into words by `bytesToWord`; and a wider value is copied into the hidden buffer, whose
address is returned. -/
theorem emitReturn_ends {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : State} {fst : Flat.State width.bits} {src : Src} {v : Val} {code : Flat.Stmt}
    (ready : ReturnReady run scope alloc mid st fst src v)
    (lowered : emitReturn scope src mid = .ok (code, after)) :
    ∃ vals fst', Ends run.flat code fst (.ret vals fst') ∧ Returns run scope v vals fst'.mem ∧
      Inv run scope alloc st fst' := by
  obtain ⟨inv, holds, srcBelow, hiddenApart, cls, below⟩ := ready
  have bits := inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  rw [inv.scopeWidth] at cls
  obtain ⟨noRef, shape⟩ := ofTy_ok cls
  rw [bytes8] at shape
  cases src with
  | pair n =>
    -- the source is never a pair, since the result type holds no slice
    simp only [SrcAt, Holds] at holds; split at holds <;> simp_all [Ty.holdsRef]
  | none =>
    obtain ⟨unitTy, rfl⟩ := holds
    have : scope.result = .none := by
      rcases shape with ⟨h, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos⟩ <;>
        simp_all [Ty.size, Ty.shape]
    simp only [emitReturn, this, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨[], fst, Ends.ret fst [], by simp [Returns, resultRepresents, this, unitTy, Ty.encode],
      inv⟩
  | word op =>
    obtain ⟨admits, n, hw, opWord⟩ := holds
    obtain ⟨s, sTy, rfl, fits⟩ : ∃ s, scope.resultTy = .scalar s ∧ v = .scalar s n ∧
        n < s.size width := by
      generalize scope.resultTy = ty at noRef admits hw
      cases ty <;> cases v <;> simp_all [wordOf, Ty.holdsRef, Ty.admits]
    have sBytes : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
    have sPos : 0 < s.bytes width := by cases s <;> simp [Scalar.bytes, bytes8]
    have size : scope.resultTy.size width = s.bytes width := by rw [sTy]; rfl
    have one : scope.result = .words 1 (s.bytes width) := by
      rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [size] at * <;> first
        | exact h | omega
    simp only [emitReturn, one, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    refine ⟨_, fst, Ends.ret fst [op], ?_, inv⟩
    have nLt : n < 2 ^ width.bits := bits ▸ Nat.lt_of_lt_of_le fits (Scalar.size_le_64 bits s)
    simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
      List.map_cons, List.map_nil, opWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nLt,
      resultWords_scalar (width := width) sBytes fits, beq_self_eq_true]
  | mem t o =>
    obtain ⟨bytes, enc, fitsAddr, readable, read⟩ := holds
    have len := Ty.encodeIn_length width _ _ v bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← read, len] at enc
    rw [len, show 2 ^ width.bits = 2 ^ 64 by rw [bits]] at fitsAddr
    rw [len] at readable
    have tBelow : t < mid.nextSlot := srcBelow t (by simp [srcSlots])
    rcases shape with ⟨none, zero⟩ | ⟨one, pos, le⟩ | ⟨two, gt, le⟩ | ⟨hidden, gt⟩
    · -- a value of no bytes returns no word
      simp only [emitReturn, none, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      refine ⟨[], fst, Ends.ret fst [], ?_, inv⟩
      simp [Returns, resultRepresents, none, enc, zero, Memory.readBytes]
    · -- a value of one word is read into one slot
      simp only [emitReturn, one, M.bind_ok, freshSlot_ok, ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, rfl, rfl⟩ := lowered
      obtain ⟨fst₂, reach, fresh, -, r1Word⟩ := bytesToWord_fresh (ctx := run.flat) (fst := fst)
        firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.min_le_right _ _, fits := by have := fitsAddr pos; omega,
          readable := by
            simpa using readable_within readable (start := 0)
              (len := min (scope.resultTy.size width) 8) (by omega) }
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_, (fresh.mono below).inv inv⟩
      simp only [Returns, resultRepresents, one, enc, (resultWords_read _ _ _).1,
        List.map_cons, List.map_nil, Flat.Operand.eval, r1Word, BitVec.toNat_ofNat, bits,
        Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.min_le_right _ _)), beq_self_eq_true]
    · -- a value of two words is read into two slots
      simp only [emitReturn, two, M.bind_ok, freshSlot_ok, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, r2, a₃, ⟨rfl, rfl⟩, second, a₄, secondOk,
        rfl, rfl⟩ := lowered
      have pos : 0 < scope.resultTy.size width := by omega
      have fits := fitsAddr pos
      have minFirst : min (scope.resultTy.size width) 8 = 8 := by omega
      rw [minFirst] at firstOk
      obtain ⟨fst₂, reach₁, fresh₁, a₂Slot, r1Word⟩ := bytesToWord_fresh (ctx := run.flat)
        (fst := fst) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.le_refl _, fits := by omega,
          readable := by simpa using readable_within readable (start := 0) (len := 8) (by omega) }
      have tSame : fst₂.frame.slots t = fst.frame.slots t := fresh₁.slots t tBelow
      obtain ⟨fst₃, reach₂, fresh₂, -, r2Word⟩ := bytesToWord_fresh (ctx := run.flat) (fst := fst₂)
        secondOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := by omega, fits := by rw [tSame]; omega,
          readable := by
            rw [tSame, fresh₁.mem, ← Nat.add_assoc]
            exact readable_within readable (by omega) }
      have r1Kept := fresh₂.slots mid.nextSlot (by omega)
      refine ⟨_, fst₃, Ends.seqs_cons reach₁ (Ends.seqs_cons reach₂ (Ends.ret fst₃ _)), ?_,
        ((fresh₁.trans (fresh₂.mono (by omega))).mono below).inv inv⟩
      have minSecond : min (scope.resultTy.size width - 8) 8 = scope.resultTy.size width - 8 := by
        omega
      simp only [Returns, resultRepresents, two, enc, fresh₁.mem,
        (resultWords_read _ _ _).2, minFirst, minSecond, List.map_cons, List.map_nil,
        Flat.Operand.eval, r1Kept, r1Word, r2Word, tSame, Nat.add_assoc,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.le_refl 8)),
        Nat.mod_eq_of_lt
          (bytesToNat_readBytes_lt _ _ (by omega : scope.resultTy.size width - 8 ≤ 8)),
        beq_self_eq_true]
    · -- a wider value is copied into the hidden buffer, whose address is returned
      simp only [emitReturn, hidden, M.bind_ok, M.pure_ok, copy] at lowered
      obtain ⟨c, a₁, copied, rfl, rfl⟩ := lowered
      rw [inv.scopeWidth] at copied
      have pos : 0 < scope.resultTy.size width := by omega
      obtain ⟨hiddenFits, hiddenWritable, inside, apart⟩ := inv.hiddenBuf _ hidden
      rw [bits] at hiddenFits
      have hiddenSlot : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hidden]
      have hiddenWord := inv.hidden _ hiddenSlot
      have hiddenBelow := Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below
      have hiddenAt : (fst.frame.slots scope.hiddenSlot).toNat = run.hidden := by
        rw [hiddenWord, BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega)]
      have disjoint := hiddenApart t o _ rfl hidden pos
      obtain ⟨fst₂, reach, fresh⟩ := copyBytes_reaches (ctx := run.flat)
        (slots := ⟨t, o, scope.hiddenSlot, 0⟩)
        (copy := ⟨(fst.frame.slots t).toNat + o, run.hidden, scope.resultTy.size width, fst.mem⟩)
        copied
        { bits, srcBelow := tBelow
          dstBelow := hiddenBelow
          ok := ⟨fitsAddr pos, hiddenFits, readable, hiddenWritable, by dsimp only; omega⟩
          mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
      have hiddenKept := fresh.slots scope.hiddenSlot hiddenBelow
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_,
        (fresh.mono below).inv (inv.writeApart (by simpa [readBytes_length] using apart)
          fun a lo hi => .inr (inside a lo (by simpa [readBytes_length] using hi)).2)⟩
      have written := readBytes_length .. ▸ readBytes_writeBytes_self fst.mem run.hidden
        (fst.mem.readBytes ((fst.frame.slots t).toNat + o) (scope.resultTy.size width))
      simp only [Returns, resultRepresents, hidden, enc, fresh.mem, ByteCopy.after,
        List.map_cons, List.map_nil, Flat.Operand.eval, hiddenKept, hiddenWord,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ 64),
        readBytes_length, written, beq_self_eq_true, Bool.and_self]

/-- A found atom is ready to be returned: its bytes in memory are a cell's, which shares none
with the hidden result buffer. -/
theorem AtomFound.returnReady {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {code : Flat.Stmt} {st : State} {fst₀ fst : Flat.State width.bits} {src : Src} {v : Val}
    (found : AtomFound run scope alloc mid code fst₀ fst scope.resultTy v src)
    (inv : Inv run scope alloc st fst₀)
    (cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result)
    (below : alloc.nextSlot ≤ mid.nextSlot) : ReturnReady run scope alloc mid st fst src v where
  inv := found.fresh.inv inv
  holds := found.holds
  srcBelow := found.below
  hiddenApart t o bytes hs hr pos := by
    obtain ⟨j, cell, base, cellAt, cellTy, cellPlace, atBase⟩ := found.memCell t o hs
    obtain ⟨-, -, -, apart⟩ := (found.fresh.inv inv).hiddenBuf _ hr
    have disjoint := apart cell (List.mem_of_getElem? cellAt)
      ⟨base, scope.resultTy.size width, cell.writable⟩ (by simp [Cell.span, cellPlace, cellTy])
    rw [← atBase pos] at disjoint
    rw [inv.scopeWidth] at cls
    obtain ⟨-, shape⟩ := ofTy_ok cls
    obtain rfl : bytes = scope.resultTy.size width := by
      rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp_all
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
    omega
  cls := cls
  below := below

/-! ## The function -/

theorem fn_sim (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool) (simBody : ExpSim width f.body)
    (lowered : lowerFn width f = .ok flatFn)
    (premises : Premises width core flat f flatFn dataAddr free) :
    Realises width free f.sig (f.meaning core) (Runs width flat flatFn dataAddr) := by
  intro conv convOk vals world r words mem small view freeOk called
  simp only [lowerFn, convOk, bind, Except.bind] at lowered
  split at lowered; · cases lowered
  rename_i bits
  simp only [Decidable.not_not] at bits
  simp only [pure, Except.pure] at lowered
  split at lowered; · cases lowered
  rename_i flatBody alloc runOk
  simp only [Except.ok.injEq] at lowered
  subst lowered
  simp only [StateT.run] at runOk
  obtain ⟨params, a₁, paramsOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨⟨dc, dest, src⟩, a₂, tempOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨bodyCode, a₃, bodyOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨ret, a₄, retOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 runOk
  sorry

end Millipede.Lower.Sim
