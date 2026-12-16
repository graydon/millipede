module

public import Millipede.Compile.LowerSimFnEntry
public import Millipede.Compile.BorrowSoundParts
public import Millipede.Core.CostSizedProofs
import Millipede.Meta.ProofTactics

/-!
# A lowered function realises its Core function

`fn_sim` proves that a lowered function realises its Core meaning when its body simulates. The
body starts from the relation `Entry.Ok.paramsInv` builds at entry, with the borrow checker's
guarantee at every visit of its run from `Borrow.NoAlias.statement` and
`Borrow.NoAlias.valueNoEscape`, and its destination is a fresh temporary, which `letHome` shows
fresh storage as it shows a `let`'s variable's home. A body that falls through leaves its value
there and `emitReturn` returns it, and a body that returns returns itself; either way the words
and memory represent the result, the targets' cells hold the final values, and `Inv` keeps the
caller's memory outside the free stack and the exclusive spans. The entry charges nothing, `Inv`
bounds the body's cost by `work + 1` units for each of its steps, and `emitReturn` charges at
most `work` more, so the run's cost is within `tickBoundAt`, by `Exp.eval_steps_le` and
`Fn.steps_le_sized`.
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
  hiddenApart : ∀ t o, src = .mem t o → scope.result = .hidden (scope.resultTy.size width) →
    0 < scope.resultTy.size width →
    (fst.frame.slots t).toNat + o + scope.resultTy.size width ≤ run.hidden ∨
      run.hidden + scope.resultTy.size width ≤ (fst.frame.slots t).toNat + o
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : alloc.nextSlot ≤ mid.nextSlot

/-- `emitReturn` returns words that represent the value, and keeps `Inv` but for the cost of its
word loops. A value of no bytes returns no word; a scalar in an operand is its own word; the
bytes of a value of one or two words are read into words by `bytesToWord`; and a wider value is
copied into the hidden buffer, whose address is returned. -/
theorem emitReturn_ends {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : State} {fst : Flat.State width.bits} {src : Src} {v : Val} {code : Flat.Stmt}
    (ready : ReturnReady run scope alloc mid st fst src v)
    (lowered : emitReturn scope src mid = .ok (code, after)) :
    ∃ vals fst' charged, charged ≤ after.work ∧ fst'.cost = fst.cost ∧
      Ends run.flat code fst (.ret vals { fst' with cost := fst'.cost + charged }) ∧
      Returns run scope v vals fst'.mem ∧ Inv run scope alloc st fst' := by
  obtain ⟨inv, holds, srcBelow, hiddenApart, cls, below⟩ := ready
  have bits := inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  obtain ⟨noRef, shape⟩ := ofTy_ok (inv.scopeWidth ▸ cls)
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
    obtain ⟨rfl, -⟩ := by simpa only [emitReturn, this, M.pure_ok, Prod.mk.injEq] using lowered
    exact ⟨[], fst, 0, Nat.zero_le _, rfl, Ends.ret fst [], by simp [Returns, resultRepresents, this, unitTy, Ty.encode],
      inv⟩
  | word op =>
    obtain ⟨admits, w, hw, opWord⟩ := holds
    obtain ⟨s, n, sTy, rfl, fits, rfl⟩ : ∃ s n, scope.resultTy = .scalar s ∧ v = .scalar s n ∧
        n < s.size width ∧ w = s.word n := by
      generalize scope.resultTy = ty at noRef admits hw
      cases ty <;> cases v <;> simp_all [wordOf, Ty.holdsRef, Ty.admits]
      obtain ⟨rfl, lt⟩ := admits; exact lt
    obtain ⟨-, sPos, sBytes⟩ := Scalar.bytes_le bits s
    have size : scope.resultTy.size width = s.bytes width := by rw [sTy]; rfl
    have one : scope.result = .words 1 (s.bytes width) := by
      rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [size] at * <;> first
        | exact h | omega
    by_cases w32 : s = .i32 ∨ s = .u32
    · -- a 32-bit scalar returns sign-extended across a 64-bit word
      have isW : isWord32 (.scalar s) = true := by rcases w32 with rfl | rfl <;> rfl
      have sBytes4 : s.bytes width = 4 := by rcases w32 with rfl | rfl <;> simp [Scalar.bytes]
      have nLt : n < 4294967296 := by
        rcases w32 with rfl | rfl <;> simpa [Scalar.size] using fits
      simp only [emitReturn, one, sTy, isW, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
      obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
      obtain ⟨fst₂, reach, fresh, slotEq⟩ :=
        sext32_reaches (ctx := run.flat) bits (alloc := mid) (Nat.le_refl _) op
      have opMod : (op.eval fst.frame).toNat % 4294967296 = n := by
        rw [opWord, BitVec.toNat_ofNat, bits]
        rcases w32 with rfl | rfl
        · simp only [Scalar.word, Nat.reducePow]; split <;> omega
        · rw [Scalar.word_of_ne (by decide)]
          have : n < 2 ^ 64 := by omega
          omega
      refine ⟨_, fst₂, 0, Nat.zero_le _, fresh.cost, Ends.seq_normal reach (Ends.ret _ _), ?_,
        (fresh.mono below).inv inv⟩
      simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
        List.map_cons, List.map_nil, show Flat.Operand.eval fst₂.frame (.slot mid.nextSlot) =
          fst₂.frame.slots mid.nextSlot from rfl, slotEq, opMod, resultWordsFor, Ty.scalar.injEq,
        w32, Layout.bytesToNat_natBytes, sBytes4,
        show (256 : Nat) ^ 4 = 4294967296 by decide, Nat.mod_eq_of_lt nLt, beq_self_eq_true]
    · have isWF : isWord32 (.scalar s) = false := by cases s <;> simp_all [isWord32]
      have i32 : s ≠ .i32 := fun h => w32 (.inl h)
      simp only [emitReturn, one, sTy, isWF, Bool.false_eq_true, ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨rfl, -⟩ := lowered
      refine ⟨_, fst, 0, Nat.zero_le _, rfl, Ends.ret fst [op], ?_, inv⟩
      simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
        List.map_cons, List.map_nil, opWord, Scalar.word_of_ne i32, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (bits ▸
          Nat.lt_of_lt_of_le fits (Scalar.size_le_64 bits s) : n < 2 ^ width.bits),
        resultWordsFor, Ty.scalar.injEq, w32, and_false,
        resultWords_scalar (width := width) sBytes fits, beq_self_eq_true]
  | mem t o =>
    obtain ⟨bytes, enc, fitsAddr, readable, read⟩ := holds
    have len := Ty.encodeIn_length width _ _ v bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← read, len] at enc
    rw [len, show 2 ^ width.bits = 2 ^ 64 by rw [bits]] at fitsAddr
    rw [len] at readable
    have tBelow : t < mid.nextSlot := srcBelow t (by simp [srcSlots])
    rcases shape with ⟨none, zero⟩ | ⟨words, pos, le⟩ | ⟨words, pos, le⟩ | ⟨hidden, gt⟩
    · -- a value of no bytes returns no word
      simp only [emitReturn, none, M.pure_ok, Prod.mk.injEq] at lowered
      exact ⟨[], fst, 0, Nat.zero_le _, rfl, lowered.1 ▸ Ends.ret fst [], by
        simp [Returns, resultRepresents, none, enc, zero, Memory.readBytes], inv⟩
    rotate_right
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
      have := hiddenApart t o rfl hidden pos
      obtain ⟨fst₂, charged, le, reach, fresh⟩ := copyBytes_reaches (ctx := run.flat)
        (slots := ⟨t, o, scope.hiddenSlot, 0⟩)
        (copy := ⟨(fst.frame.slots t).toNat + o, run.hidden, scope.resultTy.size width, fst.mem⟩)
        copied
        { bits, srcBelow := tBelow, dstBelow := hiddenBelow
          ok := ⟨fitsAddr (by omega), hiddenFits, readable, hiddenWritable, by dsimp only; omega⟩
          mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
      refine ⟨_, fst₂, charged, by omega, fresh.cost, Ends.seq_normal reach (Ends.ret _ _), ?_,
        (fresh.mono below).inv (inv.writeApart (by simpa [readBytes_length] using apart)
          fun a lo hi => .inr (inside a lo (by simpa [readBytes_length] using hi)).2)⟩
      have written := readBytes_length .. ▸ readBytes_writeBytes_self fst.mem run.hidden
        (fst.mem.readBytes ((fst.frame.slots t).toNat + o) (scope.resultTy.size width))
      simp only [Returns, resultRepresents, hidden, enc, fresh.mem, ByteCopy.after,
        List.map_cons, List.map_nil, Flat.Operand.eval, fresh.slots _ hiddenBelow, hiddenWord,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ 64),
        readBytes_length, written, beq_self_eq_true, Bool.and_self]
    -- a value of one or two words has its first eight bytes read into one slot
    all_goals
      simp only [emitReturn, words, M.bind_ok, freshSlot_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, lowered⟩ := lowered
      have fits := fitsAddr (by omega)
      obtain ⟨fst₂, reach₁, fresh₁, a₂Slot, r1Word⟩ := bytesToWord_fresh (ctx := run.flat)
        (fst := fst) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.min_le_right _ _, fits := by omega,
          readable := by
            simpa using readable_within readable (start := 0)
              (len := min (scope.resultTy.size width) 8) (by omega) }
    · by_cases w32 : scope.resultTy = .scalar .i32 ∨ scope.resultTy = .scalar .u32
      · have isW : isWord32 scope.resultTy = true := by
          rcases w32 with h | h <;> simp [h, isWord32]
        have sz4 : scope.resultTy.size width = 4 := by
          rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
        simp only [↓reduceIte, isW, M.pure_ok] at lowered
        obtain ⟨rfl, rfl⟩ := lowered
        obtain ⟨fst₃, reach₂, fresh₂, slotEq⟩ := sext32_reaches (ctx := run.flat) bits
          (alloc := mid) (Nat.le_refl _) (.slot mid.nextSlot)
        have lt32 : Layout.bytesToNat
            (fst.mem.readBytes ((fst.frame.slots t).toNat + o) 4) < 4294967296 := by
          simpa [readBytes_length, show (256 : Nat) ^ 4 = 4294967296 by decide] using
            bytesToNat_lt (fst.mem.readBytes ((fst.frame.slots t).toNat + o) 4)
        rw [sz4, show min 4 8 = 4 from rfl] at r1Word
        refine ⟨_, fst₃, 0, Nat.zero_le _, fresh₂.cost.trans fresh₁.cost,
          Ends.seq_normal reach₁ (Ends.seq_normal reach₂ (Ends.ret fst₃ _)), ?_,
          ((fresh₁.trans fresh₂).mono below).inv inv⟩
        simp only [Returns, resultRepresents, words, enc, resultWordsFor, w32, true_and, ↓reduceIte,
          List.map_cons, List.map_nil, Flat.Operand.eval, slotEq, r1Word, BitVec.toNat_ofNat, bits,
          Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (by decide : (4 : Nat) ≤ 8)),
          Nat.mod_eq_of_lt lt32, sz4, beq_self_eq_true]
      · have isWF : isWord32 scope.resultTy = false := by
          cases hty : scope.resultTy with
          | scalar s => cases s <;> simp_all [isWord32]
          | _ => rfl
        simp only [↓reduceIte, isWF, Bool.false_eq_true, M.pure_ok] at lowered
        obtain ⟨rfl, rfl⟩ := lowered
        refine ⟨_, fst₂, 0, Nat.zero_le _, fresh₁.cost, Ends.seq_normal reach₁ (Ends.ret fst₂ _),
          ?_, (fresh₁.mono below).inv inv⟩
        simp only [Returns, resultRepresents, words, enc, resultWordsFor, w32, and_false,
          ↓reduceIte, (resultWords_read _ _ _).1, List.map_cons, List.map_nil, Flat.Operand.eval,
          r1Word, BitVec.toNat_ofNat, bits,
          Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.min_le_right _ _)),
          beq_self_eq_true]
    · -- the rest of a value of two words is read into a second slot
      simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, M.bind_ok, freshSlot_ok,
        M.pure_ok] at lowered
      obtain ⟨r2, a₃, ⟨rfl, rfl⟩, second, a₄, secondOk, rfl, rfl⟩ := lowered
      have tSame : fst₂.frame.slots t = fst.frame.slots t := fresh₁.slots t tBelow
      obtain ⟨fst₃, reach₂, fresh₂, -, r2Word⟩ := bytesToWord_fresh (ctx := run.flat) (fst := fst₂)
        secondOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := by omega, fits := by rw [tSame]; omega,
          readable := by
            rw [tSame, fresh₁.mem, ← Nat.add_assoc]
            exact readable_within readable (by omega) }
      have r1Kept := fresh₂.slots mid.nextSlot (by omega)
      refine ⟨_, fst₃, 0, Nat.zero_le _, fresh₂.cost.trans fresh₁.cost, Ends.seqs_cons reach₁ (Ends.seqs_cons reach₂ (Ends.ret fst₃ _)), ?_,
        ((fresh₁.trans (fresh₂.mono (by omega))).mono below).inv inv⟩
      simp only [Returns, resultRepresents, words, enc, fresh₁.mem, resultWordsFor,
        show (2 : Nat) ≠ 1 by omega, false_and, ↓reduceIte, (resultWords_read _ _ _).2,
        show min (scope.resultTy.size width) 8 = 8 by omega, List.map_cons, List.map_nil,
        show min (scope.resultTy.size width - 8) 8 = scope.resultTy.size width - 8 by omega,
        Flat.Operand.eval, r1Kept, r1Word, r2Word, tSame, Nat.add_assoc,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.le_refl 8)),
        Nat.mod_eq_of_lt
          (bytesToNat_readBytes_lt _ _ (by omega : scope.resultTy.size width - 8 ≤ 8)),
        beq_self_eq_true]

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
  hiddenApart t o hs hr pos := by
    obtain ⟨j, cell, base, cellAt, cellTy, cellPlace, atBase⟩ := found.memCell t o hs
    obtain ⟨-, -, -, apart⟩ := (found.fresh.inv inv).hiddenBuf _ hr
    have disjoint := apart cell (List.mem_of_getElem? cellAt)
      ⟨base, scope.resultTy.size width, cell.writable⟩ (by simp [Cell.span, cellPlace, cellTy])
    rw [← atBase pos] at disjoint
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
    omega
  cls := cls
  below := below

/-- The source `tempFor` gives a temporary's value: nothing, its slot or pair of slots, or its
bytes at the address in its slot. -/
def TempSrc (dest : Dest) (src : Src) : Prop :=
  dest = .none ∧ src = .none ∨ (∃ n, dest = .slot n ∧ src = .word (.slot n)) ∨
    (∃ n, dest = .pair n ∧ src = .pair n) ∨ ∃ t, dest = .mem t 0 ∧ src = .mem t 0

/-- `tempFor` gives a home as a `let`'s variable gets one, with the source of its value. -/
theorem tempFor_shape {width : Width} {ty : Ty} {a a' : Alloc} {dc : Flat.Stmt} {dest : Dest}
    {src : Src} (h : tempFor width ty a = .ok ((dc, dest, src), a')) :
    ∃ home, HomeShape width ty a home dc dest a' ∧ TempSrc dest src := by
  cases ty <;> simp only [tempFor, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at h
  all_goals first
    | obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .none rfl, by simp [TempSrc]⟩
    | obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .slot rfl, by simp [TempSrc]⟩
    | obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .pair _ _ rfl, by simp [TempSrc]⟩
    | obtain ⟨_, _, alloc, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .frame _ _ (by simp) (by simp) alloc, by simp [TempSrc]⟩

/-- A destination stays one in a state whose slots that hold its address are the same. -/
theorem DestOk.reframe {width : Width} {run : Run width} {scope : Scope} {a : Alloc}
    {fst fst' : Flat.State width.bits} {ty : Ty} {dest : Dest}
    (h : DestOk run scope a fst ty dest)
    (kept : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n) :
    DestOk run scope a fst' ty dest :=
  ⟨h.below, h.fits, by rw [destCell_congr kept]; exact h.fresh,
    fun a o hd pos => by subst hd; rw [kept a (by simp [destReads])]; exact h.noWrap a o rfl pos⟩

/-! ## What a call leaves -/

/-- A data block in the free stack, which no region of the caller's memory covers, enters. -/
theorem enterFrame_ok {mem : Memory} {addr bytes : Nat}
    (free : ∀ a, addr ≤ a → a < addr + bytes → (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem addr bytes = some { mem with regions := frameRegion addr bytes :: mem.regions } := by
  rw [enterFrame, ite_eq_left_iff.2 (fun h => absurd ?_ h)]
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro r hr
  refine Decidable.byContradiction fun h => ?_
  have := free (max r.base addr) (by omega) (by omega)
  simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this r hr ⟨by omega, by omega⟩

/-- Only the first result word of a call, the hidden pointer when there is one, counts for
whether its results represent a value. -/
theorem resultRepresents_words {width : Width} {cls : ResultClass} {ty : Ty} {v : Val} {w : Nat}
    {words : List Nat} {results : List Nat} {mem : Memory}
    (head : ∀ b, cls = .hidden b → words.head? = some w) :
    resultRepresents width cls ty v words results mem =
      resultRepresents width cls ty v [w] results mem := by
  cases cls <;> try rfl
  obtain ⟨tail, rfl⟩ : ∃ tail, words = w :: tail := by cases words <;> simp_all
  simp only [resultRepresents]; cases Ty.encode width ty v <;> rfl

/-- The final values of the exclusive references and slices are what the targets' cells hold,
whose bytes are their encodings. -/
theorem finals_represent {width : Width} {mem : Memory} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {st : State} : ∀ {tys : List Ty} {vals : List Val}
    {spans : List Span} {next next' : Nat} {en : EntryCells} {finals : List Val},
    entryCells tys vals next' = some en →
    TargetsOk width mem (targetCells tys vals spans) spans en.targets →
    (∀ k c, (targetCells tys vals spans)[k]? = some c →
      ∃ v, st.cellAt (next + k) = some v ∧ Holds width homeOf fst c v) →
    finalValues st tys next = some finals →
    ∀ extra, finalsRepresent width fst.mem tys (spans ++ extra) finals = true
  | [], [], spans, _, _, _, finals, _, targets, _, values, extra => by
    simp_all [finalValues, finalsRepresent]
  | ty :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values,
      extra => by
    cases ty with
    | ref ex _ | slice ex _ =>
      -- the target's cell is the first, at level `next`; a slice's target is an array
      first
        | simp only [entryCells, Option.map_eq_some_iff] at entry
          obtain ⟨later, laterOk, rfl⟩ := entry
        | cases v <;> simp only [entryCells, Option.map_eq_some_iff, reduceCtorEq] at entry
          obtain ⟨later, laterOk, rfl⟩ := entry
      obtain _ | ⟨s, spans⟩ := spans; · simp [targetCells, TargetsOk] at targets
      simp only [targetCells, TargetsOk] at targets held
      obtain ⟨w, hw, hold⟩ := held 0 _ rfl
      have rest := fun (finals' : List Val) (values' : finalValues st tys (next + 1) = some finals') =>
        finals_represent (next := next + 1) laterOk targets.2
          (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) values'
      simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
      cases ex with
      | false => simpa [finalsRepresent] using rest finals values extra
      | true =>
        -- the final value is the one the target's cell holds, whose bytes are its encoding
        rw [Nat.add_zero] at hw
        simp only [↓reduceIte, hw] at values
        cases hr : finalValues st tys (next + 1) <;> simp only [hr, Option.map_eq_some_iff,
          reduceCtorEq, Option.some.injEq, exists_eq_left'] at values
        rename_i finals'; subst values
        unfold Holds at hold; rw [targets.1.place] at hold
        obtain ⟨bytes, enc, read⟩ := hold
        rw [Ty.encodeIn_eq width homeOf _ targets.1.noRef] at enc
        first
          | simp [finalsRepresent, enc, read, rest finals' hr extra]; done
          | obtain ⟨elems', rfl⟩ : ∃ elems', w = .agg elems' := by cases w <;> simp_all [Ty.encode]
            obtain ⟨len, -⟩ : _ ∧ _ := by simpa [Ty.encode] using enc
            simp [finalsRepresent, len, enc, read, rest finals' hr extra]
    | _ =>
      obtain ⟨later, laterOk, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [entryCells] using entry)
      simp only [finalValues, Ty.isByRef, targetCells] at values targets held
      simpa [finalsRepresent] using finals_represent laterOk targets held values extra
  | [], _ :: _, _, _, _, _, _, entry, _, _, _, _
  | _ :: _, [], _, _, _, _, _, entry, _, _, _, _ => by simp [entryCells] at entry

/-- A value held at a temporary, fresh storage, is held by the temporary's source, whose slots
are the temporary's. -/
theorem StoreReady.tempSrc {width : Width} {run : Run width} {scope : Scope} {a : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {src : Src} {v : Val}
    (ready : StoreReady run scope a st fst ty dest) (srcIs : TempSrc dest src)
    (unit : dest = .none → ty = .unit ∧ v = .unit)
    (holds : ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v) :
    SrcAt (homeIn run scope) fst ty v src ∧ ∀ n ∈ srcSlots src, n ∈ destSlots dest := by
  refine ⟨?_, fun n h => by
    rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      simpa [srcSlots, destSlots] using h⟩
  rcases srcIs with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact unit rfl
  · simpa [Holds, SrcAt] using holds _ rfl
  · exact holds _ rfl
  · obtain ⟨bytes, enc, read⟩ := holds _ rfl
    have len := Ty.encodeIn_length width _ _ v bytes enc
    refine ⟨bytes, enc, fun pos => len ▸ (DestOk.room ready (len ▸ pos)).1, ?_,
      by simpa [effectiveAddr] using read⟩
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · simp [len, zero, Memory.readable]
    · exact len ▸ Memory.readable_of_writable (DestOk.room ready pos).2

/-- A body's value held at its result's temporary, fresh storage of the data block, is ready to
be returned from its source: the temporary's bytes, in the free stack, share none with the hidden
result buffer, which lies outside it. -/
theorem tempReady {width : Width} {run : Run width} {scope : Scope} {a mid : Alloc} {st : State}
    {fst : Flat.State width.bits} {dest : Dest} {src : Src} {v : Val}
    (ready : StoreReady run scope a st fst scope.resultTy dest) (srcIs : TempSrc dest src)
    (unit : dest = .none → scope.resultTy = .unit ∧ v = .unit)
    (holds : ∀ cell, destCell fst scope.resultTy dest = some cell →
      Holds width (homeIn run scope) fst cell v)
    (cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result)
    (below : a.nextSlot ≤ mid.nextSlot) : ReturnReady run scope a mid st fst src v := by
  obtain ⟨srcAt, slots⟩ := ready.tempSrc srcIs unit holds
  refine ⟨ready.inv, srcAt, fun n h => Nat.lt_of_lt_of_le (ready.dest.below n (slots n h)).1 below,
    fun t o hs hr pos => ?_, cls, below⟩
  · -- the temporary lies in the data block, in the free stack, and the hidden buffer outside it
    obtain ⟨rfl, rfl⟩ : dest = .mem t 0 ∧ o = 0 := by
      rcases srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨t', d, h⟩ <;> rw [h] at hs <;>
        simp_all
    have noWrap := ready.dest.noWrap _ _ rfl pos
    obtain ⟨lo, hi, -⟩ := ready.dest.fresh.2 _ rfl _ rfl pos
    simp only [effectiveAddr_ofNat noWrap rfl] at lo hi
    obtain ⟨-, -, outside, -⟩ := ready.inv.hiddenBuf _ hr
    have top := Nat.le_trans ready.inv.allocated.top ready.fits
    refine Decidable.byContradiction fun h => ?_
    have := (outside (max ((fst.frame.slots t).toNat + 0) run.hidden) (by omega) (by omega)).1
    rw [ready.inv.runOk.block _ (by omega) (by omega)] at this
    cases this

/-! ## The function -/

theorem fn_sim (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool) (simBody : ExpSim width f.body)
    (lowered : lowerFn width f = .ok flatFn)
    (premises : Premises width core flat f flatFn dataAddr free) :
    RealisesAt width free f.sig (f.meaning core)
      fun vals => Runs width flat flatFn dataAddr (tickBoundAt width f flatFn vals) := by
  intro conv convOk vals world r words mem small view freeOk called
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered; · cases lowered
  rename_i bits
  simp only [Decidable.not_not] at bits
  split at lowered; · cases lowered
  rename_i flatBody alloc runOk
  simp only [Except.ok.injEq] at lowered
  simp only [StateT.run] at runOk
  obtain ⟨params, a₁, paramsOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨⟨dc, dest, src⟩, a₂, tempOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨bodyCode, a₃, bodyOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨ret, a₄, retOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 runOk
  have dataBytes : flatFn.dataBytes = Layout.roundUp a₄.dataMax a₄.dataAlign := by rw [← lowered]
  have work : flatFn.work = a₄.work := by rw [← lowered]
  -- the Core call: the entry cells, the body's run, its result and the final values
  simp only [Fn.meaning] at called
  split at called <;> try (cases called; done)
  rename_i en hen
  split at called <;> try (cases called; done)
  rename_i out evalBody
  split at called <;> try (cases called; done)
  rename_i result finals sigResult finalsOk
  cases called
  -- the call as an `Entry`, and the relation after the parameters' code
  let e : Entry width := ⟨core, flat, f, flatFn, dataAddr, free, conv, vals, world, words, mem⟩
  have ok : e.Ok :=
    { bits, coreWidth := premises.sameWidth, conv := convOk, small, represents := view,
      free := freeOk, block := premises.placed.2.1, blockEnd := premises.placed.2.2 }
  -- what each part allocates fits in the data block
  have g₁ := grows_lowerParams width f.body _ _ _ _ _ _ _ paramsOk
  have g₂ := (show Grows (tempFor width f.sig.result) by unfold tempFor; grows) _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ bodyOk
  have g₄ := (show Grows (emitReturn _ src) by unfold emitReturn; grows) _ _ _ retOk
  have fitsAt : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e.run.dataBytes := fun a g => by
    show _ ≤ flatFn.dataBytes
    have align := (g₁.trans (g₂.trans (g₃.trans g₄))).align
    simp only at align
    rw [dataBytes]
    exact Nat.le_trans g.size (Layout.roundUp_ge _ _ (by omega))
  obtain ⟨paramTys, paramW, fstP, reachP, invP⟩ := ok.paramsInv hen paramsOk
    (fitsAt _ (g₂.trans (g₃.trans g₄)))
  -- the result's temporary, a fresh destination, and the code that clears its slots
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  obtain ⟨fstQ, reachQ, freshQ, temp⟩ := letHome invP (nv := ⟨f.sig.result, home, true⟩) shape
    (fitsAt _ (g₃.trans g₄))
  obtain ⟨fst₂, reachI, freshI, keptI⟩ : ∃ fst₂, Reaches flat (match dest with
      | .slot n => .mov n (.imm 0)
      | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
      | _ => .skip) fstQ fst₂ ∧ OnlyFresh a₁ fstQ fst₂ ∧
      ∀ n ∈ destReads dest, fst₂.frame.slots n = fstQ.frame.slots n := by
    rcases srcIs with ⟨rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨t, rfl, -⟩
    all_goals first
      | exact ⟨fstQ, Reaches.skip _, OnlyFresh.refl _ _, fun _ _ => rfl⟩
      | exact ⟨_, Reaches.mov _ _ _, OnlyFresh.set (temp.slotsAbove n (by simp [destSlots])) _,
          by simp [destReads]⟩
      | exact ⟨_, (Reaches.mov _ _ _).seq (Reaches.mov _ _ _),
          (OnlyFresh.set (temp.slotsAbove n (by simp [destSlots])) _).trans
            (OnlyFresh.set (temp.slotsAbove (n + 1) (by simp [destSlots])) _), by simp [destReads]⟩
  have inv₂ := ((freshQ.trans freshI).inv invP).realloc (invP.allocated.grow g₂)
  have destOk := temp.dest.reframe keptI
  -- the checks of the body
  let ctx : Check.Ctx :=
    { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
      inLoop := false, callable := callSites f.body }
  obtain ⟨tyB, typed, tyIs⟩ : ∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧
      ∀ t, tyB = some t → t = f.sig.result := by
    have h := premises.checked.1
    simp only [Check.fn, convOk] at h
    split at h
    · cases h
    · exact ⟨_, ‹_›, by simp⟩
    · split at h
      · exact ⟨_, ‹_›, fun _ h' => by cases h'; simpa using ‹(_ == f.sig.result) = true›⟩
      · cases h
  obtain ⟨borrowed, borrowOk⟩ : ∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r := by
    have h := premises.checked.2
    unfold Borrow.fn at h; dsimp only at h; repeat' split at h
    all_goals first
      | exact ⟨_, (Borrow.borrowExp_inLoop ctx false [] [] [] f.body).symm.trans ‹_›⟩
      | simp_all [bind, Except.bind]
  -- the body runs from the relation at its start, as the borrow checker's guarantee says
  have prem : Borrow.NoAlias.Premises core (callSites f.body) f vals :=
    ⟨premises.sameWidth ▸ premises.checked.1, premises.sameWidth ▸ premises.checked.2,
      callView_refFree view, premises.calleesRefFree⟩
  have before : Before e.run ⟨_, dest, a₂, a₃, bodyCode⟩ ⟨ctx, tyB, [], []⟩ f.body
      { cells := en.params.reverse ++ en.targets.reverse, world, steps := 0 } fst₂ :=
    { lowered := bodyOk
      fits := fitsAt _ g₄
      workFits := by show _ ≤ flatFn.work; rw [work]; exact g₄.work
      typed
      borrowed := ⟨_, borrowOk⟩
      agrees := ⟨rfl, by simp [ctx, List.map_reverse, Function.comp_def, paramTys]; rfl, rfl, rfl,
        (Entry.ofSig_classes convOk).2, by
          simp only [ctx, List.map_map, Function.comp_def]
          rw [← paramTys, List.map_reverse, List.map_reverse, List.map_map]
          congr 1
          exact List.map_congr_left fun v h => by simp [paramW v h]⟩
      callees := ⟨premises.callees, premises.externs, premises.syscalls, premises.sameOracle⟩
      inv := inv₂
      sound := fun visit mem => by
        have fnMem : visit ∈ Borrow.NoAlias.fnVisits core f vals world := by
          unfold Borrow.NoAlias.fnVisits; rw [hen]; exact mem
        exact ⟨by simpa [premises.sameWidth] using
            Borrow.NoAlias.statement core _ f vals world prem visit fnMem,
          Borrow.NoAlias.valueNoEscape core _ f vals world prem visit fnMem⟩
      dest := fun t ht => by rw [tyIs t ht]; exact destOk }
  obtain ⟨fuel, finish⟩ := simBody e.run _ _ _ fst₂ out before evalBody
  -- the body falls through with its value in the temporary, which `emitReturn` returns, or it
  -- returns itself
  have noneUnit : dest = .none → f.sig.result = .unit := by rintro rfl; cases shape; assumption
  let sc : Scope :=
    { width, vars := params.vars.reverse, inLoop := false, resultTy := f.sig.result,
      result := conv.result, hiddenSlot := 0 }
  obtain ⟨vals', fstF, charged, le, ends, returns, invF⟩ : ∃ vals' fstF charged,
      charged ≤ flatFn.work ∧
      Ends flat (seqs [bodyCode, ret]) fst₂ (.ret vals' { fstF with cost := fstF.cost + charged }) ∧
      Returns e.run sc result vals' fstF.mem ∧ Inv e.run sc a₂ out.state fstF := by
    change Finish e.run _ a₂ tyB dest fst₂ out (Flat.exec flat fuel bodyCode fst₂) at finish
    cases hx : Flat.exec flat fuel bodyCode fst₂ <;> rw [hx] at finish
    case normal fstB =>
      obtain ⟨keeps, sig⟩ := finish
      cases hs : out.signal with
      | normal v =>
        rw [hs] at sig
        obtain rfl : v = result := by simpa [hs, Signal.result] using sigResult
        obtain ⟨⟨t, ht, unitOk⟩, invB, holdsB⟩ := sig
        have kept := keeps.reads destOk
        obtain rfl := tyIs t ht
        obtain ⟨vals', fstF, charged, le, -, endsR, returns, invF⟩ := emitReturn_ends
          (tempReady ⟨invB, destOk.reframe kept, fitsAt _ (g₃.trans g₄)⟩ srcIs
            (fun h => ⟨noneUnit h, unitOk (noneUnit h)⟩)
            (fun cell hc => holdsB _ cell ht hc) (Entry.ofSig_classes convOk).2 g₃.slots) retOk
        exact ⟨vals', fstF, charged, work ▸ le, Ends.seqs_cons ⟨fuel, hx⟩ endsR, returns, invF⟩
      | _ => rw [hs] at sig; exact sig.elim
    case branch d fstB =>
      obtain ⟨-, sigs, -⟩ := finish
      rcases sigs with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Signal.result] at sigResult
    case ret vals' fstF =>
      obtain ⟨v, hs, returns, invF⟩ := finish
      obtain rfl : v = result := by simpa [hs, Signal.result] using sigResult
      exact ⟨vals', fstF, 0, Nat.zero_le _, Ends.seqs_stop (ys := [ret]) ⟨by simp, fuel, hx⟩ (by simp),
        returns, invF⟩
    all_goals exact finish.elim
  -- the whole run of the lowered function returns those words
  obtain ⟨-, fuelAll, ran⟩ :
      Ends flat flatFn.body e.start (.ret vals' { fstF with cost := fstF.cost + charged }) := by
    rw [show flatFn.body = _ from (congrArg Flat.Fn.body lowered).symm]
    exact Ends.seqs_cons reachP (Ends.seqs_cons reachQ (Ends.seqs_cons reachI ends))
  have len : vals'.length = flatFn.results := by
    rw [← List.length_map (f := BitVec.toNat), resultRepresents_length returns, ← lowered]; rfl
  have params' : (words.map (BitVec.ofNat width.bits)).length = flatFn.params := by
    rw [List.length_map, ok.parts.1, ← lowered]
  refine ⟨⟨vals', leaveFrame fstF.mem dataAddr flatFn.dataBytes, fstF.world⟩,
    ⟨fuelAll, fstF.cost + charged, ?_, ?_⟩, ⟨invF.world, ?_, ?_, ?_, fun a nf ns => invF.untouched a nf ns⟩⟩
  · simp only [Flat.Fn.run, params', ne_eq, not_true_eq_false, ↓reduceIte,
      enterFrame_ok (fun a lo hi => freeOk a (premises.placed.2.1 a lo hi))]
    have ran' : Flat.exec flat fuelAll flatFn.body
        { frame := Flat.Frame.entry (words.map (BitVec.ofNat width.bits)) dataAddr,
          mem := { mem with regions := frameRegion dataAddr flatFn.dataBytes :: mem.regions },
          world, cost := 0 } = .ret vals' { fstF with cost := fstF.cost + charged } := ran
    simp [ran', len]
  · -- Flat's cost is at most `work + 1` units for each node of Core's run, whose steps stay
    -- within both bounds, and at most `work` more for the return
    have steps : out.state.steps ≤ f.body.stepBound width := by
      simpa [premises.sameWidth] using Exp.eval_steps_le core f.body _ out evalBody
    have sized : out.state.steps ≤ f.sized.eval (vals.map Val.size) :=
      Fn.steps_le_sized hen evalBody
    have cost : fstF.cost + 1 + charged ≤ (flatFn.work + 1) * (out.state.steps + 1) :=
      charge_le invF.cost le
    have := Nat.mul_le_mul_left (flatFn.work + 1)
      (show out.state.steps + 1 ≤ min (f.body.stepBound width) (f.sized.eval (vals.map Val.size)) + 2
        by omega)
    show _ ≤ (flatFn.work + 1) * (min (f.body.stepBound width) (f.sized.eval (vals.map Val.size)) + 2)
    omega
  · -- the result, through the hidden pointer when there is one, the first word
    rw [resultRepresents_words (w := e.run.hidden) fun b h => by
      obtain ⟨rest, hw, -⟩ := ok.hiddenSpan h; show e.words.head? = _; rw [hw]; rfl]
    exact returns
  · -- the final values, which the targets' cells hold
    have spans := ok.parts.2.2.2.2
    show finalsRepresent width (leaveFrame fstF.mem dataAddr flatFn.dataBytes) f.sig.params
      e.view.spans finals = true
    rw [spans]
    refine finals_represent (next := 0) (homeOf := homeIn e.run sc)
      (fst := { fstF with mem := leaveFrame fstF.mem dataAddr flatFn.dataBytes }) hen
      (ok.targets hen) (fun k c h => ?_) finalsOk _
    obtain ⟨klt, idx⟩ := cellAt_index (cells := cellsOf e.run sc) (by
      rw [cellsOf, show e.run.targets = (targetCells e.fn.sig.params e.vals e.args.spans).reverse
        from rfl, cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
      exact h)
    have same : out.state.cells.length = (cellsOf e.run sc).length := invF.cells.1
    obtain ⟨v, hv⟩ : ∃ v, out.state.cells[(cellsOf e.run sc).length - 1 - k]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact ⟨v, by rw [Nat.zero_add, State.cellAt_index (by omega), same]; exact hv,
      (invF.cells.2 _ _ _ idx hv).congrMem rfl fun _ _ _ _ => rfl⟩
  · show (fstF.mem.regions.erase _) = mem.regions
    rw [invF.regions]; exact List.erase_cons_head _ _

end Millipede.Lower.Sim
