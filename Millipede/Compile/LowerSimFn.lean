module

public import Millipede.Compile.LowerSimFnEntry
import Millipede.Compile.BorrowSoundParts
import Millipede.Core.CostSizedProofs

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

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Returning from a function -/

/-- What `emitReturn` needs: the states are related with the value at its source, whose slots
were allocated before `emitReturn`, the scope's result class is its result type's, and bytes in
memory share none with the hidden result buffer when there is one. This is proof-only evidence. -/
public structure ReturnReady {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (st : State) (fst : Flat.State width.bits) (src : Src) (v : Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the source holds the value -/
  holds : SrcAt (homeIn run scope) fst scope.resultTy v src
  /-- the source's slots were allocated before `emitReturn` -/
  srcBelow : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- bytes in memory share none with the hidden result buffer -/
  hiddenApart :
    ∀ t o,
      src = .mem t o →
        scope.result = .hidden (scope.resultTy.size width) →
        0 < scope.resultTy.size width →
        (fst.frame.slots t).toNat + o + scope.resultTy.size width ≤ run.hidden ∨
          run.hidden + scope.resultTy.size width ≤ (fst.frame.slots t).toNat + o
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : alloc.nextSlot ≤ mid.nextSlot

private theorem return_sext32 {width : Width} (bits : width.bits = 64) {run : Run width}
    {scope : Scope} {alloc mid : Alloc} {st : State} {fst : Flat.State width.bits}
    {op : Flat.Operand} {v : Val} {n : Nat} {bytes : List UInt8}
    (inv : Inv run scope alloc st fst) (below : alloc.nextSlot ≤ mid.nextSlot)
    (one : scope.result = .words 1 4) (enc : Ty.encode width scope.resultTy v = some bytes)
    (opMod : (op.eval fst.frame).toNat % 4294967296 = n)
    (rwf : resultWordsFor width scope.resultTy bytes 1 = [Scalar.word width .i32 n]) :
    ∃ vals fst',
      fst'.cost = fst.cost ∧
        Ends run.flat (seqs [sext32 mid.nextSlot op, .ret [.slot mid.nextSlot]]) fst
          (.ret vals fst') ∧
        Returns run scope v vals fst'.mem ∧ Inv run scope alloc st fst' := by
  have hw64 : width = .w64 := by cases width; subst bits; rfl
  subst hw64
  obtain ⟨fst₂, reach, fresh, slotEq⟩ :=
    sext32_reaches (ctx := run.flat) bits (alloc := mid) (Nat.le_refl _) op
  refine ⟨_, fst₂, fresh.cost, Ends.seq_normal reach (Ends.ret _ _), ?_, (fresh.mono below).inv inv⟩
  simp only [Returns, resultRepresents, one, enc, List.map_cons, List.map_nil,
    show Flat.Operand.eval fst₂.frame (.slot mid.nextSlot) = fst₂.frame.slots mid.nextSlot from rfl,
    slotEq, opMod, rwf, beq_self_eq_true]

/-- `emitReturn` returns words that represent the value, and keeps `Inv` but for the cost of its
word loops. A value of no bytes returns no word; a scalar in an operand is its own word; the
bytes of a value of one or two words are read into words by `bytesToWord`; and a wider value is
copied into the hidden buffer, whose address is returned. -/
public theorem emitReturn_ends {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : State} {fst : Flat.State width.bits} {src : Src} {v : Val} {code : Flat.Stmt}
    (ready : ReturnReady run scope alloc mid st fst src v)
    (lowered : emitReturn scope src mid = .ok (code, after)) :
    ∃ vals fst' charged,
      charged ≤ after.work ∧
        fst'.cost = fst.cost ∧
        Ends run.flat code fst (.ret vals { fst' with cost := fst'.cost + charged }) ∧
        Returns run scope v vals fst'.mem ∧ Inv run scope alloc st fst' := by
  obtain ⟨inv, holds, srcBelow, hiddenApart, cls, below⟩ := ready
  obtain ⟨noRef, shape⟩ := ofTy_ok (inv.scopeWidth ▸ cls)
  cases src with
  | pair n =>
    cases hty : scope.resultTy <;> simp [SrcAt, Holds, Ty.holdsRef, hty] at holds noRef
    rcases shape with ⟨h, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width ‹_›
      simp [hty, Ty.size, Ty.shape] at zero; omega
    all_goals simp [h, emitReturn] at lowered
  | wide lo hi =>
    obtain ⟨s, n, sTy, rfl, wide, admits, loEq, hiEq⟩ := holds
    have hw32 : width = .w32 := by
      have h32 : width.bits = 32 := by
        rcases width.valid with h | h
        · exact h
        · have := (Scalar.bytes_le width s).2.2
          have : width.bytes = 8 := by simp [Width.bytes, h]
          omega
      cases width; subst h32; rfl
    subst hw32
    have wb : Width.w32.bytes = 4 := rfl
    have sBytes : s.bytes .w32 = 8 := by
      cases s <;> simp [Scalar.bytes, wb] at wide ⊢
    have two : scope.result = .words 2 8 := by
      rw [wb] at shape
      rcases shape with ⟨-, zero⟩ | ⟨-, -, le⟩ | ⟨h, -⟩ | ⟨-, gt⟩ <;> rw [sTy] at * <;>
        simp [Ty.size, Ty.shape, sBytes] at * <;>
        first | exact h | omega
    obtain ⟨rfl, -⟩ := by simpa only [emitReturn, two, M.pure_ok] using lowered
    have nLt : n < s.size .w32 := by simpa [sTy, Ty.admits] using admits
    have nLt64 : n < 2 ^ 64 := by
      cases s <;> simp [Scalar.bytes, Scalar.size, wb] at wide nLt ⊢ <;> omega
    have rw2 : resultWords .w32 (Memory.natBytes n 8) 2 = [n % 2 ^ 32, n / 2 ^ 32] := by
      have hcut :
          Memory.natBytes n 8 =
            Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
        rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
          show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
      simp only [resultWords, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
        Nat.mul_zero, Nat.mul_one, List.nil_append, List.singleton_append, wb, Layout.window,
        List.drop_zero, List.cons.injEq, and_true]
      rw [hcut]
      simp [List.take_left', List.drop_left', List.take_of_length_le, Memory.natBytes_length,
        Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
        Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show n / 4294967296 < 4294967296 by omega)]
    refine ⟨_, fst, 0, Nat.zero_le _, rfl, Ends.ret fst [lo, hi], ?_, inv⟩
    have loNat : (lo.eval fst.frame).toNat = n % 2 ^ 32 := by
      rw [loEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)
    have hiNat : (hi.eval fst.frame).toNat = n / 2 ^ 32 := by
      rw [hiEq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)
    simp only [Returns, resultRepresents, two, sTy, Ty.encode, nLt, and_true, ↓reduceIte, sBytes,
      List.map_cons, List.map_nil, loNat, hiNat, resultWordsFor, show (2 : Nat) ≠ 1 by decide,
      false_and, and_false, rw2, beq_self_eq_true]
  | none =>
    obtain ⟨unitTy, rfl⟩ := holds
    have : scope.result = .none := by
      rcases shape with ⟨h, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos⟩ <;>
        simp only [unitTy, Ty.size, Ty.shape] at * <;>
        first
        | exact h
        | omega
    obtain ⟨rfl, -⟩ := by simpa only [emitReturn, this, M.pure_ok, Prod.mk.injEq] using lowered
    exact
      ⟨[], fst, 0, Nat.zero_le _, rfl, Ends.ret fst [], by
        simp [Returns, resultRepresents, this, unitTy, Ty.encode], inv⟩
  | word op =>
    obtain ⟨admits, w, hw, opWord⟩ := holds
    obtain ⟨s, n, sTy, rfl, fits, sLe, rfl⟩ :
      ∃ s n, scope.resultTy = .scalar s ∧ v = .scalar s n ∧ n < s.size width ∧
        s.bytes width ≤ width.bytes ∧ w = s.word width n := by
      cases hty : scope.resultTy <;> cases v <;>
        simp only [Ty.holdsRef, hty, wordOf, Ty.admits, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at noRef admits hw
      rename_i s' _ _
      obtain ⟨rfl, fits⟩ := admits
      by_cases hle : Scalar.bytes width s' ≤ width.bytes
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hw
        exact ⟨_, _, rfl, rfl, fits, hle, hw.symm⟩
      · simp only [hle, ↓reduceIte, reduceCtorEq] at hw
    obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width s
    have one : scope.result = .words 1 (s.bytes width) := by
      rcases shape with ⟨-, zero⟩ | ⟨h, -, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [sTy] at * <;>
        simp only [Ty.size, Ty.shape] at * <;>
        first | exact h | omega
    rcases width.valid with bits | bits
    · have not64 : scope.width.bits ≠ 64 := by rw [inv.scopeWidth, bits]; omega
      have wNot64 : width.bits ≠ 64 := by omega
      obtain ⟨rfl, -⟩ := by
        simpa only [emitReturn, one, not64, false_and, ↓reduceIte, M.pure_ok] using lowered
      have nLtW : n < 2 ^ width.bits := by
        refine Nat.lt_of_lt_of_le fits ?_
        have wb : width.bytes = 4 := by simp [Width.bytes, bits]
        rw [wb] at sLe; rw [bits]
        cases s <;> simp [Scalar.size, Scalar.bytes, bits] at sLe ⊢ <;> omega
      have sw : s.word width n = n := by cases s <;> simp [Scalar.word, bits]
      refine ⟨_, fst, 0, Nat.zero_le _, rfl, Ends.ret fst [op], ?_, inv⟩
      simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
        List.map_cons, List.map_nil, opWord, sw, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt nLtW, resultWordsFor, wNot64, false_and,
        resultWords_scalar (width := width) sLe fits, beq_self_eq_true]
    · by_cases w32 : s = .i32 ∨ s = .u32
      · have isW : isWord32 (.scalar s) = true := by rcases w32 with rfl | rfl <;> rfl
        have sBytes4 : s.bytes width = 4 := by rcases w32 with rfl | rfl <;> simp [Scalar.bytes]
        have nLt : n < 4294967296 := by rcases w32 with rfl | rfl <;> simpa [Scalar.size] using fits
        obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
          simpa only [emitReturn, one, sTy, inv.scopeWidth, bits, isW, and_self, ↓reduceIte,
            M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
        obtain ⟨vals, fst', cost, ends, ret, inv'⟩ :=
          return_sext32 bits (n := n) inv below (sBytes4 ▸ one)
            (by simp [sTy, Ty.encode, fits, sBytes4] :
              Ty.encode width scope.resultTy (.scalar s n) = some (Memory.natBytes n 4))
            (by
              rw [opWord, BitVec.toNat_ofNat, bits]; rcases w32 with rfl | rfl
              · simp only [Scalar.word, bits, ↓reduceIte, Nat.reducePow]; split <;> omega
              · rw [Scalar.word_of_ne width (by decide)]; omega)
            (by
              simp [sTy, resultWordsFor, bits, w32, Layout.bytesToNat_natBytes,
                show (256 : Nat) ^ 4 = 4294967296 by decide, Nat.mod_eq_of_lt nLt])
        exact ⟨vals, fst', 0, Nat.zero_le _, cost, ends, ret, inv'⟩
      · have isWF : isWord32 (.scalar s) = false := by
          cases s <;>
            first
            | rfl
            | exact absurd (.inl rfl) w32
            | exact absurd (.inr rfl) w32
        have i32 : s ≠ .i32 := fun h => w32 (.inl h)
        obtain ⟨rfl, -⟩ := by
          simpa only [emitReturn, one, sTy, isWF, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            M.pure_ok] using lowered
        refine ⟨_, fst, 0, Nat.zero_le _, rfl, Ends.ret fst [op], ?_, inv⟩
        simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
          List.map_cons, List.map_nil, opWord, Scalar.word_of_ne width i32, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt
              (bits ▸ Nat.lt_of_lt_of_le fits (Scalar.size_le_64 bits s) : n < 2 ^ width.bits),
          resultWordsFor, Ty.scalar.injEq, w32, and_false,
          resultWords_scalar (width := width) sLe fits, beq_self_eq_true]
  | mem t o =>
    obtain ⟨bytes, enc, fitsAddr, readable, read⟩ := holds;
    have len := Ty.encodeIn_length width _ _ v bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← read, len] at enc
    rw [len] at fitsAddr; rw [len] at readable
    have tBelow : t < mid.nextSlot := srcBelow t (by simp [srcSlots])
    rcases shape with ⟨none, zero⟩ | ⟨words, pos, le⟩ | ⟨words, pos, le⟩ | ⟨hidden, gt⟩
    · simp only [emitReturn, none, M.pure_ok] at lowered
      exact
        ⟨[], fst, 0, Nat.zero_le _, rfl, lowered.1 ▸ Ends.ret fst [], by
          simp [Returns, resultRepresents, none, enc, zero, Memory.readBytes], inv⟩
    rotate_right
    · simp only [emitReturn, hidden, M.bind_ok, M.pure_ok, copy] at lowered
      obtain ⟨c, a₁, copied, rfl, rfl⟩ := lowered; rw [inv.scopeWidth] at copied
      have pos : 0 < scope.resultTy.size width := by omega
      obtain ⟨hiddenFits, hiddenWritable, inside, apart⟩ := inv.hiddenBuf _ hidden
      have hiddenSlot : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hidden]
      have hiddenWord := inv.hidden _ hiddenSlot
      have hiddenBelow := Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below
      have hiddenAt : (fst.frame.slots scope.hiddenSlot).toNat = run.hidden := by
        rw [hiddenWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ width.bits)]
      have := hiddenApart t o rfl hidden pos
      obtain ⟨fst₂, charged, le, reach, fresh⟩ :=
        copyBytes_reaches (ctx := run.flat) (slots := ⟨t, o, scope.hiddenSlot, 0⟩) (copy :=
          ⟨(fst.frame.slots t).toNat + o, run.hidden, scope.resultTy.size width, fst.mem⟩) copied
          { bits := width.valid, srcBelow := tBelow, dstBelow := hiddenBelow,
            ok :=
              ⟨fitsAddr (by omega), hiddenFits, readable, hiddenWritable, by
                dsimp only; omega⟩
            mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
      refine
        ⟨_, fst₂, charged, by omega, fresh.cost, Ends.seq_normal reach (Ends.ret _ _), ?_,
          (fresh.mono below).inv
            (inv.writeApart (by simpa [readBytes_length] using apart) fun a lo hi =>
              .inr (inside a lo (by simpa [readBytes_length] using hi)).2)⟩
      have written :=
        readBytes_length .. ▸
          readBytes_writeBytes_self fst.mem run.hidden
            (fst.mem.readBytes ((fst.frame.slots t).toNat + o) (scope.resultTy.size width))
      simp only [Returns, resultRepresents, hidden, enc, fresh.mem, ByteCopy.after, List.map_cons,
        List.map_nil, Flat.Operand.eval, fresh.slots _ hiddenBelow, hiddenWord, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ width.bits), readBytes_length, written,
        beq_self_eq_true, Bool.and_self]
    all_goals
      simp only [emitReturn, words, M.bind_ok, freshSlot_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, lowered⟩ := lowered
      have fits := fitsAddr (by omega)
      have wbBits : 8 * width.bytes = width.bits := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      have wb : width.bits / 8 = width.bytes := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      have firstOk' :
          bytesToWord (width.bits / 8) (min (scope.resultTy.size width) width.bytes) t o
              mid.nextSlot { mid with nextSlot := mid.nextSlot + 1 } =
            .ok (first, a₂) := by
        simpa [inv.scopeWidth, wb] using firstOk
      obtain ⟨fst₂, reach₁, fresh₁, a₂Slot, r1Word⟩ :=
        bytesToWord_fresh (ctx := run.flat) (fst := fst) firstOk'
          { bits := width.valid,
            srcBelow := by dsimp; omega,
            dstBelow := by dsimp; omega, apart := by omega, small := Nat.min_le_right _ _,
            fits := by omega,
            readable := by
              simpa [inv.scopeWidth] using
                readable_within readable (start := 0)
                  (len := min (scope.resultTy.size width) width.bytes)
                  (by omega) }
    · rcases width.valid with bits | bits
      · have not64 : scope.width.bits ≠ 64 := by rw [inv.scopeWidth, bits]; omega
        have wNot64 : width.bits ≠ 64 := by omega
        obtain ⟨rfl, rfl⟩ := by
          simpa only [↓reduceIte, not64, false_and, M.pure_ok] using lowered
        have ltW :
            Layout.bytesToNat
                (fst.mem.readBytes ((fst.frame.slots t).toNat + o)
                  (min (scope.resultTy.size width) width.bytes)) <
              2 ^ width.bits := by
          have hlt :=
            bytesToNat_lt
              (fst.mem.readBytes ((fst.frame.slots t).toNat + o)
                (min (scope.resultTy.size width) width.bytes))
          rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
          refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
          rw [← wbBits]; omega
        exact
          ⟨_, fst₂, 0, Nat.zero_le _, fresh₁.cost, Ends.seq_normal reach₁ (Ends.ret fst₂ _), by
            simp only [Returns, resultRepresents, words, enc, resultWordsFor, wNot64, false_and,
              ↓reduceIte, (resultWords_read _ _ _ _).1, List.map_cons, List.map_nil,
              Flat.Operand.eval, r1Word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltW, beq_self_eq_true],
            (fresh₁.mono below).inv inv⟩
      · by_cases w32 : scope.resultTy = .scalar .i32 ∨ scope.resultTy = .scalar .u32
        · have isW : isWord32 scope.resultTy = true := by rcases w32 with h | h <;> simp [h, isWord32]
          have sz4 : scope.resultTy.size width = 4 := by
            rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
          have wb8 : width.bytes = 8 := by simp [Width.bytes, bits]
          obtain ⟨rfl, rfl⟩ := by
            simpa only [↓reduceIte, inv.scopeWidth, bits, isW, and_self, M.pure_ok] using lowered
          have lt32 :
            Layout.bytesToNat (fst.mem.readBytes ((fst.frame.slots t).toNat + o) 4) < 4294967296 := by
            simpa [readBytes_length, show (256 : Nat) ^ 4 = 4294967296 by decide] using
              bytesToNat_lt (fst.mem.readBytes ((fst.frame.slots t).toNat + o) 4)
          rw [sz4, wb8, show min 4 8 = 4 from rfl] at r1Word
          obtain ⟨vals, fst₃, cost, ends, ret, inv₃⟩ :=
            return_sext32 bits (op := .slot mid.nextSlot) (n :=
              Layout.bytesToNat (fst.mem.readBytes ((fst.frame.slots t).toNat + o) 4))
              ((fresh₁.mono below).inv inv) (by omega) (sz4 ▸ words) (sz4 ▸ enc)
              (by simp [Flat.Operand.eval, r1Word, bits, Nat.mod_eq_of_lt lt32])
              (by simp [resultWordsFor, bits, w32])
          exact
            ⟨vals, fst₃, 0, Nat.zero_le _, cost.trans fresh₁.cost, Ends.seq_normal reach₁ ends, ret,
              inv₃⟩
        · have isWF : isWord32 scope.resultTy = false := by
            cases hty : scope.resultTy with
            | scalar s =>
              cases s <;>
                first
                | rfl
                | exact (w32 (.inl hty)).elim
                | exact (w32 (.inr hty)).elim
            | _ => rfl
          obtain ⟨rfl, rfl⟩ := by
            simpa only [↓reduceIte, isWF, Bool.and_false, Bool.false_eq_true, M.pure_ok] using lowered
          have ltW :
              Layout.bytesToNat
                  (fst.mem.readBytes ((fst.frame.slots t).toNat + o)
                    (min (scope.resultTy.size width) width.bytes)) <
                2 ^ width.bits := by
            have hlt :=
              bytesToNat_lt
                (fst.mem.readBytes ((fst.frame.slots t).toNat + o)
                  (min (scope.resultTy.size width) width.bytes))
            rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
            refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
            rw [← wbBits]; omega
          exact
            ⟨_, fst₂, 0, Nat.zero_le _, fresh₁.cost, Ends.seq_normal reach₁ (Ends.ret fst₂ _), by
              simp only [Returns, resultRepresents, words, enc, resultWordsFor, w32, and_false,
                ↓reduceIte, (resultWords_read _ _ _ _).1, List.map_cons, List.map_nil,
                Flat.Operand.eval, r1Word, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt ltW, beq_self_eq_true],
              (fresh₁.mono below).inv inv⟩
    · obtain ⟨r2, a₃, ⟨rfl, rfl⟩, second, a₄, secondOk, rfl, rfl⟩ := by
        simpa only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte, M.bind_ok, freshSlot_ok,
          M.pure_ok] using lowered
      have tSame : fst₂.frame.slots t = fst.frame.slots t := fresh₁.slots t tBelow
      have secondOk' :
          bytesToWord (width.bits / 8) (scope.resultTy.size width - width.bytes) t (o + width.bytes)
              a₂.nextSlot { a₂ with nextSlot := a₂.nextSlot + 1 } =
            .ok (second, a₄) := by
        simpa [inv.scopeWidth, wb] using secondOk
      obtain ⟨fst₃, reach₂, fresh₂, -, r2Word⟩ :=
        bytesToWord_fresh (ctx := run.flat) (fst := fst₂) secondOk'
          { bits := width.valid,
            srcBelow := by dsimp; omega,
            dstBelow := by dsimp; omega, apart := by omega, small := by omega,
            fits := by rw [tSame]; omega,
            readable := by
              rw [tSame, fresh₁.mem, ← Nat.add_assoc]
              exact readable_within readable (by omega) }
      have lt1 :
          Layout.bytesToNat (fst.mem.readBytes ((fst.frame.slots t).toNat + o) width.bytes) <
            2 ^ width.bits := by
        have hlt := bytesToNat_lt (fst.mem.readBytes ((fst.frame.slots t).toNat + o) width.bytes)
        rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul, wbBits] at hlt
        exact hlt
      have lt2 :
          Layout.bytesToNat
              (fst.mem.readBytes ((fst.frame.slots t).toNat + (o + width.bytes))
                (scope.resultTy.size width - width.bytes)) <
            2 ^ width.bits := by
        have hlt :=
          bytesToNat_lt
            (fst.mem.readBytes ((fst.frame.slots t).toNat + (o + width.bytes))
              (scope.resultTy.size width - width.bytes))
        rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
        refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
        rw [← wbBits]; omega
      have a₂Lt : mid.nextSlot < a₂.nextSlot := by omega
      exact
        ⟨_, fst₃, 0, Nat.zero_le _, fresh₂.cost.trans fresh₁.cost,
          Ends.seqs_cons reach₁ (Ends.seqs_cons reach₂ (Ends.ret fst₃ _)), by
          simp only [Returns, resultRepresents, words, enc, fresh₁.mem, resultWordsFor,
            show (2 : Nat) ≠ 1 by omega, false_and, and_false, ↓reduceIte,
            (resultWords_read _ _ _ _).2,
            show min (scope.resultTy.size width) width.bytes = width.bytes by omega,
            List.map_cons, List.map_nil,
            show min (scope.resultTy.size width - width.bytes) width.bytes =
                scope.resultTy.size width - width.bytes by omega,
            Flat.Operand.eval, fresh₂.slots mid.nextSlot a₂Lt, r1Word, r2Word, tSame,
            Nat.add_assoc, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2, beq_self_eq_true],
          ((fresh₁.trans (fresh₂.mono (by omega))).mono below).inv inv⟩

/-- A found atom is ready to be returned: its bytes in memory are a cell's, which shares none
with the hidden result buffer. -/
public theorem AtomFound.returnReady {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {code : Flat.Stmt} {st : State} {fst₀ fst : Flat.State width.bits} {src : Src} {v : Val}
    (found : AtomFound run scope alloc mid code fst₀ fst scope.resultTy v src)
    (inv : Inv run scope alloc st fst₀)
    (cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result)
    (below : alloc.nextSlot ≤ mid.nextSlot) : ReturnReady run scope alloc mid st fst src v
    where
  inv := found.fresh.inv inv
  holds := found.holds
  srcBelow := found.below
  hiddenApart t o hs hr pos := by
    obtain ⟨j, cell, base, cellAt, cellTy, cellPlace, atBase⟩ := found.memCell t o hs
    obtain ⟨-, -, -, apart⟩ := (found.fresh.inv inv).hiddenBuf _ hr
    have disjoint :=
      apart cell (List.mem_of_getElem? cellAt) ⟨base, scope.resultTy.size width, cell.writable⟩
        (by simp [Cell.span, cellPlace, cellTy])
    rw [← atBase pos] at disjoint
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
    omega
  cls := cls
  below := below

/-- The source `tempFor` gives a temporary's value: nothing, its slot or pair of slots, or its
bytes at the address in its slot. -/
@[expose] public def TempSrc (width : Width) (ty : Ty) (dest : Dest) (src : Src) : Prop :=
  dest = .none ∧ src = .none ∨
    (∃ n, dest = .slot n ∧ src = .word (.slot n)) ∨
    (∃ n, dest = .pair n ∧ src = .pair n) ∨
    (∃ n, Lower.Ty.isWide width ty = true ∧ dest = .pair n ∧ src = .wide (.slot n) (.slot (n + 1))) ∨
    ∃ t, dest = .mem t 0 ∧ src = .mem t 0

/-- `tempFor` gives a home as a `let`'s variable gets one, with the source of its value. -/
public theorem tempFor_shape {width : Width} {ty : Ty} {a a' : Alloc} {dc : Flat.Stmt} {dest : Dest}
    {src : Src} (h : tempFor width ty a = .ok ((dc, dest, src), a')) :
    ∃ home, HomeShape width ty a home dc dest a' ∧ TempSrc width ty dest src := by
  cases ty <;> simp only [tempFor, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at h
  case scalar s =>
    by_cases hw : width.bytes < s.bytes width
    · simp only [hw, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc, Lower.Ty.isWide, hw]⟩
      simpa [Nat.add_assoc] using
        HomeShape.wide (width := width) (ty := .scalar s) (alloc := a)
          (by simp [Lower.Ty.isWide, hw])
    · simp only [hw, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact
        ⟨_, .slot (by simp [Ty.isWord]; omega) (by simp [Lower.Ty.isWide, hw]), by simp [TempSrc]⟩
  all_goals
    first
    | obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .none rfl, by simp [TempSrc]⟩
    | obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .slot rfl rfl, by simp [TempSrc]⟩
    | obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc]⟩
      simpa [Nat.add_assoc] using HomeShape.pair (width := width) _ _ rfl
    | obtain ⟨_, _, alloc, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨_, .frame _ _ (by simp) (by simp) alloc, by simp [TempSrc]⟩

/-- A destination stays one in a state whose slots that hold its address are the same. -/
public theorem DestOk.reframe {width : Width} {run : Run width} {scope : Scope} {a : Alloc}
    {fst fst' : Flat.State width.bits} {ty : Ty} {dest : Dest} (h : DestOk run scope a fst ty dest)
    (kept : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n) :
    DestOk run scope a fst' ty dest :=
  ⟨h.below, h.fits, by
    rw [destCell_congr kept]; exact h.fresh, fun a o hd pos => by
    subst hd; rw [kept a (by simp [destReads])]; exact h.noWrap a o rfl pos⟩

/-! ## What a call leaves -/

/-- A data block in the free stack, which no region of the caller's memory covers, enters. -/
private theorem enterFrame_ok {mem : Memory} {addr bytes : Nat}
    (free : ∀ a, addr ≤ a → a < addr + bytes → (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem addr bytes =
      some { mem with regions := frameRegion addr bytes :: mem.regions } := by
  rw [enterFrame, ite_eq_left_iff.2 (fun h => absurd ?_ h)]
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro r hr; refine Decidable.byContradiction fun h => ?_
  have := free (max r.base addr) (by omega) (by omega)
  simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this r hr ⟨by omega, by omega⟩

/-- Only the first result word of a call, the hidden pointer when there is one, counts for
whether its results represent a value. -/
private theorem resultRepresents_words {width : Width} {cls : ResultClass} {ty : Ty} {v : Val} {w : Nat}
    {words : List Nat} {results : List Nat} {mem : Memory}
    (head : ∀ b, cls = .hidden b → words.head? = some w) :
    resultRepresents width cls ty v words results mem =
      resultRepresents width cls ty v [w] results mem := by
  cases cls <;> try rfl
  obtain ⟨tail, rfl⟩ : ∃ tail, words = w :: tail := by
    cases words with
    | nil => cases head _ rfl
    | cons _ tail => exact ⟨tail, congrArg (· :: tail) (Option.some.inj (head _ rfl))⟩
  simp only [resultRepresents]; cases Ty.encode width ty v <;> rfl

/-- The final values of the exclusive references and slices are what the targets' cells hold,
whose bytes are their encodings. -/
private theorem finals_represent {width : Width} {mem : Memory} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {st : State} :
    ∀ {tys : List Ty} {vals : List Val} {spans : List Span} {next next' : Nat} {en : EntryCells}
      {finals : List Val},
      entryCells tys vals next' = some en →
        TargetsOk width mem (targetCells tys vals spans) spans en.targets →
        (∀ k c,
          (targetCells tys vals spans)[k]? = some c →
            ∃ v, st.cellAt (next + k) = some v ∧ Holds width homeOf fst c v) →
        finalValues st tys next = some finals →
        ∀ extra, finalsRepresent width fst.mem tys (spans ++ extra) finals = true
  | [], [], spans, _, _, _, finals, _, targets, _, values, extra => by
    simp only [finalValues, Option.some.injEq] at values; subst values;
    simp only [finalsRepresent, List.isEmpty_nil]
  | ty :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values, extra => by
    cases ty with
    | ref ex _
    | slice ex
      _ =>
      first
      | obtain ⟨later, laterOk, rfl⟩ := entryCells_ref entry
      | obtain ⟨_, later, rfl, laterOk, rfl⟩ := entryCells_slice entry
      obtain _ | ⟨s, spans⟩ := spans; · simp [targetCells, TargetsOk] at targets
      simp only [targetCells, TargetsOk] at targets held; obtain ⟨w, hw, hold⟩ := held 0 _ rfl
      have rest :=
        fun (finals' : List Val) (values' : finalValues st tys (next + 1) = some finals') =>
        finals_represent (next := next + 1) laterOk targets.2
          (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) values'
      simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
      cases ex with
      | false => simpa [finalsRepresent] using rest finals values extra
      | true =>
        rw [Nat.add_zero] at hw; simp only [↓reduceIte, hw] at values
        cases hr : finalValues st tys (next + 1) <;>
          simp only [hr, reduceCtorEq, Option.some.injEq] at values
        rename_i finals'; subst values
        unfold Holds at hold; rw [targets.1.place] at hold; obtain ⟨bytes, enc, read⟩ := hold
        rw [Ty.encodeIn_eq width homeOf _ targets.1.noRef] at enc
        first
        | simp [finalsRepresent, enc, read, rest finals' hr extra]; done
        | obtain ⟨elems', rfl⟩ : ∃ elems', w = .agg elems' := by
            cases w <;> simp only [Ty.encode, reduceCtorEq] at enc; exact ⟨_, rfl⟩
          obtain ⟨len, -⟩ : _ ∧ _ := by simpa [Ty.encode] using enc
          simp [finalsRepresent, len, enc, read, rest finals' hr extra]
    | _ =>
      obtain ⟨later, laterOk, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [entryCells] using entry)
      simp only [finalValues, Ty.isByRef, targetCells] at values targets held
      simpa [finalsRepresent] using finals_represent laterOk targets held values extra
  | [], _ :: _, _, _, _, _, _, entry, _, _, _, _ | _ :: _, [], _, _, _, _, _, entry, _, _, _, _ =>
    by simp [entryCells] at entry

/-- A value held at a temporary, fresh storage, is held by the temporary's source, whose slots
are the temporary's. -/
public theorem StoreReady.tempSrc {width : Width} {run : Run width} {scope : Scope} {a : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {dest : Dest} {src : Src} {v : Val}
    (ready : StoreReady run scope a st fst ty dest) (srcIs : TempSrc width ty dest src)
    (unit : dest = .none → ty = .unit ∧ v = .unit)
    (holds : ∀ cell, destCell fst ty dest = some cell → Holds width (homeIn run scope) fst cell v) :
    SrcAt (homeIn run scope) fst ty v src ∧ ∀ n ∈ srcSlots src, n ∈ destSlots dest := by
  refine
    ⟨?_, fun n h => by
      rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        simp only [srcSlots, destSlots, operandSlots, List.mem_append, List.not_mem_nil,
          List.mem_cons, or_false] at h ⊢ <;>
        exact h⟩
  rcases srcIs with ⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, hw, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · exact unit rfl
  · simpa [Holds, SrcAt] using holds _ rfl
  · exact holds _ rfl
  · cases ty with
    | scalar s =>
      have hw' : width.bytes < s.bytes width := by simpa [Lower.Ty.isWide] using hw
      have h' := holds _ rfl
      cases v <;>
        simp only [destCell, Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at h'
      obtain ⟨rfl, _, ⟨_, nLt⟩, s0, s1⟩ := h'
      exact ⟨s, _, rfl, rfl, hw', by simp [Ty.admits, nLt], s0, s1⟩
    | _ => simp [Lower.Ty.isWide] at hw
  · obtain ⟨bytes, enc, read⟩ := holds _ rfl; have len := Ty.encodeIn_length width _ _ v bytes enc
    refine
      ⟨bytes, enc, fun pos => len ▸ (DestOk.room ready (len ▸ pos)).1, ?_, by
        simpa [effectiveAddr] using read⟩
    rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
    · simp [len, zero, Memory.readable]
    · exact len ▸ Memory.readable_of_writable (DestOk.room ready pos).2

/-- A body's value held at its result's temporary, fresh storage of the data block, is ready to
be returned from its source: the temporary's bytes, in the free stack, share none with the hidden
result buffer, which lies outside it. -/
private theorem tempReady {width : Width} {run : Run width} {scope : Scope} {a mid : Alloc} {st : State}
    {fst : Flat.State width.bits} {dest : Dest} {src : Src} {v : Val}
    (ready : StoreReady run scope a st fst scope.resultTy dest)
    (srcIs : TempSrc width scope.resultTy dest src)
    (unit : dest = .none → scope.resultTy = .unit ∧ v = .unit)
    (holds :
      ∀ cell,
        destCell fst scope.resultTy dest = some cell → Holds width (homeIn run scope) fst cell v)
    (cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result)
    (below : a.nextSlot ≤ mid.nextSlot) : ReturnReady run scope a mid st fst src v := by
  obtain ⟨srcAt, slots⟩ := ready.tempSrc srcIs unit holds
  refine
    ⟨ready.inv, srcAt, fun n h => Nat.lt_of_lt_of_le (ready.dest.below n (slots n h)).1 below,
      fun t o hs hr pos => ?_, cls, below⟩
  obtain ⟨rfl, rfl⟩ : dest = .mem t 0 ∧ o = 0 := by
    rcases srcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨t', d, h⟩ <;>
      rw [h] at hs <;> cases hs
    exact ⟨d, rfl⟩
  have noWrap := ready.dest.noWrap _ _ rfl pos;
  obtain ⟨lo, hi, -⟩ := ready.dest.fresh.2 _ rfl _ rfl pos
  simp only [effectiveAddr_ofNat noWrap rfl] at lo hi
  obtain ⟨-, -, outside, -⟩ := ready.inv.hiddenBuf _ hr;
  have top := Nat.le_trans ready.inv.allocated.top ready.fits
  refine Decidable.byContradiction fun h => ?_
  have := (outside (max ((fst.frame.slots t).toNat + 0) run.hidden) (by omega) (by omega)).1
  rw [ready.inv.runOk.block _ (by omega) (by omega)] at this; cases this

/-! ## The function -/

public theorem fn_sim (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool) (simBody : ExpSim width f.body)
    (lowered : lowerFn width f = .ok flatFn)
    (premises : Premises width core flat f flatFn dataAddr free) :
    RealisesAt width free f.sig (f.meaning core) fun vals =>
      Runs width flat flatFn dataAddr (tickBoundAt width f flatFn vals) := by
  intro conv convOk vals world r words mem small view freeOk called
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered; · cases lowered
  rename_i flatBody alloc runOk; simp only [Except.ok.injEq, StateT.run] at lowered runOk
  obtain ⟨params, a₁, paramsOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨⟨dc, dest, src⟩, a₂, tempOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨bodyCode, a₃, bodyOk, runOk⟩ := M.bind_ok.1 runOk
  obtain ⟨ret, a₄, retOk, runOk⟩ := M.bind_ok.1 runOk; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 runOk
  simp only [Fn.meaning] at called
  (split at called <;> try (cases called; done)); rename_i en hen
  (split at called <;> try (cases called; done)); rename_i out evalBody
  (split at called <;> try (cases called; done)); rename_i result finals sigResult finalsOk;
  cases called
  let e : Entry width := ⟨core, flat, f, flatFn, dataAddr, free, conv, vals, world, words, mem⟩
  have ok : e.Ok :=
    { coreWidth := premises.sameWidth, conv := convOk, small, represents := view,
      free := freeOk, block := premises.placed.2.1, blockEnd := premises.placed.2.2 }
  have g₁ := grows_lowerParams width f.body _ _ _ _ _ _ _ paramsOk;
  have g₂ := grows_tempFor width f.sig.result _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ bodyOk; have g₄ := grows_emitReturn _ src _ _ _ retOk
  have fitsAt : ∀ a, Alloc.Grows a a₄ → a.dataMax ≤ e.run.dataBytes := fun a g => by
    show _ ≤ flatFn.dataBytes
    have align := (g₁.trans (g₂.trans (g₃.trans g₄))).align; simp only at align
    exact lowered ▸ Nat.le_trans g.size (Layout.roundUp_ge _ _ (by omega))
  obtain ⟨paramTys, paramW, fstP, reachP, invP⟩ :=
    ok.paramsInv hen paramsOk (fitsAt _ (g₂.trans (g₃.trans g₄)))
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  obtain ⟨fstQ, reachQ, freshQ, temp⟩ :=
    letHome invP (nv := ⟨f.sig.result, home, true⟩) shape (fitsAt _ (g₃.trans g₄))
  obtain ⟨fst₂, reachI, freshI, keptI⟩ :
    ∃ fst₂,
      Reaches flat
          (match dest with
          | .slot n => .mov n (.imm 0)
          | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
          | _ => .skip)
          fstQ fst₂ ∧
        OnlyFresh a₁ fstQ fst₂ ∧ ∀ n ∈ destReads dest, fst₂.frame.slots n = fstQ.frame.slots n :=
    by
    rcases srcIs with ⟨rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, rfl, -⟩ | ⟨n, _, rfl, -⟩ | ⟨t, rfl, -⟩ <;>
      first
      | exact ⟨fstQ, Reaches.skip _, OnlyFresh.refl _ _, fun _ _ => rfl⟩
      |
        exact
          ⟨_, Reaches.mov _ _ _, OnlyFresh.set (temp.slotsAbove n (by simp [destSlots])) _, by
            simp [destReads]⟩
      |
        exact
          ⟨_, (Reaches.mov _ _ _).seq (Reaches.mov _ _ _),
            (OnlyFresh.set (temp.slotsAbove n (by simp [destSlots])) _).trans
              (OnlyFresh.set (temp.slotsAbove (n + 1) (by simp [destSlots])) _),
            by simp [destReads]⟩
  let ctx : Check.Ctx :=
    { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
      inLoop := false, callable := callSites f.body }
  obtain ⟨tyB, typed, tyIs⟩ :
    ∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧ ∀ t, tyB = some t → t = f.sig.result := by
    have h := premises.checked.1; simp only [Check.fn, convOk] at h; split at h <;> try cases h
    · exact ⟨_, ‹_›, by simp⟩
    · (split at h <;> try cases h);
      exact
        ⟨_, ‹_›, fun _ h' => by
          cases h'; simpa using ‹(_ == f.sig.result) = true›⟩
  obtain ⟨borrowed, borrowOk⟩ : ∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r := by
    have h := premises.checked.2; unfold Borrow.fn at h; dsimp only at h; repeat' split at h
    all_goals
      first
      | exact ⟨_, (Borrow.borrowExp_inLoop ctx false [] [] [] f.body).symm.trans ‹_›⟩
      | simp only [bind, Except.bind, reduceCtorEq] at h
  have prem : Borrow.NoAlias.Premises core (callSites f.body) f vals :=
    ⟨premises.sameWidth ▸ premises.checked.1, premises.sameWidth ▸ premises.checked.2,
      callView_refFree view, premises.calleesRefFree⟩
  have before :
    Before e.run ⟨_, dest, a₂, a₃, bodyCode⟩ ⟨ctx, tyB, [], []⟩ f.body
      { cells := en.params.reverse ++ en.targets.reverse, world, steps := 0 } fst₂ :=
    { lowered := bodyOk, fits := fitsAt _ g₄,
      workFits := by
        show _ ≤ flatFn.work; rw [← lowered]; exact g₄.work
      typed, borrowed := ⟨_, borrowOk⟩
      agrees :=
        ⟨rfl, by
          simp [ctx, List.map_reverse, Function.comp_def, paramTys]; rfl, rfl, rfl,
          (ofSig_parts convOk).2, by
          simp only [ctx, List.map_map, Function.comp_def]
          rw [← paramTys, List.map_reverse, List.map_reverse, List.map_map]; congr 1
          exact List.map_congr_left fun v h => by simp [paramW v h]⟩
      callees := ⟨premises.callees, premises.externs, premises.syscalls, premises.sameOracle⟩
      inv := ((freshQ.trans freshI).inv invP).realloc (invP.allocated.grow g₂)
      sound := fun visit mem =>
        have fnMem : visit ∈ Borrow.NoAlias.fnVisits core f vals world := by
          unfold Borrow.NoAlias.fnVisits; rw [hen]; exact mem
        ⟨by
          simpa [premises.sameWidth] using
            Borrow.NoAlias.statement core _ f vals world prem visit fnMem,
          Borrow.NoAlias.valueNoEscape core _ f vals world prem visit fnMem⟩
      dest := fun t ht => by
        rw [tyIs t ht]; exact temp.dest.reframe keptI }
  obtain ⟨fuel, finish⟩ := simBody e.run _ _ _ fst₂ out before evalBody
  have noneUnit : dest = .none → f.sig.result = .unit := by
    rintro rfl; cases shape; assumption
  let sc : Scope :=
    { width, vars := params.vars.reverse, inLoop := false, resultTy := f.sig.result,
      result := conv.result, hiddenSlot := 0 }
  obtain ⟨vals', fstF, charged, le, ends, returns, invF⟩ :
    ∃ vals' fstF charged,
      charged ≤ flatFn.work ∧
        Ends flat (seqs [bodyCode, ret]) fst₂
          (.ret vals' { fstF with cost := fstF.cost + charged }) ∧
        Returns e.run sc result vals' fstF.mem ∧ Inv e.run sc a₂ out.state fstF :=
    by
    change Finish e.run _ a₂ tyB dest fst₂ out (Flat.exec flat fuel bodyCode fst₂) at finish
    cases hx : Flat.exec flat fuel bodyCode fst₂ <;> rw [hx] at finish
    case normal fstB =>
      obtain ⟨keeps, sig⟩ := finish;
      cases hs : out.signal with
      | normal v =>
        rw [hs] at sig; obtain rfl : v = result := by simpa [hs, Signal.result] using sigResult
        obtain ⟨⟨t, ht, unitOk⟩, invB, holdsB⟩ := sig; obtain rfl := tyIs t ht
        obtain ⟨vals', fstF, charged, le, -, endsR, returns, invF⟩ :=
          emitReturn_ends
            (tempReady
              ⟨invB, (temp.dest.reframe keptI).reframe (keeps.reads (temp.dest.reframe keptI)),
                fitsAt _ (g₃.trans g₄)⟩
              srcIs (fun h => ⟨noneUnit h, unitOk (noneUnit h)⟩)
              (fun cell hc => holdsB _ cell ht hc) (ofSig_parts convOk).2 g₃.slots)
            retOk
        exact
          ⟨vals', fstF, charged, (congrArg Flat.Fn.work lowered) ▸ le,
            Ends.seqs_cons ⟨fuel, hx⟩ endsR, returns, invF⟩
      | _ =>
        rw [hs] at sig; exact sig.elim
    case branch d fstB =>
      rcases finish.2.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Signal.result] at sigResult
    case ret vals' fstF =>
      obtain ⟨v, hs, returns, invF⟩ := finish;
      obtain rfl : v = result := by simpa [hs, Signal.result] using sigResult
      exact
        ⟨vals', fstF, 0, Nat.zero_le _, Ends.seqs_stop (ys := [ret]) ⟨by simp, fuel, hx⟩ (by simp),
          returns, invF⟩
    all_goals exact finish.elim
  obtain ⟨-, fuelAll, ran⟩ :
    Ends flat flatFn.body e.start (.ret vals' { fstF with cost := fstF.cost + charged }) :=
    (congrArg Flat.Fn.body lowered) ▸
      Ends.seqs_cons reachP (Ends.seqs_cons reachQ (Ends.seqs_cons reachI ends))
  have len : vals'.length = flatFn.results := by
    rw [← List.length_map (f := BitVec.toNat), resultRepresents_length returns, ← lowered]; rfl
  have params' : (words.map (BitVec.ofNat width.bits)).length = flatFn.params := by
    rw [List.length_map, ok.parts.1, ← lowered]
  refine
    ⟨⟨vals', leaveFrame fstF.mem dataAddr flatFn.dataBytes, fstF.world⟩,
      ⟨fuelAll, fstF.cost + charged, ?_, ?_⟩,
      ⟨invF.world, ?_, ?_, ?_, fun a nf ns => invF.untouched a nf ns⟩⟩
  · simp only [Flat.Fn.run, params', ne_eq, not_true_eq_false, ↓reduceIte,
      enterFrame_ok (fun a lo hi => freeOk a (premises.placed.2.1 a lo hi))]
    exact (ran : Flat.exec flat fuelAll flatFn.body _ = _).symm ▸ by simp [len]
  · have :=
      (by simpa [premises.sameWidth] using Exp.eval_steps_le core f.body _ out evalBody :
        out.state.steps ≤ f.body.stepBound width)
    have := Fn.steps_le_sized hen evalBody; have hc := charge_le invF.cost le
    rw [show e.run.work = flatFn.work from rfl] at hc
    have :=
      Nat.mul_le_mul_left (flatFn.work + 1)
        (show
          out.state.steps + 1 ≤ min (f.body.stepBound width) (f.sized.eval (vals.map Val.size)) + 2
          by omega)
    dsimp only [tickBoundAt]; omega
  · rw [resultRepresents_words (w := e.run.hidden) fun b h => by
        obtain ⟨rest, hw, -⟩ := ok.hiddenSpan h; show e.words.head? = _; rw [hw]; rfl]
    exact returns
  · change
      finalsRepresent width (leaveFrame fstF.mem dataAddr flatFn.dataBytes) f.sig.params
          e.view.spans finals =
        true
    rw [ok.parts.2.2.2.2]
    refine
      finals_represent (next := 0) (homeOf := homeIn e.run sc) (fst :=
        { fstF with mem := leaveFrame fstF.mem dataAddr flatFn.dataBytes }) hen (ok.targets hen)
        (fun k c h => ?_) finalsOk _
    obtain ⟨klt, idx⟩ :=
      cellAt_index (cells := cellsOf e.run sc)
        (by
          rw [cellsOf,
            show e.run.targets = (targetCells e.fn.sig.params e.vals e.args.spans).reverse from rfl,
            cellAt_targets (List.getElem?_eq_some_iff.1 h).1];
          exact h)
    have same := invF.cells.1
    obtain ⟨v, hv⟩ : ∃ v, out.state.cells[(cellsOf e.run sc).length - 1 - k]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    exact
      ⟨v, by
        rw [Nat.zero_add, State.cellAt_index (by omega), same]; exact hv,
        (invF.cells.2 _ _ _ idx hv).congrMem rfl fun _ _ _ _ => rfl⟩
  · show (fstF.mem.regions.erase _) = mem.regions; rw [invF.regions]; exact List.erase_cons_head _ _

end Millipede.Lower.Sim
