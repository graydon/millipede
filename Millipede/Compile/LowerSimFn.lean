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

/-- Context for lowering and executing a function return statement. This is data. -/
public structure ReturnCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator at term start -/
  alloc : Alloc
  /-- allocator before `emitReturn` -/
  mid : Alloc
  /-- Core state before returning -/
  st : State
  /-- Flat state before returning -/
  fst : Flat.State width.bits
  /-- lowered source of the returned value -/
  src : Src
  /-- Core value being returned -/
  val : Val

/-- Preconditions for `emitReturn`, relating the states with the value at its source, bounding its
slots, matching the result class, and keeping memory bytes apart from any hidden result buffer.
This is proof-only evidence. -/
public structure ReturnReady {width : Width} (c : ReturnCtx width) : Prop where
  /-- the states are related -/
  inv : Inv c.run c.scope c.alloc c.st c.fst
  /-- the source holds the value -/
  holds : SrcAt (homeIn c.run c.scope) c.fst c.scope.resultTy c.val c.src
  /-- the source's slots were allocated before `emitReturn` -/
  srcBelow : ∀ n ∈ srcSlots c.src, n < c.mid.nextSlot
  /-- bytes in memory share none with the hidden result buffer -/
  hiddenApart :
    ∀ t o,
      c.src = .mem t o →
        c.scope.result = .hidden (c.scope.resultTy.size width) →
        0 < c.scope.resultTy.size width →
        (c.fst.frame.slots t).toNat + o + c.scope.resultTy.size width ≤ c.run.hidden ∨
          c.run.hidden + c.scope.resultTy.size width ≤ (c.fst.frame.slots t).toNat + o
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy c.scope.width c.scope.resultTy = .ok c.scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : c.alloc.nextSlot ≤ c.mid.nextSlot

/-- Runtime output values produced by `emitReturn`. This is data. -/
public structure ReturnData (width : Width) where
  /-- returned machine words -/
  vals : List (Word width.bits)
  /-- Flat state before adding the return work charge -/
  fstOut : Flat.State width.bits
  /-- work charged by `emitReturn` -/
  charged : Nat

/-- Outcome of running `emitReturn` from a `ReturnCtx`. This is proof-only evidence. -/
public structure ReturnOut {width : Width} (c : ReturnCtx width) (after : Alloc) (code : Flat.Stmt)
    (out : ReturnData width) : Prop where
  /-- work charged by `emitReturn` stays within `after.work` -/
  workLe : out.charged ≤ after.work
  /-- base cost is preserved before adding `out.charged` -/
  costEq : out.fstOut.cost = c.fst.cost
  /-- return code ends with `.ret out.vals` -/
  ends :
    Ends c.run.flat code c.fst
      (.ret out.vals { out.fstOut with cost := out.fstOut.cost + out.charged })
  /-- returned words and memory represent `c.val` -/
  returns : Returns c.run c.scope c.val out.vals out.fstOut.mem
  /-- state invariant is preserved -/
  inv : Inv c.run c.scope c.alloc c.st out.fstOut

/-- Named view of `Inv.hiddenBuf` facts for a hidden result buffer. This is proof-only evidence. -/
private structure HiddenBufView {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (bytes : Nat) : Prop where
  /-- hidden buffer range fits below `2 ^ bits` -/
  fits : run.hidden + bytes ≤ 2 ^ width.bits
  /-- hidden buffer is writable in `fst.mem` -/
  writable : fst.mem.writable run.hidden bytes = true
  /-- hidden buffer lies in exclusive spans outside the free stack -/
  inside :
    ∀ addr,
      run.hidden ≤ addr →
        addr < run.hidden + bytes →
        run.free addr = false ∧
          ∃ span ∈ run.spans, span.exclusive = true ∧ span.contains addr = true
  /-- hidden buffer is disjoint from every live cell span -/
  apart :
    ∀ cell ∈ cellsOf run scope,
      ∀ span, cell.span width = some span → span.disjoint ⟨run.hidden, bytes, true⟩ = true

/-- `Inv.hiddenBuf` yields a named `HiddenBufView`. -/
private theorem hiddenBuf_view {width : Width} {ctx : InvStateCtx width} {bytes : Nat}
    (inv : Inv ctx.run ctx.scope ctx.alloc ctx.state ctx.flatState)
    (hr : ctx.scope.result = .hidden bytes) :
    HiddenBufView ctx.run ctx.scope ctx.flatState bytes := by
  have h := inv.hiddenBuf bytes hr
  constructor <;> grind

/-- Sign-extending a 32-bit return operand on a 64-bit target yields a valid `ReturnOut` via
`FreshPhase.of_sext32`. -/
private theorem return_sext32 {width : Width} {c : ReturnCtx width} {after : Alloc} :
    ∀ {op : Flat.Operand} {valNat : Nat} {bytes : List UInt8},
      width.bits = 64 →
        Inv c.run c.scope c.alloc c.st c.fst →
        c.alloc.nextSlot ≤ c.mid.nextSlot →
        c.scope.result = .words 1 4 →
        Ty.encode width c.scope.resultTy c.val = some bytes →
        (op.eval c.fst.frame).toNat % 2 ^ 32 = valNat →
        resultWordsFor width c.scope.resultTy bytes 1 = [Scalar.word width .i32 valNat] →
        ∃ out : ReturnData width,
          ReturnOut c after (seqs [sext32 c.mid.nextSlot op, .ret [.slot c.mid.nextSlot]]) out := by
  intro op valNat bytes bits inv below one enc opMod rwf
  have hw64 : width = .w64 := by
    cases width
    subst bits
    rfl
  subst hw64
  obtain ⟨fst2, sext⟩ :=
    FreshPhase.of_sext32 (run := c.run) (fst := c.fst) (a := c.mid) (b := c.mid) (dst :=
      c.mid.nextSlot) (op := op) bits (Nat.le_refl _) (Alloc.Grows.refl _)
  refine
    ⟨⟨_, fst2, 0⟩, Nat.zero_le _, sext.fresh.cost, Ends.seq_normal sext.reaches (Ends.ret _ _), ?_,
      (sext.fresh.mono below).inv inv⟩
  simp only [Returns, resultRepresents, one, enc, List.map_cons, List.map_nil, Operand.eval_slot,
    sext.post, opMod, rwf, beq_self_eq_true]

/-- Splitting a 64-bit natural number's 8-byte encoding into two 32-bit result words. -/
private theorem resultWords_wide (n : Nat) (nLt64 : n < 2 ^ 64) :
    resultWords .w32 (Memory.natBytes n 8) 2 = [n % 2 ^ 32, n / 2 ^ 32] := by
  have wb : Width.w32.bytes = 4 := rfl
  have hcut :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
    rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
      natBytes_add n 4 4]
  simp only [resultWords, List.range_succ, List.range_zero, List.map_nil, List.map_cons,
    Nat.mul_zero, Nat.mul_one, List.nil_append, List.singleton_append, wb, Layout.window,
    List.drop_zero, List.cons.injEq, and_true]
  rw [hcut]
  simp [List.take_left', List.drop_left', List.take_of_length_le, Memory.natBytes_length,
    Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
    Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]

/-- Returning a 64-bit wide scalar from two 32-bit operands produces `ReturnOut`. -/
private theorem emitReturn_wide {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {lo hi : Flat.Operand} :
    ReturnReady c →
      emitReturn c.scope c.src c.mid = .ok (code, after) →
      c.src = .wide lo hi → ∃ out : ReturnData width, ReturnOut c after code out := by
  intro hReady lowered hSrc
  have clsW : ResultClass.ofTy width c.scope.resultTy = .ok c.scope.result := by
    simpa [hReady.inv.scopeWidth] using hReady.cls
  obtain ⟨-, shape⟩ := ofTy_ok clsW
  have holds := hReady.holds
  rw [hSrc] at holds lowered
  obtain ⟨⟨s, n⟩, wv⟩ := WideSrcInfo.of_srcAt holds
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have := (Scalar.bytes_le width s).2.2
        have : width.bytes = 8 := by simp [Width.bytes, h]
        have hWide : width.bytes < s.bytes width := wv.wide
        omega
    cases width
    subst h32
    rfl
  subst hw32
  have wb : Width.w32.bytes = 4 := rfl
  have sBytes : s.bytes .w32 = 8 := by
    have hWide := wv.wide
    cases s <;> simp [Scalar.bytes, wb] at hWide ⊢
  have two : c.scope.result = .words 2 8 := by
    rw [wb] at shape
    rcases shape with ⟨-, zero⟩ | ⟨-, -, le⟩ | ⟨h, -⟩ | ⟨-, gt⟩ <;> rw [wv.tyEq] at * <;>
      simp [Ty.size, Ty.shape, sBytes] at * <;>
      first
      | exact h
      | omega
  have hCode : Flat.Stmt.ret [lo, hi] = code :=
    (by simpa only [emitReturn, two, M.pure_ok] using lowered : _ ∧ _).1
  have nLt : n < s.size .w32 := by
    have hAdm := wv.admits
    simpa [wv.tyEq, wv.valEq, Ty.admits] using hAdm
  have nLt64 : n < 2 ^ 64 := by
    have hWide := wv.wide
    cases s <;> simp [Scalar.bytes, Scalar.size, wb] at hWide nLt ⊢ <;> omega
  refine
    ⟨⟨_, c.fst, 0⟩, Nat.zero_le _, rfl, by
      rw [← hCode]
      exact Ends.ret c.fst [lo, hi], ?_, hReady.inv⟩
  have loNat : (lo.eval c.fst.frame).toNat = n % 2 ^ 32 := by
    rw [wv.loEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)
  have hiNat : (hi.eval c.fst.frame).toNat = n / 2 ^ 32 := by
    rw [wv.hiEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)
  simp only [Returns, resultRepresents, two, wv.tyEq, wv.valEq, Ty.encode, nLt, and_true,
    ↓reduceIte, sBytes, List.map_cons, List.map_nil, loNat, hiNat, resultWordsFor,
    show (2 : Nat) ≠ 1 by decide, false_and, and_false, resultWords_wide n nLt64, beq_self_eq_true]

/-- Decoded scalar facts for a `.word op` return source. This is proof-only evidence. -/
private structure WordReturnScalar {width : Width} (c : ReturnCtx width) (op : Flat.Operand)
    (s : Core.Scalar) (n : Nat) : Prop where
  /-- scope result type is `.scalar s` -/
  tyEq : c.scope.resultTy = .scalar s
  /-- value is `.scalar s n` -/
  valEq : c.val = .scalar s n
  /-- `n` fits in `s` -/
  inRange : n < s.size width
  /-- `s` fits in one machine word -/
  small : s.bytes width ≤ width.bytes
  /-- `op` evaluates to `s.word width n` -/
  opWord : op.eval c.fst.frame = BitVec.ofNat width.bits (s.word width n)

/-- A ref-free `.word op` return source witness yields `WordReturnScalar`. -/
private theorem wordReturn_scalar {width : Width} {c : ReturnCtx width} {op : Flat.Operand}
    (noRef : Lower.Ty.holdsRef c.scope.resultTy = false)
    (holds : SrcAt (homeIn c.run c.scope) c.fst c.scope.resultTy c.val (.word op)) :
    ∃ s n, WordReturnScalar c op s n := by
  obtain ⟨admits, w, hWord⟩ := holds
  have hw := hWord.1
  have opWord := hWord.2
  cases hty : c.scope.resultTy <;> cases hval : c.val <;> rw [hty] at noRef admits hw <;>
    rw [hval] at admits hw <;>
    simp only [Ty.holdsRef, wordOf, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      reduceCtorEq, Bool.false_eq_true] at noRef admits hw
  rename_i s' _ _
  obtain ⟨rfl, fits⟩ := admits
  by_cases hle : Scalar.bytes width s' ≤ width.bytes
  · simp only [hle, ↓reduceIte, Option.some.injEq] at hw
    exact ⟨s', _, hty, hval, fits, hle, by simpa [hw] using opWord⟩
  · simp only [hle, ↓reduceIte, reduceCtorEq] at hw

/-- Returning a 32-bit scalar word on a 64-bit target via `sext32` produces `ReturnOut`. -/
private theorem emitReturn_word_sext32 {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {op : Flat.Operand} :
    ∀ {s : Core.Scalar} {n : Nat},
      ReturnReady c →
        emitReturn c.scope c.src c.mid = .ok (code, after) →
        WordReturnScalar c op s n →
        c.src = .word op →
        width.bits = 64 →
        (s = .i32 ∨ s = .u32) →
        c.scope.result = .words 1 (s.bytes width) →
        ∃ out : ReturnData width, ReturnOut c after code out := by
  intro s n hReady lowered ws srcEq bits64 hW32 oneWord
  have isW : isWord32 (.scalar s) = true := by rcases hW32 with h | h <;> simp [h, isWord32]
  have sBytes4 : s.bytes width = 4 := by rcases hW32 with h | h <;> simp [h, Scalar.bytes]
  have nLt : n < 2 ^ 32 := by
    have hRange := ws.inRange
    rcases hW32 with h | h <;> simpa [h, Scalar.size] using hRange
  rw [srcEq] at lowered
  simp only [emitReturn, oneWord, ws.tyEq, hReady.inv.scopeWidth, bits64, isW] at lowered
  have hF := freshSlot_bind_ok lowered
  obtain ⟨hCode, -⟩ := M.pure_ok.1 hF
  rw [← hCode]
  exact
    return_sext32 (op := op) (valNat := n) (bytes := Memory.natBytes n 4) bits64 hReady.inv
      hReady.below (by simpa [sBytes4] using oneWord)
      (by simp [ws.tyEq, ws.valEq, Ty.encode, ws.inRange, sBytes4])
      (by
        rw [ws.opWord, BitVec.toNat_ofNat, bits64]
        rcases hW32 with h | h
        · rw [h]
          simp only [Scalar.word, bits64, Nat.reducePow]
          split <;> omega
        · rw [h, Scalar.word_of_ne width (by decide)]
          omega)
      (by
        simp [ws.tyEq, resultWordsFor, bits64, hW32, Layout.bytesToNat_natBytes,
          show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt])

/-- Returning a single-word scalar operand on a 32-bit target produces `ReturnOut`. -/
private theorem emitReturn_word_w32 {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {op : Flat.Operand} :
    ∀ {s : Core.Scalar} {n : Nat},
      ReturnReady c →
        emitReturn c.scope c.src c.mid = .ok (code, after) →
        WordReturnScalar c op s n →
        c.src = .word op →
        width.bits = 32 →
        c.scope.result = .words 1 (s.bytes width) →
        ∃ out : ReturnData width, ReturnOut c after code out := by
  intro s n hReady lowered ws srcEq bits one
  rw [srcEq] at lowered
  have not64 : c.scope.width.bits ≠ 64 := by
    rw [hReady.inv.scopeWidth, bits]
    omega
  have wNot64 : width.bits ≠ 64 := by omega
  have hCode : Flat.Stmt.ret [op] = code :=
    (by
        simpa only [emitReturn, one, not64, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, M.pure_ok] using lowered :
        _ ∧ _).1
  have nLtW : n < 2 ^ width.bits := by
    refine Nat.lt_of_lt_of_le ws.inRange ?_
    have hSmall := ws.small
    have wb : width.bytes = 4 := by simp [Width.bytes, bits]
    rw [wb] at hSmall
    rw [bits]
    cases hS : s <;> simp [hS, Scalar.size, Scalar.bytes, bits] at hSmall ⊢ <;> omega
  have sw : s.word width n = n := by cases s <;> simp [Scalar.word, bits]
  refine
    ⟨⟨_, c.fst, 0⟩, Nat.zero_le _, rfl, by
      rw [← hCode]
      exact Ends.ret c.fst [op], ?_, hReady.inv⟩
  simp only [Returns, resultRepresents, one, ws.tyEq, ws.valEq, Ty.encode, ws.inRange, and_true,
    ↓reduceIte, List.map_cons, List.map_nil, ws.opWord, sw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt nLtW, resultWordsFor, wNot64, false_and,
    resultWords_scalar (width := width) ws.small ws.inRange, beq_self_eq_true]

/-- Returning a single-word scalar operand produces `ReturnOut`. -/
private theorem emitReturn_word {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {op : Flat.Operand} :
    ReturnReady c →
      emitReturn c.scope c.src c.mid = .ok (code, after) →
      c.src = .word op → ∃ out : ReturnData width, ReturnOut c after code out := by
  intro hReady lowered hSrc
  have clsW : ResultClass.ofTy width c.scope.resultTy = .ok c.scope.result := by
    simpa [hReady.inv.scopeWidth] using hReady.cls
  obtain ⟨noRef, shape⟩ := ofTy_ok clsW
  have holds := hReady.holds
  rw [hSrc] at holds
  obtain ⟨s, n, ws⟩ := wordReturn_scalar noRef holds
  obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width s
  have one : c.scope.result = .words 1 (s.bytes width) := by
    have hSmall := ws.small
    rcases shape with ⟨-, zero⟩ | ⟨h, -, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [ws.tyEq] at * <;>
      simp only [Ty.size, Ty.shape] at * <;>
      first
      | exact h
      | omega
  rcases width.valid with bits | bits
  · exact emitReturn_word_w32 hReady lowered ws hSrc bits one
  · by_cases w32 : s = .i32 ∨ s = .u32
    · exact emitReturn_word_sext32 hReady lowered ws hSrc bits w32 one
    · have isWF : isWord32 (.scalar s) = false := by
        cases s <;>
          first
          | rfl
          | exact absurd (.inl rfl) w32
          | exact absurd (.inr rfl) w32
      have i32 : s ≠ .i32 := fun h => w32 (.inl h)
      rw [hSrc] at lowered
      have hCode : Flat.Stmt.ret [op] = code :=
        (by
            simpa only [emitReturn, one, ws.tyEq, isWF, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, M.pure_ok] using lowered :
            _ ∧ _).1
      refine
        ⟨⟨_, c.fst, 0⟩, Nat.zero_le _, rfl, by
          rw [← hCode]
          exact Ends.ret c.fst [op], ?_, hReady.inv⟩
      have nLtW : n < 2 ^ width.bits := by
        rw [bits]
        exact Nat.lt_of_lt_of_le ws.inRange (Scalar.size_le_64 bits s)
      simp only [Returns, resultRepresents, one, ws.tyEq, ws.valEq, Ty.encode, ws.inRange, and_true,
        ↓reduceIte, List.map_cons, List.map_nil, ws.opWord, Scalar.word_of_ne width i32,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt nLtW, resultWordsFor, Ty.scalar.injEq, w32, and_false,
        resultWords_scalar (width := width) ws.small ws.inRange, beq_self_eq_true]

/-- Decoded memory-source facts for returning from `.mem t o`. This is proof-only evidence. -/
private structure MemReturnInfo {width : Width} (c : ReturnCtx width) (t o : Nat) : Prop where
  /-- source bytes encode `c.val` -/
  enc :
    Ty.encode width c.scope.resultTy c.val =
      some (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) (c.scope.resultTy.size width))
  /-- source range fits below `2 ^ bits` when non-empty -/
  fitsAddr :
    0 < c.scope.resultTy.size width →
      (c.fst.frame.slots t).toNat + o + c.scope.resultTy.size width ≤ 2 ^ width.bits
  /-- source bytes are readable -/
  readable :
    c.fst.mem.readable ((c.fst.frame.slots t).toNat + o) (c.scope.resultTy.size width) = true
  /-- address slot was allocated before `emitReturn` -/
  tBelow : t < c.mid.nextSlot

/-- Returning a memory source into the hidden result buffer produces `ReturnOut`. -/
private theorem emitReturn_mem_hidden {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {t o : Nat} :
    ReturnReady c →
      emitReturn c.scope c.src c.mid = .ok (code, after) →
      MemReturnInfo c t o →
      c.src = .mem t o →
      c.scope.result = .hidden (c.scope.resultTy.size width) →
      2 * width.bytes < c.scope.resultTy.size width →
      ∃ out : ReturnData width, ReturnOut c after code out := by
  intro hReady lowered info srcEq hidden hWide
  rw [srcEq] at lowered
  simp only [emitReturn, hidden, copy] at lowered
  obtain ⟨copyCode, a1, h1⟩ := simBind_ok lowered
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 h1.2
  have copied := h1.1
  rw [hReady.inv.scopeWidth] at copied
  have pos : 0 < c.scope.resultTy.size width := by omega
  have hb := hiddenBuf_view (ctx := ⟨c.run, c.scope, c.alloc, c.st, c.fst⟩) hReady.inv hidden
  have hiddenSlot : c.scope.hiddenSlot ∈ hiddenSlots c.scope := by simp [hiddenSlots, hidden]
  have hiddenWord := hReady.inv.hidden _ hiddenSlot
  have hiddenBelow := Nat.lt_of_lt_of_le (hReady.inv.allocated.hidden _ hiddenSlot) hReady.below
  have hHidFits : c.run.hidden + c.scope.resultTy.size width ≤ 2 ^ width.bits := hb.fits
  have hiddenAt : (c.fst.frame.slots c.scope.hiddenSlot).toNat = c.run.hidden := by
    rw [hiddenWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.run.hidden < 2 ^ width.bits)]
  have hApart := hReady.hiddenApart t o srcEq hidden pos
  have hCopy :=
    copyBytes_reaches (ctx := c.run.flat) (slots := ⟨t, o, c.scope.hiddenSlot, 0⟩) (copy :=
      ⟨(c.fst.frame.slots t).toNat + o, c.run.hidden, c.scope.resultTy.size width, c.fst.mem⟩)
      copied
      { bits := width.valid, srcBelow := info.tBelow, dstBelow := hiddenBelow,
        ok := ⟨info.fitsAddr pos, hb.fits, info.readable, hb.writable, hApart.imp_right Or.inl⟩,
        mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
  obtain ⟨fst2, charged, cOut⟩ := chargedStep_view (req := ⟨c.run.flat, copyCode, c.fst⟩) hCopy
  have le : c.mid.work + charged ≤ a1.work := cOut.workLe
  have fresh := cOut.postOk
  refine
    ⟨⟨_, fst2, charged⟩, by
      dsimp only
      rw [← hAfter]
      omega, fresh.cost, by
      rw [← hCode]
      exact Ends.seq_normal cOut.reach (Ends.ret _ _), ?_,
      (fresh.mono hReady.below).inv
        (hReady.inv.writeApart (by simpa [readBytes_length] using hb.apart) fun a lo hi =>
          .inr (hb.inside a lo (by simpa [readBytes_length] using hi)).2)⟩
  have written :=
    readBytes_writeBytes_self c.fst.mem c.run.hidden
      (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) (c.scope.resultTy.size width))
  rw [readBytes_length] at written
  simp only [Returns, resultRepresents, hidden, info.enc, fresh.mem, ByteCopy.after, List.map_cons,
    List.map_nil, Flat.Operand.eval, fresh.slots _ hiddenBelow, hiddenWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : c.run.hidden < 2 ^ width.bits), readBytes_length, written,
    beq_self_eq_true, Bool.and_self]

/-- Bounding `bytesToNat (readBytes ... len)` below `2 ^ width.bits` when `len ≤ width.bytes`. -/
private theorem bytesToNat_readBytes_lt_width {width : Width} (mem : Memory) (addr len : Nat)
    (le : len ≤ width.bytes) : Layout.bytesToNat (mem.readBytes addr len) < 2 ^ width.bits := by
  have wbBits : 8 * width.bytes = width.bits := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have hlt := bytesToNat_lt (mem.readBytes addr len)
  rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
  refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
  rw [← wbBits]
  omega

/-- Running the first `bytesToWord` load for a memory return as a `FreshPhase`. -/
private theorem emitReturn_mem_first_phase {width : Width} {c : ReturnCtx width} {t o : Nat} :
    ∀ {first : Flat.Stmt} {afterLoad : Alloc},
      ReturnReady c →
        MemReturnInfo c t o →
        0 < c.scope.resultTy.size width →
        bytesToWord c.scope.width.bytes (min (c.scope.resultTy.size width) c.scope.width.bytes) t o
            c.mid.nextSlot { c.mid with nextSlot := c.mid.nextSlot + 1 } =
          .ok (first, afterLoad) →
        FreshPhase c.run.flat c.mid afterLoad first c.fst fun fst2 =>
          afterLoad.nextSlot = c.mid.nextSlot + 2 ∧
            fst2.frame.slots c.mid.nextSlot =
              BitVec.ofNat width.bits
                (Layout.bytesToNat
                  (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o)
                    (min (c.scope.resultTy.size width) width.bytes))) := by
  intro first afterLoad hReady info pos firstOk
  have fits := info.fitsAddr pos
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have firstOk' :
    bytesToWord (width.bits / 8) (min (c.scope.resultTy.size width) width.bytes) t o c.mid.nextSlot
        { c.mid with nextSlot := c.mid.nextSlot + 1 } =
      .ok (first, afterLoad) := by
    simpa [hReady.inv.scopeWidth, wb] using firstOk
  exact
    FreshPhase.of_bytesToWord firstOk'
      { bits := width.valid, srcBelow := Nat.lt_trans info.tBelow (Nat.lt_succ_self _),
        dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt info.tBelow,
        small := Nat.min_le_right _ _, fits := by omega,
        readable :=
          readable_within info.readable (start := 0) (len :=
            min (c.scope.resultTy.size width) width.bytes) (by omega) }

/-- A one-word memory return needing no 32-to-64 sign extension produces `ReturnOut`. -/
private theorem emitReturn_mem_one_plain {width : Width} {c : ReturnCtx width} {after : Alloc}
    {first : Flat.Stmt} {t o : Nat} :
    ∀ {fst2 : Flat.State width.bits},
      ReturnReady c →
        MemReturnInfo c t o →
        c.scope.result = .words 1 (c.scope.resultTy.size width) →
        ¬(width.bits = 64 ∧ (c.scope.resultTy = .scalar .i32 ∨ c.scope.resultTy = .scalar .u32)) →
        FreshPhaseRun c.run.flat c.mid after first
          (fun fst' =>
            after.nextSlot = c.mid.nextSlot + 2 ∧
              fst'.frame.slots c.mid.nextSlot =
                BitVec.ofNat width.bits
                  (Layout.bytesToNat
                    (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o)
                      (min (c.scope.resultTy.size width) width.bytes))))
          c.fst fst2 →
        ∃ out : ReturnData width,
          ReturnOut c after (first.seq (.ret [.slot c.mid.nextSlot])) out := by
  intro fst2 hReady info words hNo step
  have ltW :=
    bytesToNat_readBytes_lt_width (width := width) c.fst.mem ((c.fst.frame.slots t).toNat + o)
      (min (c.scope.resultTy.size width) width.bytes) (Nat.min_le_right _ _)
  exact
    ⟨⟨_, fst2, 0⟩, Nat.zero_le _, step.fresh.cost, Ends.seq_normal step.reaches (Ends.ret fst2 _),
      by
      simp only [Returns, resultRepresents, words, info.enc, resultWordsFor, true_and, hNo,
        ↓reduceIte, (resultWords_read width c.fst.mem _ _).1, List.map_cons, List.map_nil,
        Flat.Operand.eval, step.post.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltW, beq_self_eq_true],
      (step.fresh.mono hReady.below).inv hReady.inv⟩

/-- Returning a one-word memory source produces `ReturnOut`. -/
private theorem emitReturn_mem_one {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {t o : Nat} :
    ReturnReady c →
      emitReturn c.scope c.src c.mid = .ok (code, after) →
      MemReturnInfo c t o →
      c.src = .mem t o →
      c.scope.result = .words 1 (c.scope.resultTy.size width) →
      0 < c.scope.resultTy.size width → ∃ out : ReturnData width, ReturnOut c after code out := by
  intro hReady lowered info srcEq words pos
  rw [srcEq] at lowered
  simp only [emitReturn, words] at lowered
  obtain ⟨first, a2, h2⟩ := simBind_ok (freshSlot_bind_ok lowered)
  obtain ⟨fst2, step1⟩ := emitReturn_mem_first_phase hReady info pos h2.1
  have rest := h2.2
  rcases width.valid with bits | bits
  · have not64 : c.scope.width.bits ≠ 64 := by
      rw [hReady.inv.scopeWidth, bits]
      omega
    obtain ⟨hCode, hAft⟩ : first.seq (.ret [.slot c.mid.nextSlot]) = code ∧ a2 = after := by
      simpa only [not64, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        M.pure_ok] using rest
    rw [← hCode, ← hAft]
    exact emitReturn_mem_one_plain hReady info words (by simp [bits]) step1
  · by_cases w32 : c.scope.resultTy = .scalar .i32 ∨ c.scope.resultTy = .scalar .u32
    · have isW : isWord32 c.scope.resultTy = true := by rcases w32 with h | h <;> simp [h, isWord32]
      have hRest :
        first.seq
              ((sext32 c.mid.nextSlot (.slot c.mid.nextSlot)).seq (.ret [.slot c.mid.nextSlot])) =
            code ∧
          a2 = after := by
        simpa only [↓reduceIte, hReady.inv.scopeWidth, bits, isW, decide_true, Bool.and_self,
          M.pure_ok] using rest
      have sz4 : c.scope.resultTy.size width = 4 := by
        rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
      have wb8 : width.bytes = 8 := by simp [Width.bytes, bits]
      have lt32 :
        Layout.bytesToNat (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) 4) < 2 ^ 32 := by
        simpa [readBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using
          bytesToNat_lt (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) 4)
      have r1Word := step1.post.2
      rw [sz4, wb8, show min 4 8 = 4 from rfl] at r1Word
      obtain ⟨retData, hOut⟩ :=
        return_sext32 (c := { c with fst := fst2 }) (after := after) (op := .slot c.mid.nextSlot)
          (valNat := Layout.bytesToNat (c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) 4))
          (bytes := c.fst.mem.readBytes ((c.fst.frame.slots t).toNat + o) 4) bits
          ((step1.fresh.mono hReady.below).inv hReady.inv) hReady.below (by simpa [sz4] using words)
          (by simpa [sz4] using info.enc)
          (by simp [Flat.Operand.eval, r1Word, bits, Nat.mod_eq_of_lt lt32])
          (by simp [resultWordsFor, bits, w32])
      exact
        ⟨retData, hOut.workLe, hOut.costEq.trans step1.fresh.cost, by
          rw [← hRest.1]
          exact Ends.seq_normal step1.reaches hOut.ends, hOut.returns, hOut.inv⟩
    · have isWF : isWord32 c.scope.resultTy = false := by
        cases hty : c.scope.resultTy with
        | scalar s =>
          cases s <;>
            first
            | rfl
            | exact (w32 (.inl hty)).elim
            | exact (w32 (.inr hty)).elim
        | _ => rfl
      obtain ⟨hCode, hAft⟩ : first.seq (.ret [.slot c.mid.nextSlot]) = code ∧ a2 = after := by
        simpa only [↓reduceIte, isWF, Bool.and_false, Bool.false_eq_true, M.pure_ok] using rest
      rw [← hCode, ← hAft]
      exact emitReturn_mem_one_plain hReady info words (fun h => w32 h.2) step1

/-- Returning a two-word memory source composes two `FreshPhase.of_bytesToWord` loads into
`ReturnOut`. -/
private theorem emitReturn_mem_two {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} {t o : Nat} :
    ReturnReady c →
      emitReturn c.scope c.src c.mid = .ok (code, after) →
      MemReturnInfo c t o →
      c.src = .mem t o →
      c.scope.result = .words 2 (c.scope.resultTy.size width) →
      width.bytes < c.scope.resultTy.size width →
      c.scope.resultTy.size width ≤ 2 * width.bytes →
      ∃ out : ReturnData width, ReturnOut c after code out := by
  intro hReady lowered info srcEq words hGt hLe
  rw [srcEq] at lowered
  simp only [emitReturn, words] at lowered
  obtain ⟨first, afterFirst, h2⟩ := simBind_ok (freshSlot_bind_ok lowered)
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at h2
  obtain ⟨second, afterSecond, h4⟩ := simBind_ok (freshSlot_bind_ok h2.2)
  obtain ⟨hCode, hAft⟩ := M.pure_ok.1 h4.2
  have fits := info.fitsAddr (by omega)
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have wbPos : 0 < width.bytes := _root_.Millipede.Core.Width.bytes_pos width
  obtain ⟨fst2, step1⟩ := emitReturn_mem_first_phase hReady info (by omega) h2.1
  have hSlotLt : c.mid.nextSlot < afterFirst.nextSlot := by
    have := step1.post.1
    omega
  have tSame : fst2.frame.slots t = c.fst.frame.slots t := step1.fresh.slots t info.tBelow
  have secondOk' :
    bytesToWord (width.bits / 8) (c.scope.resultTy.size width - width.bytes) t (o + width.bytes)
        afterFirst.nextSlot { afterFirst with nextSlot := afterFirst.nextSlot + 1 } =
      .ok (second, afterSecond) := by
    simpa [hReady.inv.scopeWidth, wb] using h4.1
  obtain ⟨fst3, step2⟩ :=
    FreshPhase.of_bytesToWord (ctx := c.run.flat) (stF := fst2) secondOk'
      { bits := width.valid,
        srcBelow := Nat.lt_trans (Nat.lt_trans info.tBelow hSlotLt) (Nat.lt_succ_self _),
        dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt (Nat.lt_trans info.tBelow hSlotLt),
        small := by omega,
        fits := by
          rw [tSame]
          omega,
        readable := by
          rw [tSame, step1.fresh.mem, ← Nat.add_assoc]
          exact readable_within info.readable (by omega) }
  have lt1 :=
    bytesToNat_readBytes_lt_width (width := width) c.fst.mem ((c.fst.frame.slots t).toNat + o)
      width.bytes (Nat.le_refl _)
  have lt2 :=
    bytesToNat_readBytes_lt_width (width := width) c.fst.mem
      ((c.fst.frame.slots t).toNat + (o + width.bytes)) (c.scope.resultTy.size width - width.bytes)
      (by omega)
  rw [← hCode, ← hAft]
  exact
    ⟨⟨_, fst3, 0⟩, Nat.zero_le _, step2.fresh.cost.trans step1.fresh.cost,
      Ends.seqs_cons step1.reaches (Ends.seqs_cons step2.reaches (Ends.ret fst3 _)), by
      simp only [Returns, resultRepresents, words, info.enc, step1.fresh.mem, resultWordsFor,
        show (2 : Nat) ≠ 1 by omega, false_and, and_false, ↓reduceIte,
        (resultWords_read width c.fst.mem _ _).2,
        show min (c.scope.resultTy.size width) width.bytes = width.bytes by omega, List.map_cons,
        List.map_nil,
        show
            min (c.scope.resultTy.size width - width.bytes) width.bytes =
              c.scope.resultTy.size width - width.bytes
            by omega,
        Flat.Operand.eval, step2.fresh.slots c.mid.nextSlot hSlotLt, step1.post.2, step2.post.2,
        tSame, Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2,
        beq_self_eq_true],
      ((step1.fresh.trans (step2.fresh.mono (Nat.le_of_lt hSlotLt))).mono hReady.below).inv
        hReady.inv⟩

/-- `emitReturn` returns words that represent the value, and keeps `Inv` but for the cost of its
word loops. A value of no bytes returns no word; a scalar in an operand is its own word; the
bytes of a value of one or two words are read into words by `bytesToWord`; and a wider value is
copied into the hidden buffer, whose address is returned. -/
public theorem emitReturn_ends {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} (ready : ReturnReady c)
    (lowered : emitReturn c.scope c.src c.mid = .ok (code, after)) :
    ∃ out : ReturnData width, ReturnOut c after code out := by
  have clsW : ResultClass.ofTy width c.scope.resultTy = .ok c.scope.result := by
    simpa [ready.inv.scopeWidth] using ready.cls
  obtain ⟨noRef, shape⟩ := ofTy_ok clsW
  cases hSrc : c.src with
  | pair n =>
    have holds := ready.holds
    rw [hSrc] at holds lowered
    cases hty : c.scope.resultTy <;> simp [SrcAt, Holds, Ty.holdsRef, hty] at holds noRef
    rcases shape with ⟨h, zero⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width ‹_›
      simp [hty, Ty.size, Ty.shape] at zero
      omega
    all_goals simp [h, emitReturn] at lowered
  | wide lo hi => exact emitReturn_wide ready lowered hSrc
  | none =>
    have holds := ready.holds
    rw [hSrc] at holds lowered
    obtain ⟨unitTy, valUnit⟩ := holds
    have hNone : c.scope.result = .none := by
      rcases shape with ⟨h, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos⟩ <;>
        simp only [unitTy, Ty.size, Ty.shape] at * <;>
        first
        | exact h
        | omega
    obtain ⟨rfl, -⟩ := by simpa only [emitReturn, hNone, M.pure_ok, Prod.mk.injEq] using lowered
    exact
      ⟨⟨[], c.fst, 0⟩, Nat.zero_le _, rfl, Ends.ret c.fst [], by
        simp [Returns, resultRepresents, hNone, unitTy, valUnit, Ty.encode], ready.inv⟩
  | word op => exact emitReturn_word ready lowered hSrc
  | mem t o =>
    have holds := ready.holds
    rw [hSrc] at holds
    obtain ⟨bytes, mv⟩ :=
      srcAt_mem_view (env := ⟨homeIn c.run c.scope, c.fst, c.scope.resultTy, c.val⟩) (slot := t)
        (off := o) holds
    have enc := mv.encoded
    have fitsAddr := mv.fits
    have readable := mv.readable
    have len := Ty.encodeIn_length width _ _ c.val bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← mv.readMem, len] at enc
    rw [len] at fitsAddr readable
    have info : MemReturnInfo c t o :=
      ⟨enc, fitsAddr, readable, ready.srcBelow t (by simp [hSrc, srcSlots])⟩
    rcases shape with ⟨hNone, zero⟩ | ⟨hW1, pos, _⟩ | ⟨hW2, gt, le⟩ | ⟨hHid, gt⟩
    · rw [hSrc] at lowered
      simp only [emitReturn, hNone, M.pure_ok] at lowered
      rw [← lowered.1]
      exact
        ⟨⟨[], c.fst, 0⟩, Nat.zero_le _, rfl, Ends.ret c.fst [], by
          simp [Returns, resultRepresents, hNone, enc, zero, Memory.readBytes], ready.inv⟩
    · exact emitReturn_mem_one ready lowered info hSrc hW1 pos
    · exact emitReturn_mem_two ready lowered info hSrc hW2 gt le
    · exact emitReturn_mem_hidden ready lowered info hSrc hHid gt

/-- Context for turning a found atom into `ReturnReady`. This is data. -/
public structure AtomReturnCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator at term start -/
  alloc : Alloc
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- code computing the atom's source -/
  code : Flat.Stmt
  /-- Core state -/
  st : State
  /-- Flat state before `atomSrc` -/
  fstBefore : Flat.State width.bits
  /-- Flat state after `atomSrc` -/
  fstAfter : Flat.State width.bits
  /-- source produced by `atomSrc` -/
  src : Src
  /-- Core value of the atom -/
  val : Val

/-- Proof obligations for `AtomFound.returnReady`. This is proof-only evidence. -/
public structure AtomReturnIn {width : Width} (a : AtomReturnCtx width) : Prop where
  /-- atom source witness -/
  found :
    AtomFound a.run a.scope a.alloc a.mid a.code a.fstBefore a.fstAfter a.scope.resultTy a.val a.src
  /-- state invariant before `atomSrc` -/
  inv : Inv a.run a.scope a.alloc a.st a.fstBefore
  /-- scope result class matches its result type -/
  cls : ResultClass.ofTy a.scope.width a.scope.resultTy = .ok a.scope.result
  /-- `mid` is at or after `alloc` -/
  below : a.alloc.nextSlot ≤ a.mid.nextSlot

/-- A found atom is ready to be returned because its bytes in memory belong to a cell that shares
no byte with the hidden result buffer. -/
public theorem AtomFound.returnReady {width : Width} {a : AtomReturnCtx width}
    (inp : AtomReturnIn a) :
    ReturnReady ⟨a.run, a.scope, a.alloc, a.mid, a.st, a.fstAfter, a.src, a.val⟩
    where
  inv := inp.found.fresh.inv inp.inv
  holds := inp.found.holds
  srcBelow := inp.found.below
  hiddenApart t o hs hr pos := by
    dsimp only at hs hr pos ⊢
    obtain ⟨idx, cell, hCell⟩ := inp.found.memCell t o hs
    obtain ⟨base, hProps⟩ := hCell
    have hb :=
      hiddenBuf_view (ctx := ⟨a.run, a.scope, a.alloc, a.st, a.fstAfter⟩)
        (inp.found.fresh.inv inp.inv) hr
    have disjoint :=
      hb.apart cell (List.mem_of_getElem? hProps.1)
        ⟨base, a.scope.resultTy.size width, cell.writable⟩
        (by simp [Cell.span, hProps.2.2.1, hProps.2.1])
    rw [← hProps.2.2.2 pos] at disjoint
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
    omega
  cls := inp.cls
  below := inp.below

/-- Relates a temporary destination allocated by `tempFor` to its corresponding source descriptor,
whether none, a single slot, a slot pair, or a data-block address slot. -/
@[expose]
public def TempSrc (width : Width) (ty : Ty) (dest : Dest) (src : Src) : Prop :=
  dest = .none ∧ src = .none ∨
    (∃ n, dest = .slot n ∧ src = .word (.slot n)) ∨
    (∃ n, dest = .pair n ∧ src = .pair n) ∨
    (∃ n,
      Lower.Ty.isWide width ty = true ∧ dest = .pair n ∧ src = .wide (.slot n) (.slot (n + 1))) ∨
    ∃ t, dest = .mem t 0 ∧ src = .mem t 0

/-- Outputs of a `tempFor` lowering step. This is data. -/
public structure TempForOut where
  /-- setup statement for the temporary home -/
  code : Flat.Stmt
  /-- destination descriptor for the temporary -/
  dest : Dest
  /-- source descriptor for reading the temporary back -/
  src : Src
  /-- allocator state after `tempFor` -/
  after : Alloc

/-- Scalar case of `tempFor_shape`. -/
private theorem tempFor_shape_scalar {width : Width} {s : Scalar} {a : Alloc} (out : TempForOut)
    (h : tempFor width (.scalar s) a = .ok ((out.code, out.dest, out.src), out.after)) :
    ∃ home,
      HomeShape width (.scalar s) a home out.code out.dest out.after ∧
        TempSrc width (.scalar s) out.dest out.src := by
  simp only [tempFor] at h
  by_cases hw : width.bytes < s.bytes width
  · simp only [hw, ↓reduceIte] at h
    have hF := freshSlot_bind_ok (freshSlot_bind_ok h)
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 hF
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc, Lower.Ty.isWide, hw]⟩
    simpa [Nat.add_assoc] using
      HomeShape.wide (width := width) (ty := .scalar s) (alloc := a) (by simp [Lower.Ty.isWide, hw])
  · simp only [hw, ↓reduceIte] at h
    have hF := freshSlot_bind_ok h
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 hF
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact
      ⟨.slot a.nextSlot,
        .slot (by simpa [Ty.isWord] using Nat.not_lt.1 hw) (by simp [Lower.Ty.isWide, hw]), by
        simp [TempSrc]⟩

/-- `tempFor` gives a home as a `let`'s variable gets one, with the source of its value. -/
public theorem tempFor_shape {width : Width} {ty : Ty} {a : Alloc} (out : TempForOut)
    (h : tempFor width ty a = .ok ((out.code, out.dest, out.src), out.after)) :
    ∃ home,
      HomeShape width ty a home out.code out.dest out.after ∧
        TempSrc width ty out.dest out.src := by
  cases ty with
  | unit =>
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.none, .none rfl, by simp [TempSrc]⟩
  | scalar _ => exact tempFor_shape_scalar out h
  | ref _ _ =>
    simp only [tempFor] at h
    have hF := freshSlot_bind_ok h
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 hF
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.slot a.nextSlot, .slot rfl rfl, by simp [TempSrc]⟩
  | slice _ _ =>
    simp only [tempFor] at h
    have hF := freshSlot_bind_ok (freshSlot_bind_ok h)
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 hF
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc]⟩
    simpa [Nat.add_assoc] using HomeShape.pair (width := width) _ _ rfl
  | arr _ _
  | struct _ _
  | enum _ _
  | slots _ _ =>
    simp only [tempFor] at h
    obtain ⟨off, a1, h1⟩ := simBind_ok h
    have hF := freshSlot_bind_ok h1.2
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 hF
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.frame off, .frame off a1 (by simp) (by simp) h1.1, by simp [TempSrc]⟩

/-- A destination stays one in a state whose slots that hold its address are the same. -/
-- readability-allow: binders (public LowerSimFn API called by LowerCt)
public theorem DestOk.reframe {width : Width} {run : Run width} {scope : Scope} {a : Alloc}
    {fst fst' : Flat.State width.bits} {ty : Ty} {dest : Dest} (h : DestOk run scope a fst ty dest)
    (kept : ∀ n ∈ destReads dest, fst'.frame.slots n = fst.frame.slots n) :
    DestOk run scope a fst' ty dest :=
  ⟨h.below, h.fits, by
    rw [destCell_congr kept]
    exact h.fresh, fun a o hd pos => by
    subst hd
    rw [kept a (by simp [destReads])]
    exact h.noWrap a o rfl pos⟩

/-! ## What a call leaves -/

/-- A data block in the free stack, which no region of the caller's memory covers, enters. -/
private theorem enterFrame_ok {mem : Memory} {addr bytes : Nat}
    (free : ∀ a, addr ≤ a → a < addr + bytes → (mem.regions.any fun r => r.contains a) = false) :
    enterFrame mem addr bytes =
      some { mem with regions := frameRegion addr bytes :: mem.regions } := by
  rw [enterFrame, ite_eq_left_iff.2 (fun h => absurd ?_ h)]
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  intro r hr
  refine Decidable.byContradiction fun h => ?_
  have hFree := free (max r.base addr) (by omega) (by omega)
  simp only [List.any_eq_false, Region.contains, Bool.and_eq_true, decide_eq_true_eq] at hFree
  exact hFree r hr ⟨by omega, by omega⟩

/-- Only the first result word of a call, the hidden pointer when there is one, counts for
whether its results represent a value. -/
private theorem resultRepresents_words {width : Width} {cls : ResultClass} {ty : Ty} {val : Val} :
    ∀ {hiddenWord : Nat} {words results : List Nat} {mem : Memory},
      (∀ b, cls = .hidden b → words.head? = some hiddenWord) →
        resultRepresents width cls ty val words results mem =
          resultRepresents width cls ty val [hiddenWord] results mem := by
  intro hiddenWord words results mem head
  cases hCls : cls with
  | hidden
    b =>
    obtain ⟨tail, hWords⟩ : ∃ tail, words = hiddenWord :: tail := by
      cases hw : words with
      | nil =>
        have hH := head b hCls
        rw [hw] at hH
        cases hH
      | cons hd tail =>
        have hH := head b hCls
        rw [hw] at hH
        exact ⟨tail, congrArg (· :: tail) (Option.some.inj hH)⟩
    rw [hWords]
    simp only [resultRepresents]
    cases Ty.encode width ty val <;> rfl
  | _ => rfl

/-- One exclusive `.ref` or `.slice` head step of `finals_represent`. -/
private theorem finals_represent_exclusive {width : Width} {mem : Memory}
    {homeOf : Path → Option PathHome} {fst : Flat.State width.bits} :
    ∀ {span : Span} {origVal val : Val} {cell : Cell},
      TargetOk width mem cell span origVal →
        Holds width homeOf fst cell val →
        ∃ bytes,
          Ty.encode width cell.ty val = some bytes ∧
            fst.mem.readBytes span.addr bytes.length = bytes := by
  intro span origVal val cell headOk hold
  unfold Holds at hold
  rw [headOk.place] at hold
  obtain ⟨bytes, enc, read⟩ := hold
  rw [Ty.encodeIn_eq width homeOf _ headOk.noRef] at enc
  exact ⟨bytes, enc, read⟩

/-- Reference-case step of `finals_represent`. -/
private theorem finals_represent_ref_step {width : Width} {mem : Memory}
    {homeOf : Path → Option PathHome} {fst : Flat.State width.bits} {st : State} :
    ∀ {ex : Bool} {target : Ty} {tys : List Ty} {v w : Val} {s : Span} {spans : List Span}
      {next : Nat} {finals : List Val},
      TargetOk width mem ⟨target, .mem s.addr, s.exclusive⟩ s v →
        st.cellAt (next + 0) = some w →
        Holds width homeOf fst ⟨target, .mem s.addr, s.exclusive⟩ w →
        finalValues st (.ref ex target :: tys) next = some finals →
        (∀ finals',
          finalValues st tys (next + 1) = some finals' →
            finalsRepresent width fst.mem tys spans finals' = true) →
        finalsRepresent width fst.mem (.ref ex target :: tys) (s :: spans) finals = true := by
  intro ex target tys v w s spans next finals targetOk hw hold values hRest
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
  cases ex with
  | false => simpa [finalsRepresent] using hRest finals values
  | true =>
    rw [Nat.add_zero] at hw
    simp only [↓reduceIte, hw] at values
    cases hr : finalValues st tys (next + 1) <;>
      simp only [hr, reduceCtorEq, Option.some.injEq] at values
    rename_i finals'
    subst values
    obtain ⟨bytes, enc, read⟩ := finals_represent_exclusive targetOk hold
    simp [finalsRepresent, enc, read, hRest finals' hr]

/-- Slice-parameter head step for `finals_represent`. -/
private theorem finals_represent_slice_step {width : Width} {mem : Memory}
    {homeOf : Path → Option PathHome} {fst : Flat.State width.bits} {st : State} :
    ∀ {ex : Bool} {elem : Ty} {tys : List Ty} {s : Span} {spans extra : List Span}
      {elems : List Val} {w : Val} {finals : List Val} {next : Nat},
      TargetOk width mem ⟨.arr elem elems.length, .mem s.addr, s.exclusive⟩ s (.agg elems) →
        st.cellAt (next + 0) = some w →
        Holds width homeOf fst ⟨.arr elem elems.length, .mem s.addr, s.exclusive⟩ w →
        finalValues st (.slice ex elem :: tys) next = some finals →
        (∀ finals',
          finalValues st tys (next + 1) = some finals' →
            finalsRepresent width fst.mem tys (spans ++ extra) finals' = true) →
        finalsRepresent width fst.mem (.slice ex elem :: tys) ((s :: spans) ++ extra) finals =
          true := by
  intro ex elem tys s spans extra elems w finals next targetOk hw hold values hRest
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
  cases ex with
  | false => simpa [finalsRepresent] using hRest finals values
  | true =>
    rw [Nat.add_zero] at hw
    simp only [↓reduceIte, hw] at values
    cases hr : finalValues st tys (next + 1) <;>
      simp only [hr, reduceCtorEq, Option.some.injEq] at values
    rename_i finals'
    subst values
    obtain ⟨bytes, enc, read⟩ := finals_represent_exclusive targetOk hold
    dsimp only at enc read
    cases hVal : w <;> rw [hVal] at enc <;> simp only [Ty.encode, reduceCtorEq] at enc
    obtain ⟨len, hMap⟩ : _ ∧ _ := by simpa using enc
    obtain ⟨a, ha, rfl⟩ := hMap
    simp only [List.cons_append, finalsRepresent, Ty.encode, len, ha, Option.map_some, ↓reduceIte,
      read, beq_self_eq_true, hRest finals' hr, Bool.and_self]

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
  | [], [], _, _, _, _, finals, _, _, _, values, _ => by
    simp only [finalValues, Option.some.injEq] at values
    subst values
    simp only [finalsRepresent, List.isEmpty_nil]
  | .ref ex target :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values,
    extra => by
    obtain ⟨later, laterOk, rfl⟩ := by simpa only [entryCells, Option.map_eq_some_iff] using entry
    cases spans with
    | nil => simp [targetCells, TargetsOk] at targets
    | cons s spans =>
      simp only [targetCells, TargetsOk] at targets held
      obtain ⟨w, hw, hold⟩ := held 0 _ rfl
      exact
        finals_represent_ref_step targets.1 hw hold values fun finals' hr =>
          finals_represent (next := next + 1) laterOk targets.2
            (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) hr extra
  | .slice ex elem :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values,
    extra => by
    cases v <;> simp only [entryCells, Option.map_eq_some_iff, reduceCtorEq] at entry
    rename_i elems
    obtain ⟨later, laterOk, rfl⟩ := entry
    cases spans with
    | nil => simp [targetCells, TargetsOk] at targets
    | cons s spans =>
      simp only [targetCells, TargetsOk] at targets held
      obtain ⟨w, hw, hold⟩ := held 0 _ rfl
      exact
        finals_represent_slice_step targets.1 hw hold values fun finals' hr =>
          finals_represent (next := next + 1) laterOk targets.2
            (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) hr extra
  | .unit :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values, extra |
    .scalar _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values,
    extra | .arr _ _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held,
    values, extra | .struct _ _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets,
    held, values, extra | .enum _ _ :: tys, v :: vals, spans, next, next', en, finals, entry,
    targets, held, values, extra | .slots _ _ :: tys, v :: vals, spans, next, next', en, finals,
    entry, targets, held, values, extra => by
    obtain ⟨later, laterOk, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [entryCells] using entry)
    simp only [finalValues, Ty.isByRef, targetCells] at values targets held
    simpa [finalsRepresent] using finals_represent laterOk targets held values extra
  | [], _ :: _, _, _, _, _, _, entry, _, _, _, _ | _ :: _, [], _, _, _, _, _, entry, _, _, _, _ =>
    by simp [entryCells] at entry

/-- Context for reading a value stored in a temporary through its `TempSrc`. This is data. -/
public structure TempSrcCtx (width : Width) where
  /-- enclosing function run -/
  run : Run width
  /-- current lowering scope -/
  scope : Scope
  /-- allocator state -/
  alloc : Alloc
  /-- Core state -/
  st : State
  /-- Flat state -/
  fst : Flat.State width.bits
  /-- value type -/
  ty : Ty
  /-- temporary destination -/
  dest : Dest
  /-- temporary source -/
  src : Src
  /-- stored Core value -/
  val : Val

/-- Proof obligations for `StoreReady.tempSrc`. This is proof-only evidence. -/
public structure TempSrcOk {width : Width} (c : TempSrcCtx width) : Prop where
  /-- destination is store-ready -/
  ready : StoreReady c.run c.scope c.alloc c.st c.fst c.ty c.dest
  /-- source corresponds to destination via `TempSrc` -/
  srcIs : TempSrc width c.ty c.dest c.src
  /-- `.none` destination implies `Unit` type and value -/
  unit : c.dest = .none → c.ty = .unit ∧ c.val = .unit
  /-- destination cell holds `c.val` -/
  holds :
    ∀ cell,
      destCell c.fst c.ty c.dest = some cell → Holds width (homeIn c.run c.scope) c.fst cell c.val

/-- Slots read by a temporary's source belong to its destination's slots. -/
private theorem tempSrc_slots {width : Width} {ty : Ty} {dest : Dest} {src : Src}
    (srcIs : TempSrc width ty dest src) : ∀ n ∈ srcSlots src, n ∈ destSlots dest := by
  intro n h
  rcases srcIs with ⟨hD, hS⟩ | ⟨_, hD, hS⟩ | ⟨_, hD, hS⟩ | ⟨_, _, hD, hS⟩ | ⟨_, hD, hS⟩
  all_goals
    rw [hS] at h
    rw [hD]
    simp only [srcSlots, destSlots, operandSlots, List.mem_append, List.not_mem_nil, List.mem_cons,
      or_false] at h ⊢
    try exact h

/-- A value held at a temporary, fresh storage, is held by the temporary's source, whose slots
are the temporary's. -/
public theorem StoreReady.tempSrc {width : Width} {c : TempSrcCtx width} (ok : TempSrcOk c) :
    SrcAt (homeIn c.run c.scope) c.fst c.ty c.val c.src ∧
      ∀ n ∈ srcSlots c.src, n ∈ destSlots c.dest := by
  refine ⟨?_, tempSrc_slots ok.srcIs⟩
  rcases ok.srcIs with ⟨hD, hS⟩ | ⟨n, hD, hS⟩ | ⟨n, hD, hS⟩ | ⟨n, hw, hD, hS⟩ | ⟨t, hD, hS⟩
  · rw [hS]
    exact ok.unit hD
  · rw [hS]
    have hCell := ok.holds ⟨c.ty, .slot n, true⟩ (by simp [hD, destCell])
    simpa [Holds, SrcAt] using hCell
  · rw [hS]
    exact ok.holds ⟨c.ty, .pair n, true⟩ (by simp [hD, destCell])
  · rw [hS]
    cases hty : c.ty with
    | scalar s =>
      rw [hty] at hw
      have hw' : width.bytes < s.bytes width := by simpa [Lower.Ty.isWide] using hw
      have hCell := ok.holds ⟨c.ty, .pair n, true⟩ (by simp [hD, destCell])
      rw [hty] at hCell
      cases hval : c.val <;> rw [hval] at hCell <;>
        simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCell
      rename_i s' nVal
      have hEqS : s' = s := by grind
      have hLt : nVal < s.size width := by grind
      rw [hEqS] at hCell ⊢
      exact
        ⟨s, nVal, rfl, rfl, hw', by simp [Ty.admits, hLt], by
          simp only [Flat.Operand.eval]
          grind, by
          simp only [Flat.Operand.eval]
          grind⟩
    | _ =>
      rw [hty] at hw
      simp [Lower.Ty.isWide] at hw
  · rw [hS]
    have hReady := ok.ready
    rw [hD] at hReady
    have hCell :=
      ok.holds ⟨c.ty, .mem (effectiveAddr (c.fst.frame.slots t) 0), true⟩ (by simp [hD, destCell])
    obtain ⟨bytes, enc, read⟩ := hCell
    have len := Ty.encodeIn_length width _ _ c.val bytes enc
    dsimp only at len
    refine
      ⟨bytes, enc, fun pos => by
        have hRoom := (DestOk.room hReady (by omega)).1
        omega, ?_, by simpa [effectiveAddr] using read⟩
    rcases Nat.eq_zero_or_pos (c.ty.size width) with zero | pos
    · simp [len, zero, Memory.readable]
    · rw [len]
      exact Memory.readable_of_writable (DestOk.room hReady pos).2

/-- A body's value held at its result's temporary, fresh storage of the data block, is ready to
be returned from its source: the temporary's bytes, in the free stack, share none with the hidden
result buffer, which lies outside it. -/
private theorem tempReady {width : Width} {c : ReturnCtx width} {dest : Dest}
    (ok : TempSrcOk ⟨c.run, c.scope, c.alloc, c.st, c.fst, c.scope.resultTy, dest, c.src, c.val⟩)
    (cls : ResultClass.ofTy c.scope.width c.scope.resultTy = .ok c.scope.result)
    (below : c.alloc.nextSlot ≤ c.mid.nextSlot) : ReturnReady c := by
  obtain ⟨srcAt, slots⟩ := StoreReady.tempSrc ok
  dsimp only at srcAt slots
  refine
    ⟨ok.ready.inv, srcAt, fun n h => Nat.lt_of_lt_of_le (ok.ready.dest.below n (slots n h)).1 below,
      fun t o hs hr pos => ?_, cls, below⟩
  have hSrcIs := ok.srcIs
  dsimp only at hSrcIs
  obtain ⟨hDest, rfl⟩ : dest = .mem t 0 ∧ o = 0 := by
    rcases hSrcIs with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, h⟩ | ⟨_, _, -, h⟩ | ⟨t', d, h⟩ <;>
      rw [h] at hs <;>
      cases hs
    exact ⟨d, rfl⟩
  have hReady := ok.ready
  dsimp only at hReady
  rw [hDest] at hReady
  have noWrap := hReady.dest.noWrap _ _ rfl pos
  obtain ⟨lo, hi, -⟩ := hReady.dest.fresh.2 _ rfl _ rfl pos
  simp only [effectiveAddr_ofNat noWrap rfl] at lo hi
  have hb := hiddenBuf_view (ctx := ⟨c.run, c.scope, c.alloc, c.st, c.fst⟩) hReady.inv hr
  dsimp only at hb
  have top := Nat.le_trans hReady.inv.allocated.top hReady.fits
  refine Decidable.byContradiction fun h => ?_
  have hOut :=
    (hb.inside (max ((c.fst.frame.slots t).toNat + 0) c.run.hidden) (by omega) (by omega)).1
  rw [hReady.inv.runOk.block _ (by omega) (by omega)] at hOut
  cases hOut

/-! ## The function -/

/-- Context for `fn_sim`. This is data. -/
public structure FnSimCtx (width : Width) where
  /-- Core evaluation context -/
  core : Core.Ctx
  /-- Flat execution context -/
  flat : Flat.Ctx width.bits
  /-- Core function -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- data block base address -/
  dataAddr : Nat
  /-- free stack predicate -/
  free : Nat → Bool

/-- Unpacked components of a lowered function. This is data. -/
private structure FnLowered where
  /-- lowered parameter entry -/
  params : Params
  /-- allocator after `lowerParams` -/
  afterParams : Alloc
  /-- temporary address setup code -/
  tempCode : Flat.Stmt
  /-- temporary destination -/
  dest : Dest
  /-- temporary source -/
  src : Src
  /-- allocator after `tempFor` -/
  afterTemp : Alloc
  /-- lowered function body statement -/
  bodyCode : Flat.Stmt
  /-- allocator after lowering the body -/
  afterBody : Alloc
  /-- lowered return statement -/
  retCode : Flat.Stmt
  /-- final allocator state -/
  afterRet : Alloc

/-- Proof obligations linking `FnLowered` to `lowerFn`. This is proof-only evidence. -/
private structure FnLoweredOk (width : Width) (f : Core.Fn) (conv : Convention) (flatFn : Flat.Fn)
    (l : FnLowered) : Prop where
  /-- parameter lowering succeeds -/
  paramsOk :
    lowerParams width f.body f.sig.params conv.params
        (match conv.result with
        | .hidden _ => 1
        | _ => 0)
        f.sig.params.length { nextSlot := conv.argWords } =
      .ok (l.params, l.afterParams)
  /-- temporary allocation succeeds -/
  tempOk : tempFor width f.sig.result l.afterParams = .ok ((l.tempCode, l.dest, l.src), l.afterTemp)
  /-- body lowering succeeds -/
  bodyOk :
    lowerExp
        { width, vars := l.params.vars.reverse, inLoop := false, resultTy := f.sig.result,
          result := conv.result, hiddenSlot := 0 }
        f.body l.dest l.afterTemp =
      .ok (l.bodyCode, l.afterBody)
  /-- return lowering succeeds -/
  retOk :
    emitReturn
        { width, vars := l.params.vars.reverse, inLoop := false, resultTy := f.sig.result,
          result := conv.result, hiddenSlot := 0 }
        l.src l.afterBody =
      .ok (l.retCode, l.afterRet)
  /-- `flatFn` equals the lowered function record -/
  fnEq :
    { name := f.name, params := conv.argWords, results := conv.resultWords,
      slots := l.afterRet.nextSlot,
      dataBytes := Layout.roundUp l.afterRet.dataMax l.afterRet.dataAlign,
      dataAlign := l.afterRet.dataAlign, work := l.afterRet.work,
      hiddenResult := Convention.hiddenOf width f.sig, hiddenCalls := hiddenCalls width f.body,
      body :=
        seqs
          [l.params.entry, l.tempCode,
            match l.dest with
            | .slot n => .mov n (.imm 0)
            | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
            | _ => .skip,
            l.bodyCode, l.retCode] } =
      flatFn

/-- Lowering a function via `lowerFn` decomposes into `FnLowered` and `FnLoweredOk`. -/
private theorem lowered_fn {width : Width} {f : Core.Fn} {conv : Convention} {flatFn : Flat.Fn}
    (convOk : Convention.ofSig width f.sig = .ok conv) (lowered : lowerFn width f = .ok flatFn) :
    ∃ l : FnLowered, FnLoweredOk width f conv flatFn l := by
  simp only [lowerFn, convOk, bind, Except.bind, pure, Except.pure] at lowered
  split at lowered
  · cases lowered
  rename_i flatBody alloc runOk
  simp only [Except.ok.injEq, StateT.run] at lowered runOk
  obtain ⟨params, afterParams, h1⟩ := simBind_ok runOk
  obtain ⟨tmp, afterTemp, h2⟩ := simBind_ok h1.2
  obtain ⟨tempCode, dest, src⟩ := tmp
  obtain ⟨bodyCode, afterBody, h3⟩ := simBind_ok h2.2
  obtain ⟨retCode, afterRet, h4⟩ := simBind_ok h3.2
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h4.2
  exact
    ⟨⟨params, afterParams, tempCode, dest, src, afterTemp, bodyCode, afterBody, retCode, afterRet⟩,
      h1.1, h2.1, h3.1, h4.1, lowered⟩

/-- Zero-initializing a slot or pair temporary is a `FreshPhase` that keeps `destReads`. -/
private theorem fn_init_dest_phase {width : Width} {entry : Entry width} {vars : List Var}
    {afterParams afterTemp : Alloc} {fstQ : Flat.State width.bits} :
    ∀ {home : Home} {dest : Dest} {src : Src},
      TempSrc width entry.fn.sig.result dest src →
        LetHome entry.run { entry.scope with vars := vars } afterParams afterTemp
          ⟨entry.fn.sig.result, home, true⟩ dest fstQ →
        FreshPhase entry.flat afterParams afterParams
          (match dest with
          | .slot n => .mov n (.imm 0)
          | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
          | _ => .skip)
          fstQ fun fst2 => ∀ n ∈ destReads dest, fst2.frame.slots n = fstQ.frame.slots n := by
  intro home dest src srcIs temp
  rcases srcIs with ⟨hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, _, hD, -⟩ | ⟨t, hD, -⟩
  · simpa [hD] using
      FreshPhase.skip (ctx := entry.flat) (a := afterParams) (fst := fstQ) (fun _ _ => rfl)
  · have hSlots := temp.slotsAbove
    rw [hD] at hSlots
    simpa [hD] using
      FreshPhase.of_mov (ctx := entry.flat) (a := afterParams) (b := afterParams) (dst := n) (src :=
        .imm 0) (hSlots n (by simp [destSlots])) (Alloc.Grows.refl _) (fst := fstQ) (post :=
        fun fst2 => ∀ m ∈ destReads (.slot n), fst2.frame.slots m = fstQ.frame.slots m)
        (by simp [destReads])
  · have hSlots := temp.slotsAbove
    rw [hD] at hSlots
    refine
      ⟨_, by
        simp only [hD]
        exact (Reaches.mov _ _ _).seq (Reaches.mov _ _ _),
        (OnlyFresh.set (hSlots n (by simp [destSlots])) _).trans
          (OnlyFresh.set (hSlots (n + 1) (by simp [destSlots])) _),
        Alloc.Grows.refl _, by simp [hD, destReads]⟩
  · have hSlots := temp.slotsAbove
    rw [hD] at hSlots
    refine
      ⟨_, by
        simp only [hD]
        exact (Reaches.mov _ _ _).seq (Reaches.mov _ _ _),
        (OnlyFresh.set (hSlots n (by simp [destSlots])) _).trans
          (OnlyFresh.set (hSlots (n + 1) (by simp [destSlots])) _),
        Alloc.Grows.refl _, by simp [hD, destReads]⟩
  · simpa [hD] using
      FreshPhase.skip (ctx := entry.flat) (a := afterParams) (fst := fstQ) (fun _ _ => rfl)

/-- Checked metadata for a function's body extracted from `Check.fn` and `Borrow.fn`. This is
proof-only evidence. -/
private structure FnCheckedBody (width : Width) (f : Core.Fn) (tyB : Option Ty) : Prop where
  /-- body typechecks to `tyB` -/
  typed :
    Check.typeOf
        { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
          inLoop := false, callable := callSites f.body }
        f.body =
      .ok tyB
  /-- any normal body type equals `f.sig.result` -/
  tyIs : ∀ t, tyB = some t → t = f.sig.result
  /-- body borrow-checks -/
  borrowed :
    ∃ r,
      Borrow.borrowExp
          { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
            inLoop := false, callable := callSites f.body }
          [] [] f.body =
        .ok r

/-- `Check.fn` and `Borrow.fn` yield `FnCheckedBody`. -/
private theorem fn_checked_body {width : Width} {f : Core.Fn} {conv : Convention}
    (convOk : Convention.ofSig width f.sig = .ok conv)
    (checked : Check.fn width (callSites f.body) f = .ok () ∧ Borrow.fn width f = .ok ()) :
    ∃ tyB, FnCheckedBody width f tyB := by
  let ctx : Check.Ctx :=
    { width, vars := f.sig.params.reverse.map (⟨·, .param⟩), result := f.sig.result,
      inLoop := false, callable := callSites f.body }
  obtain ⟨tyB, typed, tyIs⟩ :
    ∃ tyB, Check.typeOf ctx f.body = .ok tyB ∧ ∀ t, tyB = some t → t = f.sig.result := by
    have h := checked.1
    simp only [Check.fn, convOk] at h
    split at h <;> try cases h
    · exact ⟨_, ‹_›, by simp⟩
    · split at h <;> try cases h
      exact
        ⟨_, ‹_›, fun _ h' => by
          cases h'
          simpa using ‹(_ == f.sig.result) = true›⟩
  obtain ⟨borrowed, borrowOk⟩ : ∃ r, Borrow.borrowExp ctx [] [] f.body = .ok r := by
    have h := checked.2
    simp only [Borrow.fn, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals
      first
      | exact ⟨_, (Borrow.borrowExp_inLoop (ctx := ctx) ⟨false, []⟩ f.body).symm.trans ‹_›⟩
      | cases h
  exact ⟨tyB, typed, tyIs, borrowed, borrowOk⟩

/-- Post-body return outcome combining normal fallthrough and explicit `return`. This is
proof-only evidence. -/
private structure FnBodyRetOut {width : Width} (entry : Entry width) (l : FnLowered)
    (out : Core.Outcome) (result : Val) (fstStart : Flat.State width.bits)
    (data : ReturnData width) : Prop where
  /-- work charged stays within `entry.flatFn.work` -/
  workLe : data.charged ≤ entry.flatFn.work
  /-- body followed by `retCode` ends with `.ret data.vals` -/
  ends :
    Ends entry.flat (seqs [l.bodyCode, l.retCode]) fstStart
      (.ret data.vals { data.fstOut with cost := data.fstOut.cost + data.charged })
  /-- returned words and memory represent `result` -/
  returns :
    Returns entry.run { entry.scope with vars := l.params.vars.reverse } result data.vals
      data.fstOut.mem
  /-- state invariant holds at `data.fstOut` -/
  inv :
    Inv entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp out.state
      data.fstOut

/-- A body's `Finish` yields `FnBodyRetOut` via `emitReturn` on normal fallthrough or directly on
`.ret`. -/
private theorem fn_body_return {width : Width} {entry : Entry width} {l : FnLowered}
    {fstStart : Flat.State width.bits} :
    ∀ {tyBody : Option Ty} {out : Core.Outcome} {result : Val} {fuel : Nat},
      FnLoweredOk width entry.fn entry.conv entry.flatFn l →
        Finish entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp tyBody
          l.dest fstStart out (Flat.exec entry.flat fuel l.bodyCode fstStart) →
        (∀ t, tyBody = some t → t = entry.fn.sig.result) →
        out.signal.result = some result →
        DestOk entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp fstStart
          entry.fn.sig.result l.dest →
        TempSrc width entry.fn.sig.result l.dest l.src →
        (l.dest = .none → entry.fn.sig.result = .unit) →
        ResultClass.ofTy width entry.fn.sig.result = .ok entry.conv.result →
        l.afterTemp.dataMax ≤ entry.run.dataBytes →
        l.afterTemp.nextSlot ≤ l.afterBody.nextSlot →
        ∃ data : ReturnData width, FnBodyRetOut entry l out result fstStart data := by
  intro tyBody out result fuel lOk finish tyIs sigResult destOk2 srcIs noneUnit resCls fitsTemp
    g3Slots
  cases hx : Flat.exec entry.flat fuel l.bodyCode fstStart <;> rw [hx] at finish
  case normal fstB =>
    obtain ⟨keeps, sig⟩ := finish
    cases hs : out.signal with
    | normal v =>
      rw [hs] at sig
      obtain hEq : v = result := by simpa [hs, Signal.result] using sigResult
      subst v
      obtain ⟨tyInfo, invB, holdsB⟩ := sig
      obtain ⟨t, ht, unitOk⟩ := tyInfo
      obtain rfl := tyIs t ht
      obtain ⟨retData, hOut⟩ :=
        emitReturn_ends (c :=
          ⟨entry.run, { entry.scope with vars := l.params.vars.reverse }, l.afterTemp, l.afterBody,
            out.state, fstB, l.src, result⟩)
          (tempReady
            ⟨⟨invB, destOk2.reframe (keeps.reads destOk2), fitsTemp⟩, srcIs, fun h =>
              ⟨noneUnit h, unitOk (noneUnit h)⟩, fun cell hc => holdsB _ cell ht hc⟩
            resCls g3Slots)
          lOk.retOk
      have workEq : l.afterRet.work = entry.flatFn.work := congrArg Flat.Fn.work lOk.fnEq
      exact
        ⟨retData, by simpa [workEq] using hOut.workLe, Ends.seqs_cons ⟨fuel, hx⟩ hOut.ends,
          hOut.returns, hOut.inv⟩
    | _ =>
      rw [hs] at sig
      exact sig.elim
  case branch d fstB =>
    obtain ⟨_, hSig, _⟩ := finish
    rcases hSig with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Signal.result] at sigResult
  case ret vals' fstF =>
    obtain ⟨v, hs, hRet⟩ := finish
    obtain rfl : v = result := by simpa [hs, Signal.result] using sigResult
    exact
      ⟨⟨vals', fstF, 0⟩, Nat.zero_le _,
        Ends.seqs_stop (ys := [l.retCode]) ⟨by simp, fuel, hx⟩ (by simp), hRet.1, hRet.2⟩
  all_goals exact finish.elim

/-- Final memory after leaving the frame represents the final values of mutable parameters. -/
private theorem fn_sim_realises_finals {width : Width} {entry : Entry width} {l : FnLowered}
    {cells : EntryCells} {out : Core.Outcome} :
    ∀ {finals : List Val} {fstOut : Flat.State width.bits},
      entry.Ok →
        entryCells entry.fn.sig.params entry.vals 0 = some cells →
        finalValues out.state entry.fn.sig.params 0 = some finals →
        Inv entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp out.state
          fstOut →
        finalsRepresent width (leaveFrame fstOut.mem entry.dataAddr entry.flatFn.dataBytes)
            entry.fn.sig.params entry.view.spans finals =
          true := by
  intro finals fstOut ok hen finalsOk invF
  rw [ok.spansEq]
  let sc : Scope := { entry.scope with vars := l.params.vars.reverse }
  refine
    finals_represent (mem := entry.mem) (homeOf := homeIn entry.run sc) (fst :=
      { fstOut with mem := leaveFrame fstOut.mem entry.dataAddr entry.flatFn.dataBytes }) (st :=
      out.state) (next := 0) hen (ok.targets hen) (fun k c h => ?_) finalsOk _
  obtain ⟨klt, idx⟩ :=
    cellAt_index (cells := cellsOf entry.run sc)
      (by
        rw [cellsOf,
          show
            entry.run.targets =
              (targetCells entry.fn.sig.params entry.vals entry.args.spans).reverse
            from rfl,
          cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
        exact h)
  have same : out.state.cells.length = (cellsOf entry.run sc).length := invF.cells.1
  obtain ⟨v, hv⟩ : ∃ v, out.state.cells[(cellsOf entry.run sc).length - 1 - k]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact
    ⟨v, by
      rw [Nat.zero_add, State.cellAt_index (by omega), same]
      exact hv, (invF.cells.2 _ _ _ idx hv).congrMem rfl fun addr len _ _ => rfl⟩

/-- A completed return yields the `Runs` and `Represents` witnesses of `fn_sim`. -/
private theorem fn_sim_realises {width : Width} {entry : Entry width} {l : FnLowered}
    {cells : EntryCells} {out : Core.Outcome} :
    ∀ {result : Val} {finals : List Val} {retData : ReturnData width} {fuelAll : Nat},
      entry.Ok →
        Premises width entry.core entry.flat entry.fn entry.flatFn entry.dataAddr entry.free →
        FnLoweredOk width entry.fn entry.conv entry.flatFn l →
        entryCells entry.fn.sig.params entry.vals 0 = some cells →
        entry.fn.body.eval entry.core
            ⟨cells.params.reverse ++ cells.targets.reverse, entry.world, 0⟩ =
          some out →
        finalValues out.state entry.fn.sig.params 0 = some finals →
        Flat.exec entry.flat fuelAll entry.flatFn.body entry.start =
          .ret retData.vals { retData.fstOut with cost := retData.fstOut.cost + retData.charged } →
        retData.charged ≤ entry.flatFn.work →
        Returns entry.run { entry.scope with vars := l.params.vars.reverse } result retData.vals
          retData.fstOut.mem →
        Inv entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp out.state
          retData.fstOut →
        ∃ flatOut : CallOutcome width.bits,
          Runs width entry.flat entry.flatFn entry.dataAddr
              (tickBoundAt width entry.fn entry.flatFn entry.vals) entry.world entry.words entry.mem
              flatOut ∧
            Represents width entry.free entry.fn.sig entry.conv entry.words entry.mem
              entry.view.spans ⟨result, finals, out.state.world⟩ flatOut := by
  intro result finals retData fuelAll ok premises lOk hen evalBody finalsOk ran le returns invF
  have len : retData.vals.length = entry.flatFn.results := by
    rw [← List.length_map (f := BitVec.toNat),
      resultRepresents_length
        ⟨width, entry.conv.result, entry.fn.sig.result, result, [entry.run.hidden],
          retData.vals.map BitVec.toNat,
          leaveFrame retData.fstOut.mem entry.dataAddr entry.flatFn.dataBytes⟩
        returns,
      ← lOk.fnEq]
    rfl
  have params' : (entry.words.map (BitVec.ofNat width.bits)).length = entry.flatFn.params := by
    rw [List.length_map, ok.parts.1, ← lOk.fnEq]
  obtain ⟨_, hBlock, _⟩ := premises.placed
  refine
    ⟨⟨retData.vals, leaveFrame retData.fstOut.mem entry.dataAddr entry.flatFn.dataBytes,
        retData.fstOut.world⟩,
      ⟨fuelAll, retData.fstOut.cost + retData.charged, ?_, ?_⟩,
      ⟨invF.world, ?_, fn_sim_realises_finals ok hen finalsOk invF, ?_, fun a nf ns =>
        invF.untouched a nf ns⟩⟩
  · simp only [Flat.Fn.run, params', ne_eq, not_true_eq_false, ↓reduceIte,
      enterFrame_ok (fun a lo hi => ok.free a (hBlock a lo hi))]
    dsimp only [Entry.start] at ran
    rw [ran]
    simp [len]
  · have hSteps1 : out.state.steps ≤ entry.fn.body.stepBound width := by
      simpa [premises.sameWidth] using Exp.eval_steps_le entry.core entry.fn.body _ out evalBody
    have hSteps2 :=
      Fn.steps_le_sized ⟨entry.core, entry.fn, entry.vals, cells, entry.world, out⟩ hen evalBody
    dsimp only at hSteps2
    have hc := charge_le invF.cost le
    rw [show entry.run.work = entry.flatFn.work from rfl] at hc
    have hMul :=
      Nat.mul_le_mul_left (entry.flatFn.work + 1)
        (show
          out.state.steps + 1 ≤
            min (entry.fn.body.stepBound width) (entry.fn.sized.eval (entry.vals.map Val.size)) + 2
          by omega)
    dsimp only [tickBoundAt]
    omega
  · rw [resultRepresents_words (hiddenWord := entry.run.hidden) fun b h => by
        obtain ⟨rest, hw, -⟩ := ok.hiddenSpan h
        show entry.words.head? = _
        rw [hw]
        rfl]
    exact returns
  · show retData.fstOut.mem.regions.erase _ = entry.mem.regions
    rw [invF.regions]
    exact List.erase_cons_head _ _

/-- A function's lowered body and checked metadata satisfy `Before`. -/
private theorem fn_sim_before {width : Width} {entry : Entry width} {l : FnLowered}
    {cells : EntryCells} {fstStart : Flat.State width.bits} :
    ∀ {tyBody : Option Ty},
      Premises width entry.core entry.flat entry.fn entry.flatFn entry.dataAddr entry.free →
        Convention.ofSig width entry.fn.sig = .ok entry.conv →
        (callView width entry.fn.sig entry.conv entry.vals entry.words entry.mem).represents =
          true →
        FnLoweredOk width entry.fn entry.conv entry.flatFn l →
        entryCells entry.fn.sig.params entry.vals 0 = some cells →
        FnCheckedBody width entry.fn tyBody →
        l.params.vars.map Var.ty = entry.fn.sig.params →
        (∀ v ∈ l.params.vars, v.writable = false) →
        l.afterBody.dataMax ≤ entry.run.dataBytes →
        Alloc.Grows l.afterBody l.afterRet →
        Inv entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp
          ⟨cells.params.reverse ++ cells.targets.reverse, entry.world, 0⟩ fstStart →
        DestOk entry.run { entry.scope with vars := l.params.vars.reverse } l.afterTemp fstStart
          entry.fn.sig.result l.dest →
        Before entry.run
          ⟨{ entry.scope with vars := l.params.vars.reverse }, l.dest, l.afterTemp, l.afterBody,
            l.bodyCode⟩
          ⟨{ width, vars := entry.fn.sig.params.reverse.map (⟨·, .param⟩),
             result := entry.fn.sig.result, inLoop := false, callable := callSites entry.fn.body },
            tyBody, [], []⟩
          entry.fn.body ⟨cells.params.reverse ++ cells.targets.reverse, entry.world, 0⟩
          fstStart := by
  intro tyBody premises convOk view lOk hen chk paramTys paramW fitsBody growsRet inv2 destOk2
  have prem : Borrow.NoAlias.Premises entry.core (callSites entry.fn.body) entry.fn entry.vals :=
    ⟨by simpa [premises.sameWidth] using premises.checked.1, by
      simpa [premises.sameWidth] using premises.checked.2,
      callView_refFree ⟨width, entry.fn.sig, entry.conv, entry.vals, entry.words, entry.mem⟩ view,
      premises.calleesRefFree⟩
  exact
    { lowered := lOk.bodyOk, fits := fitsBody,
      workFits := by
        show _ ≤ entry.flatFn.work
        rw [← lOk.fnEq]
        exact growsRet.work
      typed := chk.typed, borrowed := chk.borrowed
      agrees :=
        ⟨rfl, by simp [List.map_reverse, Function.comp_def, paramTys], rfl, rfl,
          (ofSig_parts convOk).2, by
          simp only [List.map_map, Function.comp_def]
          rw [← paramTys, List.map_reverse, List.map_reverse, List.map_map]
          congr 1
          exact List.map_congr_left fun v h => by simp [paramW v h]⟩
      callees := ⟨premises.callees, premises.externs, premises.syscalls, premises.sameOracle⟩
      inv := inv2
      sound := fun visit mem =>
        have fnMem :
          visit ∈ Borrow.NoAlias.fnVisits entry.core entry.fn entry.vals entry.world := by
          unfold Borrow.NoAlias.fnVisits
          rw [hen]
          exact mem
        ⟨by
          simpa [premises.sameWidth] using
            Borrow.NoAlias.statement entry.core _ entry.fn entry.vals entry.world prem visit fnMem,
          Borrow.NoAlias.valueNoEscape entry.core _ entry.fn entry.vals entry.world prem visit
            fnMem⟩
      dest := fun t ht => by
        rw [chk.tyIs t ht]
        exact destOk2 }

/-- Unpacked intermediate values from `Fn.meaning`. This is data. -/
private structure FnMeaningData where
  /-- entry Core cells -/
  cells : EntryCells
  /-- Core evaluation outcome of the body -/
  out : Core.Outcome
  /-- returned Core value -/
  result : Val
  /-- final values of mutable parameters -/
  finals : List Val

/-- Proof obligations linking `FnMeaningData` to `Fn.meaning`. This is proof-only evidence. -/
private structure FnMeaningOk (core : Core.Ctx) (fn : Core.Fn) (vals : List Val) (world : World)
    (res : CallResult) (md : FnMeaningData) : Prop where
  /-- entry cells match parameters and values -/
  hen : entryCells fn.sig.params vals 0 = some md.cells
  /-- Core body evaluated to `md.out` -/
  evalBody :
    fn.body.eval core ⟨md.cells.params.reverse ++ md.cells.targets.reverse, world, 0⟩ = some md.out
  /-- body signal yielded `md.result` -/
  sigResult : md.out.signal.result = some md.result
  /-- final mutable parameter values match `md.finals` -/
  finalsOk : finalValues md.out.state fn.sig.params 0 = some md.finals
  /-- call result equals the unpacked triple -/
  resEq : res = ⟨md.result, md.finals, md.out.state.world⟩

/-- Evaluating `Fn.meaning` decomposes into `FnMeaningData` and `FnMeaningOk`. -/
private theorem fn_meaning_parts {core : Core.Ctx} {fn : Core.Fn} {vals : List Val} {world : World}
    {res : CallResult} (called : fn.meaning core vals world = some res) :
    ∃ md : FnMeaningData, FnMeaningOk core fn vals world res md := by
  simp only [Fn.meaning] at called
  cases hen : entryCells fn.sig.params vals 0 with
  | none => simp [hen] at called
  | some en =>
    simp only [hen] at called
    cases evalBody : fn.body.eval core ⟨en.params.reverse ++ en.targets.reverse, world, 0⟩ with
    | none => simp [evalBody] at called
    | some out =>
      simp only [evalBody] at called
      cases sigResult : out.signal.result with
      | none => simp [sigResult] at called
      | some result =>
        cases finalsOk : finalValues out.state fn.sig.params 0 with
        | none => simp [sigResult, finalsOk] at called
        | some finals =>
          simp only [sigResult, finalsOk, Option.some.injEq] at called
          exact ⟨⟨en, out, result, finals⟩, hen, evalBody, sigResult, finalsOk, called.symm⟩

/-- A `HomeShape` whose destination is `.none` forces its type to be `Unit`. -/
private theorem homeShape_none_unit {width : Width} {ty : Ty} {a a' : Alloc} {home : Home} :
    ∀ {tc dest}, HomeShape width ty a home tc dest a' → dest = .none → ty = .unit := by
  intro tc dest shape h
  cases shape with
  | none hty => exact hty
  | _ => cases h

/-- A lowered function realises its Core meaning when its body simulates. -/
public theorem fn_sim {width : Width} (c : FnSimCtx width) (simBody : ExpSim width c.fn.body)
    (lowered : lowerFn width c.fn = .ok c.flatFn)
    (premises : Premises width c.core c.flat c.fn c.flatFn c.dataAddr c.free) :
    RealisesAt width c.free c.fn.sig (c.fn.meaning c.core) fun vals =>
      Runs width c.flat c.flatFn c.dataAddr (tickBoundAt width c.fn c.flatFn vals) := by
  intro conv convOk vals world r words mem small view freeOk called
  obtain ⟨l, lOk⟩ := lowered_fn convOk lowered
  obtain ⟨md, mOk⟩ := fn_meaning_parts called
  rw [mOk.resEq]
  let e : Entry width :=
    ⟨c.core, c.flat, c.fn, c.flatFn, c.dataAddr, c.free, conv, vals, world, words, mem⟩
  obtain ⟨_, hBlock, hBlockEnd⟩ := premises.placed
  have ok : e.Ok :=
    { coreWidth := premises.sameWidth, conv := convOk, small, represents := view, free := freeOk,
      block := hBlock, blockEnd := hBlockEnd }
  have g1 :=
    grows_lowerParams width c.fn.body c.fn.sig.params conv.params _ _ _ l.params l.afterParams
      lOk.paramsOk
  have g2 := grows_tempFor width c.fn.sig.result l.afterParams _ l.afterTemp lOk.tempOk
  have g3 := simGrows_lowerExp lOk.bodyOk
  have g4 := grows_emitReturn _ l.src l.afterBody l.retCode l.afterRet lOk.retOk
  have fitsAt : ∀ a, Alloc.Grows a l.afterRet → a.dataMax ≤ e.run.dataBytes := fun a g => by
    show _ ≤ c.flatFn.dataBytes
    have align := (g1.trans (g2.trans (g3.trans g4))).align
    simp only at align
    rw [← lOk.fnEq]
    exact Nat.le_trans g.size (Layout.roundUp_ge _ _ (by omega))
  obtain ⟨paramTys, paramW, hState⟩ :=
    ok.paramsInv (spec := ⟨md.cells, l.params, l.afterParams⟩)
      ⟨mOk.hen, lOk.paramsOk, fitsAt _ (g2.trans (g3.trans g4))⟩
  obtain ⟨fstP, reachP, invP⟩ := hState
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape ⟨l.tempCode, l.dest, l.src, l.afterTemp⟩ lOk.tempOk
  dsimp only at shape srcIs
  let cP : InvStateCtx width :=
    ⟨e.run, { e.scope with vars := l.params.vars.reverse }, l.afterParams,
      ⟨md.cells.params.reverse ++ md.cells.targets.reverse, e.world, 0⟩, fstP⟩
  obtain ⟨fstQ, reachQ, hTemp⟩ :=
    letHome (c := cP) invP ⟨⟨c.fn.sig.result, home, true⟩, l.tempCode, l.dest, l.afterTemp⟩ shape
      (fitsAt _ (g3.trans g4))
  obtain ⟨fst2, initOut⟩ := fn_init_dest_phase srcIs hTemp.home
  obtain ⟨tyB, hChk⟩ := fn_checked_body convOk premises.checked
  have before :=
    fn_sim_before premises convOk view lOk mOk.hen hChk paramTys paramW (fitsAt _ g4) g4
      (((hTemp.fresh.trans initOut.fresh).inv invP).realloc (invP.allocated.grow g2))
      (hTemp.home.dest.reframe initOut.post)
  obtain ⟨fuel, finish⟩ := simBody e.run _ _ _ fst2 md.out before mOk.evalBody
  obtain ⟨retData, retOut⟩ :=
    fn_body_return lOk finish hChk.tyIs mOk.sigResult (hTemp.home.dest.reframe initOut.post) srcIs
      (homeShape_none_unit shape) (ofSig_parts convOk).2 (fitsAt _ (g3.trans g4)) g3.slots
  obtain ⟨-, fuelAll, ran⟩ :
    Ends c.flat c.flatFn.body e.start
      (.ret retData.vals { retData.fstOut with cost := retData.fstOut.cost + retData.charged }) :=
    by
    rw [← lOk.fnEq]
    exact Ends.seqs_cons reachP (Ends.seqs_cons reachQ (Ends.seqs_cons initOut.reaches retOut.ends))
  exact
    fn_sim_realises ok premises lOk mOk.hen mOk.evalBody mOk.finalsOk ran retOut.workLe
      retOut.returns retOut.inv

end Millipede.Lower.Sim
