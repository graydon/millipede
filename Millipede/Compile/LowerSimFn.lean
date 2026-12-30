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

/-- Named outcome of running `sext32`. This is proof-only evidence. -/
private structure Sext32Out {width : Width} (c : ReturnCtx width) (op : Flat.Operand)
    (fstNext : Flat.State width.bits) : Prop where
  /-- `sext32` reaches `fstNext` -/
  reach : Reaches c.run.flat (sext32 c.mid.nextSlot op) c.fst fstNext
  /-- only fresh slots at or above `c.mid` change -/
  fresh : OnlyFresh c.mid c.fst fstNext
  /-- destination slot holds the sign-extended 32-bit value -/
  slotEq :
    (fstNext.frame.slots c.mid.nextSlot).toNat =
      Scalar.word .w64 .i32 ((op.eval c.fst.frame).toNat % 2 ^ 32)

/-- `FreshPhase.of_sext32` yields a named `Sext32Out`. -/
private theorem sext32_step {width : Width} {c : ReturnCtx width} (bits : width.bits = 64)
    (op : Flat.Operand) : ∃ fstNext, Sext32Out c op fstNext := by
  obtain ⟨fstNext, r⟩ :=
    FreshPhase.of_sext32 (ctx := c.run.flat) (a := c.mid) (b := c.mid) (fst := c.fst) (dst :=
      c.mid.nextSlot) (op := op) bits (Nat.le_refl _) (Alloc.Grows.refl _)
  exact ⟨fstNext, r.reaches, r.fresh, r.post⟩

/-- Data inputs for `return_sext32`. This is data. -/
private structure ReturnSext32Spec (width : Width) where
  /-- return execution context -/
  ctx : ReturnCtx width
  /-- allocator after `emitReturn` -/
  after : Alloc
  /-- operand holding the 32-bit scalar -/
  op : Flat.Operand
  /-- natural value of the 32-bit scalar -/
  valNat : Nat
  /-- encoded bytes of the value -/
  bytes : List UInt8

/-- Proof obligations for returning a sign-extended 32-bit scalar on a 64-bit target. This is
proof-only evidence. -/
private structure ReturnSext32Ok {width : Width} (spec : ReturnSext32Spec width) : Prop where
  /-- target is 64-bit -/
  bits : width.bits = 64
  /-- state invariant holds -/
  inv : Inv spec.ctx.run spec.ctx.scope spec.ctx.alloc spec.ctx.st spec.ctx.fst
  /-- allocator grew from `spec.ctx.alloc` to `spec.ctx.mid` -/
  below : spec.ctx.alloc.nextSlot ≤ spec.ctx.mid.nextSlot
  /-- result class is a single 4-byte word -/
  one : spec.ctx.scope.result = .words 1 4
  /-- value encodes to `spec.bytes` -/
  enc : Ty.encode width spec.ctx.scope.resultTy spec.ctx.val = some spec.bytes
  /-- low 32 bits of `spec.op` equal `spec.valNat` -/
  opMod : (spec.op.eval spec.ctx.fst.frame).toNat % 2 ^ 32 = spec.valNat
  /-- expected result words equal `[Scalar.word width .i32 spec.valNat]` -/
  rwf :
    resultWordsFor width spec.ctx.scope.resultTy spec.bytes 1 = [Scalar.word width .i32 spec.valNat]

/-- Sign-extending a 32-bit return operand on a 64-bit target yields a valid `ReturnOut`. -/
private theorem return_sext32 {width : Width} {spec : ReturnSext32Spec width}
    (ok : ReturnSext32Ok spec) :
    ∃ out : ReturnData width,
      ReturnOut spec.ctx spec.after
        (seqs [sext32 spec.ctx.mid.nextSlot spec.op, .ret [.slot spec.ctx.mid.nextSlot]]) out := by
  have bits := ok.bits
  have hw64 : width = .w64 := by
    cases width
    subst bits
    rfl
  subst hw64
  obtain ⟨fst2, sext⟩ := sext32_step (c := spec.ctx) bits spec.op
  refine
    ⟨⟨_, fst2, 0⟩, Nat.zero_le _, sext.fresh.cost, Ends.seq_normal sext.reach (Ends.ret _ _), ?_,
      (sext.fresh.mono ok.below).inv ok.inv⟩
  simp only [Returns, resultRepresents, ok.one, ok.enc, List.map_cons, List.map_nil,
    show
        Flat.Operand.eval fst2.frame (.slot spec.ctx.mid.nextSlot) =
          fst2.frame.slots spec.ctx.mid.nextSlot
        from rfl,
    sext.slotEq, ok.opMod, ok.rwf, beq_self_eq_true]

/-- Bundled inputs for `emitReturn` case lemmas. This is data. -/
private structure EmitReturnIn (width : Width) where
  /-- return execution context -/
  ctx : ReturnCtx width
  /-- allocator after `emitReturn` -/
  after : Alloc
  /-- lowered return statement -/
  code : Flat.Stmt

/-- Common obligations for `emitReturn` case lemmas. This is proof-only evidence. -/
private structure EmitReturnReady {width : Width} (inp : EmitReturnIn width) : Prop where
  /-- state invariant and source readiness -/
  ready : ReturnReady inp.ctx
  /-- `emitReturn` produced `inp.code` and `inp.after` -/
  lowered : emitReturn inp.ctx.scope inp.ctx.src inp.ctx.mid = .ok (inp.code, inp.after)

/-- Decoded facts from a `.wide lo hi` return source. This is proof-only evidence. -/
private structure WideReturnView {width : Width} (c : ReturnCtx width) (lo hi : Flat.Operand)
    (scalar : Core.Scalar) (valNat : Nat) : Prop where
  /-- result type is `.scalar scalar` -/
  tyEq : c.scope.resultTy = .scalar scalar
  /-- value is `.scalar scalar valNat` -/
  valEq : c.val = .scalar scalar valNat
  /-- scalar is wider than one machine word -/
  wide : width.bytes < scalar.bytes width
  /-- value fits in `scalar` -/
  inRange : valNat < scalar.size width
  /-- low operand holds `valNat % 2 ^ width.bits` -/
  loEq : lo.eval c.fst.frame = BitVec.ofNat width.bits (valNat % 2 ^ width.bits)
  /-- high operand holds `valNat / 2 ^ width.bits` -/
  hiEq : hi.eval c.fst.frame = BitVec.ofNat width.bits (valNat / 2 ^ width.bits)

/-- A `.wide lo hi` source witness yields `WideReturnView`. -/
private theorem wideReturn_view {width : Width} {c : ReturnCtx width} {lo hi : Flat.Operand}
    (holds : SrcAt (homeIn c.run c.scope) c.fst c.scope.resultTy c.val (.wide lo hi)) :
    ∃ scalar valNat, WideReturnView c lo hi scalar valNat := by
  obtain ⟨scalar, valNat, hWide⟩ := holds
  have hTy : c.scope.resultTy = .scalar scalar := by grind
  have hVal : c.val = .scalar scalar valNat := by grind
  have hAdmits : Ty.admits width c.scope.resultTy c.val = true := by grind
  refine ⟨scalar, valNat, hTy, hVal, by grind, ?_, by grind, by grind⟩
  simpa [hTy, hVal, Ty.admits] using hAdmits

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
private theorem emitReturn_wide {width : Width} {inp : EmitReturnIn width} {lo hi : Flat.Operand}
    (ready : EmitReturnReady inp) (hSrc : inp.ctx.src = .wide lo hi) :
    ∃ out : ReturnData width, ReturnOut inp.ctx inp.after inp.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  have clsW : ResultClass.ofTy width inp.ctx.scope.resultTy = .ok inp.ctx.scope.result := by
    simpa [hReady.inv.scopeWidth] using hReady.cls
  obtain ⟨-, shape⟩ := ofTy_ok clsW
  have holds := hReady.holds
  rw [hSrc] at holds lowered
  obtain ⟨s, n, wv⟩ := wideReturn_view holds
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have := (Scalar.bytes_le width s).2.2
        have : width.bytes = 8 := by simp [Width.bytes, h]
        have hWide := wv.wide
        omega
    cases width
    subst h32
    rfl
  subst hw32
  have wb : Width.w32.bytes = 4 := rfl
  have sBytes : s.bytes .w32 = 8 := by
    have hWide := wv.wide
    cases s <;> simp [Scalar.bytes, wb] at hWide ⊢
  have two : inp.ctx.scope.result = .words 2 8 := by
    rw [wb] at shape
    rcases shape with ⟨-, zero⟩ | ⟨-, -, le⟩ | ⟨h, -⟩ | ⟨-, gt⟩ <;> rw [wv.tyEq] at * <;>
      simp [Ty.size, Ty.shape, sBytes] at * <;>
      first
      | exact h
      | omega
  have hCode : Flat.Stmt.ret [lo, hi] = inp.code :=
    (by simpa only [emitReturn, two, M.pure_ok] using lowered : _ ∧ _).1
  have nLt : n < s.size .w32 := wv.inRange
  have nLt64 : n < 2 ^ 64 := by
    have hWide := wv.wide
    cases s <;> simp [Scalar.bytes, Scalar.size, wb] at hWide nLt ⊢ <;> omega
  have rw2 := resultWords_wide n nLt64
  refine
    ⟨⟨_, inp.ctx.fst, 0⟩, Nat.zero_le _, rfl, by
      rw [← hCode]
      exact Ends.ret inp.ctx.fst [lo, hi], ?_, hReady.inv⟩
  have loNat : (lo.eval inp.ctx.fst.frame).toNat = n % 2 ^ 32 := by
    rw [wv.loEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)
  have hiNat : (hi.eval inp.ctx.fst.frame).toNat = n / 2 ^ 32 := by
    rw [wv.hiEq, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)
  simp only [Returns, resultRepresents, two, wv.tyEq, wv.valEq, Ty.encode, nLt, and_true,
    ↓reduceIte, sBytes, List.map_cons, List.map_nil, loNat, hiNat, resultWordsFor,
    show (2 : Nat) ≠ 1 by decide, false_and, and_false, rw2, beq_self_eq_true]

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

/-- Preconditions for returning a 32-bit scalar word on a 64-bit target. This is proof-only
evidence. -/
private structure WordSext32Ok {width : Width} (inp : EmitReturnIn width) (op : Flat.Operand)
    (scalar : Core.Scalar) : Prop where
  /-- return source is `.word op` -/
  srcEq : inp.ctx.src = .word op
  /-- target is 64-bit -/
  bits64 : width.bits = 64
  /-- scalar is signed or unsigned 32-bit -/
  isWord32 : scalar = .i32 ∨ scalar = .u32
  /-- result class is one word of `scalar`'s byte size -/
  oneWord : inp.ctx.scope.result = .words 1 (scalar.bytes width)

/-- Context for returning a sign-extended 32-bit scalar word on a 64-bit target. This is data. -/
private structure WordSext32Ctx (width : Width) where
  /-- return lowering inputs -/
  ret : EmitReturnIn width
  /-- operand holding the scalar -/
  op : Flat.Operand
  /-- scalar type -/
  scalar : Core.Scalar
  /-- natural value of the scalar -/
  valNat : Nat

/-- Returning a 32-bit scalar word on a 64-bit target via `sext32` produces `ReturnOut`. -/
private theorem emitReturn_word_sext32 {width : Width} {spec : WordSext32Ctx width}
    (ready : EmitReturnReady spec.ret)
    (ws : WordReturnScalar spec.ret.ctx spec.op spec.scalar spec.valNat)
    (extra : WordSext32Ok spec.ret spec.op spec.scalar) :
    ∃ out : ReturnData width, ReturnOut spec.ret.ctx spec.ret.after spec.ret.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  have isW : isWord32 (.scalar spec.scalar) = true := by
    rcases extra.isWord32 with h | h <;> simp [h, isWord32]
  have sBytes4 : spec.scalar.bytes width = 4 := by
    rcases extra.isWord32 with h | h <;> simp [h, Scalar.bytes]
  have nLt : spec.valNat < 2 ^ 32 := by
    have hRange := ws.inRange
    rcases extra.isWord32 with h | h <;> simpa [h, Scalar.size] using hRange
  rw [extra.srcEq] at lowered
  simp only [emitReturn, extra.oneWord, ws.tyEq, hReady.inv.scopeWidth, extra.bits64,
    isW] at lowered
  obtain ⟨t, a1, h1⟩ := simBind_ok lowered
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨hCode, -⟩ := M.pure_ok.1 h1.2
  rw [← hCode]
  exact
    return_sext32 (spec :=
      ⟨spec.ret.ctx, spec.ret.after, spec.op, spec.valNat, Memory.natBytes spec.valNat 4⟩)
      ⟨extra.bits64, hReady.inv, hReady.below, by simpa [sBytes4] using extra.oneWord, by
        simp [ws.tyEq, ws.valEq, Ty.encode, ws.inRange, sBytes4], by
        rw [ws.opWord, BitVec.toNat_ofNat, extra.bits64]
        rcases extra.isWord32 with h | h
        · rw [h]
          simp only [Scalar.word, extra.bits64, Nat.reducePow]
          split <;> omega
        · rw [h, Scalar.word_of_ne width (by decide)]
          dsimp only
          omega,
        by
        simp [ws.tyEq, resultWordsFor, extra.bits64, extra.isWord32, Layout.bytesToNat_natBytes,
          show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt]⟩

/-- Extra preconditions for returning a single-word scalar operand on a 32-bit target. This is
proof-only evidence. -/
private structure WordW32Ok {width : Width} (spec : WordSext32Ctx width) : Prop where
  /-- source is `.word spec.op` -/
  srcEq : spec.ret.ctx.src = .word spec.op
  /-- target is 32-bit -/
  bits : width.bits = 32
  /-- result class is one word -/
  one : spec.ret.ctx.scope.result = .words 1 (spec.scalar.bytes width)

/-- Returning a single-word scalar operand on a 32-bit target produces `ReturnOut`. -/
private theorem emitReturn_word_w32 {width : Width} {spec : WordSext32Ctx width}
    (ready : EmitReturnReady spec.ret)
    (ws : WordReturnScalar spec.ret.ctx spec.op spec.scalar spec.valNat) (extra : WordW32Ok spec) :
    ∃ out : ReturnData width, ReturnOut spec.ret.ctx spec.ret.after spec.ret.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  rw [extra.srcEq] at lowered
  have not64 : spec.ret.ctx.scope.width.bits ≠ 64 := by
    rw [hReady.inv.scopeWidth, extra.bits]
    omega
  have wNot64 : width.bits ≠ 64 := by
    have := extra.bits
    omega
  have hCode : Flat.Stmt.ret [spec.op] = spec.ret.code :=
    (by
        simpa only [emitReturn, extra.one, not64, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, M.pure_ok] using lowered :
        _ ∧ _).1
  have nLtW : spec.valNat < 2 ^ width.bits := by
    refine Nat.lt_of_lt_of_le ws.inRange ?_
    have hSmall := ws.small
    have wb : width.bytes = 4 := by simp [Width.bytes, extra.bits]
    rw [wb] at hSmall
    rw [extra.bits]
    cases hS : spec.scalar <;> simp [hS, Scalar.size, Scalar.bytes, extra.bits] at hSmall ⊢ <;>
      omega
  have sw : spec.scalar.word width spec.valNat = spec.valNat := by
    cases spec.scalar <;> simp [Scalar.word, extra.bits]
  refine
    ⟨⟨_, spec.ret.ctx.fst, 0⟩, Nat.zero_le _, rfl, by
      rw [← hCode]
      exact Ends.ret spec.ret.ctx.fst [spec.op], ?_, hReady.inv⟩
  simp only [Returns, resultRepresents, extra.one, ws.tyEq, ws.valEq, Ty.encode, ws.inRange,
    and_true, ↓reduceIte, List.map_cons, List.map_nil, ws.opWord, sw, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt nLtW, resultWordsFor, wNot64, false_and,
    resultWords_scalar (width := width) ws.small ws.inRange, beq_self_eq_true]

/-- Returning a single-word scalar operand produces `ReturnOut`. -/
private theorem emitReturn_word {width : Width} {inp : EmitReturnIn width} {op : Flat.Operand}
    (ready : EmitReturnReady inp) (hSrc : inp.ctx.src = .word op) :
    ∃ out : ReturnData width, ReturnOut inp.ctx inp.after inp.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  have clsW : ResultClass.ofTy width inp.ctx.scope.resultTy = .ok inp.ctx.scope.result := by
    simpa [hReady.inv.scopeWidth] using hReady.cls
  obtain ⟨noRef, shape⟩ := ofTy_ok clsW
  have holds := hReady.holds
  rw [hSrc] at holds lowered
  obtain ⟨s, n, ws⟩ := wordReturn_scalar noRef holds
  obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width s
  have one : inp.ctx.scope.result = .words 1 (s.bytes width) := by
    have hSmall := ws.small
    rcases shape with ⟨-, zero⟩ | ⟨h, -, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [ws.tyEq] at * <;>
      simp only [Ty.size, Ty.shape] at * <;>
      first
      | exact h
      | omega
  rcases width.valid with bits | bits
  · exact emitReturn_word_w32 (spec := ⟨inp, op, s, n⟩) ready ws ⟨hSrc, bits, one⟩
  · by_cases w32 : s = .i32 ∨ s = .u32
    · exact emitReturn_word_sext32 (spec := ⟨inp, op, s, n⟩) ready ws ⟨hSrc, bits, w32, one⟩
    · have isWF : isWord32 (.scalar s) = false := by
        cases s <;>
          first
          | rfl
          | exact absurd (.inl rfl) w32
          | exact absurd (.inr rfl) w32
      have i32 : s ≠ .i32 := fun h => w32 (.inl h)
      have hCode : Flat.Stmt.ret [op] = inp.code :=
        (by
            simpa only [emitReturn, one, ws.tyEq, isWF, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, M.pure_ok] using lowered :
            _ ∧ _).1
      refine
        ⟨⟨_, inp.ctx.fst, 0⟩, Nat.zero_le _, rfl, by
          rw [← hCode]
          exact Ends.ret inp.ctx.fst [op], ?_, hReady.inv⟩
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

/-- Extra preconditions for returning a memory source into a hidden buffer. This is proof-only
evidence. -/
private structure MemHiddenOk {width : Width} (inp : EmitReturnIn width) (t o : Nat) : Prop where
  /-- source is `.mem t o` -/
  srcEq : inp.ctx.src = .mem t o
  /-- result class is a hidden buffer of the result type's size -/
  hidden : inp.ctx.scope.result = .hidden (inp.ctx.scope.resultTy.size width)
  /-- result type exceeds two machine words -/
  wide : 2 * width.bytes < inp.ctx.scope.resultTy.size width

/-- Returning a memory source into the hidden result buffer produces `ReturnOut`. -/
private theorem emitReturn_mem_hidden {width : Width} {inp : EmitReturnIn width} {t o : Nat}
    (ready : EmitReturnReady inp) (info : MemReturnInfo inp.ctx t o) (extra : MemHiddenOk inp t o) :
    ∃ out : ReturnData width, ReturnOut inp.ctx inp.after inp.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  rw [extra.srcEq] at lowered
  simp only [emitReturn, extra.hidden, copy] at lowered
  obtain ⟨copyCode, a1, h1⟩ := simBind_ok lowered
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 h1.2
  have copied := h1.1
  rw [hReady.inv.scopeWidth] at copied
  have hWide := extra.wide
  have pos : 0 < inp.ctx.scope.resultTy.size width := by omega
  have hb :=
    hiddenBuf_view (ctx := ⟨inp.ctx.run, inp.ctx.scope, inp.ctx.alloc, inp.ctx.st, inp.ctx.fst⟩)
      hReady.inv extra.hidden
  have hiddenSlot : inp.ctx.scope.hiddenSlot ∈ hiddenSlots inp.ctx.scope := by
    simp [hiddenSlots, extra.hidden]
  have hiddenWord := hReady.inv.hidden _ hiddenSlot
  have hiddenBelow := Nat.lt_of_lt_of_le (hReady.inv.allocated.hidden _ hiddenSlot) hReady.below
  have hHidFits : inp.ctx.run.hidden + inp.ctx.scope.resultTy.size width ≤ 2 ^ width.bits := hb.fits
  have hiddenAt :
    (inp.ctx.fst.frame.slots inp.ctx.scope.hiddenSlot).toNat = inp.ctx.run.hidden := by
    rw [hiddenWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : inp.ctx.run.hidden < 2 ^ width.bits)]
  have hApart := hReady.hiddenApart t o extra.srcEq extra.hidden pos
  have hCopy :=
    copyBytes_reaches (ctx := inp.ctx.run.flat) (slots := ⟨t, o, inp.ctx.scope.hiddenSlot, 0⟩)
      (copy :=
      ⟨(inp.ctx.fst.frame.slots t).toNat + o, inp.ctx.run.hidden, inp.ctx.scope.resultTy.size width,
        inp.ctx.fst.mem⟩)
      copied
      { bits := width.valid, srcBelow := info.tBelow, dstBelow := hiddenBelow,
        ok := ⟨info.fitsAddr pos, hb.fits, info.readable, hb.writable, hApart.imp_right Or.inl⟩,
        mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
  obtain ⟨fst2, charged, cOut⟩ :=
    chargedStep_view (req := ⟨inp.ctx.run.flat, copyCode, inp.ctx.fst⟩) hCopy
  have le : inp.ctx.mid.work + charged ≤ a1.work := cOut.workLe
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
    readBytes_writeBytes_self inp.ctx.fst.mem inp.ctx.run.hidden
      (inp.ctx.fst.mem.readBytes ((inp.ctx.fst.frame.slots t).toNat + o)
        (inp.ctx.scope.resultTy.size width))
  rw [readBytes_length] at written
  simp only [Returns, resultRepresents, extra.hidden, info.enc, fresh.mem, ByteCopy.after,
    List.map_cons, List.map_nil, Flat.Operand.eval, fresh.slots _ hiddenBelow, hiddenWord,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inp.ctx.run.hidden < 2 ^ width.bits),
    readBytes_length, written, beq_self_eq_true, Bool.and_self]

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

/-- Inputs for running one `bytesToWord` step while building a return word. This is data. -/
private structure BytesToWordStepIn (width : Width) where
  /-- Flat execution context -/
  flat : Flat.Ctx width.bits
  /-- starting Flat state -/
  fst : Flat.State width.bits
  /-- allocator just before the fresh destination slot -/
  alloc : Alloc
  /-- allocator after `bytesToWord` -/
  allocAfter : Alloc
  /-- lowered `bytesToWord` statement -/
  code : Flat.Stmt
  /-- number of bytes to read -/
  len : Nat
  /-- base address slot -/
  slot : Nat
  /-- byte offset from `slot` -/
  offset : Nat

/-- Outcome of one `bytesToWord` step. This is proof-only evidence. -/
private structure BytesToWordStepOut {width : Width} (step : BytesToWordStepIn width)
    (fstNext : Flat.State width.bits) : Prop where
  /-- code reaches `fstNext` -/
  reach : Reaches step.flat step.code step.fst fstNext
  /-- only slots at or above `step.alloc` change -/
  fresh : OnlyFresh step.alloc step.fst fstNext
  /-- allocator slot counter grew beyond `step.alloc.nextSlot` -/
  slotLt : step.alloc.nextSlot < step.allocAfter.nextSlot
  /-- destination slot holds the little-endian word of the read bytes -/
  wordEq :
    fstNext.frame.slots step.alloc.nextSlot =
      BitVec.ofNat width.bits
        (Layout.bytesToNat
          (step.fst.mem.readBytes ((step.fst.frame.slots step.slot).toNat + step.offset) step.len))

/-- Preconditions for `bytesToWord_step`. This is proof-only evidence. -/
private structure BytesToWordStepOk {width : Width} (step : BytesToWordStepIn width) : Prop where
  /-- `bytesToWord` lowered cleanly -/
  lowered :
    bytesToWord (width.bits / 8) step.len step.slot step.offset step.alloc.nextSlot
        { step.alloc with nextSlot := step.alloc.nextSlot + 1 } =
      .ok (step.code, step.allocAfter)
  /-- base address slot is strictly below `step.alloc.nextSlot` -/
  slotBelow : step.slot < step.alloc.nextSlot
  /-- read length fits in one machine word -/
  small : step.len ≤ width.bytes
  /-- address range fits below `2 ^ bits` -/
  fits : (step.fst.frame.slots step.slot).toNat + step.offset + step.len ≤ 2 ^ width.bits
  /-- bytes in range are readable -/
  readable :
    step.fst.mem.readable ((step.fst.frame.slots step.slot).toNat + step.offset) step.len = true

/-- Running one `bytesToWord` step via `FreshPhase.of_bytesToWord` produces
`BytesToWordStepOut`. -/
private theorem bytesToWord_step {width : Width} {step : BytesToWordStepIn width}
    (ok : BytesToWordStepOk step) : ∃ fstNext, BytesToWordStepOut step fstNext := by
  have hBelow := ok.slotBelow
  obtain ⟨fstNext, r⟩ :=
    FreshPhase.of_bytesToWord (ctx := step.flat) (stF := step.fst) ok.lowered
      { bits := width.valid, srcBelow := Nat.lt_trans hBelow (Nat.lt_succ_self _),
        dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt hBelow, small := ok.small,
        fits := ok.fits, readable := ok.readable }
  have hSlotLt : step.alloc.nextSlot < step.allocAfter.nextSlot := by
    have hNext := r.post.1
    omega
  exact ⟨fstNext, r.reaches, r.fresh, hSlotLt, r.post.2⟩

/-- Extra preconditions for returning a one-word memory source. This is proof-only evidence. -/
private structure MemOneOk {width : Width} (inp : EmitReturnIn width) (t o : Nat) : Prop where
  /-- source is `.mem t o` -/
  srcEq : inp.ctx.src = .mem t o
  /-- result class is one word -/
  words : inp.ctx.scope.result = .words 1 (inp.ctx.scope.resultTy.size width)
  /-- byte size is positive -/
  pos : 0 < inp.ctx.scope.resultTy.size width
  /-- byte size fits in one word -/
  leWord : inp.ctx.scope.resultTy.size width ≤ width.bytes

/-- Preconditions for sign-extending a 4-byte one-word memory return on a 64-bit target. This is
proof-only evidence. -/
private structure MemOneSext32Ok {width : Width} (inp : EmitReturnIn width) (slot offset : Nat)
    (first : Flat.Stmt) (fstNext : Flat.State width.bits) : Prop where
  /-- target is 64-bit -/
  bits64 : width.bits = 64
  /-- result type is 32-bit scalar -/
  isWord32 : inp.ctx.scope.resultTy = .scalar .i32 ∨ inp.ctx.scope.resultTy = .scalar .u32
  /-- result class is one word -/
  words : inp.ctx.scope.result = .words 1 (inp.ctx.scope.resultTy.size width)
  /-- return statement consists of `first`, `sext32`, and `.ret` -/
  codeEq :
    inp.code =
      seqs
        [first, sext32 inp.ctx.mid.nextSlot (.slot inp.ctx.mid.nextSlot),
          .ret [.slot inp.ctx.mid.nextSlot]]
  /-- `first` reaches `fstNext` -/
  reachFirst : Reaches inp.ctx.run.flat first inp.ctx.fst fstNext
  /-- only fresh slots at or above `inp.ctx.mid` changed -/
  freshFirst : OnlyFresh inp.ctx.mid inp.ctx.fst fstNext
  /-- first result slot holds the loaded bytes as a word -/
  wordEq :
    fstNext.frame.slots inp.ctx.mid.nextSlot =
      BitVec.ofNat width.bits
        (Layout.bytesToNat
          (inp.ctx.fst.mem.readBytes ((inp.ctx.fst.frame.slots slot).toNat + offset)
            (min (inp.ctx.scope.resultTy.size width) width.bytes)))

/-- Context for `emitReturn_mem_one_sext32`. This is data. -/
private structure MemOneSext32Ctx (width : Width) where
  /-- return lowering inputs -/
  ret : EmitReturnIn width
  /-- memory address slot -/
  slot : Nat
  /-- byte offset from `slot` -/
  offset : Nat
  /-- first word-load statement -/
  first : Flat.Stmt
  /-- Flat state after `first` -/
  fstNext : Flat.State width.bits

/-- Sign-extending a 4-byte one-word memory return on a 64-bit target produces `ReturnOut`. -/
private theorem emitReturn_mem_one_sext32 {width : Width} {c : MemOneSext32Ctx width}
    (ready : EmitReturnReady c.ret) (info : MemReturnInfo c.ret.ctx c.slot c.offset)
    (extra : MemOneSext32Ok c.ret c.slot c.offset c.first c.fstNext) :
    ∃ out : ReturnData width, ReturnOut c.ret.ctx c.ret.after c.ret.code out := by
  have sz4 : c.ret.ctx.scope.resultTy.size width = 4 := by
    rcases extra.isWord32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
  have wb8 : width.bytes = 8 := by simp [Width.bytes, extra.bits64]
  have lt32 :
    Layout.bytesToNat
        (c.ret.ctx.fst.mem.readBytes ((c.ret.ctx.fst.frame.slots c.slot).toNat + c.offset) 4) <
      2 ^ 32 := by
    simpa [readBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using
      bytesToNat_lt
        (c.ret.ctx.fst.mem.readBytes ((c.ret.ctx.fst.frame.slots c.slot).toNat + c.offset) 4)
  have r1Word := extra.wordEq
  rw [sz4, wb8, show min 4 8 = 4 from rfl] at r1Word
  obtain ⟨retData, hOut⟩ :=
    return_sext32 (spec :=
      ⟨{ c.ret.ctx with fst := c.fstNext }, c.ret.after, .slot c.ret.ctx.mid.nextSlot,
        Layout.bytesToNat
          (c.ret.ctx.fst.mem.readBytes ((c.ret.ctx.fst.frame.slots c.slot).toNat + c.offset) 4),
        c.ret.ctx.fst.mem.readBytes ((c.ret.ctx.fst.frame.slots c.slot).toNat + c.offset) 4⟩)
      ⟨extra.bits64, (extra.freshFirst.mono ready.ready.below).inv ready.ready.inv,
        ready.ready.below, by simpa [sz4] using extra.words, by simpa [sz4] using info.enc, by
        simp [Flat.Operand.eval, r1Word, extra.bits64, Nat.mod_eq_of_lt lt32], by
        simp [resultWordsFor, extra.bits64, extra.isWord32]⟩
  refine ⟨retData, hOut.workLe, hOut.costEq.trans extra.freshFirst.cost, ?_, hOut.returns, hOut.inv⟩
  rw [extra.codeEq]
  exact Ends.seq_normal extra.reachFirst hOut.ends

/-- Context for returning a one-word memory load without 32-to-64 sign extension. This is data. -/
private structure MemOnePlainCtx (width : Width) where
  /-- return execution context -/
  ctx : ReturnCtx width
  /-- allocator after first word load -/
  after : Alloc
  /-- first word load statement -/
  first : Flat.Stmt
  /-- Flat state after first word load -/
  fstNext : Flat.State width.bits
  /-- base address slot -/
  slot : Nat
  /-- base byte offset -/
  offset : Nat

/-- Preconditions for returning a single-word memory load without 32-to-64 sign extension. This is
proof-only evidence. -/
private structure MemOnePlainOk {width : Width} (p : MemOnePlainCtx width) : Prop where
  /-- return readiness holds -/
  ready : ReturnReady p.ctx
  /-- memory return source info holds -/
  info : MemReturnInfo p.ctx p.slot p.offset
  /-- result class is one word -/
  words : p.ctx.scope.result = .words 1 (p.ctx.scope.resultTy.size width)
  /-- no 32-to-64 sign extension applies -/
  noSext :
    ¬(width.bits = 64 ∧ (p.ctx.scope.resultTy = .scalar .i32 ∨ p.ctx.scope.resultTy = .scalar .u32))
  /-- first word load reached `p.fstNext` -/
  step :
    BytesToWordStepOut
      ⟨p.ctx.run.flat, p.ctx.fst, p.ctx.mid, p.after, p.first,
        min (p.ctx.scope.resultTy.size width) width.bytes, p.slot, p.offset⟩
      p.fstNext

/-- A one-word memory return needing no 32-to-64 sign extension produces `ReturnOut`. -/
private theorem emitReturn_mem_one_plain {width : Width} {p : MemOnePlainCtx width}
    (ok : MemOnePlainOk p) :
    ∃ out : ReturnData width,
      ReturnOut p.ctx p.after (p.first.seq (.ret [.slot p.ctx.mid.nextSlot])) out := by
  have ltW :=
    bytesToNat_readBytes_lt_width (width := width) p.ctx.fst.mem
      ((p.ctx.fst.frame.slots p.slot).toNat + p.offset)
      (min (p.ctx.scope.resultTy.size width) width.bytes) (Nat.min_le_right _ _)
  have hNo := ok.noSext
  exact
    ⟨⟨_, p.fstNext, 0⟩, Nat.zero_le _, ok.step.fresh.cost,
      Ends.seq_normal ok.step.reach (Ends.ret p.fstNext _), by
      simp only [Returns, resultRepresents, ok.words, ok.info.enc, resultWordsFor, true_and, hNo,
        ↓reduceIte, (resultWords_read width p.ctx.fst.mem _ _).1, List.map_cons, List.map_nil,
        Flat.Operand.eval, ok.step.wordEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltW,
        beq_self_eq_true],
      (ok.step.fresh.mono ok.ready.below).inv ok.ready.inv⟩

/-- Context for the first `bytesToWord` load of a memory return. This is data. -/
private structure MemFirstStepCtx (width : Width) where
  /-- return execution context -/
  ctx : ReturnCtx width
  /-- base address slot -/
  slot : Nat
  /-- base byte offset -/
  offset : Nat
  /-- lowered word-load statement -/
  first : Flat.Stmt
  /-- allocator after `bytesToWord` -/
  afterLoad : Alloc

/-- Proof obligations for `emitReturn_mem_first_step`. This is proof-only evidence. -/
private structure MemFirstStepIn {width : Width} (f : MemFirstStepCtx width) : Prop where
  /-- return readiness holds -/
  ready : ReturnReady f.ctx
  /-- memory return source info holds -/
  info : MemReturnInfo f.ctx f.slot f.offset
  /-- result type has positive byte size -/
  pos : 0 < f.ctx.scope.resultTy.size width
  /-- `bytesToWord` lowered `f.first` -/
  firstOk :
    bytesToWord f.ctx.scope.width.bytes
        (min (f.ctx.scope.resultTy.size width) f.ctx.scope.width.bytes) f.slot f.offset
        f.ctx.mid.nextSlot { f.ctx.mid with nextSlot := f.ctx.mid.nextSlot + 1 } =
      .ok (f.first, f.afterLoad)

/-- Running the first `bytesToWord` load for a memory return produces `BytesToWordStepOut`. -/
private theorem emitReturn_mem_first_step {width : Width} {f : MemFirstStepCtx width}
    (inp : MemFirstStepIn f) :
    ∃ fst2,
      BytesToWordStepOut
        ⟨f.ctx.run.flat, f.ctx.fst, f.ctx.mid, f.afterLoad, f.first,
          min (f.ctx.scope.resultTy.size width) width.bytes, f.slot, f.offset⟩
        fst2 := by
  have fits := inp.info.fitsAddr inp.pos
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have firstOk' :
    bytesToWord (width.bits / 8) (min (f.ctx.scope.resultTy.size width) width.bytes) f.slot f.offset
        f.ctx.mid.nextSlot { f.ctx.mid with nextSlot := f.ctx.mid.nextSlot + 1 } =
      .ok (f.first, f.afterLoad) := by
    simpa [inp.ready.inv.scopeWidth, wb] using inp.firstOk
  have fitsMin :
    (f.ctx.fst.frame.slots f.slot).toNat + f.offset +
        min (f.ctx.scope.resultTy.size width) width.bytes ≤
      2 ^ width.bits := by
    omega
  exact
    bytesToWord_step (step :=
      ⟨f.ctx.run.flat, f.ctx.fst, f.ctx.mid, f.afterLoad, f.first,
        min (f.ctx.scope.resultTy.size width) width.bytes, f.slot, f.offset⟩)
      ⟨firstOk', inp.info.tBelow, Nat.min_le_right _ _, fitsMin,
        readable_within inp.info.readable (start := 0) (len :=
          min (f.ctx.scope.resultTy.size width) width.bytes) (by omega)⟩

/-- Returning a one-word memory source produces `ReturnOut`. -/
private theorem emitReturn_mem_one {width : Width} {inp : EmitReturnIn width} {t o : Nat}
    (ready : EmitReturnReady inp) (info : MemReturnInfo inp.ctx t o) (extra : MemOneOk inp t o) :
    ∃ out : ReturnData width, ReturnOut inp.ctx inp.after inp.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  rw [extra.srcEq] at lowered
  simp only [emitReturn, extra.words] at lowered
  obtain ⟨r1, a1, h1⟩ := simBind_ok lowered
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨first, a2, h2⟩ := simBind_ok h1.2
  have rest := h2.2
  obtain ⟨fst2, step1⟩ :=
    emitReturn_mem_first_step (f := ⟨inp.ctx, t, o, first, a2⟩) ⟨hReady, info, extra.pos, h2.1⟩
  rcases width.valid with bits | bits
  · have not64 : inp.ctx.scope.width.bits ≠ 64 := by
      rw [hReady.inv.scopeWidth, bits]
      omega
    obtain ⟨hCode, hAft⟩ :
      first.seq (.ret [.slot inp.ctx.mid.nextSlot]) = inp.code ∧ a2 = inp.after := by
      simpa only [not64, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        M.pure_ok] using rest
    rw [← hCode, ← hAft]
    exact
      emitReturn_mem_one_plain (p := ⟨inp.ctx, a2, first, fst2, t, o⟩)
        ⟨hReady, info, extra.words, by simp [bits], step1⟩
  · by_cases w32 : inp.ctx.scope.resultTy = .scalar .i32 ∨ inp.ctx.scope.resultTy = .scalar .u32
    · have isW : isWord32 inp.ctx.scope.resultTy = true := by
        rcases w32 with h | h <;> simp [h, isWord32]
      have hRest :
        first.seq
              ((sext32 inp.ctx.mid.nextSlot (.slot inp.ctx.mid.nextSlot)).seq
                (.ret [.slot inp.ctx.mid.nextSlot])) =
            inp.code ∧
          a2 = inp.after := by
        simpa only [↓reduceIte, hReady.inv.scopeWidth, bits, isW, decide_true, Bool.and_self,
          M.pure_ok] using rest
      exact
        emitReturn_mem_one_sext32 (c := ⟨inp, t, o, first, fst2⟩) ready info
          ⟨bits, w32, extra.words, hRest.1.symm, step1.reach, step1.fresh, step1.wordEq⟩
    · have isWF : isWord32 inp.ctx.scope.resultTy = false := by
        cases hty : inp.ctx.scope.resultTy with
        | scalar s =>
          cases s <;>
            first
            | rfl
            | exact (w32 (.inl hty)).elim
            | exact (w32 (.inr hty)).elim
        | _ => rfl
      obtain ⟨hCode, hAft⟩ :
        first.seq (.ret [.slot inp.ctx.mid.nextSlot]) = inp.code ∧ a2 = inp.after := by
        simpa only [↓reduceIte, isWF, Bool.and_false, Bool.false_eq_true, M.pure_ok] using rest
      rw [← hCode, ← hAft]
      exact
        emitReturn_mem_one_plain (p := ⟨inp.ctx, a2, first, fst2, t, o⟩)
          ⟨hReady, info, extra.words, fun h => w32 h.2, step1⟩

/-- Extra preconditions for returning a two-word memory source. This is proof-only evidence. -/
private structure MemTwoOk {width : Width} (inp : EmitReturnIn width) (t o : Nat) : Prop where
  /-- source is `.mem t o` -/
  srcEq : inp.ctx.src = .mem t o
  /-- result class is two words -/
  words : inp.ctx.scope.result = .words 2 (inp.ctx.scope.resultTy.size width)
  /-- byte size exceeds one machine word -/
  gtWord : width.bytes < inp.ctx.scope.resultTy.size width
  /-- byte size fits in two machine words -/
  leTwo : inp.ctx.scope.resultTy.size width ≤ 2 * width.bytes

/-- Context for assembling the final `ReturnOut` after both `bytesToWord` loads of a two-word
memory return. This is data. -/
private structure MemTwoFinishCtx (width : Width) where
  /-- return execution context -/
  ctx : ReturnCtx width
  /-- allocator after first word load -/
  afterFirst : Alloc
  /-- allocator after second word load -/
  afterSecond : Alloc
  /-- first word load statement -/
  first : Flat.Stmt
  /-- second word load statement -/
  second : Flat.Stmt
  /-- Flat state after first word load -/
  fst2 : Flat.State width.bits
  /-- Flat state after second word load -/
  fst3 : Flat.State width.bits
  /-- base address slot -/
  slot : Nat
  /-- base byte offset -/
  offset : Nat

/-- Proof obligations for `emitReturn_mem_two_finish`. This is proof-only evidence. -/
private structure MemTwoFinishOk {width : Width} (f : MemTwoFinishCtx width) : Prop where
  /-- return readiness holds -/
  ready : ReturnReady f.ctx
  /-- memory return source info holds -/
  info : MemReturnInfo f.ctx f.slot f.offset
  /-- result class is two words -/
  words : f.ctx.scope.result = .words 2 (f.ctx.scope.resultTy.size width)
  /-- byte size exceeds one machine word -/
  gtWord : width.bytes < f.ctx.scope.resultTy.size width
  /-- byte size fits in two machine words -/
  leTwo : f.ctx.scope.resultTy.size width ≤ 2 * width.bytes
  /-- first word load outcome -/
  step1 :
    BytesToWordStepOut
      ⟨f.ctx.run.flat, f.ctx.fst, f.ctx.mid, f.afterFirst, f.first,
        min (f.ctx.scope.resultTy.size width) width.bytes, f.slot, f.offset⟩
      f.fst2
  /-- second word load outcome -/
  step2 :
    BytesToWordStepOut
      ⟨f.ctx.run.flat, f.fst2, f.afterFirst, f.afterSecond, f.second,
        f.ctx.scope.resultTy.size width - width.bytes, f.slot, f.offset + width.bytes⟩
      f.fst3

/-- The two `bytesToWord` steps of a two-word memory return assemble into `ReturnOut`. -/
private theorem emitReturn_mem_two_finish {width : Width} {f : MemTwoFinishCtx width}
    (ok : MemTwoFinishOk f) :
    ∃ out : ReturnData width,
      ReturnOut f.ctx f.afterSecond
        (seqs [f.first, f.second, .ret [.slot f.ctx.mid.nextSlot, .slot f.afterFirst.nextSlot]])
        out := by
  have hGt := ok.gtWord
  have hLe := ok.leTwo
  have hSlotLt : f.ctx.mid.nextSlot < f.afterFirst.nextSlot := ok.step1.slotLt
  have tSame : f.fst2.frame.slots f.slot = f.ctx.fst.frame.slots f.slot :=
    ok.step1.fresh.slots f.slot ok.info.tBelow
  have lt1 :=
    bytesToNat_readBytes_lt_width (width := width) f.ctx.fst.mem
      ((f.ctx.fst.frame.slots f.slot).toNat + f.offset) width.bytes (Nat.le_refl _)
  have lt2 :=
    bytesToNat_readBytes_lt_width (width := width) f.ctx.fst.mem
      ((f.ctx.fst.frame.slots f.slot).toNat + (f.offset + width.bytes))
      (f.ctx.scope.resultTy.size width - width.bytes) (by omega)
  exact
    ⟨⟨_, f.fst3, 0⟩, Nat.zero_le _, ok.step2.fresh.cost.trans ok.step1.fresh.cost,
      Ends.seqs_cons ok.step1.reach (Ends.seqs_cons ok.step2.reach (Ends.ret f.fst3 _)), by
      simp only [Returns, resultRepresents, ok.words, ok.info.enc, ok.step1.fresh.mem,
        resultWordsFor, show (2 : Nat) ≠ 1 by omega, false_and, and_false, ↓reduceIte,
        (resultWords_read width f.ctx.fst.mem _ _).2,
        show min (f.ctx.scope.resultTy.size width) width.bytes = width.bytes by omega,
        List.map_cons, List.map_nil,
        show
            min (f.ctx.scope.resultTy.size width - width.bytes) width.bytes =
              f.ctx.scope.resultTy.size width - width.bytes
            by omega,
        Flat.Operand.eval, ok.step2.fresh.slots f.ctx.mid.nextSlot hSlotLt, ok.step1.wordEq,
        ok.step2.wordEq, tSame, Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt1,
        Nat.mod_eq_of_lt lt2, beq_self_eq_true],
      ((ok.step1.fresh.trans (ok.step2.fresh.mono (Nat.le_of_lt hSlotLt))).mono ok.ready.below).inv
        ok.ready.inv⟩

/-- Returning a two-word memory source produces `ReturnOut`. -/
private theorem emitReturn_mem_two {width : Width} {inp : EmitReturnIn width} {t o : Nat}
    (ready : EmitReturnReady inp) (info : MemReturnInfo inp.ctx t o) (extra : MemTwoOk inp t o) :
    ∃ out : ReturnData width, ReturnOut inp.ctx inp.after inp.code out := by
  have hReady := ready.ready
  have lowered := ready.lowered
  have hGt := extra.gtWord
  have hLe := extra.leTwo
  rw [extra.srcEq] at lowered
  simp only [emitReturn, extra.words] at lowered
  obtain ⟨r1, a1, h1⟩ := simBind_ok lowered
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨first, afterFirst, h2⟩ := simBind_ok h1.2
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at h2
  obtain ⟨r2, a3, h3⟩ := simBind_ok h2.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h3.1
  obtain ⟨second, afterSecond, h4⟩ := simBind_ok h3.2
  obtain ⟨hCode, hAft⟩ := M.pure_ok.1 h4.2
  have fits := info.fitsAddr (by omega)
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have wbPos : 0 < width.bytes := by rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨fst2, step1⟩ :=
    emitReturn_mem_first_step (f := ⟨inp.ctx, t, o, first, afterFirst⟩)
      ⟨hReady, info, show 0 < inp.ctx.scope.resultTy.size width by omega, h2.1⟩
  have tSame : fst2.frame.slots t = inp.ctx.fst.frame.slots t := step1.fresh.slots t info.tBelow
  have secondOk' :
    bytesToWord (width.bits / 8) (inp.ctx.scope.resultTy.size width - width.bytes) t
        (o + width.bytes) afterFirst.nextSlot
        { afterFirst with nextSlot := afterFirst.nextSlot + 1 } =
      .ok (second, afterSecond) := by
    simpa [hReady.inv.scopeWidth, wb] using h4.1
  have hSlotLt : inp.ctx.mid.nextSlot < afterFirst.nextSlot := step1.slotLt
  have fitsSecond :
    (fst2.frame.slots t).toNat + (o + width.bytes) +
        (inp.ctx.scope.resultTy.size width - width.bytes) ≤
      2 ^ width.bits := by
    rw [tSame]
    omega
  have secondSmall : inp.ctx.scope.resultTy.size width - width.bytes ≤ width.bytes := by omega
  have secondRead :
    fst2.mem.readable ((fst2.frame.slots t).toNat + (o + width.bytes))
        (inp.ctx.scope.resultTy.size width - width.bytes) =
      true := by
    rw [tSame, step1.fresh.mem, ← Nat.add_assoc]
    exact readable_within info.readable (by omega)
  obtain ⟨fst3, step2⟩ :=
    bytesToWord_step (step :=
      ⟨inp.ctx.run.flat, fst2, afterFirst, afterSecond, second,
        inp.ctx.scope.resultTy.size width - width.bytes, t, o + width.bytes⟩)
      ⟨secondOk', Nat.lt_trans info.tBelow hSlotLt, secondSmall, fitsSecond, secondRead⟩
  rw [← hCode, ← hAft]
  exact
    emitReturn_mem_two_finish (f :=
      ⟨inp.ctx, afterFirst, afterSecond, first, second, fst2, fst3, t, o⟩)
      ⟨hReady, info, extra.words, hGt, hLe, step1, step2⟩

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
  | wide lo hi => exact emitReturn_wide (inp := ⟨c, after, code⟩) ⟨ready, lowered⟩ hSrc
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
  | word op => exact emitReturn_word (inp := ⟨c, after, code⟩) ⟨ready, lowered⟩ hSrc
  | mem t o =>
    have holds := ready.holds
    rw [hSrc] at holds
    obtain ⟨bytes, mv⟩ :=
      srcAt_mem_view (env := ⟨homeIn c.run c.scope, c.fst, c.scope.resultTy, c.val⟩) (slot := t)
        (off := o) holds
    have enc := mv.encoded
    have fitsAddr := mv.fits
    have readable := mv.readable
    have read := mv.readMem
    have len := Ty.encodeIn_length width _ _ c.val bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← read, len] at enc
    rw [len] at fitsAddr readable
    have info : MemReturnInfo c t o :=
      ⟨enc, fitsAddr, readable, ready.srcBelow t (by simp [hSrc, srcSlots])⟩
    rcases shape with ⟨hNone, zero⟩ | ⟨hW1, pos, le⟩ | ⟨hW2, gt, le⟩ | ⟨hHid, gt⟩
    · rw [hSrc] at lowered
      simp only [emitReturn, hNone, M.pure_ok] at lowered
      rw [← lowered.1]
      exact
        ⟨⟨[], c.fst, 0⟩, Nat.zero_le _, rfl, Ends.ret c.fst [], by
          simp [Returns, resultRepresents, hNone, enc, zero, Memory.readBytes], ready.inv⟩
    · exact emitReturn_mem_one (inp := ⟨c, after, code⟩) ⟨ready, lowered⟩ info ⟨hSrc, hW1, pos, le⟩
    · exact emitReturn_mem_two (inp := ⟨c, after, code⟩) ⟨ready, lowered⟩ info ⟨hSrc, hW2, gt, le⟩
    · exact emitReturn_mem_hidden (inp := ⟨c, after, code⟩) ⟨ready, lowered⟩ info ⟨hSrc, hHid, gt⟩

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

/-- Data witness of a memory cell returned by `AtomFound.memCell`. This is data. -/
private structure MemCellData where
  /-- index in `cellsOf` -/
  idx : Nat
  /-- memory cell descriptor -/
  cell : Cell
  /-- base address of the cell -/
  base : Nat

/-- View of a memory cell returned by `AtomFound.memCell`. This is proof-only evidence. -/
private structure MemCellView {width : Width} (a : AtomReturnCtx width) (t o : Nat)
    (data : MemCellData) : Prop where
  /-- cell appears at `data.idx` -/
  cellAt : (cellsOf a.run a.scope)[data.idx]? = some data.cell
  /-- cell type matches scope result type -/
  cellTy : data.cell.ty = a.scope.resultTy
  /-- cell lives in memory at `data.base` -/
  cellPlace : data.cell.place = .mem data.base
  /-- address matches `data.base` when size is positive -/
  atBase : 0 < a.scope.resultTy.size width → (a.fstAfter.frame.slots t).toNat + o = data.base

/-- `AtomFound.memCell` yields a named `MemCellView`. -/
private theorem memCell_view {width : Width} {a : AtomReturnCtx width} {t o : Nat}
    (found :
      AtomFound a.run a.scope a.alloc a.mid a.code a.fstBefore a.fstAfter a.scope.resultTy a.val
        a.src)
    (hs : a.src = .mem t o) : ∃ data : MemCellData, MemCellView a t o data := by
  obtain ⟨idx, cell, hCell⟩ := found.memCell t o hs
  obtain ⟨base, hProps⟩ := hCell
  exact ⟨⟨idx, cell, base⟩, by constructor <;> grind⟩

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
    obtain ⟨data, v⟩ := memCell_view inp.found hs
    have hb :=
      hiddenBuf_view (ctx := ⟨a.run, a.scope, a.alloc, a.st, a.fstAfter⟩)
        (inp.found.fresh.inv inp.inv) hr
    have disjoint :=
      hb.apart data.cell (List.mem_of_getElem? v.cellAt)
        ⟨data.base, a.scope.resultTy.size width, data.cell.writable⟩
        (by simp [Cell.span, v.cellPlace, v.cellTy])
    rw [← v.atBase pos] at disjoint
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
    obtain ⟨n1, a1, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨n2, a2, h2⟩ := simBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h2.2
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc, Lower.Ty.isWide, hw]⟩
    simpa [Nat.add_assoc] using
      HomeShape.wide (width := width) (ty := .scalar s) (alloc := a) (by simp [Lower.Ty.isWide, hw])
  · simp only [hw, ↓reduceIte] at h
    obtain ⟨n1, a1, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h1.2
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
    obtain ⟨n1, a1, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h1.2
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.slot a.nextSlot, .slot rfl rfl, by simp [TempSrc]⟩
  | slice _ _ =>
    simp only [tempFor] at h
    obtain ⟨n1, a1, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨n2, a2, h2⟩ := simBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h2.2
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
    obtain ⟨t, a2, h2⟩ := simBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h2.2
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

/-- Inputs for `resultRepresents_words`. This is data. -/
private structure ResultRepQuery where
  /-- target machine width -/
  width : Width
  /-- result ABI class -/
  cls : ResultClass
  /-- result Core type -/
  ty : Ty
  /-- returned Core value -/
  val : Val
  /-- hidden pointer word -/
  hiddenWord : Nat
  /-- all argument words -/
  words : List Nat
  /-- returned result words -/
  results : List Nat
  /-- post-call memory -/
  mem : Memory

/-- Only the first result word of a call, the hidden pointer when there is one, counts for
whether its results represent a value. -/
private theorem resultRepresents_words (query : ResultRepQuery)
    (head : ∀ b, query.cls = .hidden b → query.words.head? = some query.hiddenWord) :
    resultRepresents query.width query.cls query.ty query.val query.words query.results query.mem =
      resultRepresents query.width query.cls query.ty query.val [query.hiddenWord] query.results
        query.mem := by
  cases hCls : query.cls with
  | hidden
    b =>
    obtain ⟨tail, hWords⟩ : ∃ tail, query.words = query.hiddenWord :: tail := by
      cases hw : query.words with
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
    cases Ty.encode query.width query.ty query.val <;> rfl
  | _ => rfl

/-- Context for one step of `finals_represent`. This is data. -/
private structure FinalsStepCtx (width : Width) where
  /-- pre-call memory -/
  mem : Memory
  /-- home map for encoding -/
  homeOf : Path → Option PathHome
  /-- final Flat state -/
  fst : Flat.State width.bits
  /-- final Core state -/
  st : State

/-- One exclusive `.ref` or `.slice` target step of `finals_represent`. This is data. -/
private structure FinalsExclusiveIn (width : Width) where
  /-- step context -/
  ctx : FinalsStepCtx width
  /-- target memory span -/
  span : Span
  /-- entry value originally held by the target -/
  origVal : Val
  /-- Flat cell for the target -/
  cell : Cell
  /-- final Core value -/
  val : Val

/-- One exclusive `.ref` or `.slice` head step of `finals_represent`. -/
private theorem finals_represent_exclusive {width : Width} {inp : FinalsExclusiveIn width}
    (headOk : TargetOk width inp.ctx.mem inp.cell inp.span inp.origVal)
    (hold : Holds width inp.ctx.homeOf inp.ctx.fst inp.cell inp.val) :
    ∃ bytes,
      Ty.encode width inp.cell.ty inp.val = some bytes ∧
        inp.ctx.fst.mem.readBytes inp.span.addr bytes.length = bytes := by
  unfold Holds at hold
  rw [headOk.place] at hold
  obtain ⟨bytes, enc, read⟩ := hold
  rw [Ty.encodeIn_eq width inp.ctx.homeOf _ headOk.noRef] at enc
  exact ⟨bytes, enc, read⟩

/-- Context for one exclusive reference head step of `finals_represent`. This is data. -/
private structure FinalsRefStepIn (width : Width) where
  /-- step context -/
  ctx : FinalsStepCtx width
  /-- target type -/
  target : Ty
  /-- original entry value -/
  origVal : Val
  /-- target memory span -/
  span : Span
  /-- final Core value at the target cell -/
  val : Val
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining spans -/
  restSpans : List Span
  /-- remaining final values -/
  restFinals : List Val

/-- One exclusive `.ref` head step of `finals_represent`. -/
private theorem finals_represent_ref_head {width : Width} {inp : FinalsRefStepIn width}
    (headOk :
      TargetOk width inp.ctx.mem ⟨inp.target, .mem inp.span.addr, inp.span.exclusive⟩ inp.span
        inp.origVal)
    (hold :
      Holds width inp.ctx.homeOf inp.ctx.fst ⟨inp.target, .mem inp.span.addr, inp.span.exclusive⟩
        inp.val)
    (tailOk : finalsRepresent width inp.ctx.fst.mem inp.tys inp.restSpans inp.restFinals = true) :
    finalsRepresent width inp.ctx.fst.mem (.ref true inp.target :: inp.tys)
        (inp.span :: inp.restSpans) (inp.val :: inp.restFinals) =
      true := by
  obtain ⟨bytes, enc, read⟩ :=
    finals_represent_exclusive (inp := ⟨inp.ctx, inp.span, inp.origVal, _, inp.val⟩) headOk hold
  simp [finalsRepresent, enc, read, tailOk]

/-- Context for one exclusive slice head step of `finals_represent`. This is data. -/
private structure FinalsSliceStepIn (width : Width) where
  /-- step context -/
  ctx : FinalsStepCtx width
  /-- slice element type -/
  elem : Ty
  /-- original slice elements -/
  elems : List Val
  /-- target memory span -/
  span : Span
  /-- final Core value at the target cell -/
  val : Val
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining spans -/
  restSpans : List Span
  /-- remaining final values -/
  restFinals : List Val

/-- One exclusive `.slice` head step of `finals_represent`. -/
private theorem finals_represent_slice_head {width : Width} {inp : FinalsSliceStepIn width}
    (headOk :
      TargetOk width inp.ctx.mem
        ⟨.arr inp.elem inp.elems.length, .mem inp.span.addr, inp.span.exclusive⟩ inp.span
        (.agg inp.elems))
    (hold :
      Holds width inp.ctx.homeOf inp.ctx.fst
        ⟨.arr inp.elem inp.elems.length, .mem inp.span.addr, inp.span.exclusive⟩ inp.val)
    (tailOk : finalsRepresent width inp.ctx.fst.mem inp.tys inp.restSpans inp.restFinals = true) :
    finalsRepresent width inp.ctx.fst.mem (.slice true inp.elem :: inp.tys)
        (inp.span :: inp.restSpans) (inp.val :: inp.restFinals) =
      true := by
  obtain ⟨bytes, enc, read⟩ :=
    finals_represent_exclusive (inp := ⟨inp.ctx, inp.span, .agg inp.elems, _, inp.val⟩) headOk hold
  dsimp only at enc read
  obtain ⟨elems', hVal⟩ : ∃ elems', inp.val = .agg elems' := by
    cases hVal : inp.val <;> rw [hVal] at enc <;> simp only [Ty.encode, reduceCtorEq] at enc
    exact ⟨_, rfl⟩
  rw [hVal] at enc ⊢
  obtain ⟨len, -⟩ : _ ∧ _ := by simpa [Ty.encode] using enc
  simp [finalsRepresent, len, enc, read, tailOk]

/-- Proof obligations for dispatching a by-reference parameter (reference or slice) in
`finals_represent`. This is proof-only evidence. -/
private structure FinalsDispatchIn {width : Width} (ctx : FinalsStepCtx width) (paramTy : Ty)
    (cell : Cell) (span : Span) (origVal val : Val) (tys : List Ty) (restSpans : List Span)
    (next : Nat) (finals : List Val) : Prop where
  /-- target span holds `origVal` -/
  targetOk : TargetOk width ctx.mem cell span origVal
  /-- final cell value at `next + 0` is `val` -/
  cellEq : ctx.st.cellAt (next + 0) = some val
  /-- target cell holds `val` in the Flat state -/
  holds : Holds width ctx.homeOf ctx.fst cell val
  /-- `finalValues` evaluates to `finals` -/
  values : finalValues ctx.st (paramTy :: tys) next = some finals
  /-- inductive hypothesis for the remaining parameters -/
  rest :
    ∀ finals',
      finalValues ctx.st tys (next + 1) = some finals' →
        finalsRepresent width ctx.fst.mem tys restSpans finals' = true

/-- Reference-case dispatch for `finals_represent`, handling shared and exclusive references. -/
private theorem finals_represent_ref_step {width : Width} {inp : FinalsRefStepIn width} {ex : Bool}
    {next : Nat} {finals : List Val}
    (step :
      FinalsDispatchIn inp.ctx (.ref ex inp.target)
        ⟨inp.target, .mem inp.span.addr, inp.span.exclusive⟩ inp.span inp.origVal inp.val inp.tys
        inp.restSpans next finals) :
    finalsRepresent width inp.ctx.fst.mem (.ref ex inp.target :: inp.tys)
        (inp.span :: inp.restSpans) finals =
      true := by
  have values := step.values
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
  cases ex with
  | false => simpa [finalsRepresent] using step.rest finals values
  | true =>
    have hw := step.cellEq
    rw [Nat.add_zero] at hw
    simp only [↓reduceIte, hw] at values
    cases hr : finalValues inp.ctx.st inp.tys (next + 1) <;>
      simp only [hr, reduceCtorEq, Option.some.injEq] at values
    rename_i finals'
    subst values
    exact
      finals_represent_ref_head (inp := { inp with restFinals := finals' }) step.targetOk step.holds
        (step.rest finals' hr)

/-- Slice-case dispatch for `finals_represent`, handling shared and exclusive slices. -/
private theorem finals_represent_slice_step {width : Width} {inp : FinalsSliceStepIn width}
    {ex : Bool} {next : Nat} {finals : List Val}
    (step :
      FinalsDispatchIn inp.ctx (.slice ex inp.elem)
        ⟨.arr inp.elem inp.elems.length, .mem inp.span.addr, inp.span.exclusive⟩ inp.span
        (.agg inp.elems) inp.val inp.tys inp.restSpans next finals) :
    finalsRepresent width inp.ctx.fst.mem (.slice ex inp.elem :: inp.tys)
        (inp.span :: inp.restSpans) finals =
      true := by
  have values := step.values
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
  cases ex with
  | false => simpa [finalsRepresent] using step.rest finals values
  | true =>
    have hw := step.cellEq
    rw [Nat.add_zero] at hw
    simp only [↓reduceIte, hw] at values
    cases hr : finalValues inp.ctx.st inp.tys (next + 1) <;>
      simp only [hr, reduceCtorEq, Option.some.injEq] at values
    rename_i finals'
    subst values
    exact
      finals_represent_slice_head (inp := { inp with restFinals := finals' }) step.targetOk
        step.holds (step.rest finals' hr)

/-- The final values of the exclusive references and slices are what the targets' cells hold,
whose bytes are their encodings. -/
private theorem finals_represent {width : Width} {ctx : FinalsStepCtx width} :
    ∀ {tys : List Ty} {vals : List Val} {spans : List Span} {next next' : Nat} {en : EntryCells}
      {finals : List Val},
      entryCells tys vals next' = some en →
        TargetsOk width ctx.mem (targetCells tys vals spans) spans en.targets →
        (∀ k c,
          (targetCells tys vals spans)[k]? = some c →
            ∃ v, ctx.st.cellAt (next + k) = some v ∧ Holds width ctx.homeOf ctx.fst c v) →
        finalValues ctx.st tys next = some finals →
        ∀ extra, finalsRepresent width ctx.fst.mem tys (spans ++ extra) finals = true
  | [], [], spans, _, _, _, finals, _, targets, _, values, extra => by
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
        finals_represent_ref_step (inp := ⟨ctx, target, v, s, w, tys, spans ++ extra, []⟩)
          ⟨targets.1, hw, hold, values, fun finals' hr =>
            finals_represent (ctx := ctx) (next := next + 1) laterOk targets.2
              (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) hr
              extra⟩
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
        finals_represent_slice_step (inp := ⟨ctx, elem, elems, s, w, tys, spans ++ extra, []⟩)
          ⟨targets.1, hw, hold, values, fun finals' hr =>
            finals_represent (ctx := ctx) (next := next + 1) laterOk targets.2
              (fun k c h => by simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h) hr
              extra⟩
  | .unit :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values, extra |
    .scalar _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held, values,
    extra | .arr _ _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets, held,
    values, extra | .struct _ _ :: tys, v :: vals, spans, next, next', en, finals, entry, targets,
    held, values, extra | .enum _ _ :: tys, v :: vals, spans, next, next', en, finals, entry,
    targets, held, values, extra | .slots _ _ :: tys, v :: vals, spans, next, next', en, finals,
    entry, targets, held, values, extra => by
    obtain ⟨later, laterOk, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [entryCells] using entry)
    simp only [finalValues, Ty.isByRef, targetCells] at values targets held
    simpa [finalsRepresent] using finals_represent (ctx := ctx) laterOk targets held values extra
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

/-- Inputs for zero-initializing a function's result temporary. This is data. -/
private structure FnInitDestIn (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- parameter variable bindings -/
  vars : List Var
  /-- allocator before `tempFor` -/
  afterParams : Alloc
  /-- allocator after `tempFor` -/
  afterTemp : Alloc
  /-- Flat state after temporary address setup -/
  fstQ : Flat.State width.bits
  /-- allocated temporary home -/
  home : Home
  /-- temporary destination -/
  dest : Dest
  /-- temporary source -/
  src : Src

/-- Outcome of zero-initializing a function's result temporary. This is proof-only evidence. -/
private structure FnInitDestOut {width : Width} (inp : FnInitDestIn width)
    (fst2 : Flat.State width.bits) : Prop where
  /-- zero-initialization reaches `fst2` -/
  reach :
    Reaches inp.entry.flat
      (match inp.dest with
      | .slot n => .mov n (.imm 0)
      | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
      | _ => .skip)
      inp.fstQ fst2
  /-- only slots at or above `inp.afterParams` change -/
  fresh : OnlyFresh inp.afterParams inp.fstQ fst2
  /-- slots read by `inp.dest` are unchanged -/
  kept : ∀ n ∈ destReads inp.dest, fst2.frame.slots n = inp.fstQ.frame.slots n

/-- Zero-initializing a slot or pair temporary runs as a `FreshPhase`, changing only fresh slots
and keeping `destReads`. -/
private theorem fn_init_dest {width : Width} {inp : FnInitDestIn width}
    (srcIs : TempSrc width inp.entry.fn.sig.result inp.dest inp.src)
    (temp :
      LetHome inp.entry.run { inp.entry.scope with vars := inp.vars } inp.afterParams inp.afterTemp
        ⟨inp.entry.fn.sig.result, inp.home, true⟩ inp.dest inp.fstQ) :
    ∃ fst2, FnInitDestOut inp fst2 := by
  have hPh :
    FreshPhase inp.entry.flat inp.afterParams inp.afterParams
      (match inp.dest with
      | .slot n => .mov n (.imm 0)
      | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
      | _ => .skip)
      inp.fstQ
      (fun fst2 => ∀ n ∈ destReads inp.dest, fst2.frame.slots n = inp.fstQ.frame.slots n) := by
    rcases srcIs with ⟨hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, _, hD, -⟩ | ⟨t, hD, -⟩
    · rw [hD]
      exact FreshPhase.skip fun _ _ => rfl
    · have hSlots := temp.slotsAbove
      rw [hD] at hSlots ⊢
      exact
        FreshPhase.of_mov (hSlots n (by simp [destSlots])) (Alloc.Grows.refl _)
          (by simp [destReads])
    · have hSlots := temp.slotsAbove
      rw [hD] at hSlots ⊢
      exact
        (FreshPhase.of_mov (dst := n) (src := .imm 0) (post := fun _ => True)
              (hSlots n (by simp [destSlots])) (Alloc.Grows.refl _) trivial).seq
          fun _ _ _ =>
          FreshPhase.of_mov (hSlots (n + 1) (by simp [destSlots])) (Alloc.Grows.refl _)
            (by simp [destReads])
    · have hSlots := temp.slotsAbove
      rw [hD] at hSlots ⊢
      exact
        (FreshPhase.of_mov (dst := n) (src := .imm 0) (post := fun _ => True)
              (hSlots n (by simp [destSlots])) (Alloc.Grows.refl _) trivial).seq
          fun _ _ _ =>
          FreshPhase.of_mov (hSlots (n + 1) (by simp [destSlots])) (Alloc.Grows.refl _)
            (by simp [destReads])
    · rw [hD]
      exact FreshPhase.skip fun _ _ => rfl
  obtain ⟨fst2, r⟩ := hPh
  exact ⟨fst2, r.reaches, r.fresh, r.post⟩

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

/-- Context for converting a body `Finish` into a function return. This is data. -/
private structure FnBodyRetCtx (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- unpacked lowered function -/
  lowered : FnLowered
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Core evaluation outcome of the body -/
  out : Core.Outcome
  /-- Core return value -/
  result : Val
  /-- Flat state at body entry -/
  fstStart : Flat.State width.bits
  /-- fuel used to run the body -/
  fuel : Nat

/-- Post-body return outcome combining normal fallthrough and explicit `return`. This is
proof-only evidence. -/
private structure FnBodyRetOut {width : Width} (c : FnBodyRetCtx width) (data : ReturnData width) :
    Prop where
  /-- work charged stays within `c.entry.flatFn.work` -/
  workLe : data.charged ≤ c.entry.flatFn.work
  /-- body followed by `retCode` ends with `.ret data.vals` -/
  ends :
    Ends c.entry.flat (seqs [c.lowered.bodyCode, c.lowered.retCode]) c.fstStart
      (.ret data.vals { data.fstOut with cost := data.fstOut.cost + data.charged })
  /-- returned words and memory represent `c.result` -/
  returns :
    Returns c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse } c.result
      data.vals data.fstOut.mem
  /-- state invariant holds at `data.fstOut` -/
  inv :
    Inv c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse } c.lowered.afterTemp
      c.out.state data.fstOut

/-- Proof obligations for converting a body `Finish` into `FnBodyRetOut`. This is proof-only
evidence. -/
private structure FnBodyRetIn {width : Width} (c : FnBodyRetCtx width) : Prop where
  /-- function lowering obligations -/
  lOk : FnLoweredOk width c.entry.fn c.entry.conv c.entry.flatFn c.lowered
  /-- body simulation finished -/
  finish :
    Finish c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse }
      c.lowered.afterTemp c.tyBody c.lowered.dest c.fstStart c.out
      (Flat.exec c.entry.flat c.fuel c.lowered.bodyCode c.fstStart)
  /-- normal body type equals `c.entry.fn.sig.result` -/
  tyIs : ∀ t, c.tyBody = some t → t = c.entry.fn.sig.result
  /-- `c.out.signal` yields `c.result` -/
  sigResult : c.out.signal.result = some c.result
  /-- `c.lowered.dest` is valid in `c.fstStart` -/
  destOk2 :
    DestOk c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse }
      c.lowered.afterTemp c.fstStart c.entry.fn.sig.result c.lowered.dest
  /-- temporary source matches destination -/
  srcIs : TempSrc width c.entry.fn.sig.result c.lowered.dest c.lowered.src
  /-- `.none` destination implies `Unit` result type -/
  noneUnit : c.lowered.dest = .none → c.entry.fn.sig.result = .unit
  /-- result class matches result type -/
  resCls : ResultClass.ofTy width c.entry.fn.sig.result = .ok c.entry.conv.result
  /-- `c.lowered.afterTemp.dataMax` fits in `c.entry.run.dataBytes` -/
  fitsTemp : c.lowered.afterTemp.dataMax ≤ c.entry.run.dataBytes
  /-- `c.lowered.afterTemp.nextSlot ≤ c.lowered.afterBody.nextSlot` -/
  g3Slots : c.lowered.afterTemp.nextSlot ≤ c.lowered.afterBody.nextSlot

/-- A body's `Finish` yields `FnBodyRetOut` via `emitReturn` on normal fallthrough or directly on
`.ret`. -/
private theorem fn_body_return {width : Width} {c : FnBodyRetCtx width} (inp : FnBodyRetIn c) :
    ∃ data : ReturnData width, FnBodyRetOut c data := by
  have finish := inp.finish
  cases hx : Flat.exec c.entry.flat c.fuel c.lowered.bodyCode c.fstStart <;> rw [hx] at finish
  case normal fstB =>
    obtain ⟨keeps, sig⟩ := finish
    cases hs : c.out.signal with
    | normal v =>
      rw [hs] at sig
      have hRes := inp.sigResult
      obtain rfl : v = c.result := by simpa [hs, Signal.result] using hRes
      obtain ⟨tyInfo, invB, holdsB⟩ := sig
      obtain ⟨t, ht, unitOk⟩ := tyInfo
      obtain rfl := inp.tyIs t ht
      obtain ⟨retData, hOut⟩ :=
        emitReturn_ends (c :=
          ⟨c.entry.run, { c.entry.scope with vars := c.lowered.params.vars.reverse },
            c.lowered.afterTemp, c.lowered.afterBody, c.out.state, fstB, c.lowered.src, c.result⟩)
          (tempReady
            ⟨⟨invB, inp.destOk2.reframe (keeps.reads inp.destOk2), inp.fitsTemp⟩, inp.srcIs,
              fun h => ⟨inp.noneUnit h, unitOk (inp.noneUnit h)⟩, fun cell hc =>
              holdsB _ cell ht hc⟩
            inp.resCls inp.g3Slots)
          inp.lOk.retOk
      have workEq : c.lowered.afterRet.work = c.entry.flatFn.work :=
        congrArg Flat.Fn.work inp.lOk.fnEq
      exact
        ⟨retData, by simpa [workEq] using hOut.workLe, Ends.seqs_cons ⟨c.fuel, hx⟩ hOut.ends,
          hOut.returns, hOut.inv⟩
    | _ =>
      rw [hs] at sig
      exact sig.elim
  case branch d fstB =>
    obtain ⟨_, hSig, _⟩ := finish
    have hRes := inp.sigResult
    rcases hSig with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Signal.result] at hRes
  case ret vals' fstF =>
    obtain ⟨v, hs, hRet⟩ := finish
    have hRes := inp.sigResult
    obtain rfl : v = c.result := by simpa [hs, Signal.result] using hRes
    exact
      ⟨⟨vals', fstF, 0⟩, Nat.zero_le _,
        Ends.seqs_stop (ys := [c.lowered.retCode]) ⟨by simp, c.fuel, hx⟩ (by simp), hRet.1, hRet.2⟩
  all_goals exact finish.elim

/-- Data for assembling the final `Runs` and `Represents` witnesses of `fn_sim`. This is data. -/
private structure FnRealisesIn (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- unpacked lowered function -/
  lowered : FnLowered
  /-- entry Core cells -/
  cells : EntryCells
  /-- Core evaluation outcome -/
  out : Core.Outcome
  /-- Core return value -/
  result : Val
  /-- final values of mutable parameters -/
  finals : List Val
  /-- returned data from the body -/
  retData : ReturnData width
  /-- fuel used to run the lowered function body -/
  fuelAll : Nat

/-- Proof obligations for `fn_sim_realises`. This is proof-only evidence. -/
private structure FnRealisesReady {width : Width} (inp : FnRealisesIn width) : Prop where
  /-- entry obligations hold -/
  ok : inp.entry.Ok
  /-- function-level premises -/
  premises :
    Premises width inp.entry.core inp.entry.flat inp.entry.fn inp.entry.flatFn inp.entry.dataAddr
      inp.entry.free
  /-- lowering obligations -/
  lOk : FnLoweredOk width inp.entry.fn inp.entry.conv inp.entry.flatFn inp.lowered
  /-- entry cells match parameters and values -/
  hen : entryCells inp.entry.fn.sig.params inp.entry.vals 0 = some inp.cells
  /-- Core body evaluated to `inp.out` -/
  evalBody :
    inp.entry.fn.body.eval inp.entry.core
        ⟨inp.cells.params.reverse ++ inp.cells.targets.reverse, inp.entry.world, 0⟩ =
      some inp.out
  /-- final values of mutable parameters match `inp.finals` -/
  finalsOk : finalValues inp.out.state inp.entry.fn.sig.params 0 = some inp.finals
  /-- lowered function body returned `inp.retData.vals` -/
  ran :
    Flat.exec inp.entry.flat inp.fuelAll inp.entry.flatFn.body inp.entry.start =
      .ret inp.retData.vals
        { inp.retData.fstOut with cost := inp.retData.fstOut.cost + inp.retData.charged }
  /-- return work charged fits within `inp.entry.flatFn.work` -/
  le : inp.retData.charged ≤ inp.entry.flatFn.work
  /-- returned words and memory represent `inp.result` -/
  returns :
    Returns inp.entry.run { inp.entry.scope with vars := inp.lowered.params.vars.reverse }
      inp.result inp.retData.vals inp.retData.fstOut.mem
  /-- state invariant holds at return -/
  invF :
    Inv inp.entry.run { inp.entry.scope with vars := inp.lowered.params.vars.reverse }
      inp.lowered.afterTemp inp.out.state inp.retData.fstOut

/-- Final memory after leaving the frame represents the final values of mutable parameters. -/
private theorem fn_sim_realises_finals {width : Width} {inp : FnRealisesIn width}
    (r : FnRealisesReady inp) :
    finalsRepresent width
        (leaveFrame inp.retData.fstOut.mem inp.entry.dataAddr inp.entry.flatFn.dataBytes)
        inp.entry.fn.sig.params inp.entry.view.spans inp.finals =
      true := by
  rw [r.ok.spansEq]
  let sc : Scope := { inp.entry.scope with vars := inp.lowered.params.vars.reverse }
  refine
    finals_represent (ctx :=
      ⟨inp.entry.mem, homeIn inp.entry.run sc,
        { inp.retData.fstOut with
          mem := leaveFrame inp.retData.fstOut.mem inp.entry.dataAddr inp.entry.flatFn.dataBytes },
        inp.out.state⟩)
      (next := 0) r.hen (r.ok.targets r.hen) (fun k c h => ?_) r.finalsOk _
  obtain ⟨klt, idx⟩ :=
    cellAt_index (cells := cellsOf inp.entry.run sc)
      (by
        rw [cellsOf,
          show
            inp.entry.run.targets =
              (targetCells inp.entry.fn.sig.params inp.entry.vals inp.entry.args.spans).reverse
            from rfl,
          cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
        exact h)
  have same : inp.out.state.cells.length = (cellsOf inp.entry.run sc).length := r.invF.cells.1
  obtain ⟨v, hv⟩ : ∃ v, inp.out.state.cells[(cellsOf inp.entry.run sc).length - 1 - k]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact
    ⟨v, by
      dsimp only
      rw [Nat.zero_add, State.cellAt_index (by omega), same]
      exact hv, (r.invF.cells.2 _ _ _ idx hv).congrMem rfl fun addr len _ _ => rfl⟩

/-- A completed return yields the `Runs` and `Represents` witnesses of `fn_sim`. -/
private theorem fn_sim_realises {width : Width} {inp : FnRealisesIn width}
    (r : FnRealisesReady inp) :
    ∃ flatOut : CallOutcome width.bits,
      Runs width inp.entry.flat inp.entry.flatFn inp.entry.dataAddr
          (tickBoundAt width inp.entry.fn inp.entry.flatFn inp.entry.vals) inp.entry.world
          inp.entry.words inp.entry.mem flatOut ∧
        Represents width inp.entry.free inp.entry.fn.sig inp.entry.conv inp.entry.words
          inp.entry.mem inp.entry.view.spans ⟨inp.result, inp.finals, inp.out.state.world⟩
          flatOut := by
  have len : inp.retData.vals.length = inp.entry.flatFn.results := by
    rw [← List.length_map (f := BitVec.toNat),
      resultRepresents_length
        ⟨width, inp.entry.conv.result, inp.entry.fn.sig.result, inp.result, [inp.entry.run.hidden],
          inp.retData.vals.map BitVec.toNat,
          leaveFrame inp.retData.fstOut.mem inp.entry.dataAddr inp.entry.flatFn.dataBytes⟩
        r.returns,
      ← r.lOk.fnEq]
    rfl
  have params' :
    (inp.entry.words.map (BitVec.ofNat width.bits)).length = inp.entry.flatFn.params := by
    rw [List.length_map, r.ok.parts.1, ← r.lOk.fnEq]
  obtain ⟨_, hBlock, _⟩ := r.premises.placed
  refine
    ⟨⟨inp.retData.vals,
        leaveFrame inp.retData.fstOut.mem inp.entry.dataAddr inp.entry.flatFn.dataBytes,
        inp.retData.fstOut.world⟩,
      ⟨inp.fuelAll, inp.retData.fstOut.cost + inp.retData.charged, ?_, ?_⟩,
      ⟨r.invF.world, ?_, fn_sim_realises_finals r, ?_, fun a nf ns => r.invF.untouched a nf ns⟩⟩
  · simp only [Flat.Fn.run, params', ne_eq, not_true_eq_false, ↓reduceIte,
      enterFrame_ok (fun a lo hi => r.ok.free a (hBlock a lo hi))]
    have hRan := r.ran
    dsimp only [Entry.start] at hRan
    rw [hRan]
    simp [len]
  · have hSteps1 : inp.out.state.steps ≤ inp.entry.fn.body.stepBound width := by
      simpa [r.premises.sameWidth] using
        Exp.eval_steps_le inp.entry.core inp.entry.fn.body _ inp.out r.evalBody
    have hSteps2 :=
      Fn.steps_le_sized
        ⟨inp.entry.core, inp.entry.fn, inp.entry.vals, inp.cells, inp.entry.world, inp.out⟩ r.hen
        r.evalBody
    dsimp only at hSteps2
    have hc := charge_le r.invF.cost r.le
    rw [show inp.entry.run.work = inp.entry.flatFn.work from rfl] at hc
    have hMul :=
      Nat.mul_le_mul_left (inp.entry.flatFn.work + 1)
        (show
          inp.out.state.steps + 1 ≤
            min (inp.entry.fn.body.stepBound width)
                (inp.entry.fn.sized.eval (inp.entry.vals.map Val.size)) +
              2
          by omega)
    dsimp only [tickBoundAt]
    omega
  · rw [resultRepresents_words
        ⟨width, inp.entry.conv.result, inp.entry.fn.sig.result, inp.result, inp.entry.run.hidden,
          inp.entry.words, inp.retData.vals.map BitVec.toNat,
          leaveFrame inp.retData.fstOut.mem inp.entry.dataAddr inp.entry.flatFn.dataBytes⟩
        fun b h => by
        obtain ⟨rest, hw, -⟩ := r.ok.hiddenSpan h
        show inp.entry.words.head? = _
        rw [hw]
        rfl]
    exact r.returns
  · show inp.retData.fstOut.mem.regions.erase _ = inp.entry.mem.regions
    rw [r.invF.regions]
    exact List.erase_cons_head _ _

/-- Context for building `Before` for a function's body. This is data. -/
private structure FnBeforeCtx (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- unpacked lowered function -/
  lowered : FnLowered
  /-- entry Core cells -/
  cells : EntryCells
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Flat state at body entry -/
  fstStart : Flat.State width.bits

/-- Proof obligations for building `Before` for a function's body. This is proof-only evidence. -/
private structure FnBeforeIn {width : Width} (c : FnBeforeCtx width) : Prop where
  /-- function-level premises -/
  premises :
    Premises width c.entry.core c.entry.flat c.entry.fn c.entry.flatFn c.entry.dataAddr c.entry.free
  /-- convention matches signature -/
  convOk : Convention.ofSig width c.entry.fn.sig = .ok c.entry.conv
  /-- view represents arguments -/
  view :
    (callView width c.entry.fn.sig c.entry.conv c.entry.vals c.entry.words c.entry.mem).represents =
      true
  /-- lowering obligations -/
  lOk : FnLoweredOk width c.entry.fn c.entry.conv c.entry.flatFn c.lowered
  /-- entry cells match parameters -/
  hen : entryCells c.entry.fn.sig.params c.entry.vals 0 = some c.cells
  /-- checked body metadata -/
  chk : FnCheckedBody width c.entry.fn c.tyBody
  /-- parameter variable types match signature -/
  paramTys : c.lowered.params.vars.map Var.ty = c.entry.fn.sig.params
  /-- parameter writability matches signature -/
  paramW : ∀ v ∈ c.lowered.params.vars, v.writable = false
  /-- body allocator fits in `c.entry.run.dataBytes` -/
  fitsBody : c.lowered.afterBody.dataMax ≤ c.entry.run.dataBytes
  /-- return lowering grew `c.lowered.afterBody` to `c.lowered.afterRet` -/
  growsRet : Alloc.Grows c.lowered.afterBody c.lowered.afterRet
  /-- state invariant at `c.fstStart` -/
  inv2 :
    Inv c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse } c.lowered.afterTemp
      ⟨c.cells.params.reverse ++ c.cells.targets.reverse, c.entry.world, 0⟩ c.fstStart
  /-- destination is valid in `c.fstStart` -/
  destOk2 :
    DestOk c.entry.run { c.entry.scope with vars := c.lowered.params.vars.reverse }
      c.lowered.afterTemp c.fstStart c.entry.fn.sig.result c.lowered.dest

/-- A function's lowered body and checked metadata satisfy `Before`. -/
private theorem fn_sim_before {width : Width} {c : FnBeforeCtx width} (inp : FnBeforeIn c) :
    Before c.entry.run
      ⟨{ c.entry.scope with vars := c.lowered.params.vars.reverse }, c.lowered.dest,
        c.lowered.afterTemp, c.lowered.afterBody, c.lowered.bodyCode⟩
      ⟨{ width, vars := c.entry.fn.sig.params.reverse.map (⟨·, .param⟩),
         result := c.entry.fn.sig.result, inLoop := false, callable := callSites c.entry.fn.body },
        c.tyBody, [], []⟩
      c.entry.fn.body ⟨c.cells.params.reverse ++ c.cells.targets.reverse, c.entry.world, 0⟩
      c.fstStart := by
  have prem :
    Borrow.NoAlias.Premises c.entry.core (callSites c.entry.fn.body) c.entry.fn c.entry.vals :=
    ⟨by simpa [inp.premises.sameWidth] using inp.premises.checked.1, by
      simpa [inp.premises.sameWidth] using inp.premises.checked.2,
      callView_refFree
        ⟨width, c.entry.fn.sig, c.entry.conv, c.entry.vals, c.entry.words, c.entry.mem⟩ inp.view,
      inp.premises.calleesRefFree⟩
  exact
    { lowered := inp.lOk.bodyOk, fits := inp.fitsBody,
      workFits := by
        show _ ≤ c.entry.flatFn.work
        rw [← inp.lOk.fnEq]
        exact inp.growsRet.work
      typed := inp.chk.typed, borrowed := inp.chk.borrowed
      agrees :=
        ⟨rfl, by simp [List.map_reverse, Function.comp_def, inp.paramTys], rfl, rfl,
          (ofSig_parts inp.convOk).2, by
          simp only [List.map_map, Function.comp_def]
          rw [← inp.paramTys, List.map_reverse, List.map_reverse, List.map_map]
          congr 1
          exact List.map_congr_left fun v h => by simp [inp.paramW v h]⟩
      callees :=
        ⟨inp.premises.callees, inp.premises.externs, inp.premises.syscalls, inp.premises.sameOracle⟩
      inv := inp.inv2
      sound := fun visit mem =>
        have fnMem :
          visit ∈ Borrow.NoAlias.fnVisits c.entry.core c.entry.fn c.entry.vals c.entry.world := by
          unfold Borrow.NoAlias.fnVisits
          rw [inp.hen]
          exact mem
        ⟨by
          simpa [inp.premises.sameWidth] using
            Borrow.NoAlias.statement c.entry.core _ c.entry.fn c.entry.vals c.entry.world prem visit
              fnMem,
          Borrow.NoAlias.valueNoEscape c.entry.core _ c.entry.fn c.entry.vals c.entry.world prem
            visit fnMem⟩
      dest := fun t ht => by
        rw [inp.chk.tyIs t ht]
        exact inp.destOk2 }

/-- Context for running parameter entry setup via `Entry.Ok.paramsInv`. This is data. -/
private structure ParamsInvIn (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- unpacked lowered function -/
  lowered : FnLowered
  /-- entry Core cells -/
  cells : EntryCells

/-- Named outcome of `Entry.Ok.paramsInv`. This is proof-only evidence. -/
private structure ParamsInvOut {width : Width} (inp : ParamsInvIn width)
    (fstP : Flat.State width.bits) : Prop where
  /-- parameter variable types match signature -/
  paramTys : inp.lowered.params.vars.map Var.ty = inp.entry.fn.sig.params
  /-- parameter variables are immutable -/
  paramW : ∀ v ∈ inp.lowered.params.vars, v.writable = false
  /-- parameter entry code reaches `fstP` -/
  reach : Reaches inp.entry.flat inp.lowered.params.entry inp.entry.start fstP
  /-- state invariant holds after parameter entry -/
  inv :
    Inv inp.entry.run { inp.entry.scope with vars := inp.lowered.params.vars.reverse }
      inp.lowered.afterParams
      ⟨inp.cells.params.reverse ++ inp.cells.targets.reverse, inp.entry.world, 0⟩ fstP

/-- `Entry.Ok.paramsInv` yields a named `ParamsInvOut`. -/
private theorem paramsInv_run {width : Width} {inp : ParamsInvIn width} (ok : inp.entry.Ok)
    (hen : entryCells inp.entry.fn.sig.params inp.entry.vals 0 = some inp.cells)
    (paramsOk :
      lowerParams width inp.entry.fn.body inp.entry.fn.sig.params inp.entry.conv.params
          (match inp.entry.conv.result with
          | .hidden _ => 1
          | _ => 0)
          inp.entry.fn.sig.params.length { nextSlot := inp.entry.conv.argWords } =
        .ok (inp.lowered.params, inp.lowered.afterParams))
    (fits : inp.lowered.afterParams.dataMax ≤ inp.entry.run.dataBytes) :
    ∃ fstP, ParamsInvOut inp fstP := by
  obtain ⟨paramTys, paramW, hState⟩ :=
    ok.paramsInv (spec := ⟨inp.cells, inp.lowered.params, inp.lowered.afterParams⟩)
      ⟨hen, paramsOk, fits⟩
  obtain ⟨fstP, reachP, invP⟩ := hState
  exact ⟨fstP, paramTys, paramW, reachP, invP⟩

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
  obtain ⟨fstP, pOut⟩ :=
    paramsInv_run (inp := ⟨e, l, md.cells⟩) ok mOk.hen lOk.paramsOk
      (fitsAt _ (g2.trans (g3.trans g4)))
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape ⟨l.tempCode, l.dest, l.src, l.afterTemp⟩ lOk.tempOk
  dsimp only at shape srcIs
  let cP : InvStateCtx width :=
    ⟨e.run, { e.scope with vars := l.params.vars.reverse }, l.afterParams,
      ⟨md.cells.params.reverse ++ md.cells.targets.reverse, e.world, 0⟩, fstP⟩
  obtain ⟨fstQ, reachQ, hTemp⟩ :=
    letHome (c := cP) pOut.inv ⟨⟨c.fn.sig.result, home, true⟩, l.tempCode, l.dest, l.afterTemp⟩
      shape (fitsAt _ (g3.trans g4))
  obtain ⟨fst2, initOut⟩ :=
    fn_init_dest (inp :=
      ⟨e, l.params.vars.reverse, l.afterParams, l.afterTemp, fstQ, home, l.dest, l.src⟩) srcIs
      hTemp.home
  obtain ⟨tyB, hChk⟩ := fn_checked_body convOk premises.checked
  have before :=
    fn_sim_before (c := ⟨e, l, md.cells, tyB, fst2⟩)
      ⟨premises, convOk, view, lOk, mOk.hen, hChk, pOut.paramTys, pOut.paramW, fitsAt _ g4, g4,
        ((hTemp.fresh.trans initOut.fresh).inv pOut.inv).realloc (pOut.inv.allocated.grow g2),
        hTemp.home.dest.reframe initOut.kept⟩
  obtain ⟨fuel, finish⟩ := simBody e.run _ _ _ fst2 md.out before mOk.evalBody
  obtain ⟨retData, retOut⟩ :=
    fn_body_return (c := ⟨e, l, tyB, md.out, md.result, fst2, fuel⟩)
      ⟨lOk, finish, hChk.tyIs, mOk.sigResult, hTemp.home.dest.reframe initOut.kept, srcIs,
        homeShape_none_unit shape, (ofSig_parts convOk).2, fitsAt _ (g3.trans g4), g3.slots⟩
  obtain ⟨-, fuelAll, ran⟩ :
    Ends c.flat c.flatFn.body e.start
      (.ret retData.vals { retData.fstOut with cost := retData.fstOut.cost + retData.charged }) :=
    by
    rw [← lOk.fnEq]
    exact
      Ends.seqs_cons pOut.reach (Ends.seqs_cons reachQ (Ends.seqs_cons initOut.reach retOut.ends))
  exact
    fn_sim_realises (inp := ⟨e, l, md.cells, md.out, md.result, md.finals, retData, fuelAll⟩)
      ⟨ok, premises, lOk, mOk.hen, mOk.evalBody, mOk.finalsOk, ran, retOut.workLe, retOut.returns,
        retOut.inv⟩

end Millipede.Lower.Sim
