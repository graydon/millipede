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

/-- Bundled context, lowered statement, post-allocator, and preconditions for `emitReturn` helper
proofs. This is a mix of data and proof-only evidence. -/
private structure EmitReturnStep (width : Width) where
  /-- base return context -/
  ctx : ReturnCtx width
  /-- lowered return statement -/
  code : Flat.Stmt
  /-- allocator after `emitReturn` -/
  after : Alloc
  /-- state and source invariants before `emitReturn` -/
  ready : ReturnReady ctx
  /-- `emitReturn` succeeded with `(code, after)` -/
  lowered : emitReturn ctx.scope ctx.src ctx.mid = .ok (code, after)

/-- Sign-extending a 32-bit return operand on a 64-bit target yields a valid `ReturnOut`. -/
private theorem return_sext32 {c : ReturnCtx .w64} {after : Alloc} {op : Flat.Operand}
    (ready : ReturnReady c)
    (hRep :
      resultRepresents .w64 c.scope.result c.scope.resultTy c.val [c.run.hidden]
          [Scalar.word .w64 .i32 ((op.eval c.fst.frame).toNat % 2 ^ 32)] c.fst.mem =
        true) :
    ∃ out : ReturnData .w64,
      ReturnOut c after (seqs [sext32 c.mid.nextSlot op, .ret [.slot c.mid.nextSlot]]) out := by
  obtain ⟨fst2, r⟩ :=
    FreshPhase.of_sext32 (ctx := c.run.flat) (a := c.mid) (b := c.mid) (fst := c.fst) (dst :=
      c.mid.nextSlot) (op := op) rfl (Nat.le_refl _) (Alloc.Grows.refl _)
  refine
    ⟨⟨_, fst2, 0⟩, Nat.zero_le _, r.fresh.cost, Ends.seq_normal r.reaches (Ends.ret _ _), ?_,
      (r.fresh.mono ready.below).inv ready.inv⟩
  simpa only [Returns, List.map_cons, List.map_nil,
    show Flat.Operand.eval fst2.frame (.slot c.mid.nextSlot) = fst2.frame.slots c.mid.nextSlot from
        rfl,
    r.post, r.fresh.mem] using hRep

/-- A scalar that needs no 32-to-64 sign extension is its own machine word and fits in `width`. -/
private theorem scalar_word_plain {width : Width} {s : Scalar} {n : Nat}
    (hNo : ¬(width.bits = 64 ∧ (s = .i32 ∨ s = .u32))) (hle : s.bytes width ≤ width.bytes)
    (lt : n < s.size width) : s.word width n = n ∧ n < 2 ^ width.bits := by
  refine ⟨?_, ?_⟩
  · rcases width.valid with h32 | h64
    · cases s <;> simp [Scalar.word, h32]
    · exact Scalar.word_of_ne width (fun h => hNo ⟨h64, .inl h⟩) n
  · have hSize := Layout.scalar_size_le width s
    rw [show (256 : Nat) ^ s.bytes width = 2 ^ (8 * s.bytes width) by rw [Nat.pow_mul]] at hSize
    have hBits := abi_width_bits width
    have hPow : 2 ^ (8 * s.bytes width) ≤ 2 ^ width.bits := by
      rw [← hBits]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Returning a 64-bit wide scalar from two 32-bit operands produces `ReturnOut`. -/
private theorem emitReturn_wide {width : Width} (g : EmitReturnStep width) {lo hi : Flat.Operand}
    (hSrc : g.ctx.src = .wide lo hi) :
    ∃ out : ReturnData width, ReturnOut g.ctx g.after g.code out := by
  obtain ⟨-, shape⟩ := ofTy_ok (by simpa [g.ready.inv.scopeWidth] using g.ready.cls)
  have holds := g.ready.holds
  have lowered := g.lowered
  rw [hSrc] at holds lowered
  obtain ⟨s, n, hWide⟩ := holds
  have hTy : g.ctx.scope.resultTy = .scalar s := by grind
  have hVal : g.ctx.val = .scalar s n := by grind
  have hWideB : width.bytes < s.bytes width := by grind
  have hLo : lo.eval g.ctx.fst.frame = BitVec.ofNat width.bits (n % 2 ^ width.bits) := by grind
  have hHi : hi.eval g.ctx.fst.frame = BitVec.ofNat width.bits (n / 2 ^ width.bits) := by grind
  have nLt : n < s.size width := by
    have hAdmits : Ty.admits width g.ctx.scope.resultTy g.ctx.val = true := by grind
    simpa [hTy, hVal, Ty.admits] using hAdmits
  obtain ⟨hw32, hs64⟩ := abi_width_w32_of_wide hWideB
  subst hw32
  have sBytes : s.bytes .w32 = 8 := by rcases hs64 with rfl | rfl <;> rfl
  have nLt64 : n < 2 ^ 64 := by rcases hs64 with rfl | rfl <;> exact nLt
  have two : g.ctx.scope.result = .words 2 8 := by
    rcases shape with ⟨-, zero⟩ | ⟨-, -, le⟩ | ⟨h, -⟩ | ⟨-, gt⟩ <;> rw [hTy] at * <;>
      simp [Ty.size, Ty.shape, sBytes, show Width.w32.bytes = 4 from rfl] at * <;>
      first
      | exact h
      | omega
  have hCode : Flat.Stmt.ret [lo, hi] = g.code :=
    (by simpa only [emitReturn, two, M.pure_ok] using lowered : _ ∧ _).1
  refine
    ⟨⟨_, g.ctx.fst, 0⟩, Nat.zero_le _, rfl, by
      rw [← hCode]
      exact Ends.ret g.ctx.fst [lo, hi], ?_, g.ready.inv⟩
  have loNat : (lo.eval g.ctx.fst.frame).toNat = n % 2 ^ 32 := by
    rw [hLo, BitVec.toNat_ofNat, show Width.w32.bits = 32 from rfl,
      Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)]
  have hiNat : (hi.eval g.ctx.fst.frame).toNat = n / 2 ^ 32 := by
    rw [hHi, BitVec.toNat_ofNat, show Width.w32.bits = 32 from rfl,
      Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]
  simp only [Returns, resultRepresents, two, hTy, hVal, Ty.encode, nLt, and_true, ↓reduceIte,
    sBytes, List.map_cons, List.map_nil, loNat, hiNat, resultWordsFor, show (2 : Nat) ≠ 1 by decide,
    false_and, and_false, resultWords_wide n nLt64, beq_self_eq_true]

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

/-- Unpacks a ref-free `.word op` return source into `WordReturnScalar`. -/
private theorem wordReturn_unpack {width : Width} {c : ReturnCtx width} {op : Flat.Operand}
    (noRef : Lower.Ty.holdsRef c.scope.resultTy = false)
    (holds : SrcAt (homeIn c.run c.scope) c.fst c.scope.resultTy c.val (.word op)) :
    ∃ s n, WordReturnScalar c op s n := by
  obtain ⟨admits, w, hWord⟩ := holds
  obtain ⟨hw, opWord⟩ := hWord
  cases hty : c.scope.resultTy <;> cases hval : c.val <;> rw [hty] at noRef admits hw <;>
    rw [hval] at admits hw <;>
    simp only [Ty.holdsRef, wordOf, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      reduceCtorEq, Bool.false_eq_true] at noRef admits hw
  rename_i s' _ value'
  obtain ⟨rfl, fits⟩ := admits
  by_cases hle : Scalar.bytes width s' ≤ width.bytes
  · simp only [hle, ↓reduceIte, Option.some.injEq] at hw
    exact ⟨s', value', hty, hval, fits, hle, by simpa [hw] using opWord⟩
  · simp only [hle, ↓reduceIte, reduceCtorEq] at hw

/-- Returning a single-word scalar operand produces `ReturnOut`. -/
private theorem emitReturn_word {width : Width} (g : EmitReturnStep width) {op : Flat.Operand}
    (hSrc : g.ctx.src = .word op) :
    ∃ out : ReturnData width, ReturnOut g.ctx g.after g.code out := by
  obtain ⟨noRef, shape⟩ := ofTy_ok (by simpa [g.ready.inv.scopeWidth] using g.ready.cls)
  have holds := g.ready.holds
  have lowered := g.lowered
  rw [hSrc] at holds lowered
  obtain ⟨s, n, ws⟩ := wordReturn_unpack noRef holds
  obtain ⟨_, sPos, _⟩ := Scalar.bytes_le width s
  have one : g.ctx.scope.result = .words 1 (s.bytes width) := by
    have hSmall := ws.small
    rcases shape with ⟨-, zero⟩ | ⟨h, -, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [ws.tyEq] at * <;>
      simp only [Ty.size, Ty.shape] at * <;>
      first
      | exact h
      | omega
  by_cases hSext : width.bits = 64 ∧ (s = .i32 ∨ s = .u32)
  · obtain ⟨h64, w32⟩ := hSext
    obtain rfl : width = .w64 := by cases width <;> cases h64 <;> rfl
    have sBytes4 : s.bytes .w64 = 4 := by rcases w32 with rfl | rfl <;> rfl
    have nLt32 : n < 2 ^ 32 := by rcases w32 with rfl | rfl <;> exact ws.inRange
    simp only [emitReturn, one, ws.tyEq, g.ready.inv.scopeWidth,
      isWord32_iff.2 (w32.imp (congrArg Ty.scalar) (congrArg Ty.scalar)),
      show Width.w64.bits = 64 from rfl, decide_true, Bool.and_self, ↓reduceIte] at lowered
    obtain ⟨_, _, h1⟩ := simBind_ok lowered
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨hCode, -⟩ := M.pure_ok.1 h1.2
    have hLt64 : s.word .w64 n < 2 ^ 64 := by
      rcases w32 with rfl | rfl
      · exact sext32_word_lt n nLt32
      · rw [Scalar.word_of_ne .w64 (by decide)]
        omega
    rw [← hCode]
    refine return_sext32 g.ready ?_
    have hWord : (op.eval g.ctx.fst.frame).toNat % 2 ^ 32 = n := by
      rw [ws.opWord, BitVec.toNat_ofNat]
      simpa [Width.w64, Nat.mod_eq_of_lt hLt64] using word_mod32 rfl w32 nLt32
    rw [hWord]
    simp [resultRepresents, one, ws.tyEq, ws.valEq, Ty.encode, ws.inRange, sBytes4, resultWordsFor,
      show Width.w64.bits = 64 from rfl, w32, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt32]
  · have hCondF :
      (decide (g.ctx.scope.width.bits = 64) && isWord32 g.ctx.scope.resultTy) = false := by
      simpa [g.ready.inv.scopeWidth, ws.tyEq] using
        isWord32_and_false (cCall := decide (width.bits = 64)) (ty := .scalar s)
          (by simpa [Ty.scalar.injEq] using hSext)
    obtain ⟨hCode, -⟩ : Flat.Stmt.ret [op] = g.code ∧ _ := by
      simpa only [emitReturn, one, beq_iff_eq, hCondF, Bool.false_eq_true, ↓reduceIte,
        M.pure_ok] using lowered
    obtain ⟨sw, nLtW⟩ := scalar_word_plain hSext ws.small ws.inRange
    refine
      ⟨⟨_, g.ctx.fst, 0⟩, Nat.zero_le _, rfl, by
        rw [← hCode]
        exact Ends.ret g.ctx.fst [op], ?_, g.ready.inv⟩
    simp only [Returns, resultRepresents, one, ws.tyEq, ws.valEq, Ty.encode, ws.inRange, and_true,
      ↓reduceIte, List.map_cons, List.map_nil, ws.opWord, sw, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt nLtW, resultWordsFor, Ty.scalar.injEq, true_and, hSext,
      resultWords_scalar (width := width) ws.small ws.inRange, beq_self_eq_true]

/-- Context and decoded memory-source invariants for returning a non-empty value from
`.mem slot off`. This is a mix of data and proof-only evidence. -/
private structure MemReturnStep (width : Width) where
  /-- enclosing `emitReturn` step -/
  step : EmitReturnStep width
  /-- base address slot -/
  slot : Nat
  /-- byte offset from `slot` -/
  off : Nat
  /-- return source is `.mem slot off` -/
  srcEq : step.ctx.src = .mem slot off
  /-- result type has positive byte size -/
  pos : 0 < step.ctx.scope.resultTy.size width
  /-- source bytes encode `step.ctx.val` -/
  enc :
    Ty.encode width step.ctx.scope.resultTy step.ctx.val =
      some
        (step.ctx.fst.mem.readBytes ((step.ctx.fst.frame.slots slot).toNat + off)
          (step.ctx.scope.resultTy.size width))
  /-- source range fits below `2 ^ bits` -/
  fitsAddr :
    (step.ctx.fst.frame.slots slot).toNat + off + step.ctx.scope.resultTy.size width ≤
      2 ^ width.bits
  /-- source bytes are readable -/
  readable :
    step.ctx.fst.mem.readable ((step.ctx.fst.frame.slots slot).toNat + off)
        (step.ctx.scope.resultTy.size width) =
      true
  /-- address slot was allocated before `emitReturn` -/
  tBelow : slot < step.ctx.mid.nextSlot

/-- Returning a memory source into the hidden result buffer produces `ReturnOut`. -/
private theorem emitReturn_mem_hidden {width : Width} (m : MemReturnStep width)
    (hHid : m.step.ctx.scope.result = .hidden (m.step.ctx.scope.resultTy.size width)) :
    ∃ out : ReturnData width, ReturnOut m.step.ctx m.step.after m.step.code out := by
  have ready := m.step.ready
  have lowered := m.step.lowered
  rw [m.srcEq] at lowered
  simp only [emitReturn, hHid, copy] at lowered
  obtain ⟨copyCode, a1, h1⟩ := simBind_ok lowered
  obtain ⟨hCode, hAfter⟩ := M.pure_ok.1 h1.2
  have copied := h1.1
  rw [ready.inv.scopeWidth] at copied
  obtain ⟨hbFits, hbWr, hbRest⟩ := ready.inv.hiddenBuf _ hHid
  obtain ⟨hbInside, hbApart⟩ := hbRest
  have hiddenSlot : m.step.ctx.scope.hiddenSlot ∈ hiddenSlots m.step.ctx.scope := by
    simp [hiddenSlots, hHid]
  have hiddenWord := ready.inv.hidden _ hiddenSlot
  have hiddenBelow := Nat.lt_of_lt_of_le (ready.inv.allocated.hidden _ hiddenSlot) ready.below
  have hiddenAt :
    (m.step.ctx.fst.frame.slots m.step.ctx.scope.hiddenSlot).toNat = m.step.ctx.run.hidden := by
    have := m.pos
    rw [hiddenWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : m.step.ctx.run.hidden < 2 ^ width.bits)]
  have hCopy :=
    copyBytes_reaches (ctx := m.step.ctx.run.flat) (slots :=
      ⟨m.slot, m.off, m.step.ctx.scope.hiddenSlot, 0⟩) (copy :=
      ⟨(m.step.ctx.fst.frame.slots m.slot).toNat + m.off, m.step.ctx.run.hidden,
        m.step.ctx.scope.resultTy.size width, m.step.ctx.fst.mem⟩)
      copied
      { bits := width.valid, srcBelow := m.tBelow, dstBelow := hiddenBelow,
        ok :=
          ⟨m.fitsAddr, hbFits, m.readable, hbWr,
            (ready.hiddenApart m.slot m.off m.srcEq hHid m.pos).imp_right Or.inl⟩,
        mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
  obtain ⟨fst2, charged, cOut⟩ :=
    chargedStep_view (req := ⟨m.step.ctx.run.flat, copyCode, m.step.ctx.fst⟩) hCopy
  have le : m.step.ctx.mid.work + charged ≤ a1.work := cOut.workLe
  have fresh := cOut.postOk
  refine
    ⟨⟨_, fst2, charged⟩, by
      dsimp only
      rw [← hAfter]
      omega, fresh.cost, by
      rw [← hCode]
      exact Ends.seq_normal cOut.reach (Ends.ret _ _), ?_,
      (fresh.mono ready.below).inv
        (Inv.writeApart (c :=
          ⟨m.step.ctx.run, m.step.ctx.scope, m.step.ctx.alloc, m.step.ctx.st, m.step.ctx.fst⟩) (w :=
          ⟨m.step.ctx.run.hidden,
            m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
              (m.step.ctx.scope.resultTy.size width)⟩)
          ready.inv (by simpa [readBytes_length] using hbApart) fun a lo hi =>
          .inr (hbInside a lo (by simpa [readBytes_length] using hi)).2)⟩
  have written :=
    readBytes_writeBytes_self m.step.ctx.fst.mem m.step.ctx.run.hidden
      (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
        (m.step.ctx.scope.resultTy.size width))
  rw [readBytes_length] at written
  simp only [Returns, resultRepresents, hHid, m.enc, fresh.mem, ByteCopy.after, List.map_cons,
    List.map_nil, Flat.Operand.eval, fresh.slots _ hiddenBelow, hiddenWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : m.step.ctx.run.hidden < 2 ^ width.bits), readBytes_length, written,
    beq_self_eq_true, Bool.and_self]

/-- Runs the first `bytesToWord` word load for a one- or two-word memory return. -/
private theorem mem_load_first {width : Width} (m : MemReturnStep width) {first : Flat.Stmt}
    {a2 : Alloc}
    (hLoad :
      bytesToWord m.step.ctx.scope.width.bytes
          (min (m.step.ctx.scope.resultTy.size width) m.step.ctx.scope.width.bytes) m.slot m.off
          m.step.ctx.mid.nextSlot { m.step.ctx.mid with nextSlot := m.step.ctx.mid.nextSlot + 1 } =
        .ok (first, a2)) :
    FreshPhase m.step.ctx.run.flat m.step.ctx.mid a2 first m.step.ctx.fst fun fst' =>
      a2.nextSlot = m.step.ctx.mid.nextSlot + 2 ∧
        fst'.frame.slots m.step.ctx.mid.nextSlot =
          BitVec.ofNat width.bits
            (Layout.bytesToNat
              (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
                (min (m.step.ctx.scope.resultTy.size width) width.bytes))) := by
  have fits := m.fitsAddr
  have wb := width_bytes_eq width
  simpa only [wb] using
    FreshPhase.of_bytesToWord (ctx := m.step.ctx.run.flat) (stF := m.step.ctx.fst)
      (by simpa [m.step.ready.inv.scopeWidth, wb] using hLoad)
      { bits := width.valid, srcBelow := Nat.lt_trans m.tBelow (Nat.lt_succ_self _),
        dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt m.tBelow,
        small := Nat.min_le_right _ _, fits := by omega,
        readable := readable_within m.readable (start := 0) (by omega) }

/-- Sign-extending a loaded 4-byte one-word memory return on a 64-bit target produces `ReturnOut`. -/
private theorem emitReturn_mem_one_sext32 (m : MemReturnStep .w64) {a2 : Alloc} {first : Flat.Stmt}
    (w32 : m.step.ctx.scope.resultTy = .scalar .i32 ∨ m.step.ctx.scope.resultTy = .scalar .u32)
    (r1 :
      FreshPhase m.step.ctx.run.flat m.step.ctx.mid a2 first m.step.ctx.fst fun fst' =>
        a2.nextSlot = m.step.ctx.mid.nextSlot + 2 ∧
          fst'.frame.slots m.step.ctx.mid.nextSlot =
            BitVec.ofNat Width.w64.bits
              (Layout.bytesToNat
                (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
                  (min (m.step.ctx.scope.resultTy.size .w64) Width.w64.bytes)))) :
    ∃ out : ReturnData .w64,
      ReturnOut m.step.ctx m.step.after
        (first.seq
          ((sext32 m.step.ctx.mid.nextSlot (.slot m.step.ctx.mid.nextSlot)).seq
            (.ret [.slot m.step.ctx.mid.nextSlot])))
        out := by
  obtain ⟨fst2, r1⟩ := r1
  have ready := m.step.ready
  have sz4 : m.step.ctx.scope.resultTy.size .w64 = 4 := by
    rcases w32 with h | h <;> simp [h, Ty.size, Ty.shape, Scalar.bytes]
  have hWords : m.step.ctx.scope.result = .words 1 4 := by
    have hCls := ready.cls
    rw [ready.inv.scopeWidth] at hCls
    rcases w32 with h | h <;>
      simpa [h, ResultClass.ofTy, Lower.Ty.holdsRef, Ty.size, Ty.shape, Scalar.bytes,
        show Width.w64.bytes = 8 from rfl] using hCls.symm
  have lt32 :
    Layout.bytesToNat
        (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off) 4) <
      2 ^ 32 := by
    simpa [readBytes_length, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using
      bytesToNat_lt
        (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off) 4)
  have r1Word := r1.post.2
  rw [sz4, show min 4 Width.w64.bytes = 4 from rfl] at r1Word
  have holds2 :
    SrcAt (homeIn m.step.ctx.run m.step.ctx.scope) fst2 m.step.ctx.scope.resultTy m.step.ctx.val
      m.step.ctx.src := by
    have hH := ready.holds
    rw [m.srcEq] at hH ⊢
    simpa [SrcAt, r1.fresh.mem, r1.fresh.slots m.slot m.tBelow] using hH
  obtain ⟨retData, hOut⟩ :=
    return_sext32 (c := { m.step.ctx with fst := fst2 }) (after := m.step.after) (op :=
      .slot m.step.ctx.mid.nextSlot)
      ⟨(r1.fresh.mono ready.below).inv ready.inv, holds2, ready.srcBelow, fun t' o' hs => by
        dsimp only at hs ⊢
        rw [r1.fresh.slots t' (ready.srcBelow t' (by simp [hs, srcSlots]))]
        exact ready.hiddenApart t' o' hs, ready.cls, ready.below⟩
      (by
        simp [resultRepresents, hWords,
          show
              Ty.encode .w64 m.step.ctx.scope.resultTy m.step.ctx.val =
                some
                  (m.step.ctx.fst.mem.readBytes ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
                    4)
              by simpa [sz4] using m.enc,
          Flat.Operand.eval, r1Word, show Width.w64.bits = 64 from rfl, Nat.mod_eq_of_lt lt32,
          resultWordsFor, w32])
  exact
    ⟨retData, hOut.workLe, hOut.costEq.trans r1.fresh.cost, Ends.seq_normal r1.reaches hOut.ends,
      hOut.returns, hOut.inv⟩

/-- Returning a one-word memory source produces `ReturnOut`. -/
private theorem emitReturn_mem_one {width : Width} (m : MemReturnStep width)
    (hWords : m.step.ctx.scope.result = .words 1 (m.step.ctx.scope.resultTy.size width)) :
    ∃ out : ReturnData width, ReturnOut m.step.ctx m.step.after m.step.code out := by
  have ready := m.step.ready
  have lowered := m.step.lowered
  rw [m.srcEq] at lowered
  simp only [emitReturn, hWords] at lowered
  obtain ⟨_, _, h1⟩ := simBind_ok lowered
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨first, a2, h2⟩ := simBind_ok h1.2
  have hPhase := mem_load_first m h2.1
  by_cases hSext :
    width.bits = 64 ∧
      (m.step.ctx.scope.resultTy = .scalar .i32 ∨ m.step.ctx.scope.resultTy = .scalar .u32)
  · obtain ⟨h64, w32⟩ := hSext
    obtain rfl : width = .w64 := by cases width <;> cases h64 <;> rfl
    have isW : isWord32 m.step.ctx.scope.resultTy = true := isWord32_iff.2 w32
    obtain ⟨hCode, -⟩ :
      first.seq
            ((sext32 m.step.ctx.mid.nextSlot (.slot m.step.ctx.mid.nextSlot)).seq
              (.ret [.slot m.step.ctx.mid.nextSlot])) =
          m.step.code ∧
        a2 = m.step.after :=
      by
      simpa only [ready.inv.scopeWidth, isW, show Width.w64.bits = 64 from rfl, decide_true,
        Bool.and_self, ↓reduceIte, M.pure_ok] using h2.2
    rw [← hCode]
    exact emitReturn_mem_one_sext32 m w32 hPhase
  · obtain ⟨fst2, r1⟩ := hPhase
    have hCondF :
      (decide (m.step.ctx.scope.width.bits = 64) && isWord32 m.step.ctx.scope.resultTy) =
        false := by
      simpa [ready.inv.scopeWidth] using
        isWord32_and_false (cCall := decide (width.bits = 64)) (ty := m.step.ctx.scope.resultTy)
          (by simpa using hSext)
    obtain ⟨hCode, -⟩ :
      first.seq (.ret [.slot m.step.ctx.mid.nextSlot]) = m.step.code ∧ a2 = m.step.after := by
      simpa only [beq_iff_eq, hCondF, Bool.false_eq_true, ↓reduceIte, M.pure_ok] using h2.2
    have ltW :=
      bytesToNat_readBytes_lt_width (width := width) m.step.ctx.fst.mem
        ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off)
        (min (m.step.ctx.scope.resultTy.size width) width.bytes) (Nat.min_le_right _ _)
    exact
      ⟨⟨_, fst2, 0⟩, Nat.zero_le _, r1.fresh.cost, by
        rw [← hCode]
        exact Ends.seq_normal r1.reaches (Ends.ret fst2 _), by
        simp only [Returns, resultRepresents, hWords, m.enc, resultWordsFor, true_and, hSext,
          ↓reduceIte, (resultWords_read width m.step.ctx.fst.mem _ _).1, List.map_cons,
          List.map_nil, Flat.Operand.eval, r1.post.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ltW,
          beq_self_eq_true],
        (r1.fresh.mono ready.below).inv ready.inv⟩

/-- Returning a two-word memory source produces `ReturnOut`. -/
private theorem emitReturn_mem_two {width : Width} (m : MemReturnStep width)
    (hWords : m.step.ctx.scope.result = .words 2 (m.step.ctx.scope.resultTy.size width)) :
    ∃ out : ReturnData width, ReturnOut m.step.ctx m.step.after m.step.code out := by
  have ready := m.step.ready
  have lowered := m.step.lowered
  obtain ⟨-, shape⟩ := ofTy_ok (by simpa [ready.inv.scopeWidth] using ready.cls)
  have ⟨hGt, hLe⟩ :
    width.bytes < m.step.ctx.scope.resultTy.size width ∧
      m.step.ctx.scope.resultTy.size width ≤ 2 * width.bytes :=
    by
    rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, g, l⟩ | ⟨h, -⟩ <;> rw [hWords] at h <;> cases h
    exact ⟨g, l⟩
  rw [m.srcEq] at lowered
  simp only [emitReturn, hWords] at lowered
  obtain ⟨_, _, h1⟩ := simBind_ok lowered
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
  obtain ⟨first, a2, h2⟩ := simBind_ok h1.2
  simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at h2
  obtain ⟨_, _, h3⟩ := simBind_ok h2.2
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h3.1
  obtain ⟨second, a4, h4⟩ := simBind_ok h3.2
  obtain ⟨hCode, -⟩ := M.pure_ok.1 h4.2
  obtain ⟨fst2, r1⟩ := mem_load_first m h2.1
  have hSlotLt : m.step.ctx.mid.nextSlot < a2.nextSlot :=
    Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right (by decide)) r1.post.1.symm
  have tSame : fst2.frame.slots m.slot = m.step.ctx.fst.frame.slots m.slot :=
    r1.fresh.slots m.slot m.tBelow
  obtain ⟨fst3, r2⟩ :=
    FreshPhase.of_bytesToWord (ctx := m.step.ctx.run.flat) (stF := fst2)
      (by simpa [ready.inv.scopeWidth, width_bytes_eq width] using h4.1)
      { bits := width.valid,
        srcBelow := Nat.lt_trans (Nat.lt_trans m.tBelow hSlotLt) (Nat.lt_succ_self _),
        dstBelow := Nat.lt_succ_self _, apart := Nat.ne_of_gt (Nat.lt_trans m.tBelow hSlotLt),
        small := by
          have := width_bytes_eq width
          omega,
        fits := by
          have := m.fitsAddr
          rw [tSame]
          omega,
        readable := by
          rw [tSame, r1.fresh.mem, ← Nat.add_assoc]
          exact readable_within m.readable (by omega) }
  have lt1 :=
    bytesToNat_readBytes_lt_width (width := width) m.step.ctx.fst.mem
      ((m.step.ctx.fst.frame.slots m.slot).toNat + m.off) width.bytes (Nat.le_refl _)
  have lt2 :=
    bytesToNat_readBytes_lt_width (width := width) m.step.ctx.fst.mem
      ((m.step.ctx.fst.frame.slots m.slot).toNat + (m.off + width.bytes))
      (m.step.ctx.scope.resultTy.size width - width.bytes) (by omega)
  refine
    ⟨⟨_, fst3, 0⟩, Nat.zero_le _, r2.fresh.cost.trans r1.fresh.cost, by
      rw [← hCode]
      exact Ends.seqs_cons r1.reaches (Ends.seqs_cons r2.reaches (Ends.ret fst3 _)), ?_,
      ((r1.fresh.trans (r2.fresh.mono (Nat.le_of_lt hSlotLt))).mono ready.below).inv ready.inv⟩
  simp only [Returns, resultRepresents, hWords, m.enc, r1.fresh.mem, resultWordsFor,
    show (2 : Nat) ≠ 1 by decide, false_and, and_false, ↓reduceIte,
    (resultWords_read width m.step.ctx.fst.mem _ _).2, Nat.min_eq_right (Nat.le_of_lt hGt),
    List.map_cons, List.map_nil,
    Nat.min_eq_left
        (show m.step.ctx.scope.resultTy.size width - width.bytes ≤ width.bytes by omega),
    Flat.Operand.eval, r2.fresh.slots m.step.ctx.mid.nextSlot hSlotLt, r1.post.2, r2.post.2, tSame,
    Nat.add_assoc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt1, Nat.mod_eq_of_lt lt2, beq_self_eq_true]

/-- `emitReturn` returns words that represent the value, and keeps `Inv` but for the cost of its
word loops. A value of no bytes returns no word; a scalar in an operand is its own word; the
bytes of a value of one or two words are read into words by `bytesToWord`; and a wider value is
copied into the hidden buffer, whose address is returned. -/
public theorem emitReturn_ends {width : Width} {c : ReturnCtx width} {after : Alloc}
    {code : Flat.Stmt} (ready : ReturnReady c)
    (lowered : emitReturn c.scope c.src c.mid = .ok (code, after)) :
    ∃ out : ReturnData width, ReturnOut c after code out := by
  obtain ⟨noRef, shape⟩ := ofTy_ok (by simpa [ready.inv.scopeWidth] using ready.cls)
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
  | wide lo hi => exact emitReturn_wide ⟨c, code, after, ready, lowered⟩ hSrc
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
  | word op => exact emitReturn_word ⟨c, code, after, ready, lowered⟩ hSrc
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
    have tBelow := ready.srcBelow t (by simp [hSrc, srcSlots])
    let mkMem (pos : 0 < c.scope.resultTy.size width) : MemReturnStep width :=
      ⟨⟨c, code, after, ready, lowered⟩, t, o, hSrc, pos, enc, fitsAddr pos, readable, tBelow⟩
    rcases shape with ⟨hNone, zero⟩ | ⟨hW1, pos, -⟩ | ⟨hW2, gt, -⟩ | ⟨hHid, gt⟩
    · rw [hSrc] at lowered
      simp only [emitReturn, hNone, M.pure_ok] at lowered
      rw [← lowered.1]
      exact
        ⟨⟨[], c.fst, 0⟩, Nat.zero_le _, rfl, Ends.ret c.fst [], by
          simp [Returns, resultRepresents, hNone, enc, zero, Memory.readBytes], ready.inv⟩
    · exact emitReturn_mem_one (mkMem pos) hW1
    · exact emitReturn_mem_two (mkMem (by omega)) hW2
    · exact emitReturn_mem_hidden (mkMem (by omega)) hHid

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
    obtain ⟨_, cell, hCell⟩ := inp.found.memCell t o hs
    obtain ⟨base, hAt, hRest⟩ := hCell
    obtain ⟨hTy, hPlace, hBase⟩ := hRest
    obtain ⟨-, -, hbRest⟩ := (inp.found.fresh.inv inp.inv).hiddenBuf _ hr
    have disjoint :=
      hbRest.2 cell (List.mem_of_getElem? hAt) ⟨base, a.scope.resultTy.size width, cell.writable⟩
        (by simp [Cell.span, hPlace, hTy])
    rw [← hBase pos] at disjoint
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
    obtain ⟨_, _, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h2.2
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    refine ⟨.slot a.nextSlot, ?_, by simp [TempSrc, Lower.Ty.isWide, hw]⟩
    simpa [Nat.add_assoc] using
      HomeShape.wide (width := width) (ty := .scalar s) (alloc := a) (by simp [Lower.Ty.isWide, hw])
  · simp only [hw, ↓reduceIte] at h
    obtain ⟨_, _, h1⟩ := simBind_ok h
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
    obtain ⟨_, _, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h1.2
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.slot a.nextSlot, .slot rfl rfl, by simp [TempSrc]⟩
  | slice _ _ =>
    simp only [tempFor] at h
    obtain ⟨_, _, h1⟩ := simBind_ok h
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h1.1
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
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
    obtain ⟨_, _, h2⟩ := simBind_ok h1.2
    obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 h2.1
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 h2.2
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2, ← hAfter]
    exact ⟨.frame off, .frame off a1 (by simp) (by simp) h1.1, by simp [TempSrc]⟩

/-- A `HomeShape` with `.none` destination implies the type is `.unit`. -/
private theorem homeShape_none_ty {width : Width} {ty : Ty} {a a' : Alloc} {h : Home}
    {code : Flat.Stmt} (sh : HomeShape width ty a h code .none a') : ty = .unit := by
  cases sh with
  | none hUnit => exact hUnit

/-- A destination stays one in a state whose slots that hold its address are the same. -/
public theorem DestOk.reframe {width : Width} {d : DestCtx width} {fst' : Flat.State width.bits}
    (h : DestOk d.run d.scope d.alloc d.fst d.ty d.dest)
    (kept : ∀ n ∈ destReads d.dest, fst'.frame.slots n = d.fst.frame.slots n) :
    DestOk d.run d.scope d.alloc fst' d.ty d.dest :=
  ⟨h.below, h.fits, by
    rw [destCell_congr kept]
    exact h.fresh, fun a o hd pos => by
    rw [kept a (by simp [hd, destReads])]
    exact h.noWrap a o hd pos⟩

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

/-- Recursive cursor and invariants for `finals_represent`. This is a mix of data and proof-only
evidence. -/
private structure FinalsCursor (width : Width) where
  /-- entry memory where initial target spans were checked -/
  mem : Memory
  /-- path-to-home lookup -/
  homeOf : Path → Option PathHome
  /-- final Flat state whose memory holds updated target bytes -/
  fst : Flat.State width.bits
  /-- final Core state whose cells hold updated target values -/
  st : State
  /-- remaining parameter types -/
  tys : List Ty
  /-- remaining argument values -/
  vals : List Val
  /-- remaining argument spans -/
  spans : List Span
  /-- next target cell index in `st` -/
  next : Nat
  /-- cell index passed to `entryCells` -/
  next' : Nat
  /-- entry cells produced by `entryCells` -/
  en : EntryCells
  /-- final values collected for exclusive parameters -/
  finals : List Val
  /-- trailing spans appended after `spans` -/
  extra : List Span
  /-- `entryCells` succeeds with `en` -/
  entry : entryCells tys vals next' = some en
  /-- initial targets match `spans` -/
  targets : TargetsOk width mem (targetCells tys vals spans) spans en.targets
  /-- every target cell holds its updated Core value in `fst` -/
  held :
    ∀ k c,
      (targetCells tys vals spans)[k]? = some c →
        ∃ v, st.cellAt (next + k) = some v ∧ Holds width homeOf fst c v
  /-- `finalValues` collects `finals` -/
  values : finalValues st tys next = some finals

/-- Slice-parameter step of `finals_represent`. -/
private theorem finals_represent_slice {width : Width} (f : FinalsCursor width)
    (hSlice :
      (match f.tys with
        | .slice _ _ :: _ => true
        | _ => false) =
        true)
    (hTail :
      ∀ f' : FinalsCursor width,
        f'.tys = f.tys.tail →
          finalsRepresent width f'.fst.mem f'.tys (f'.spans ++ f'.extra) f'.finals = true) :
    finalsRepresent width f.fst.mem f.tys (f.spans ++ f.extra) f.finals = true := by
  cases hTys : f.tys with
  | nil => simp [hTys] at hSlice
  | cons ty tys =>
    cases ty with
    | slice ex elem =>
      have entry := f.entry
      have targets := f.targets
      have held := f.held
      have values := f.values
      rw [hTys] at entry targets held values hTail
      cases hVals : f.vals with
      | nil =>
        rw [hVals] at entry
        simp [entryCells] at entry
      | cons v vals =>
        rw [hVals] at entry targets held
        cases v <;> simp only [entryCells, Option.map_eq_some_iff, reduceCtorEq] at entry
        rename_i elems
        obtain ⟨later, laterOk, hEn⟩ := entry
        cases hSpans : f.spans with
        | nil =>
          rw [hSpans, ← hEn] at targets
          simp [targetCells, TargetsOk] at targets
        | cons s spans =>
          rw [hSpans] at targets held
          rw [← hEn] at targets
          simp only [targetCells, TargetsOk] at targets held
          simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
          have stepTail :
            ∀ finals',
              finalValues f.st tys (f.next + 1) = some finals' →
                finalsRepresent width f.fst.mem tys (spans ++ f.extra) finals' = true :=
            fun finals' hr =>
            hTail
              ⟨f.mem, f.homeOf, f.fst, f.st, tys, vals, spans, f.next + 1, f.next' + 1, later,
                finals', f.extra, laterOk, targets.2, fun k c h => by
                simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h, hr⟩
              rfl
          cases ex with
          | false => simpa [finalsRepresent] using stepTail f.finals values
          | true =>
            obtain ⟨w, hw, hold⟩ := held 0 _ rfl
            rw [Nat.add_zero] at hw
            simp only [↓reduceIte, hw] at values
            cases hr : finalValues f.st tys (f.next + 1) <;>
              simp only [hr, reduceCtorEq, Option.some.injEq] at values
            rw [← values]
            unfold Holds at hold
            rw [targets.1.place] at hold
            obtain ⟨bytes, enc, read⟩ := hold
            rw [Ty.encodeIn_eq width f.homeOf _ targets.1.noRef] at enc
            cases hVal : w <;> rw [hVal] at enc
            case agg elems' =>
              obtain ⟨len, -⟩ : _ ∧ _ := by simpa [Ty.encode] using enc
              simp [finalsRepresent, len, enc, read, stepTail _ hr]
            all_goals simp only [Ty.encode, reduceCtorEq] at enc
    | _ => simp [hTys] at hSlice

/-- Reference-parameter step of `finals_represent`. -/
private theorem finals_represent_ref {width : Width} (f : FinalsCursor width)
    (hRef :
      (match f.tys with
        | .ref _ _ :: _ => true
        | _ => false) =
        true)
    (hTail :
      ∀ f' : FinalsCursor width,
        f'.tys = f.tys.tail →
          finalsRepresent width f'.fst.mem f'.tys (f'.spans ++ f'.extra) f'.finals = true) :
    finalsRepresent width f.fst.mem f.tys (f.spans ++ f.extra) f.finals = true := by
  cases hTys : f.tys with
  | nil => simp [hTys] at hRef
  | cons ty tys =>
    cases ty with
    | ref ex target =>
      have entry := f.entry
      have targets := f.targets
      have held := f.held
      have values := f.values
      rw [hTys] at entry targets held values hTail
      cases hVals : f.vals with
      | nil =>
        rw [hVals] at entry
        simp [entryCells] at entry
      | cons v vals =>
        rw [hVals] at entry targets held
        obtain ⟨later, laterOk, hEn⟩ := by
          simpa only [entryCells, Option.map_eq_some_iff] using entry
        cases hSpans : f.spans with
        | nil =>
          rw [hSpans, ← hEn] at targets
          simp [targetCells, TargetsOk] at targets
        | cons s spans =>
          rw [hSpans] at targets held
          rw [← hEn] at targets
          simp only [targetCells, TargetsOk] at targets held
          simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte] at values
          have stepTail :
            ∀ finals',
              finalValues f.st tys (f.next + 1) = some finals' →
                finalsRepresent width f.fst.mem tys (spans ++ f.extra) finals' = true :=
            fun finals' hr =>
            hTail
              ⟨f.mem, f.homeOf, f.fst, f.st, tys, vals, spans, f.next + 1, f.next' + 1, later,
                finals', f.extra, laterOk, targets.2, fun k c h => by
                simpa [Nat.add_assoc, Nat.add_comm 1] using held (k + 1) c h, hr⟩
              rfl
          cases ex with
          | false => simpa [finalsRepresent] using stepTail f.finals values
          | true =>
            obtain ⟨w, hw, hold⟩ := held 0 _ rfl
            rw [Nat.add_zero] at hw
            simp only [↓reduceIte, hw] at values
            cases hr : finalValues f.st tys (f.next + 1) <;>
              simp only [hr, reduceCtorEq, Option.some.injEq] at values
            rw [← values]
            unfold Holds at hold
            rw [targets.1.place] at hold
            obtain ⟨bytes, enc, read⟩ := hold
            rw [Ty.encodeIn_eq width f.homeOf _ targets.1.noRef] at enc
            simp [finalsRepresent, enc, read, stepTail _ hr]
    | _ => simp [hTys] at hRef

/-- The final values of the exclusive references and slices are what the targets' cells hold,
whose bytes are their encodings. -/
private theorem finals_represent {width : Width} {tys : List Ty} (f : FinalsCursor width)
    (hTys : f.tys = tys) :
    finalsRepresent width f.fst.mem f.tys (f.spans ++ f.extra) f.finals = true := by
  match tys with
  | [] =>
    have values := f.values
    rw [hTys] at values ⊢
    simp only [finalValues, Option.some.injEq] at values
    rw [← values]
    simp only [finalsRepresent, List.isEmpty_nil]
  | ty :: tys =>
    cases ty with
    | ref _ _ =>
      exact
        finals_represent_ref f (by simp [hTys]) fun f' h =>
          finals_represent f' (by simpa [hTys] using h)
    | slice _ _ =>
      exact
        finals_represent_slice f (by simp [hTys]) fun f' h =>
          finals_represent f' (by simpa [hTys] using h)
    | unit
    | scalar _
    | arr _ _
    | struct _ _
    | enum _ _
    | slots _ _ =>
      have entry := f.entry
      have targets := f.targets
      have held := f.held
      have values := f.values
      rw [hTys] at entry targets held values ⊢
      cases hVals : f.vals with
      | nil =>
        rw [hVals] at entry
        simp [entryCells] at entry
      | cons v vals =>
        rw [hVals] at entry targets held
        obtain ⟨later, laterOk, hEn⟩ := Option.map_eq_some_iff.1 (by simpa [entryCells] using entry)
        rw [← hEn] at targets
        simp only [finalValues, Ty.isByRef, targetCells] at values targets held
        simpa [finalsRepresent] using
          finals_represent
            ⟨f.mem, f.homeOf, f.fst, f.st, tys, vals, f.spans, f.next, f.next', later, f.finals,
              f.extra, laterOk, targets, held, values⟩
            rfl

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
  obtain ⟨-, -, hbRest⟩ := hReady.inv.hiddenBuf _ hr
  have top := Nat.le_trans hReady.inv.allocated.top hReady.fits
  refine Decidable.byContradiction fun h => ?_
  have hOut :=
    (hbRest.1 (max ((c.fst.frame.slots t).toNat + 0) c.run.hidden) (by omega) (by omega)).1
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

/-- Zero-initializing a slot or pair temporary runs as a `FreshPhase`, changing only fresh slots
and keeping `destReads`. -/
private theorem fn_init_dest {width : Width} {c : InvStateCtx width} {l : LetHomeTarget} {src : Src}
    (srcIs : TempSrc width l.var.ty l.dest src)
    (temp : LetHome c.run c.scope c.alloc l.after l.var l.dest c.flatState) :
    FreshPhase c.run.flat c.alloc c.alloc
      (match l.dest with
      | .slot n => .mov n (.imm 0)
      | .pair n => .seq (.mov n (.imm 0)) (.mov (n + 1) (.imm 0))
      | _ => .skip)
      c.flatState
      (fun fst2 => ∀ n ∈ destReads l.dest, fst2.frame.slots n = c.flatState.frame.slots n) := by
  rcases srcIs with ⟨hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, hD, -⟩ | ⟨n, _, hD, -⟩ | ⟨t, hD, -⟩
  · rw [hD]
    exact FreshPhase.skip fun _ _ => rfl
  · have hSlots := temp.slotsAbove
    rw [hD] at hSlots ⊢
    exact
      FreshPhase.of_mov (hSlots n (by simp [destSlots])) (Alloc.Grows.refl _) (by simp [destReads])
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

/-- Shared function-boundary bundle at body entry, combining entry context, lowered parts, Core
meaning, and invariants for `Before`, return handling, and `Realises` assembly. This is a mix of
data and proof-only evidence. -/
private structure FnBoundary (width : Width) where
  /-- function entry context -/
  entry : Entry width
  /-- unpacked lowered function -/
  lowered : FnLowered
  /-- unpacked Core meaning data -/
  meaning : FnMeaningData
  /-- Core call result -/
  callRes : CallResult
  /-- checked type of the body -/
  tyBody : Option Ty
  /-- Flat state at body entry -/
  fstStart : Flat.State width.bits
  /-- entry obligations hold -/
  ok : entry.Ok
  /-- function-level premises -/
  premises : Premises width entry.core entry.flat entry.fn entry.flatFn entry.dataAddr entry.free
  /-- lowering obligations -/
  lOk : FnLoweredOk width entry.fn entry.conv entry.flatFn lowered
  /-- meaning obligations -/
  mOk : FnMeaningOk entry.core entry.fn entry.vals entry.world callRes meaning
  /-- body typechecks to `tyBody` -/
  typed :
    Check.typeOf
        { width, vars := entry.fn.sig.params.reverse.map (⟨·, .param⟩),
          result := entry.fn.sig.result, inLoop := false, callable := callSites entry.fn.body }
        entry.fn.body =
      .ok tyBody
  /-- any normal body type equals `entry.fn.sig.result` -/
  tyIs : ∀ t, tyBody = some t → t = entry.fn.sig.result
  /-- body borrow-checks -/
  borrowed :
    ∃ r,
      Borrow.borrowExp
          { width, vars := entry.fn.sig.params.reverse.map (⟨·, .param⟩),
            result := entry.fn.sig.result, inLoop := false, callable := callSites entry.fn.body }
          [] [] entry.fn.body =
        .ok r
  /-- parameter variable types match signature -/
  paramTys : lowered.params.vars.map Var.ty = entry.fn.sig.params
  /-- parameter variables are read-only -/
  paramW : ∀ v ∈ lowered.params.vars, v.writable = false
  /-- temporary source matches destination -/
  srcIs : TempSrc width entry.fn.sig.result lowered.dest lowered.src
  /-- `.none` destination implies `Unit` result type -/
  noneUnit : lowered.dest = .none → entry.fn.sig.result = .unit
  /-- any allocator growing to `afterRet` fits in `dataBytes` -/
  fitsAt : ∀ a, Alloc.Grows a lowered.afterRet → a.dataMax ≤ entry.run.dataBytes
  /-- state invariant holds at body entry -/
  invStart :
    Inv entry.run { entry.scope with vars := lowered.params.vars.reverse } lowered.afterTemp
      ⟨meaning.cells.params.reverse ++ meaning.cells.targets.reverse, entry.world, 0⟩ fstStart
  /-- destination is valid at body entry -/
  destStart :
    DestOk entry.run { entry.scope with vars := lowered.params.vars.reverse } lowered.afterTemp
      fstStart entry.fn.sig.result lowered.dest

/-- Post-body return outcome combining normal fallthrough and explicit `return`. This is
proof-only evidence. -/
private structure FnBodyRetOut {width : Width} (p : FnBoundary width) (data : ReturnData width) :
    Prop where
  /-- work charged stays within `p.entry.flatFn.work` -/
  workLe : data.charged ≤ p.entry.flatFn.work
  /-- body followed by `retCode` ends with `.ret data.vals` -/
  ends :
    Ends p.entry.flat (seqs [p.lowered.bodyCode, p.lowered.retCode]) p.fstStart
      (.ret data.vals { data.fstOut with cost := data.fstOut.cost + data.charged })
  /-- returned words and memory represent `p.meaning.result` -/
  returns :
    Returns p.entry.run { p.entry.scope with vars := p.lowered.params.vars.reverse }
      p.meaning.result data.vals data.fstOut.mem
  /-- state invariant holds at `data.fstOut` -/
  inv :
    Inv p.entry.run { p.entry.scope with vars := p.lowered.params.vars.reverse } p.lowered.afterTemp
      p.meaning.out.state data.fstOut

/-- A function's lowered body and checked metadata satisfy `Before`. -/
private theorem fn_sim_before {width : Width} (p : FnBoundary width) :
    Before p.entry.run
      ⟨{ p.entry.scope with vars := p.lowered.params.vars.reverse }, p.lowered.dest,
        p.lowered.afterTemp, p.lowered.afterBody, p.lowered.bodyCode⟩
      ⟨{ width, vars := p.entry.fn.sig.params.reverse.map (⟨·, .param⟩),
         result := p.entry.fn.sig.result, inLoop := false, callable := callSites p.entry.fn.body },
        p.tyBody, [], []⟩
      p.entry.fn.body
      ⟨p.meaning.cells.params.reverse ++ p.meaning.cells.targets.reverse, p.entry.world, 0⟩
      p.fstStart := by
  have g4 :=
    grows_emitReturn _ p.lowered.src p.lowered.afterBody p.lowered.retCode p.lowered.afterRet
      p.lOk.retOk
  have prem :
    Borrow.NoAlias.Premises p.entry.core (callSites p.entry.fn.body) p.entry.fn p.entry.vals :=
    ⟨by simpa [p.premises.sameWidth] using p.premises.checked.1, by
      simpa [p.premises.sameWidth] using p.premises.checked.2,
      callView_refFree
        ⟨width, p.entry.fn.sig, p.entry.conv, p.entry.vals, p.entry.words, p.entry.mem⟩
        p.ok.represents,
      p.premises.calleesRefFree⟩
  exact
    { lowered := p.lOk.bodyOk, fits := p.fitsAt _ g4,
      workFits := by
        show _ ≤ p.entry.flatFn.work
        rw [← p.lOk.fnEq]
        exact g4.work
      typed := p.typed, borrowed := p.borrowed
      agrees :=
        ⟨rfl, by simp [List.map_reverse, Function.comp_def, p.paramTys], rfl, rfl,
          (ofSig_parts p.ok.conv).2, by
          simp only [List.map_map, Function.comp_def]
          rw [← p.paramTys, List.map_reverse, List.map_reverse, List.map_map]
          congr 1
          exact List.map_congr_left fun v h => by simp [p.paramW v h]⟩
      callees :=
        ⟨p.premises.callees, p.premises.externs, p.premises.syscalls, p.premises.sameOracle⟩
      inv := p.invStart
      sound := fun visit mem =>
        have fnMem :
          visit ∈ Borrow.NoAlias.fnVisits p.entry.core p.entry.fn p.entry.vals p.entry.world := by
          unfold Borrow.NoAlias.fnVisits
          rw [p.mOk.hen]
          exact mem
        ⟨by
          simpa [p.premises.sameWidth] using
            Borrow.NoAlias.statement p.entry.core _ p.entry.fn p.entry.vals p.entry.world prem visit
              fnMem,
          Borrow.NoAlias.valueNoEscape p.entry.core _ p.entry.fn p.entry.vals p.entry.world prem
            visit fnMem⟩
      dest := fun t ht => by
        rw [p.tyIs t ht]
        exact p.destStart }

/-- A body's `Finish` yields `FnBodyRetOut` via `emitReturn` on normal fallthrough or directly on
`.ret`. -/
private theorem fn_body_return {width : Width} (p : FnBoundary width) {fuel : Nat}
    (finish :
      Finish p.entry.run { p.entry.scope with vars := p.lowered.params.vars.reverse }
        p.lowered.afterTemp p.tyBody p.lowered.dest p.fstStart p.meaning.out
        (Flat.exec p.entry.flat fuel p.lowered.bodyCode p.fstStart)) :
    ∃ data : ReturnData width, FnBodyRetOut p data := by
  have g3 := simGrows_lowerExp p.lOk.bodyOk
  have g4 :=
    grows_emitReturn _ p.lowered.src p.lowered.afterBody p.lowered.retCode p.lowered.afterRet
      p.lOk.retOk
  cases hx : Flat.exec p.entry.flat fuel p.lowered.bodyCode p.fstStart <;> rw [hx] at finish
  case normal fstB =>
    obtain ⟨keeps, sig⟩ := finish
    cases hs : p.meaning.out.signal with
    | normal v =>
      rw [hs] at sig
      have hRes := p.mOk.sigResult
      obtain rfl : v = p.meaning.result := by simpa [hs, Signal.result] using hRes
      obtain ⟨tyInfo, invB, holdsB⟩ := sig
      obtain ⟨t, ht, unitOk⟩ := tyInfo
      obtain rfl := p.tyIs t ht
      obtain ⟨retData, hOut⟩ :=
        emitReturn_ends (c :=
          ⟨p.entry.run, { p.entry.scope with vars := p.lowered.params.vars.reverse },
            p.lowered.afterTemp, p.lowered.afterBody, p.meaning.out.state, fstB, p.lowered.src,
            p.meaning.result⟩)
          (tempReady
            ⟨⟨invB,
                DestOk.reframe (d :=
                  ⟨p.entry.run, { p.entry.scope with vars := p.lowered.params.vars.reverse },
                    p.lowered.afterTemp, p.fstStart, p.entry.fn.sig.result, p.lowered.dest⟩)
                  p.destStart (keeps.reads p.destStart),
                p.fitsAt _ (g3.trans g4)⟩,
              p.srcIs, fun h => ⟨p.noneUnit h, unitOk (p.noneUnit h)⟩, fun cell hc =>
              holdsB _ cell ht hc⟩
            (ofSig_parts p.ok.conv).2 g3.slots)
          p.lOk.retOk
      have workEq : p.lowered.afterRet.work = p.entry.flatFn.work :=
        congrArg Flat.Fn.work p.lOk.fnEq
      exact
        ⟨retData, by simpa [workEq] using hOut.workLe, Ends.seqs_cons ⟨fuel, hx⟩ hOut.ends,
          hOut.returns, hOut.inv⟩
    | _ =>
      rw [hs] at sig
      exact sig.elim
  case branch d fstB =>
    obtain ⟨_, hSig, _⟩ := finish
    have hRes := p.mOk.sigResult
    rcases hSig with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h, Signal.result] at hRes
  case ret vals' fstF =>
    obtain ⟨v, hs, hRet⟩ := finish
    have hRes := p.mOk.sigResult
    obtain rfl : v = p.meaning.result := by simpa [hs, Signal.result] using hRes
    exact
      ⟨⟨vals', fstF, 0⟩, Nat.zero_le _,
        Ends.seqs_stop (ys := [p.lowered.retCode]) ⟨by simp, fuel, hx⟩ (by simp), hRet.1, hRet.2⟩
  all_goals exact finish.elim

/-- Final memory after leaving the frame represents the final values of mutable parameters. -/
private theorem fn_sim_realises_finals {width : Width} (p : FnBoundary width)
    {data : ReturnData width} (retOut : FnBodyRetOut p data) :
    finalsRepresent width (leaveFrame data.fstOut.mem p.entry.dataAddr p.entry.flatFn.dataBytes)
        p.entry.fn.sig.params p.entry.view.spans p.meaning.finals =
      true := by
  rw [p.ok.spansEq]
  let sc : Scope := { p.entry.scope with vars := p.lowered.params.vars.reverse }
  refine
    finals_represent
      ⟨p.entry.mem, homeIn p.entry.run sc,
        { data.fstOut with
          mem := leaveFrame data.fstOut.mem p.entry.dataAddr p.entry.flatFn.dataBytes },
        p.meaning.out.state, p.entry.fn.sig.params, p.entry.vals, p.entry.args.spans, 0, 0,
        p.meaning.cells, p.meaning.finals, (Lower.hiddenSpan p.entry.conv p.entry.words).toList,
        p.mOk.hen, p.ok.targets p.mOk.hen, fun k c h => ?_, p.mOk.finalsOk⟩
      rfl
  obtain ⟨klt, idx⟩ :=
    cellAt_index (cells := cellsOf p.entry.run sc)
      (by
        rw [cellsOf,
          show
            p.entry.run.targets =
              (targetCells p.entry.fn.sig.params p.entry.vals p.entry.args.spans).reverse
            from rfl,
          cellAt_targets (List.getElem?_eq_some_iff.1 h).1]
        exact h)
  have same : p.meaning.out.state.cells.length = (cellsOf p.entry.run sc).length :=
    retOut.inv.cells.1
  obtain ⟨v, hv⟩ :
    ∃ v, p.meaning.out.state.cells[(cellsOf p.entry.run sc).length - 1 - k]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact
    ⟨v, by
      rw [Nat.zero_add, State.cellAt_index (by omega), same]
      exact hv,
      Holds.congrMem (c := ⟨homeIn p.entry.run sc, data.fstOut, c, v⟩)
        (retOut.inv.cells.2 _ _ _ idx hv) rfl fun _s _hs _a _ha => rfl⟩

/-- A completed return yields the `Runs` and `Represents` witnesses of `fn_sim`. -/
private theorem fn_sim_realises {width : Width} (p : FnBoundary width) {data : ReturnData width}
    (retOut : FnBodyRetOut p data)
    (ran :
      Ends p.entry.flat p.entry.flatFn.body p.entry.start
        (.ret data.vals { data.fstOut with cost := data.fstOut.cost + data.charged })) :
    ∃ flatOut : CallOutcome width.bits,
      Runs width p.entry.flat p.entry.flatFn p.entry.dataAddr
          (tickBoundAt width p.entry.fn p.entry.flatFn p.entry.vals) p.entry.world p.entry.words
          p.entry.mem flatOut ∧
        Represents width p.entry.free p.entry.fn.sig p.entry.conv p.entry.words p.entry.mem
          p.entry.view.spans ⟨p.meaning.result, p.meaning.finals, p.meaning.out.state.world⟩
          flatOut := by
  obtain ⟨_, fuelAll, ran⟩ := ran
  have len : data.vals.length = p.entry.flatFn.results := by
    rw [← List.length_map (f := BitVec.toNat),
      resultRepresents_length
        ⟨width, p.entry.conv.result, p.entry.fn.sig.result, p.meaning.result, [p.entry.run.hidden],
          data.vals.map BitVec.toNat,
          leaveFrame data.fstOut.mem p.entry.dataAddr p.entry.flatFn.dataBytes⟩
        retOut.returns,
      ← p.lOk.fnEq]
    rfl
  have params' : (p.entry.words.map (BitVec.ofNat width.bits)).length = p.entry.flatFn.params := by
    rw [List.length_map, p.ok.parts.1, ← p.lOk.fnEq]
  obtain ⟨_, hBlock, _⟩ := p.premises.placed
  refine
    ⟨⟨data.vals, leaveFrame data.fstOut.mem p.entry.dataAddr p.entry.flatFn.dataBytes,
        data.fstOut.world⟩,
      ⟨fuelAll, data.fstOut.cost + data.charged, ?_, ?_⟩,
      ⟨retOut.inv.world, ?_, fn_sim_realises_finals p retOut, ?_, fun a nf ns =>
        retOut.inv.untouched a nf ns⟩⟩
  · simp only [Flat.Fn.run, params', ne_eq, not_true_eq_false, ↓reduceIte,
      enterFrame_ok (fun a lo hi => p.ok.free a (hBlock a lo hi))]
    dsimp only [Entry.start] at ran
    rw [ran]
    simp [len]
  · have hSteps1 : p.meaning.out.state.steps ≤ p.entry.fn.body.stepBound width := by
      simpa [p.premises.sameWidth] using
        Exp.eval_steps_le p.entry.core p.entry.fn.body _ p.meaning.out p.mOk.evalBody
    have hSteps2 :=
      Fn.steps_le_sized
        ⟨p.entry.core, p.entry.fn, p.entry.vals, p.meaning.cells, p.entry.world, p.meaning.out⟩
        p.mOk.hen p.mOk.evalBody
    dsimp only at hSteps2
    have hc := charge_le retOut.inv.cost retOut.workLe
    rw [show p.entry.run.work = p.entry.flatFn.work from rfl] at hc
    have hMul :=
      Nat.mul_le_mul_left (p.entry.flatFn.work + 1)
        (Nat.add_le_add (Nat.le_min.2 ⟨hSteps1, hSteps2⟩) (by decide : 1 ≤ 2))
    dsimp only [tickBoundAt]
    omega
  · have hRet := retOut.returns
    dsimp only [Returns, Entry.scope] at hRet
    cases hCls : p.entry.conv.result with
    | hidden b =>
      obtain ⟨_, hw, -⟩ := p.ok.hiddenSpan hCls
      rw [hCls] at hRet
      rw [hw]
      simp only [resultRepresents, leaveFrame, Memory.readBytes] at hRet ⊢
      cases hEnc : Ty.encode width p.entry.fn.sig.result p.meaning.result with
      | none => simp [hEnc] at hRet
      | some bytes => simpa [hEnc] using hRet
    | _ =>
      rw [hCls] at hRet
      exact hRet
  · show data.fstOut.mem.regions.erase _ = p.entry.mem.regions
    rw [retOut.inv.regions]
    exact List.erase_cons_head _ _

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

/-- Extracts body typecheck and borrow-check facts from `Check.fn` and `Borrow.fn`. -/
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
  let sc : Scope := { e.scope with vars := l.params.vars.reverse }
  let st0 : State := ⟨md.cells.params.reverse ++ md.cells.targets.reverse, e.world, 0⟩
  let tgt : LetHomeTarget := ⟨⟨c.fn.sig.result, home, true⟩, l.tempCode, l.dest, l.afterTemp⟩
  obtain ⟨fstQ, reachQ, hTemp⟩ :=
    letHome (c := ⟨e.run, sc, l.afterParams, st0, fstP⟩) invP tgt shape (fitsAt _ (g3.trans g4))
  obtain ⟨fst2, initOut⟩ :=
    fn_init_dest (c := ⟨e.run, sc, l.afterParams, st0, fstQ⟩) (l := tgt) srcIs hTemp.home
  obtain ⟨tyB, hChk⟩ := fn_checked_body convOk premises.checked
  have noneUnit : l.dest = .none → c.fn.sig.result = .unit := fun h =>
    homeShape_none_ty (by simpa [h] using shape)
  let bound : FnBoundary width :=
    ⟨e, l, md, r, tyB, fst2, ok, premises, lOk, mOk, hChk.typed, hChk.tyIs, hChk.borrowed, paramTys,
      paramW, srcIs, noneUnit, fitsAt,
      ((hTemp.fresh.trans initOut.fresh).inv invP).realloc (invP.allocated.grow g2),
      DestOk.reframe (d := ⟨e.run, sc, l.afterTemp, fstQ, c.fn.sig.result, l.dest⟩) hTemp.home.dest
        initOut.post⟩
  obtain ⟨fuel, finish⟩ := simBody e.run _ _ _ fst2 md.out (fn_sim_before bound) mOk.evalBody
  obtain ⟨retData, retOut⟩ := fn_body_return bound finish
  have ran :
    Ends c.flat c.flatFn.body e.start
      (.ret retData.vals
        { retData.fstOut with cost := retData.fstOut.cost + retData.charged }) := by
    rw [← lOk.fnEq]
    exact Ends.seqs_cons reachP (Ends.seqs_cons reachQ (Ends.seqs_cons initOut.reaches retOut.ends))
  exact fn_sim_realises bound retOut ran

end Millipede.Lower.Sim
