module

public import Millipede.Compile.LowerSimWide
import Millipede.Compile.LowerSimWideBinArith
import Millipede.Core.Sem

/-!
# Simulation of wide 64-bit binary operations on 32-bit targets

Simulation proofs for shifts, division, modulo, and top-level dispatch of `binWideCode`.
`binWide_shl_reaches` handles 64-bit left shifts, `binWide_shr_reaches` handles logical and
arithmetic right shifts, `binWide_udiv_reaches` and `binWide_sdiv_reaches` handle unsigned and
signed 64-bit division and modulo, and `binWideCode_reaches` dispatches all non-comparison 64-bit
binary operators.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The MSB of the high 32-bit limb equals the MSB of the full 64-bit value. -/
private theorem msb_div_pow32 (a : Nat) :
    (BitVec.ofNat 32 (a / 2 ^ 32)).msb = (BitVec.ofNat 64 a).msb := by
  simp only [BitVec.msb, BitVec.getMsbD, BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow]
  rw [show 32 - 1 - 0 = 31 by decide, show 64 - 1 - 0 = 63 by decide, show 32 + 31 = 63 by decide]
  rfl

/-- Two 32-bit words whose low 32 bits agree are equal. -/
private theorem bv32_eq_of_testBit {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : ∀ k < 32, x.testBit k = y.testBit k) : BitVec.ofNat 32 x = BitVec.ofNat 32 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · exact h k hk
  · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hpow),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy hpow)]

/-- Writing a slot at or above an operand's slot bound preserves its evaluation. -/
private theorem eval_set_ge {f : Flat.Frame 32} {op : Flat.Operand} {n s : Nat} {v : Word 32}
    (hbel : ∀ k ∈ operandSlots op, k < n) (hge : n ≤ s) : op.eval (f.set s v) = op.eval f :=
  operand_eval_congr op fun k hk => by
    have := hbel k hk
    simp [Frame.set_slots, show k ≠ s by omega]

/-- Writing a slot not mentioned by an operand preserves its evaluation. -/
private theorem eval_set_not_mem {f : Flat.Frame 32} {op : Flat.Operand} {s : Nat} {v : Word 32}
    (hnot : s ∉ operandSlots op) : op.eval (f.set s v) = op.eval f :=
  operand_eval_congr op fun k hk => by simp [Frame.set_slots, ne_of_not_mem hnot hk]

/-- Distinct slot indices do not collide in `operandSlots`. -/
private theorem slot_not_mem_ne {a b : Nat} (h : a ≠ b) : a ∉ operandSlots (.slot b) := by
  simp [operandSlots, h]

/-- The unsigned magnitude of a signed 64-bit value fits in 64 bits. -/
private theorem sdiv_abs_lt {x : Nat} (hx : x < 2 ^ 64) :
    (if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64) < 2 ^ 64 := by
  split
  · omega
  · exact Nat.mod_lt _ (by decide)

/-- The unsigned magnitude of a nonzero signed 64-bit value is positive. -/
private theorem sdiv_abs_pos {x : Nat} (hx : x < 2 ^ 64) (hne : x ≠ 0) :
    0 < (if x < 2 ^ 63 then x else (2 ^ 64 - x) % 2 ^ 64) := by
  split
  · omega
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x < 2 ^ 64)]
    omega

/-- Preconditions for the zero-shift branch of `binWideCode`. This is proof-only evidence. -/
private structure ShiftZeroReq (c : WideBinCtx) (elseBranch : Flat.Stmt) : Prop where
  /-- lowered shift code has the zero-check `ite` shape -/
  codeEq :
    seqs
        [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
          .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
            elseBranch] =
      c.code
  /-- slot counter does not decrease -/
  nextLe : c.alloc.nextSlot ≤ c.after.nextSlot
  /-- work bound does not decrease -/
  workLe : c.alloc.work ≤ c.after.work
  /-- work bound is unchanged -/
  workEq : c.after.work = c.alloc.work
  /-- operand slots, disjointness, and input values -/
  args :
    WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame c.lhsVal
      c.rhsVal
  /-- shift amount evaluates to 0 -/
  rhsZero : c.rhsLo.eval c.startState.frame = 0#32
  /-- expected result equals `lhsVal` -/
  valEq : valNumber c.resultVal = c.lhsVal

/-- Simulates the zero-shift branch where `binWideCode` copies the input limbs unchanged. -/
private theorem binWide_shift_zero {c : WideBinCtx} {elseBranch : Flat.Stmt}
    (req : ShiftZeroReq c elseBranch) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  let isZero := c.alloc.nextSlot
  let s1 :=
    { c.startState with
      frame :=
        c.startState.frame.set isZero (Flat.BinOp.eq.eval (c.rhsLo.eval c.startState.frame) 0#32) }
  have his1 : s1.frame.slots isZero = 1#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, req.rhsZero, Flat.BinOp.eval]
    rfl
  let branch := seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi]
  let fr :=
    (s1.frame.set c.dstLo (c.lhsLo.eval s1.frame)).set c.dstHi
      (c.lhsHi.eval (s1.frame.set c.dstLo (c.lhsLo.eval s1.frame)))
  have hexec : execPure s1.frame branch = some fr := by
    simp only [execPure, seqs, Option.bind_some, branch, fr]
  have hreach : Reaches c.flatCtx c.code c.startState { s1 with frame := fr } := by
    rw [← req.codeEq]
    exact
      Reaches.seqs_cons (ss := [_]) (Reaches.bin c.startState isZero .eq c.rhsLo (.imm 0))
        (Reaches.ite_true
          (by
            change s1.frame.slots isZero ≠ 0
            rw [his1]
            decide)
          (Reaches.of_execPure hexec))
  have halo1 : c.lhsLo.eval s1.frame = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_ge args.aloBelow (Nat.le_refl _), args.halo]
  have hahi2 :
    c.lhsHi.eval (s1.frame.set c.dstLo (c.lhsLo.eval s1.frame)) =
      BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_not_mem args.rloNot.ahi, eval_set_ge args.ahiBelow (Nat.le_refl _), args.hahi]
  exact
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s1, fr,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hreach, hexec, fun k hk _ _ => by
        dsimp only at hk
        simp [s1, Frame.set_slots, show k ≠ isZero by omega], rfl, rfl, rfl, rfl, fun k _ h1 h2 =>
        by simp [branch, pureWrites, seqs, h1, h2], by
        simp [fr, Frame.set_slots, args.hrNe, halo1, req.valEq], by
        simp [fr, Frame.set_slots, hahi2, req.valEq]⟩

/-- Output of the nonzero shift guard prefix computing `isZero` and `lt32`. This is proof-only
evidence. -/
private structure ShiftGuardOut (c : WideBinCtx) (s1 s2 : Flat.State 32) : Prop where
  /-- first comparison reaches `s1` -/
  reachIsZero : Reaches c.flatCtx (.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0)) c.startState s1
  /-- `isZero` slot is 0 -/
  isZero0 : s1.frame.slots c.alloc.nextSlot = 0#32
  /-- second comparison reaches `s2` -/
  reachLt32 : Reaches c.flatCtx (.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32)) s1 s2
  /-- `lt32` slot holds `if rhsVal < 32 then 1 else 0` -/
  lt32Val : s2.frame.slots (c.alloc.nextSlot + 1) = if c.rhsVal < 32 then 1#32 else 0#32
  /-- low left-hand operand still evaluates to `lhsVal % 2 ^ 32` -/
  lhsLo2 : c.lhsLo.eval s2.frame = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32)
  /-- high left-hand operand still evaluates to `lhsVal / 2 ^ 32` -/
  lhsHi2 : c.lhsHi.eval s2.frame = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)
  /-- shift-count operand still evaluates to `rhsVal` -/
  rhsLo2 : c.rhsLo.eval s2.frame = BitVec.ofNat 32 c.rhsVal
  /-- pre-existing slots are preserved in `s2` -/
  pres2 : ∀ k < c.alloc.nextSlot, s2.frame.slots k = c.startState.frame.slots k
  /-- `dataAddr` is preserved in `s2` -/
  dataAddr2 : s2.frame.dataAddr = c.startState.frame.dataAddr
  /-- memory is preserved in `s2` -/
  mem2 : s2.mem = c.startState.mem
  /-- external world is preserved in `s2` -/
  world2 : s2.world = c.startState.world
  /-- cost is preserved in `s2` -/
  cost2 : s2.cost = c.startState.cost

/-- Simulates the two-comparison guard prefix for nonzero 64-bit shifts. -/
private theorem binWide_shift_nonzero {c : WideBinCtx}
    (args :
      WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame
        c.lhsVal c.rhsVal)
    (hbPos : 0 < c.rhsVal) (hbLt64 : c.rhsVal < 64)
    (hbloB : c.rhsLo.eval c.startState.frame = BitVec.ofNat 32 c.rhsVal) :
    ∃ s1 s2, ShiftGuardOut c s1 s2 := by
  let isZero := c.alloc.nextSlot
  let lt32 := c.alloc.nextSlot + 1
  let s1 :=
    { c.startState with
      frame :=
        c.startState.frame.set isZero (Flat.BinOp.eq.eval (c.rhsLo.eval c.startState.frame) 0#32) }
  let s2 :=
    { s1 with frame := s1.frame.set lt32 (Flat.BinOp.ult.eval (c.rhsLo.eval s1.frame) 32#32) }
  have hneBv : BitVec.ofNat 32 c.rhsVal ≠ 0#32 := by
    intro heq
    have hNat := congrArg BitVec.toNat heq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32)] at hNat
    omega
  have his0 : s1.frame.slots isZero = 0#32 := by
    simp only [s1, Frame.set_slots, ↓reduceIte, hbloB, Flat.BinOp.eval, hneBv, ↓reduceIte]
    rfl
  have hs1Pres : ∀ k < c.alloc.nextSlot, s1.frame.slots k = c.startState.frame.slots k :=
    fun k hk => by simp [s1, Frame.set_slots, show k ≠ isZero by omega]
  have hs2Pres : ∀ k < c.alloc.nextSlot, s2.frame.slots k = c.startState.frame.slots k :=
    fun k hk => by simp [s2, s1, Frame.set_slots, show k ≠ lt32 by omega, show k ≠ isZero by omega]
  have hblo1 : c.rhsLo.eval s1.frame = BitVec.ofNat 32 c.rhsVal := by
    rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.rhsLo, c.startState.frame, s1.frame⟩)
        args.bloBelow ⟨args.rloNot.blo, args.rhiNot.blo⟩ (fun k hk _ _ => hs1Pres k hk),
      hbloB]
  have hlt32 : s2.frame.slots lt32 = if c.rhsVal < 32 then 1#32 else 0#32 := by
    simp only [s2, Frame.set_slots, ↓reduceIte, hblo1, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32), show (32#32).toNat = 32 by decide]
    split <;> rfl
  refine
    ⟨s1, s2, Reaches.bin c.startState isZero .eq c.rhsLo (.imm 0), his0,
      Reaches.bin s1 lt32 .ult c.rhsLo (.imm 32), hlt32, ?_, ?_, ?_, hs2Pres, rfl, rfl, rfl, rfl⟩
  · rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.lhsLo, c.startState.frame, s2.frame⟩)
        args.aloBelow ⟨args.rloNot.alo, args.rhiNot.alo⟩ (fun k hk _ _ => hs2Pres k hk),
      args.halo]
  · rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.lhsHi, c.startState.frame, s2.frame⟩)
        args.ahiBelow ⟨args.rloNot.ahi, args.rhiNot.ahi⟩ (fun k hk _ _ => hs2Pres k hk),
      args.hahi]
  · rw [binWide_hop_eval (hop := ⟨c.alloc, c.dstLo, c.dstHi, c.rhsLo, c.startState.frame, s2.frame⟩)
        args.bloBelow ⟨args.rloNot.blo, args.rhiNot.blo⟩ (fun k hk _ _ => hs2Pres k hk),
      hbloB]

/-- Context for assembling the nested `ite` reachability of a nonzero shift branch. This is data. -/
private structure ShiftIteCtx where
  /-- wide binary context -/
  base : WideBinCtx
  /-- zero-shift branch statement -/
  thenB : Flat.Stmt
  /-- `< 32` shift branch statement -/
  ltBranch : Flat.Stmt
  /-- `≥ 32` shift branch statement -/
  geBranch : Flat.Stmt
  /-- state after `isZero` test -/
  s1 : Flat.State 32
  /-- state after `lt32` test -/
  s2 : Flat.State 32
  /-- final state -/
  endState : Flat.State 32

/-- Composes the shift guard prefix with the `rhsVal < 32` branch. -/
private theorem binWide_shift_ite_true {ctx : ShiftIteCtx}
    (guard : ShiftGuardOut ctx.base ctx.s1 ctx.s2) (hlt : ctx.base.rhsVal < 32)
    (hb : Reaches ctx.base.flatCtx ctx.ltBranch ctx.s2 ctx.endState) :
    Reaches ctx.base.flatCtx
      (seqs
        [.bin ctx.base.alloc.nextSlot .eq ctx.base.rhsLo (.imm 0),
          .ite (.slot ctx.base.alloc.nextSlot) ctx.thenB
            (seqs
              [.bin (ctx.base.alloc.nextSlot + 1) .ult ctx.base.rhsLo (.imm 32),
                .ite (.slot (ctx.base.alloc.nextSlot + 1)) ctx.ltBranch ctx.geBranch])])
      ctx.base.startState ctx.endState := by
  have hlt1 : ctx.s2.frame.slots (ctx.base.alloc.nextSlot + 1) = 1#32 := by
    simpa [hlt] using guard.lt32Val
  exact
    Reaches.seqs_cons (ss := [_]) guard.reachIsZero
      (Reaches.ite_false
        (by
          change ctx.s1.frame.slots ctx.base.alloc.nextSlot = 0
          rw [guard.isZero0]
          rfl)
        (Reaches.seqs_cons (ss := [_]) guard.reachLt32
          (Reaches.ite_true
            (by
              change ctx.s2.frame.slots (ctx.base.alloc.nextSlot + 1) ≠ 0
              rw [hlt1]
              decide)
            hb)))

/-- Composes the shift guard prefix with the `32 ≤ rhsVal` branch. -/
private theorem binWide_shift_ite_false {ctx : ShiftIteCtx}
    (guard : ShiftGuardOut ctx.base ctx.s1 ctx.s2) (hge : ¬(ctx.base.rhsVal < 32))
    (hb : Reaches ctx.base.flatCtx ctx.geBranch ctx.s2 ctx.endState) :
    Reaches ctx.base.flatCtx
      (seqs
        [.bin ctx.base.alloc.nextSlot .eq ctx.base.rhsLo (.imm 0),
          .ite (.slot ctx.base.alloc.nextSlot) ctx.thenB
            (seqs
              [.bin (ctx.base.alloc.nextSlot + 1) .ult ctx.base.rhsLo (.imm 32),
                .ite (.slot (ctx.base.alloc.nextSlot + 1)) ctx.ltBranch ctx.geBranch])])
      ctx.base.startState ctx.endState := by
  have hlt0 : ctx.s2.frame.slots (ctx.base.alloc.nextSlot + 1) = 0#32 := by
    simpa [hge] using guard.lt32Val
  exact
    Reaches.seqs_cons (ss := [_]) guard.reachIsZero
      (Reaches.ite_false
        (by
          change ctx.s1.frame.slots ctx.base.alloc.nextSlot = 0
          rw [guard.isZero0]
          rfl)
        (Reaches.seqs_cons (ss := [_]) guard.reachLt32
          (Reaches.ite_false
            (by
              change ctx.s2.frame.slots (ctx.base.alloc.nextSlot + 1) = 0
              rw [hlt0]
              rfl)
            hb)))

/-- Lowered `shl` statement shape for `WideBinCtx`. -/
private def shlCodeOf (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
      .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
        (seqs
          [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
            .ite (.slot (c.alloc.nextSlot + 1))
              (seqs
                [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
                  .bin (c.alloc.nextSlot + 4) .shr c.lhsLo (.slot (c.alloc.nextSlot + 2)),
                  .bin c.dstHi .shl c.lhsHi c.rhsLo,
                  .bin c.dstHi .bor (.slot c.dstHi) (.slot (c.alloc.nextSlot + 4)),
                  .bin c.dstLo .shl c.lhsLo c.rhsLo])
              (seqs
                [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
                  .bin c.dstHi .shl c.lhsLo (.slot (c.alloc.nextSlot + 3)),
                  .mov c.dstLo (.imm 0)])])]

/-- Lowered `shr` statement shape for `WideBinCtx`. -/
private def shrCodeOf (c : WideBinCtx) : Flat.Stmt :=
  seqs
    [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
      .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
        (seqs
          [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
            .ite (.slot (c.alloc.nextSlot + 1))
              (seqs
                [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
                  .bin (c.alloc.nextSlot + 4) .shl c.lhsHi (.slot (c.alloc.nextSlot + 2)),
                  .bin c.dstLo .shr c.lhsLo c.rhsLo,
                  .bin c.dstLo .bor (.slot c.dstLo) (.slot (c.alloc.nextSlot + 4)),
                  .bin c.dstHi (if c.scalarTy.signed then .sar else .shr) c.lhsHi c.rhsLo])
              (seqs
                [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
                  .bin c.dstLo (if c.scalarTy.signed then .sar else .shr) c.lhsHi
                    (.slot (c.alloc.nextSlot + 3)),
                  if c.scalarTy.signed then .bin c.dstHi .sar c.lhsHi (.imm 31)
                  else .mov c.dstHi (.imm 0)])])]

/-- Bit-level identity for the high 32-bit limb of a 64-bit left shift by `1..31`. -/
private theorem shl_lt32_hi_bits {a b : Nat} (hbPos : 0 < b) (hb32 : b < 32) :
    BitVec.ofNat 32 ((((a / 2 ^ 32) <<< b) % 2 ^ 32) ||| ((a % 2 ^ 32) >>> (32 - b))) =
      BitVec.ofNat 32 (((a <<< b) % 2 ^ 64) / 2 ^ 32) := by
  have hltOr : (((a / 2 ^ 32) <<< b) % 2 ^ 32) ||| ((a % 2 ^ 32) >>> (32 - b)) < 2 ^ 32 :=
    Nat.or_lt_two_pow (mod_pow32_lt _) (shiftRight_lt_of_lt (mod_pow32_lt a) (32 - b))
  have hltR : ((a <<< b) % 2 ^ 64) / 2 ^ 32 < 2 ^ 32 :=
    div_pow32_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  apply bv32_eq_of_testBit hltOr hltR
  intro k hk
  simp only [Nat.testBit_or, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hkb : b ≤ k
  · have hlt : ¬(32 - b + k < 32) := by omega
    have hle : k + 32 ≥ b := by omega
    have hlt64 : k + 32 < 64 := by omega
    simp only [hkb, decide_true, Bool.true_and, hlt, decide_false, Bool.false_and, Bool.or_false,
      hle, hlt64]
    rw [show k - b + 32 = k + 32 - b by omega]
  · have hlt : 32 - b + k < 32 := by omega
    have hle : k + 32 ≥ b := by omega
    have hlt64 : k + 32 < 64 := by omega
    simp only [hkb, decide_false, Bool.false_and, Bool.false_or, hlt, decide_true, Bool.true_and,
      hle, hlt64]
    rw [show 32 - b + k = k + 32 - b by omega]

/-- Shared preconditions for the nonzero shift-left branches. This is proof-only evidence. -/
private structure ShlBranchReq (c : WideBinCtx) (s1 s2 : Flat.State 32) : Prop where
  /-- lowered statement matches `shlCodeOf c` -/
  codeEq : shlCodeOf c = c.code
  /-- slot counter does not decrease -/
  nextLe : c.alloc.nextSlot ≤ c.after.nextSlot
  /-- work bound does not decrease -/
  workLe : c.alloc.work ≤ c.after.work
  /-- work bound is unchanged -/
  workEq : c.after.work = c.alloc.work
  /-- operand slots, disjointness, and input values -/
  args :
    WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame c.lhsVal
      c.rhsVal
  /-- guard prefix succeeded -/
  guard : ShiftGuardOut c s1 s2
  /-- expected result value -/
  valEq : valNumber c.resultVal = (c.lhsVal <<< c.rhsVal) % 2 ^ 64

/-- Bit-level identity for the low 32-bit limb of a 64-bit left shift by `0..31`. -/
private theorem shl_lt32_lo_bits {a b : Nat} (hb32 : b < 32) :
    Flat.BinOp.shl.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 b) =
      BitVec.ofNat 32 ((a <<< b) % 2 ^ 64 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Flat.BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), Nat.mod_eq_of_lt hb32,
    Nat.mod_eq_of_lt (mod_pow32_lt _)]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · simp only [Nat.testBit_mod_two_pow, hk, show k < 64 by omega, decide_true, Bool.true_and,
      Nat.testBit_shiftLeft]
    by_cases hkb : b ≤ k
    · simp only [hkb, decide_true, Bool.true_and, show k - b < 32 by omega]
    · simp only [hkb, decide_false, Bool.false_and]
  · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and]

/-- The low 32-bit limb of a 64-bit left shift by `32` or more is zero. -/
private theorem shl_ge32_lo_bits {a b : Nat} (hbGe32 : 32 ≤ b) :
    (0#32 : BitVec 32) = BitVec.ofNat 32 ((a <<< b) % 2 ^ 64 % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_mod]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Nat.testBit_shiftLeft, Nat.zero_testBit,
      show ¬(b ≤ k) by omega, decide_false, Bool.false_and, Bool.and_false]
  · simp only [Nat.testBit_mod_two_pow, hk, decide_false, Bool.false_and, Nat.zero_testBit]

/-- Bit-level identity for the high 32-bit limb of a 64-bit left shift by `32..63`. -/
private theorem shl_ge32_hi_bits {a b : Nat} (hbGe32 : 32 ≤ b) (hbLt64 : b < 64) :
    BitVec.ofNat 32 (((a % 2 ^ 32) <<< (b - 32)) % 2 ^ 32) =
      BitVec.ofNat 32 ((a <<< b) % 2 ^ 64 / 2 ^ 32) := by
  apply bv32_eq_of_testBit (mod_pow32_lt _) (div_pow32_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))))
  intro k hk
  have hlt64 : k + 32 < 64 := by omega
  simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
    Nat.testBit_shiftLeft]
  by_cases hkb : b - 32 ≤ k
  · have hle : k + 32 ≥ b := by omega
    have hlt : k + 32 - b < 32 := by omega
    simp only [hkb, decide_true, Bool.true_and, hle, hlt64, hlt,
      show k - (b - 32) = k + 32 - b by omega]
  · simp only [hkb, decide_false, Bool.false_and, show ¬(b ≤ k + 32) by omega, hlt64,
      Bool.and_false]

/-- Evaluates `32#32 - b#32` to `(32 - b)#32` when `b < 32`. -/
private theorem bv32_sub_32_eq {b : Nat} (hb : b < 32) :
    Flat.BinOp.sub.eval 32#32 (BitVec.ofNat 32 b) = BitVec.ofNat 32 (32 - b) := by
  apply BitVec.eq_of_toNat_eq
  simp [Flat.BinOp.eval, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32)]
  omega

/-- Evaluates `b#32 - 32#32` to `(b - 32)#32` when `32 ≤ b < 64`. -/
private theorem bv32_sub_of_ge32 {b : Nat} (hbGe32 : 32 ≤ b) (hbLt64 : b < 64) :
    Flat.BinOp.sub.eval (BitVec.ofNat 32 b) 32#32 = BitVec.ofNat 32 (b - 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [Flat.BinOp.eval, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]
  rw [Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]
  omega

/-- Combining shifted high and carry-in low limbs matches the high limb of `a << b` for `0 < b < 32`. -/
private theorem shl_lt32_combine {a b : Nat} (ha : a < 2 ^ 64) (hbPos : 0 < b) (hb32 : b < 32) :
    Flat.BinOp.bor.eval (Flat.BinOp.shl.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 b))
        (Flat.BinOp.shr.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 (32 - b))) =
      BitVec.ofNat 32 ((a <<< b) % 2 ^ 64 / 2 ^ 32) := by
  have hsrLt := shiftRight_lt_of_lt (mod_pow32_lt a) (32 - b)
  have h1 :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (a % 2 ^ 32)) (BitVec.ofNat 32 (32 - b)) =
      BitVec.ofNat 32 ((a % 2 ^ 32) >>> (32 - b)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (mod_pow32_lt a), Nat.mod_eq_of_lt (by omega : 32 - b < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : 32 - b < 32), Nat.mod_eq_of_lt hsrLt]
  have h2 :
    Flat.BinOp.shl.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 b) =
      BitVec.ofNat 32 (((a / 2 ^ 32) <<< b) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (div_pow32_lt ha), Nat.mod_eq_of_lt (by omega : b < 2 ^ 32),
      Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt (mod_pow32_lt _)]
  rw [h1, h2, ← shl_lt32_hi_bits hbPos hb32]
  apply BitVec.eq_of_toNat_eq
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (mod_pow32_lt _), Nat.mod_eq_of_lt hsrLt,
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow (mod_pow32_lt _) hsrLt)]

/-- Simulates the `0 < b < 32` branch of 64-bit left shift. -/
private theorem binWide_shl_lt32_reaches {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShlBranchReq c s1 s2) (hbPos : 0 < c.rhsVal) (hb32 : c.rhsVal < 32) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have guard := req.guard
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let inv := c.alloc.nextSlot + 2
  let t := c.alloc.nextSlot + 4
  let branch :=
    seqs
      [.bin inv .sub (.imm 32) c.rhsLo, .bin t .shr c.lhsLo (.slot inv),
        .bin c.dstHi .shl c.lhsHi c.rhsLo, .bin c.dstHi .bor (.slot c.dstHi) (.slot t),
        .bin c.dstLo .shl c.lhsLo c.rhsLo]
  let f3 := s2.frame.set inv (Flat.BinOp.sub.eval 32#32 (c.rhsLo.eval s2.frame))
  let f4 := f3.set t (Flat.BinOp.shr.eval (c.lhsLo.eval f3) (f3.slots inv))
  let f5 := f4.set c.dstHi (Flat.BinOp.shl.eval (c.lhsHi.eval f4) (c.rhsLo.eval f4))
  let f6 := f5.set c.dstHi (Flat.BinOp.bor.eval (f5.slots c.dstHi) (f5.slots t))
  let f7 := f6.set c.dstLo (Flat.BinOp.shl.eval (c.lhsLo.eval f6) (c.rhsLo.eval f6))
  have hexec : execPure s2.frame branch = some f7 := by
    simp only [execPure, seqs, Option.bind_some, branch, f7, f6, f5, f4, f3]
    rfl
  have halo3 : c.lhsLo.eval f3 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_ge args.aloBelow (by omega), guard.lhsLo2]
  have hahi4 : c.lhsHi.eval f4 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.ahiBelow (by omega), eval_set_ge args.ahiBelow (by omega), guard.lhsHi2]
  have hblo4 : c.rhsLo.eval f4 = BitVec.ofNat 32 c.rhsVal := by
    rw [eval_set_ge args.bloBelow (by omega), eval_set_ge args.bloBelow (by omega), guard.rhsLo2]
  have halo6 : c.lhsLo.eval f6 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_not_mem args.rhiNot.alo, eval_set_not_mem args.rhiNot.alo,
      eval_set_ge args.aloBelow (by omega), halo3]
  have hblo6 : c.rhsLo.eval f6 = BitVec.ofNat 32 c.rhsVal := by
    rw [eval_set_not_mem args.rhiNot.blo, eval_set_not_mem args.rhiNot.blo, hblo4]
  have hReach : Reaches c.flatCtx c.code c.startState { s2 with frame := f7 } := by
    rw [← req.codeEq]
    exact
      binWide_shift_ite_true (ctx := ⟨c, _, _, _, s1, s2, _⟩) guard hb32 (Reaches.of_execPure hexec)
  refine
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s2, f7,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hReach, hexec, fun k hk _ _ => guard.pres2 k hk,
        guard.dataAddr2, guard.mem2, guard.world2, guard.cost2, fun k hk h1 h2 => by
        dsimp only at hk h1 h2
        simp [branch, pureWrites, seqs, h1, h2, inv, t]
        omega, ?_, ?_⟩
  · simp only [f7, Frame.set_slots, ↓reduceIte, halo6, hblo6, req.valEq]
    exact shl_lt32_lo_bits hb32
  · have hinvVal : f3.slots inv = BitVec.ofNat 32 (32 - c.rhsVal) := by
      simp only [f3, Frame.set_slots, ↓reduceIte, guard.rhsLo2]
      exact bv32_sub_32_eq hb32
    simp only [f7, Frame.set_slots, ite_eq_right args.hrNe.symm, f6, ↓reduceIte, f5,
      ite_eq_right (show t ≠ c.dstHi by omega), hahi4, hblo4]
    simp only [f4, Frame.set_slots, ↓reduceIte, halo3, hinvVal, req.valEq]
    exact shl_lt32_combine args.ha hbPos hb32

/-- Simulates the `32 ≤ b < 64` branch of 64-bit left shift. -/
private theorem binWide_shl_ge32_reaches {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShlBranchReq c s1 s2) (hbGe32 : 32 ≤ c.rhsVal) (hbLt64 : c.rhsVal < 64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have guard := req.guard
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let sub32 := c.alloc.nextSlot + 3
  let branch :=
    seqs
      [.bin sub32 .sub c.rhsLo (.imm 32), .bin c.dstHi .shl c.lhsLo (.slot sub32),
        .mov c.dstLo (.imm 0)]
  let f3 := s2.frame.set sub32 (Flat.BinOp.sub.eval (c.rhsLo.eval s2.frame) 32#32)
  let f4 := f3.set c.dstHi (Flat.BinOp.shl.eval (c.lhsLo.eval f3) (f3.slots sub32))
  let f5 := f4.set c.dstLo 0#32
  have hexec : execPure s2.frame branch = some f5 := by
    simp only [execPure, seqs, Option.bind_some, branch, f5, f4, f3]
    rfl
  have halo3 : c.lhsLo.eval f3 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_ge args.aloBelow (by omega), guard.lhsLo2]
  have hReach : Reaches c.flatCtx c.code c.startState { s2 with frame := f5 } := by
    rw [← req.codeEq]
    exact
      binWide_shift_ite_false (ctx := ⟨c, _, _, _, s1, s2, _⟩) guard
        (by
          dsimp only
          omega)
        (Reaches.of_execPure hexec)
  refine
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s2, f5,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hReach, hexec, fun k hk _ _ => guard.pres2 k hk,
        guard.dataAddr2, guard.mem2, guard.world2, guard.cost2, fun k hk h1 h2 => by
        dsimp only at hk h1 h2
        simp [branch, pureWrites, seqs, h1, h2, sub32]
        omega, ?_, ?_⟩
  · simp only [f5, Frame.set_slots, ↓reduceIte, req.valEq]
    exact shl_ge32_lo_bits hbGe32
  · have hsubVal : f3.slots sub32 = BitVec.ofNat 32 (c.rhsVal - 32) := by
      simp only [f3, Frame.set_slots, ↓reduceIte, guard.rhsLo2]
      exact bv32_sub_of_ge32 hbGe32 hbLt64
    have hf4Rhi :
      f4.slots c.dstHi = BitVec.ofNat 32 (((c.lhsVal % 2 ^ 32) <<< (c.rhsVal - 32)) % 2 ^ 32) := by
      simp only [f4, Frame.set_slots, ↓reduceIte, halo3, hsubVal, Flat.BinOp.eval]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (mod_pow32_lt c.lhsVal),
        Nat.mod_eq_of_lt (by omega : c.rhsVal - 32 < 2 ^ 32),
        Nat.mod_eq_of_lt (show c.rhsVal - 32 < 32 by omega), Nat.mod_eq_of_lt (mod_pow32_lt _)]
    simp only [f5, Frame.set_slots, ite_eq_right args.hrNe.symm, hf4Rhi, req.valEq]
    exact shl_ge32_hi_bits hbGe32 hbLt64

/-- Simulation proof for 64-bit `shl` lowered by `binWideCode`. -/
private theorem binWide_shl_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shl) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hApp := req.applied
  have hbLt64 : c.rhsVal < 64 := by
    by_cases hb64 : c.rhsVal < 64
    · exact hb64
    · rcases req.tyWide with hTy | hTy <;>
        simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.shiftBits, Scalar.hasWrap, hb64, Scalar.result] at hApp
  have hval : valNumber c.resultVal = (c.lhsVal <<< c.rhsVal) % 2 ^ 64 := by
    rcases req.tyWide with hTy | hTy <;>
      ( simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
          Scalar.hasWrap, Scalar.shiftBits, Scalar.size, Scalar.result] at hApp
        rw [← hApp.2]
        rfl)
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hnext : c.alloc.nextSlot ≤ c.after.nextSlot := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    omega
  have hwork : c.alloc.work ≤ c.after.work := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    omega
  have hwEq : c.after.work = c.alloc.work := by rw [← hafter]
  have hbloB : c.rhsLo.eval c.startState.frame = BitVec.ofNat 32 c.rhsVal := by
    rw [args.hblo, Nat.mod_eq_of_lt (by omega)]
  by_cases hb0 : c.rhsVal = 0
  · exact
      binWide_shift_zero
        ⟨hcode, hnext, hwork, hwEq, args, by simpa [hb0] using hbloB, by
          rw [hval, hb0, Nat.shiftLeft_zero, Nat.mod_eq_of_lt args.ha]⟩
  · obtain ⟨s1, s2, guard⟩ := binWide_shift_nonzero args (by omega) hbLt64 hbloB
    have hShlReq : ShlBranchReq c s1 s2 := ⟨hcode, hnext, hwork, hwEq, args, guard, hval⟩
    by_cases hb32 : c.rhsVal < 32
    · exact binWide_shl_lt32_reaches hShlReq (by omega) hb32
    · exact binWide_shl_ge32_reaches hShlReq (by omega) hbLt64

/-- Shared preconditions for the nonzero shift-right branches. This is proof-only evidence. -/
private structure ShrBranchReq (c : WideBinCtx) (s1 s2 : Flat.State 32) : Prop where
  /-- scalar type is 64-bit -/
  tyWide : c.scalarTy = .u64 ∨ c.scalarTy = .i64
  /-- lowered statement matches `shrCodeOf c` -/
  codeEq : shrCodeOf c = c.code
  /-- slot counter does not decrease -/
  nextLe : c.alloc.nextSlot ≤ c.after.nextSlot
  /-- work bound does not decrease -/
  workLe : c.alloc.work ≤ c.after.work
  /-- work bound is unchanged -/
  workEq : c.after.work = c.alloc.work
  /-- operand slots, disjointness, and input values -/
  args :
    WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame c.lhsVal
      c.rhsVal
  /-- guard prefix succeeded -/
  guard : ShiftGuardOut c s1 s2
  /-- expected unsigned result value -/
  valU64 : c.scalarTy = .u64 → valNumber c.resultVal = c.lhsVal >>> c.rhsVal
  /-- expected signed result value -/
  valI64 :
    c.scalarTy = .i64 →
      valNumber c.resultVal = (BitVec.sshiftRight (BitVec.ofNat 64 c.lhsVal) c.rhsVal).toNat

/-- Bit-level identity for the low 32-bit limb of a 64-bit right shift by `1..31`. -/
private theorem shr_lt32_lo_bits {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hb32 : c.rhsVal < 32) :
    BitVec.ofNat 32
        (((c.lhsVal % 2 ^ 32) >>> c.rhsVal) |||
          (((c.lhsVal / 2 ^ 32) <<< (32 - c.rhsVal)) % 2 ^ 32)) =
      BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) := by
  have hltOr :
    ((c.lhsVal % 2 ^ 32) >>> c.rhsVal) ||| (((c.lhsVal / 2 ^ 32) <<< (32 - c.rhsVal)) % 2 ^ 32) <
      2 ^ 32 :=
    Nat.or_lt_two_pow (shiftRight_lt_of_lt (mod_pow32_lt c.lhsVal) c.rhsVal) (mod_pow32_lt _)
  apply bv32_eq_of_testBit hltOr (mod_pow32_lt _)
  intro k hk
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    hk, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  have hvalTb : (valNumber c.resultVal).testBit k = c.lhsVal.testBit (k + c.rhsVal) := by
    rcases req.tyWide with hTy | hTy
    · simp [req.valU64 hTy, Nat.testBit_shiftRight, Nat.add_comm c.rhsVal k]
    · rw [req.valI64 hTy]
      change (BitVec.sshiftRight (BitVec.ofNat 64 c.lhsVal) c.rhsVal).getLsbD k = _
      have hkbLt' : c.rhsVal + k < 64 := by omega
      have hnotLe64 : ¬(64 ≤ k) := by omega
      rw [BitVec.getLsbD_sshiftRight, ite_eq_left hkbLt', BitVec.getLsbD_ofNat]
      simp [show k + c.rhsVal < 64 by omega, hnotLe64, Nat.add_comm c.rhsVal k]
  rw [hvalTb]
  by_cases h1 : k + c.rhsVal < 32
  · simp only [decide_eq_true (show c.rhsVal + k < 32 by omega), Bool.true_and,
      decide_eq_false (show ¬(32 - c.rhsVal ≤ k) by omega), Bool.false_and, Bool.or_false]
    exact congrArg c.lhsVal.testBit (Nat.add_comm c.rhsVal k)
  · simp only [decide_eq_false (show ¬(c.rhsVal + k < 32) by omega), Bool.false_and, Bool.false_or,
      decide_eq_true (show 32 - c.rhsVal ≤ k by omega), Bool.true_and]
    rw [show k - (32 - c.rhsVal) + 32 = k + c.rhsVal by omega]

/-- Bit-level identity for the high 32-bit limb of a 64-bit right shift by `1..31`. -/
private theorem shr_lt32_hi_bits {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hb32 : c.rhsVal < 32) :
    (if c.scalarTy.signed then Flat.BinOp.sar else Flat.BinOp.shr).eval
        (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)) (BitVec.ofNat 32 c.rhsVal) =
      BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) := by
  have ha := req.args.ha
  apply BitVec.eq_of_toNat_eq
  rcases req.tyWide with hTy | hTy
  · simp only [hTy, Scalar.signed, Bool.false_eq_true, ↓reduceIte, Flat.BinOp.eval,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (div_pow32_lt ha),
      req.valU64 hTy]
    rw [Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32), Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt (div_pow32_lt (shiftRight_lt_of_lt ha c.rhsVal))]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
    exact congrArg c.lhsVal.testBit (by omega)
  · simp only [hTy, Scalar.signed, ↓reduceIte, Flat.BinOp.eval, BitVec.toNat_ofNat, req.valI64 hTy]
    rw [Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32), Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt (div_pow32_lt (BitVec.isLt _))]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · change
        (BitVec.sshiftRight (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)) c.rhsVal).getLsbD k =
          ((BitVec.sshiftRight (BitVec.ofNat 64 c.lhsVal) c.rhsVal).toNat / 2 ^ 32).testBit k
      rw [BitVec.getLsbD_sshiftRight, Nat.testBit_div_two_pow, Nat.add_comm k 32]
      change _ = (BitVec.sshiftRight (BitVec.ofNat 64 c.lhsVal) c.rhsVal).getLsbD (32 + k)
      rw [BitVec.getLsbD_sshiftRight]
      have hmsb := msb_div_pow32 c.lhsVal
      by_cases hkb : c.rhsVal + k < 32
      · simp only [hkb, ↓reduceIte, show c.rhsVal + (32 + k) < 64 by omega, BitVec.getLsbD_ofNat,
          decide_true, Bool.true_and, Nat.testBit_div_two_pow, show ¬(32 ≤ k) by omega,
          show ¬(64 ≤ 32 + k) by omega, decide_false, Bool.not_false]
        rw [show c.rhsVal + k + 32 = c.rhsVal + (32 + k) by omega]
      · simp only [hkb, ↓reduceIte, show ¬(c.rhsVal + (32 + k) < 64) by omega, hmsb,
          show ¬(32 ≤ k) by omega, show ¬(64 ≤ 32 + k) by omega, decide_false, Bool.not_false,
          Bool.true_and]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (div_pow32_lt (BitVec.isLt _)) hpow)]

/-- Combining shifted low and carry-in high limbs matches the low limb of `a >> b` for `0 < b < 32`. -/
private theorem shr_lt32_combine {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hbPos : 0 < c.rhsVal) (hb32 : c.rhsVal < 32) :
    Flat.BinOp.bor.eval
        (Flat.BinOp.shr.eval (BitVec.ofNat 32 (c.lhsVal % 2 ^ 32)) (BitVec.ofNat 32 c.rhsVal))
        (Flat.BinOp.shl.eval (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32))
          (BitVec.ofNat 32 (32 - c.rhsVal))) =
      BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) := by
  have hsrLt := shiftRight_lt_of_lt (mod_pow32_lt c.lhsVal) c.rhsVal
  have h1 :
    Flat.BinOp.shl.eval (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)) (BitVec.ofNat 32 (32 - c.rhsVal)) =
      BitVec.ofNat 32 (((c.lhsVal / 2 ^ 32) <<< (32 - c.rhsVal)) % 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (div_pow32_lt req.args.ha),
      Nat.mod_eq_of_lt (by omega : 32 - c.rhsVal < 2 ^ 32), Nat.mod_eq_of_lt (mod_pow32_lt _)]
    rw [Nat.mod_eq_of_lt (by omega : 32 - c.rhsVal < 32)]
  have h2 :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (c.lhsVal % 2 ^ 32)) (BitVec.ofNat 32 c.rhsVal) =
      BitVec.ofNat 32 ((c.lhsVal % 2 ^ 32) >>> c.rhsVal) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (mod_pow32_lt c.lhsVal), Nat.mod_eq_of_lt (by omega : c.rhsVal < 2 ^ 32),
      Nat.mod_eq_of_lt hb32, Nat.mod_eq_of_lt hsrLt]
  rw [h1, h2, ← shr_lt32_lo_bits req hb32]
  apply BitVec.eq_of_toNat_eq
  have hltOr := Nat.or_lt_two_pow hsrLt (mod_pow32_lt ((c.lhsVal / 2 ^ 32) <<< (32 - c.rhsVal)))
  simp only [Flat.BinOp.eval, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrLt,
    Nat.mod_eq_of_lt (mod_pow32_lt _), Nat.mod_eq_of_lt hltOr]

/-- Simulates the `0 < b < 32` branch of 64-bit right shift. -/
private theorem binWide_shr_lt32_reaches {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hbPos : 0 < c.rhsVal) (hb32 : c.rhsVal < 32) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have guard := req.guard
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let inv := c.alloc.nextSlot + 2
  let t := c.alloc.nextSlot + 4
  let hiOp : Flat.BinOp := if c.scalarTy.signed then .sar else .shr
  let branch :=
    seqs
      [.bin inv .sub (.imm 32) c.rhsLo, .bin t .shl c.lhsHi (.slot inv),
        .bin c.dstLo .shr c.lhsLo c.rhsLo, .bin c.dstLo .bor (.slot c.dstLo) (.slot t),
        .bin c.dstHi hiOp c.lhsHi c.rhsLo]
  let f3 := s2.frame.set inv (Flat.BinOp.sub.eval 32#32 (c.rhsLo.eval s2.frame))
  let f4 := f3.set t (Flat.BinOp.shl.eval (c.lhsHi.eval f3) (f3.slots inv))
  let f5 := f4.set c.dstLo (Flat.BinOp.shr.eval (c.lhsLo.eval f4) (c.rhsLo.eval f4))
  let f6 := f5.set c.dstLo (Flat.BinOp.bor.eval (f5.slots c.dstLo) (f5.slots t))
  let f7 := f6.set c.dstHi (hiOp.eval (c.lhsHi.eval f6) (c.rhsLo.eval f6))
  have hexec : execPure s2.frame branch = some f7 := by
    simp only [execPure, seqs, Option.bind_some, branch, f7, f6, f5, f4, f3]
    rfl
  have hahi3 : c.lhsHi.eval f3 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.ahiBelow (by omega), guard.lhsHi2]
  have halo4 : c.lhsLo.eval f4 = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_ge args.aloBelow (by omega), eval_set_ge args.aloBelow (by omega), guard.lhsLo2]
  have hblo4 : c.rhsLo.eval f4 = BitVec.ofNat 32 c.rhsVal := by
    rw [eval_set_ge args.bloBelow (by omega), eval_set_ge args.bloBelow (by omega), guard.rhsLo2]
  have hahi6 : c.lhsHi.eval f6 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_not_mem args.rloNot.ahi, eval_set_not_mem args.rloNot.ahi,
      eval_set_ge args.ahiBelow (by omega), hahi3]
  have hblo6 : c.rhsLo.eval f6 = BitVec.ofNat 32 c.rhsVal := by
    rw [eval_set_not_mem args.rloNot.blo, eval_set_not_mem args.rloNot.blo, hblo4]
  have hReach : Reaches c.flatCtx c.code c.startState { s2 with frame := f7 } := by
    rw [← req.codeEq]
    exact
      binWide_shift_ite_true (ctx := ⟨c, _, _, _, s1, s2, _⟩) guard hb32 (Reaches.of_execPure hexec)
  refine
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s2, f7,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hReach, hexec, fun k hk _ _ => guard.pres2 k hk,
        guard.dataAddr2, guard.mem2, guard.world2, guard.cost2, fun k hk h1 h2 => by
        dsimp only at hk h1 h2
        simp [branch, pureWrites, seqs, h1, h2, inv, t]
        omega, ?_, ?_⟩
  · have hinvVal : f3.slots inv = BitVec.ofNat 32 (32 - c.rhsVal) := by
      simp only [f3, Frame.set_slots, ↓reduceIte, guard.rhsLo2]
      exact bv32_sub_32_eq hb32
    simp only [f7, Frame.set_slots, ite_eq_right args.hrNe, f6, ↓reduceIte, f5,
      ite_eq_right (show t ≠ c.dstLo by omega), halo4, hblo4]
    simp only [f4, Frame.set_slots, ↓reduceIte, hahi3, hinvVal]
    exact shr_lt32_combine req hbPos hb32
  · simp only [f7, Frame.set_slots, ↓reduceIte, hahi6, hblo6]
    exact shr_lt32_hi_bits req hb32

/-- Bit-level identity for the low and high limbs of arithmetic 64-bit right shift by `32..63`. -/
private theorem shr_ge32_i64_bits {a b : Nat} (hbGe32 : 32 ≤ b) :
    BitVec.ofNat 32 (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) (b - 32)).toNat =
        BitVec.ofNat 32 ((BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat % 2 ^ 32) ∧
      Flat.BinOp.sar.eval (BitVec.ofNat 32 (a / 2 ^ 32)) 31#32 =
        BitVec.ofNat 32 ((BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32) := by
  have hmsb := msb_div_pow32 a
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _),
      Nat.mod_eq_of_lt (mod_pow32_lt _)]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and]
      change
        (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) (b - 32)).getLsbD k =
          (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD k
      rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_sshiftRight]
      by_cases hkb : b - 32 + k < 32
      · simp only [hkb, ↓reduceIte, show b + k < 64 by omega, BitVec.getLsbD_ofNat, decide_true,
          Bool.true_and, Nat.testBit_div_two_pow, show ¬(32 ≤ k) by omega, show ¬(64 ≤ k) by omega,
          decide_false, Bool.not_false]
        rw [show b - 32 + k + 32 = b + k by omega]
      · simp only [hkb, ↓reduceIte, show ¬(b + k < 64) by omega, hmsb, show ¬(32 ≤ k) by omega,
          show ¬(64 ≤ k) by omega, decide_false, Bool.not_false, Bool.true_and]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mod_pow32_lt _) hpow)]
  · apply BitVec.eq_of_toNat_eq
    have hltV := div_pow32_lt (BitVec.isLt (BitVec.sshiftRight (BitVec.ofNat 64 a) b))
    simp only [Flat.BinOp.eval]
    rw [show (31#32 : BitVec 32).toNat = 31 by decide, show (31 : Nat) % 32 = 31 by decide,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltV]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 32
    · change
        (BitVec.sshiftRight (BitVec.ofNat 32 (a / 2 ^ 32)) 31).getLsbD k =
          ((BitVec.sshiftRight (BitVec.ofNat 64 a) b).toNat / 2 ^ 32).testBit k
      rw [BitVec.getLsbD_sshiftRight, Nat.testBit_div_two_pow, Nat.add_comm k 32]
      change _ = (BitVec.sshiftRight (BitVec.ofNat 64 a) b).getLsbD (32 + k)
      rw [BitVec.getLsbD_sshiftRight, ite_eq_right (by omega : ¬(b + (32 + k) < 64)), hmsb]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left (by decide : 31 + 0 < 32)]
        exact hmsb
      · simp only [show ¬(31 + k < 32) by omega, ↓reduceIte, show ¬(32 ≤ k) by omega,
          show ¬(64 ≤ 32 + k) by omega, decide_false, Bool.not_false, Bool.true_and]
    · have hpow : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hltV hpow)]

/-- Expands `shrCodeOf` for unsigned `u64` right shifts. -/
private theorem shrCodeOf_u64 {c : WideBinCtx} (hTy : c.scalarTy = .u64) :
    shrCodeOf c =
      seqs
        [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
          .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
            (seqs
              [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
                .ite (.slot (c.alloc.nextSlot + 1))
                  (seqs
                    [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
                      .bin (c.alloc.nextSlot + 4) .shl c.lhsHi (.slot (c.alloc.nextSlot + 2)),
                      .bin c.dstLo .shr c.lhsLo c.rhsLo,
                      .bin c.dstLo .bor (.slot c.dstLo) (.slot (c.alloc.nextSlot + 4)),
                      .bin c.dstHi .shr c.lhsHi c.rhsLo])
                  (seqs
                    [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
                      .bin c.dstLo .shr c.lhsHi (.slot (c.alloc.nextSlot + 3)),
                      .mov c.dstHi (.imm 0)])])] := by
  simp [shrCodeOf, hTy, Scalar.signed]

/-- Expands `shrCodeOf` for signed `i64` right shifts. -/
private theorem shrCodeOf_i64 {c : WideBinCtx} (hTy : c.scalarTy = .i64) :
    shrCodeOf c =
      seqs
        [.bin c.alloc.nextSlot .eq c.rhsLo (.imm 0),
          .ite (.slot c.alloc.nextSlot) (seqs [.mov c.dstLo c.lhsLo, .mov c.dstHi c.lhsHi])
            (seqs
              [.bin (c.alloc.nextSlot + 1) .ult c.rhsLo (.imm 32),
                .ite (.slot (c.alloc.nextSlot + 1))
                  (seqs
                    [.bin (c.alloc.nextSlot + 2) .sub (.imm 32) c.rhsLo,
                      .bin (c.alloc.nextSlot + 4) .shl c.lhsHi (.slot (c.alloc.nextSlot + 2)),
                      .bin c.dstLo .shr c.lhsLo c.rhsLo,
                      .bin c.dstLo .bor (.slot c.dstLo) (.slot (c.alloc.nextSlot + 4)),
                      .bin c.dstHi .sar c.lhsHi c.rhsLo])
                  (seqs
                    [.bin (c.alloc.nextSlot + 3) .sub c.rhsLo (.imm 32),
                      .bin c.dstLo .sar c.lhsHi (.slot (c.alloc.nextSlot + 3)),
                      .bin c.dstHi .sar c.lhsHi (.imm 31)])])] := by
  simp [shrCodeOf, hTy, Scalar.signed]

/-- Evaluates the low 32-bit limb of logical 64-bit right shift by `32..63`. -/
private theorem shr_ge32_u64_lo {a b : Nat} (ha : a < 2 ^ 64) (hbGe32 : 32 ≤ b) (hbLt64 : b < 64) :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 (b - 32)) =
      BitVec.ofNat 32 ((a >>> b) % 2 ^ 32) := by
  have hsrLt := shiftRight_lt_of_lt (div_pow32_lt ha) (b - 32)
  have h1 :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (a / 2 ^ 32)) (BitVec.ofNat 32 (b - 32)) =
      BitVec.ofNat 32 ((a / 2 ^ 32) >>> (b - 32)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (div_pow32_lt ha), Nat.mod_eq_of_lt (by omega : b - 32 < 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega : b - 32 < 32), Nat.mod_eq_of_lt hsrLt]
  rw [h1]
  apply bv32_eq_of_testBit hsrLt (mod_pow32_lt _)
  intro k hk
  simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.testBit_shiftRight,
    Nat.testBit_div_two_pow]
  rw [show b - 32 + k + 32 = k + b by omega, Nat.add_comm b k]

/-- Simulates the `32 ≤ b < 64` branch of unsigned 64-bit right shift. -/
private theorem binWide_shr_ge32_u64 {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hTy : c.scalarTy = .u64) (hbGe32 : 32 ≤ c.rhsVal)
    (hbLt64 : c.rhsVal < 64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have guard := req.guard
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let sub32 := c.alloc.nextSlot + 3
  let branch :=
    seqs
      [.bin sub32 .sub c.rhsLo (.imm 32), .bin c.dstLo .shr c.lhsHi (.slot sub32),
        .mov c.dstHi (.imm 0)]
  let f3 := s2.frame.set sub32 (Flat.BinOp.sub.eval (c.rhsLo.eval s2.frame) 32#32)
  let f4 := f3.set c.dstLo (Flat.BinOp.shr.eval (c.lhsHi.eval f3) (f3.slots sub32))
  let f5 := f4.set c.dstHi 0#32
  have hexec : execPure s2.frame branch = some f5 := by
    simp only [execPure, seqs, Option.bind_some, branch, f5, f4, f3]
    rfl
  have hahi3 : c.lhsHi.eval f3 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.ahiBelow (by omega), guard.lhsHi2]
  have hsubVal : f3.slots sub32 = BitVec.ofNat 32 (c.rhsVal - 32) := by
    simp only [f3, Frame.set_slots, ↓reduceIte, guard.rhsLo2]
    exact bv32_sub_of_ge32 hbGe32 hbLt64
  have hReach : Reaches c.flatCtx c.code c.startState { s2 with frame := f5 } := by
    rw [← req.codeEq, shrCodeOf_u64 hTy]
    exact
      binWide_shift_ite_false (ctx := ⟨c, _, _, _, s1, s2, _⟩) guard
        (by
          dsimp only
          omega)
        (Reaches.of_execPure hexec)
  refine
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s2, f5,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hReach, hexec, fun k hk _ _ => guard.pres2 k hk,
        guard.dataAddr2, guard.mem2, guard.world2, guard.cost2, fun k hk h1 h2 => by
        dsimp only at hk h1 h2
        simp [branch, pureWrites, seqs, h1, h2, sub32]
        omega, ?_, ?_⟩
  · simp only [f5, Frame.set_slots, ite_eq_right args.hrNe, f4, ↓reduceIte, hahi3, hsubVal,
      req.valU64 hTy]
    exact shr_ge32_u64_lo args.ha hbGe32 hbLt64
  · simp only [f5, Frame.set_slots, ↓reduceIte, req.valU64 hTy]
    apply BitVec.eq_of_toNat_eq
    have hdivLt : c.lhsVal >>> c.rhsVal / 2 ^ 32 = 0 :=
      Nat.div_eq_of_lt
        (by
          rw [Nat.shiftRight_eq_div_pow]
          exact
            Nat.div_lt_of_lt_mul
              (Nat.lt_of_lt_of_le args.ha
                (by
                  rw [← Nat.pow_add]
                  exact Nat.pow_le_pow_right (by decide) (by omega))))
    simp only [show (0#32 : BitVec 32).toNat = 0 by decide, hdivLt]

/-- Simulates the `32 ≤ b < 64` branch of signed 64-bit right shift. -/
private theorem binWide_shr_ge32_i64 {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hTy : c.scalarTy = .i64) (hbGe32 : 32 ≤ c.rhsVal)
    (hbLt64 : c.rhsVal < 64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have guard := req.guard
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  let sub32 := c.alloc.nextSlot + 3
  let branch :=
    seqs
      [.bin sub32 .sub c.rhsLo (.imm 32), .bin c.dstLo .sar c.lhsHi (.slot sub32),
        .bin c.dstHi .sar c.lhsHi (.imm 31)]
  let f3 := s2.frame.set sub32 (Flat.BinOp.sub.eval (c.rhsLo.eval s2.frame) 32#32)
  let f4 := f3.set c.dstLo (Flat.BinOp.sar.eval (c.lhsHi.eval f3) (f3.slots sub32))
  let f5 := f4.set c.dstHi (Flat.BinOp.sar.eval (c.lhsHi.eval f4) 31#32)
  have hexec : execPure s2.frame branch = some f5 := by
    simp only [execPure, seqs, Option.bind_some, branch, f5, f4, f3]
    rfl
  have hahi3 : c.lhsHi.eval f3 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.ahiBelow (by omega), guard.lhsHi2]
  have hahi4 : c.lhsHi.eval f4 = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_not_mem args.rloNot.ahi, hahi3]
  have hsubVal : f3.slots sub32 = BitVec.ofNat 32 (c.rhsVal - 32) := by
    simp only [f3, Frame.set_slots, ↓reduceIte, guard.rhsLo2]
    exact bv32_sub_of_ge32 hbGe32 hbLt64
  have hReach : Reaches c.flatCtx c.code c.startState { s2 with frame := f5 } := by
    rw [← req.codeEq, shrCodeOf_i64 hTy]
    exact
      binWide_shift_ite_false (ctx := ⟨c, _, _, _, s1, s2, _⟩) guard
        (by
          dsimp only
          omega)
        (Reaches.of_execPure hexec)
  have hf4Rlo :
    f4.slots c.dstLo =
      BitVec.ofNat 32
        (BitVec.sshiftRight (BitVec.ofNat 32 (c.lhsVal / 2 ^ 32)) (c.rhsVal - 32)).toNat := by
    simp only [f4, Frame.set_slots, ↓reduceIte, hahi3, hsubVal, Flat.BinOp.eval]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c.rhsVal - 32 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.rhsVal - 32 < 32), Nat.mod_eq_of_lt (BitVec.isLt _)]
  refine
    WidePairPost.of_execPure (spec :=
      ⟨c.flatCtx, c.alloc, c.after, c.code, branch, c.dstLo, c.dstHi, c.startState, s2, f5,
        c.resultVal⟩)
      ⟨req.nextLe, req.workLe, req.workEq, hReach, hexec, fun k hk _ _ => guard.pres2 k hk,
        guard.dataAddr2, guard.mem2, guard.world2, guard.cost2, fun k hk h1 h2 => by
        dsimp only at hk h1 h2
        simp [branch, pureWrites, seqs, h1, h2, sub32]
        omega, ?_, ?_⟩
  · simp only [f5, Frame.set_slots, ite_eq_right args.hrNe, hf4Rlo, req.valI64 hTy]
    exact (shr_ge32_i64_bits hbGe32).1
  · simp only [f5, Frame.set_slots, ↓reduceIte, hahi4, req.valI64 hTy]
    exact (shr_ge32_i64_bits hbGe32).2

/-- Dispatches the `32 ≤ b < 64` branch of 64-bit right shift by signedness. -/
private theorem binWide_shr_ge32_reaches {c : WideBinCtx} {s1 s2 : Flat.State 32}
    (req : ShrBranchReq c s1 s2) (hbGe32 : 32 ≤ c.rhsVal) (hbLt64 : c.rhsVal < 64) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  rcases req.tyWide with hTy | hTy
  · exact binWide_shr_ge32_u64 req hTy hbGe32 hbLt64
  · exact binWide_shr_ge32_i64 req hTy hbGe32 hbLt64

/-- Simulation proof for 64-bit `shr` lowered by `binWideCode`. -/
private theorem binWide_shr_reaches {c : WideBinCtx} (req : WideBinReq c) (hop : c.op = .shr) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  have hApp := req.applied
  have hbLt64 : c.rhsVal < 64 := by
    by_cases hb64 : c.rhsVal < 64
    · exact hb64
    · rcases req.tyWide with hTy | hTy <;>
        simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Core.BinOp.applySigned,
          Scalar.signed, Core.BinOp.isSigned, Scalar.shiftBits, Scalar.hasWrap, hb64,
          Scalar.result] at hApp
  have hvalU : c.scalarTy = .u64 → valNumber c.resultVal = c.lhsVal >>> c.rhsVal := by
    intro hTy
    simp [hop, hTy, Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasWrap, Scalar.shiftBits, Scalar.result] at hApp
    rw [← hApp.2]
    rfl
  have hvalI :
    c.scalarTy = .i64 →
      valNumber c.resultVal = (BitVec.sshiftRight (BitVec.ofNat 64 c.lhsVal) c.rhsVal).toNat := by
    intro hTy
    simp only [hop, hTy, Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self,
      ↓reduceIte, Core.BinOp.applySigned, Scalar.shiftBits, Scalar.result, hbLt64, decide_true,
      Option.some.injEq] at hApp
    rw [← hApp]
    simp only [valNumber, Scalar.ofInt, Scalar.size]
    have htoInt : Scalar.toInt .w32 .i64 c.lhsVal = (BitVec.ofNat 64 c.lhsVal).toInt := by
      rw [toInt_i64_eq c.lhsVal]
      simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt args.ha]
      by_cases h63 : c.lhsVal < 2 ^ 63
      · rw [ite_eq_left h63, ite_eq_left (show 2 * c.lhsVal < 2 ^ 64 from by omega)]
      · rw [ite_eq_right h63, ite_eq_right (show ¬(2 * c.lhsVal < 2 ^ 64) from by omega)]
        simp only [Int.natCast_pow]
        rfl
    rw [htoInt]
    simp [BitVec.sshiftRight, BitVec.toNat_ofInt]
  have hL := req.lowered
  rw [hop] at hL
  obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hL)
  have hnext : c.alloc.nextSlot ≤ c.after.nextSlot := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    omega
  have hwork : c.alloc.work ≤ c.after.work := by
    rw [← hafter]
    dsimp [binWideCode, freshSlot]
    omega
  have hwEq : c.after.work = c.alloc.work := by rw [← hafter]
  have hbloB : c.rhsLo.eval c.startState.frame = BitVec.ofNat 32 c.rhsVal := by
    rw [args.hblo, Nat.mod_eq_of_lt (by omega)]
  by_cases hb0 : c.rhsVal = 0
  · have hval0 : valNumber c.resultVal = c.lhsVal := by
      rcases req.tyWide with hTy | hTy
      · simp [hvalU hTy, hb0]
      · simp [hvalI hTy, hb0, Nat.mod_eq_of_lt args.ha]
    exact binWide_shift_zero ⟨hcode, hnext, hwork, hwEq, args, by simpa [hb0] using hbloB, hval0⟩
  · obtain ⟨s1, s2, guard⟩ := binWide_shift_nonzero args (by omega) hbLt64 hbloB
    have hShrReq : ShrBranchReq c s1 s2 :=
      ⟨req.tyWide, hcode, hnext, hwork, hwEq, args, guard, hvalU, hvalI⟩
    by_cases hb32 : c.rhsVal < 32
    · exact binWide_shr_lt32_reaches hShrReq (by omega) hb32
    · exact binWide_shr_ge32_reaches hShrReq (by omega) hbLt64

/-- Expands `binWideCode` for signed 64-bit division and modulo. -/
private theorem binWideCode_divMod_i64 {op : Core.BinOp} (hop : op = .div ∨ op = .mod)
    (c : WideBinCtx) :
    binWideCode op .i64 c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc =
      (do
        let qlo := c.alloc.nextSlot
        let qhi := c.alloc.nextSlot + 1
        let remLo := c.alloc.nextSlot + 2
        let remHi := c.alloc.nextSlot + 3
        let sa := c.alloc.nextSlot + 4
        let sb := c.alloc.nextSlot + 5
        let axlo := c.alloc.nextSlot + 6
        let axhi := c.alloc.nextSlot + 7
        let bxlo := c.alloc.nextSlot + 8
        let bxhi := c.alloc.nextSlot + 9
        let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 10 }
        let (negA, alloc1) ← neg64Code c.lhsLo c.lhsHi axlo axhi alloc0
        let (negB, alloc2) ← neg64Code c.rhsLo c.rhsHi bxlo bxhi alloc1
        let (divCode, alloc3) ←
          udiv64Code (.slot axlo) (.slot axhi) (.slot bxlo) (.slot bxhi) qlo qhi remLo remHi alloc2
        if op == Core.BinOp.div then
          let negSign := alloc3.nextSlot
          let alloc4 : Alloc := { alloc3 with nextSlot := alloc3.nextSlot + 1 }
          let (negQ, alloc5) ← neg64Code (.slot qlo) (.slot qhi) c.dstLo c.dstHi alloc4
          .ok
              (seqs
                  [.bin sa .shr c.lhsHi (.imm 31), .bin sb .shr c.rhsHi (.imm 31),
                    .ite (.slot sa) negA (seqs [.mov axlo c.lhsLo, .mov axhi c.lhsHi]),
                    .ite (.slot sb) negB (seqs [.mov bxlo c.rhsLo, .mov bxhi c.rhsHi]), divCode,
                    .bin negSign .bxor (.slot sa) (.slot sb),
                    .ite (.slot negSign) negQ
                      (seqs [.mov c.dstLo (.slot qlo), .mov c.dstHi (.slot qhi)])],
                alloc5)
        else
          let (negR, alloc4) ← neg64Code (.slot remLo) (.slot remHi) c.dstLo c.dstHi alloc3
          .ok
              (seqs
                  [.bin sa .shr c.lhsHi (.imm 31), .bin sb .shr c.rhsHi (.imm 31),
                    .ite (.slot sa) negA (seqs [.mov axlo c.lhsLo, .mov axhi c.lhsHi]),
                    .ite (.slot sb) negB (seqs [.mov bxlo c.rhsLo, .mov bxhi c.rhsHi]), divCode,
                    .ite (.slot sa) negR
                      (seqs [.mov c.dstLo (.slot remLo), .mov c.dstHi (.slot remHi)])],
                alloc4)) := by
  rcases hop with rfl | rfl <;> rfl

/-- A slot at or above an operand's slot bound is absent from `operandSlots`. -/
private theorem udiv_not_mem {a b : Nat} {op : Flat.Operand} (hBelow : ∀ m ∈ operandSlots op, m < a)
    (hGe : a ≤ b) : b ∉ operandSlots op := fun hm => absurd (hBelow b hm) (Nat.not_lt.mpr hGe)

/-- Builds `Udiv64Req` for unsigned 64-bit division or modulo. -/
private theorem udiv_mk_req {c : WideBinCtx} {alloc1 : Alloc} {divCode : Flat.Stmt}
    (args :
      WideBinArgs c.alloc c.dstLo c.dstHi c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.startState.frame
        c.lhsVal c.rhsVal)
    (hbNe0 : c.rhsVal ≠ 0)
    (hdiv :
      udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
          (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3)
          { c.alloc with nextSlot := c.alloc.nextSlot + 4 } =
        .ok (divCode, alloc1)) :
    Udiv64Req
      ⟨c.flatCtx, { c.alloc with nextSlot := c.alloc.nextSlot + 4 }, alloc1, divCode, c.lhsLo,
        c.lhsHi, c.rhsLo, c.rhsHi, c.alloc.nextSlot, c.alloc.nextSlot + 1, c.alloc.nextSlot + 2,
        c.alloc.nextSlot + 3, c.startState, c.lhsVal, c.rhsVal⟩ := by
  refine
    ⟨hdiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨udiv_not_mem args.aloBelow (Nat.le_refl _), udiv_not_mem args.ahiBelow (Nat.le_refl _),
        udiv_not_mem args.bloBelow (Nat.le_refl _), udiv_not_mem args.bhiBelow (Nat.le_refl _)⟩,
      ⟨udiv_not_mem args.aloBelow (Nat.le_add_right _ 1),
        udiv_not_mem args.ahiBelow (Nat.le_add_right _ 1),
        udiv_not_mem args.bloBelow (Nat.le_add_right _ 1),
        udiv_not_mem args.bhiBelow (Nat.le_add_right _ 1)⟩,
      ⟨udiv_not_mem args.aloBelow (Nat.le_add_right _ 2),
        udiv_not_mem args.ahiBelow (Nat.le_add_right _ 2),
        udiv_not_mem args.bloBelow (Nat.le_add_right _ 2),
        udiv_not_mem args.bhiBelow (Nat.le_add_right _ 2)⟩,
      ⟨udiv_not_mem args.aloBelow (Nat.le_add_right _ 3),
        udiv_not_mem args.ahiBelow (Nat.le_add_right _ 3),
        udiv_not_mem args.bloBelow (Nat.le_add_right _ 3),
        udiv_not_mem args.bhiBelow (Nat.le_add_right _ 3)⟩,
      fun m hm => Nat.lt_of_lt_of_le (args.aloBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.bloBelow m hm) (Nat.le_add_right _ 4), fun m hm =>
      Nat.lt_of_lt_of_le (args.bhiBelow m hm) (Nat.le_add_right _ 4), args.halo, args.hahi,
      args.hblo, args.hbhi, args.ha, args.hb, Nat.pos_of_ne_zero hbNe0⟩
  all_goals
    dsimp only
    omega

/-- Unpacks the lowered monadic computation of unsigned 64-bit division or modulo. -/
private theorem udiv_lower_ok {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .u64) :
    (do
        let (divCode, alloc1) ←
          udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi c.alloc.nextSlot (c.alloc.nextSlot + 1)
              (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3)
              { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
        let outLo := if c.op == Core.BinOp.div then c.alloc.nextSlot else c.alloc.nextSlot + 2
        let outHi := if c.op == Core.BinOp.div then c.alloc.nextSlot + 1 else c.alloc.nextSlot + 3
        .ok (seqs [divCode, .mov c.dstLo (.slot outLo), .mov c.dstHi (.slot outHi)], alloc1)) =
      .ok (c.code, c.after) := by
  have hL := req.lowered
  rw [hty] at hL
  rcases hop with hOp | hOp <;>
    · rw [hOp] at hL ⊢
      simp only [binWideCode, Scalar.signed, ↓reduceIte, Bool.not_false] at hL
      dsimp only [Bind.bind, Pure.pure, freshSlot, StateT.bind, StateT.pure, Except.bind,
        Except.pure, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet] at hL
      rw [show c.alloc.nextSlot + 1 + 1 + 1 + 1 = c.alloc.nextSlot + 4 by omega] at hL
      exact hL

/-- Inputs for extracting the unsigned quotient or remainder limbs from `Udiv64Out`. Proof-only
evidence. -/
private structure UdivOutReq (c : WideBinCtx) (alloc1 : Alloc) (divCode : Flat.Stmt)
    (stDiv : Flat.State 32) : Prop where
  /-- wide binary operation hypotheses -/
  req : WideBinReq c
  /-- operator is `div` or `mod` -/
  hop : c.op = .div ∨ c.op = .mod
  /-- scalar type is `u64` -/
  hty : c.scalarTy = .u64
  /-- divisor is nonzero -/
  hbNe0 : c.rhsVal ≠ 0
  /-- unsigned division postcondition -/
  hDiv :
    Udiv64Out
      ⟨c.flatCtx, { c.alloc with nextSlot := c.alloc.nextSlot + 4 }, alloc1, divCode, c.lhsLo,
        c.lhsHi, c.rhsLo, c.rhsHi, c.alloc.nextSlot, c.alloc.nextSlot + 1, c.alloc.nextSlot + 2,
        c.alloc.nextSlot + 3, c.startState, c.lhsVal, c.rhsVal⟩
      stDiv

/-- Extracts the quotient or remainder limbs from `Udiv64Out` for unsigned `div` or `mod`. -/
private theorem udiv_out_vals {c : WideBinCtx} {alloc1 : Alloc} {divCode : Flat.Stmt}
    {stDiv : Flat.State 32} (u : UdivOutReq c alloc1 divCode stDiv) :
    let outLo := if c.op == Core.BinOp.div then c.alloc.nextSlot else c.alloc.nextSlot + 2
    let outHi := if c.op == Core.BinOp.div then c.alloc.nextSlot + 1 else c.alloc.nextSlot + 3
    stDiv.frame.slots outLo = BitVec.ofNat 32 (valNumber c.resultVal % 2 ^ 32) ∧
      stDiv.frame.slots outHi = BitVec.ofNat 32 (valNumber c.resultVal / 2 ^ 32) ∧
      outHi ≠ c.dstLo := by
  intro outLo outHi
  have hrLoLt := u.req.args.hrlo_lt
  have hApp := u.req.applied
  have hbNe0 := u.hbNe0
  have hDiv := u.hDiv
  rw [u.hty] at hApp
  rcases u.hop with hOp | hOp
  · rw [hOp] at hApp
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasArith, hbNe0, Scalar.result] at hApp
    rw [← hApp]
    refine
      ⟨by simpa [outLo, hOp, valNumber] using hDiv.quotLoVal, by
        simpa [outHi, hOp, valNumber] using hDiv.quotHiVal, ?_⟩
    simp only [outHi, hOp, beq_self_eq_true, ↓reduceIte]
    omega
  · rw [hOp] at hApp
    simp [Core.BinOp.apply, Core.BinOp.applyNat, Scalar.signed, Core.BinOp.isSigned,
      Scalar.hasArith, hbNe0, Scalar.result] at hApp
    rw [← hApp]
    refine
      ⟨by simpa [outLo, hOp, valNumber] using hDiv.remLoVal, by
        simpa [outHi, hOp, valNumber] using hDiv.remHiVal, ?_⟩
    simp only [outHi, hOp, show (Core.BinOp.mod == Core.BinOp.div) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    omega

/-- Simulation proof for unsigned 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_udiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .u64) (hbNe0 : c.rhsVal ≠ 0) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have args := req.args
  let qlo := c.alloc.nextSlot
  let qhi := c.alloc.nextSlot + 1
  let remLo := c.alloc.nextSlot + 2
  let remHi := c.alloc.nextSlot + 3
  let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 4 }
  have hlow := udiv_lower_ok req hop hty
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hdiv : udiv64Code c.lhsLo c.lhsHi c.rhsLo c.rhsHi qlo qhi remLo remHi alloc0 with
  | error e =>
    rw [hdiv] at hlow
    cases hlow
  | ok res =>
    rcases res with ⟨divCode, alloc1⟩
    rw [hdiv] at hlow
    dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    obtain ⟨stDiv, hDiv⟩ := udiv64Code_reaches (udiv_mk_req args hbNe0 hdiv)
    let outLo := if c.op == Core.BinOp.div then qlo else remLo
    let outHi := if c.op == Core.BinOp.div then qhi else remHi
    obtain ⟨hOutLo, hOutHi, hOutHiNe⟩ := udiv_out_vals ⟨req, hop, hty, hbNe0, hDiv⟩
    let s1 := { stDiv with frame := stDiv.frame.set c.dstLo (stDiv.frame.slots outLo) }
    let s2 := { s1 with frame := s1.frame.set c.dstHi (s1.frame.slots outHi) }
    have hreach : Reaches c.flatCtx c.code c.startState s2 := by
      rw [← hcode]
      exact
        Reaches.seqs_cons hDiv.reach
          (Reaches.seqs_cons (ss := [_]) (Reaches.mov stDiv c.dstLo (.slot outLo))
            (Reaches.mov s1 c.dstHi (.slot outHi)))
    refine ⟨s2, ?_, ?_, hreach, ?_, hDiv.dataAddr, hDiv.mem, hDiv.world, ?_, ?_, ?_⟩
    · have hNext := hDiv.nextLe
      rw [← hafter]
      dsimp only at hNext
      omega
    · have hWork := hDiv.workEq
      rw [← hafter, hWork]
      dsimp only
      omega
    · intro k hk h1 h2
      simp only [s2, s1, Frame.set_slots, ite_eq_right h2, ite_eq_right h1]
      exact
        hDiv.preserved k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 4)) (Nat.ne_of_lt hk)
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 1)))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2)))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 3)))
    · have hw := hDiv.workEq
      have hc := hDiv.cost
      rw [← hafter, hw, hc]
      dsimp only
      omega
    · dsimp only [s2, s1]
      rw [Frame.set_slots, ite_eq_right args.hrNe, Frame.set_slots, ite_eq_left rfl, hOutLo]
    · dsimp only [s2, s1]
      rw [Frame.set_slots, ite_eq_left rfl, Frame.set_slots, ite_eq_right hOutHiNe, hOutHi]

/-- Parameters for conditional two's-complement negation of a signed 64-bit operand. This is data. -/
private structure SdivAbsSpec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- allocator before `neg64Code` -/
  alloc0 : Alloc
  /-- allocator after `neg64Code` -/
  alloc1 : Alloc
  /-- lowered negation code -/
  negCode : Flat.Stmt
  /-- low input operand -/
  srcLo : Flat.Operand
  /-- high input operand -/
  srcHi : Flat.Operand
  /-- initial state -/
  startState : Flat.State 32
  /-- sign-bit slot -/
  signSlot : Nat
  /-- low magnitude destination slot -/
  absLo : Nat
  /-- high magnitude destination slot -/
  absHi : Nat
  /-- unsigned 64-bit input value -/
  inputVal : Nat

/-- Input hypotheses for `binWide_sdiv_abs_reaches`. This is proof-only evidence. -/
private structure SdivAbsReq (spec : SdivAbsSpec) : Prop where
  /-- `neg64Code` lowered to `negCode` -/
  lowered :
    neg64Code spec.srcLo spec.srcHi spec.absLo spec.absHi spec.alloc0 =
      .ok (spec.negCode, spec.alloc1)
  /-- destination slots are distinct -/
  absNe : spec.absLo ≠ spec.absHi
  /-- low destination slot is allocated -/
  absLoLt : spec.absLo < spec.alloc0.nextSlot
  /-- high destination slot is allocated -/
  absHiLt : spec.absHi < spec.alloc0.nextSlot
  /-- low input operand slots are allocated -/
  srcLoBelow : ∀ m ∈ operandSlots spec.srcLo, m < spec.alloc0.nextSlot
  /-- high input operand slots are allocated -/
  srcHiBelow : ∀ m ∈ operandSlots spec.srcHi, m < spec.alloc0.nextSlot
  /-- high input operand avoids `absLo` and `absHi` -/
  srcHiNot : ∀ m ∈ operandSlots spec.srcHi, m ≠ spec.absLo ∧ m ≠ spec.absHi
  /-- high input operand is not `.slot absLo` -/
  srcHiNeAbsLo : spec.srcHi ≠ .slot spec.absLo
  /-- low input operand value -/
  srcLoVal : spec.srcLo.eval spec.startState.frame = BitVec.ofNat 32 (spec.inputVal % 2 ^ 32)
  /-- high input operand value -/
  srcHiVal : spec.srcHi.eval spec.startState.frame = BitVec.ofNat 32 (spec.inputVal / 2 ^ 32)
  /-- input value fits in 64 bits -/
  inputLt : spec.inputVal < 2 ^ 64
  /-- sign slot holds 0 for non-negative and 1 for negative -/
  signVal :
    spec.startState.frame.slots spec.signSlot = if spec.inputVal < 2 ^ 63 then 0#32 else 1#32

/-- Simulates conditional two's-complement negation of a signed 64-bit operand. -/
private theorem binWide_sdiv_abs_reaches {spec : SdivAbsSpec} (req : SdivAbsReq spec) :
    ∃ endState,
      WideAllocOpOut spec.flatCtx spec.alloc0 spec.alloc1 spec.alloc0.nextSlot
        (.ite (.slot spec.signSlot) spec.negCode
          (seqs [.mov spec.absLo spec.srcLo, .mov spec.absHi spec.srcHi]))
        spec.absLo spec.absHi spec.startState endState
        (if spec.inputVal < 2 ^ 63 then spec.inputVal else (2 ^ 64 - spec.inputVal) % 2 ^ 64) := by
  obtain ⟨sNeg, hNeg⟩ :=
    neg64Code_reaches (spec :=
      ⟨spec.flatCtx, spec.alloc0, spec.alloc1, spec.negCode, spec.srcLo, spec.srcHi, spec.absLo,
        spec.absHi, spec.startState, spec.inputVal⟩)
      ⟨req.lowered, req.absNe, req.absLoLt, req.absHiLt, req.srcLoBelow, req.srcHiBelow,
        req.srcHiNeAbsLo, req.srcLoVal, req.srcHiVal, req.inputLt⟩
  by_cases ha63 : spec.inputVal < 2 ^ 63
  · have hsa0 : spec.startState.frame.slots spec.signSlot = 0#32 := by simp [req.signVal, ha63]
    let saSt :=
      { spec.startState with
        frame := spec.startState.frame.set spec.absLo (spec.srcLo.eval spec.startState.frame) }
    have hahiSa : spec.srcHi.eval saSt.frame = BitVec.ofNat 32 (spec.inputVal / 2 ^ 32) := by
      rw [binWide_hop_eval (hop :=
          ⟨spec.alloc0, spec.absLo, spec.absHi, spec.srcHi, spec.startState.frame, saSt.frame⟩)
          req.srcHiBelow ⟨fun hm => (req.srcHiNot _ hm).1 rfl, fun hm => (req.srcHiNot _ hm).2 rfl⟩
          (fun k _ h1 _ => by simp [saSt, Frame.set_slots, h1]),
        req.srcHiVal]
    let s' := { saSt with frame := saSt.frame.set spec.absHi (spec.srcHi.eval saSt.frame) }
    refine
      ⟨s', hNeg.nextLe, hNeg.workEq,
        ⟨Reaches.ite_false
            (by
              change spec.startState.frame.slots spec.signSlot = 0
              rw [hsa0]
              rfl)
            (Reaches.seqs_cons (ss := [_]) (Reaches.mov spec.startState spec.absLo spec.srcLo)
              (Reaches.mov saSt spec.absHi spec.srcHi)),
          fun k _ h1 h2 => by simp [s', saSt, Frame.set_slots, h1, h2], rfl, rfl, rfl, rfl, by
          simp [s', saSt, Frame.set_slots, req.absNe, req.srcLoVal, ha63], by
          simp [s', Frame.set_slots, hahiSa, ha63]⟩⟩
  · have hsa1 : spec.startState.frame.slots spec.signSlot = 1#32 := by simp [req.signVal, ha63]
    refine
      ⟨sNeg, hNeg.nextLe, hNeg.workEq,
        ⟨Reaches.ite_true
            (by
              change spec.startState.frame.slots spec.signSlot ≠ 0
              rw [hsa1]
              decide)
            hNeg.op.reach,
          hNeg.op.preserved, hNeg.op.dataAddr, hNeg.op.mem, hNeg.op.world, hNeg.op.cost, by
          simp [ha63, hNeg.op.dstLoVal], by simp [ha63, hNeg.op.dstHiVal]⟩⟩

/-- Two's-complement negation of a 64-bit magnitude modulo `2 ^ 64`. -/
private theorem neg_nat_emod_pow64 {mag : Nat} (hmag : mag < 2 ^ 64) :
    ((-((mag : Nat) : Int)) % (2 ^ 64 : Nat)).toNat = (2 ^ 64 - mag) % 2 ^ 64 := by
  by_cases hm0 : mag = 0
  · subst hm0
    simp
  · have hsubLt : 2 ^ 64 - mag < 2 ^ 64 := Nat.sub_lt (by decide) (Nat.pos_of_ne_zero hm0)
    rw [show -((mag : Nat) : Int) = -1 * ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 - mag : Nat) : Int) by
        omega,
      Int.add_emod, Int.mul_emod_left, Int.zero_add, Int.emod_emod,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hsubLt), Int.toNat_natCast,
      Nat.mod_eq_of_lt hsubLt]

/-- Parameters for the conditional sign-restoration tail of signed division/modulo. This is data. -/
private structure SdivTailSpec where
  /-- Flat execution context -/
  flatCtx : Flat.Ctx 32
  /-- original allocator before `binWideCode` -/
  alloc : Alloc
  /-- allocator before tail `neg64Code` -/
  allocBase : Alloc
  /-- allocator after tail `neg64Code` -/
  allocNext : Alloc
  /-- lowered tail negation statement -/
  negOut : Flat.Stmt
  /-- low result destination slot -/
  dstLo : Nat
  /-- high result destination slot -/
  dstHi : Nat
  /-- low unsigned output slot -/
  outLo : Nat
  /-- high unsigned output slot -/
  outHi : Nat
  /-- sign flag slot -/
  signSlot : Nat
  /-- Flat state entering the tail -/
  midState : Flat.State 32
  /-- unsigned magnitude value -/
  mag : Nat
  /-- whether the result must be negated -/
  isNeg : Bool
  /-- expected Core result value -/
  resultVal : Val

/-- Input hypotheses for `binWide_sdiv_neg_tail`. This is proof-only evidence. -/
private structure SdivTailReq (spec : SdivTailSpec) : Prop where
  /-- `neg64Code` lowered to `spec.negOut` -/
  lowered :
    neg64Code (.slot spec.outLo) (.slot spec.outHi) spec.dstLo spec.dstHi spec.allocBase =
      .ok (spec.negOut, spec.allocNext)
  /-- destination slots are distinct -/
  dstNe : spec.dstLo ≠ spec.dstHi
  /-- original allocator does not exceed `allocBase` -/
  allocLe : spec.alloc.nextSlot ≤ spec.allocBase.nextSlot
  /-- low destination slot is allocated -/
  dstLoLt : spec.dstLo < spec.allocBase.nextSlot
  /-- high destination slot is allocated -/
  dstHiLt : spec.dstHi < spec.allocBase.nextSlot
  /-- low output slot is allocated -/
  outLoLt : spec.outLo < spec.allocBase.nextSlot
  /-- high output slot is allocated -/
  outHiLt : spec.outHi < spec.allocBase.nextSlot
  /-- high output slot is distinct from `dstLo` -/
  outHiNeDstLo : spec.outHi ≠ spec.dstLo
  /-- sign slot matches `isNeg` -/
  signVal : spec.midState.frame.slots spec.signSlot = if spec.isNeg then 1#32 else 0#32
  /-- low output slot holds `mag % 2 ^ 32` -/
  outLoVal : spec.midState.frame.slots spec.outLo = BitVec.ofNat 32 (spec.mag % 2 ^ 32)
  /-- high output slot holds `mag / 2 ^ 32` -/
  outHiVal : spec.midState.frame.slots spec.outHi = BitVec.ofNat 32 (spec.mag / 2 ^ 32)
  /-- magnitude fits in 64 bits -/
  magLt : spec.mag < 2 ^ 64
  /-- expected result value matches signed magnitude -/
  valEq : valNumber spec.resultVal = if spec.isNeg then (2 ^ 64 - spec.mag) % 2 ^ 64 else spec.mag

/-- Simulates the conditional sign-restoration tail of signed 64-bit division and modulo. -/
private theorem binWide_sdiv_neg_tail {spec : SdivTailSpec} (req : SdivTailReq spec) :
    ∃ endState,
      WideAllocOpOut spec.flatCtx spec.allocBase spec.allocNext spec.alloc.nextSlot
        (.ite (.slot spec.signSlot) spec.negOut
          (seqs [.mov spec.dstLo (.slot spec.outLo), .mov spec.dstHi (.slot spec.outHi)]))
        spec.dstLo spec.dstHi spec.midState endState (valNumber spec.resultVal) := by
  obtain ⟨sNeg, hNeg⟩ :=
    neg64Code_reaches (spec :=
      ⟨spec.flatCtx, spec.allocBase, spec.allocNext, spec.negOut, .slot spec.outLo,
        .slot spec.outHi, spec.dstLo, spec.dstHi, spec.midState, spec.mag⟩)
      ⟨req.lowered, req.dstNe, req.dstLoLt, req.dstHiLt, fun m hm => by
        simp only [operandSlots, List.mem_singleton] at hm
        subst hm
        exact req.outLoLt, fun m hm => by
        simp only [operandSlots, List.mem_singleton] at hm
        subst hm
        exact req.outHiLt, fun h => by
        injection h with h'
        exact req.outHiNeDstLo h', req.outLoVal, req.outHiVal, req.magLt⟩
  cases hNegFlag : spec.isNeg
  · have hs0 : spec.midState.frame.slots spec.signSlot = 0#32 := by simp [req.signVal, hNegFlag]
    let f1 :=
      spec.midState.frame.set spec.dstLo (Flat.Operand.eval spec.midState.frame (.slot spec.outLo))
    let f2 := f1.set spec.dstHi (Flat.Operand.eval f1 (.slot spec.outHi))
    have hreachPos :
      Reaches spec.flatCtx
        (seqs [.mov spec.dstLo (.slot spec.outLo), .mov spec.dstHi (.slot spec.outHi)])
        spec.midState { spec.midState with frame := f2 } :=
      Reaches.of_execPure
        (by
          simp only [execPure, seqs, Option.bind_some]
          rfl)
    refine
      ⟨{ spec.midState with frame := f2 }, hNeg.nextLe, hNeg.workEq,
        ⟨Reaches.ite_false
            (by
              change spec.midState.frame.slots spec.signSlot = 0
              rw [hs0]
              rfl)
            hreachPos,
          fun k _ h1 h2 => by simp [f2, f1, Frame.set_slots, h1, h2], rfl, rfl, rfl, rfl, by
          simp [f2, f1, Frame.set_slots, req.dstNe, req.outLoVal, req.valEq, hNegFlag], by
          simp [f2, f1, Frame.set_slots, req.outHiNeDstLo, req.outHiVal, req.valEq, hNegFlag]⟩⟩
  · have hs1 : spec.midState.frame.slots spec.signSlot = 1#32 := by simp [req.signVal, hNegFlag]
    refine
      ⟨sNeg, hNeg.nextLe, hNeg.workEq,
        ⟨Reaches.ite_true
            (by
              change spec.midState.frame.slots spec.signSlot ≠ 0
              rw [hs1]
              decide)
            hNeg.op.reach,
          fun k hk h1 h2 => hNeg.op.preserved k (Nat.lt_of_lt_of_le hk req.allocLe) h1 h2,
          hNeg.op.dataAddr, hNeg.op.mem, hNeg.op.world, hNeg.op.cost, by
          simp [hNeg.op.dstLoVal, req.valEq, hNegFlag], by
          simp [hNeg.op.dstHiVal, req.valEq, hNegFlag]⟩⟩

/-- Relates the signed `i64` interpretation to its sign and unsigned 64-bit magnitude. -/
private theorem toInt_i64_abs_eq (a : Nat) (ha : a < 2 ^ 64) :
    Scalar.toInt .w32 .i64 a =
      if a < 2 ^ 63 then ((a : Nat) : Int) else -(((2 ^ 64 - a) % 2 ^ 64 : Nat) : Int) := by
  rw [toInt_i64_eq a]
  split
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - a < 2 ^ 64)]
    omega

/-- Intermediate state after computing signs, magnitudes, and unsigned 64-bit division. This is data. -/
private structure SdivMidCtx where
  /-- wide binary context -/
  base : WideBinCtx
  /-- allocator after negating `a` -/
  alloc1 : Alloc
  /-- allocator after negating `b` -/
  alloc2 : Alloc
  /-- allocator after `udiv64Code` -/
  alloc3 : Alloc
  /-- lowered `negA` statement -/
  negA : Flat.Stmt
  /-- lowered `negB` statement -/
  negB : Flat.Stmt
  /-- lowered `udiv64Code` statement -/
  divCode : Flat.Stmt
  /-- Flat state after `udiv64Code` -/
  state5 : Flat.State 32

/-- Prefix statement sequence shared by signed `div` and `mod`. -/
private def sdivPrefixCode (m : SdivMidCtx) : Flat.Stmt :=
  seqs
    [.bin (m.base.alloc.nextSlot + 4) .shr m.base.lhsHi (.imm 31),
      .bin (m.base.alloc.nextSlot + 5) .shr m.base.rhsHi (.imm 31),
      .ite (.slot (m.base.alloc.nextSlot + 4)) m.negA
        (seqs
          [.mov (m.base.alloc.nextSlot + 6) m.base.lhsLo,
            .mov (m.base.alloc.nextSlot + 7) m.base.lhsHi]),
      .ite (.slot (m.base.alloc.nextSlot + 5)) m.negB
        (seqs
          [.mov (m.base.alloc.nextSlot + 8) m.base.rhsLo,
            .mov (m.base.alloc.nextSlot + 9) m.base.rhsHi]),
      m.divCode]

/-- Evidence established by the signed division/modulo prefix. This is proof-only evidence. -/
private structure SdivMidOut (m : SdivMidCtx) : Prop where
  /-- `alloc1` grows from `alloc + 10` -/
  n1Le : m.base.alloc.nextSlot + 10 ≤ m.alloc1.nextSlot
  /-- `alloc1` keeps work bound -/
  w1Eq : m.alloc1.work = m.base.alloc.work
  /-- `alloc2` grows from `alloc1` -/
  n2Le : m.alloc1.nextSlot ≤ m.alloc2.nextSlot
  /-- `alloc2` keeps work bound -/
  w2Eq : m.alloc2.work = m.alloc1.work
  /-- `alloc3` grows from `alloc2` -/
  n3Le : m.alloc2.nextSlot ≤ m.alloc3.nextSlot
  /-- `alloc3` does not decrease work bound -/
  w3Le : m.alloc2.work ≤ m.alloc3.work
  /-- prefix reaches `state5` -/
  reachPre : Reaches m.base.flatCtx (sdivPrefixCode m) m.base.startState m.state5
  /-- pre-existing slots are preserved in `state5` -/
  pres5 : ∀ k < m.base.alloc.nextSlot, m.state5.frame.slots k = m.base.startState.frame.slots k
  /-- `dataAddr` is preserved -/
  dataAddr5 : m.state5.frame.dataAddr = m.base.startState.frame.dataAddr
  /-- memory is preserved -/
  mem5 : m.state5.mem = m.base.startState.mem
  /-- external world is preserved -/
  world5 : m.state5.world = m.base.startState.world
  /-- cost matches work added by `udiv64Code` -/
  cost5 : m.state5.cost = m.base.startState.cost + (m.alloc3.work - m.alloc2.work)
  /-- sign of `a` -/
  saVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 4) = if m.base.lhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- sign of `b` -/
  sbVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 5) = if m.base.rhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- unsigned quotient low word -/
  qloVal :
    m.state5.frame.slots m.base.alloc.nextSlot =
      BitVec.ofNat 32
        (((if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) /
            (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64)) %
          2 ^ 32)
  /-- unsigned quotient high word -/
  qhiVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 1) =
      BitVec.ofNat 32
        (((if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) /
            (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64)) /
          2 ^ 32)
  /-- unsigned remainder low word -/
  remLoVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 2) =
      BitVec.ofNat 32
        (((if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) %
            (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64)) %
          2 ^ 32)
  /-- unsigned remainder high word -/
  remHiVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 3) =
      BitVec.ofNat 32
        (((if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) %
            (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64)) /
          2 ^ 32)

/-- Signed 64-bit division result equals the sign-restored quotient of the operand magnitudes. -/
private theorem sdiv_div_val_eq {a b : Nat} {v : Val} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .div .i64 a b = some v) :
    let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
    let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
    valNumber v =
      if (a < 2 ^ 63) != (b < 2 ^ 63) then (2 ^ 64 - ax / bx) % 2 ^ 64 else ax / bx := by
  intro ax bx
  have haxLt : ax < 2 ^ 64 := by
    dsimp [ax]
    split
    · omega
    · exact Nat.mod_lt _ (by decide)
  have hqLt : ax / bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) haxLt
  simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
    Core.BinOp.applySigned, Scalar.result] at happly
  split at happly <;> simp at happly
  subst happly
  simp only [valNumber, Scalar.ofInt, Scalar.size]
  have hTdivNat : ∀ x y : Nat, (x : Int).tdiv (y : Int) = ((x / y : Nat) : Int) := fun x y => by
    simp only [← Int.ofNat_eq_natCast]
    rfl
  have hdivEq :
    (Scalar.toInt .w32 .i64 a).tdiv (Scalar.toInt .w32 .i64 b) =
      if (a < 2 ^ 63) != (b < 2 ^ 63) then -((ax / bx : Nat) : Int)
      else ((ax / bx : Nat) : Int) := by
    dsimp only [ax, bx]
    rw [toInt_i64_abs_eq a ha, toInt_i64_abs_eq b hb]
    by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte, decide_true, decide_false, Bool.true_bne, Bool.false_bne,
        Bool.not_false, bne_self_eq_false, Bool.false_eq_true, Int.tdiv_neg, Int.neg_tdiv,
        Int.neg_neg, hTdivNat]
  rw [hdivEq]
  by_cases hsign' : (a < 2 ^ 63) != (b < 2 ^ 63)
  · simp only [hsign', ↓reduceIte]
    exact neg_nat_emod_pow64 hqLt
  · simp only [hsign', Bool.false_eq_true, ↓reduceIte]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hqLt), Int.toNat_natCast]

/-- Signed 64-bit modulo result equals the sign-restored remainder of the operand magnitudes. -/
private theorem sdiv_mod_val_eq {a b : Nat} {v : Val} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (happly : Core.BinOp.apply .w32 .mod .i64 a b = some v) :
    let ax := if a < 2 ^ 63 then a else (2 ^ 64 - a) % 2 ^ 64
    let bx := if b < 2 ^ 63 then b else (2 ^ 64 - b) % 2 ^ 64
    valNumber v = if !(a < 2 ^ 63) then (2 ^ 64 - ax % bx) % 2 ^ 64 else ax % bx := by
  intro ax bx
  have haxLt : ax < 2 ^ 64 := by
    dsimp [ax]
    split
    · omega
    · exact Nat.mod_lt _ (by decide)
  have hrLt : ax % bx < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) haxLt
  simp only [Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.and_self, ↓reduceIte,
    Core.BinOp.applySigned, Scalar.result] at happly
  split at happly <;> simp at happly
  subst happly
  simp only [valNumber, Scalar.ofInt, Scalar.size]
  have hTmodNat : ∀ x y : Nat, (x : Int).tmod (y : Int) = ((x % y : Nat) : Int) := fun x y => by
    simp only [← Int.ofNat_eq_natCast]
    rfl
  have hmodEq :
    (Scalar.toInt .w32 .i64 a).tmod (Scalar.toInt .w32 .i64 b) =
      if !(a < 2 ^ 63) then -((ax % bx : Nat) : Int) else ((ax % bx : Nat) : Int) := by
    dsimp only [ax, bx]
    rw [toInt_i64_abs_eq a ha, toInt_i64_abs_eq b hb]
    by_cases ha63 : a < 2 ^ 63 <;> by_cases hb63 : b < 2 ^ 63 <;>
      simp only [ha63, hb63, ↓reduceIte, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Int.tmod_neg, Int.neg_tmod, hTmodNat]
  rw [hmodEq]
  by_cases ha63 : a < 2 ^ 63
  · simp only [ha63, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hrLt), Int.toNat_natCast]
  · simp only [ha63, decide_false, Bool.not_false, ↓reduceIte]
    exact neg_nat_emod_pow64 hrLt

/-- Lowered negation code and allocator produced by `neg64Code`. This is data. -/
private structure SdivNegResult where
  /-- lowered negation statement -/
  code : Flat.Stmt
  /-- allocator after lowering `neg64Code` -/
  after : Alloc

/-- Builds `SdivTailReq` for the signed-division quotient negation tail. -/
private theorem sdiv_div_tail_req {m : SdivMidCtx} {negQ : SdivNegResult} (req : WideBinReq m.base)
    (mid : SdivMidOut m)
    (happly : Core.BinOp.apply .w32 .div .i64 m.base.lhsVal m.base.rhsVal = some m.base.resultVal)
    (hnegQ :
      neg64Code (.slot m.base.alloc.nextSlot) (.slot (m.base.alloc.nextSlot + 1)) m.base.dstLo
          m.base.dstHi { m.alloc3 with nextSlot := m.alloc3.nextSlot + 1 } =
        .ok (negQ.code, negQ.after)) :
    SdivTailReq
      ⟨m.base.flatCtx, m.base.alloc, { m.alloc3 with nextSlot := m.alloc3.nextSlot + 1 },
        negQ.after, negQ.code, m.base.dstLo, m.base.dstHi, m.base.alloc.nextSlot,
        m.base.alloc.nextSlot + 1, m.alloc3.nextSlot,
        { m.state5 with
          frame :=
            m.state5.frame.set m.alloc3.nextSlot
              (Flat.BinOp.bxor.eval (m.state5.frame.slots (m.base.alloc.nextSlot + 4))
                (m.state5.frame.slots (m.base.alloc.nextSlot + 5))) },
        (if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) /
          (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64),
        (m.base.lhsVal < 2 ^ 63) != (m.base.rhsVal < 2 ^ 63), m.base.resultVal⟩ := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have h1n := mid.n1Le
  have h2n := mid.n2Le
  have h3n := mid.n3Le
  have hqLt :
    (if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) /
        (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64) <
      2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (sdiv_abs_lt args.ha)
  have hnsVal :
    (m.state5.frame.set m.alloc3.nextSlot
            (Flat.BinOp.bxor.eval (m.state5.frame.slots (m.base.alloc.nextSlot + 4))
              (m.state5.frame.slots (m.base.alloc.nextSlot + 5)))).slots
        m.alloc3.nextSlot =
      if ((m.base.lhsVal < 2 ^ 63) != (m.base.rhsVal < 2 ^ 63)) then 1#32 else 0#32 := by
    simp only [Frame.set_slots, ↓reduceIte, mid.saVal, mid.sbVal, Flat.BinOp.eval]
    by_cases ha63 : m.base.lhsVal < 2 ^ 63 <;> by_cases hb63 : m.base.rhsVal < 2 ^ 63 <;>
      simp [ha63, hb63] <;>
      decide
  refine
    ⟨hnegQ, args.hrNe, ?_, ?_, ?_, ?_, ?_, ?_, hnsVal, by
      simpa [Frame.set_slots, show m.base.alloc.nextSlot ≠ m.alloc3.nextSlot by omega] using
        mid.qloVal,
      by
      simpa [Frame.set_slots, show m.base.alloc.nextSlot + 1 ≠ m.alloc3.nextSlot by omega] using
        mid.qhiVal,
      hqLt, sdiv_div_val_eq args.ha args.hb happly⟩
  all_goals dsimp only
  all_goals omega

/-- Finishes signed 64-bit division after computing operand signs and unsigned division. -/
private theorem binWide_sdiv_div_reaches {m : SdivMidCtx} (req : WideBinReq m.base)
    (mid : SdivMidOut m)
    (happly : Core.BinOp.apply .w32 .div .i64 m.base.lhsVal m.base.rhsVal = some m.base.resultVal)
    (hlow :
      (do
          let negSign := m.alloc3.nextSlot
          let alloc4 : Alloc := { m.alloc3 with nextSlot := m.alloc3.nextSlot + 1 }
          let (negQ, alloc5) ←
            neg64Code (.slot m.base.alloc.nextSlot) (.slot (m.base.alloc.nextSlot + 1)) m.base.dstLo
                m.base.dstHi alloc4
          .ok
              (seqs
                  [.bin (m.base.alloc.nextSlot + 4) .shr m.base.lhsHi (.imm 31),
                    .bin (m.base.alloc.nextSlot + 5) .shr m.base.rhsHi (.imm 31),
                    .ite (.slot (m.base.alloc.nextSlot + 4)) m.negA
                      (seqs
                        [.mov (m.base.alloc.nextSlot + 6) m.base.lhsLo,
                          .mov (m.base.alloc.nextSlot + 7) m.base.lhsHi]),
                    .ite (.slot (m.base.alloc.nextSlot + 5)) m.negB
                      (seqs
                        [.mov (m.base.alloc.nextSlot + 8) m.base.rhsLo,
                          .mov (m.base.alloc.nextSlot + 9) m.base.rhsHi]),
                    m.divCode,
                    .bin negSign .bxor (.slot (m.base.alloc.nextSlot + 4))
                      (.slot (m.base.alloc.nextSlot + 5)),
                    .ite (.slot negSign) negQ
                      (seqs
                        [.mov m.base.dstLo (.slot m.base.alloc.nextSlot),
                          .mov m.base.dstHi (.slot (m.base.alloc.nextSlot + 1))])],
                alloc5)) =
        .ok (m.base.code, m.base.after)) :
    WidePairPost m.base.flatCtx m.base.alloc m.base.after m.base.code m.base.dstLo m.base.dstHi
      m.base.startState m.base.resultVal := by
  have h1n := mid.n1Le
  have h2n := mid.n2Le
  have h3n := mid.n3Le
  have h1w := mid.w1Eq
  have h2w := mid.w2Eq
  have h3w := mid.w3Le
  let alloc4 : Alloc := { m.alloc3 with nextSlot := m.alloc3.nextSlot + 1 }
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegQ :
    neg64Code (.slot m.base.alloc.nextSlot) (.slot (m.base.alloc.nextSlot + 1)) m.base.dstLo
      m.base.dstHi alloc4 with
  | error e =>
    rw [hnegQ] at hlow
    cases hlow
  | ok resQ =>
    rcases resQ with ⟨negQ, alloc5⟩
    rw [hnegQ] at hlow
    dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    obtain ⟨st', hTail⟩ :=
      binWide_sdiv_neg_tail (sdiv_div_tail_req (negQ := ⟨negQ, alloc5⟩) req mid happly hnegQ)
    have hreach : Reaches m.base.flatCtx m.base.code m.base.startState st' := by
      rw [← hcode]
      exact
        Reaches.seqs_append mid.reachPre
          (Reaches.seqs_cons (ss := [_])
            (Reaches.bin m.state5 m.alloc3.nextSlot .bxor (.slot (m.base.alloc.nextSlot + 4))
              (.slot (m.base.alloc.nextSlot + 5)))
            (by simpa [seqs] using hTail.op.reach))
    refine
      ⟨st', ?_, ?_, hreach, ?_, hTail.op.dataAddr.trans mid.dataAddr5, hTail.op.mem.trans mid.mem5,
        hTail.op.world.trans mid.world5, ?_, hTail.op.dstLoVal, hTail.op.dstHiVal⟩
    · have hNext := hTail.nextLe
      rw [← hafter]
      dsimp only at hNext ⊢
      omega
    · have hWork := hTail.workEq
      rw [← hafter, hWork]
      dsimp only
      omega
    · intro k hk h1 h2
      rw [hTail.op.preserved k hk h1 h2]
      simp [Frame.set_slots, show k ≠ m.alloc3.nextSlot by omega, mid.pres5 k hk]
    · have hw := hTail.workEq
      have hc := hTail.op.cost
      have hc5 := mid.cost5
      rw [← hafter, hw, hc, hc5]
      dsimp only
      omega

/-- Builds `SdivTailReq` for the signed-remainder negation tail. -/
private theorem sdiv_mod_tail_req {m : SdivMidCtx} {negR : SdivNegResult} (req : WideBinReq m.base)
    (mid : SdivMidOut m)
    (happly : Core.BinOp.apply .w32 .mod .i64 m.base.lhsVal m.base.rhsVal = some m.base.resultVal)
    (hnegR :
      neg64Code (.slot (m.base.alloc.nextSlot + 2)) (.slot (m.base.alloc.nextSlot + 3)) m.base.dstLo
          m.base.dstHi m.alloc3 =
        .ok (negR.code, negR.after)) :
    SdivTailReq
      ⟨m.base.flatCtx, m.base.alloc, m.alloc3, negR.after, negR.code, m.base.dstLo, m.base.dstHi,
        m.base.alloc.nextSlot + 2, m.base.alloc.nextSlot + 3, m.base.alloc.nextSlot + 4, m.state5,
        (if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) %
          (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64),
        !(m.base.lhsVal < 2 ^ 63), m.base.resultVal⟩ := by
  have args := req.args
  have hrLoLt := args.hrlo_lt
  have hrHiLt := args.hrhi_lt
  have h1n := mid.n1Le
  have h2n := mid.n2Le
  have h3n := mid.n3Le
  have hrLt :
    (if m.base.lhsVal < 2 ^ 63 then m.base.lhsVal else (2 ^ 64 - m.base.lhsVal) % 2 ^ 64) %
        (if m.base.rhsVal < 2 ^ 63 then m.base.rhsVal else (2 ^ 64 - m.base.rhsVal) % 2 ^ 64) <
      2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) (sdiv_abs_lt args.ha)
  have hsaVal :
    m.state5.frame.slots (m.base.alloc.nextSlot + 4) =
      if !(m.base.lhsVal < 2 ^ 63) then 1#32 else 0#32 := by
    rw [mid.saVal]
    by_cases ha63 : m.base.lhsVal < 2 ^ 63 <;> simp [ha63]
  refine
    ⟨hnegR, args.hrNe, ?_, ?_, ?_, ?_, ?_, ?_, hsaVal, mid.remLoVal, mid.remHiVal, hrLt,
      sdiv_mod_val_eq args.ha args.hb happly⟩
  all_goals dsimp only
  all_goals omega

/-- Finishes signed 64-bit modulo after computing operand signs and unsigned division. -/
private theorem binWide_sdiv_mod_reaches {m : SdivMidCtx} (req : WideBinReq m.base)
    (mid : SdivMidOut m)
    (happly : Core.BinOp.apply .w32 .mod .i64 m.base.lhsVal m.base.rhsVal = some m.base.resultVal)
    (hlow :
      (do
          let (negR, alloc4) ←
            neg64Code (.slot (m.base.alloc.nextSlot + 2)) (.slot (m.base.alloc.nextSlot + 3))
                m.base.dstLo m.base.dstHi m.alloc3
          .ok
              (seqs
                  [.bin (m.base.alloc.nextSlot + 4) .shr m.base.lhsHi (.imm 31),
                    .bin (m.base.alloc.nextSlot + 5) .shr m.base.rhsHi (.imm 31),
                    .ite (.slot (m.base.alloc.nextSlot + 4)) m.negA
                      (seqs
                        [.mov (m.base.alloc.nextSlot + 6) m.base.lhsLo,
                          .mov (m.base.alloc.nextSlot + 7) m.base.lhsHi]),
                    .ite (.slot (m.base.alloc.nextSlot + 5)) m.negB
                      (seqs
                        [.mov (m.base.alloc.nextSlot + 8) m.base.rhsLo,
                          .mov (m.base.alloc.nextSlot + 9) m.base.rhsHi]),
                    m.divCode,
                    .ite (.slot (m.base.alloc.nextSlot + 4)) negR
                      (seqs
                        [.mov m.base.dstLo (.slot (m.base.alloc.nextSlot + 2)),
                          .mov m.base.dstHi (.slot (m.base.alloc.nextSlot + 3))])],
                alloc4)) =
        .ok (m.base.code, m.base.after)) :
    WidePairPost m.base.flatCtx m.base.alloc m.base.after m.base.code m.base.dstLo m.base.dstHi
      m.base.startState m.base.resultVal := by
  have h1n := mid.n1Le
  have h2n := mid.n2Le
  have h3n := mid.n3Le
  have h1w := mid.w1Eq
  have h2w := mid.w2Eq
  have h3w := mid.w3Le
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegR :
    neg64Code (.slot (m.base.alloc.nextSlot + 2)) (.slot (m.base.alloc.nextSlot + 3)) m.base.dstLo
      m.base.dstHi m.alloc3 with
  | error e =>
    rw [hnegR] at hlow
    cases hlow
  | ok resR =>
    rcases resR with ⟨negR, alloc4⟩
    rw [hnegR] at hlow
    dsimp only at hlow
    obtain ⟨hcode, hafter⟩ := Prod.mk.inj (Except.ok.inj hlow)
    obtain ⟨st', hTail⟩ :=
      binWide_sdiv_neg_tail (sdiv_mod_tail_req (negR := ⟨negR, alloc4⟩) req mid happly hnegR)
    refine
      ⟨st', ?_, ?_, ?_, fun k hk h1 h2 => (hTail.op.preserved k hk h1 h2).trans (mid.pres5 k hk),
        hTail.op.dataAddr.trans mid.dataAddr5, hTail.op.mem.trans mid.mem5,
        hTail.op.world.trans mid.world5, ?_, hTail.op.dstLoVal, hTail.op.dstHiVal⟩
    · have hNext := hTail.nextLe
      dsimp only at hNext
      rw [← hafter]
      omega
    · have hWork := hTail.workEq
      dsimp only at hWork
      rw [← hafter, hWork]
      omega
    · rw [← hcode]
      exact
        Reaches.seqs_append mid.reachPre
          (hTail.op.reach : Reaches m.base.flatCtx (seqs [_]) m.state5 st')
    · have hw := hTail.workEq
      have hc := hTail.op.cost
      have hc5 := mid.cost5
      dsimp only at hw hc
      rw [← hafter, hw, hc, hc5]
      omega

/-- Shifting the high 32-bit limb right by 31 extracts the 64-bit sign bit. -/
private theorem sdiv_sign_bit31 {x : Nat} (hx : x < 2 ^ 64) :
    Flat.BinOp.shr.eval (BitVec.ofNat 32 (x / 2 ^ 32)) 31#32 =
      if x < 2 ^ 63 then 0#32 else 1#32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (div_pow32_lt hx), show (31#32).toNat = 31 by decide]
  split
  · rw [Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt
        (by
          rw [Nat.div_lt_iff_lt_mul (by decide)]
          omega)]
    rfl
  · rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 32 * 2 ^ 31 = 2 ^ 63 by decide, Nat.div_eq_sub_div (by decide) (by omega),
      Nat.div_eq_of_lt (by omega)]
    rfl

/-- Lowering hypotheses for the signed division/modulo prefix. This is proof-only evidence. -/
private structure SdivPrepLower (c : WideBinCtx) (alloc1 alloc2 alloc3 : Alloc)
    (negA negB divCode : Flat.Stmt) : Prop where
  /-- `neg64Code` for `a` -/
  negAOk :
    neg64Code c.lhsLo c.lhsHi (c.alloc.nextSlot + 6) (c.alloc.nextSlot + 7)
        { c.alloc with nextSlot := c.alloc.nextSlot + 10 } =
      .ok (negA, alloc1)
  /-- `neg64Code` for `b` -/
  negBOk :
    neg64Code c.rhsLo c.rhsHi (c.alloc.nextSlot + 8) (c.alloc.nextSlot + 9) alloc1 =
      .ok (negB, alloc2)
  /-- `udiv64Code` on absolute magnitudes -/
  divOk :
    udiv64Code (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 7))
        (.slot (c.alloc.nextSlot + 8)) (.slot (c.alloc.nextSlot + 9)) c.alloc.nextSlot
        (c.alloc.nextSlot + 1) (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3) alloc2 =
      .ok (divCode, alloc3)

/-- Intermediate state after extracting signs and computing both absolute magnitudes. This is
proof-only evidence. -/
private structure SdivAbsPairOut (c : WideBinCtx) (alloc1 alloc2 : Alloc) (negA negB : Flat.Stmt)
    (s4 : Flat.State 32) : Prop where
  /-- slot counter bound after `negA` -/
  n1Le : c.alloc.nextSlot + 10 ≤ alloc1.nextSlot
  /-- work unchanged after `negA` -/
  w1Eq : alloc1.work = c.alloc.work
  /-- slot counter bound after `negB` -/
  n2Le : alloc1.nextSlot ≤ alloc2.nextSlot
  /-- work unchanged after `negB` -/
  w2Eq : alloc2.work = alloc1.work
  /-- sign/abs prefix reaches `s4` -/
  reach4 :
    Reaches c.flatCtx
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
          .ite (.slot (c.alloc.nextSlot + 4)) negA
            (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi]),
          .ite (.slot (c.alloc.nextSlot + 5)) negB
            (seqs [.mov (c.alloc.nextSlot + 8) c.rhsLo, .mov (c.alloc.nextSlot + 9) c.rhsHi])])
      c.startState s4
  /-- pre-existing slots preserved in `s4` -/
  pres4 : ∀ k < c.alloc.nextSlot, s4.frame.slots k = c.startState.frame.slots k
  /-- `dataAddr` preserved in `s4` -/
  dataAddr4 : s4.frame.dataAddr = c.startState.frame.dataAddr
  /-- memory preserved in `s4` -/
  mem4 : s4.mem = c.startState.mem
  /-- external world preserved in `s4` -/
  world4 : s4.world = c.startState.world
  /-- cost unchanged in `s4` -/
  cost4 : s4.cost = c.startState.cost
  /-- `sa` slot value in `s4` -/
  saVal4 : s4.frame.slots (c.alloc.nextSlot + 4) = if c.lhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- `sb` slot value in `s4` -/
  sbVal4 : s4.frame.slots (c.alloc.nextSlot + 5) = if c.rhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- `axlo` slot value in `s4` -/
  axLo4 :
    s4.frame.slots (c.alloc.nextSlot + 6) =
      BitVec.ofNat 32
        ((if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64) % 2 ^ 32)
  /-- `axhi` slot value in `s4` -/
  axHi4 :
    s4.frame.slots (c.alloc.nextSlot + 7) =
      BitVec.ofNat 32
        ((if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64) / 2 ^ 32)
  /-- `bxlo` slot value in `s4` -/
  bxLo4 :
    s4.frame.slots (c.alloc.nextSlot + 8) =
      BitVec.ofNat 32
        ((if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64) % 2 ^ 32)
  /-- `bxhi` slot value in `s4` -/
  bxHi4 :
    s4.frame.slots (c.alloc.nextSlot + 9) =
      BitVec.ofNat 32
        ((if c.rhsVal < 2 ^ 63 then c.rhsVal else (2 ^ 64 - c.rhsVal) % 2 ^ 64) / 2 ^ 32)

/-- Intermediate state after extracting both operand signs and computing `|lhs|`. This is
proof-only evidence. -/
private structure SdivSignAOut (c : WideBinCtx) (alloc1 : Alloc) (negA : Flat.Stmt)
    (s3 : Flat.State 32) : Prop where
  /-- slot counter bound after `negA` -/
  n1Le : c.alloc.nextSlot + 10 ≤ alloc1.nextSlot
  /-- work unchanged after `negA` -/
  w1Eq : alloc1.work = c.alloc.work
  /-- sign-and-lhs-abs prefix reaches `s3` -/
  reach3 :
    Reaches c.flatCtx
      (seqs
        [.bin (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31),
          .bin (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31),
          .ite (.slot (c.alloc.nextSlot + 4)) negA
            (seqs [.mov (c.alloc.nextSlot + 6) c.lhsLo, .mov (c.alloc.nextSlot + 7) c.lhsHi])])
      c.startState s3
  /-- pre-existing slots preserved in `s3` -/
  pres3 : ∀ k < c.alloc.nextSlot, s3.frame.slots k = c.startState.frame.slots k
  /-- `dataAddr` preserved in `s3` -/
  dataAddr3 : s3.frame.dataAddr = c.startState.frame.dataAddr
  /-- memory preserved in `s3` -/
  mem3 : s3.mem = c.startState.mem
  /-- external world preserved in `s3` -/
  world3 : s3.world = c.startState.world
  /-- cost unchanged in `s3` -/
  cost3 : s3.cost = c.startState.cost
  /-- `sa` slot value in `s3` -/
  saVal3 : s3.frame.slots (c.alloc.nextSlot + 4) = if c.lhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- `sb` slot value in `s3` -/
  sbVal3 : s3.frame.slots (c.alloc.nextSlot + 5) = if c.rhsVal < 2 ^ 63 then 0#32 else 1#32
  /-- `axlo` slot value in `s3` -/
  axLo3 :
    s3.frame.slots (c.alloc.nextSlot + 6) =
      BitVec.ofNat 32
        ((if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64) % 2 ^ 32)
  /-- `axhi` slot value in `s3` -/
  axHi3 :
    s3.frame.slots (c.alloc.nextSlot + 7) =
      BitVec.ofNat 32
        ((if c.lhsVal < 2 ^ 63 then c.lhsVal else (2 ^ 64 - c.lhsVal) % 2 ^ 64) / 2 ^ 32)

/-- Extracts both operand signs and computes the absolute magnitude of `lhs`. -/
private theorem sdiv_prep_sign_a {c : WideBinCtx} {alloc1 alloc2 alloc3 : Alloc}
    {negA negB divCode : Flat.Stmt} (req : WideBinReq c)
    (hLow : SdivPrepLower c alloc1 alloc2 alloc3 negA negB divCode) :
    ∃ s3, SdivSignAOut c alloc1 negA s3 := by
  have args := req.args
  let s1 :=
    { c.startState with
      frame :=
        c.startState.frame.set (c.alloc.nextSlot + 4)
          (Flat.BinOp.shr.eval (c.lhsHi.eval c.startState.frame) 31#32) }
  have hbhi1 : c.rhsHi.eval s1.frame = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.bhiBelow (Nat.le_add_right _ 4), args.hbhi]
  let s2 :=
    { s1 with
      frame :=
        s1.frame.set (c.alloc.nextSlot + 5) (Flat.BinOp.shr.eval (c.rhsHi.eval s1.frame) 31#32) }
  have hsaVal :
    s2.frame.slots (c.alloc.nextSlot + 4) = if c.lhsVal < 2 ^ 63 then 0#32 else 1#32 := by
    simp only [s2, s1, Frame.set_slots, ↓reduceIte,
      show c.alloc.nextSlot + 4 ≠ c.alloc.nextSlot + 5 by omega, args.hahi]
    exact sdiv_sign_bit31 args.ha
  have hsbVal :
    s2.frame.slots (c.alloc.nextSlot + 5) = if c.rhsVal < 2 ^ 63 then 0#32 else 1#32 := by
    simp only [s2, Frame.set_slots, ↓reduceIte, hbhi1]
    exact sdiv_sign_bit31 args.hb
  have halo2 : c.lhsLo.eval s2.frame = BitVec.ofNat 32 (c.lhsVal % 2 ^ 32) := by
    rw [eval_set_ge args.aloBelow (Nat.le_add_right _ 5),
      eval_set_ge args.aloBelow (Nat.le_add_right _ 4), args.halo]
  have hahi2 : c.lhsHi.eval s2.frame = BitVec.ofNat 32 (c.lhsVal / 2 ^ 32) := by
    rw [eval_set_ge args.ahiBelow (Nat.le_add_right _ 5),
      eval_set_ge args.ahiBelow (Nat.le_add_right _ 4), args.hahi]
  have hahiNe : c.lhsHi ≠ .slot (c.alloc.nextSlot + 6) := fun h => by
    have := args.ahiBelow (c.alloc.nextSlot + 6) (by simp [h, operandSlots])
    omega
  have hReqA :
    SdivAbsReq
      ⟨c.flatCtx, { c.alloc with nextSlot := c.alloc.nextSlot + 10 }, alloc1, negA, c.lhsLo,
        c.lhsHi, s2, c.alloc.nextSlot + 4, c.alloc.nextSlot + 6, c.alloc.nextSlot + 7,
        c.lhsVal⟩ := by
    refine
      ⟨hLow.negAOk, ?_, ?_, ?_, fun m hm =>
        Nat.lt_of_lt_of_le (args.aloBelow m hm) (Nat.le_add_right _ 10), fun m hm =>
        Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 10), fun m hm =>
        ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 6)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (args.ahiBelow m hm) (Nat.le_add_right _ 7))⟩,
        hahiNe, halo2, hahi2, args.ha, hsaVal⟩
    all_goals dsimp only
    all_goals omega
  obtain ⟨s3, hA⟩ := binWide_sdiv_abs_reaches hReqA
  have hPresA := hA.op.preserved
  dsimp only at hPresA
  refine
    ⟨s3, hA.nextLe, hA.workEq,
      Reaches.seqs_cons (Reaches.bin c.startState (c.alloc.nextSlot + 4) .shr c.lhsHi (.imm 31))
        (Reaches.seqs_cons (ss := [_])
          (Reaches.bin s1 (c.alloc.nextSlot + 5) .shr c.rhsHi (.imm 31)) hA.op.reach),
      fun k hk => by
      rw [hPresA k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 10)) (by omega) (by omega)]
      simp [s2, s1, Frame.set_slots, show k ≠ c.alloc.nextSlot + 4 by omega,
        show k ≠ c.alloc.nextSlot + 5 by omega],
      hA.op.dataAddr, hA.op.mem, hA.op.world, hA.op.cost,
      (hPresA (c.alloc.nextSlot + 4) (by omega) (by omega) (by omega)).trans hsaVal,
      (hPresA (c.alloc.nextSlot + 5) (by omega) (by omega) (by omega)).trans hsbVal, hA.op.dstLoVal,
      hA.op.dstHiVal⟩

/-- Computes the absolute magnitudes of both signed 64-bit operands after sign extraction. -/
private theorem sdiv_prep_abs {c : WideBinCtx} {alloc1 alloc2 alloc3 : Alloc}
    {negA negB divCode : Flat.Stmt} (req : WideBinReq c)
    (hLow : SdivPrepLower c alloc1 alloc2 alloc3 negA negB divCode) :
    ∃ s4, SdivAbsPairOut c alloc1 alloc2 negA negB s4 := by
  have args := req.args
  obtain ⟨s3, hA⟩ := sdiv_prep_sign_a req hLow
  have h1n := hA.n1Le
  have hbhiNe : c.rhsHi ≠ .slot (c.alloc.nextSlot + 8) := fun h => by
    have := args.bhiBelow (c.alloc.nextSlot + 8) (by simp [h, operandSlots])
    omega
  have hblo3 : c.rhsLo.eval s3.frame = BitVec.ofNat 32 (c.rhsVal % 2 ^ 32) := by
    rw [operand_eval_congr c.rhsLo (fun k hk => hA.pres3 k (args.bloBelow k hk)), args.hblo]
  have hbhi3 : c.rhsHi.eval s3.frame = BitVec.ofNat 32 (c.rhsVal / 2 ^ 32) := by
    rw [operand_eval_congr c.rhsHi (fun k hk => hA.pres3 k (args.bhiBelow k hk)), args.hbhi]
  have hReqB :
    SdivAbsReq
      ⟨c.flatCtx, alloc1, alloc2, negB, c.rhsLo, c.rhsHi, s3, c.alloc.nextSlot + 5,
        c.alloc.nextSlot + 8, c.alloc.nextSlot + 9, c.rhsVal⟩ := by
    refine ⟨hLow.negBOk, ?_, ?_, ?_, ?_, ?_, ?_, hbhiNe, hblo3, hbhi3, args.hb, hA.sbVal3⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · intro m hm
      dsimp only
      exact Nat.lt_of_lt_of_le (args.bloBelow m hm) (by omega)
    · intro m hm
      dsimp only
      exact Nat.lt_of_lt_of_le (args.bhiBelow m hm) (by omega)
    · intro m hm
      exact
        ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (args.bhiBelow m hm) (Nat.le_add_right _ 8)),
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (args.bhiBelow m hm) (Nat.le_add_right _ 9))⟩
  obtain ⟨s4, hB⟩ := binWide_sdiv_abs_reaches hReqB
  have hPresB := hB.op.preserved
  dsimp only at hPresB
  refine
    ⟨s4, h1n, hA.w1Eq, hB.nextLe, hB.workEq,
      Reaches.seqs_append hA.reach3 (hB.op.reach : Reaches c.flatCtx (seqs [_]) s3 s4), fun k hk =>
      (hPresB k (by omega) (by omega) (by omega)).trans (hA.pres3 k hk),
      hB.op.dataAddr.trans hA.dataAddr3, hB.op.mem.trans hA.mem3, hB.op.world.trans hA.world3,
      hB.op.cost.trans hA.cost3,
      (hPresB (c.alloc.nextSlot + 4) (by omega) (by omega) (by omega)).trans hA.saVal3,
      (hPresB (c.alloc.nextSlot + 5) (by omega) (by omega) (by omega)).trans hA.sbVal3,
      (hPresB (c.alloc.nextSlot + 6) (by omega) (by omega) (by omega)).trans hA.axLo3,
      (hPresB (c.alloc.nextSlot + 7) (by omega) (by omega) (by omega)).trans hA.axHi3,
      hB.op.dstLoVal, hB.op.dstHiVal⟩

/-- Bundled lowering and pre-division state for `sdiv_udiv_req`. This is data. -/
private structure SdivPrepSpec where
  /-- wide binary context -/
  base : WideBinCtx
  /-- allocator after negating `lhs` -/
  alloc1 : Alloc
  /-- allocator after negating `rhs` -/
  alloc2 : Alloc
  /-- allocator after unsigned division -/
  alloc3 : Alloc
  /-- lowered negation code for `lhs` -/
  negA : Flat.Stmt
  /-- lowered negation code for `rhs` -/
  negB : Flat.Stmt
  /-- lowered unsigned division code -/
  divCode : Flat.Stmt
  /-- state right before unsigned division -/
  state4 : Flat.State 32

/-- Builds `Udiv64Req` for the magnitude-division step of signed 64-bit `div` and `mod`. -/
private theorem sdiv_udiv_req {p : SdivPrepSpec} (req : WideBinReq p.base)
    (hbNe0 : p.base.rhsVal ≠ 0)
    (hLow : SdivPrepLower p.base p.alloc1 p.alloc2 p.alloc3 p.negA p.negB p.divCode)
    (hAbs : SdivAbsPairOut p.base p.alloc1 p.alloc2 p.negA p.negB p.state4) :
    Udiv64Req
      ⟨p.base.flatCtx, p.alloc2, p.alloc3, p.divCode, .slot (p.base.alloc.nextSlot + 6),
        .slot (p.base.alloc.nextSlot + 7), .slot (p.base.alloc.nextSlot + 8),
        .slot (p.base.alloc.nextSlot + 9), p.base.alloc.nextSlot, p.base.alloc.nextSlot + 1,
        p.base.alloc.nextSlot + 2, p.base.alloc.nextSlot + 3, p.state4,
        if p.base.lhsVal < 2 ^ 63 then p.base.lhsVal else (2 ^ 64 - p.base.lhsVal) % 2 ^ 64,
        if p.base.rhsVal < 2 ^ 63 then p.base.rhsVal else (2 ^ 64 - p.base.rhsVal) % 2 ^ 64⟩ := by
  have h1n := hAbs.n1Le
  have h2n := hAbs.n2Le
  constructor
  all_goals dsimp only
  · exact hLow.divOk
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact
      ⟨slot_not_mem_ne (by omega), slot_not_mem_ne (by omega), slot_not_mem_ne (by omega),
        slot_not_mem_ne (by omega)⟩
  · exact
      ⟨slot_not_mem_ne (by omega), slot_not_mem_ne (by omega), slot_not_mem_ne (by omega),
        slot_not_mem_ne (by omega)⟩
  · exact
      ⟨slot_not_mem_ne (by omega), slot_not_mem_ne (by omega), slot_not_mem_ne (by omega),
        slot_not_mem_ne (by omega)⟩
  · exact
      ⟨slot_not_mem_ne (by omega), slot_not_mem_ne (by omega), slot_not_mem_ne (by omega),
        slot_not_mem_ne (by omega)⟩
  · intro m hm
    simp only [operandSlots, List.mem_singleton] at hm
    omega
  · intro m hm
    simp only [operandSlots, List.mem_singleton] at hm
    omega
  · intro m hm
    simp only [operandSlots, List.mem_singleton] at hm
    omega
  · intro m hm
    simp only [operandSlots, List.mem_singleton] at hm
    omega
  · exact hAbs.axLo4
  · exact hAbs.axHi4
  · exact hAbs.bxLo4
  · exact hAbs.bxHi4
  · exact sdiv_abs_lt req.args.ha
  · exact sdiv_abs_lt req.args.hb
  · exact sdiv_abs_pos req.args.hb hbNe0

/-- Simulates the sign-extraction, absolute-value, and unsigned-division prefix of signed `div`/`mod`. -/
private theorem binWide_sdiv_prep {c : WideBinCtx} {alloc1 alloc2 alloc3 : Alloc}
    {negA negB divCode : Flat.Stmt} (req : WideBinReq c) (hbNe0 : c.rhsVal ≠ 0)
    (hLow : SdivPrepLower c alloc1 alloc2 alloc3 negA negB divCode) :
    ∃ state5, SdivMidOut ⟨c, alloc1, alloc2, alloc3, negA, negB, divCode, state5⟩ := by
  obtain ⟨s4, hAbs⟩ := sdiv_prep_abs req hLow
  have h1n := hAbs.n1Le
  have h2n := hAbs.n2Le
  obtain ⟨s5, hDiv⟩ :=
    udiv64Code_reaches
      (sdiv_udiv_req (p := ⟨c, alloc1, alloc2, alloc3, negA, negB, divCode, s4⟩) req hbNe0 hLow
        hAbs)
  have hPresDiv := hDiv.preserved
  dsimp only at hPresDiv
  refine
    ⟨s5, h1n, hAbs.w1Eq, h2n, hAbs.w2Eq, hDiv.nextLe, ?_,
      Reaches.seqs_append hAbs.reach4 (hDiv.reach : Reaches c.flatCtx (seqs [divCode]) s4 s5),
      fun k hk => by
      dsimp only at hk
      exact
        (hPresDiv k (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hAbs.pres4 k hk),
      hDiv.dataAddr.trans hAbs.dataAddr4, hDiv.mem.trans hAbs.mem4, hDiv.world.trans hAbs.world4,
      ?_,
      (hPresDiv (c.alloc.nextSlot + 4) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        hAbs.saVal4,
      (hPresDiv (c.alloc.nextSlot + 5) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        hAbs.sbVal4,
      hDiv.quotLoVal, hDiv.quotHiVal, hDiv.remLoVal, hDiv.remHiVal⟩
  · have hWork := hDiv.workEq
    dsimp only at hWork ⊢
    omega
  · have hw := hDiv.workEq
    rw [hDiv.cost, hAbs.cost4, hw]
    change c.startState.cost + 64 = c.startState.cost + (alloc2.work + 64 - alloc2.work)
    omega

/-- Simulation proof for signed 64-bit `div` and `mod` lowered by `binWideCode`. -/
private theorem binWide_sdiv_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) (hty : c.scalarTy = .i64) (hbNe0 : c.rhsVal ≠ 0) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  let alloc0 : Alloc := { c.alloc with nextSlot := c.alloc.nextSlot + 10 }
  have hlow := req.lowered
  rw [hty, binWideCode_divMod_i64 hop c] at hlow
  dsimp only [Bind.bind, Except.bind] at hlow
  cases hnegA : neg64Code c.lhsLo c.lhsHi (c.alloc.nextSlot + 6) (c.alloc.nextSlot + 7) alloc0 with
  | error e =>
    rw [hnegA] at hlow
    cases hlow
  | ok resA =>
    rcases resA with ⟨negA, alloc1⟩
    rw [hnegA] at hlow
    dsimp only at hlow
    cases hnegB :
      neg64Code c.rhsLo c.rhsHi (c.alloc.nextSlot + 8) (c.alloc.nextSlot + 9) alloc1 with
    | error e =>
      rw [hnegB] at hlow
      cases hlow
    | ok resB =>
      rcases resB with ⟨negB, alloc2⟩
      rw [hnegB] at hlow
      dsimp only at hlow
      cases hdiv :
        udiv64Code (.slot (c.alloc.nextSlot + 6)) (.slot (c.alloc.nextSlot + 7))
          (.slot (c.alloc.nextSlot + 8)) (.slot (c.alloc.nextSlot + 9)) c.alloc.nextSlot
          (c.alloc.nextSlot + 1) (c.alloc.nextSlot + 2) (c.alloc.nextSlot + 3) alloc2 with
      | error e =>
        rw [hdiv] at hlow
        cases hlow
      | ok resD =>
        rcases resD with ⟨divCode, alloc3⟩
        rw [hdiv] at hlow
        dsimp only at hlow
        obtain ⟨state5, mid⟩ := binWide_sdiv_prep req hbNe0 ⟨hnegA, hnegB, hdiv⟩
        have hApp := req.applied
        rw [hty] at hApp
        rcases hop with hOp | hOp
        · rw [hOp] at hlow hApp
          simp only [beq_self_eq_true, ↓reduceIte] at hlow
          exact binWide_sdiv_div_reaches req mid hApp hlow
        · rw [hOp] at hlow hApp
          simp only [show (Core.BinOp.mod == Core.BinOp.div) = false by decide, Bool.false_eq_true,
            ↓reduceIte] at hlow
          exact binWide_sdiv_mod_reaches req mid hApp hlow

/-- Simulation proof for 64-bit `div` and `mod`, dispatching by signedness. -/
private theorem binWide_div_reaches {c : WideBinCtx} (req : WideBinReq c)
    (hop : c.op = .div ∨ c.op = .mod) :
    WidePairPost c.flatCtx c.alloc c.after c.code c.dstLo c.dstHi c.startState c.resultVal := by
  have hApp := req.applied
  have hbNe0 : c.rhsVal ≠ 0 := by
    rcases req.tyWide with hTy | hTy
    · simp only [hTy, Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Core.BinOp.applyNat, Scalar.hasArith, Bool.true_and,
        bne_iff_ne, ne_eq, Scalar.result] at hApp
      rcases hop with hOp | hOp <;>
        · rw [hOp] at hApp
          simp at hApp
          exact hApp.1
    · simp only [hTy, Core.BinOp.apply, Scalar.signed, Core.BinOp.isSigned, Core.BinOp.applySigned,
        bne_iff_ne, ne_eq, Scalar.result] at hApp
      rcases hop with hOp | hOp
      · rw [hOp] at hApp
        simp at hApp
        intro hb0
        rw [hb0] at hApp
        apply hApp.1.1
        simp [Scalar.toInt, Scalar.signed, Scalar.size]
      · rw [hOp] at hApp
        simp at hApp
        intro hb0
        rw [hb0] at hApp
        apply hApp.1
        simp [Scalar.toInt, Scalar.signed, Scalar.size]
  rcases req.tyWide with hTy | hTy
  · exact binWide_udiv_reaches req hop hTy hbNe0
  · exact binWide_sdiv_reaches req hop hTy hbNe0

/-- Repackages a four-conjunct non-membership hypothesis into `NotInWideOps`. -/
private theorem NotInWideOps.of_and {slot : Nat} {alo ahi blo bhi : Flat.Operand}
    (h :
      slot ∉ operandSlots alo ∧
        slot ∉ operandSlots ahi ∧ slot ∉ operandSlots blo ∧ slot ∉ operandSlots bhi) :
    NotInWideOps slot alo ahi blo bhi := by
  obtain ⟨hAlo, hAhi, hRhs⟩ := h
  exact ⟨hAlo, hAhi, hRhs.1, hRhs.2⟩

/-- Running `binWideCode` computes the 64-bit wide binary operation into `(rlo, rhi)`. -/
-- readability-allow: binders (public LowerSimWideBin API called by LowerSimValueProofs)
public theorem binWideCode_reaches {ctx : Flat.Ctx 32} {alloc after : Alloc} {code : Flat.Stmt}
    {op : Core.BinOp} {ty : Scalar} {rlo rhi : Nat} {alo ahi blo bhi : Flat.Operand}
    {st : Flat.State 32} {a b : Nat} {v : Val} (hty : ty = .u64 ∨ ty = .i64)
    (lowered : binWideCode op ty rlo rhi alo ahi blo bhi alloc = .ok (code, after))
    (hrlo_lt : rlo < alloc.nextSlot) (hrhi_lt : rhi < alloc.nextSlot) (hrNe : rlo ≠ rhi)
    (aloBelow : ∀ m ∈ operandSlots alo, m < alloc.nextSlot)
    (ahiBelow : ∀ m ∈ operandSlots ahi, m < alloc.nextSlot)
    (bloBelow : ∀ m ∈ operandSlots blo, m < alloc.nextSlot)
    (bhiBelow : ∀ m ∈ operandSlots bhi, m < alloc.nextSlot)
    (rloNot :
      rlo ∉ operandSlots alo ∧
        rlo ∉ operandSlots ahi ∧ rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi)
    (rhiNot :
      rhi ∉ operandSlots alo ∧
        rhi ∉ operandSlots ahi ∧ rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (halo : alo.eval st.frame = BitVec.ofNat 32 (a % 2 ^ 32))
    (hahi : ahi.eval st.frame = BitVec.ofNat 32 (a / 2 ^ 32))
    (hblo : blo.eval st.frame = BitVec.ofNat 32 (b % 2 ^ 32))
    (hbhi : bhi.eval st.frame = BitVec.ofNat 32 (b / 2 ^ 32))
    (happly : Core.BinOp.apply .w32 op ty a b = some v)
    (hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .lt ∧ op ≠ .le) :
    WidePairPost ctx alloc after code rlo rhi st v := by
  let args : WideBinArgs alloc rlo rhi alo ahi blo bhi st.frame a b :=
    ⟨hrlo_lt, hrhi_lt, hrNe, aloBelow, ahiBelow, bloBelow, bhiBelow, NotInWideOps.of_and rloNot,
      NotInWideOps.of_and rhiNot, ha, hb, halo, hahi, hblo, hbhi⟩
  let req :
    WideBinReq ⟨ctx, alloc, after, code, op, ty, rlo, rhi, alo, ahi, blo, bhi, st, a, b, v⟩ :=
    ⟨hty, lowered, args, happly⟩
  cases op with
  | eq
  | ne
  | lt
  | le => simp at hne
  | add => exact binWide_add_reaches req (.inl rfl)
  | addW => exact binWide_add_reaches req (.inr rfl)
  | sub => exact binWide_sub_reaches req (.inl rfl)
  | subW => exact binWide_sub_reaches req (.inr rfl)
  | mul => exact binWide_mul_reaches req (.inl rfl)
  | mulW => exact binWide_mul_reaches req (.inr rfl)
  | mulHi => exact binWide_mulHi_reaches req rfl
  | band => exact binWide_bits_reaches req (.inl rfl)
  | bor => exact binWide_bits_reaches req (.inr (.inl rfl))
  | bxor => exact binWide_bits_reaches req (.inr (.inr rfl))
  | shl => exact binWide_shl_reaches req rfl
  | shr => exact binWide_shr_reaches req rfl
  | div => exact binWide_div_reaches req (.inl rfl)
  | mod => exact binWide_div_reaches req (.inr rfl)

end Millipede.Lower.Sim
