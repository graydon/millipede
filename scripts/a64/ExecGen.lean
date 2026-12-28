import Millipede.Target.A64.Sem
import Millipede.Target.A64.Asm

/-!
Differential execution generator and comparator for AArch64 (`Millipede.A64.Sem`).

`gen SEED COUNT OUT_DIR` generates `COUNT` seeded AArch64 test cases (targeted edge cases,
`bl`/`ret` call-return checks, multi-instruction dependency chains, and randomized straight-line
plus forward/backward branch cases), runs each on `Millipede.A64.step`, writes `OUT_DIR/model.txt`
with the final registers, `NZCV` flags, and scratch memory, and writes `OUT_DIR/cases.s` holding
the exact encoded bytes and starting state for `scripts/a64/exec_harness.c`.

`compare MODEL_DUMP RUN_DUMP [LABEL]` compares a harness run against `model.txt`, skipping any
register or flag that the model leaves undefined, and exits non-zero on any mismatch.
-/

open Millipede
open Millipede.A64

def scratchBase : Nat := 0x10000000
def scratchSize : Nat := 4096
def codeBase : Nat := 0x20000000
def initSpOffset : Nat := 0x800

def allRegs : Array Reg :=
  #[.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
    .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .sp]

def gpRegs : Array Reg :=
  #[.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
    .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

def allRegOps : Array RegOp :=
  #[.add, .sub, .and, .orr, .eor, .mul, .umulh, .udiv, .sdiv, .lslv, .lsrv, .asrv]

def allConds : Array Cond :=
  #[.eq, .ne, .hs, .lo, .hi, .ls, .ge, .lt, .gt, .le]

def allWidths : Array Flat.Width :=
  #[.w1, .w2, .w4, .w8]

def interestingVals : Array UInt64 :=
  #[0, 1, 2, 3, 7, 15, 31, 32, 63, 64, 65, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff,
    0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
    0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001,
    0xffffffffffffffff, 0xfffffffffffffffe, 0x123456789abcdef0, 0xdeadbeefcafebabe]

structure Rng where
  state : UInt64

def Rng.next (rng : Rng) : UInt64 × Rng :=
  let s := rng.state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  (z, { state := s })

def Rng.natBelow (rng : Rng) (bound : Nat) : Nat × Rng :=
  let (w, rng') := rng.next
  if bound == 0 then (0, rng') else (w.toNat % bound, rng')

def Rng.range (rng : Rng) (lo hi : Nat) : Nat × Rng :=
  if hi < lo then (lo, rng)
  else
    let (n, rng') := rng.natBelow (hi - lo + 1)
    (lo + n, rng')

def Rng.bool (rng : Rng) : Bool × Rng :=
  let (n, rng') := rng.natBelow 2
  (n == 1, rng')

def Rng.pick {α : Type} [Inhabited α] (rng : Rng) (xs : Array α) : α × Rng :=
  let (i, rng') := rng.natBelow xs.size
  (xs[i]!, rng')

def Rng.value (rng : Rng) : UInt64 × Rng :=
  let (p, rng1) := rng.natBelow 10
  if p < 4 then rng1.pick interestingVals else rng1.next

def Rng.imm12 (rng : Rng) : Nat × Rng :=
  let (p, rng1) := rng.natBelow 10
  if p < 3 then
    let edges : Array Nat := #[0, 1, 2, 16, 255, 256, 2048, 4094, 4095]
    rng1.pick edges
  else rng1.natBelow 4096

def Rng.imm16 (rng : Rng) : Nat × Rng :=
  let (p, rng1) := rng.natBelow 10
  if p < 3 then
    let edges : Array Nat := #[0, 1, 2, 0x7fff, 0x8000, 0xffff]
    rng1.pick edges
  else rng1.natBelow 65536

structure GenCtx where
  baseReg : Reg
  safeDsts : Array Reg
  recent : Array Reg
  spOff : Nat
  hasFlags : Bool
  nextLabel : Nat

inductive CaseBody where
  | asm (instrs : List Instr)
  | mach (instrs : List MachInstr)

structure CaseSpec where
  regs : Array UInt64
  body : CaseBody
  initNzcv : Nat

def CaseSpec.withBaseAndSp (regs : Array UInt64) (baseReg : Reg) (baseVal : Nat) (spVal : Nat) :
    Array UInt64 :=
  (regs.set! baseReg.num (UInt64.ofNat baseVal)).set! Reg.sp.num (UInt64.ofNat spVal)

def GenCtx.pushRecent (ctx : GenCtx) (r : Reg) : GenCtx :=
  if r == .sp then ctx
  else
    let next := ctx.recent.push r
    let trimmed := if next.size > 6 then next.extract (next.size - 6) next.size else next
    { ctx with recent := trimmed }

def pickGpSrc (rng : Rng) (ctx : GenCtx) : Reg × Rng :=
  let (p, r1) := rng.natBelow 10
  if p < 5 && !ctx.recent.isEmpty then r1.pick ctx.recent
  else r1.pick gpRegs

/-- Pick an aligned byte offset in `[lo, hi]` for `width`. -/
def pickAlignedOffset (rng : Rng) (width : Flat.Width) (lo hi : Nat) : Nat × Rng :=
  let step := width.bytes
  let minSlot := (lo + step - 1) / step
  if hi < step || hi - step < lo then (lo, rng)
  else
    let maxSlot := (hi - step) / step
    if maxSlot < minSlot then (minSlot * step, rng)
    else
      let (slot, rng') := rng.range minSlot maxSlot
      (slot * step, rng')

/-- Emit one safe straight-line instruction without modifying `baseReg` or `sp`. -/
def genBodyInstr (rng : Rng) (ctx : GenCtx) (allowMem : Bool := true) :
    List Instr × GenCtx × Rng := Id.run do
  let (d, r1) := rng.pick ctx.safeDsts
  let (s1, r2) := r1.pick allRegs
  let (s2, r3) := pickGpSrc r2 ctx
  let (s1Gp, r4) := pickGpSrc r3 ctx
  let maxKind := if allowMem then 13 else 9
  let (kind, r5) := r4.natBelow maxKind
  if kind < 3 then
    let (op, r6) := r5.pick allRegOps
    return ([.reg op d s1Gp s2], ctx.pushRecent d, r6)
  else if kind == 3 then
    return ([.mvn d s1Gp], ctx.pushRecent d, r5)
  else if kind == 4 then
    let (acc, r6) := pickGpSrc r5 ctx
    return ([.msub d s1Gp s2 acc], ctx.pushRecent d, r6)
  else if kind == 5 then
    let (imm, r6) := r5.imm12
    let (sub?, r7) := r6.bool
    let instr := if sub? then Instr.subImm d s1 imm else Instr.addImm d s1 imm
    return ([instr], ctx.pushRecent d, r7)
  else if kind == 6 then
    let (imm, r6) := r5.imm16
    let (shift, r7) := r6.natBelow 4
    let (keep?, r8) := r7.bool
    let instr := if keep? then Instr.movk d imm shift else Instr.movz d imm shift
    return ([instr], ctx.pushRecent d, r8)
  else if kind == 7 then
    let (useImm, r6) := r5.bool
    if useImm then
      let (imm, r7) := r6.imm12
      return ([.cmpImm s1 imm], { ctx with hasFlags := true }, r7)
    else
      let (lhs, r7) := pickGpSrc r6 ctx
      return ([.cmp lhs s2], { ctx with hasFlags := true }, r7)
  else if kind == 8 then
    if ctx.hasFlags then
      let (cond, r6) := r5.pick allConds
      return ([.cset d cond], ctx.pushRecent d, r6)
    else
      let (op, r6) := r5.pick allRegOps
      return ([.reg op d s1Gp s2], ctx.pushRecent d, r6)
  else if kind == 9 then
    -- Base + offset load
    let (w, r6) := r5.pick allWidths
    let (useSp, r7) := r6.bool
    if useSp then
      let (off, r8) := pickAlignedOffset r7 w 0 (scratchSize - ctx.spOff)
      return ([.ldr w d .sp off], ctx.pushRecent d, r8)
    else
      let (off, r8) := pickAlignedOffset r7 w 0 scratchSize
      return ([.ldr w d ctx.baseReg off], ctx.pushRecent d, r8)
  else if kind == 10 then
    -- Base + offset store
    let (w, r6) := r5.pick allWidths
    let (useSp, r7) := r6.bool
    if useSp then
      let (off, r8) := pickAlignedOffset r7 w 0 (scratchSize - ctx.spOff)
      return ([.str w s1Gp .sp off], ctx, r8)
    else
      let (off, r8) := pickAlignedOffset r7 w 0 scratchSize
      return ([.str w s1Gp ctx.baseReg off], ctx, r8)
  else if kind == 11 then
    -- Indexed load (set index into a safe reg distinct from baseReg)
    let (w, r6) := r5.pick allWidths
    let (scaled, r7) := r6.bool
    let (idxReg, r8) := r7.pick ctx.safeDsts
    let (dstReg, r9) := r8.pick ctx.safeDsts
    let (useSp, r10) := r9.bool
    let scale := if scaled then w.bytes else 1
    if useSp then
      let maxIdx := (scratchSize - ctx.spOff - w.bytes) / scale
      let (idxVal, r11) := r10.range 0 maxIdx
      return ([.movz idxReg idxVal 0, .ldrIdx w dstReg .sp idxReg scaled], ctx.pushRecent dstReg, r11)
    else
      let maxIdx := (scratchSize - w.bytes) / scale
      let (idxVal, r11) := r10.range 0 maxIdx
      return ([.movz idxReg idxVal 0, .ldrIdx w dstReg ctx.baseReg idxReg scaled], ctx.pushRecent dstReg, r11)
  else
    -- Indexed store
    let (w, r6) := r5.pick allWidths
    let (scaled, r7) := r6.bool
    let (idxReg, r8) := r7.pick ctx.safeDsts
    let otherDsts := ctx.safeDsts.filter (· != idxReg)
    let (srcReg, r9) := r8.pick (if otherDsts.isEmpty then gpRegs else otherDsts)
    let (useSp, r10) := r9.bool
    let scale := if scaled then w.bytes else 1
    if useSp then
      let maxIdx := (scratchSize - ctx.spOff - w.bytes) / scale
      let (idxVal, r11) := r10.range 0 maxIdx
      return ([.movz idxReg idxVal 0, .strIdx w srcReg .sp idxReg scaled], ctx, r11)
    else
      let maxIdx := (scratchSize - w.bytes) / scale
      let (idxVal, r11) := r10.range 0 maxIdx
      return ([.movz idxReg idxVal 0, .strIdx w srcReg ctx.baseReg idxReg scaled], ctx, r11)

/-- Emit one top-level step, which may adjust `sp` (16-byte aligned) or emit a forward/backward branch. -/
def genTopStep (rng : Rng) (ctx : GenCtx) : List Instr × GenCtx × Rng := Id.run do
  let (kind, r1) := rng.natBelow 14
  if kind == 0 then
    -- Adjust sp by a 16-byte multiple staying inside [0x200, 0xE00]
    let (deltaSlots, r2) := r1.range 0 8
    let delta := deltaSlots * 16
    let (sub?, r3) := r2.bool
    if sub? && ctx.spOff ≥ 0x200 + delta then
      return ([.subImm .sp .sp delta], { ctx with spOff := ctx.spOff - delta }, r3)
    else if !sub? && ctx.spOff + delta ≤ 0xE00 then
      return ([.addImm .sp .sp delta], { ctx with spOff := ctx.spOff + delta }, r3)
    else
      return ([.addImm .sp .sp 0], ctx, r3)
  else if kind == 1 && ctx.hasFlags then
    -- Forward conditional branch diamond or skip
    let (cond, r2) := r1.pick allConds
    let (diamond?, r3) := r2.bool
    let lblA := ctx.nextLabel
    let lblB := ctx.nextLabel + 1
    let (b1, ctx1, r4) := genBodyInstr r3 ctx true
    let (b2, ctx2, r5) := genBodyInstr r4 ctx1 true
    if diamond? then
      let instrs := [.bcond cond lblA] ++ b1 ++ [.b lblB, .label lblA] ++ b2 ++ [.label lblB]
      return (instrs, { ctx2 with nextLabel := lblB + 1 }, r5)
    else
      let instrs := [.bcond cond lblA] ++ b1 ++ [.label lblA]
      return (instrs, { ctx1 with nextLabel := lblA + 1 }, r4)
  else if kind == 2 then
    -- Unconditional forward branch skipping dead instruction(s)
    let lbl := ctx.nextLabel
    let (b1, _, r2) := genBodyInstr r1 ctx false
    return ([.b lbl] ++ b1 ++ [.label lbl], { ctx with nextLabel := lbl + 1 }, r2)
  else if kind == 3 && ctx.hasFlags then
    -- Guarded backward conditional branch (loop-free negative offset)
    let (cond, r2) := r1.pick allConds
    let lBack := ctx.nextLabel
    let lEntry := ctx.nextLabel + 1
    let lDone := ctx.nextLabel + 2
    let (b1, ctx1, r3) := genBodyInstr r2 ctx true
    let (b2, ctx2, r4) := genBodyInstr r3 ctx1 true
    let instrs :=
      [.b lEntry, .label lBack] ++ b1 ++ [.b lDone, .label lEntry, .bcond cond lBack] ++ b2 ++
        [.label lDone]
    return (instrs, { ctx2 with nextLabel := lDone + 1 }, r4)
  else
    genBodyInstr r1 ctx true

/-- Targeted stress cases covering tricky edge cases for every A64 instruction family. -/
def genTargetedCase (idx : Nat) (rng : Rng) : CaseSpec × Rng := Id.run do
  let mut r := rng
  let mut initRegs := Array.mkEmpty 32
  for _ in [:32] do
    let (v, r') := r.value
    initRegs := initRegs.push v
    r := r'
  let baseReg := gpRegs[(idx * 7 + 3) % gpRegs.size]!
  let safe := gpRegs.filter (· != baseReg)
  let rA := safe[0]!
  let rB := safe[1]!
  let rC := safe[2]!
  let rD := safe[3]!
  let rE := safe[4]!
  let regs := CaseSpec.withBaseAndSp initRegs baseReg scratchBase (scratchBase + initSpOffset)
  let initNzcv := (idx * 5) % 16

  if idx == 0 then
    -- All 12 RegOps + mvn + msub
    let instrs : List Instr := [
      .reg .add rA rB rC, .reg .sub rD rA rC, .reg .and rE rA rB,
      .reg .orr rA rE rD, .reg .eor rB rA rE, .reg .mul rC rA rB,
      .reg .umulh rD rB rC, .reg .udiv rE rC rD, .reg .sdiv rA rD rE,
      .reg .lslv rB rA rC, .reg .lsrv rC rB rD, .reg .asrv rD rC rE,
      .mvn rE rD, .msub rA rB rC rE, .cmp rA rD
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 1 then
    -- udiv and sdiv corner cases: zero divisor, INT64_MIN / -1, all sign combinations
    let regs := ((((regs.set! rA.num 0x8000000000000000).set! rB.num 0xffffffffffffffff).set!
      rC.num 0).set! rD.num 0xffffffffffffff9c).set! rE.num 7
    let rF := safe[5]!
    let rG := safe[6]!
    let rH := safe[7]!
    let instrs : List Instr := [
      .reg .udiv rF rA rC,  -- / 0 -> 0
      .reg .sdiv rG rA rC,  -- / 0 -> 0
      .reg .sdiv rH rA rB,  -- INT64_MIN / -1 -> INT64_MIN
      .reg .sdiv rA rD rE,  -- neg / pos
      .reg .sdiv rB rE rD,  -- pos / neg
      .reg .sdiv rC rD rD,  -- neg / neg
      .reg .udiv rD rE rB,  -- small / allOnes
      .cmp rH rA
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 2 then
    -- umulh, mul, and msub aliasing corner cases
    let regs := ((regs.set! rA.num 0xffffffffffffffff).set! rB.num 0x8000000000000000).set!
      rC.num 0x123456789abcdef1
    let instrs : List Instr := [
      .reg .umulh rD rA rA,
      .reg .mul rE rA rA,
      .reg .umulh rA rB rC,
      .msub rD rB rC rD,
      .msub rB rB rC rE,
      .msub rC rC rC rA,
      .cmp rD rE
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 3 then
    -- Shifts with boundary counts (0, 1, 31, 32, 63, 64, 65, -1) and negative LHS
    let regs := (regs.set! rA.num 0x8000000000000001).set! rB.num 0xffffffffffffffff
    let rF := safe[5]!
    let rG := safe[6]!
    let instrs : List Instr := [
      .movz rC 0 0, .reg .lslv rD rA rC, .reg .lsrv rE rA rC, .reg .asrv rF rA rC,
      .movz rC 63 0, .reg .lslv rG rB rC, .reg .lsrv rD rA rC, .reg .asrv rE rA rC,
      .movz rC 64 0, .reg .lslv rF rA rC, .reg .lsrv rG rA rC, .reg .asrv rD rA rC,
      .movz rC 65 0, .reg .lslv rE rA rC, .reg .lsrv rF rB rC, .reg .asrv rG rA rC,
      .reg .asrv rD rA rB,
      .cmp rD rG
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 4 then
    -- movz and movk across all 4 shifts + mvn
    let instrs : List Instr := [
      .movz rA 0x1234 0, .movk rA 0x5678 1, .movk rA 0x9abc 2, .movk rA 0xdef0 3,
      .movz rB 0xffff 3, .movk rB 0x0001 0, .movk rB 0x8000 2,
      .mvn rC rA, .movk rC 0x0000 1,
      .cmp rA rC
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 5 then
    -- addImm, subImm, cmpImm with sp and GP registers at boundary immediates
    let instrs : List Instr := [
      .addImm .sp .sp 16, .subImm .sp .sp 32, .addImm rA .sp 0, .subImm rB .sp 4095,
      .addImm rC baseReg 4095, .subImm rD rC 4095,
      .cmpImm .sp 0, .cset rE .hi,
      .cmpImm .sp 4095, .addImm .sp baseReg 2048
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 6 && idx < 16 then
    -- All 10 Conds on cset and bcond, testing equal, unsigned lt/gt, signed overflow
    let cond := allConds[idx - 6]!
    let pairs : Array (UInt64 × UInt64) := #[
      (0, 0), (0, 1), (1, 0),
      (0x7fffffffffffffff, 0xffffffffffffffff),
      (0x8000000000000000, 1),
      (0xffffffffffffffff, 0xfffffffffffffffe)
    ]
    let (lhsV, rhsV) := pairs[(idx - 6) % pairs.size]!
    let regs := (regs.set! rA.num lhsV).set! rB.num rhsV
    let instrs : List Instr := [
      .cmp rA rB,
      .cset rC cond,
      .bcond cond 0,
      .movz rD 0x1111 0,
      .b 1,
      .label 0,
      .movz rD 0x2222 0,
      .label 1,
      .cmp rB rA,
      .cset rE cond
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 16 && idx < 20 then
    -- Base+offset loads and stores across w1, w2, w4, w8, sp, and unaligned GP base
    let w := allWidths[idx - 16]!
    let maxOff := (4095 / w.bytes) * w.bytes
    let instrs : List Instr := [
      .str w rA baseReg 0,
      .str w rB baseReg maxOff,
      .ldr w rC baseReg 0,
      .ldr w rD baseReg maxOff,
      .str .w8 rA .sp 0,
      .ldr .w1 rE .sp 3,
      .addImm rE baseReg 3, -- unaligned address SCRATCH + 3
      .str w rB rE (if w == .w8 then 8 else w.bytes),
      .ldr w rA rE (if w == .w8 then 8 else w.bytes),
      .addImm rE baseReg 16,
      .ldr w rE rE 0, -- dst == base
      .cmp rC rD
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 20 && idx < 24 then
    -- Indexed loads and stores (scaled and unscaled, positive and negative wrap-around index)
    let w := allWidths[idx - 20]!
    let instrs : List Instr := [
      .movz rB 5 0,
      .strIdx w rA baseReg rB true,
      .ldrIdx w rC baseReg rB true,
      .movz rD 17 0,
      .strIdx w rA baseReg rD false,
      .ldrIdx w rD baseReg rD false, -- dst == index
      -- Negative wrap-around index from sp (sp = SCRATCH + 0x800): idx = -16
      .reg .eor rE rE rE,
      .subImm rE rE 16,
      .strIdx w rA .sp rE false,
      .ldrIdx w rB .sp rE true,
      .cmp rC rD
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 24 && idx < 28 then
    -- Multi-branch forward control flow with taken and not-taken paths and scratch writes
    let cond1 := allConds[(idx * 3) % allConds.size]!
    let cond2 := allConds[(idx * 7 + 1) % allConds.size]!
    let instrs : List Instr := [
      .cmp rA rB,
      .bcond cond1 0,
      .reg .add rC rA rB,
      .str .w8 rC baseReg 64,
      .b 1,
      .label 0,
      .reg .sub rC rA rB,
      .str .w8 rC baseReg 64,
      .label 1,
      .cmp rC rD,
      .bcond cond2 2,
      .ldr .w4 rE baseReg 64,
      .label 2,
      .cset rD cond2
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 28 && idx < 32 then
    -- No cmp/cmpImm at all, so NZCV remains undefined (`????`)
    let instrs : List Instr := [
      .reg .add rA rB rC,
      .reg .asrv rD rA rE,
      .msub rE rA rB rC,
      .movz rB 0xabcd 1,
      .movk rB 0xef01 3,
      .str .w8 rB baseReg 128,
      .ldr .w4 rC baseReg 128,
      .movz rD 9 0,
      .ldrIdx .w1 rA baseReg rD false,
      .b 0,
      .reg .eor rA rA rA,
      .label 0
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 32 && idx < 36 then
    -- Extended sdiv/udiv edge cases + aliasing (INT64_MIN / {1, 2, -2}, INT64_MAX / -1, -7 / 3, 7 / -3, -7 / -3)
    let rF := safe[5]!
    let rG := safe[6]!
    let rH := safe[7]!
    let regs := ((((((regs.set! rA.num 0x8000000000000000).set! rB.num 2).set!
      rC.num 0xfffffffffffffffe).set! rD.num 0x7fffffffffffffff).set!
      rE.num 0xffffffffffffffff).set! rF.num 0xfffffffffffffff9).set!
      rG.num 0xfffffffffffffffd
    let instrs : List Instr := [
      .reg .sdiv rH rA rB,   -- INT64_MIN / 2
      .reg .sdiv rA rA rC,   -- INT64_MIN / -2 (dst == lhs)
      .reg .sdiv rD rD rE,   -- INT64_MAX / -1
      .movz rB 3 0,
      .reg .sdiv rC rF rB,   -- -7 / 3
      .movz rB 7 0,
      .reg .sdiv rE rB rG,   -- 7 / -3
      .reg .sdiv rF rF rG,   -- -7 / -3 (dst == lhs)
      .reg .udiv rG rG rG,   -- x / x = 1
      .movz rB 0 0,
      .reg .udiv rB rB rB,   -- 0 / 0 = 0
      .cmp rH rA
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 36 && idx < 40 then
    -- Overlapping wide-store -> narrow-load & narrow-store -> wide-load (base+off and indexed)
    let w := allWidths[idx - 36]!
    let regs := (regs.set! rA.num 0x1122334455667788).set! rB.num 0xfedcba9876543210
    let rF := safe[5]!
    let instrs : List Instr := [
      .str .w8 rA baseReg 256,
      .ldr .w1 rC baseReg 256,
      .ldr .w1 rD baseReg 263,
      .ldr .w2 rE baseReg 258,
      .ldr .w4 rF baseReg 260,
      .str w rB baseReg 256,
      .ldr .w8 rA baseReg 256,
      .movz rC 256 0,
      .strIdx w rB baseReg rC false,
      .ldrIdx .w8 rD baseReg rC false,
      .cmp rA rD
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx ≥ 40 && idx < 44 then
    -- Signed overflow and carry flag edges on cmp & cmpImm across all 10 Conds
    let pairs : Array (UInt64 × UInt64) := #[
      (0x8000000000000000, 1),                 -- V=1, N=0, C=1, Z=0
      (0x7fffffffffffffff, 0xffffffffffffffff), -- V=1, N=1, C=0, Z=0
      (0, 1),                                  -- V=0, N=1, C=0, Z=0
      (0x8000000000000000, 0x8000000000000000)  -- V=0, N=0, C=1, Z=1
    ]
    let (lhsV, rhsV) := pairs[idx - 40]!
    let regs := (regs.set! rA.num lhsV).set! rB.num rhsV
    let rF := safe[5]!
    let rG := safe[6]!
    let instrs : List Instr := [
      .cmp rA rB,
      .cset rC .lt, .cset rD .le, .cset rE .gt, .cset rF .ge, .cset rG .hi,
      .reg .add rC rC rD, .reg .add rC rC rE, .reg .add rC rC rF, .reg .add rC rC rG,
      .cset rD .lo, .cset rE .hs, .cset rF .ls, .cset rG .eq,
      .reg .add rC rC rD, .reg .add rC rC rE, .reg .add rC rC rF, .reg .add rC rC rG,
      .cmpImm rA (if idx % 2 == 0 then 0 else 4095),
      .cset rD .ne
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)
  else if idx == 44 || idx == 45 then
    -- blRel + ret subroutine call/return checking exact PC-independent x30 delta
    let safeNoLr := safe.filter (· != .x30)
    let tA := safeNoLr[0]!
    let tB := safeNoLr[1]!
    let tC := safeNoLr[2]!
    let tD := safeNoLr[3]!
    let machs : List MachInstr := [
      .blRel 8,                   -- +0: x30 := pc+4, jump to +8
      .bRel 32,                   -- +4: jump to +36
      .plain (.addImm tA .x30 0), -- +8: tA := pc+4
      .blRel 12,                  -- +12: x30 := pc+16, jump to +24
      .plain (.reg .sub tB .x30 tA), -- +16: tB := (pc+16) - (pc+4) = 12
      .bRel 16,                   -- +20: jump to +36
      .plain (.reg (if idx == 44 then .add else .eor) tC tC tD), -- +24: callee body
      .plain .ret,                -- +28: return to x30 (+16)
      .plain (.movz tC 0xbad 0),  -- +32: dead
      .plain (.movz tA 0 0),      -- +36: scrub raw PC from tA
      .plain (.movz .x30 0 0)     -- +40: scrub raw PC from x30
    ]
    return ({ regs, body := .mach machs, initNzcv }, r)
  else
    -- idx in 46..55: deep multi-instruction dependency chains
    let cond1 := allConds[idx % allConds.size]!
    let cond2 := allConds[(idx * 3 + 2) % allConds.size]!
    let w := allWidths[idx % allWidths.size]!
    let rF := safe[5]!
    let regs := ((regs.set! rA.num (if idx % 2 == 0 then 0x8000000000000001 else 0x7ffffffffffffffe)).set!
      rB.num (if idx % 3 == 0 then 0xffffffffffffff9c else 0x123456789abcdef1)).set!
      rC.num (UInt64.ofNat (idx * 7 + 5))
    let instrs : List Instr := [
      .reg .eor rD rA rB,
      .reg .asrv rD rD rC,
      .reg .mul rE rD rB,
      .reg .umulh rF rE rA,
      .msub rA rE rF rD,
      .reg .sdiv rB rA rC,
      .reg .udiv rC rF rB,
      .reg .add rD rB rC,
      .str .w8 rD baseReg 512,
      .str w rE baseReg 512,
      .ldr .w8 rF baseReg 512,
      .ldr w rA baseReg 512,
      .cmp rF rD,
      .bcond cond1 0,
      .reg .lslv rD rF rA,
      .movk rD 0x5a5a 2,
      .b 1,
      .label 0,
      .mvn rD rF,
      .reg .lsrv rD rD rA,
      .label 1,
      .cmpImm rD 1024,
      .cset rE cond2,
      .bcond cond2 2,
      .reg .sub rF rD rE,
      .label 2,
      .addImm rA rF 77
    ]
    return ({ regs, body := .asm instrs, initNzcv }, r)

def genCase (idx : Nat) (rng : Rng) : CaseSpec × Rng := Id.run do
  if idx < 56 then
    return genTargetedCase idx rng
  let mut r := rng
  let mut initRegs := Array.mkEmpty 32
  for _ in [:32] do
    let (v, r') := r.value
    initRegs := initRegs.push v
    r := r'
  let (baseIdx, r1) := r.natBelow gpRegs.size
  r := r1
  let baseReg := gpRegs[baseIdx]!
  let regs := CaseSpec.withBaseAndSp initRegs baseReg scratchBase (scratchBase + initSpOffset)
  let safeDsts := gpRegs.filter (· != baseReg)
  let (noFlagsRoll, r2) := r.natBelow 8
  let allowFlags := noFlagsRoll != 0
  r := r2
  let mut ctx : GenCtx :=
    { baseReg, safeDsts, recent := #[], spOff := initSpOffset, hasFlags := false, nextLabel := 0 }
  let mut instrs : List Instr := []
  if allowFlags then
    let (useImm, r3) := r.bool
    let (lhs, r4) := r3.pick gpRegs
    let (rhs, r5) := r4.pick gpRegs
    let (imm, r6) := r5.imm12
    r := r6
    instrs := if useImm then [.cmpImm lhs imm] else [.cmp lhs rhs]
    ctx := { ctx with hasFlags := true }
  let (len, r7) := r.range 6 18
  r := r7
  for _ in [:len] do
    let (stepInstrs, ctx', r') := genTopStep r ctx
    let filtered := if allowFlags then stepInstrs else
      stepInstrs.filter fun
        | .cmp _ _ | .cmpImm _ _ | .cset _ _ | .bcond _ _ => false
        | _ => true
    instrs := instrs ++ filtered
    ctx := if allowFlags then ctx' else { ctx' with hasFlags := false }
    r := r'
  let initNzcv := (idx * 5 + 3) % 16
  return ({ regs, body := .asm instrs, initNzcv }, r)

def hexDigit (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat ('0'.toNat + n)
  else UInt8.ofNat ('a'.toNat + (n - 10))

def hex16 (word : Nat) : String := Id.run do
  let mut buf := ByteArray.emptyWithCapacity 16
  for k in [:16] do
    let shift := (15 - k) * 4
    buf := buf.push (hexDigit ((word >>> shift) &&& 0xf))
  return String.fromUTF8! buf

def flagText : Option Bool → String
  | some true => "1"
  | some false => "0"
  | none => "?"

def runA64 (env : MachEnv) (codeLen : Nat) : Nat → MachState → Option MachState
  | 0, state =>
    if state.pc.toNat == codeBase + codeLen then some state else none
  | fuel + 1, state =>
    if state.pc.toNat == codeBase + codeLen then some state
    else match step env state with
      | some next => runA64 env codeLen fuel next
      | none => none

def initialScratchByte (addr : Nat) : UInt8 :=
  UInt8.ofNat (((addr - scratchBase) * 37 + 11) % 256)

def dumpScratch (mem : Memory) : String := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (scratchSize * 2)
  for i in [:scratchSize] do
    let b := (mem.bytes (scratchBase + i)).toNat
    buf := buf.push (hexDigit ((b >>> 4) &&& 0xf))
    buf := buf.push (hexDigit (b &&& 0xf))
  return String.fromUTF8! buf

def encodeBody : CaseBody → Except String (List UInt8 × Nat)
  | .asm instrs => do
    let out ← A64.assemble instrs
    return (out.bytes, instrs.length)
  | .mach machs => do
    let bytes ← machs.foldlM (init := []) fun acc m =>
      match A64.encodeBytes m with
      | some bs => .ok (acc ++ bs)
      | none => .error "A64.encodeBytes failed"
    return (bytes, machs.length)

def runModelCase (spec : CaseSpec) : Except String (List UInt8 × String) := do
  let (bytes, instrCount) ← encodeBody spec.body
  let codeArr := ByteArray.mk bytes.toArray
  let codeLen := codeArr.size
  let mem : Memory :=
    { bytes := fun addr =>
        if codeBase ≤ addr && addr < codeBase + codeLen then
          codeArr[addr - codeBase]!
        else if scratchBase ≤ addr && addr < scratchBase + scratchSize then
          initialScratchByte addr
        else 0,
      regions := [{ base := codeBase, size := codeLen, writable := false },
                  { base := scratchBase, size := scratchSize, writable := true }] }
  let env : MachEnv :=
    { code := [{ base := codeBase, size := codeLen, writable := false }],
      cEntries := [],
      syscalls := SyscallSpec.linux,
      oracle := fun _ _ => { result := 0, bytesOut := [] } }
  let start : MachState :=
    { regs := fun reg => some (BitVec.ofNat 64 spec.regs[reg.num]!.toNat),
      pc := BitVec.ofNat 64 codeBase,
      flags := Flags.undefined,
      mem,
      world := [] }
  match runA64 env codeLen (instrCount * 2 + 16) start with
  | none => return (bytes, "stuck")
  | some final =>
    let regParts := allRegs.toList.map fun reg =>
      match final.regs reg with
      | some v => hex16 v.toNat
      | none => "?"
    let flags := final.flags
    let flagStr := s!"{flagText flags.n}{flagText flags.z}{flagText flags.c}{flagText flags.v}"
    let memStr := dumpScratch final.mem
    return (bytes, s!"{" ".intercalate regParts} {flagStr} {memStr}")

def asmPreamble : String :=
  ".text\n" ++
  ".balign 4\n" ++
  "a64_save_c:\n" ++
  "  sub sp, sp, #80\n" ++
  "  stp x19, x20, [sp, #0]\n" ++
  "  stp x21, x22, [sp, #16]\n" ++
  "  stp x23, x24, [sp, #32]\n" ++
  "  stp x25, x26, [sp, #48]\n" ++
  "  stp x27, x28, [sp, #64]\n" ++
  "  adrp x9, a64_saved_sp\n" ++
  "  add x9, x9, :lo12:a64_saved_sp\n" ++
  "  mov x10, sp\n" ++
  "  str x10, [x9]\n" ++
  "  ret\n" ++
  "\n" ++
  ".balign 4\n" ++
  "a64_exit:\n" ++
  "  fmov d0, x9\n" ++
  "  adrp x9, a64_out\n" ++
  "  add x9, x9, :lo12:a64_out\n" ++
  "  stp x0, x1, [x9, #0]\n" ++
  "  stp x2, x3, [x9, #16]\n" ++
  "  stp x4, x5, [x9, #32]\n" ++
  "  stp x6, x7, [x9, #48]\n" ++
  "  str x8, [x9, #64]\n" ++
  "  fmov x8, d0\n" ++
  "  str x8, [x9, #72]\n" ++
  "  stp x10, x11, [x9, #80]\n" ++
  "  stp x12, x13, [x9, #96]\n" ++
  "  stp x14, x15, [x9, #112]\n" ++
  "  stp x16, x17, [x9, #128]\n" ++
  "  stp x18, x19, [x9, #144]\n" ++
  "  stp x20, x21, [x9, #160]\n" ++
  "  stp x22, x23, [x9, #176]\n" ++
  "  stp x24, x25, [x9, #192]\n" ++
  "  stp x26, x27, [x9, #208]\n" ++
  "  stp x28, x29, [x9, #224]\n" ++
  "  str x30, [x9, #240]\n" ++
  "  mov x8, sp\n" ++
  "  str x8, [x9, #248]\n" ++
  "  mrs x8, nzcv\n" ++
  "  str x8, [x9, #256]\n" ++
  "  adrp x9, a64_saved_sp\n" ++
  "  add x9, x9, :lo12:a64_saved_sp\n" ++
  "  ldr x10, [x9]\n" ++
  "  mov sp, x10\n" ++
  "  ldp x19, x20, [sp, #0]\n" ++
  "  ldp x21, x22, [sp, #16]\n" ++
  "  ldp x23, x24, [sp, #32]\n" ++
  "  ldp x25, x26, [sp, #48]\n" ++
  "  ldp x27, x28, [sp, #64]\n" ++
  "  add sp, sp, #80\n" ++
  "  ldp x29, x30, [sp], #16\n" ++
  "  ret\n" ++
  "\n" ++
  ".macro a64_enter regs, init_nzcv\n" ++
  "  stp x29, x30, [sp, #-16]!\n" ++
  "  bl a64_save_c\n" ++
  "  adrp x0, \\regs\n" ++
  "  add x0, x0, :lo12:\\regs\n" ++
  "  mov x9, #\\init_nzcv\n" ++
  "  lsl x9, x9, #28\n" ++
  "  msr nzcv, x9\n" ++
  "  ldr x9, [x0, #248]\n" ++
  "  mov sp, x9\n" ++
  "  ldp x2, x3, [x0, #16]\n" ++
  "  ldp x4, x5, [x0, #32]\n" ++
  "  ldp x6, x7, [x0, #48]\n" ++
  "  ldp x8, x9, [x0, #64]\n" ++
  "  ldp x10, x11, [x0, #80]\n" ++
  "  ldp x12, x13, [x0, #96]\n" ++
  "  ldp x14, x15, [x0, #112]\n" ++
  "  ldp x16, x17, [x0, #128]\n" ++
  "  ldp x18, x19, [x0, #144]\n" ++
  "  ldp x20, x21, [x0, #160]\n" ++
  "  ldp x22, x23, [x0, #176]\n" ++
  "  ldp x24, x25, [x0, #192]\n" ++
  "  ldp x26, x27, [x0, #208]\n" ++
  "  ldp x28, x29, [x0, #224]\n" ++
  "  ldr x30, [x0, #240]\n" ++
  "  ldp x0, x1, [x0, #0]\n" ++
  ".endm\n\n"

def formatBytes (bytes : List UInt8) : String :=
  ", ".intercalate (bytes.map fun b => toString b.toNat)

def cmdGen (seed count : Nat) (outDir : String) : IO UInt32 := do
  let mut rng : Rng := { state := UInt64.ofNat seed }
  let mut modelLines : Array String := Array.mkEmpty count
  let mut textParts : Array String := #[asmPreamble]
  let mut rodataParts : Array String := #[".section .rodata\n"]
  let mut dataParts : Array String := #[".data\n.balign 8\n.globl a64_case_count\n.globl a64_cases\n"]
  let mut caseNames : Array String := Array.mkEmpty count
  for idx in [:count] do
    let (spec, rng') := genCase idx rng
    rng := rng'
    match runModelCase spec with
    | .error err =>
      IO.eprintln s!"case {idx}: assemble error: {err}"
      return 1
    | .ok (bytes, line) =>
      modelLines := modelLines.push s!"case {idx} {line}"
      caseNames := caseNames.push s!"a64_case_{idx}"
      rodataParts := rodataParts.push s!".balign 8\na64_regs_{idx}:\n  .quad {", ".intercalate (spec.regs.toList.map fun v => toString v.toNat)}\n"
      let byteLine := if line == "stuck" || bytes.isEmpty then "" else s!"  .byte {formatBytes bytes}\n"
      textParts := textParts.push s!".balign 4\na64_case_{idx}:\n  a64_enter a64_regs_{idx}, {spec.initNzcv}\n{byteLine}  b a64_exit\n"
  dataParts := dataParts.push s!"a64_case_count: .quad {caseNames.size}\na64_cases:\n"
  for name in caseNames do
    dataParts := dataParts.push s!"  .quad {name}\n"
  IO.FS.writeFile s!"{outDir}/model.txt" ("\n".intercalate modelLines.toList ++ "\n")
  IO.FS.writeFile s!"{outDir}/cases.s" (String.join textParts.toList ++ String.join rodataParts.toList ++ String.join dataParts.toList)
  return 0

def regName (idx : Nat) : String :=
  if idx == 31 then "sp" else s!"x{idx}"

def firstByteDiff (want got : String) : Nat := Id.run do
  let wBytes := want.toUTF8
  let gBytes := got.toUTF8
  let pairs := min wBytes.size gBytes.size / 2
  for i in [:pairs] do
    if wBytes[2 * i]! != gBytes[2 * i]! || wBytes[2 * i + 1]! != gBytes[2 * i + 1]! then
      return i
  return pairs

def cmdCompare (modelPath runPath label : String) : IO UInt32 := do
  let modelLines ← IO.FS.lines modelPath
  let runLines ← IO.FS.lines runPath
  let mut runMap : Array (Option (Array String)) := Array.replicate modelLines.size none
  for line in runLines do
    let parts := (line.splitOn " ").toArray
    if parts.size >= 2 then
      if let some idx := parts[1]!.toNat? then
        if idx < runMap.size then
          runMap := runMap.set! idx (some parts)
  let mut checked := 0
  let mut stuck := 0
  let mut failures := 0
  let flagNames : Array String := #["N", "Z", "C", "V"]
  let mut runCursor := 0
  for line in modelLines do
    let parts := (line.splitOn " ").toArray
    if parts.size < 3 then
      continue
    let idx := parts[1]!.toNat?.getD 0
    if parts[2]! == "stuck" then
      stuck := stuck + 1
      continue
    checked := checked + 1
    let mut gotOpt : Option (Array String) := none
    if runCursor < runLines.size then
      let rParts := (runLines[runCursor]!.splitOn " ").toArray
      runCursor := runCursor + 1
      if rParts.size >= 2 && rParts[1]!.toNat? == some idx then
        gotOpt := some rParts
      else
        gotOpt := runMap[idx]?.join
    else
      gotOpt := runMap[idx]?.join
    let mut problems : Array String := #[]
    match gotOpt with
    | none => problems := problems.push "no run output"
    | some got =>
      if parts.size != 36 || got.size != 36 then
        problems := problems.push s!"malformed line (model {parts.size}, {label} {got.size} fields)"
      else
        for r in [:32] do
          let want := parts[2 + r]!
          let g := got[2 + r]!
          if want != "?" && want != g then
            problems := problems.push s!"{regName r}: model {want}, {label} {g}"
        let wantFlags := parts[34]!.toList.toArray
        let gotFlags := got[34]!.toList.toArray
        if wantFlags.size == 4 && gotFlags.size == 4 then
          for f in [:4] do
            if wantFlags[f]! != '?' && wantFlags[f]! != gotFlags[f]! then
              problems := problems.push s!"{flagNames[f]!}: model {wantFlags[f]!}, {label} {gotFlags[f]!}"
        else
          problems := problems.push "malformed flags"
        if parts[35]! != got[35]! then
          let off := firstByteDiff parts[35]! got[35]!
          problems := problems.push s!"scratch memory differs first at offset {off}"
    if !problems.isEmpty then
      failures := failures + 1
      if failures ≤ 10 then
        IO.println s!"case {idx} ({label}): {"; ".intercalate problems.toList}"
  IO.println s!"{label}: {checked} cases compared, {stuck} stuck in the model, {failures} differ"
  if checked == 0 || stuck * 2 > checked + stuck then
    IO.println "too many cases stuck in the model"
    return 1
  return if failures == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["gen", seedStr, countStr, outDir] =>
    match seedStr.toNat?, countStr.toNat? with
    | some seed, some count => cmdGen seed count outDir
    | _, _ =>
      IO.eprintln "ExecGen: invalid SEED or COUNT"
      return 1
  | ["compare", modelPath, runPath] => cmdCompare modelPath runPath "qemu"
  | ["compare", modelPath, runPath, label] => cmdCompare modelPath runPath label
  | _ =>
    IO.eprintln "usage: ExecGen.lean gen SEED COUNT OUT_DIR | compare MODEL RUN [LABEL]"
    return 1
