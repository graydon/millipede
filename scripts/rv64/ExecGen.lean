import Millipede.Target.RV64.Sem
import Millipede.Target.RV64.Asm
import Millipede.Target.RV32.Sem
import Millipede.Target.RV32.Asm

/-!
# Shared RISC-V 64 / RISC-V 32 execution test generator and comparator

Generates seeded RV64IM or RV32IM instruction sequences (targeted edge cases, multi-instruction
dependency chains, and randomized control-flow sequences), executes each on `Millipede.RV64` or
`Millipede.RV32`, writes `DIR/model.txt` and `DIR/cases.s` for `scripts/rv64/exec_harness.c`,
and compares the model's final registers and scratch memory against QEMU's output.

Usage:
  lean --run scripts/rv64/ExecGen.lean gen [--xlen 64|32] SEED COUNT DIR
  lean --run scripts/rv64/ExecGen.lean compare MODEL_TXT QEMU_TXT
-/

open Millipede
open Millipede.RV

def scratchBase : Nat := 0x10000000
def scratchSize : Nat := 4096
def frameBase : Nat := scratchBase + 0x800
def outAddr : Nat := 0x10002000
def codeBase : Nat := 0x20000000

/-! ## Target parameterization -/

structure RVTarget (xlen : Nat) (W : Type) where
  wordBytes : Nat
  maxShamt : Nat
  asmWord : String
  allWidths : Array W
  wordWidth : W
  wBytes : W → Nat
  assemble : List (RV.Instr W) → Except String Backend.AsmOut
  encodeBytes : RV.MachInstr W → Option (List UInt8)
  step : RV.MachEnv → RV.MachState xlen → Option (RV.MachState xlen)

def rv64Target : RVTarget 64 Flat.Width := {
  wordBytes := 8
  maxShamt := 63
  asmWord := ".quad"
  allWidths := #[.w1, .w2, .w4, .w8]
  wordWidth := .w8
  wBytes := Flat.Width.bytes
  assemble := RV64.assemble
  encodeBytes := RV64.encodeBytes
  step := RV64.step
}

def rv32Target : RVTarget 32 RV32.MemWidth := {
  wordBytes := 4
  maxShamt := 31
  asmWord := ".word"
  allWidths := #[.w1, .w2, .w4]
  wordWidth := .w4
  wBytes := RV32.MemWidth.bytes
  assemble := RV32.assemble
  encodeBytes := RV32.encodeBytes
  step := RV32.step
}

/-! ## Deterministic PRNG -/

structure Rng where
  state : UInt64

def Rng.next (rng : Rng) : UInt64 × Rng :=
  let s := rng.state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  (z, { state := s })

def Rng.nat (rng : Rng) (bound : Nat) : Nat × Rng :=
  let (v, rng') := rng.next
  if bound == 0 then (0, rng') else (v.toNat % bound, rng')

def Rng.range (rng : Rng) (lo hi : Nat) : Nat × Rng :=
  if hi ≤ lo then (lo, rng)
  else
    let (n, rng') := rng.nat (hi - lo + 1)
    (lo + n, rng')

def Rng.intRange (rng : Rng) (lo hi : Int) : Int × Rng :=
  if hi ≤ lo then (lo, rng)
  else
    let span := (hi - lo + 1).toNat
    let (n, rng') := rng.nat span
    (lo + (n : Int), rng')

def Rng.pick {α : Type} [Inhabited α] (rng : Rng) (xs : Array α) : α × Rng :=
  let (i, rng') := rng.nat xs.size
  (xs[i]!, rng')

def interestingValues (xlen : Nat) : Array (BitVec xlen) :=
  let base : Array Nat := #[
    0, 1, 2, 3, 7, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 255,
    2047, 2048, 0x7fff, 0x8000, 0xffff, 0x10000,
    0x7fffffff, 0x80000000, 0x80000001, 0xffffffff, 0xfffffffe, 0xfffffff9
  ]
  let extras : Array (BitVec xlen) := #[
    BitVec.intMax xlen,
    BitVec.intMin xlen,
    BitVec.intMin xlen + 1,
    BitVec.allOnes xlen,
    BitVec.ofInt xlen (-2),
    BitVec.ofInt xlen (-7),
    BitVec.ofNat xlen 0xaaaaaaaaaaaaaaaa,
    BitVec.ofNat xlen 0x5555555555555555,
    BitVec.ofNat xlen 0x100000000,
    BitVec.ofNat xlen 0xffffffff80000000
  ]
  base.map (BitVec.ofNat xlen) ++ extras

def Rng.word (xlen : Nat) (rng : Rng) : BitVec xlen × Rng :=
  let (p, rng1) := rng.nat 100
  if p < 45 then rng1.pick (interestingValues xlen)
  else
    let (v, rng2) := rng1.next
    (BitVec.ofNat xlen v.toNat, rng2)

def Rng.imm12 (rng : Rng) : Int × Rng :=
  let edges : Array Int := #[-2048, -2047, -256, -2, -1, 0, 1, 2, 255, 2046, 2047]
  let (p, rng1) := rng.nat 100
  if p < 35 then rng1.pick edges
  else rng1.intRange (-2048) 2047

def Rng.imm20 (rng : Rng) : Int × Rng :=
  let edges : Array Int := #[-524288, -524287, -2, -1, 0, 1, 2, 0x40000, 524286, 524287]
  let (p, rng1) := rng.nat 100
  if p < 35 then rng1.pick edges
  else rng1.intRange (-524288) 524287

def Rng.shamt (maxShamt : Nat) (rng : Rng) : Nat × Rng :=
  let edges : Array Nat :=
    if maxShamt ≥ 63 then #[0, 1, 2, 7, 15, 16, 31, 32, 33, 62, 63]
    else #[0, 1, 2, 7, 15, 16, 30, 31]
  let (p, rng1) := rng.nat 100
  if p < 45 then rng1.pick edges
  else rng1.nat (maxShamt + 1)

/-! ## Case definitions and assembly -/

def allRegOps : Array RegOp := #[
  .add, .sub, .and, .or, .xor, .sll, .srl, .sra,
  .slt, .sltu, .mul, .mulhu, .divu, .remu, .div, .rem
]

def allImmOps : Array ImmOp := #[.addi, .xori, .sltiu]
def allConds : Array Cond := #[.eq, .ne, .ltu, .geu]

def gpRegs : Array Reg := ((List.range 31).map fun i => Reg.ofNum (i + 1)).toArray

inductive CaseBody (W : Type) where
  | asm (instrs : List (RV.Instr W)) (setRaToEnd : Bool := false) (oddRa : Bool := false)
  | mach (instrs : List (RV.MachInstr W))

structure CaseSpec (xlen : Nat) (W : Type) where
  anchor : Reg
  initRegs : Array (Option (BitVec xlen))
  body : CaseBody W

def pickAnchorAndMemBase (idx : Nat) (reserveRa : Bool) : Reg × Reg :=
  let anchor0 := Reg.ofNum (1 + idx % 31)
  let anchor := if reserveRa && anchor0 == .ra then .t3 else anchor0
  let mem0 := Reg.ofNum (1 + (idx + 7) % 31)
  let mem1 := if reserveRa && mem0 == .ra then .t4 else mem0
  let mem2 := if mem1 == anchor then Reg.ofNum (1 + (anchor.num + 7) % 31) else mem1
  let memFinal :=
    if reserveRa && mem2 == .ra then
      if anchor == .t5 then .t6 else .t5
    else mem2
  (anchor, memFinal)

def regDests (anchor memBase : Reg) (includeZero : Bool) : Array Reg :=
  let base := gpRegs.filter fun r => r != anchor && r != memBase
  if includeZero then base.push .zero else base

def pickSrc (rng : Rng) (recent : Array Reg) : Reg × Rng :=
  let (p, rng1) := rng.nat 20
  if p == 0 then (.zero, rng1)
  else if p < 10 && !recent.isEmpty then rng1.pick recent
  else rng1.pick gpRegs

def initRegArray (xlen : Nat) (rng : Rng) (anchor memBase : Reg) :
    Array (Option (BitVec xlen)) × Rng := Id.run do
  let mut regs : Array (Option (BitVec xlen)) := Array.replicate 32 (some 0)
  let mut r := rng
  for i in [1:32] do
    let reg := Reg.ofNum i
    if reg == anchor then
      regs := regs.set! i (some (BitVec.ofNat xlen outAddr))
    else if reg == memBase then
      regs := regs.set! i (some (BitVec.ofNat xlen frameBase))
    else
      let (w, r') := r.word xlen
      r := r'
      regs := regs.set! i (some w)
  return (regs, r)

def makeBaseSpec (xlen : Nat) (rng : Rng) (idx : Nat) (reserveRa : Bool := false) :
    Reg × Reg × Array (Option (BitVec xlen)) × Rng :=
  let (anchor, memBase) := pickAnchorAndMemBase idx reserveRa
  let (regs, rng1) := initRegArray xlen rng anchor memBase
  (anchor, memBase, regs, rng1)

def pickDistinctRegs (rng : Rng) (anchor memBase : Reg) : Reg × Reg × Reg × Rng :=
  let dsts := regDests anchor memBase false
  let (d, r1) := rng.pick dsts
  let (l, r2) := r1.pick (dsts.filter (· != d))
  let (r, r3) := r2.pick (dsts.filter fun x => x != d && x != l)
  (d, l, r, r3)

def genLoadOffset {xlen : Nat} {W : Type} (cfg : RVTarget xlen W) (rng : Rng) (w : W) :
    Int × Rng :=
  let maxOff : Int := 2048 - (cfg.wBytes w : Int)
  let edges : Array Int := #[-2048, -2047, -7, -1, 0, 1, 3, 5, 8, maxOff - 1, maxOff]
  let (p, r1) := rng.nat 100
  if p < 40 then r1.pick edges
  else r1.intRange (-2048) maxOff

def pushRecent (recent : Array Reg) (reg : Reg) : Array Reg :=
  if reg == .zero then recent
  else
    let next := recent.push reg
    if next.size > 6 then next.extract (next.size - 6) next.size else next

def genBodyInstr {xlen : Nat} {W : Type} [Inhabited W] (cfg : RVTarget xlen W) (rng : Rng)
    (dsts : Array Reg) (recent : Array Reg) (memBase : Reg) : RV.Instr W × Array Reg × Rng :=
  let (kind, r1) := rng.nat 10
  if kind < 4 then
    let (op, r2) := r1.pick allRegOps
    let (d, r3) := r2.pick dsts
    let (l, r4) := pickSrc r3 recent
    let (s, r5) := pickSrc r4 recent
    (.reg op d l s, pushRecent recent d, r5)
  else if kind == 4 then
    let (op, r2) := r1.pick allImmOps
    let (d, r3) := r2.pick dsts
    let (s, r4) := pickSrc r3 recent
    let (imm, r5) := r4.imm12
    (.imm op d s imm, pushRecent recent d, r5)
  else if kind == 5 then
    let (d, r2) := r1.pick dsts
    let (s, r3) := pickSrc r2 recent
    let (sh, r4) := r3.shamt cfg.maxShamt
    (.slli d s sh, pushRecent recent d, r4)
  else if kind == 6 then
    let (d, r2) := r1.pick dsts
    let (imm, r3) := r2.imm20
    (.lui d imm, pushRecent recent d, r3)
  else if kind < 9 then
    let (w, r2) := r1.pick cfg.allWidths
    let (d, r3) := r2.pick dsts
    let (off, r4) := genLoadOffset cfg r3 w
    (.load w d memBase off, pushRecent recent d, r4)
  else
    let (w, r2) := r1.pick cfg.allWidths
    let (s, r3) := pickSrc r2 recent
    let (off, r4) := genLoadOffset cfg r3 w
    (.store w s memBase off, recent, r4)

def regOpEdgePairs (xlen : Nat) (op : RegOp) : Array (BitVec xlen × BitVec xlen) :=
  let iMin := BitVec.intMin xlen
  let iMax := BitVec.intMax xlen
  let ones := BitVec.allOnes xlen
  let neg2 := BitVec.ofInt xlen (-2)
  let neg3 := BitVec.ofInt xlen (-3)
  let neg7 := BitVec.ofInt xlen (-7)
  let patA := BitVec.ofNat xlen 0xaaaaaaaaaaaaaaaa
  let pat5 := BitVec.ofNat xlen 0x5555555555555555
  let sampleA := BitVec.ofNat xlen 0x123456789abcdef0
  let sampleB := BitVec.ofNat xlen 0xfedcba9876543210
  match op with
  | .add => #[(iMax, 1), (ones, 1), (iMin, iMin), (iMax, iMin)]
  | .sub => #[(0, 1), (iMin, 1), (iMax, ones), (sampleA, sampleA)]
  | .and | .or | .xor => #[(patA, pat5), (ones, 0), (iMin + 1, ones), (iMax, iMin)]
  | .sll =>
    #[(1, 0), (1, 1), (1, BitVec.ofNat xlen 31), (1, BitVec.ofNat xlen (xlen - 1)),
      (iMin + 1, BitVec.ofNat xlen xlen), (sampleA, BitVec.ofNat xlen (xlen + 1)),
      (sampleA, ones)]
  | .srl =>
    #[(iMin, 0), (iMin, 1), (ones, BitVec.ofNat xlen 31), (ones, BitVec.ofNat xlen (xlen - 1)),
      (iMin + 1, BitVec.ofNat xlen xlen), (iMin + 1, BitVec.ofNat xlen (xlen + 1)),
      (ones, ones)]
  | .sra =>
    #[(iMin, 0), (iMin, 1), (iMin, BitVec.ofNat xlen 31), (iMin, BitVec.ofNat xlen (xlen - 1)),
      (iMin + 1, BitVec.ofNat xlen xlen), (iMin + 1, BitVec.ofNat xlen (xlen + 1)),
      (iMax, BitVec.ofNat xlen 15), (ones, ones)]
  | .slt => #[(ones, 1), (1, ones), (iMin, iMax), (iMax, iMin), (iMin, 0), (5, 5)]
  | .sltu => #[(ones, 1), (1, ones), (0, 1), (iMin, iMax), (5, 5)]
  | .mul => #[(ones, ones), (iMin, 2), (iMax, iMax), (sampleA, sampleB), (0, ones)]
  | .mulhu => #[(ones, ones), (iMin, iMin), (iMin, 2), (iMax, iMax), (sampleA, sampleB)]
  | .divu => #[(sampleA, 0), (0, 0), (ones, 2), (iMin, ones), (ones, iMin), (ones, ones)]
  | .remu => #[(sampleA, 0), (0, 0), (ones, iMin), (iMin, ones), (100, 7), (ones, ones)]
  | .div =>
    #[(iMin, ones), (sampleA, 0), (0, 0), (neg7, 3), (7, neg3), (neg7, neg3),
      (iMin, 2), (iMin, neg2), (iMin, 1), (iMax, ones)]
  | .rem =>
    #[(iMin, ones), (sampleA, 0), (0, 0), (neg7, 3), (7, neg3), (neg7, neg3),
      (iMin, 2), (iMin, neg2), (iMin, 1), (iMax, ones)]

/-- Edge-case specs covering every RV instruction family, narrow/wide memory overlaps,
branch edges, `jalRel`/`ret`, undefined registers, and multi-instruction dependency chains. -/
def genEdgeCase {xlen : Nat} {W : Type} [Inhabited W] (cfg : RVTarget xlen W) (rng : Rng)
    (idx : Nat) : CaseSpec xlen W × Rng := Id.run do
  let (anchor, memBase, initRegs0, r0) := makeBaseSpec xlen rng idx false
  let (d, a, b, r1) := pickDistinctRegs r0 anchor memBase
  let mut regs := initRegs0
  let setV := fun (arr : Array (Option (BitVec xlen))) (reg : Reg) (v : BitVec xlen) =>
    arr.set! reg.num (some v)
  let mut r := r1
  let iMin := BitVec.intMin xlen
  let iMax := BitVec.intMax xlen
  let ones := BitVec.allOnes xlen
  if idx < 16 then
    let op := allRegOps[idx]!
    let pairs := regOpEdgePairs xlen op
    let dsts := regDests anchor memBase false
    let mut instrs : List (RV.Instr W) := []
    for k in [:pairs.size] do
      let (lhsVal, rhsVal) := pairs[k]!
      let lhsReg := dsts[(3 * k) % dsts.size]!
      let rhsReg := dsts[(3 * k + 1) % dsts.size]!
      let dstReg := dsts[(3 * k + 2) % dsts.size]!
      regs := setV (setV regs lhsReg lhsVal) rhsReg rhsVal
      instrs := instrs ++ [.reg op dstReg lhsReg rhsReg]
    instrs := instrs ++ [.reg op .zero a b, .reg op a a b, .reg op b b b]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 21 then
    let sub := idx - 16
    if sub < 3 then
      let op := allImmOps[sub]!
      regs := setV (setV regs a iMin) b ones
      let instrs : List (RV.Instr W) := [
        .imm op d a (-2048), .imm op a b (-1), .imm op b a 0, .imm op d b 1, .imm op a d 2047
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
    else if sub == 3 then
      regs := setV regs a (iMin + 1)
      let mid := cfg.maxShamt / 2
      let instrs : List (RV.Instr W) := [
        .slli d a 0, .slli d d 1, .slli b a mid, .slli a a (cfg.maxShamt - 1),
        .slli d a cfg.maxShamt
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
    else
      let instrs : List (RV.Instr W) := [
        .lui d (-524288), .lui a (-1), .lui b 0, .lui d 1, .lui a 524287
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 29 then
    -- Loads & stores across every width, including wide-store -> narrow-load and partial overwrites
    let sub := idx - 21
    let w := cfg.allWidths[sub % cfg.allWidths.size]!
    let wNarrow := cfg.allWidths[0]!
    regs := setV (setV regs a (BitVec.ofNat xlen 0x1122334455667788))
      b (BitVec.ofNat xlen 0xfedcba9876543210)
    let maxOff : Int := 2048 - (cfg.wBytes w : Int)
    let instrs : List (RV.Instr W) := [
      .store w a memBase (-2048),
      .load w d memBase (-2048),
      .store w b memBase maxOff,
      .load w a memBase maxOff,
      -- Wide store followed by narrow loads (verifying little-endian byte order & zero-extension)
      .store cfg.wordWidth b memBase (-16),
      .load w d memBase (-16),
      .load wNarrow a memBase (-15),
      -- Narrow store overlapping inside a word followed by word load
      .store wNarrow b memBase (-14),
      .load cfg.wordWidth d memBase (-16),
      -- Unaligned access & x0 load/store
      .store cfg.wordWidth b memBase (-5),
      .load w d memBase (-3),
      .store w .zero memBase 13,
      .load w .zero memBase 13
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 37 then
    let sub := idx - 29
    let cond := allConds[sub % 4]!
    let taken : Bool := decide (sub < 4)
    let (lhsVal, rhsVal) : BitVec xlen × BitVec xlen := match cond, taken with
      | .eq, true => (iMin + 1, iMin + 1)
      | .eq, false => (iMin + 1, iMin + 2)
      | .ne, true => (1, ones)
      | .ne, false => (42, 42)
      | .ltu, true => (1, ones)
      | .ltu, false => (ones, 1)
      | .geu, true => (ones, 1)
      | .geu, false => (1, ones)
    regs := setV (setV regs a lhsVal) b rhsVal
    let instrs : List (RV.Instr W) := [
      .j 10,
      .label 11,
      .imm .addi d a 123,
      .j 12,
      .label 10,
      .branch cond a b 11,
      .imm .xori d b (-1),
      .label 12,
      .branch cond a a 13,
      .imm .addi d d 7,
      .label 13
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 41 then
    if idx < 39 then
      let machs : List (RV.MachInstr W) := [
        .jalRel d 12,
        .plain (.imm .addi a a 111),
        .jalRel b 12,
        .jalRel a (-8),
        .plain (.imm .addi a a 222),
        .jalRel .zero 8,
        .plain (.imm .addi d d 999)
      ]
      return ({ anchor, initRegs := regs, body := .mach machs }, r)
    else
      let (anchorSafe, memSafe, regsSafe, r') := makeBaseSpec xlen r idx true
      r := r'
      let dsts := regDests anchorSafe memSafe false
      let (d', r2) := r.pick dsts
      r := r2
      let instrs : List (RV.Instr W) := [
        .imm .addi d' .zero 77,
        .ret
      ]
      return ({ anchor := anchorSafe, initRegs := regsSafe,
                body := .asm instrs true (idx == 40) }, r)
  else if idx < 44 then
    let dsts := regDests anchor memBase false
    let (unusedReg, r2) := r.pick dsts
    let (writtenReg, r3) := r2.pick (dsts.filter (· != unusedReg))
    let (srcReg, r4) := r3.pick (dsts.filter fun x => x != unusedReg && x != writtenReg)
    regs := regs.set! unusedReg.num none
    regs := regs.set! writtenReg.num none
    let instrs : List (RV.Instr W) := [
      .imm .addi writtenReg srcReg 55,
      .reg .add .zero writtenReg srcReg
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r4)
  else
    -- idx in 44..53: deep multi-instruction dependency chains (ALU -> shift -> mul/div -> mem -> branch)
    let dsts := regDests anchor memBase false
    let r0reg := dsts[0]!
    let r1reg := dsts[1]!
    let r2reg := dsts[2]!
    let r3reg := dsts[3]!
    let r4reg := dsts[4]!
    let wNarrow := cfg.allWidths[idx % cfg.allWidths.size]!
    let cond := allConds[idx % allConds.size]!
    regs := setV (setV (setV regs r0reg (if idx % 2 == 0 then iMin else iMax))
      r1reg (if idx % 3 == 0 then ones else BitVec.ofInt xlen (-7)))
      r2reg (BitVec.ofNat xlen (idx * 17 + 3))
    let instrs : List (RV.Instr W) := [
      .reg .xor r3reg r0reg r1reg,
      .reg .sra r3reg r3reg r2reg,
      .reg .mul r4reg r3reg r1reg,
      .reg .mulhu r2reg r4reg r0reg,
      .reg .div r0reg r4reg r1reg,
      .reg .rem r1reg r4reg r1reg,
      .reg .add r3reg r0reg r1reg,
      .store cfg.wordWidth r3reg memBase 64,
      .store wNarrow r2reg memBase 65,
      .load cfg.wordWidth r4reg memBase 64,
      .load wNarrow r0reg memBase 66,
      .imm .sltiu r1reg r0reg 128,
      .branch cond r4reg r3reg 0,
      .reg .divu r4reg r4reg r2reg,
      .reg .remu r3reg r3reg r0reg,
      .j 1,
      .label 0,
      .reg .slt r4reg r3reg r4reg,
      .reg .sll r3reg r3reg r4reg,
      .label 1,
      .lui r0reg (if idx % 2 == 0 then -1 else 0x12345),
      .reg .sub r4reg r4reg r0reg,
      .imm .xori r3reg r4reg (-1)
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r)

/-- Seeded random case with data-dependency chains, forward/backward branches, jumps, and ret. -/
def genRandomCase {xlen : Nat} {W : Type} [Inhabited W] (cfg : RVTarget xlen W) (rng : Rng)
    (idx : Nat) : CaseSpec xlen W × Rng := Id.run do
  let (useRet, r0) := rng.nat 10
  let reserveRa := useRet == 0
  let (anchor, memBase, initRegs, r1) := makeBaseSpec xlen r0 idx reserveRa
  let dsts0 := regDests anchor memBase true
  let nonZeroDsts0 := regDests anchor memBase false
  let dsts := if reserveRa then dsts0.filter (· != .ra) else dsts0
  let nonZeroDsts := if reserveRa then nonZeroDsts0.filter (· != .ra) else nonZeroDsts0
  let (count, r2) := r1.range 6 18
  let mut r := r2
  let mut instrs : List (RV.Instr W) := []
  let mut recent : Array Reg := #[]
  let mut nextLbl : Nat := 0
  let mut i : Nat := 0
  while i < count do
    let (shape, r') := r.nat 20
    r := r'
    if shape < 2 && i + 2 ≤ count then
      let (cond, rA) := r.pick allConds
      let (l, rB) := pickSrc rA recent
      let (s, rC) := pickSrc rB recent
      let lbl := nextLbl
      nextLbl := nextLbl + 1
      let (skipN, rD) := rC.range 1 2
      r := rD
      instrs := instrs ++ [.branch cond l s lbl]
      for _ in [:skipN] do
        let (ins, rec', rE) := genBodyInstr cfg r dsts recent memBase
        recent := rec'
        r := rE
        instrs := instrs ++ [ins]
      instrs := instrs ++ [.label lbl]
      i := i + skipN + 1
    else if shape == 2 && i + 2 ≤ count then
      let lbl := nextLbl
      nextLbl := nextLbl + 1
      let (ins, rec', rA) := genBodyInstr cfg r dsts recent memBase
      recent := rec'
      r := rA
      instrs := instrs ++ [.j lbl, ins, .label lbl]
      i := i + 2
    else if shape == 3 && i + 3 ≤ count then
      let lBack := nextLbl
      let lEntry := nextLbl + 1
      let lDone := nextLbl + 2
      nextLbl := nextLbl + 3
      let (cond, rA) := r.pick allConds
      let (l, rB) := pickSrc rA recent
      let (s, rC) := pickSrc rB recent
      let (ins1, rec1, rD) := genBodyInstr cfg rC nonZeroDsts recent memBase
      let (ins2, rec2, rE) := genBodyInstr cfg rD nonZeroDsts rec1 memBase
      recent := rec2
      r := rE
      instrs := instrs ++ [
        .j lEntry, .label lBack, ins1, .j lDone,
        .label lEntry, .branch cond l s lBack, ins2, .label lDone
      ]
      i := i + 3
    else
      let (ins, rec', rA) := genBodyInstr cfg r dsts recent memBase
      recent := rec'
      r := rA
      instrs := instrs ++ [ins]
      i := i + 1
  if useRet == 0 then
    let (oddRet, rA) := r.nat 2
    r := rA
    instrs := instrs ++ [.ret]
    return ({ anchor, initRegs, body := .asm instrs true (oddRet == 1) }, r)
  else
    return ({ anchor, initRegs, body := .asm instrs false false }, r)

/-! ## Machine simulation and formatting -/

def encodeBody {xlen : Nat} {W : Type} (cfg : RVTarget xlen W) :
    CaseBody W → Except String (List UInt8)
  | .asm instrs _ _ => do
    let out ← cfg.assemble instrs
    return out.bytes
  | .mach machs =>
    machs.foldlM (init := []) fun acc m =>
      match cfg.encodeBytes m with
      | some bs => .ok (acc ++ bs)
      | none => .error "encodeBytes failed"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def pushHexByte (s : String) (b : UInt8) : String :=
  let n := b.toNat
  (s.push (hexDigit (n / 16))).push (hexDigit (n % 16))

def hexWord (xlen : Nat) (v : Nat) : String := Id.run do
  let digits := xlen / 4
  let mut s := ""
  for k in [:digits] do
    let shift := (digits - 1 - k) * 4
    s := s.push (hexDigit ((v >>> shift) % 16))
  return s

def runSteps {xlen : Nat} {W : Type} (cfg : RVTarget xlen W) (env : RV.MachEnv) (endPc : Nat) :
    Nat → RV.MachState xlen → Option (RV.MachState xlen)
  | 0, _ => none
  | fuel + 1, state =>
    match cfg.step env state with
    | some next => runSteps cfg env endPc fuel next
    | none => if state.pc.toNat == endPc then some state else none

def runCase {xlen : Nat} {W : Type} (cfg : RVTarget xlen W) (spec : CaseSpec xlen W) :
    Array (Option (BitVec xlen)) × List UInt8 × Option (RV.MachState xlen) :=
  match encodeBody cfg spec.body with
  | .error _ => (spec.initRegs, [], none)
  | .ok code =>
    let initRegs := match spec.body with
      | .asm _ true oddRa =>
        let target := codeBase + code.length + (if oddRa then 1 else 0)
        spec.initRegs.set! (RV.Reg.ra).num (some (BitVec.ofNat xlen target))
      | _ => spec.initRegs
    let codeArr := code.toArray
    let mem : Memory :=
      { bytes := fun addr =>
          if codeBase ≤ addr && addr < codeBase + codeArr.size then
            codeArr.getD (addr - codeBase) 0
          else if scratchBase ≤ addr && addr < scratchBase + scratchSize then
            UInt8.ofNat (((addr - scratchBase) * 37 + 11) % 256)
          else 0,
        regions := [{ base := codeBase, size := codeArr.size, writable := false },
                    { base := scratchBase, size := scratchSize, writable := true }] }
    let env : RV.MachEnv :=
      { code := [{ base := codeBase, size := codeArr.size, writable := false }],
        cEntries := [],
        syscalls := SyscallSpec.linux,
        oracle := fun _ _ => { result := 0, bytesOut := [] } }
    let start : RV.MachState xlen :=
      { regs := fun reg => initRegs.getD reg.num none,
        pc := BitVec.ofNat xlen codeBase,
        mem, world := [] }
    let fuel := codeArr.size + 16
    (initRegs, code, runSteps cfg env (codeBase + codeArr.size) fuel start)

def formatModelLine {xlen : Nat} (idx : Nat) (res : Option (RV.MachState xlen)) : String :=
  match res with
  | none => s!"case {idx} stuck"
  | some state => Id.run do
    let mut s := s!"case {idx}"
    for i in [1:32] do
      let reg := Reg.ofNum i
      s := s ++ " " ++ match state.regs reg with
        | some v => hexWord xlen v.toNat
        | none => "?"
    s := s ++ " "
    for j in [:scratchSize] do
      s := pushHexByte s (state.mem.bytes (scratchBase + j))
    return s

def formatAsmCase {xlen : Nat} {W : Type} (cfg : RVTarget xlen W) (idx : Nat) (anchor : Reg)
    (initRegs : Array (Option (BitVec xlen))) (code : List UInt8) (runnable : Bool) :
    String := Id.run do
  let w := cfg.asmWord
  let mut out := s!".balign {cfg.wordBytes}\nrv_case_{idx}:\n"
  out := out ++ s!"  {w} {anchor.num}\n"
  out := out ++ s!"  {w} {if runnable then 1 else 0}\n"
  out := out ++ s!"  {w} {code.length}\n"
  let regStrs := (List.range 31).map fun i =>
    match initRegs.getD (i + 1) none with
    | some v => toString v.toNat
    | none => "0"
  out := out ++ s!"  {w} " ++ ", ".intercalate regStrs ++ "\n"
  if !code.isEmpty then
    let byteStrs := code.map fun b => toString b.toNat
    out := out ++ "  .byte " ++ ", ".intercalate byteStrs ++ "\n"
  return out

def cmdGenWith {xlen : Nat} {W : Type} [Inhabited W] (cfg : RVTarget xlen W)
    (seed count : Nat) (outDir : String) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let hModel ← IO.FS.Handle.mk (System.FilePath.mk outDir / "model.txt") .write
  let hAsm ← IO.FS.Handle.mk (System.FilePath.mk outDir / "cases.s") .write
  hAsm.putStrLn "  .section .rodata"
  let mut rng : Rng := { state := UInt64.ofNat (seed + 1) }
  let edgeCount := Nat.min count 54
  for idx in [:count] do
    let (spec, rng') := if idx < edgeCount then genEdgeCase cfg rng idx else genRandomCase cfg rng idx
    rng := rng'
    let (initRegs, code, res) := runCase cfg spec
    hModel.putStrLn (formatModelLine idx res)
    hAsm.putStr (formatAsmCase cfg idx spec.anchor initRegs code res.isSome)
  hAsm.putStrLn s!".balign {cfg.wordBytes}"
  hAsm.putStrLn ".globl rv_case_count"
  hAsm.putStrLn "rv_case_count:"
  hAsm.putStrLn s!"  {cfg.asmWord} {count}"
  hAsm.putStrLn ".globl rv_cases"
  hAsm.putStrLn "rv_cases:"
  for idx in [:count] do
    hAsm.putStrLn s!"  {cfg.asmWord} rv_case_{idx}"
  return 0

/-! ## Comparison -/

def regAbiNames : Array String := #[
  "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2",
  "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5",
  "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7",
  "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6"
]

def findFirstDiffByte (a b : String) : Option Nat := Id.run do
  let bytesA := a.toUTF8
  let bytesB := b.toUTF8
  let n := Nat.min bytesA.size bytesB.size
  for i in [:n] do
    if bytesA[i]! != bytesB[i]! then
      return some (i / 2)
  if bytesA.size != bytesB.size then
    return some (n / 2)
  return none

def cmdCompare (modelPath qemuPath label : String) : IO UInt32 := do
  let modelLines := (← IO.FS.readFile modelPath).splitOn "\n" |>.filter (· != "")
  let qemuLines := (← IO.FS.readFile qemuPath).splitOn "\n" |>.filter (· != "")
  let mut qemuMap : Array (Array String) := Array.replicate modelLines.length #[]
  for line in qemuLines do
    let parts := (line.splitOn " ").toArray
    if parts.size >= 2 then
      if let some idx := parts[1]!.toNat? then
        if idx < qemuMap.size then
          qemuMap := qemuMap.set! idx parts
  let mut checked : Nat := 0
  let mut stuck : Nat := 0
  let mut failures : Nat := 0
  for line in modelLines do
    let parts := (line.splitOn " ").toArray
    let idx := parts[1]!.toNat!
    if parts[2]! == "stuck" then
      stuck := stuck + 1
      continue
    checked := checked + 1
    let got := qemuMap.getD idx #[]
    let mut problems : List String := []
    if got.size < 34 || got[2]! == "stuck" then
      problems := problems ++ [s!"missing or stuck in {label} output"]
    else
      for r in [1:32] do
        let want := parts[1 + r]!
        let actual := got[1 + r]!
        if want != "?" && want != actual then
          problems := problems ++ [s!"x{r} ({regAbiNames[r]!}): model {want}, {label} {actual}"]
      let wantMem := parts[33]!
      let gotMem := got[33]!
      if wantMem != gotMem then
        let offStr := match findFirstDiffByte wantMem gotMem with
          | some off => s!"offset {off}"
          | none => "unknown offset"
        problems := problems ++ [s!"scratch memory differs first at {offStr}"]
    if !problems.isEmpty then
      failures := failures + 1
      if failures ≤ 10 then
        IO.println s!"case {idx} ({label}): {"; ".intercalate problems}"
  IO.println s!"{label}: {checked} cases compared, {stuck} stuck in the model, {failures} differ"
  if stuck > 0 then
    IO.println "unexpected stuck cases in the model"
    return 1
  return if failures > 0 then 1 else 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["gen", "--xlen", "32", seedStr, countStr, outDir] =>
    match seedStr.toNat?, countStr.toNat? with
    | some seed, some count => cmdGenWith rv32Target seed count outDir
    | _, _ => do IO.eprintln "invalid seed or count"; return 2
  | ["gen", "--xlen", "64", seedStr, countStr, outDir]
  | ["gen", seedStr, countStr, outDir] =>
    match seedStr.toNat?, countStr.toNat? with
    | some seed, some count => cmdGenWith rv64Target seed count outDir
    | _, _ => do IO.eprintln "invalid seed or count"; return 2
  | ["compare", modelPath, qemuPath] => cmdCompare modelPath qemuPath "qemu"
  | ["compare", modelPath, qemuPath, label] => cmdCompare modelPath qemuPath label
  | _ => do
    IO.eprintln "usage: ExecGen.lean gen [--xlen 64|32] SEED COUNT DIR | compare MODEL_TXT QEMU_TXT [LABEL]"
    return 2
