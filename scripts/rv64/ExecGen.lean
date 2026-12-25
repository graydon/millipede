import Millipede.Target.RV64.Sem
import Millipede.Target.RV64.Asm

/-!
# RISC-V 64 execution test generator and comparator

Generates seeded straight-line RV64IM instruction sequences, executes each on `Millipede.RV64`,
writes `DIR/model.txt` and `DIR/cases.s` for `scripts/rv64/exec_harness.c`, and compares the
model's final registers and scratch memory against QEMU's output.

Usage:
  lean --run scripts/rv64/ExecGen.lean gen SEED COUNT DIR
  lean --run scripts/rv64/ExecGen.lean compare MODEL_TXT QEMU_TXT
-/

open Millipede Millipede.RV64

def scratchBase : Nat := 0x10000000
def scratchSize : Nat := 4096
def frameBase : Nat := scratchBase + 0x800
def outAddr : Nat := 0x10002000
def codeBase : Nat := 0x20000000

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

def interestingValues : Array UInt64 := #[
  0, 1, 2, 3, 7, 31, 32, 63, 64, 65, 127, 128, 255,
  2047, 2048, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
  0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff,
  0xfffffffffffffffe, 0xffffffff80000000, 0xaaaaaaaaaaaaaaaa, 0x5555555555555555
]

def Rng.word64 (rng : Rng) : UInt64 × Rng :=
  let (p, rng1) := rng.nat 100
  if p < 45 then rng1.pick interestingValues
  else rng1.next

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

def Rng.shamt (rng : Rng) : Nat × Rng :=
  let edges : Array Nat := #[0, 1, 2, 7, 11, 15, 31, 32, 33, 62, 63]
  let (p, rng1) := rng.nat 100
  if p < 40 then rng1.pick edges
  else rng1.nat 64

/-! ## Case definitions and assembly -/

def allRegOps : Array RegOp := #[
  .add, .sub, .and, .or, .xor, .sll, .srl, .sra,
  .slt, .sltu, .mul, .mulhu, .divu, .remu, .div, .rem
]

def allImmOps : Array ImmOp := #[.addi, .xori, .sltiu]
def allWidths : Array Flat.Width := #[.w1, .w2, .w4, .w8]
def allConds : Array Cond := #[.eq, .ne, .ltu, .geu]

def gpRegs : Array Reg := ((List.range 31).map fun i => Reg.ofNum (i + 1)).toArray

inductive CaseBody where
  | asm (instrs : List Instr) (setRaToEnd : Bool := false) (oddRa : Bool := false)
  | mach (instrs : List MachInstr)

structure CaseSpec where
  anchor : Reg
  initRegs : Array (Option (BitVec 64))
  body : CaseBody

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

def pickSrc (rng : Rng) : Reg × Rng :=
  let (p, rng1) := rng.nat 20
  if p == 0 then (.zero, rng1) else rng1.pick gpRegs

def initRegArray (rng : Rng) (anchor memBase : Reg) : Array (Option (BitVec 64)) × Rng := Id.run do
  let mut regs : Array (Option (BitVec 64)) := Array.replicate 32 (some 0)
  let mut r := rng
  for i in [1:32] do
    let reg := Reg.ofNum i
    if reg == anchor then
      regs := regs.set! i (some (BitVec.ofNat 64 outAddr))
    else if reg == memBase then
      regs := regs.set! i (some (BitVec.ofNat 64 frameBase))
    else
      let (w, r') := r.word64
      r := r'
      regs := regs.set! i (some (BitVec.ofNat 64 w.toNat))
  return (regs, r)

def makeBaseSpec (rng : Rng) (idx : Nat) (reserveRa : Bool := false) :
    Reg × Reg × Array (Option (BitVec 64)) × Rng :=
  let (anchor, memBase) := pickAnchorAndMemBase idx reserveRa
  let (regs, rng1) := initRegArray rng anchor memBase
  (anchor, memBase, regs, rng1)

def pickDistinctRegs (rng : Rng) (anchor memBase : Reg) : Reg × Reg × Reg × Rng :=
  let dsts := regDests anchor memBase false
  let (d, r1) := rng.pick dsts
  let (l, r2) := r1.pick (dsts.filter (· != d))
  let (r, r3) := r2.pick (dsts.filter fun x => x != d && x != l)
  (d, l, r, r3)

def genLoadOffset (rng : Rng) (w : Flat.Width) : Int × Rng :=
  let maxOff : Int := 2048 - (w.bytes : Int)
  let edges : Array Int := #[-2048, -2047, -7, -1, 0, 1, 3, 5, 8, maxOff - 1, maxOff]
  let (p, r1) := rng.nat 100
  if p < 40 then r1.pick edges
  else r1.intRange (-2048) maxOff

def genBodyInstr (rng : Rng) (dsts srcPool : Array Reg) (memBase : Reg) : Instr × Rng :=
  let (kind, r1) := rng.nat 10
  if kind < 4 then
    let (op, r2) := r1.pick allRegOps
    let (d, r3) := r2.pick dsts
    let (l, r4) := pickSrc r3
    let (s, r5) := pickSrc r4
    (.reg op d l s, r5)
  else if kind == 4 then
    let (op, r2) := r1.pick allImmOps
    let (d, r3) := r2.pick dsts
    let (s, r4) := r3.pick srcPool
    let (imm, r5) := r4.imm12
    (.imm op d s imm, r5)
  else if kind == 5 then
    let (d, r2) := r1.pick dsts
    let (s, r3) := r2.pick srcPool
    let (sh, r4) := r3.shamt
    (.slli d s sh, r4)
  else if kind == 6 then
    let (d, r2) := r1.pick dsts
    let (imm, r3) := r2.imm20
    (.lui d imm, r3)
  else if kind < 9 then
    let (w, r2) := r1.pick allWidths
    let (d, r3) := r2.pick dsts
    let (off, r4) := genLoadOffset r3 w
    (.load w d memBase off, r4)
  else
    let (w, r2) := r1.pick allWidths
    let (s, r3) := pickSrc r2
    let (off, r4) := genLoadOffset r3 w
    (.store w s memBase off, r4)

def regOpEdgePairs : RegOp → Array (UInt64 × UInt64)
  | .add => #[(0x7fffffffffffffff, 1), (0xffffffffffffffff, 1), (0x8000000000000000, 0x8000000000000000)]
  | .sub => #[(0, 1), (0x8000000000000000, 1), (0x123456789abcdef0, 0x123456789abcdef0)]
  | .and | .or | .xor => #[(0xaaaaaaaaaaaaaaaa, 0x5555555555555555), (0xffffffffffffffff, 0), (0x8000000000000001, 0xffffffffffffffff)]
  | .sll => #[(1, 0), (1, 63), (0x8000000000000001, 64), (0x123456789abcdef0, 0xffffffffffffffff)]
  | .srl => #[(0x8000000000000000, 1), (0xffffffffffffffff, 63), (0x8000000000000001, 65), (0xffffffffffffffff, 0)]
  | .sra => #[(0x8000000000000000, 1), (0x8000000000000000, 63), (0x8000000000000001, 65), (0x7fffffffffffffff, 31), (0xffffffffffffffff, 0)]
  | .slt => #[(0xffffffffffffffff, 1), (1, 0xffffffffffffffff), (0x8000000000000000, 0x7fffffffffffffff), (5, 5)]
  | .sltu => #[(0xffffffffffffffff, 1), (1, 0xffffffffffffffff), (0, 1), (5, 5)]
  | .mul => #[(0xffffffffffffffff, 0xffffffffffffffff), (0x8000000000000000, 2), (0x123456789abcdef0, 0xfedcba9876543210)]
  | .mulhu => #[(0xffffffffffffffff, 0xffffffffffffffff), (0x8000000000000000, 0x8000000000000000), (0x8000000000000000, 2)]
  | .divu => #[(0x123456789abcdef0, 0), (0xffffffffffffffff, 2), (0x8000000000000000, 0xffffffffffffffff)]
  | .remu => #[(0x123456789abcdef0, 0), (0xffffffffffffffff, 0x8000000000000000), (100, 7)]
  | .div => #[(0x8000000000000000, 0xffffffffffffffff), (0x123456789abcdef0, 0), (0xfffffffffffffff9, 3), (7, 0xfffffffffffffffd), (0xfffffffffffffff9, 0xfffffffffffffffd)]
  | .rem => #[(0x8000000000000000, 0xffffffffffffffff), (0x123456789abcdef0, 0), (0xfffffffffffffff9, 3), (7, 0xfffffffffffffffd), (0xfffffffffffffff9, 0xfffffffffffffffd)]

/-- Edge-case specs covering every RV64 instruction family and corner case. -/
def genEdgeCase (rng : Rng) (idx : Nat) : CaseSpec × Rng := Id.run do
  let (anchor, memBase, initRegs0, r0) := makeBaseSpec rng idx false
  let (d, a, b, r1) := pickDistinctRegs r0 anchor memBase
  let mut regs := initRegs0
  let setV := fun (arr : Array (Option (BitVec 64))) (reg : Reg) (v : UInt64) =>
    arr.set! reg.num (some (BitVec.ofNat 64 v.toNat))
  let mut r := r1
  if idx < 16 then
    let op := allRegOps[idx]!
    let pairs := regOpEdgePairs op
    let dsts := regDests anchor memBase false
    let mut instrs : List Instr := []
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
      regs := setV (setV regs a 0x8000000000000000) b 0xffffffffffffffff
      let instrs : List Instr := [
        .imm op d a (-2048), .imm op a b (-1), .imm op b a 0, .imm op d b 2047
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
    else if sub == 3 then
      regs := setV regs a 0x8000000000000001
      let instrs : List Instr := [
        .slli d a 0, .slli d d 1, .slli b a 31, .slli a a 32, .slli d a 63
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
    else
      let instrs : List Instr := [
        .lui d (-524288), .lui a (-1), .lui b 0, .lui d 1, .lui a 524287
      ]
      return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 29 then
    let sub := idx - 21
    let w := allWidths[sub % 4]!
    regs := setV (setV regs a 0x1122334455667788) b 0xfedcba9876543210
    let maxOff : Int := 2048 - (w.bytes : Int)
    let instrs : List Instr := [
      .store w a memBase (-2048),
      .load w d memBase (-2048),
      .store w b memBase maxOff,
      .load w a memBase maxOff,
      .store .w8 b memBase (-5),
      .load w d memBase (-3),
      .store w .zero memBase 13,
      .load w .zero memBase 13
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r)
  else if idx < 37 then
    let sub := idx - 29
    let cond := allConds[sub % 4]!
    let taken : Bool := decide (sub < 4)
    let (lhsVal, rhsVal) : UInt64 × UInt64 := match cond, taken with
      | .eq, true => (0x8000000000000001, 0x8000000000000001)
      | .eq, false => (0x8000000000000001, 0x8000000000000002)
      | .ne, true => (1, 0xffffffffffffffff)
      | .ne, false => (42, 42)
      | .ltu, true => (1, 0xffffffffffffffff)
      | .ltu, false => (0xffffffffffffffff, 1)
      | .geu, true => (0xffffffffffffffff, 1)
      | .geu, false => (1, 0xffffffffffffffff)
    regs := setV (setV regs a lhsVal) b rhsVal
    let instrs : List Instr := [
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
      let machs : List MachInstr := [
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
      let (anchorSafe, memSafe, regsSafe, r') := makeBaseSpec r idx true
      r := r'
      let dsts := regDests anchorSafe memSafe false
      let (d', r2) := r.pick dsts
      r := r2
      let instrs : List Instr := [
        .imm .addi d' .zero 77,
        .ret
      ]
      return ({ anchor := anchorSafe, initRegs := regsSafe,
                body := .asm instrs true (idx == 40) }, r)
  else
    let dsts := regDests anchor memBase false
    let (unusedReg, r2) := r.pick dsts
    let (writtenReg, r3) := r2.pick (dsts.filter (· != unusedReg))
    let (srcReg, r4) := r3.pick (dsts.filter fun x => x != unusedReg && x != writtenReg)
    regs := regs.set! unusedReg.num none
    regs := regs.set! writtenReg.num none
    let instrs : List Instr := [
      .imm .addi writtenReg srcReg 55,
      .reg .add .zero writtenReg srcReg
    ]
    return ({ anchor, initRegs := regs, body := .asm instrs }, r4)

/-- Seeded random straight-line case with forward branches, jumps, and optional ret/back-branch. -/
def genRandomCase (rng : Rng) (idx : Nat) : CaseSpec × Rng := Id.run do
  let (useRet, r0) := rng.nat 10
  let reserveRa := useRet == 0
  let (anchor, memBase, initRegs, r1) := makeBaseSpec r0 idx reserveRa
  let dsts0 := regDests anchor memBase true
  let nonZeroDsts0 := regDests anchor memBase false
  let dsts := if reserveRa then dsts0.filter (· != .ra) else dsts0
  let nonZeroDsts := if reserveRa then nonZeroDsts0.filter (· != .ra) else nonZeroDsts0
  let (count, r2) := r1.range 4 14
  let mut r := r2
  let mut instrs : List Instr := []
  let mut nextLbl : Nat := 0
  let mut i : Nat := 0
  while i < count do
    let (shape, r') := r.nat 20
    r := r'
    if shape < 2 && i + 2 ≤ count then
      let (cond, rA) := r.pick allConds
      let (l, rB) := pickSrc rA
      let (s, rC) := pickSrc rB
      let lbl := nextLbl
      nextLbl := nextLbl + 1
      let (skipN, rD) := rC.range 1 2
      r := rD
      instrs := instrs ++ [.branch cond l s lbl]
      for _ in [:skipN] do
        let (ins, rE) := genBodyInstr r dsts gpRegs memBase
        r := rE
        instrs := instrs ++ [ins]
      instrs := instrs ++ [.label lbl]
      i := i + skipN + 1
    else if shape == 2 && i + 2 ≤ count then
      let lbl := nextLbl
      nextLbl := nextLbl + 1
      let (ins, rA) := genBodyInstr r dsts gpRegs memBase
      r := rA
      instrs := instrs ++ [.j lbl, ins, .label lbl]
      i := i + 2
    else if shape == 3 && i + 3 ≤ count then
      let lBack := nextLbl
      let lEntry := nextLbl + 1
      let lDone := nextLbl + 2
      nextLbl := nextLbl + 3
      let (cond, rA) := r.pick allConds
      let (l, rB) := pickSrc rA
      let (s, rC) := pickSrc rB
      let (ins1, rD) := genBodyInstr rC nonZeroDsts gpRegs memBase
      let (ins2, rE) := genBodyInstr rD nonZeroDsts gpRegs memBase
      r := rE
      instrs := instrs ++ [
        .j lEntry, .label lBack, ins1, .j lDone,
        .label lEntry, .branch cond l s lBack, ins2, .label lDone
      ]
      i := i + 3
    else
      let (ins, rA) := genBodyInstr r dsts gpRegs memBase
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

def encodeBody : CaseBody → Except String (List UInt8)
  | .asm instrs _ _ => do
    let out ← assemble instrs
    return out.bytes
  | .mach machs =>
    machs.foldlM (init := []) fun acc m =>
      match encodeBytes m with
      | some bs => .ok (acc ++ bs)
      | none => .error "encodeBytes failed"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def pushHexByte (s : String) (b : UInt8) : String :=
  let n := b.toNat
  (s.push (hexDigit (n / 16))).push (hexDigit (n % 16))

def hex64 (v : Nat) : String := Id.run do
  let mut s := ""
  for k in [:16] do
    let shift := (15 - k) * 4
    s := s.push (hexDigit ((v >>> shift) % 16))
  return s

def runSteps (env : MachEnv) (endPc : Nat) : Nat → MachState → Option MachState
  | 0, _ => none
  | fuel + 1, state =>
    match RV64.step env state with
    | some next => runSteps env endPc fuel next
    | none => if state.pc.toNat == endPc then some state else none

def runCase (spec : CaseSpec) : Array (Option (BitVec 64)) × List UInt8 × Option MachState :=
  match encodeBody spec.body with
  | .error _ => (spec.initRegs, [], none)
  | .ok code =>
    let initRegs := match spec.body with
      | .asm _ true oddRa =>
        let target := codeBase + code.length + (if oddRa then 1 else 0)
        spec.initRegs.set! (RV.Reg.ra).num (some (BitVec.ofNat 64 target))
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
    let env : MachEnv :=
      { code := [{ base := codeBase, size := codeArr.size, writable := false }],
        cEntries := [],
        syscalls := SyscallSpec.linux,
        oracle := fun _ _ => { result := 0, bytesOut := [] } }
    let start : MachState :=
      { regs := fun reg => initRegs.getD reg.num none,
        pc := BitVec.ofNat 64 codeBase,
        mem, world := [] }
    let fuel := codeArr.size + 16
    (initRegs, code, runSteps env (codeBase + codeArr.size) fuel start)

def formatModelLine (idx : Nat) (res : Option MachState) : String :=
  match res with
  | none => s!"case {idx} stuck"
  | some state => Id.run do
    let mut s := s!"case {idx}"
    for i in [1:32] do
      let reg := Reg.ofNum i
      s := s ++ " " ++ match state.regs reg with
        | some v => hex64 v.toNat
        | none => "?"
    s := s ++ " "
    for j in [:scratchSize] do
      s := pushHexByte s (state.mem.bytes (scratchBase + j))
    return s

def formatAsmCase (idx : Nat) (anchor : Reg) (initRegs : Array (Option (BitVec 64)))
    (code : List UInt8) (runnable : Bool) : String := Id.run do
  let mut out := s!".balign 8\nrv64_case_{idx}:\n"
  out := out ++ s!"  .quad {anchor.num}\n"
  out := out ++ s!"  .quad {if runnable then 1 else 0}\n"
  out := out ++ s!"  .quad {code.length}\n"
  let regStrs := (List.range 31).map fun i =>
    match initRegs.getD (i + 1) none with
    | some v => toString v.toNat
    | none => "0"
  out := out ++ "  .quad " ++ ", ".intercalate regStrs ++ "\n"
  if !code.isEmpty then
    let byteStrs := code.map fun b => toString b.toNat
    out := out ++ "  .byte " ++ ", ".intercalate byteStrs ++ "\n"
  return out

def cmdGen (seed count : Nat) (outDir : String) : IO UInt32 := do
  IO.FS.createDirAll outDir
  let hModel ← IO.FS.Handle.mk (System.FilePath.mk outDir / "model.txt") .write
  let hAsm ← IO.FS.Handle.mk (System.FilePath.mk outDir / "cases.s") .write
  hAsm.putStrLn "  .section .rodata"
  let mut rng : Rng := { state := UInt64.ofNat (seed + 1) }
  let edgeCount := Nat.min count 45
  for idx in [:count] do
    let (spec, rng') := if idx < edgeCount then genEdgeCase rng idx else genRandomCase rng idx
    rng := rng'
    let (initRegs, code, res) := runCase spec
    hModel.putStrLn (formatModelLine idx res)
    hAsm.putStr (formatAsmCase idx spec.anchor initRegs code res.isSome)
  hAsm.putStrLn ".balign 8"
  hAsm.putStrLn ".globl rv64_case_count"
  hAsm.putStrLn "rv64_case_count:"
  hAsm.putStrLn s!"  .quad {count}"
  hAsm.putStrLn ".globl rv64_cases"
  hAsm.putStrLn "rv64_cases:"
  for idx in [:count] do
    hAsm.putStrLn s!"  .quad rv64_case_{idx}"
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

def cmdCompare (modelPath qemuPath : String) : IO UInt32 := do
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
      problems := problems ++ ["missing or stuck in qemu output"]
    else
      for r in [1:32] do
        let want := parts[1 + r]!
        let actual := got[1 + r]!
        if want != "?" && want != actual then
          problems := problems ++ [s!"x{r} ({regAbiNames[r]!}): model {want}, qemu {actual}"]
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
        IO.println s!"case {idx} (qemu): {"; ".intercalate problems}"
  IO.println s!"qemu: {checked} cases compared, {stuck} stuck in the model, {failures} differ"
  if stuck > 0 then
    IO.println "unexpected stuck cases in the model"
    return 1
  return if failures > 0 then 1 else 0

def main (args : List String) : IO UInt32 :=
  match args with
  | ["gen", seedStr, countStr, outDir] =>
    match seedStr.toNat?, countStr.toNat? with
    | some seed, some count => cmdGen seed count outDir
    | _, _ => do IO.eprintln "invalid seed or count"; return 2
  | ["compare", modelPath, qemuPath] => cmdCompare modelPath qemuPath
  | _ => do
    IO.eprintln "usage: ExecGen.lean gen SEED COUNT DIR | compare MODEL_TXT QEMU_TXT"
    return 2
