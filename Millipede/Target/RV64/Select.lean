module

public import Millipede.Target.RV64.Word
public import Millipede.Target.SelDriver
public import Millipede.Target.Budget
public import Millipede.Target.CallArgs
public import Millipede.RegAlloc.Live
public import Millipede.Target.PMove
public import Millipede.Target.SelCode
public import Millipede.Target.SelMem
public import Millipede.Target.SelExt

@[expose] public section

/-!
# RV64 instruction selection

The selector `selector k c` places the register locations of an allocated Lin program in machine
registers. Locations `0 … k-1` are in the preserved registers `s1, s2 … s11, s0` (`k ≤ 12`,
`preg`), locations `k … k+c-1` are in the caller-saved registers `t5, t6, a4 … a7, a0 … a3`
(`c ≤ 10`, `creg`), and every other location is its frame word, so `k = c = 0` selects with slot
locations only. The scratch registers are `t0` and `t1`, which are `r0` and `r1` of the shared
operations, `t2`, which holds the mask of an unsigned division, `t3`, which addresses a callee's
frame before a call, and `t4`, the temporary of the parallel moves of arguments. No location is in
`x0`, `ra`, `sp`, `gp` or `tp`.

An operand in a register location is used in place, a result whose location is a register is
computed into it, and an immediate is built by `li`: one `addi` from `x0` for a value within 12
signed bits, and otherwise an `addi` of the top 9 bits followed by five rounds of `slli` by 11 and
`addi` of the next 11 bits. A frame slot is addressed from `sp` with a 12-bit offset, so the
selector refuses a function with `maxFrame` or more slots. With the option `memBase`, every
function's entry puts the data region's address into `gp`, which no other code writes, so a `load`
or `store` of `a + off` is `add t0, gp, a` followed by an access at the 12-bit displacement `off`
from `t0`, or an access at `a + off` from `gp` itself when `a` is a constant and `a + off` fits
the displacement. Without the option, an access computes the full address into `t0` with
`auipc t1, mp_mem; addi t1, t1, mp_mem` and accesses `0(t0)`.

RISC-V's `divu` gives all ones for a zero divisor where Lin's `udiv` gives zero, so a division is
`sltiu t2, m, 1; addi t2, t2, -1; divu d, n, m; and d, d, t2`, which masks the quotient to zero
exactly when the divisor is zero. A comparison and its branch are one compare-and-branch
instruction on the opposite condition, which reaches 4 KiB either way. When some branch of a
program would not reach its label, the program is selected far, and each branch becomes a
compare-and-branch on the comparison itself over the next instruction followed by a `jal x0` to
the label, which reaches 1 MiB. `jz o l` branches to `l` when `o` is zero. A call is `jal ra, g`,
which reaches 1 MiB, and the callee's entry `addi sp, sp, -fsize W; sd ra, 8W(sp)` saves the return
address in word `W` of its frame. A return reloads `ra`, frees the frame and returns through
`jalr x0, 0(ra)`.

An extern call is a Linux system call through `ecall`, with its number in `a7`, its arguments in
`a0`, `a1` and `a2`, and its result in `a0`. The selector accepts `exit`, `write` of constant
bytes or of a data-region buffer, and `read` of one byte or into a data-region buffer. A one-byte
`read` reads into the destination slot, which it clears first, and then loads the slot into `t0`
and sets `t0` to all ones unless the call returned 1.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Sel (fnSym dataSym memSym isC)
open Millipede.RegAlloc

/-- A symbolic instruction. -/
abbrev SI := Asm.WSI Instr

/-- Plain instructions as symbolic ones. -/
def ops (is : List Instr) : List SI := is.map .op

/-! ## Registers -/

/-- The register of preserved location `x < 12`: `s1`, then `s2 … s11`, then `s0`. -/
def preg (x : Nat) : Reg := BitVec.ofNat 5 (if x < 1 then 9 else if x < 11 then 17 + x else 8)

/-- The register of caller-saved location `k + i`, for `i < 10`: `t5`, `t6`, `a4 … a7`, then
`a0 … a3`, the registers of the first returned words, so that consecutive locations can hold
consecutive results in place. -/
def creg (i : Nat) : Reg :=
  BitVec.ofNat 5 (if i < 2 then 30 + i else if i < 6 then 12 + i else 4 + i)

/-- The register of location `x < k + c`. -/
def loc (k x : Nat) : Reg := if x < k then preg x else creg (x - k)

/-- The register `a_i` of argument `i` of a system call. -/
def aR (i : Nat) : Reg := BitVec.ofNat 5 (10 + i)

/-- The scratch registers `t0`, `t1`, `t2`, `t3` and `t4`. -/
def t0 : Reg := 5
def t1 : Reg := 6
def t2 : Reg := 7
def t3 : Reg := 28
def t4 : Reg := 29

/-- The register `gp`, which holds the data region's address with the option `memBase`. -/
def gp : Reg := 3

/-! ## Instructions -/

/-- `addi d, s, imm`. -/
def addi (d s : Reg) (imm : BitVec 12) : Instr := .opImm .addi d s imm

/-- `mv d, s`. -/
def mv (d s : Reg) : Instr := addi d s 0

/-- Whether `w` is a 12-bit signed immediate. -/
def small (w : UInt64) : Bool := w.toNat < 2048 || 2 ^ 64 - 2048 ≤ w.toNat

/-- The rounds of `li` after the top 9 bits: round `n` shifts by 11 and adds bits `11 (4 - n)` to
`11 (4 - n) + 10` of `w`. -/
def liRounds (d : Reg) (w : UInt64) : Nat → List Instr
  | 0 => []
  | n + 1 => liRounds d w n ++
    [.shImm .slli d d 11, addi d d (BitVec.ofNat 12 (w.toNat / 2 ^ (11 * (4 - n)) % 2048))]

/-- `li d, w`. -/
def li (d : Reg) (w : UInt64) : List Instr :=
  if small w then [addi d 0 (BitVec.ofNat 12 w.toNat)]
  else addi d 0 (BitVec.ofNat 12 (w.toNat / 2 ^ 55)) :: liRounds d w 5

/-- The 12-bit offset of word `x` of a frame. -/
def wo (x : Nat) : BitVec 12 := BitVec.ofNat 12 (8 * x)

/-- `ld r, 8x(b)`. -/
def ldw (r b : Reg) (x : Nat) : Instr := .load .d false r b (wo x)

/-- `sd r, 8x(b)`. -/
def sdw (r b : Reg) (x : Nat) : Instr := .store .d r b (wo x)

/-- Load an operand into register `r`, where slot `y` is the frame word `y - c`. -/
def ldIs (c : Nat) (r : Reg) : Operand → List Instr
  | .slot y => [ldw r Reg.sp (y - c)]
  | .imm w => li r w

/-- An operand in some register: in place for a register location, else loaded into `r`. -/
def src (k c : Nat) (r : Reg) : Operand → List Instr × Reg
  | .slot y => if y < k + c then ([], loc k y) else (ldIs c r (.slot y), r)
  | o => (ldIs c r o, r)

/-- An operand into register `r`. -/
def ldTo (k c : Nat) (r : Reg) : Operand → List Instr
  | .slot y =>
    if y < k + c then (if loc k y == r then [] else [mv r (loc k y)]) else ldIs c r (.slot y)
  | o => ldIs c r o

/-- Store register `r` into location `x`. -/
def stTo (k c : Nat) (x : Nat) (r : Reg) : List Instr :=
  if x < k + c then (if loc k x == r then [] else [mv (loc k x) r]) else [sdw r Reg.sp (x - c)]

/-- A binary operation `d := n op m`. A division masks its quotient with `t2`. -/
def binR (d n m : Reg) : BinOp → List Instr
  | .add => [.op .add d n m]
  | .sub => [.op .sub d n m]
  | .mul => [.mop .mul d n m]
  | .band => [.op .and d n m]
  | .bor => [.op .or d n m]
  | .bxor => [.op .xor d n m]
  | .shl => [.op .sll d n m]
  | .shr => [.op .srl d n m]
  | .udiv => [.opImm .sltiu t2 m 1, addi t2 t2 0xFFF, .mop .divu d n m, .op .and d d t2]
  | .umod => [.mop .remu d n m]
  | .eq => [.op .xor d n m, .opImm .sltiu d d 1]
  | .ne => [.op .xor d n m, .op .sltu d 0 d]
  | .ult => [.op .sltu d n m]
  | .ule => [.op .sltu d m n, .opImm .xori d d 1]

/-- The immediate forms of `add`, `sub`, `and`, `or`, `xor` and `ult`, for `w < 2048`, and of
`sub` for `w = 2048`. -/
def binImm (op : BinOp) (d n : Reg) (w : UInt64) : Option (List Instr) :=
  if w.toNat < 2048 then
    match op with
    | .add => some [addi d n (BitVec.ofNat 12 w.toNat)]
    | .sub => some [addi d n (BitVec.ofNat 12 (4096 - w.toNat))]
    | .band => some [.opImm .andi d n (BitVec.ofNat 12 w.toNat)]
    | .bor => some [.opImm .ori d n (BitVec.ofNat 12 w.toNat)]
    | .bxor => some [.opImm .xori d n (BitVec.ofNat 12 w.toNat)]
    | .ult => some [.opImm .sltiu d n (BitVec.ofNat 12 w.toNat)]
    | _ => none
  else none

/-- The width of a Lin access, and whether a load of it zero-extends. -/
def width : Flat.Width → Width
  | .w8 => .b
  | .w64 => .d

def unsig : Flat.Width → Bool
  | .w8 => true
  | .w64 => false

/-- `d := n op o`, by `binImm` when it applies, and otherwise with `o` in some register. -/
def binOps (k c : Nat) (op : BinOp) (d n : Reg) : Operand → List Instr
  | .imm w => (binImm op d n w).getD ((src k c t1 (.imm w)).1 ++ binR d n (src k c t1 (.imm w)).2 op)
  | o => (src k c t1 o).1 ++ binR d n (src k c t1 o).2 op

/-- The register in which a result for location `x` is computed, which is `t` when `x` is a slot. -/
def dreg (k c : Nat) (x : Nat) (t : Reg) : Reg := if x < k + c then loc k x else t

/-- After computing into `dreg k c x t`: nothing, or the store of `t` into slot `x`. -/
def fin (k c : Nat) (x : Nat) (t : Reg) : List Instr := if x < k + c then [] else stTo k c x t

/-- The address of a symbol into `d`, by `auipc` and `addi`. -/
def symAddr (d : Reg) (s : String) : List SI :=
  [.fix .rvHi20 (.auipc d 0) (.sym s), .fix .rvLo12 (addi d d 0) (.sym s)]

/-- The data address `mp_mem + a + off` into `t0`. -/
def memAddr (k c : Nat) (a : Operand) (off : UInt64) : List SI :=
  ops ((src k c t0 a).1 ++ binOps k c .add t0 (src k c t0 a).2 (.imm off)) ++ symAddr t1 memSym ++
    ops [.op .add t0 t0 t1]

/-- The code of a data access of `a + off` with the data region's address in `gp`, the base
register of the access and its displacement. A constant `a` with `a + off` below 2048 needs no
code and is accessed from `gp`, an offset below 2048 is the displacement from `t0 := gp + a`, and
otherwise `t0 := gp + (a + off)`. -/
def memIx (k c : Nat) (a : Operand) (off : UInt64) : List Instr × Reg × BitVec 12 :=
  let gen : List Instr × Reg × BitVec 12 :=
    if off.toNat < 2048 then
      ((src k c t0 a).1 ++ [.op .add t0 gp (src k c t0 a).2], t0, BitVec.ofNat 12 off.toNat)
    else ((src k c t0 a).1 ++ binOps k c .add t0 (src k c t0 a).2 (.imm off) ++ [.op .add t0 gp t0],
      t0, 0)
  match a with
  | .imm w => if (w + off).toNat < 2048 then ([], gp, BitVec.ofNat 12 (w + off).toNat) else gen
  | .slot _ => gen

/-- The base register of a data access after `memX`: `t0`, or `gp` for a constant address. -/
def memB (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : Reg :=
  if mb then (memIx k c a off).2.1 else t0

/-- The displacement of a data access after `memX`. -/
def memD (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : BitVec 12 :=
  if mb then (memIx k c a off).2.2 else 0

/-- The address code of a `load` or `store` of `a + off`: `memIx` with the option `mb`, and
otherwise `memAddr`. -/
def memX (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : List SI :=
  if mb then ops (memIx k c a off).1 else memAddr k c a off

/-- The store of a zero from `x0` to the address of `memX`. -/
def stImm (k c : Nat) (mb : Bool) (w : Flat.Width) (a : Operand) (off v : UInt64) :
    Option (List Instr) :=
  if v = 0 then some [.store (width w) 0 (memB k c mb a off) (memD k c mb a off)] else none

/-- The store of `b` to the address of `memX`. -/
def storeOps (k c : Nat) (mb : Bool) (w : Flat.Width) (a : Operand) (off : UInt64) :
    Operand → List Instr
  | .imm v => (stImm k c mb w a off v).getD ((src k c t1 (.imm v)).1 ++
      [.store (width w) (src k c t1 (.imm v)).2 (memB k c mb a off) (memD k c mb a off)])
  | b => (src k c t1 b).1 ++ [.store (width w) (src k c t1 b).2 (memB k c mb a off) (memD k c mb a off)]

/-- An operand of a memory argument, which is `x0` for a zero and otherwise `src` into `t0`. -/
def srcZ (k c : Nat) : Operand → List Instr × Reg
  | .imm 0 => ([], 0)
  | o => src k c t0 o

/-- The code before the `ecall` of a one-byte `read` into slot `x`: clear the slot, point `a1` at
it, and set `a2 := 1` and the number 63 into `a7`. -/
def rdPre (c x : Nat) : List Instr :=
  [sdw 0 Reg.sp (x - c), addi (aR 1) Reg.sp (wo (x - c)), addi (aR 2) 0 1, addi Reg.a7 0 63]

/-- The code after the `ecall` of a one-byte `read` into slot `x`: load the slot into `t0`, and
or into it the mask `t1 := -(a0 ≠ 1)`, which is all ones unless the call returned 1. -/
def rdFix (c x : Nat) : List Instr :=
  [ldw t0 Reg.sp (x - c), addi t1 Reg.a0 0xFFF, .op .sltu t1 0 t1, .op .sub t1 0 t1,
    .op .or t0 t0 t1]

/-- The RV64 selector's operations, with `t0` and `t1` as scratch registers and, with the option
`mb`, the data region's address in `gp`. -/
def selOps (k c : Nat) (mb : Bool) : Sel.Ops arch where
  Reg := Reg
  get r x := r.get x
  r0 := t0
  r1 := t1
  op := .op
  ld := ldTo k c
  src := src k c
  st := stTo k c
  bin op d n m := binR d n m op
  binRes _ d := d
  preg := loc k
  memX := memX k c mb
  memXLen a off := (memX k c mb a off).length
  ea r a off := r.get (memB k c mb a off) + sext (memD k c mb a off)
  ldW w d a off := [.load (width w) (unsig w) d (memB k c mb a off) (memD k c mb a off)]
  stW w r a off := [.store (width w) r (memB k c mb a off) (memD k c mb a off)]
  binI := binImm
  stI w v a off := stImm k c mb w a off v
  ldOk r := r ≠ 0 ∧ (r ≠ Reg.sp ∧ r ≠ gp) ∧ r ≠ t2
  stOk _ := True
  binOk n m := n ≠ t2 ∧ m ≠ t2
  Ok t := t.regs.pc % 4 = 0
  nums := LinuxNums.a64
  nrR := Reg.a7
  argR := aR
  res := Reg.a0
  trapSI := .op .ecall
  mv d r := [mv d r]
  symA := symAddr
  symLen := 2
  rdPre := rdPre c
  rdFix := rdFix c
  rdRes := t0

/-! ## Branches -/

/-- The branch condition that fails exactly when comparison `op` of `n` with `m` holds, as the
condition, and whether the branch compares `m` with `n`. With `swap`, the comparison is of `m`
with `n`. -/
def brCond (swap : Bool) : BinOp → BrCond × Bool
  | .eq => (.bne, false)
  | .ne => (.beq, false)
  | .ult => (.bgeu, swap)
  | .ule => (.bltu, !swap)
  | _ => (.beq, false)

/-- The register an operand is compared from, which is `x0` for a zero. -/
def cmpReg (k c : Nat) : Operand → Reg
  | .imm 0 => 0
  | o => (src k c t1 o).2

/-- The condition that holds exactly when `cd` fails, for the conditions of `brCond`. -/
def invCond : BrCond → BrCond
  | .beq => .bne | .bne => .beq | .blt => .bge | .bge => .blt | .bltu => .bgeu | .bgeu => .bltu

/-- The branch to label `l` on condition `cd` of `a` with `b`. Near, it is one compare-and-branch.
Far, it is a compare-and-branch on the opposite condition over the next instruction, which is a
`jal x0` to the label. -/
def brTo (far : Bool) (cd : BrCond) (a b : Reg) (l : Nat) : List SI :=
  if far then [.op (.branch (invCond cd) a b 4), .fix .rvJ20 (.jal 0 0) (.label l)]
  else [.fix .rvB12 (.branch cd a b 0) (.label l)]

/-- RV64's jumps and branches, far or near. A comparison has no code of its own, a zero is
compared from `x0`, and the branch is `brTo` on the opposite condition. -/
def brOps (k c : Nat) (far : Bool) : Sel.BrOps arch Reg where
  r0 := t0
  r1 := t1
  op := .op
  src := src k c
  cmpI _ op _ w := if w = 0 ∧ (op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule) then some [] else none
  cmpR _ op _ _ := if op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule then some [] else none
  br swap op r o l :=
    let (cd, flip) := brCond swap op
    let m := cmpReg k c o
    if flip then brTo far cd m r l else brTo far cd r m l
  jmp l := .fix .rvJ20 (.jal 0 0) (.label l)

/-! ## Frames and calls -/

/-- The bytes of a frame of `W` words and the saved return address, rounded up to 16. -/
def fsize (W : Nat) : Nat := 16 * ((W + 2) / 2)

/-- The words of a frame of `W` words. -/
def fw (W : Nat) : Nat := fsize W / 8

/-- The bound on frame sizes in slots, below which every word and the saved `ra` lie within the
12-bit offset of `sp`. -/
def maxFrame : Nat := 250

/-- The frame model, under which an activation of `w` words takes `fsize w` bytes. -/
def φ : FrameModel := ⟨fsize, fun h => by unfold fsize; omega⟩

/-- `addi d, s, ±fsize W`. -/
def frameI (sub : Bool) (d s : Reg) (W : Nat) : Instr :=
  addi d s (BitVec.ofNat 12 (if sub then 4096 - fsize W else fsize W))

/-- The entry sequence of a frame of `W` words. -/
def entryIs (W : Nat) : List Instr := [frameI true Reg.sp Reg.sp W, sdw Reg.ra Reg.sp W]

/-- RV64's call operations with `k` preserved and `c` caller-saved register locations. A callee's
frame of `W` words is addressed through `t3 := sp - fsize W`, set before the call, and its
entry saves `ra` in word `W` and, with the option `mb`, puts the data region's address into `gp`.
Returned words travel in `a0 … a7`. -/
def calls (k c : Nat) (mb : Bool) : Sel.CallOps arch (selOps k c mb) where
  pre W := [frameI true t3 Reg.sp W]
  stC _ x r := [sdw r t3 x]
  ldC _ x r := [ldw r t3 x]
  ldF x r := [ldw r Reg.sp x]
  srcA := srcZ k c
  xfer g := .fix .rvJ20 (.jal Reg.ra 0) (.sym (fnSym g))
  entry W := ops (entryIs W) ++ (if mb then symAddr gp memSym else [])
  tail W := [ldw Reg.ra Reg.sp W, frameI false Reg.sp Reg.sp W, .jalr 0 Reg.ra 0]
  resR i := BitVec.ofNat 5 (10 + i)
  maxRet := 8
  tmpA := t4
  tmpR := t0
  resPre _ := []
  stR _ x r := [sdw r Reg.sp (x - c)]
  CBase lo j' W r := r.x t3 = Sel.wa lo j' ∧ r.x Reg.sp = Sel.wa lo (j' + fw W) ∧ W < maxFrame
  cbRegs := [t3]
  RaAt lo j' W t ra := t.regs.x Reg.ra = ra ∧ t.regs.x Reg.sp = Sel.wa lo (j' + fw W) ∧ W < maxFrame
  RBase _ _ _ r := r.x Reg.sp % 16 = 0

/-- Whether a function's frame is below `maxFrame` slots and its returned words fit `a0 … a7`. -/
def fnOk (fn : Lin.Fn) : Bool := fn.frame < maxFrame && fn.ret.length ≤ 8

/-- The block of one Lin instruction, with the data it adds to the image. -/
def selInstr (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool) (P : Lin.Prog)
    (i pc : Nat) (fn : Lin.Fn) : Lin.Instr → Except String (List SI × List (String × List UInt8))
  | .mov x a =>
    if x < k + c then .ok (ops (ldTo k c (loc k x) a), [])
    else if a = .slot x then .ok ([], [])
    else let (r, q) := src k c t0 a; .ok (ops (r ++ stTo k c x q), [])
  | .base x =>
    if x < k + c then .ok (ops (ldTo k c (loc k x) (.imm 0)), [])
    else let (r, q) := src k c t0 (.imm 0); .ok (ops (r ++ stTo k c x q), [])
  | .bin op x a b =>
    let (ca, ra) := src k c t0 a
    .ok (ops (ca ++ binOps k c op (dreg k c x t0) ra b ++ fin k c x t0), [])
  | .load w x a off =>
    .ok (memX k c mb a off ++ ops (.load (width w) (unsig w) (dreg k c x t0) (memB k c mb a off)
      (memD k c mb a off) :: fin k c x t0), [])
  | .store w a off b => .ok (memX k c mb a off ++ ops (storeOps k c mb w a off b), [])
  | .jmp l => (brOps k c far).jmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) l
  | .jz o l => (brOps k c far).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) [⟨.ne, o, .imm 0⟩] l
  | .jcmp cs l => (brOps k c far).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) cs l
  | .call g args d => (calls k c mb).callBlock k c g args d
      (Live.callKeep lvo P i pc g d args) (Live.liveIn lvo g 0) P.funs[g]?
  | .ret => (calls k c mb).retBlock k c fn
  | .ext sym nr x args =>
    match sym, nr, args with
    | "exit", true, [.word a] =>
      .ok (ops (ldTo k c (aR 0) a ++ li Reg.a7 93) ++ .op .ecall :: ops (stTo k c x Reg.a0), [])
    | "write", false, [.word a, .bytes bs] =>
      if bs.length < 2 ^ 32 then
        .ok (ops (ldTo k c (aR 0) a) ++ symAddr (aR 1) (dataSym i pc) ++
          (ops (li (aR 2) (UInt64.ofNat bs.length) ++ li Reg.a7 64) ++
            .op .ecall :: ops (stTo k c x Reg.a0)), [(dataSym i pc, bs)])
      else .error "select: constant buffer too large"
    | "write", false, [.word a, .mem p l] =>
      match (selOps k c mb).memMv (k + c) 64 a l with
      | some mv => .ok (memAddr k c p 0 ++ (ops mv ++ .op .ecall :: ops (stTo k c x Reg.a0)), [])
      | none => .error "select: no sequence for the parallel move of the arguments"
    | "read", false, [.word a, .out 1] =>
      if x < k + c then .error "select: read into a register location"
      else .ok (ops (ldTo k c (aR 0) a ++ rdPre c x) ++ .op .ecall :: ops (rdFix c x ++ stTo k c x t0),
        [])
    | "read", false, [.word a, .outMem p l] =>
      match (selOps k c mb).memMv (k + c) 63 a l with
      | some mv => .ok (memAddr k c p 0 ++ (ops mv ++ .op .ecall :: ops (stTo k c x Reg.a0)), [])
      | none => .error "select: no sequence for the parallel move of the arguments"
    | _, _, _ => .error ("select: unsupported extern " ++ sym)
  | .tick _ => .ok ([], [])

/-- The RV64 selector with `k` preserved and `c` caller-saved register locations, the live
sets `lvo`, and far branches when `far`. With caller-saved locations a function returns at most
four words, in `a0 … a3`. -/
def selector (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool) :
    Sel.Selector arch where
  instr := selInstr k c mb lvo far
  entry fn := (calls k c mb).entry (Sel.frameW k c fn.frame)
  fnOk fn := fnOk fn && k ≤ 12 && c ≤ 10 && (c == 0 || fn.ret.length ≤ 4)

/-- The register classes of RV64 for the allocator. A call destroys every caller-saved register,
and an extern call destroys `a7`, `a0`, `a1` and `a2`, caller-saved registers 5 to 8.
The `i`-th result is in `a_i`, caller-saved register `6 + i`, which the allocator tries first for
such a value. -/
def cls (k c : Nat) : Alloc.Classes :=
  { k, c, kill := fun
      | .call .. => (List.range c, [])
      | .ext .. => ([5, 6, 7, 8].filter (· < c), [])
      | _ => ([], [])
    resReg := fun i => if i < 4 then some (6 + i) else none
    argReg := fun i => if i < 3 then some (6 + i) else none }

/-- Whether an instruction at offset `o` of a function's blocks, whose labels are at `offs`,
reaches its label. Only a compare-and-branch can fail to, when its label is more than 4094 bytes
ahead or 4096 bytes back. -/
def reachesAt (offs : Array Nat) (o : Nat) : SI → Bool
  | .fix .rvB12 _ (.label l) => decide (o ≤ offs[l]?.getD 0 + 4096 ∧ offs[l]?.getD 0 ≤ o + 4094)
  | _ => true

/-- Whether every compare-and-branch of `f` reaches its label. -/
def reaches (f : Asm.Fn arch) : Bool :=
  let offs := Asm.labelOffs arch f.blocks 0 #[]
  (f.blocks.foldl (fun acc b => b.foldl (fun (ok, o) i =>
    (ok && reachesAt offs o i, o + arch.size i)) acc) (true, 0)).1

/-- Whether every compare-and-branch of `A` reaches its label. -/
def nearOk (A : Asm.Prog arch) : Bool := A.funs.all reaches

/-- Whether `P` is selected far, which is when its near selection succeeds and some branch does
not reach its label. -/
def farOf (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags) : Bool :=
  match Sel.select (selector k c mb (Live.of P) false) P with
  | .ok A => !nearOk A
  | .error _ => false

/-- Selection with `k` preserved and `c` caller-saved register locations, near, and far again
when some branch of the near code does not reach its label. With caller-saved locations it
refuses a program in which a location live after a call is a caller-saved one that the call does
not define. -/
def select (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) : Except String (Asm.Prog arch) :=
  let lv := Live.of P
  if c = 0 ∨ Live.clobOk (cls k c).across lv P = true then
    match Sel.select (selector k c mb lv false) P with
    | .ok A => if nearOk A then .ok A else Sel.select (selector k c mb lv true) P
    | .error e => .error e
  else .error "select: a caller-saved location is live across a call"

/-! ## Instruction counts -/

/-- The number of instructions of the entry sequence without the option `memBase`, which adds two. -/
def entryLen : Nat := 2

/-- The machine instructions of one Lin step, which the budget check counts. A call runs through
`jal` and the callee's entry, a `ret` includes the caller's result stores, and `exit` stops at its
`ecall`. -/
def instrs (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool) (P : Lin.Prog)
    (i pc : Nat) (fn : Lin.Fn) (ins : Lin.Instr) : Nat :=
  match ins with
  | .call g args d =>
    ((calls k c mb).callIs k c g (Sel.calleeFrame P g) args (Live.callKeep lvo P i pc g d args)
      (Live.liveIn lvo g 0)).length + entryLen + (if mb.memBase then 2 else 0)
  | .ret => (match (calls k c mb).retBlock k c fn with
      | .ok (b, _) => b.length | .error _ => 0) + Sel.CallOps.resFuel fn.ret.length
  | .ext "exit" true _ [.word a] => (ldTo k c (aR 0) a).length + 2
  | .ext "write" false x [.word a, .bytes bs] => (ldTo k c (aR 0) a).length + 2 +
      ((li (aR 2) (UInt64.ofNat bs.length) ++ li Reg.a7 64).length + 1 + (stTo k c x Reg.a0).length)
  | .ext "read" false x [.word a, .out 1] =>
      (ldTo k c (aR 0) a ++ rdPre c x).length + 1 + (rdFix c x ++ stTo k c x t0).length
  | .jmp l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0 else 1
  | .jz o l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c far).jcmpIs l [⟨.ne, o, .imm 0⟩]).getD []).length
  | .jcmp cs l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c far).jcmpIs l cs).getD []).length
  | ins => match selInstr k c mb none far P 0 0 fn ins with | .ok (b, _) => b.length | .error _ => 0

/-- The counts at the live sets `lvo`, far when `far`. -/
def counts (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool) : Sel.Counts :=
  ⟨fun P => instrs k c mb lvo far P, fun _ => entryLen + (if mb.memBase then 2 else 0)⟩

end Millipede.RV64.Select
