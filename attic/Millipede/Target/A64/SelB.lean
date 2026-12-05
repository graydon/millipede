module

public import Millipede.Target.A64.Select
public import Millipede.RegAlloc.Live
public import Millipede.Target.PMove
public import Millipede.Target.SelCode
public import Millipede.Target.SelMem
public import Millipede.Target.SelAbi

@[expose] public section

/-!
# Instruction selection for arm64 under the C calling convention

`selector k c` translates an allocated Lin program into arm64 code with `k ≤ 10` preserved and
`c ≤ 14` caller-saved register locations. Location `x < k` is the register `x(19+x)`, location
`k + i` for `i < c` is `x0 … x7`, then `x10 … x14`, then `x8` (`loc`), and every other location is
its frame slot. Each Lin instruction becomes a fixed block, in which an operand in a register
location is used in place and any other operand is loaded into the scratch register `x16` or `x17`,
while a result for a register location is computed into its register and any other result is
stored to its slot. The scratch registers are `x9`, `x15`, `x16` and `x17`; `x18` is never
touched, `x29` is the frame pointer and `x30` the link register, so neither holds a location.

## Frames and the calling convention

Calls follow the AAPCS64 for integer words. A function whose frame has `W` words starts with
`sub sp, sp, #16; str x29, [sp]; str x30, [sp, #8]; mov x29, sp`, which pushes the frame record
and links it into the chain of frame pointers that a debugger walks, then moves `sp` down by `8W`
bytes and stores each preserved register its code changes into that register's save word
(`abiEntry`). Slot `x` of the frame is the word at `[sp, #8x]`; the preserved location `x` has its
save word at word `x`, the slots follow, and a function with data keeps its data block above them,
so `block x` is `add x, sp, #8w` with `w` the words below the block. `W` is rounded up to an even
number, so `sp` stays a multiple of 16. A call moves into `x0, x1, …` the argument words its
callee reads at entry and runs `bl`. The return moves the returned words into `x0, x1, …`, restores
the saved preserved registers, frees the frame, reloads `x29` and `x30` from the frame record and
returns with `ret` (`abiTail`). The first six argument words of a C function are pinned to
`x0 … x5`.

## Externs

The externs are Linux system calls through `svc #0`, with the call number in `x8`, the arguments in
`x0 … x2` and the result in `x0`, as `exit`, `write` and `read`. A one-byte `read` uses the
destination slot as its buffer. Calls of C functions are refused.

## Refusals

The selector refuses a frame and data block of `2^20` words or more, more than eight returned
words, `k > 10`, `c > 14`, a `block` in a function without data, a constant buffer of `2^32` bytes
or more, an unknown extern, a call of a C function, a call of a missing function and a one-byte
`read` into a register location.
-/

namespace Millipede.A64

open Flat (Operand BinOp ExtArg)
open Sel (fnSym dataSym)

/-! ## Locations -/

/-- The largest number of preserved register locations, one for each of `x19 … x28`. -/
def maxK : Nat := 10

/-- The largest number of caller-saved register locations, one for each of `x0 … x8` and
`x10 … x14`. -/
def maxC : Nat := 14

/-- The register of preserved location `x < maxK`, `x(19+x)`. -/
def preg (x : Nat) : Reg := BitVec.ofNat 5 (19 + x)

/-- The register of caller-saved location `k + i`, for `i < maxC`: the argument and result
registers `x0 … x7` first, so that argument word `i` and returned word `i` of the C convention are
in location `k + i`, then `x10 … x14`, then `x8`, the register of the system-call number. -/
def creg (i : Nat) : Reg :=
  BitVec.ofNat 5 (if i < 8 then i else if i < 13 then i + 2 else 8)

/-- The register of location `x < k + c`: a preserved register below `k`, a caller-saved one
above. -/
def loc (k x : Nat) : Reg := if x < k then preg x else creg (x - k)

/-- `mov d, s` (`orr d, xzr, s`). -/
def mv (d s : Reg) : Instr := .logReg .orr true d 31 s

/-- Load an operand into register `r`, where slot `y` is the frame word `y - c`. -/
def ldIsC (c : Nat) (r : Reg) : Operand → List Instr
  | .slot y => ldIs r (.slot (y - c))
  | o => ldIs r o

/-- An operand in some register: in place for a register location, else loaded into `r`. -/
def src (k c : Nat) (r : Reg) : Operand → List Instr × Reg
  | .slot y => if y < k + c then ([], loc k y) else (ldIsC c r (.slot y), r)
  | o => (ldIsC c r o, r)

/-- An operand into register `r`. A register location is copied, with no code when its register
is `r`. -/
def ldTo (k c : Nat) (r : Reg) : Operand → List Instr
  | .slot y =>
    if y < k + c then (if loc k y == r then [] else [mv r (loc k y)]) else ldIsC c r (.slot y)
  | o => ldIsC c r o

/-- Store register `r` into location `x`, by a copy into its register or a store into its
slot. -/
def stTo (k c : Nat) (x : Nat) (r : Reg) : List Instr :=
  if x < k + c then (if loc k x == r then [] else [mv (loc k x) r]) else stIs (x - c) r

/-- The register in which a result for location `x` is computed, which is `t` when `x` is a slot. -/
def dreg (k c : Nat) (x : Nat) (t : Reg) : Reg := if x < k + c then loc k x else t

/-- After computing into `dreg k c x t`: nothing, or the store of `t` into slot `x`. -/
def fin (k c : Nat) (x : Nat) (t : Reg) : List Instr := if x < k + c then [] else stIs (x - c) t

/-! ## Operations -/

/-- `cset d, c` after `cmp n, m`. -/
def cmpSetR (c : Cond) (d n m : Reg) : List Instr :=
  [.addReg true true true 31 n m, .csel .csinc true d 31 31 c.invert]

/-- A binary operation `d := n op m`. The remainder computes the quotient into `x9`. -/
def binR (d n m : Reg) : BinOp → List Instr
  | .add => [addR d n m]
  | .sub => [.addReg true true false d n m]
  | .mul => [.madd true false d n m 31]
  | .band => [.logReg .and true d n m]
  | .bor => [.logReg .orr true d n m]
  | .bxor => [.logReg .eor true d n m]
  | .shl => [.shiftV .lsl true d n m]
  | .shr => [.shiftV .lsr true d n m]
  | .udiv => [.div true false d n m]
  | .umod => [.div true false 9 n m, .madd true true d 9 m n]
  | .eq => cmpSetR .eq d n m
  | .ne => cmpSetR .ne d n m
  | .ult => cmpSetR .cc d n m
  | .ule => cmpSetR .ls d n m

/-- `cset d, c` after `cmp n, #w`. -/
def cmpSetI (c : Cond) (d n : Reg) (w : UInt64) : List Instr :=
  [.addImm true true true 31 n (BitVec.ofNat 12 w.toNat) false, .csel .csinc true d 31 31 c.invert]

/-- `d := n + w` or `d := n - w` by `add`/`sub` of an immediate, and a comparison of `n` with `w`
by `cmp n, #w` and `cset`, for `w < 4096`. -/
def binImm (op : BinOp) (d n : Reg) (w : UInt64) : Option (List Instr) :=
  if w.toNat < 4096 then
    match op with
    | .add => some [.addImm true false false d n (BitVec.ofNat 12 w.toNat) false]
    | .sub => some [.addImm true true false d n (BitVec.ofNat 12 w.toNat) false]
    | .eq => some (cmpSetI .eq d n w)
    | .ne => some (cmpSetI .ne d n w)
    | .ult => some (cmpSetI .cc d n w)
    | .ule => some (cmpSetI .ls d n w)
    | _ => none
  else none

/-- `d := n op o`, by `binImm` when it applies, and otherwise with `o` in some register. -/
def binOps (k c : Nat) (op : BinOp) (d n : Reg) : Operand → List Instr
  | .imm w => (binImm op d n w).getD ((src k c 17 (.imm w)).1 ++ binR d n (src k c 17 (.imm w)).2 op)
  | o => (src k c 17 o).1 ++ binR d n (src k c 17 o).2 op

/-- The condition under which `n op m` holds after `cmp n, m`, for the comparisons `eq`, `ne`,
`ult` and `ule`, and under which `m op n` holds when `swap`. -/
def brCond (swap : Bool) : BinOp → Option Cond
  | .eq => some .eq
  | .ne => some .ne
  | .ult => some (if swap then .hi else .cc)
  | .ule => some (if swap then .cs else .ls)
  | _ => none

/-- arm64's jumps and branches: a comparison is `cmp` with an immediate below 4096 or with a
register, and the branch is the `b.cond` on the opposite of its condition. -/
def brOps (k c : Nat) : Sel.BrOps arch Reg where
  r0 := 16
  r1 := 17
  op := .op
  src := src k c
  cmpI swap op r w := if w.toNat < 4096 then
    (brCond swap op).map fun _ => [.addImm true true true 31 r (BitVec.ofNat 12 w.toNat) false]
    else none
  cmpR swap op r r' := (brCond swap op).map fun _ => [.addReg true true true 31 r r']
  br swap op _ _ l := [.fix .cond19 (.bcond ((brCond swap op).getD .eq).invert 0) (.label l)]
  jmp l := .fix .branch26 (.b false 0) (.label l)

/-! ## Memory -/

/-- The store of a zero to `ad`, from `xzr`. -/
def stImm (w : Flat.Width) (ad : Addr) (v : UInt64) : Option (List Instr) :=
  if v = 0 then some [.str (size w) 31 ad] else none

/-- The store of `b` to `ad`, a zero from `xzr`. -/
def storeOps (k c : Nat) (w : Flat.Width) (ad : Addr) : Operand → List Instr
  | .imm v => (stImm w ad v).getD ((src k c 17 (.imm v)).1 ++ [.str (size w) (src k c 17 (.imm v)).2 ad])
  | b => (src k c 17 b).1 ++ [.str (size w) (src k c 17 b).2 ad]

/-- Whether the address of a byte or word access can hold the offset `off`: unscaled below 256,
and scaled by the access's size when it is a multiple of 8 below 4096. -/
def dispOk (off : UInt64) : Bool :=
  decide (off.toNat < 256) || (decide (off.toNat < 4096) && off.toNat % 8 == 0)

/-- The index of a data access of `a + off`: the code and the register that holds `a`, or
`a + off` when the address cannot hold `off`, computed into `x16`. -/
def memIx (k c : Nat) (a : Operand) (off : UInt64) : List Instr × Reg :=
  if dispOk off then src k c 16 a
  else ((src k c 16 a).1 ++ binOps k c .add 16 (src k c 16 a).2 (.imm off), 16)

/-- The address `[r, #off]` of an access of width `w` when `dispOk off`, scaled when it can be,
and `[r]` otherwise. -/
def dispA (w : Flat.Width) (r : Reg) (off : UInt64) : Addr :=
  if dispOk off then
    match w with
    | .w8 => .uimm r (BitVec.ofNat 12 off.toNat)
    | .w64 => if off.toNat % 8 = 0 then .uimm r (BitVec.ofNat 12 (off.toNat / 8))
      else .simm r (BitVec.ofNat 9 off.toNat)
  else .uimm r 0

/-- The address of a `load` or `store` of width `w` of `a + off` after `memX`. -/
def memAd (k c : Nat) (w : Flat.Width) (a : Operand) (off : UInt64) : Addr :=
  dispA w (memIx k c a off).2 off

/-- The address `a + off` into `x16`. -/
def memAddrR (k c : Nat) (a : Operand) (off : UInt64) : List SI :=
  ops ((src k c 16 a).1 ++ binOps k c .add 16 (src k c 16 a).2 (.imm off))

/-- The address code of a `load` or `store` of `a + off`, which is the index of `memIx`. -/
def memX (k c : Nat) (a : Operand) (off : UInt64) : List SI := ops (memIx k c a off).1

/-- A place a parallel move reads or writes: a register, or an operand in no register. -/
abbrev Place := Sel.Place Reg

/-- The place of operand `o`: its register for a register location. -/
abbrev place (k c : Nat) : Operand → Place := Sel.place (loc k) (k + c)

/-- The code of one move into a register: a copy, or a load of a slot or an immediate. -/
def emit (k c : Nat) : Place × Place → List Instr
  | (.inl d, .inl r) => [mv d r]
  | (.inl d, .inr o) => ldTo k c d o
  | (.inr _, _) => []

/-- The moves of a `write` or `read` of a buffer: the address from `x16` into `x1`, the
descriptor `a` into `x0`, the length `l` into `x2` and the number into `x8`. -/
abbrev memMoves (k c : Nat) (nr : UInt64) (a l : Operand) : List (Place × Place) :=
  [(.inl 1, .inl 16), (.inl 0, place k c a), (.inl 2, place k c l), (.inl 8, .inr (.imm nr))]

/-- The moves of a `write` or `read` of a buffer at the address in `x16`, which are those of
`memMoves` through `x17`. -/
def memTail (k c : Nat) (nr : UInt64) (a l : Operand) : Option (List Instr) :=
  (Sel.PMove.seq (.inl 17) 9 (memMoves k c nr a l)).map fun ms => ms.flatMap (emit k c)

/-! ## The platform and the selector's operations -/

/-- How a platform makes system calls and what it adds to every program. `trap` is the code of a
system call, which runs for `sysSteps` machine steps, or `exitSteps` for `exit`, with the Linux
call number in `x8` and the arguments in `x0` to `x2`. `extraFns` are functions added after the
selected ones, given the symbol of `main`, and `extraBss` are zero regions it adds. `sys` is an
invariant of memory that the system-call code relies on, which only permissions and bytes that
are not writable decide, and `scr` names the bytes besides the call's own that the code writes,
given the symbol map, the base of the stack region and `sp`. On Linux `trap` is `svc #0` and the
rest is empty. -/
structure Plat where
  trap : SI := .op (.svc 0)
  sysSteps : Nat := 1
  exitSteps : Nat := 1
  extraFns : String → List (Asm.Fn arch) := fun _ => []
  extraBss : List (String × Nat) := []
  sys : (String → Option UInt64) → Memory → Prop := fun _ _ => True
  sys_frame : ∀ symTab m m', sys symTab m → Memory.Frame m m' → sys symTab m' := by intros; trivial
  scr : (String → Option UInt64) → Nat → UInt64 → UInt64 → Prop := fun _ _ _ _ => False

/-- arm64's operations for the shared selection proofs, with `k` preserved and `c` caller-saved
register locations and `x16` and `x17` as scratch registers. Operands and results go through
`ldTo`, `src` and `stTo` over the locations, and a binary operation is `binR` on any
registers. Code may load into a register below `x19` or into a preserved location's register, so
it keeps `x29`, `x30` and the preserved registers that hold no location. -/
def selOps (k c : Nat) (_mb : Sel.Flags) (pl : Plat := {}) : Sel.Ops arch where
  Reg := Reg
  get r x := r.getZ x
  r0 := 16
  r1 := 17
  op := .op
  ld := ldTo k c
  src := src k c
  st := stTo k c
  bin op d n m := binR d n m op
  binRes _ d := d
  binKill op := if op = .umod then [9] else []
  preg := loc k
  memX := memX k c
  memXLen a off := (memX k c a off).length
  ea r a off := r.getZ (memIx k c a off).2 + (if dispOk off then off else 0)
  ldW w d a off := [.ldr (size w) d (memAd k c w a off)]
  stW w r a off := [.str (size w) r (memAd k c w a off)]
  binI := binImm
  stI w v a off := stImm w (memAd k c w a off) v
  ldOk r := r.toNat < 19 + min k maxK
  stOk r := r ≠ 15
  binOk n m := n ≠ 9 ∧ m ≠ 9
  Ok t := t.regs.pc % 4 = 0
  nums := LinuxNums.a64
  nrR := 8
  argR i := BitVec.ofNat 5 i
  res := 0
  trapSI := pl.trap
  sysSteps := pl.sysSteps
  exitSteps := pl.exitSteps
  mv d r := [mv d r]
  symA := symAddr
  symLen := 2
  rdPre x := stIs (x - c) 31 ++ slotAddr 1 (x - c) ++ immIs 2 1 ++ immIs 8 63
  rdFix x := ldIs 16 (.slot (x - c)) ++
    [.addImm true true true 31 0 1 false, .csel .csinv true 16 16 31 .eq]
  rdRes := 16
  sysKill := [1, 2, 8]

/-! ## Frames -/

/-- Whether function `fn` needs no stack words besides its frame record, with `k` preserved and
`c` caller-saved register locations: it calls no function and no C function, every location of
its frame is a register, it has no data, and no instruction changes a preserved location. -/
def frameless (k c : Nat) (fn : Lin.Fn) : Bool :=
  decide (fn.frame ≤ k + c) && fn.data == 0 && fn.code.all fun ins =>
    (match ins with | .call .. => false | .ext _ _ _ _ (some _) => false | _ => true) &&
      (List.range k).all fun x => !RegAlloc.Live.changes (fun _ => 0) default ins x

/-- The words of the frame of `fn` below its frame record, which are none for a frameless
function. Any other frame holds the function's save words and slots from `sp` up and its data
words above them, rounded up to an even number so that `sp` stays a multiple of 16. -/
def abiW (k c : Nat) (fn : Lin.Fn) : Nat :=
  if frameless k c fn then 0
  else (Sel.frameW k c fn.frame + fn.dataW) + (Sel.frameW k c fn.frame + fn.dataW) % 2

/-- The frame word of `fn` at which its data block starts: after its save words and slots, or word
0 for a frameless function, which has neither. -/
def dataOff (k c : Nat) (fn : Lin.Fn) : Nat :=
  if frameless k c fn then 0 else Sel.frameW k c fn.frame

/-- `sub sp, sp, #b` (when `sub`) or `add sp, sp, #b` for `b < 2^24`, as at most two immediates,
the part from 4096 on shifted by 12 bits. -/
def spImm (sub : Bool) (b : Nat) : List Instr :=
  (if b / 4096 = 0 then [] else [.addImm true sub false 31 31 (BitVec.ofNat 12 (b / 4096)) true]) ++
    (if b % 4096 = 0 then [] else [.addImm true sub false 31 31 (BitVec.ofNat 12 (b % 4096)) false])

/-- The push of the frame record: `sub sp, sp, #16; str x29, [sp]; str x30, [sp, #8];
mov x29, sp`. -/
def fpEntry : List Instr :=
  [.addImm true true false 31 31 16 false, .str .x 29 (.uimm 31 0), .str .x 30 (.uimm 31 1),
    .addImm true false false 29 31 0 false]

/-- The pop of the frame record and the return: `ldr x29, [sp]; ldr x30, [sp, #8];
add sp, sp, #16; ret`. -/
def fpExit : List Instr :=
  [.ldr .x 29 (.uimm 31 0), .ldr .x 30 (.uimm 31 1), .addImm true false false 31 31 16 false,
    .ret 30]

/-- The stores of the registers of the preserved locations `ss` into their save words. -/
def saveIs (ss : List Nat) : List Instr := ss.flatMap fun x => stIs x (preg x)

/-- The loads of the registers of the preserved locations `ss` from their save words. -/
def restoreIs (ss : List Nat) : List Instr := ss.flatMap fun x => ldIs (preg x) (.slot x)

/-- The entry of a function whose frame has `W` words below its frame record: the push of the
record, `sub sp, sp, #8W`, then the stores of the preserved locations `ss`. -/
def abiEntry (W : Nat) (ss : List Nat) : List SI := ops (fpEntry ++ spImm true (8 * W) ++ saveIs ss)

/-- The return tail of a function whose frame has `W` words below its frame record: the loads of
the preserved locations `ss`, `add sp, sp, #8W`, then the pop of the record and `ret`. -/
def abiTail (W : Nat) (ss : List Nat) : List Instr := restoreIs ss ++ spImm false (8 * W) ++ fpExit

/-- An upper bound on the instructions of the entry of a function of `F` slots with `k` preserved
register locations: the push of the frame record, two moves of `sp` and one store for each
preserved location of the frame. -/
def entryBound (k F : Nat) : Nat := fpEntry.length + 2 + min k F

/-- The frame model of arm64 under the C convention: an activation of `w` slots takes its `w`
words, the frame record and the word that may round its frame to 16 bytes. -/
def cFrameModel : FrameModel := ⟨fun w => 8 * (w + 3), fun h => by omega⟩

/-- The cost model of arm64 under the C convention, which charges machine instructions per Core
construct. Each weight is the larger of `A64.costModel`'s, fitted to the selector without frame
records, and `X64.costModel`'s, because the entry and return of a frame record take four
instructions each where x64 takes two. The weight of an atom is 20 because the initial state of a
program with a unit state is one atom, whose tick pays for `main`'s entry before the reactor loop's
first test: at most 16 instructions for the push of the frame record, two moves of `sp` and the
stores of ten preserved registers, then at most two for `main`'s data block and two for the test. -/
def cCostModel : CostModel where
  atom := 20
  let_ := 4
  ite := 11
  prim := 36
  div := 46
  loop := 16
  iter := 64
  call := 18
  ctor := 14
  match_ := 0
  ext := 19
  word := 32
  place := 5
  mem := 28
  ref := 40

/-! ## Calls -/

/-- The result words of a call that go to the slots from `d` on lie beyond the 4,096 words that a
store reaches from `sp`, when some of the eight slots from `d - c` on is word 4,096 or above. -/
def resFar (c d : Nat) : Bool := decide (4088 < d - c)

/-- arm64's call operations under the C convention, with `k` preserved and `c` caller-saved
register locations. A word the callee reads at entry in caller-saved location `k + i` travels in
that location's register, so argument word `i` is in `x_i`, and returned word `i` travels in
`x_i`. A call is `bl`, the callee's entry `abiEntry` pushes its frame record and saves the
preserved registers its code writes, and its return restores them with `abiTail`. A result of
more than eight words is refused, so the register of a result buffer is never used. A caller
stores a returned word into its slot with one `str`, from `sp` or, when the slots of the results
lie beyond word 4,095, from the base `x15` that one instruction before the stores sets. -/
def abiOps (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) : Sel.AbiOps arch (selOps k c mb pl) where
  argR := creg
  nArg := c
  resR i := BitVec.ofNat 5 i
  maxRet := 8
  sretR := (15 : Reg)
  sretShift := false
  tmpA := (9 : Reg)
  tmpR := (16 : Reg)
  xfer g := .fix .branch26 (.b true 0) (.sym (fnSym g))
  entry _ W _ ss := abiEntry W ss
  tail _ W _ ss := abiTail W ss
  ldF x r := ldIs r (.slot x)
  addrF x r := slotAddr r x
  resPre d := if resFar c d then [.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true]
    else []
  stR d x r := [.str .x r (.uimm (if resFar c d then 15 else 31)
    (BitVec.ofNat 12 (x - c - if resFar c d then 512 * ((d - c) / 512) else 0)))]
  RBase lo jc d r := r.x 31 % 16 = 0 ∧
    (resFar c d = true → (d - c) / 512 < 4096 → r.x 15 = Sel.wa lo (jc + 512 * ((d - c) / 512)))

/-- The block of `ret` in function `fn` of `P`. -/
def abiRet (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (fn : Lin.Fn) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match (abiOps k c mb pl).retLd k c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl => .ok (ops (List.append rl (abiTail (abiW k c fn) (Sel.abiSaveList k P fn))), [])

/-! ## The selector -/

/-- The block of one Lin instruction at position `pc` of function number `i`, whose code is `fn`,
with the data items it needs. -/
def selInstr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog)
    (i pc : Nat) (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match ins with
  | .mov x a =>
    if x < k + c then .ok (ops (ldTo k c (loc k x) a), [])
    else if a = .slot x then .ok ([], [])
    else .ok (ops ((src k c 16 a).1 ++ stIs (x - c) (src k c 16 a).2), [])
  | .bin op x a b =>
    .ok (ops ((src k c 16 a).1 ++ binOps k c op (dreg k c x 16) (src k c 16 a).2 b ++
      fin k c x 16), [])
  | .load w x a off =>
    .ok (memX k c a off ++ ops (.ldr (size w) (dreg k c x 16) (memAd k c w a off) :: fin k c x 16), [])
  | .store w a off b => .ok (memX k c a off ++ ops (storeOps k c w (memAd k c w a off) b), [])
  | .jmp l => (brOps k c).jmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) l
  | .jz o l =>
    if mb.jumps && Sel.jumpSilent fn.code pc l then .ok ([], []) else
    .ok (ops (src k c 16 o).1 ++ [.fix .cond19 (.cbz true false (src k c 16 o).2 0) (.label l)], [])
  | .jcmp cs l => (brOps k c).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) cs l
  | .call g args d =>
    (abiOps k c mb pl).callBlock k c g args d (RegAlloc.Live.liveIn lvo g 0) P.funs[g]?
  | .ret => abiRet k c mb P fn pl
  | .ext sym _ _ _ (some _) => .error ("select: a call of the C function " ++ sym ++
      ": calls of C functions are compiled only for x64")
  | .ext sym nr x args none =>
    match sym, nr, args with
    | "exit", true, [.word a] => .ok (ops (ldTo k c 0 a ++ immIs 8 93) ++ pl.trap :: ops (stTo k c x 0), [])
    | "write", false, [.word a, .bytes bs] =>
      if bs.length < 2 ^ 32 then
        .ok (ops (ldTo k c 0 a) ++ symAddr 1 (dataSym i pc) ++
          (ops (immIs 2 (UInt64.ofNat bs.length) ++ immIs 8 64) ++ pl.trap :: ops (stTo k c x 0)),
          [(dataSym i pc, bs)])
      else .error "select: constant buffer too large"
    | "write", false, [.word a, .mem p l] =>
      match memTail k c 64 a l with
      | some mv => .ok (memAddrR k c p 0 ++ (ops mv ++ pl.trap :: ops (stTo k c x 0)), [])
      | none => .error "select: no sequence for the parallel move of the arguments"
    | "read", false, [.word a, .out 1] =>
      if x < k + c then .error "select: read into a register location"
      else .ok (ops (ldTo k c 0 a ++ (stIs (x - c) 31 ++ slotAddr 1 (x - c) ++ immIs 2 1 ++
        immIs 8 63)) ++ pl.trap :: ops ((ldIs 16 (.slot (x - c)) ++
        [.addImm true true true 31 0 1 false, .csel .csinv true 16 16 31 .eq]) ++ stIs (x - c) 16),
        [])
    | "read", false, [.word a, .outMem p l] =>
      match memTail k c 63 a l with
      | some mv => .ok (memAddrR k c p 0 ++ (ops mv ++ pl.trap :: ops (stTo k c x 0)), [])
      | none => .error "select: no sequence for the parallel move of the arguments"
    | _, _, _ => .error ("select: unsupported extern " ++ sym)
  | .tick _ => .ok ([], [])
  | .block x =>
    if fn.data = 0 then .error "select: a data block in a function without data"
    else .ok (ops (slotAddr (dreg k c x 16) (dataOff k c fn) ++ fin k c x 16), [])

/-- A function is accepted when its frame and data block stay below `2^20` words, which the
immediates of `spImm`, `farPre` and `slotAddr` reach, and its returned words fit `x0 … x7`. -/
def fnFits (fn : Lin.Fn) : Bool := fn.frame + fn.dataW < 2 ^ 20 && fn.ret.length ≤ 8

/-- arm64's part of the shared selection driver with `k` preserved and `c` caller-saved register
locations and the live sets `lvo`. A function with no code gets an empty entry: it stands for a
function of another module, so it emits no bytes and its symbol is the other function's
address. -/
def selector (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (pl : Plat := {})
    (ms : String := "") (P : Lin.Prog := default) : Sel.Selector arch where
  instr P i pc fn ins := selInstr k c mb lvo P i pc fn ins pl
  entry fn := if fn.code = [] then [] else abiEntry (abiW k c fn) (Sel.abiSaveList k P fn)
  fnOk fn := fnFits fn && decide (k ≤ maxK) && decide (c ≤ maxC)
  extraFns := pl.extraFns ms
  extraBss := pl.extraBss

/-- The register classes of arm64 for the allocator. A call destroys every caller-saved register,
and a system call destroys `x0 … x2` and `x8` (caller-saved registers 0, 1, 2 and 13), its
arguments, result and number. Returned word `i` and system-call argument `i` are in `x_i`,
caller-saved register `i`, which the allocator tries first for such a value. The parameters
`pins w` of a function whose calls pass `w` words are fixed to argument locations. -/
def cls (k c : Nat) (pins : Nat → List (Nat × Nat) := fun _ => []) : RegAlloc.Alloc.Classes :=
  { k, c, pins, kill := fun
      | .call .. => (List.range c, [])
      | .ext .. => ([0, 1, 2, 13].filter (· < c), [])
      | _ => ([], [])
    resReg := fun i => if i < 8 then some i else none
    argReg := fun i => if i < 3 then some i else none }

/-- The caller-saved locations of the C argument registers `x0 … x5`, which are the first six. -/
def cArgs : List Nat := [0, 1, 2, 3, 4, 5]

/-- The number of preserved register locations a module compile uses on arm64 by default, all
ten. -/
def kDefault : Nat := 10

/-- The number of caller-saved register locations a module compile uses on arm64, all fourteen. -/
def cDefault : Nat := 14

/-! ## Instruction counts -/

/-- The machine instructions executed for Lin instruction `ins` of the running function `fn`. It
is the length of the selected block, except that a `call` also runs at most `entryBound` of the
callee's entry but not the result moves of its block, a `ret` runs those moves after its own block,
counted as one instruction that sets their base and at most `resFuel` moves, the system-call code runs for `pl.sysSteps` steps, and `exit`
runs for `pl.exitSteps` steps and not the store after them. -/
def instrs (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) (_i pc : Nat)
    (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) : Nat :=
  match ins with
  | .call g args d =>
    match P.funs[g]?, (abiOps k c mb pl).argLd k c 0 (RegAlloc.Live.liveIn lvo g 0) (args.drop k) with
    | some gf, some al => ((abiOps k c mb pl).callOps c d gf.ret.length al).length + 1 +
        entryBound k gf.frame
    | _, _ => 0
  | .ret =>
    (List.append (((abiOps k c mb pl).retLd k c fn.ret).getD [])
      (abiTail (abiW k c fn) (Sel.abiSaveList k P fn))).length + 1 + Sel.CallOps.resFuel fn.ret.length
  | .ext "exit" true _ [.word a] => (ldTo k c 0 a).length + 1 + pl.exitSteps
  | .ext "write" false x [.word a, .bytes bs] => (ldTo k c 0 a).length + 2 +
      ((immIs 2 (UInt64.ofNat bs.length) ++ immIs 8 64).length + pl.sysSteps + (stTo k c x 0).length)
  | .ext "read" false x [.word a, .out 1] => (ldTo k c 0 a ++ (stIs (x - c) 31 ++
      slotAddr 1 (x - c) ++ immIs 2 1 ++ immIs 8 63)).length + pl.sysSteps + ((ldIs 16 (.slot (x - c)) ++
      [Instr.addImm true true true 31 0 1 false, Instr.csel .csinv true 16 16 31 .eq]) ++ stTo k c x 16).length
  | .jmp l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0 else 1
  | .jz o l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0 else (src k c 16 o).1.length + 1
  | .jcmp cs l => if mb.jumps && Sel.jumpSilent fn.code pc l then 0
    else (((brOps k c).jcmpIs l cs).getD []).length
  | .ext .. => match selInstr k c mb none P 0 0 fn ins pl with
    | .ok (b, _) => b.length + (pl.sysSteps - 1) | .error _ => 0
  | ins => match selInstr k c mb none P 0 0 fn ins pl with | .ok (b, _) => b.length | .error _ => 0

/-- arm64's instruction counts, which are `instrs k c` and the length of `main`'s entry. -/
def counts (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (pl : Plat := {}) : Sel.Counts :=
  ⟨fun P i pc fn ins => instrs k c mb lvo P i pc fn ins pl,
    fun P =>
      ((P.funs[P.main]?).map fun fn => (abiEntry (abiW k c fn) (Sel.abiSaveList k P fn)).length).getD 1⟩

/-! ## Selection and counts in compiled code

The compiled selector and counts read the callee of a call from an array of the functions and the
tick prefixes from arrays built once per program, and agree with `selInstr` and `instrs`. -/

/-- `selInstr` with the callee of a call taken from the array `fs` of the functions, and whether
a jump is silent from the tick prefixes `T`. -/
def selInstrArr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets)
    (T : Array (Array Nat)) (fs : Array Lin.Fn) (P : Lin.Prog) (i pc : Nat)
    (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match ins with
  | .call g args d =>
    (abiOps k c mb pl).callBlock k c g args d (RegAlloc.Live.liveIn lvo g 0) fs[g]?
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then .ok ([], [])
      else selInstr k c { mb with jumps := false } lvo P i pc fn ins pl
    | none => selInstr k c mb lvo P i pc fn ins pl

/-- `instrs` with whether a jump is silent taken from the tick prefixes `T`. -/
def instrsArr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (T : Array (Array Nat))
    (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) : Nat :=
  match Sel.jumpLabel ins with
  | some l =>
    if mb.jumps && Sel.jumpSilentAt T i pc l then 0
    else instrs k c { mb with jumps := false } lvo P i pc fn ins pl
  | none => instrs k c mb lvo P i pc fn ins pl

end Millipede.A64
