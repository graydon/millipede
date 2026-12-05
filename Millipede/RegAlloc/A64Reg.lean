module

public import Millipede.Target.A64.Select
public import Millipede.RegAlloc.Live
public import Millipede.Target.PMove
public import Millipede.Target.SelCode
public import Millipede.Target.SelMem
public import Millipede.Target.SelAbi

@[expose] public section

/-!
# arm64 instruction selection with register locations

The selector `selector k c` places the register locations of an allocated Lin program in machine
registers: locations `0 … k-1` in the preserved registers `x19 … x(18+k)` (`k ≤ 10`), locations
`k … k+c-1` in the caller-saved registers `x4 … x7, x10 … x14, x8, x0, x1, x2, x3` (`c ≤ 14`,
`loc`), and every other location in its frame word, so `k = c = 0` selects with slot locations
only. Nothing else touches `x19` to `x28`, because the scratch registers are `x9` and `x15` to
`x17` and Linux preserves the rest. A caller-saved register may also have a fixed role at some
instructions: a call destroys every caller-saved register, and an extern call destroys `x8`, into
which it loads the system-call number, and `x0 … x2`, its arguments and result. The selector
refuses a program in which a location live after an instruction is in a register the instruction
destroys and does not define (`Live.clobOk` of the clobber set `(cls k c).across`). With
caller-saved locations a function returns at most four words, in `x0 … x3`. The registers that
`ret` loads, that the caller reads the results from and that a `write` or `read` of a buffer
loads are each set by one parallel move (`Sel.PMove.seq` through `x16` or `x17`), so an operand
may sit in any of them and a result may stay in the register it arrives in.

The frame word of a preserved location is free, so it serves as the save area of its register.
Before `bl g`, where `g` has a frame of `G` words, the caller stores each register `x(19+j)` with
`j < min k G` that `Live.callKeep` names into word `j` of `g`'s frame. It then writes the memory
arguments while its registers still hold its own values, then the preserved register arguments,
reading an argument whose register it has already overwritten back from its save word, and then the
caller-saved register arguments: those in caller-saved registers by a parallel move through `x9`
(`Sel.CallOps.cSeq`), the others after it. Of `g`'s locations it writes only those live at `g`'s
entry. The `ret` of `g` moves the returned words into `x0, …` (`Sel.CallOps.retLd`), reloads the
saved registers from its own frame and returns, so every activation sees its preserved registers as
Lin sees its slots and frames do not grow.

Lin runs with its data region at the address of `mp_mem`, so a Lin address is the machine
address itself, and `main` starts with `base x`, which is `adrp x, mp_mem; add x, x, :lo12:mp_mem`.
With the option `mb` (`Options.memBase`), a `load` or `store` of `a + off` is `ldr d, [a, #off]`
from `a`'s register when the address can hold `off` (`dispOk`: below 256, or a multiple of 8
below 4096), and otherwise `add x16, a, #off; ldr d, [x16]` (`memIx`, `memX`, `memAd`). Without
`mb` it computes the address into `x16` (`memAddrR`). No code writes `x29`.

Each other block has the shape of `A64.selInstr`, except that an operand in a register location
is used in place, a result whose location is a register is computed into it, an addition or
subtraction of an immediate below 4096 is `add`/`sub` with that immediate, a move of a
location to itself is empty, and a zero is stored from `xzr`. The selector refuses `k > 10`,
`c > 14` and a one-byte `read` into a register location, whose buffer would be its frame word,
and `compile` then refuses the program.

Under the option `Sel.Flags.abi` calls follow the standard convention instead (`abiOps`). A
caller moves into the registers of its first six caller-saved locations the argument words its
callee reads at entry and then runs `bl`. The callee's entry stores, after `x30`, each preserved
register that its code changes into that register's frame word, and its return loads them back
before it reloads `x30` and returns. The selector then refuses a program in which a function reads
at entry a location outside those six (`abiArgs`).

A platform `Plat` says how the selected code makes a system call: the code `trap` in place of
`svc #0`, which runs for `sysSteps` machine steps, and the functions and zero regions added to
every program. Linux is the default platform, on which every selection is as described above.

The convention is described in doc/design/targets.md.
-/

namespace Millipede.RegAlloc.A64Reg

open Flat (Operand BinOp ExtArg)
open Sel (fnSym dataSym memSym)
export Sel (isC cArgs cArgs_length cArgs_val cArgs_below cArgs_slot pad_drop pad_take slot_of_pad)
open A64

/-- The register of location `x < k`. -/
def preg (x : Nat) : Reg := BitVec.ofNat 5 (19 + x)

/-- The register of caller-saved location `k + i`, for `i < 14`: `x4 … x7`, then `x10 … x14`,
then `x8`, the register of the system-call number, then `x0 … x3`, the registers of the results
and of the system-call arguments, in order, so that consecutive locations can hold consecutive
results in place. -/
def creg (i : Nat) : Reg :=
  BitVec.ofNat 5 (if i < 4 then 4 + i else if i < 9 then 6 + i else if i < 10 then 8 else i - 10)

/-- The register of location `x < k + c`: `x(19+x)` below `k`, a caller-saved register above. -/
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

/-- An operand into register `r`. -/
def ldTo (k c : Nat) (r : Reg) : Operand → List Instr
  | .slot y =>
    if y < k + c then (if loc k y == r then [] else [mv r (loc k y)]) else ldIsC c r (.slot y)
  | o => ldIsC c r o

/-- Store register `r` into location `x`. -/
def stTo (k c : Nat) (x : Nat) (r : Reg) : List Instr :=
  if x < k + c then (if loc k x == r then [] else [mv (loc k x) r]) else stIs (x - c) r

/-- The register in which a result for location `x` is computed, which is `t` when `x` is a slot. -/
def dreg (k c : Nat) (x : Nat) (t : Reg) : Reg := if x < k + c then loc k x else t

/-- After computing into `dreg k c x t`: nothing, or the store of `t` into slot `x`. -/
def fin (k c : Nat) (x : Nat) (t : Reg) : List Instr := if x < k + c then [] else stIs (x - c) t

/-- `cset d, c` after `cmp n, m`. -/
def cmpSetR (c : Cond) (d n m : Reg) : List Instr :=
  [.addReg true true true 31 n m, .csel .csinc true d 31 31 c.invert]

/-- A binary operation `d := n op m`. -/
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

/-- The part of `off` that the index of an access of `a + off` adds to `a`: nothing when the
address holds `off`, and all of it otherwise. -/
def ixOff (off : UInt64) : UInt64 := if dispOk off then 0 else off

/-- The index of a data access of `a + off`: the code and the register that holds `a + ixOff off`,
which is `a`'s own register when the address holds `off`, and otherwise `x16 := a + off`. -/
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
def memAd (k c : Nat) (mb : Bool) (w : Flat.Width) (a : Operand) (off : UInt64) : Addr :=
  if mb then dispA w (memIx k c a off).2 off else .uimm 16 0

/-- The data address `a + off` into `x16`. -/
def memAddrR (k c : Nat) (a : Operand) (off : UInt64) : List SI :=
  let (ca, ra) := src k c 16 a
  ops (ca ++ binOps k c .add 16 ra (.imm off))

/-- The address code of a `load` or `store` of `a + off`: with the option `mb`, the index
(`memIx`), and the access is `dispA`; otherwise `memAddrR`, and the access is `[x16]`. -/
def memX (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : List SI :=
  if mb then ops (memIx k c a off).1 else memAddrR k c a off

/-- An operand for a store, which is `xzr` for a zero and otherwise `src` into `x16`. -/
def srcZ (k c : Nat) : Operand → List Instr × Reg
  | .imm 0 => ([], 31)
  | o => src k c 16 o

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

/-- How a platform makes system calls and what it adds to every program. `trap` is the code of a
system call, which runs for `sysSteps` machine steps, or `exitSteps` for `exit`, with the Linux
call number in `x8` and the arguments in `x0` to `x2`. `extraFns` are functions added after the
selected ones, given the symbol of `main`, and `extraBss` are zero regions added after `mp_mem`.
`sys` is an invariant of memory that the system-call code relies on, which only permissions and
bytes that are not writable decide, and `scr` names the bytes besides the call's own that the code
writes, given the symbol map, the base of the stack region and `sp`. On Linux `trap` is `svc #0`
and the rest is empty. -/
structure Plat where
  trap : SI := .op (.svc 0)
  sysSteps : Nat := 1
  exitSteps : Nat := 1
  extraFns : String → List (Asm.Fn arch) := fun _ => []
  extraBss : List (String × Nat) := []
  sys : (String → Option UInt64) → Memory → Prop := fun _ _ => True
  sys_frame : ∀ symTab m m', sys symTab m → Memory.Frame m m' → sys symTab m' := by intros; trivial
  scr : (String → Option UInt64) → Nat → UInt64 → UInt64 → Prop := fun _ _ _ _ => False
  /-- Whether system-call code keeps `x30`, so that a leaf function may keep its return address
  there. A system call that branches to a routine with `bl` does not. -/
  keepsRa : Bool := true

/-- The register selector's operations, with `x16` and `x17` as scratch registers. Operands and
results go through `ldTo`, `src` and `stTo` over the locations, a binary operation is `binR` on
any registers, and the system calls are those of `A64.selOps`. -/
def selOps (k c : Nat) (mb : Bool) (pl : Plat := {}) : Sel.Ops arch where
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
  preg := loc k
  memX := memX k c mb
  memXLen a off := (memX k c mb a off).length
  ea r a off := if mb then r.getZ (memIx k c a off).2 + (if dispOk off then off else 0) else r.getZ 16
  ldW w d a off := [.ldr (size w) d (memAd k c mb w a off)]
  stW w r a off := [.str (size w) r (memAd k c mb w a off)]
  binI := binImm
  stI w v a off := stImm w (memAd k c mb w a off) v
  ldOk r := r ≠ 31 ∧ r ≠ 30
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
  rdPre x := stIs (x - c) 31 ++ A64.slotAddr 1 (x - c) ++ immIs 2 1 ++ immIs 8 63
  rdFix x := ldIs 16 (.slot (x - c)) ++
    [.addImm true true true 31 0 1 false, .csel .csinv true 16 16 31 .eq]
  rdRes := 16

/-- The base register of the result stores into the locations from `d` on: `x15` in a program
with far frames, else `sp`. -/
def resB (far : Bool) : Reg := if far then 15 else 31

/-- The word of the base `resB far` above `sp`. -/
def resBs (c : Nat) (far : Bool) (d : Nat) : Nat := if far then 512 * ((d - c) / 512) else 0

/-- Whether function `fn` keeps its return address in `x30` on platform `pl`: it makes no call,
and the platform's system calls leave `x30` alone. -/
def leafRa (pl : Plat) (fn : Lin.Fn) : Bool := pl.keepsRa && !Sel.hasCall fn

/-- The return of a frame of `W` words, `ldr x30, [sp, #8W]; add sp, sp, #fsize W; ret x30`,
without the load when the function keeps its return address in `x30`, which `L` says. -/
def tailIs (L : Bool) (W : Nat) : List Instr :=
  (if L then [] else ldIs 30 (.slot W)) ++ [frameI false 31 31 W, .ret 30]

/-- arm64's call operations with `k` preserved and `c` caller-saved register locations, in a
program whose frames are far, beyond 4,096 slots, when `far` holds. A callee's frame of `W` words
is addressed through `x17 := sp - fsize W`, set before the call, and a word beyond the scaled
12-bit offset through `x15`. `bl` leaves the return address in `x30`, and the callee's entry
`sub sp, sp, #fsize W; str x30, [sp, #8W]` saves it in word `W` of its frame. A return reloads `x30`
from that word, frees the frame and returns through `x30`. A function that makes no call keeps its
return address in `x30` when the platform allows it, so its entry and return leave out the store
and the load. Returned words travel in `x0 … x13`,
and the moves of the arguments and of the returned words use `x9` and `x16` as temporaries. With
far frames the caller stores the returned words through `x15 := sp + 4096 ⌊(d - c) / 512⌋`, set
once before the stores into the locations from `d` on. Only those stores depend on `far`. -/
def calls (k c : Nat) (mb far : Bool) (pl : Plat := {}) : Sel.CallOps arch (selOps k c mb pl) where
  pre W := [frameI true 17 31 W]
  stC _ x r := farPre 15 17 x ++ [.str .x r (farA 15 17 x)]
  ldC _ x r := farPre r 17 x ++ [.ldr .x r (farA r 17 x)]
  ldF x r := ldIs r (.slot x)
  srcA := srcZ k c
  xfer g := .fix .branch26 (.b true 0) (.sym (fnSym g))
  leaf := leafRa pl
  entry L W := ops (entryIs L W)
  tail := tailIs
  resR i := BitVec.ofNat 5 i
  maxRet := 14
  tmpA := (9 : Reg)
  tmpR := (16 : Reg)
  resPre d :=
    if far then [.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true] else []
  stR d x r := [.str .x r (.uimm (resB far) (BitVec.ofNat 12 (x - c - resBs c far d)))]
  CBase lo j' W r := r.x 17 = Sel.wa lo j' ∧ r.x 31 = Sel.wa lo (j' + A64.fw W) ∧ W < maxFrame
  cbRegs := [(17 : Reg)]
  RaAt lo j' W t ra := t.regs.x 30 = ra ∧ t.regs.x 31 = Sel.wa lo (j' + A64.fw W) ∧ W < maxFrame
  RBase lo jc d r := r.x 31 % 16 = 0 ∧
    (far = true → (d - c) / 512 < 4096 → r.x 15 = Sel.wa lo (jc + 512 * ((d - c) / 512)))

@[simp] theorem calls_leaf (k c : Nat) (mb far : Bool) (pl : Plat) :
    (calls k c mb far pl).leaf = leafRa pl := rfl

/-- The stores of the registers of the preserved locations `ss` into their frame words, each
location `x` into word `x` of the running frame. -/
def saveIs (ss : List Nat) : List Instr := ss.flatMap fun x => stIs x (preg x)

/-- The loads of the registers of the preserved locations `ss` from their frame words. -/
def restoreIs (ss : List Nat) : List Instr := ss.flatMap fun x => ldIs (preg x) (.slot x)

/-- The entry of a function under the standard convention whose frame has `W` words: the entry
`entryIs L W`, then the stores of the preserved locations `ss`. -/
def abiEntry (L : Bool) (W : Nat) (ss : List Nat) : List SI := ops (entryIs L W ++ saveIs ss)

/-- The return tail under the standard convention: the loads of the preserved locations `ss`,
then the return `tailIs L W`. -/
def abiTail (L : Bool) (W : Nat) (ss : List Nat) : List Instr := restoreIs ss ++ tailIs L W

/-- arm64's call operations under the standard convention, with `k` preserved and `c`
caller-saved register locations, in a program whose frames are far when `far` holds. A word the
callee reads at entry in caller-saved location `k + i` travels in that location's register, so a
parameter pinned to an argument register needs no move, and returned words travel in
`x0, x1, …`. A call is `bl`,
the callee's entry `abiEntry` saves the preserved registers its code writes into their save words
and its return restores them with `abiTail`. A result of more than fourteen words is refused by
`fnOk`, so the result buffer `sretR` is never used. -/
def abiOps (k c : Nat) (mb far : Bool) (pl : Plat := {}) : Sel.AbiOps arch (selOps k c mb pl) where
  argR := creg
  nArg := c
  resR i := BitVec.ofNat 5 i
  maxRet := 14
  sretR := creg 0
  sretShift := true
  record P g := !leafRa pl (Sel.calleeFn P g)
  tmpA := (9 : Reg)
  tmpR := (16 : Reg)
  xfer g := .fix .branch26 (.b true 0) (.sym (fnSym g))
  entry r W _ ss := abiEntry (!r) W ss
  tail r W _ ss := abiTail (!r) W ss
  ldF x r := ldIs r (.slot x)
  addrF x r := slotAddr r x
  resPre := (calls k c mb far pl).resPre
  stR := (calls k c mb far pl).stR
  RBase := (calls k c mb far pl).RBase

/-- The argument moves of a call do not depend on whether frames are far. -/
@[simp] theorem abiOps_argLd_far (k c : Nat) (mb far : Bool) (pl : Plat) :
    (abiOps k c mb far pl).argLd = (abiOps k c mb false pl).argLd := rfl

@[simp] theorem abiOps_callOps_far (k c : Nat) (mb far : Bool) (pl : Plat) :
    (abiOps k c mb far pl).callOps = (abiOps k c mb false pl).callOps := rfl

/-- The block of `ret` in function `fn` of `P` under the standard convention. -/
def abiRet (k c : Nat) (mb far : Bool) (P : Lin.Prog) (fn : Lin.Fn) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match (abiOps k c mb far pl).retLd k c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl => .ok (ops (List.append rl (abiTail (leafRa pl fn) (Sel.frameW k c fn.frame) (Sel.abiSaveList k P fn))), [])

/-- The block of one Lin instruction, with the data it adds to the image. -/
def selInstr (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn)
    (ins : Lin.Instr) (pl : Plat := {}) : Except String (List SI × List (String × List UInt8)) :=
  match ins with
  | .mov x a =>
    if x < k + c then .ok (ops (ldTo k c (loc k x) a), [])
    else if a = .slot x then .ok ([], [])
    else let (r, q) := src k c 16 a; .ok (ops (r ++ stIs (x - c) q), [])
  | .base x => .ok (symAddr (dreg k c x 16) memSym ++ ops (fin k c x 16), [])
  | .bin op x a b =>
    let (ca, ra) := src k c 16 a
    .ok (ops (ca ++ binOps k c op (dreg k c x 16) ra b ++ fin k c x 16), [])
  | .load w x a off =>
    .ok (memX k c mb a off ++ ops (.ldr (size w) (dreg k c x 16) (memAd k c mb w a off) :: fin k c x 16), [])
  | .store w a off b => .ok (memX k c mb a off ++ ops (storeOps k c w (memAd k c mb w a off) b), [])
  | .jmp l => (brOps k c).jmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) l
  | .jz o l =>
    if mb.jumps && Sel.jumpSilent fn.code pc l then .ok ([], []) else
    let (cc, rc) := src k c 16 o
    .ok (ops cc ++ [.fix .cond19 (.cbz true false rc 0) (.label l)], [])
  | .jcmp cs l => (brOps k c).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) cs l
  | .call g args d =>
    if mb.abi then (abiOps k c mb (farProg P) pl).callBlock k c g args d (Live.liveIn lvo g 0) P.funs[g]?
    else (calls k c mb (farProg P) pl).callBlock k c g args d
      (Live.callKeep lvo P i pc g d args) (Live.liveIn lvo g 0) P.funs[g]?
  | .ret => if mb.abi then abiRet k c mb (farProg P) P fn pl else (calls k c mb (farProg P) pl).retBlock k c fn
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

/-- The arm64 selector with `k` preserved and `c` caller-saved register locations and the live
sets `lvo`. With caller-saved locations a function returns at most four words, in `x0 … x3`,
which are no location's registers. -/
def selector (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (pl : Plat := {}) (ms : String := "")
    (P : Lin.Prog := default) : Sel.Selector arch where
  instr P i pc fn ins := selInstr k c mb lvo P i pc fn ins pl
  entry fn := abiEntry (leafRa pl fn) (Sel.frameW k c fn.frame) (if mb.abi then Sel.abiSaveList k P fn else [])
  fnOk fn := A64.fnOk fn && k ≤ 10 && c ≤ 14 && (c == 0 || fn.ret.length ≤ 4)
  extraFns := pl.extraFns ms
  extraBss := pl.extraBss

/-- The register classes of arm64 for the allocator. A call destroys every caller-saved
register, and an extern call destroys `x8` (caller-saved register 9), into which it loads the
system-call number, and `x0 … x2` (registers 10, 11, 12), its arguments and result. Linux system
calls preserve the other registers. The `i`-th result and the `i`-th system-call argument are in
`x_i`, caller-saved register `10 + i`, which the allocator tries first for such a value. -/
def cls (k c : Nat) (pins : Nat → List (Nat × Nat) := fun _ => []) : Alloc.Classes :=
  { k, c, pins, kill := fun
      | .call .. => (List.range c, [])
      | .ext .. => ([9, 10, 11, 12].filter (· < c), [])
      | _ => ([], [])
    resReg := fun i => if i < 4 then some (10 + i) else none
    argReg := fun i => if i < 3 then some (10 + i) else none }

/-- The check of the standard convention's arguments: every function's entry live set lies in
the caller-saved locations `[k, k + c)` and every call passes each location live at its
callee's entry. -/
def abiArgs (k c : Nat) (lvo : Option LiveSets) (P : Lin.Prog) : Bool :=
  Live.entryIn k c lvo && Live.argsOk lvo P

/-- The message of a refusal by `abiArgs`. -/
def abiArgsMsg : String :=
  "select: under the standard convention a function reads a location at entry that is no argument location or that a call does not pass"

/-- Selection with `k` preserved and `c` caller-saved register locations. With caller-saved
locations it refuses a program in which a location live after a call is a caller-saved one that
the call does not define (`Live.clobOk`). -/
def select (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Except String (Asm.Prog arch) :=
  if mb.abi ∧ abiArgs k c (Live.of P) P = false then .error abiArgsMsg
  else if c = 0 ∨ Live.clobOk (cls k c).across (Live.of P) P = true then
    Sel.select (selector k c mb (Live.of P) pl (fnSym P.main) P) P
  else .error "select: a caller-saved location is live across a call"

/-! ## Instruction counts -/

/-- The machine instructions of one Lin step, which the budget check counts. A call runs through
`bl` and the callee's entry, a `ret` includes the caller's result stores, and `exit` stops at its
`svc`. -/
def instrs (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (P : Lin.Prog) (i pc : Nat)
    (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) : Nat :=
  match ins with
  | .call g args d =>
    if mb.abi then
      match P.funs[g]?, (abiOps k c mb false pl).argLd k c 0 (Live.liveIn lvo g 0) (args.drop k) with
      | some gf, some al => ((abiOps k c mb false pl).callOps c d gf.ret.length al).length + 1 +
          (entryLen (Sel.frameW k c gf.frame) + min k gf.frame)
      | _, _ => 0
    else
    ((calls k c mb (farProg P) pl).callIs k c g (Sel.calleeFrame P g) args (Live.callKeep lvo P i pc g d args)
      (Live.liveIn lvo g 0)).length +
      entryLen (Sel.frameW k c (Sel.calleeFrame P g))
  | .ret => (match (if mb.abi then abiRet k c mb (farProg P) P fn pl
        else (calls k c mb (farProg P) pl).retBlock k c fn) with
      | .ok (b, _) => b.length | .error _ => 0) +
      Sel.CallOps.resFuel fn.ret.length + (if farProg P then 1 else 0)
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

/-- The counts at the live sets `lvo`, which the caller computes once as `Live.of P`. -/
def counts (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (pl : Plat := {}) : Sel.Counts :=
  ⟨fun P i pc fn ins => instrs k c mb lvo P i pc fn ins pl,
    fun P => (entryIs (leafRa pl (Sel.calleeFn P P.main)) (Sel.frameW k c (Sel.calleeFrame P P.main))).length +
      (if mb.abi then (((P.funs[P.main]?).map (Sel.abiSaveList k P)).getD []).length else 0)⟩

/-! ## Selection and counts in compiled code

`selInstr` and `instrs` look a callee up in the list of functions at every call, decide whether
the program has a far frame at every call and return, and compute the tick prefix after every
jump. The compiled selector and budget check instead read the callee, its frame, its returned
words and the tick prefixes from arrays built once per program and decide `farProg` once, and
`@[csimp]` lemmas prove them equal. -/

/-- `selInstr` with `far` for `farProg P`, the callee of a call and its save set taken from the
arrays `fs` of the functions, `frs` of their frames and `rls` of their returned words, and whether
a jump is silent from the tick prefixes `T`. -/
def selInstrArr (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool)
    (T : Array (Array Nat)) (fs : Array Lin.Fn) (frs rls : Array Nat) (P : Lin.Prog) (i pc : Nat)
    (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) :
    Except String (List arch.SInstr × List (String × List UInt8)) :=
  match ins with
  | .call g args d =>
    if mb.abi then (abiOps k c mb far pl).callBlock k c g args d (Live.liveIn lvo g 0) fs[g]?
    else (calls k c mb far pl).callBlock k c g args d
      (Live.keepCall lvo i pc (Lin.natAt frs i) d (Lin.natAt rls g) args) (Live.liveIn lvo g 0) fs[g]?
  | .ret => if mb.abi then abiRet k c mb far P fn pl else (calls k c mb far pl).retBlock k c fn
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then .ok ([], [])
      else selInstr k c { mb with jumps := false } lvo P i pc fn ins pl
    | none => selInstr k c mb lvo P i pc fn ins pl

theorem selInstrArr_eq (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) {P : Lin.Prog}
    {i : Nat} {fn : Lin.Fn} (hfn : P.funs[i]? = some fn) (pc : Nat) (ins : Lin.Instr) (pl : Plat := {}) :
    selInstrArr k c mb lvo (farProg P) (Sel.ticksOf P) P.funs.toArray P.frames P.retLens P i pc fn
      ins pl = selInstr k c mb lvo P i pc fn ins pl := by
  cases ins <;> simp [selInstrArr, selInstr, Sel.jumpLabel, Sel.jumpSilentAt_eq hfn,
    Live.callKeep, Sel.calleeFrame, retLen, Sel.BrOps.jmpBlock, Sel.BrOps.jcmpBlock] <;> rfl

/-- `select` with the selector of `selInstrArr` on arrays built once, which is what the compiled
code runs. -/
def selectFast (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) :=
  let lvo := Live.of P
  if mb.abi ∧ abiArgs k c lvo P = false then .error abiArgsMsg
  else if c = 0 ∨ Live.clobOk (cls k c).across lvo P = true then
    let far := farProg P
    let T := Sel.ticksOf P
    let fs := P.funs.toArray
    let frs := P.frames
    let rls := P.retLens
    Sel.select { selector k c mb lvo pl (fnSym P.main) P with
      instr := fun P i pc fn ins => selInstrArr k c mb lvo far T fs frs rls P i pc fn ins pl } P
  else .error "select: a caller-saved location is live across a call"

@[csimp] theorem select_eq_fast : @select = @selectFast := by
  funext k c P mb pl
  simp only [select, selectFast]
  congr 2
  exact Sel.select_congr (fun i fn hfn pc ins => (selInstrArr_eq k c mb _ hfn pc ins pl).symm) rfl rfl rfl rfl

/-- `instrs` with `far` for `farProg P`, the frames and returned words of a call's callee and
caller taken from the arrays `frs` and `rls`, and whether a jump is silent from the tick prefixes
`T`. -/
def instrsArr (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (far : Bool)
    (T : Array (Array Nat)) (frs rls : Array Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn)
    (ins : Lin.Instr) (pl : Plat := {}) : Nat :=
  match ins with
  | .call g args d =>
    if mb.abi then instrs k c mb lvo P i pc fn (.call g args d) pl
    else ((calls k c mb far pl).callIs k c g (Lin.natAt frs g) args
      (Live.keepCall lvo i pc (Lin.natAt frs i) d (Lin.natAt rls g) args) (Live.liveIn lvo g 0)).length +
      entryLen (Sel.frameW k c (Lin.natAt frs g))
  | .ret => (match (if mb.abi then abiRet k c mb far P fn pl else (calls k c mb far pl).retBlock k c fn) with
      | .ok (b, _) => b.length | .error _ => 0) +
      Sel.CallOps.resFuel fn.ret.length + (if far then 1 else 0)
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then 0 else instrs k c { mb with jumps := false } lvo P i pc fn ins pl
    | none => instrs k c mb lvo P i pc fn ins pl

theorem instrsArr_agreeP (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (P : Lin.Prog) (pl : Plat) :
    Sel.InsAgree (fun i pc fn ins => instrsArr k c mb lvo (farProg P) (Sel.ticksOf P) P.frames P.retLens P i pc fn ins pl)
      (fun i pc fn ins => instrs k c mb lvo P i pc fn ins pl) 0 P.funs := by
  intro i fn hfn pc ins
  rw [Nat.zero_add]
  cases ins <;> simp [instrsArr, instrs, Sel.jumpLabel, Sel.jumpSilentAt_eq hfn, Live.callKeep,
    Sel.calleeFrame, retLen] <;> intro h1 h2 <;> simp [h1] at h2

theorem instrsArr_agree (k c : Nat) (mb : Sel.Flags) (lvo : Option LiveSets) (P : Lin.Prog) :
    Sel.InsAgree (instrsArr k c mb lvo (farProg P) (Sel.ticksOf P) P.frames P.retLens P)
      (instrs k c mb lvo P) 0 P.funs :=
  instrsArr_agreeP k c mb lvo P {}

/-! ## The backend's selection -/

/-- The number of register locations `compile` uses on arm64 by default. -/
def kDefault : Nat := 6

/-- The number of caller-saved register locations `compile` uses on arm64 by default, all 14:
`x4 … x7, x10 … x14`, `x8` and `x0 … x3`. -/
def cDefault : Nat := 14

/-- The numbers of preserved and caller-saved register locations used for `P`, with the fallbacks
of `Sel.kcUsed`. -/
abbrev kcUsed (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Nat × Nat :=
  Sel.kcUsed (fun k c P mb => select k c P mb pl) k c P mb

/-- The arm64 selection that `compile` runs, which is `select` at `kcUsed k c P`. -/
abbrev selectFb (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) :=
  Sel.selectFb (fun k c P mb => select k c P mb pl) k c P mb

/-- The budget check at the counts of `kcUsed k c P` and the cost model `costModel`, which is
`A64.costModel` on Linux. -/
def budgetOk (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) (costModel : CostModel := A64.costModel) :
    Bool :=
  let C := counts (kcUsed k c P mb pl).1 (kcUsed k c P mb pl).2 mb (Live.of P) pl
  Sel.budgetOk C costModel P (Sel.potential C costModel P).get

/-- `selectFb` together with `kcUsed`, with each selection run once. -/
abbrev selKc (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) × (Nat × Nat) :=
  Sel.selKc (fun k c P mb => select k c P mb pl) k c P mb

theorem selKc_eq (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags) (pl : Plat := {}) :
    selKc k c P mb pl = (selectFb k c P mb pl, kcUsed k c P mb pl) :=
  Sel.selKc_eq (fun k c P mb => select k c P mb pl) k c P mb

theorem kcUsed_le (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags) (pl : Plat := {}) :
    (kcUsed k c P mb pl).1 ≤ k ∧ (kcUsed k c P mb pl).2 ≤ c :=
  Sel.kcUsed_le (fun k c P mb => select k c P mb pl) k c P mb

theorem kcUsed_of_ok {k c : Nat} {P : Lin.Prog} {mb : Sel.Flags} {pl : Plat} (h : (select k c P mb pl).isOk = true) :
    kcUsed k c P mb pl = (k, c) := Sel.kcUsed_of_ok (fun k c P mb => select k c P mb pl) h

/-- The budget check at the register locations `kc`, with the counts of `instrsArr` on arrays built
once. -/
def budgetAt (kc : Nat × Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) (costModel : CostModel := A64.costModel) :
    Bool :=
  let frs := P.frames
  let lvo := Live.of P
  let far := farProg P
  let T := Sel.ticksOf P
  let rls := P.retLens
  let ins := fun i pc fn x => instrsArr kc.1 kc.2 mb lvo far T frs rls P i pc fn x pl
  let rl := Lin.natAt P.retLens
  let N := (Sel.potentialOf ins rl costModel P.funs).get
  (match N P.main 0 with
   | some v => decide ((((counts kc.1 kc.2 mb lvo pl).entry P : Nat) : Int) + v ≤ 0)
   | none => false) && Sel.funsOk ins rl costModel N 0 P.funs

/-- `budgetOk` through `budgetAt`, which is what the compiled code runs. -/
def budgetOkFast (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) (costModel : CostModel := A64.costModel) :
    Bool :=
  budgetAt (kcUsed k c P mb pl) P mb pl costModel

@[csimp] theorem budgetOk_eq_fast : @budgetOk = @budgetOkFast := by
  funext k c P mb pl costModel
  have h := instrsArr_agreeP (kcUsed k c P mb pl).1 (kcUsed k c P mb pl).2 mb (Live.of P) P pl
  simp only [budgetOk, budgetOkFast, budgetAt, Sel.budgetOk, Sel.potential, counts,
    natAt_retLens_eq, Sel.potentialOf_congr h, Sel.funsOk_congr h]
  rfl

end Millipede.RegAlloc.A64Reg
