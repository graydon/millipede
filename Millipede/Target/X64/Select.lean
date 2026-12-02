module

public import Millipede.Compile.Asm
public import Millipede.RegAlloc.Live
public import Millipede.Compile.Lin
public import Millipede.Target.X64.Isa
public import Millipede.Target.SelDriver
public import Millipede.Target.CallArgs
public import Millipede.Target.SelCode
public import Millipede.Target.SelMem
public import Millipede.Target.SelAbi

@[expose] public section

/-!
# Instruction selection for x64

`select k c` translates a Lin program into an x64 Asm program with `k ≤ 6` preserved and `c ≤ 3`
caller-saved register locations. After register allocation, location `x < k` of every frame is the
register `preg x`, one of `rbx rbp r12 r13 r14 r15`, location `k + i` for `i < c` is `r8`, `r9` or
`r10` (`loc`), and every other location is its frame slot, so `k = c = 0` keeps every location on
the stack. A call destroys the caller-saved registers, so `select` refuses a program in which a
caller-saved location is live after a call that does not define it. Each Lin instruction becomes a
fixed block of instructions. An operand in a register location is used in place and any other
operand is loaded into a scratch register, while a result for a register location is computed into
its register and any other result is stored to its slot.

## The symbolic layer

An `SI` is an x64 instruction or one that names a reference, which is a `jmp`, `jcc` or `call`
with a rel32 field, or a `lea d, [rip + ref]` with a disp32 field. Every code and data reference
is relative to the instruction pointer, so the generated code is position-independent.
`rel32 target next` is the signed 32-bit distance, or `none` when the target is out of reach, in
which case the assembler refuses the program.

## The internal calling convention

A function with a Lin frame of `F` words starts with `sub rsp, 8F`, after which slot `x` is the
word at `[rsp + 8x]`. The return address is just above the frame at `[rsp + 8F]`, and the
caller's frame is above that.

To call `g` with a frame of `G` words, the caller first saves its registers `preg x` for
`x < min k G` into `g`'s frame words `x`, which `g` does not use because those locations are its
registers. It then writes the other words of the callee frame, the argument words followed by
zeros, at `[rsp - 8 - 8G + 8j]`, which is where `g`'s slot `j` will be once `call` has pushed
the return address and `g` has run `sub rsp, 8G`. Then it loads the register arguments directly
into `preg j`, reading an argument whose register was already overwritten back from its save
word. The arguments for `g`'s caller-saved locations come last: those held in caller-saved
registers by a parallel move through `rax` (`Sel.CallOps.cSeq`), the others after it. Then
it runs `call g`. Of `g`'s locations it writes only those live at `g`'s entry; the
others `g` writes before it reads them.

`ret` loads the returned words into `rax rcx rdx rsi rdi r8 r9 r10`, at most 8 of them and
at most 5 with caller-saved locations, restores
`preg x` for `x < min k F` from its frame words, and runs `add rsp, 8F; ret`. Back in the caller,
the block copies or stores the returned words into their locations. So the location registers
are saved through the callee's frame words, and frames do not grow. Selected code writes
`rbx rbp r12 … r15` only as locations. The scratch registers are `rax`, `r10` and `r11`. `syscall`
overwrites `rcx` and `r11`, a shift writes the count into `rcx`, and division writes `rdx`, so the
allocator treats an extern call as destroying location `rcx`, a shift as destroying it unless it
is the shift's destination, and a division as destroying `rdx`.

## Primitives

`binR d n m` computes `n op m` into `d`. The operations `add sub and or xor mul` use the
two-operand forms `op d, m`, preceded by `mov d, n` unless `d` is `n`. For a commuting operation
with `d = m` the form is `op d, n`, and `sub` with `d = m` goes through `rax`. A shift moves `m`
into `rcx` and shifts `d` by `cl`, which x64 masks to 6 bits as Lin takes the count modulo 64,
or shifts a copy in `rax` when `n` or `d` is `rcx`. A
comparison is `cmp n, m`, `setCC d8` and `movzx d, d8`.

x64's `div` faults on a zero divisor, so division is guarded without branches on `rax` and `r10`.
For `x / y` the code computes `y' := y ||| (y = 0)` and `x' := x * (y ≠ 0)` and divides `x'` by
`y'`, so that `x / 0 = 0`. For `x % y` it computes `q := x / y'` and the result `x - q * y`, so
that `x % 0 = x`. `rdx` is cleared before `div`, so the quotient always fits.

## Externs

The externs are Linux system calls. `exit(code)` is `rdi := code; rax := 60; syscall`. For
`write(fd, bytes)` the constant bytes become a read-only data item, and the code is
`rdi := fd; lea rsi, [rip + item]; rdx := length; rax := 1; syscall`. The result in `rax` goes to
the destination location. `read(fd, buf, 1)` uses the destination slot as its one-byte buffer
and refuses a register location: it clears the slot, calls `read` with `rax := 0` and `rsi`
pointing at the slot, and computes the call's value without branches, which is the byte read
when the result is 1 and `2^64 - 1` otherwise. `write` from a buffer in the data region and
`read` into one pass `rsi := p` and the length. Other externs are refused.

A platform `Plat` says how the selected code makes a system call: the code `trap` in place of
`syscall`, which runs for `sysSteps` machine steps, and the functions and zero regions added to
every program. Linux is the default platform, on which every selection is as described above.

`X64.linux` is the matching ABI model, with the number in `rax`, the arguments in `rdi rsi rdx`
and the result in `rax`. It produces exactly the `Call` records that Lin and the source produce.

## Memory

A Lin program's data region of `M` bytes becomes a zero-initialised writable region `mp_mem` of
`M` bytes, and Lin runs with its data region at the address of `mp_mem`, so a Lin address is the
machine address itself. `main` starts with `base x`, which is `lea x, [rip + mp_mem]`. With the
option `mb` (`Options.memBase`) and `off < 2^31`, a `load w x a off` runs `mov d, [a + off]` or
`movzx d, byte [a + off]` into the result's register, after `rax := a` when `a` is in no
register (`memX`, `memM`). Otherwise it computes `rax := a + off` with the operand,
`movabs r10, off` and `add`, and accesses `[rax]` (`memAddrR`). A `store w a off b` computes the
same address and stores `b` or its low byte from its register. The option `mb` reserves `r15`,
which is no location's register and which no load writes, so at most five preserved locations
remain.

## Refusals

`select` refuses with an error a Lin `load` or `store` without a data region, an unknown extern,
a frame of `2^24` words or more, more than 8 returned words, six preserved locations with the
option `mb`, a constant buffer of `2^32` bytes or
more, a call to a missing function, a call with more arguments than the callee's frame, `k > 6`,
`c > 3`, more than 5 returned words with `c > 0`, a caller-saved location live across a call, and
a one-byte `read` into a register location. On a refusal `selectFb` selects again with `(k, 0)` and
then with slot locations only (`kcUsed`).

## Resource hooks

`X64.frameModel` charges an activation with `w` slots `8(w + 2)` bytes: its frame, its return
address and the word that may pad its frame so that `rsp` is a multiple of 16 at every call.
`X64.costModel` is the x64 cost model, and `compile` checks that the selected code fits it.

See doc/design/compiler.md.
-/

namespace Millipede.X64

open Flat (Operand BinOp ExtArg)

/-- x64 instructions with symbolic references. -/
inductive SI where
  /-- A plain instruction. -/
  | op (i : Instr)
  /-- `jmp rel32` to a reference. -/
  | jmp (r : Asm.Ref)
  /-- `jCC rel32` to a reference. -/
  | jcc (c : Cond) (r : Asm.Ref)
  /-- `call rel32` to a reference. -/
  | call (r : Asm.Ref)
  /-- `lea d, [rip + disp32]` of a reference. -/
  | lea (d : Reg) (r : Asm.Ref)
deriving DecidableEq, Repr, Inhabited

/-- The signed 32-bit displacement from `next` to `target`, if it is in reach. -/
def rel32 (target next : UInt64) : Option UInt32 :=
  let v : Int := (target.toNat : Int) - (next.toNat : Int)
  if -2147483648 ≤ v ∧ v < 2147483648 then some (UInt32.ofInt v) else none

/-- The encoded size of a symbolic instruction, which is fixed because rel32 and disp32 fields
have a fixed width. -/
def SI.size : SI → Nat
  | .op i => (encode i).length
  | .jmp _ => 5
  | .jcc _ _ => 6
  | .call _ => 5
  | .lea d _ => (encode (.lea d (.rip 0))).length

/-- Resolves a symbolic instruction placed at `a`. -/
def SI.resolve (refAddr : Asm.Ref → Option UInt64) (a : UInt64) : SI → Option Instr
  | .op i => some i
  | .jmp r => (refAddr r).bind fun t => (rel32 t (a + 5)).map .jmp
  | .jcc c r => (refAddr r).bind fun t => (rel32 t (a + 6)).map (.jcc c)
  | .call r => (refAddr r).bind fun t => (rel32 t (a + 5)).map .call
  | .lea d r => (refAddr r).bind fun t =>
      (rel32 t (a + UInt64.ofNat (encode (.lea d (.rip 0))).length)).map fun x => .lea d (.rip x)

/-- The x64 symbolic layer. -/
abbrev arch : Asm.Arch where
  isa := isa
  SInstr := SI
  size := SI.size
  resolve := SI.resolve

/-! ## The Linux system-call ABI -/

/-- The Linux x64 process and system-call model. Pages are 4 KiB, the stack is below
`2^47 - 2^12`, and the numbers are 60 for `exit`, 1 for `write` and 0 for `read`, with the number
in `rax`, the arguments in `rdi rsi rdx` and the result in `rax`. `read` writes the bytes the
oracle supplies, at most `rdx` of them, from `rsi` on. At entry every register but `rsp` is 0. -/
def linux : Abi isa where
  pageBits := 12
  stackTop := 0x7ffffffff000
  stackAlign := 16
  entryRegs entry sp := ⟨fun r => if r = .rsp then sp else 0, entry, ⟨false, false, false, false⟩⟩
  sysCall s :=
    let r : Regs := s.regs
    if r.gpr .rax = 60 then some (⟨"exit", [r.gpr .rdi], [], []⟩, true)
    else if r.gpr .rax = 1 then
      (s.mem.read (r.gpr .rsi) (r.gpr .rdx).toNat).map fun bs =>
        (⟨"write", [r.gpr .rdi], [bs], []⟩, false)
    else if r.gpr .rax = 0 then some (⟨"read", [r.gpr .rdi], [], [(r.gpr .rdx).toNat]⟩, false)
    else none
  sysOut s := if s.regs.gpr .rax = 0 then [s.regs.gpr .rsi] else []
  sysRet v r := r.set .rax v

/-! ## Resource hooks -/

/-- The x64 frame model charges `w` slots, the return address and one word of padding, 8 bytes
each. The padding lets the standard convention round a frame so that `rsp` is a multiple of 16
at every call. -/
def frameModel : FrameModel := ⟨fun w => 8 * (w + 2), fun h => by omega⟩

/-- The x64 cost model, which charges machine instructions per Core construct. `compile` checks
that the selected program is covered, with a potential carrying credit from one construct to the
next within a reactor step, and refuses it otherwise. Each weight is the most instructions the
selected code of its construct takes, in any register-allocation setting `compile` offers
(allocation off is the dearest: every Lin slot is a frame word and every Lin load or store of the
data region is 7 instructions, the address being offset, add, `lea` of the region, add). The
counts come from the selectors and from scripts/agent/kappa.lean's programs (doc/phases/kappa-install.md);
the weights fitted from those programs carry a margin of 10%, rounded up.

* `word` 32: one iteration of the loop that fills or copies a value of 64 bytes or more, 8 bytes
  per iteration (element address 4, load 7, store 7, counter step 4, back jump 1, test 6,
  branch 3). A straight copy of a word, a load and a store, takes at most 14.
* `iter` 64: a loop's per-iteration code with its counter and condition flag in memory: counter
  step 18, back jump 1, counter test 13 and its branch 3, the counter's copy into its variable 14,
  the flag's load 7 and its branches 8.
* `loop` 16: entering a loop, its accumulator and counter set-up and the first test (14).
* `prim` 36: a primitive whose two operands are read through references, two loads each, and its
  operation (32). `div` 46: the same with the remainder's sequence, which guards against a zero
  divisor, 10 instructions where an addition takes 1 (41), so that `div` is never below `prim`.
* `mem` 28 and `place` 5: a read, assignment, `put`, `take` or guard (25), plus 4 for each place
  selector.
* `ref` 40: a borrow or one reference argument, the place's address and its store (36). It is
  independent of the size of the referenced value.
* `call` 15: a call's sequence beyond its words and references (13). `ext` 18: an extern call's
  argument loads, system call and result store (16).
* `ite` 11: the condition's load and branch and the arm's join jump (10). `ctor` 14: the tag and
  payload stores of a constructor that leaves a loop early (12). `atom` 10: 8 is the least value at
  which every program of scripts/agent/kappa.lean passes under the standard convention, plus 25%. `let_` 4: the
  reactor loop's test when a step begins with a `let` (3). `match_` 0: its tag test and branch
  are paid by the word charge of the scrutinee it copies. -/
def costModel : CostModel where
  atom := 10
  let_ := 4
  ite := 11
  prim := 36
  div := 46
  loop := 16
  iter := 64
  call := 15
  ctor := 14
  match_ := 0
  ext := 18
  word := 32
  place := 5
  mem := 28
  ref := 40

/-! ## Selection -/

/- The symbols `mp_f<i>`, `mp_d<i>_<pc>` and `mp_mem` are shared with arm64. -/
export Sel (fnSym dataSym memSym padArgs isC cArgs)
/-- The memory operand of frame slot `x`: `[rsp + 8x]`. -/
def slotMem (x : Nat) : Mem := .base .rsp (UInt32.ofNat (8 * x))

/-- Plain instructions as symbolic ones. -/
def ops (is : List Instr) : List SI := is.map .op

/-- The largest number of register locations, one for each of `rbx rbp r12 r13 r14 r15`. -/
def maxK : Nat := 6

/-- The register of register location `x < maxK`. -/
def preg : Nat → Reg
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | _ => .r15

/-- The largest number of caller-saved register locations, one for each of `r8 r9 rcx rdi rsi
rdx`. -/
def maxC : Nat := 6

/-- The register of caller-saved location `k + i`, for `i < maxC`: `r8`, `r9`, then the
registers with a fixed role at some instructions, `rcx` (the shift count, which `syscall`
overwrites), `rdi`, `rsi` and `rdx` (system-call arguments, division and remainder, returned
words 4, 3 and 2). The six are the System V argument registers. -/
def creg : Nat → Reg
  | 0 => .r8
  | 1 => .r9
  | 2 => .rcx
  | 3 => .rdi
  | 4 => .rsi
  | _ => .rdx

/-- The register of location `x < k + c`: `preg x` below `k`, a caller-saved register above. -/
def loc (k x : Nat) : Reg := if x < k then preg x else creg (x - k)

/-- With `k` preserved register locations, the selected code may write register `r` when `r` is
not `rsp` and not a preserved register `preg y` with `k ≤ y`, which holds no location, so that a
caller's values in those registers survive a call. -/
def Free (k : Nat) (r : Reg) : Prop := r ≠ .rsp ∧ ∀ y, k ≤ y → y < maxK → r ≠ preg y

/-- The instruction loading a slot or an immediate operand into `r`, where slot `y` is the frame
word `y - c`. -/
def ldI (c : Nat) (r : Reg) : Operand → Instr
  | .slot y => .load r (slotMem (y - c))
  | .imm w => .movRI r w

/-- Puts an operand in some register, and returns the code and the register. A register
location is used in place, and any other operand is loaded into `r`. -/
def src (k c : Nat) (r : Reg) : Operand → List Instr × Reg
  | .slot y => if y < k + c then ([], loc k y) else ([ldI c r (.slot y)], r)
  | o => ([ldI c r o], r)

/-- Puts an operand into register `r`. A register location is copied, with no code when its
register is `r`. -/
def ldTo (k c : Nat) (r : Reg) : Operand → List Instr
  | .slot y =>
    if y < k + c then (if loc k y = r then [] else [.movRR r (loc k y)]) else [ldI c r (.slot y)]
  | o => [ldI c r o]

/-- Puts register `r` into location `x`, by a copy into its register or a store into its
slot. -/
def stTo (k c x : Nat) (r : Reg) : List Instr :=
  if x < k + c then (if loc k x = r then [] else [.movRR (loc k x) r])
  else [.store (slotMem (x - c)) r]

/-- The register a result for location `x` is computed in, which is `rax` for a slot. -/
def dreg (k c x : Nat) : Reg := if x < k + c then loc k x else .rax

/-- The code after computing into `dreg k x`, which is nothing for a register location and the
store of `r` into slot `x` otherwise. -/
def fin (k c x : Nat) (r : Reg) : List Instr :=
  if x < k + c then [] else [.store (slotMem (x - c)) r]

/-- The code of a binary Lin operation with the first operand in `rax` and the second in `r10`,
and the register that holds the result. -/
def binCode : BinOp → List Instr × Reg
  | .add => ([.aluRR .add .rax .r10], .rax)
  | .sub => ([.aluRR .sub .rax .r10], .rax)
  | .mul => ([.imul .rax .r10], .rax)
  | .band => ([.aluRR .and .rax .r10], .rax)
  | .bor => ([.aluRR .or .rax .r10], .rax)
  | .bxor => ([.aluRR .xor .rax .r10], .rax)
  | .shl => ([.movRR .rcx .r10, .shiftCL .shl .rax], .rax)
  | .shr => ([.movRR .rcx .r10, .shiftCL .shr .rax], .rax)
  | .eq => ([.aluRR .cmp .rax .r10, .setcc .e .rax, .movzx .rax .rax], .rax)
  | .ne => ([.aluRR .cmp .rax .r10, .setcc .ne .rax, .movzx .rax .rax], .rax)
  | .ult => ([.aluRR .cmp .rax .r10, .setcc .b .rax, .movzx .rax .rax], .rax)
  | .ule => ([.aluRR .cmp .rax .r10, .setcc .be .rax, .movzx .rax .rax], .rax)
  | .udiv => ([.aluRI .cmp .r10 0, .setcc .e .rdx, .movzx .rdx .rdx, .aluRR .or .r10 .rdx,
      .aluRI .xor .rdx 1, .imul .rax .rdx, .aluRR .xor .rdx .rdx, .div .r10], .rax)
  | .umod => ([.movRR .rsi .rax, .movRR .rdi .r10, .aluRI .cmp .r10 0, .setcc .e .rdx,
      .movzx .rdx .rdx, .aluRR .or .r10 .rdx, .aluRR .xor .rdx .rdx, .div .r10,
      .imul .rax .rdi, .aluRR .sub .rsi .rax], .rsi)

/-- `d := n op m` with a two-operand form `f d s`, which computes `d := d op s`, where `comm`
says that `op` commutes. It is one instruction when `d` is `n`, or `m` for a commuting `op`, and
otherwise copies `n` into `d` first, going through `rax` when `d` is `m`. -/
def alu2 (comm : Bool) (f : Reg → Reg → Instr) (d n m : Reg) : List Instr :=
  if d = n then [f d m]
  else if d = m then (if comm then [f d n] else [.movRR .rax n, f .rax m, .movRR d .rax])
  else [.movRR d n, f d m]

/-- `d := n shift m`, which moves the count into `rcx`, since x64 shifts by `cl`. It shifts `d`
in place, after `mov d, n` unless `d` is `n`, except when moving the count would overwrite `n`
or `d` is `rcx`: then it shifts a copy of `n` in `rax` and copies the result into `d`. -/
def shiftR (op : Shift) (d n m : Reg) : List Instr :=
  if n = .rcx ∧ m ≠ .rcx ∨ d = .rcx then
    (if n = .rax then [] else [.movRR .rax n]) ++ (if m = .rcx then [] else [.movRR .rcx m]) ++
      .shiftCL op .rax :: (if d = .rax then [] else [.movRR d .rax])
  else (if m = .rcx then [] else [.movRR .rcx m]) ++ (if d = n then [] else [.movRR d n]) ++
    [.shiftCL op d]

/-- Sets `d` to 1 when `n c m` holds and to 0 otherwise, by `cmp`, `setcc` and `movzx`. -/
def cmpR (c : Cond) (d n m : Reg) : List Instr := [.aluRR .cmp n m, .setcc c d, .movzx d d]

/-- Division and remainder move the operands into `rax` and `r10`, run `binCode` and copy the
result into `d`, except that it stays in `binCode`'s register when `d` is `rax`. -/
def divR (op : BinOp) (d n m : Reg) : List Instr :=
  (if n = .rax then [] else [.movRR .rax n]) ++ (if m = .r10 then [] else [.movRR .r10 m]) ++
    (binCode op).1 ++ (if d = .rax then [] else [.movRR d (binCode op).2])

/-- A binary operation on registers, which puts `n op m` into `binRes op d`. That register is
`d`, except `rsi` for a remainder into `rax`. It needs `n ≠ r10` and `m ≠ rax`, because the
operands of divisions are moved into `rax` and `r10`. A shift also writes `rcx`. -/
def binR (d n m : Reg) : BinOp → List Instr
  | .add => alu2 true (.aluRR .add) d n m
  | .sub => alu2 false (.aluRR .sub) d n m
  | .mul => alu2 true .imul d n m
  | .band => alu2 true (.aluRR .and) d n m
  | .bor => alu2 true (.aluRR .or) d n m
  | .bxor => alu2 true (.aluRR .xor) d n m
  | .shl => shiftR .shl d n m
  | .shr => shiftR .shr d n m
  | .eq => cmpR .e d n m
  | .ne => cmpR .ne d n m
  | .ult => cmpR .b d n m
  | .ule => cmpR .be d n m
  | .udiv => divR .udiv d n m
  | .umod => divR .umod d n m

/-- The register `binR d n m op` leaves its result in. -/
def binRes (op : BinOp) (d : Reg) : Reg := if d = .rax then (binCode op).2 else d

/-- A load of width `w` from `m` into `d`, zero-extended for `w8`. -/
def ldWR : Flat.Width → Reg → Mem → Instr
  | .w8, d, m => .load8 d m
  | .w64, d, m => .load d m

/-- A store of width `w` of `r` to `m`, of its low byte for `w8`. -/
def stWR : Flat.Width → Reg → Mem → Instr
  | .w8, r, m => .store8 m r
  | .w64, r, m => .store m r

/-- Whether `v` is the sign extension of its low 32 bits, so that an instruction's 32-bit
immediate can stand for it. -/
def fitsI32 (v : UInt64) : Bool := sext32 v.toUInt32 == v

/-- `d := n op imm`: `mov d, n` unless `d` is `n`, then `op d, imm32`. -/
def aluI (op : Alu) (d n : Reg) (i : UInt32) : List Instr :=
  (if d = n then [] else [.movRR d n]) ++ [.aluRI op d i]

/-- `d := (n c imm)`: `cmp n, imm32`, `setcc`, `movzx`. -/
def cmpI (c : Cond) (d n : Reg) (i : UInt32) : List Instr := [.aluRI .cmp n i, .setcc c d, .movzx d d]

/-- `d := n shift w` for a constant count `w`: `mov rcx, w` and `shiftR`, after copying `n` into
`rax` when `n` is `rcx`. -/
def shiftI (op : Shift) (d n : Reg) (w : UInt64) : List Instr :=
  (if n = .rcx then [.movRR .rax .rcx] else []) ++ [.movRI .rcx w] ++
    shiftR op d (if n = .rcx then .rax else n) .rcx

/-- The immediate form of `d := n op w`, with the option `mb`, for `w` a sign-extended 32-bit
value: an addition into another register by `lea d, [n + imm32]`; `add sub and or xor` by
`op d, imm32` after `mov d, n` unless `d` is `n`; a comparison by `cmp n, imm32`, `setcc` and
`movzx`; a multiplication by 1 and an addition of 0 are copies; a shift is `shiftI`. -/
def binImm (mb : Bool) (op : BinOp) (d n : Reg) (w : UInt64) : Option (List Instr) :=
  if mb && fitsI32 w then
    match op with
    | .add => some (if w = 0 then [.movRR d n] else if d = n then aluI .add d n w.toUInt32
        else [.lea d (.base n w.toUInt32)])
    | .sub => some (aluI .sub d n w.toUInt32)
    | .band => some (aluI .and d n w.toUInt32)
    | .bor => some (aluI .or d n w.toUInt32)
    | .bxor => some (aluI .xor d n w.toUInt32)
    | .eq => some (cmpI .e d n w.toUInt32)
    | .ne => some (cmpI .ne d n w.toUInt32)
    | .ult => some (cmpI .b d n w.toUInt32)
    | .ule => some (cmpI .be d n w.toUInt32)
    | .mul => if w = 1 then some [.movRR d n] else none
    | .shl => some (shiftI .shl d n w)
    | .shr => some (shiftI .shr d n w)
    | _ => none
  else none

/-- The code of `d := n op b` with `n` in a register: the immediate form, else `b` in a register
and `binR`. -/
def binCodeB (k c : Nat) (mb : Bool) (op : BinOp) (d n : Reg) (b : Operand) : List Instr :=
  let reg := (src k c .r10 b).1 ++ binR d n (src k c .r10 b).2 op
  match b with
  | .imm w => (binImm mb op d n w).getD reg
  | _ => reg

/-- The condition under which `n op m` holds after `cmp n, m`, for the comparisons `eq`, `ne`,
`ult` and `ule`, and under which `m op n` holds when `swap`. -/
def brCond (swap : Bool) : BinOp → Option Cond
  | .eq => some .e
  | .ne => some .ne
  | .ult => some (if swap then .a else .b)
  | .ule => some (if swap then .ae else .be)
  | _ => none

/-- The condition that holds exactly when `c` does not, for the conditions of `brCond`. -/
def Cond.not : Cond → Cond
  | .e => .ne | .ne => .e | .b => .ae | .ae => .b | .be => .a | .a => .be | c => c

/-- x64's jumps and branches: a comparison is `cmp` with a sign-extended 32-bit immediate or with
a register, and the branch is the `jcc` on the opposite of its condition. -/
def brOps (k c : Nat) : Sel.BrOps arch Reg where
  r0 := .rax
  r1 := .r10
  op := .op
  src := src k c
  cmpI swap op r w :=
    if fitsI32 w then (brCond swap op).map fun _ => [.aluRI .cmp r w.toUInt32] else none
  cmpR swap op r r' := (brCond swap op).map fun _ => [.aluRR .cmp r r']
  br swap op _ _ l := [.jcc ((brCond swap op).getD .e).not (.label l)]
  jmp l := .jmp (.label l)

/-- Puts the address `a + off` into `rax` by `rax := a; r10 := off; rax += r10`, or by
`add rax, off` for a sign-extended 32-bit `off` with the option `mb`. Every step wraps, as Lin's
address arithmetic does. -/
def memAddrR (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : List SI :=
  ops ((src k c .rax a).1 ++ binCodeB k c mb .add .rax (src k c .rax a).2 (.imm off))

/-- Whether a `load` or `store` of `a + off` uses the displacement form: with the option `mb` on
and `off` below `2^31`, so that it is its own sign extension as a 32-bit displacement. -/
def disp (mb : Bool) (off : UInt64) : Bool := mb && decide (off.toNat < 2 ^ 31)

/-- The address code of a `load` or `store` of `a + off`. With the displacement form it is
`rax := a`, nothing for a register location, and the access is `[a + off]` (`memM`);
otherwise it is `memAddrR`, and the access is `[rax]`. -/
def memX (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : List SI :=
  if disp mb off then ops (src k c .rax a).1
  else memAddrR k c mb a off

/-- The register that holds the Lin address `a` of a data access after `memX`: `a`'s register,
or `rax`. -/
def ixR (k c : Nat) (a : Operand) : Reg := (src k c .rax a).2

/-- The memory operand of a `load` or `store` of `a + off` after `memX`: `[a + off]` with the
displacement form, else `[rax]`. -/
def memM (k c : Nat) (mb : Bool) (a : Operand) (off : UInt64) : Mem :=
  if disp mb off then .base (ixR k c a) (UInt32.ofNat off.toNat)
  else .base .rax 0

/-- The immediate form of a store of `v` of width `w` to `a + off` after `memX`, with the option
`mb` and the displacement form: `mov qword [m], imm32` when `v` is a sign-extended 32-bit value,
`mov byte [m], imm8` for a byte. -/
def stImm (k c : Nat) (mb : Bool) (w : Flat.Width) (v : UInt64) (a : Operand) (off : UInt64) :
    Option (List Instr) :=
  if disp mb off then
    match w with
    | .w8 => some [.store8I (memM k c mb a off) v.toUInt8]
    | .w64 => if fitsI32 v then some [.storeI (memM k c mb a off) v.toUInt32] else none
  else none

/-- The code of a store of `b` after `memX`: the immediate form, else `b` in a register and a
store of it. -/
def storeCode (k c : Nat) (mb : Bool) (w : Flat.Width) (a : Operand) (off : UInt64) (b : Operand) :
    List Instr :=
  let reg := (src k c .r10 b).1 ++ [stWR w (src k c .r10 b).2 (memM k c mb a off)]
  match b with
  | .imm v => (stImm k c mb w v a off).getD reg
  | _ => reg

/-- The registers that carry returned words, in order. There are 8 of them, and they leave
`rbx rbp r12 … r15` free for register locations. -/
def retRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10]

/-- The register of returned word `i`. -/
def retReg (i : Nat) : Reg := retRegs.getD i .rax

/-- `[rsp - n]`. -/
def belowMem (n : Nat) : Mem := .base .rsp (0 - UInt32.ofNat n)

/-- Word `x` of the frame of a callee of `G` slots, addressed before the call as
`[rsp - 8 - 8G + 8x]`, because `call` pushes the return address and the callee's entry moves
`rsp` down `G` words. -/
def calleeMem (G x : Nat) : Mem := belowMem (8 * (G - x) + 8)

/-- The return sequence of a function whose frame has `W` words: `add rsp, 8W; ret`. -/
def retTail (W : Nat) : List Instr := [.aluRI .add .rsp (UInt32.ofNat (8 * W)), .ret]

/-- The code of `read(fd, buf, 1)` into slot `x` after `rdi := fd`, where the buffer is slot `x`
itself. It sets `rax` to 0, the number of `read`, clears the slot, and sets `rsi := &slot` and
`rdx := 1`. -/
def rdPre (x : Nat) : List Instr :=
  [.movRI .rax 0, .store (slotMem x) .rax, .lea .rsi (slotMem x), .movRI .rdx 1]

/-- The code after the `read` system call, which computes the call's value. It loads the slot,
the byte read or 0, into `r10`, sets `rax := (result ≠ 1)` and `rdx := 0 - rax`, which is all ones
or zero, and ORs `rdx` into `r10`. -/
def rdFix (x : Nat) : List Instr :=
  [.load .r10 (slotMem x), .aluRI .cmp .rax 1, .setcc .ne .rax, .movzx .rax .rax,
    .movRI .rdx 0, .aluRR .sub .rdx .rax, .aluRR .or .r10 .rdx]

/-- A place a parallel move reads or writes: a register, or an operand in no register. -/
abbrev Place := Sel.Place Reg

/-- The place of operand `o`: its register for a register location. -/
abbrev place (k c : Nat) : Operand → Place := Sel.place (loc k) (k + c)

/-- The code of one move into a register: a copy, or a load of a slot or an immediate. -/
def emit (k c : Nat) : Place × Place → List Instr
  | (.inl d, .inl r) => [.movRR d r]
  | (.inl d, .inr o) => ldTo k c d o
  | (.inr _, _) => []

/-- The moves of a `write` or `read` of a buffer: `rsi := rax` (the address), `rdi := fd`,
`rdx := l` and `rax` to the number, as one parallel move. -/
abbrev memMoves (k c : Nat) (nr : UInt64) (a l : Operand) : List (Place × Place) :=
  [(.inl .rsi, .inl .rax), (.inl .rdi, place k c a), (.inl .rdx, place k c l),
    (.inl .rax, .inr (.imm nr))]

/-- The moves of a `write` or `read` of the `l` bytes at the address in `rax`, the moves of
`memMoves` sequentialised through `r10`, which run before the system call. -/
def memTail (k c : Nat) (nr : UInt64) (a l : Operand) : Option (List Instr) :=
  (Sel.PMove.seq (.inl .r10) 9 (memMoves k c nr a l)).map fun ms => ms.flatMap (emit k c)

/-- The caller-saved registers with a fixed role, `rcx rdi rsi rdx`: a shift writes `rcx`,
`syscall` overwrites it and reads its arguments from the other three, and the remainder writes
those three. -/
def fixRegs : List Reg := [.rcx, .rdi, .rsi, .rdx]

/-- The registers `binR op` writes besides its destination and the scratch registers: `rcx` for a
shift, `rdx` for a division, `rdi rsi rdx` for a remainder. -/
def binKill : BinOp → List Reg
  | .shl => [.rcx]
  | .shr => [.rcx]
  | .udiv => [.rdx]
  | .umod => [.rdi, .rsi, .rdx]
  | _ => []

/-- The Linux system-call argument registers. -/
def sysArg : Nat → Reg
  | 0 => .rdi
  | 1 => .rsi
  | _ => .rdx

/-- How a platform makes system calls and what it adds to every program. `trap` is the code of a
system call, which runs for at most `sysSteps` machine steps, or `exitSteps` for `exit`, with the
Linux call number in `rax` and the arguments in `rdi`, `rsi` and `rdx`, and which may move `rsp`
down by up to `sysWin` bytes and write those bytes. It reports a call as the Linux model does for
the oracles of `oracleOk` and the lengths of `lenOk`, which the selector checks with `lenChk`
before it passes a length to `trap`. `extraFns` are functions added after the
selected ones, given the symbol of `main`, and `extraBss` are zero regions added after `mp_mem`.
`sys` is an invariant of memory that the system-call code relies on, which only permissions and
bytes that are not writable decide, and `scr` names other bytes besides the call's own that the
code writes, given the symbol map, the base of the stack region and `rsp`. `cCalls` says whether
the selector accepts calls of C functions, which only the system linker resolves, so the platform
of `compile` refuses them. On Linux `trap` is `syscall` and the rest is empty. -/
structure Plat where
  trap : SI := .op .syscall
  sysSteps : Nat := 1
  exitSteps : Nat := 1
  extraFns : String → List (Asm.Fn arch) := fun _ => []
  extraBss : List (String × Nat) := []
  sys : (String → Option UInt64) → Memory → Prop := fun _ _ => True
  sys_frame : ∀ symTab m m', sys symTab m → Memory.Frame m m' → sys symTab m' := by intros; trivial
  scr : (String → Option UInt64) → Nat → UInt64 → UInt64 → Prop := fun _ _ _ _ => False
  sysWin : Nat := 0
  oracleOk : Oracle → Prop := fun _ => True
  lenOk : Nat → Prop := fun _ => True
  lenChk : Nat → Bool := fun _ => true
  lenChk_ok : ∀ n, lenChk n = true → lenOk n := by intros; trivial
  cCalls : Bool := false

/-- x64's operations for the shared selection proofs, with `k` register locations. The scratch
registers are `rax` and `r10`. An operand in a register location is used in place by `src` or
copied by `ldTo`, a result is copied into a location by `stTo`, and `binR` computes on any
registers. -/
def selOps (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) : Sel.Ops arch where
  Reg := Reg
  get r x := r.gpr x
  r0 := .rax
  r1 := .r10
  op := .op
  ld := ldTo k c
  src := src k c
  st := stTo k c
  bin op d n m := binR d n m op
  binRes := binRes
  binKill := binKill
  preg := loc k
  memX a off := memX k c mb a off
  memXLen a off := (memX k c mb a off).length
  ea r o off := if disp mb off then r.gpr (ixR k c o) + off else r.gpr .rax
  ldW w d o off := [ldWR w d (memM k c mb o off)]
  stW w r o off := [stWR w r (memM k c mb o off)]
  binI op d n w := binImm mb op d n w
  stI w v o off := stImm k c mb w v o off
  ldOk r := Free k r
  stOk _ := True
  binOk n m := n ≠ .r10 ∧ m ≠ .rax
  Ok _ := True
  nums := LinuxNums.x64
  nrR := .rax
  argR := sysArg
  res := .rax
  trapSI := pl.trap
  sysSteps := pl.sysSteps
  exitSteps := pl.exitSteps
  sysWin := pl.sysWin
  oracleOk := pl.oracleOk
  lenOk := pl.lenOk
  mv d r := [.movRR d r]
  symA r ds := [.lea r (.sym ds)]
  symLen := 1
  rdPre x := rdPre (x - c)
  rdFix x := rdFix (x - c)
  rdRes := .r10
  sysKill := [.rcx]

/-- x64's call operations with `k` preserved and `c` caller-saved register locations. x64 addresses
a callee's frame of `W` words below `rsp` before the call, at `[rsp - 8(W - x) - 8]` for word `x`,
because `call` pushes the return address into the word right above that frame. The entry is
`sub rsp, 8W`, and a return ends with `add rsp, 8W; ret`. Returned words travel in
`rax rcx rdx rsi rdi r8 r9 r10`, and the moves of the arguments and of the returned words use `rax`
and `r11` as temporaries. -/
def calls (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) : Sel.CallOps arch (selOps k c mb pl) where
  pre _ := []
  stC W x r := [.store (calleeMem W x) r]
  ldC W x r := [.load r (calleeMem W x)]
  ldF x r := [.load r (slotMem x)]
  srcA := src k c .rax
  xfer g := .call (.sym (fnSym g))
  entry _ W := [SI.op (.aluRI .sub .rsp (UInt32.ofNat (8 * W)))]
  tail _ := retTail
  resR := retReg
  maxRet := 8
  tmpA := .rax
  tmpR := .r11
  resPre _ := []
  stR _ x r := [.store (slotMem (x - c)) r]
  CBase lo j' W r := r.gpr .rsp = Sel.wa lo (j' + W + 1) ∧ 8 * (W + 1) ≤ 2 ^ 31
  cbRegs := []
  RaAt lo j' W t ra :=
    t.regs.gpr .rsp = Sel.wa lo (j' + W) ∧ Sel.word t.mem lo (j' + W) = ra ∧ 8 * (W + 1) ≤ 2 ^ 31
  RBase _ _ _ _ := True

/-- The registers of returned words under the standard convention: `rax` and `rdx` for the
first two, as the System V ABI returns two words, then `rcx rsi rdi r8 r9 r10`. -/
def abiRegs : List Reg := [.rax, .rdx, .rcx, .rsi, .rdi, .r8, .r9, .r10]

/-- The register of returned word `i` under the standard convention. -/
def abiRes (i : Nat) : Reg := abiRegs.getD i .rax

/-- Whether function `fn` needs no stack words under the standard convention with `k` preserved
and `c` caller-saved register locations. It calls no function and no C function, every location
of its frame is a
register, and no instruction changes a preserved location, so it has neither slots nor save
words. -/
def frameless (k c : Nat) (fn : Lin.Fn) : Bool :=
  decide (fn.frame ≤ k + c) && fn.code.all fun ins =>
    (match ins with | .call .. => false | .ext _ _ _ _ (some _) => false | _ => true) &&
      (List.range k).all fun x => !RegAlloc.Live.changes (fun _ => 0) default ins x

/-- Whether function `fn` returns, which every function but `main` does. A function that
returns is entered by a `call`, which pushes its return address. -/
def returns (fn : Lin.Fn) : Bool := fn.code.contains .ret

/-- The `w` words of a frame rounded up by one word when needed so that the frame and the return
address of a function that returns, `r`, or the frame alone of one that does not, are an even
number of words. -/
def alignW (r : Bool) (w : Nat) : Nat := w + (w + if r then 1 else 0) % 2

/-- The words of the frame of `fn` under the standard convention, which are none for a frameless
function. Any other frame is rounded by `alignW`. The process starts with `rsp` a multiple of 16
and every `call` is made with `rsp` a multiple of 16, so `rsp` stays a multiple of 16 at every
call, as System V and Windows x64 require. -/
def abiW (k c : Nat) (fn : Lin.Fn) : Nat :=
  if frameless k c fn then 0 else alignW (returns fn) (Sel.frameW k c fn.frame)

/-- `op rsp, 8W`, which moves `rsp` over a frame of `W` words, or nothing when `W = 0`. -/
def adjSp (op : Alu) (W : Nat) : List Instr :=
  if W = 0 then [] else [.aluRI op .rsp (UInt32.ofNat (8 * W))]

/-- The entry of a function under the standard convention whose frame has `W` words: `sub rsp,
8W` when `W` is not zero, then a store of the register of each preserved location `x` of `ss`
into frame word `x`. -/
def abiEntry (W : Nat) (ss : List Nat) : List SI :=
  ops (adjSp .sub W) ++ ss.map fun x => .op (.store (slotMem x) (preg x))

/-- The return of a function under the standard convention whose frame has `W` words: `add rsp,
8W` when `W` is not zero, then `ret`. -/
def abiRetTail (W : Nat) : List Instr := adjSp .add W ++ [.ret]

/-- The return tail under the standard convention: a load of each preserved location `x` of `ss`
from frame word `x`, then `abiRetTail W`. -/
def abiTail (W : Nat) (ss : List Nat) : List Instr :=
  ss.map (fun x => .load (preg x) (slotMem x)) ++ abiRetTail W

/-- x64's call operations under the standard convention, with `k` preserved and `c` caller-saved
register locations. A word the callee reads at entry in caller-saved location `k + i` travels in
that location's register, so a parameter pinned to an argument register needs no move, and
returned words travel in `abiRes`. A
call is `call`, the callee's entry `abiEntry` saves the preserved registers its code writes into
their save words, and its return restores them with `abiTail`. A result of more than eight words
is refused by `fnOk`, so the result buffer `sretR` is never used. -/
def abiOps (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) : Sel.AbiOps arch (selOps k c mb pl) where
  argR := creg
  nArg := c
  resR := abiRes
  maxRet := 8
  sretR := creg 0
  sretShift := true
  record _ _ := false
  tmpA := .rax
  tmpR := .r11
  xfer g := .call (.sym (fnSym g))
  entry _ W ss := abiEntry W ss
  tail _ W ss := abiTail W ss
  ldF x r := [.load r (slotMem x)]
  addrF x r := [.lea r (slotMem x)]
  resPre _ := []
  stR _ x r := [.store (slotMem (x - c)) r]
  RBase _ _ _ _ := True

/-- The entry stub `name` through which C calls the function at symbol `body`, which takes its
region base in register `r`: `lea r, [rip + mp_mem]` puts the address of the data region there and
`jmp body` enters the function, which returns to the stub's caller. -/
def cStub (name body : String) (r : Reg) : Asm.Fn arch :=
  { name, entry := [.lea r (.sym memSym), .jmp (.sym body)], blocks := [] }

/-- The block of `ret` in function `fn` of `P` under the standard convention. -/
def abiRet (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (fn : Lin.Fn) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match (abiOps k c mb pl).retLd k c fn.ret with
  | none => .error "select: no sequence for the parallel move of the returned words"
  | some rl => .ok (ops (List.append rl (abiTail (abiW k c fn) (Sel.abiSaveList k P fn))), [])

/-! ## Calls of C functions

A call of a C function follows the System V ABI. Its argument words go to `rdi rsi rdx rcx r8 r9`
in parameter order, where a buffer passes its address and then its length, as one parallel move
through `r10`. A constant buffer is a read-only data item whose address `lea` loads after the
move. Then `call sym` runs the function, whose symbol the system linker resolves, and the result
in `rax` goes to the destination location. The function may overwrite every caller-saved
register, which the allocator's kill set says, and it keeps `rbx rbp r12 … r15` and `rsp`. Frame
parity makes `rsp` a multiple of 16 at the call. -/

/-- The registers of the argument words of a C call under the System V ABI. -/
def cArgRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- One argument word of a C call, which is data: an operand, or the address of the constant
buffer at a data symbol. -/
inductive CWord where
  | op (o : Operand)
  | data (sym : String)

/-- The argument words of a C call and the constant buffers they name, which is data. -/
structure CArgs where
  words : List CWord
  items : List (String × List UInt8)

/-- The argument words of a C call with the arguments `args`, in parameter order: a word is one,
and a buffer two, its address and its length. The `j`-th constant buffer is named `base_j`. An
output buffer that the backend provides has no C form, so the result is `none` for it. A
second-word destination passes no argument word, because the function returns that word in `rdx`. -/
def cArgsOf (base : String) : Nat → List ExtArg → Option CArgs
  | _, [] => some ⟨[], []⟩
  | j, .word o :: as => (cArgsOf base j as).map fun r => { r with words := .op o :: r.words }
  | j, .mem a l :: as => (cArgsOf base j as).map fun r => { r with words := .op a :: .op l :: r.words }
  | j, .outMem a l :: as =>
    (cArgsOf base j as).map fun r => { r with words := .op a :: .op l :: r.words }
  | j, .bytes bs :: as =>
    let nm := base ++ "_" ++ toString j
    (cArgsOf base (j + 1) as).map fun r =>
      ⟨.data nm :: .op (.imm (UInt64.ofNat bs.length)) :: r.words, (nm, bs) :: r.items⟩
  | _, .out _ :: _ => none
  | j, .wordOut _ :: as => cArgsOf base j as

/-- The store of a C function's second result word, which the function returns in `rdx`, at the
address that the call's second-word destination names. Without a destination it is no code. The
address must be in a preserved register `r` of the frame of `fr` slots, which the call keeps,
and then the store is
`mov [r], rdx`; a destination in any other location, or one next to an output buffer, gives
`none`. -/
def cHiStore (k fr : Nat) (args : List ExtArg) : Option (List SI) :=
  match Flat.extHiArg args, Flat.extOutArg args with
  | none, _ => some []
  | some (.slot y), none =>
    if y < k && y < fr then some (ops [stWR .w64 .rdx (.base (loc k y) 0)]) else none
  | _, _ => none

/-- The block of a call of the C function `sym` whose result goes to location `x`, at position `pc`
of function `i`, whose frame has `fr` slots, with its constant buffers. -/
def cCallBlock (k c i pc fr : Nat) (sym : String) (x : Nat) (args : List ExtArg) :
    Except String (List SI × List (String × List UInt8)) :=
  match cArgsOf (dataSym i pc) 0 args with
  | none => .error ("select: a call of the C function " ++ sym ++ " with an output buffer the backend provides")
  | some ca =>
    if 6 < ca.words.length then
      .error ("select: a call of the C function " ++ sym ++ " with more than six argument words")
    else if sym.startsWith "mp_" then
      .error ("select: the C function " ++ sym ++ " has a name reserved for Millipede's symbols")
    else
      let rw := cArgRegs.zip ca.words
      let moves : List (Place × Place) := rw.filterMap fun p => match p.2 with
        | .op o => some (.inl p.1, place k c o)
        | .data _ => none
      let leas : List SI := rw.filterMap fun p => match p.2 with
        | .data nm => some (.lea p.1 (.sym nm))
        | .op _ => none
      match Sel.PMove.seq (.inl .r10) 16 moves with
      | none => .error "select: no sequence for the parallel move of the arguments"
      | some ms =>
        match cHiStore k fr args with
        | none => .error ("select: a call of the C function " ++ sym ++
            " whose second result word has no address in a preserved register")
        | some hs =>
          .ok (ops (ms.flatMap (emit k c)) ++ leas ++ .call (.sym sym) :: (hs ++ ops (stTo k c x .rax)),
            ca.items)

/-- Whether a function makes a call: it holds a `call` or a call of a C function, so it has a
frame that the standard convention aligns for its calls. -/
def makesCall (fn : Lin.Fn) : Bool :=
  fn.code.any fun ins => match ins with
    | .call .. => true
    | .ext _ _ _ _ (some _) => true
    | _ => false

/-- The whole-program check that keeps `rsp` a multiple of 16 at a call of a C function. The
frame of a function is rounded by whether it contains `ret`, so every function that a `call`
names and that makes a call must contain `ret`, because the `call` pushed a return address, and
`main`, which starts with `rsp` a multiple of 16, must not. -/
def alignOk (P : Lin.Prog) : Bool :=
  (P.funs.all fun fn => fn.code.all fun ins => match ins with
    | .call g _ _ => !makesCall (Sel.calleeFn P g) || returns (Sel.calleeFn P g)
    | _ => true) &&
    !returns (Sel.calleeFn P P.main)

/-- The message of a refusal by `alignOk`. -/
def alignMsg : String :=
  "select: a program that calls a C function needs every called function that makes a call to return and main not to return"

/-- The block of one Lin instruction at position `pc` of function number `i`, whose code is
`fn`, with `k` preserved and `c` caller-saved register locations, together with the data
items it needs. -/
def selInstr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn)
    (ins : Lin.Instr) (pl : Plat := {}) : Except String (List SI × List (String × List UInt8)) :=
  match ins with
  | .mov x a =>
    if x < k + c then .ok (ops (ldTo k c (loc k x) a), [])
    else if a = .slot x then .ok ([], [])
    else .ok (ops ((src k c .rax a).1 ++ [.store (slotMem (x - c)) (src k c .rax a).2]), [])
  | .base x => .ok (.lea (dreg k c x) (.sym memSym) :: ops (fin k c x (dreg k c x)), [])
  | .bin op x a b =>
    .ok (ops ((src k c .rax a).1 ++ binCodeB k c mb op (dreg k c x) (src k c .rax a).2 b ++
      fin k c x (binRes op (dreg k c x))), [])
  | .load w x a off =>
    .ok (memX k c mb a off ++ ops (ldWR w (dreg k c x) (memM k c mb a off) :: fin k c x (dreg k c x)), [])
  | .store w a off b =>
    .ok (memX k c mb a off ++ ops (storeCode k c mb w a off b), [])
  | .jmp l => (brOps k c).jmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) l
  | .jz o l => (brOps k c).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) [⟨.ne, o, .imm 0⟩] l
  | .jcmp cs l => (brOps k c).jcmpBlock (mb.jumps && Sel.jumpSilent fn.code pc l) cs l
  | .call g args d =>
    if mb.abi then (abiOps k c mb pl).callBlock k c g args d (RegAlloc.Live.liveIn lvo g 0) P.funs[g]?
    else (calls k c mb pl).callBlock k c g args d (RegAlloc.Live.callKeep lvo P i pc g d args)
      (RegAlloc.Live.liveIn lvo g 0) P.funs[g]?
  | .ret => if mb.abi then abiRet k c mb P fn pl else (calls k c mb pl).retBlock k c fn
  | .ext sym nr x args (some _) =>
    if pl.cCalls && mb.abi then
      if alignOk P then cCallBlock k c i pc fn.frame sym x args else .error alignMsg
    else .error ("select: a call of the C function " ++ sym ++
      ", which only the system linker resolves, so the program compiles only to an object")
  | .ext sym nr x args none =>
    match sym, nr, args with
    | "exit", true, [.word a] =>
      .ok (ops (ldTo k c .rdi a ++ [.movRI .rax 60]) ++ pl.trap :: ops (stTo k c x .rax), [])
    | "write", false, [.word a, .bytes bs] =>
      if bs.length < 2 ^ 32 ∧ pl.lenChk bs.length then
        .ok (ops (ldTo k c .rdi a) ++ [.lea .rsi (.sym (dataSym i pc))] ++
          (ops [.movRI .rdx (UInt64.ofNat bs.length), .movRI .rax 1] ++ pl.trap :: ops (stTo k c x .rax)),
          [(dataSym i pc, bs)])
      else .error "select: constant buffer too large for the platform's system calls"
    | "write", false, [.word a, .mem p l] =>
      if pl.lenChk P.mem then
        match memTail k c 1 a l with
        | some mv => .ok (memAddrR k c mb p 0 ++ (ops mv ++ pl.trap :: ops (stTo k c x .rax)), [])
        | none => .error "select: no sequence for the parallel move of the arguments"
      else .error "select: data region too large for the platform's system calls"
    | "read", false, [.word a, .out 1] =>
      if x < k + c then .error "select: read into a register location"
      else .ok (ops (ldTo k c .rdi a ++ rdPre (x - c)) ++ pl.trap :: ops (rdFix (x - c) ++
        [.store (slotMem (x - c)) .r10]), [])
    | "read", false, [.word a, .outMem p l] =>
      if pl.lenChk P.mem then
        match memTail k c 0 a l with
        | some mv => .ok (memAddrR k c mb p 0 ++ (ops mv ++ pl.trap :: ops (stTo k c x .rax)), [])
        | none => .error "select: no sequence for the parallel move of the arguments"
      else .error "select: data region too large for the platform's system calls"
    | _, _, _ => .error ("select: unsupported extern " ++ sym)
  | .tick _ => .ok ([], [])

/-- The selector accepts a call of a C function only in a program that passes `alignOk`. -/
theorem alignOk_of_selInstr {lvo : Option RegAlloc.LiveSets} {i pc : Nat} {fn : Lin.Fn}
    {sym : String} {nr : Bool} {d : Nat} {args : List Flat.ExtArg} {n : Nat}
    {r : List SI × List (String × List UInt8)}
    (h : selInstr k c mb lvo P i pc fn (.ext sym nr d args (some n)) pl = .ok r) :
    alignOk P = true := by
  simp only [selInstr] at h
  split at h
  · split at h
    · assumption
    · cases h
  · cases h

/-- A function is accepted when its frame is addressable with 32-bit displacements and its
returned words fit the return registers. -/
def fnOk (fn : Lin.Fn) : Bool := fn.frame < 2 ^ 24 && fn.ret.length ≤ 8

/-- x64's part of the shared selection driver with `k` preserved and `c` caller-saved register
locations: the blocks, the entry `sub rsp, 8F`, and the limits on frames and returned words. With
caller-saved locations a function returns at most five words, in `rax rcx rdx rsi rdi`; the last
three are also locations' registers, which `Sel.CallOps.retLd` and `Sel.ResOps.retW` handle as
parallel moves. A function with no code gets an empty entry. Such a function stands for a function
of another module in the program that the compiler builds for one module, so it emits no bytes and
its symbol is the other function's address. -/
def selector (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) (pl : Plat := {})
    (ms : String := "") (P : Lin.Prog := default) : Sel.Selector arch where
  instr P i pc fn ins := selInstr k c mb lvo P i pc fn ins pl
  entry fn := if fn.code = [] then [] else if mb.abi then abiEntry (abiW k c fn) (Sel.abiSaveList k P fn)
    else (calls k c mb pl).entry false (Sel.frameW k c fn.frame)
  fnOk fn := fnOk fn && decide (k ≤ maxK) && decide (c ≤ maxC) && (c == 0 || fn.ret.length ≤ 5)
  extraFns := pl.extraFns ms
  extraBss := pl.extraBss

/-- The register classes of x64 for the allocator. A call, and a call of a C function, destroys
every caller-saved register;
an extern call destroys `rcx rdi rsi rdx` (caller-saved registers 2 to 5), its arguments and the
register `syscall` overwrites; a shift destroys `rcx`, a division `rdx` and a remainder
`rdi rsi rdx`. Returned words 2, 3, 4 are in `rdx rsi
rdi` and system-call arguments 0, 1, 2 in `rdi rsi rdx`, which the allocator tries first for
such a value (`resReg`, `argReg`). The parameters `pins w` of a function whose calls pass `w`
words are fixed to argument locations. -/
def cls (k c : Nat) (pins : Nat → List (Nat × Nat) := fun _ => []) : RegAlloc.Alloc.Classes :=
  { k, c, pins, kill := fun
      | .call .. => (List.range c, [])
      | .ext _ _ _ args (some _) =>
        (List.range c, if (Flat.extHiArg args).isSome then List.range c else [])
      | .ext .. => ([2, 3, 4, 5].filter (· < c), [])
      | .bin .shl .. => ([2].filter (· < c), [])
      | .bin .shr .. => ([2].filter (· < c), [])
      | .bin .udiv .. => ([5].filter (· < c), [])
      | .bin .umod .. => ([3, 4, 5].filter (· < c), [])
      | _ => ([], [])
    resReg := fun i => if i = 2 then some 5 else if i = 3 then some 4 else if i = 4 then some 3
      else none
    argReg := fun i => if i < 3 then some (3 + i) else none }

/-- The check of the standard convention's arguments: every function's entry live set lies in
the argument locations `[k, k + c)` and every call passes each location live at its callee's
entry. -/
def abiArgs (k c : Nat) (lvo : Option RegAlloc.LiveSets) (P : Lin.Prog) : Bool :=
  RegAlloc.Live.entryIn k c lvo && RegAlloc.Live.argsOk lvo P

/-- The message of a refusal by `abiArgs`. -/
def abiArgsMsg : String :=
  "select: under the standard convention a function reads a location at entry that is no argument location or that a call does not pass"

/-- Instruction selection for x64 with `k` preserved and `c` caller-saved register locations,
where `k = c = 0` puts every location in a frame slot. The data region becomes the
zero-initialised writable region `mp_mem`. With caller-saved locations it refuses a program in
which a location live after a call is a caller-saved one that the call does not define
(`Live.clobOk`), and it refuses a program with a function that has no code. -/
def select (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) :=
  if mb.memBase ∧ maxK ≤ k then .error "select: the option memBase reserves r15"
  else if P.funs.any (·.code.isEmpty) then .error "select: a function has no code"
  else if mb.abi ∧ abiArgs k c (RegAlloc.Live.of P) P = false then .error abiArgsMsg
  else if c = 0 ∨ RegAlloc.Live.clobOk (cls k c).across (RegAlloc.Live.of P) P = true then
    Sel.select (selector k c mb (RegAlloc.Live.of P) pl (Sel.fnSym P.main) P) P
  else .error "select: a caller-saved location is live across a call"

/-! ## Selection in compiled code

`selInstr` looks a callee up in the list of functions at every call and computes the tick prefix
after every jump. The compiled selector instead reads the callee, its frame, its returned words
and the tick prefixes from arrays built once per program, and a `@[csimp]` lemma proves the
selection equal. -/

/-- `selInstr` with the callee of a call and its save set taken from the arrays `fs` of the
functions, `frs` of their frames and `rls` of their returned words, and whether a jump is silent
from the tick prefixes `T`. -/
def selInstrArr (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets)
    (T : Array (Array Nat)) (fs : Array Lin.Fn) (frs rls : Array Nat) (P : Lin.Prog) (i pc : Nat)
    (fn : Lin.Fn) (ins : Lin.Instr) (pl : Plat := {}) :
    Except String (List SI × List (String × List UInt8)) :=
  match ins with
  | .call g args d =>
    if mb.abi then (abiOps k c mb pl).callBlock k c g args d (RegAlloc.Live.liveIn lvo g 0) fs[g]?
    else (calls k c mb pl).callBlock k c g args d
      (RegAlloc.Live.keepCall lvo i pc (Lin.natAt frs i) d (Lin.natAt rls g) args)
      (RegAlloc.Live.liveIn lvo g 0) fs[g]?
  | ins => match Sel.jumpLabel ins with
    | some l =>
      if mb.jumps && Sel.jumpSilentAt T i pc l then .ok ([], [])
      else selInstr k c { mb with jumps := false } lvo P i pc fn ins pl
    | none => selInstr k c mb lvo P i pc fn ins pl

theorem selInstrArr_eq (k c : Nat) (mb : Sel.Flags) (lvo : Option RegAlloc.LiveSets) {P : Lin.Prog}
    {i : Nat} {fn : Lin.Fn} (hfn : P.funs[i]? = some fn) (pc : Nat) (ins : Lin.Instr) (pl : Plat := {}) :
    selInstrArr k c mb lvo (Sel.ticksOf P) P.funs.toArray P.frames P.retLens P i pc fn ins pl =
      selInstr k c mb lvo P i pc fn ins pl := by
  cases ins <;> simp [selInstrArr, selInstr, Sel.jumpLabel, Sel.jumpSilentAt_eq hfn,
    RegAlloc.Live.callKeep, Sel.calleeFrame, RegAlloc.retLen, Sel.BrOps.jmpBlock,
    Sel.BrOps.jcmpBlock]

/-- `select` with the selector of `selInstrArr` on arrays built once, which is what the compiled
code runs. -/
def selectFast (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) :=
  if mb.memBase ∧ maxK ≤ k then .error "select: the option memBase reserves r15"
  else if P.funs.any (·.code.isEmpty) then .error "select: a function has no code"
  else
    let lvo := RegAlloc.Live.of P
    if mb.abi ∧ abiArgs k c lvo P = false then .error abiArgsMsg
    else if c = 0 ∨ RegAlloc.Live.clobOk (cls k c).across lvo P = true then
      let T := Sel.ticksOf P
      let fs := P.funs.toArray
      let frs := P.frames
      let rls := P.retLens
      Sel.select { selector k c mb lvo pl (Sel.fnSym P.main) P with
        instr := fun P i pc fn ins => selInstrArr k c mb lvo T fs frs rls P i pc fn ins pl } P
    else .error "select: a caller-saved location is live across a call"

@[csimp] theorem select_eq_fast : @select = @selectFast := by
  funext k c P mb pl
  simp only [select, selectFast]
  split; · rfl
  split; · rfl
  split; · rfl
  split
  · exact Sel.select_congr (fun i fn hfn pc ins => (selInstrArr_eq k c mb _ hfn pc ins pl).symm) rfl rfl rfl rfl
  · rfl

/-- The number of preserved register locations `compile` uses on x64 by default, the one that
executes the fewest instructions in measurement. -/
def kDefault : Nat := 6

/-- The number of caller-saved register locations `compile` uses on x64 by default, all six:
`r8 r9 r10 rdi rsi rdx`. -/
def cDefault : Nat := 6

/-- The numbers of preserved and caller-saved register locations used for `P`, with the fallbacks
of `Sel.kcUsed`. -/
abbrev kcUsed (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) : Nat × Nat :=
  Sel.kcUsed (fun k c P mb => select k c P mb pl) k c P mb

/-- The x64 selection that `compile` runs, which is `select` at `kcUsed k c P`. -/
abbrev selectFb (k c : Nat) (P : Lin.Prog) (mb : Sel.Flags := {}) (pl : Plat := {}) :
    Except String (Asm.Prog arch) :=
  Sel.selectFb (fun k c P mb => select k c P mb pl) k c P mb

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

theorem kcUsed_of_ok {k c : Nat} {P : Lin.Prog} {mb : Sel.Flags} {pl : Plat}
    (h : (select k c P mb pl).isOk = true) : kcUsed k c P mb pl = (k, c) :=
  Sel.kcUsed_of_ok (fun k c P mb => select k c P mb pl) h


end Millipede.X64
