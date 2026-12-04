module

public import Millipede.Target.X64.Select
public import Millipede.Object.Pe.Load
public import Millipede.Object.Pe.Write
public import Millipede.Object.Link
public import Millipede.Object.LoadExt

@[expose] public section

/-!
# x64 Windows

Windows has no stable system-call numbers, so a program reaches the system through the functions
that `kernel32.dll` exports, which it calls by the Windows x64 calling convention through the import
address table that the PE loader fills. The x64 Windows backend selects every program with the x64
selector on the Windows platform `plat`, which differs from Linux in three ways:

* a system call is `call mp_win_sys`, a routine that the platform adds to the program and that
  takes the Linux call number in `rax` and the arguments in `rdi`, `rsi` and `rdx`, as `syscall`
  does;
* the platform also adds the start function `mp_win_start`, which is the entry function and runs
  the start sequence `startIs`, which sets the flags and every register but `rsp` to zero, followed
  by a jump to the program's `main`;
* a zero-initialised region `mp_win_end` of 16 bytes ends the image, so that the import section,
  which the PE writer puts on the page after the image, starts at `mp_win_end + 16` rounded up to
  a page.

`mp_win_sys` saves `rbp`, `rbx`, `r8`, `r9` and `r10`, aligns the stack to 16 bytes and reserves
80 bytes below it, of which the lowest 32 are the shadow space that the callee owns and the next 8
the fifth argument. For `exit(code)` it calls `ExitProcess(code)`. For `write(fd, buf, n)` and
`read(fd, buf, n)` it calls `GetStdHandle(-10 - fd)`, which gives the handle of standard input,
output or error for `fd` 0, 1 or 2, and then `WriteFile` or `ReadFile` with that handle, the
buffer, `n` capped at `2^31 - 1`, the address of a count word and a null `OVERLAPPED` pointer. The
result is the count when the function returns true and `2^64 - 1` otherwise. It restores the saved
registers, so after it returns only `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r11` and the flags differ,
and the selector already treats `rcx`, `rdx`, `rsi` and `rdi` as destroyed by an extern call
and `rax` and `r11` as scratch registers. A call through an import slot is the sequence
`mov rax, [slot]; lea r11, [rip + back]; push r11; push rax; ret`, which enters the function with
`back` as its return address and uses only modelled instructions.

The model of the system is `windows`, which is the Linux system-call model at another stack top,
together with the page of model code `k32Page` that the loader model maps where the import slots
point. Each of its four functions is model code that checks the stack alignment and the null
`OVERLAPPED` pointer, writes its shadow space, performs the Linux-shaped system call and
translates the result into the convention of the Windows function, and then overwrites the
registers that the Windows convention lets a callee change.
-/

namespace Millipede.X64.Win

open Asm (Ref)

/-- The routine that performs a system call. -/
def sysSym : String := "mp_win_sys"
/-- The entry function. -/
def startSym : String := "mp_win_start"
/-- The region that ends the image. -/
def endSym : String := "mp_win_end"

/-- The size of the region `mp_win_end`. -/
def endSize : Nat := 16

/-! ## The start sequence -/

/-- The start sequence, which sets every register but `rsp` to zero and then clears the flags by
comparing `rsp`, which is neither zero nor negative in user space, with zero. -/
def startIs : List Instr :=
  ([Reg.rax, .rcx, .rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].map
    fun r => .aluRR .xor r r) ++ [.aluRI .cmp .rsp 0]

/-- The bytes of the start sequence. -/
def startBytes : List UInt8 := startIs.flatMap encode

/-! ## The system-call routine -/

/-- The settings of the routine, which the tests change to seed bugs: the offset of each import
slot from the start of the import section (`ExitProcess`, `GetStdHandle`, `WriteFile`,
`ReadFile`), the bytes reserved below the aligned stack, and the offset of the saved call
number, buffer and length from the stack pointer. -/
structure Rt where
  slots : List Nat := [80, 88, 96, 104]
  frame : Nat := 80
  saved : Nat := 48
deriving Repr, Inhabited

/-- The import slot `k` from `rbx`, which holds the address of the import section. -/
def slotMem (rt : Rt) (k : Nat) : Mem := .base .rbx (UInt32.ofNat (rt.slots.getD k 0))

/-- A word of the routine's frame, `[rsp + off]`. -/
def fr (off : Nat) : Mem := .base .rsp (UInt32.ofNat off)

/-- The call of the function at the address in `rax`, which returns to label `back`. -/
def callRax (back : Nat) : List SI :=
  [.lea .r11 (.label back), .op (.push .r11), .op (.push .rax), .op .ret]

/-- The call of import slot `k`, whose function returns to label `back`. -/
def callSlot (rt : Rt) (k back : Nat) : List SI :=
  .op (.load .rax (slotMem rt k)) :: callRax back

/-- `mp_win_sys`. Its blocks are numbered as follows: 0 is where `GetStdHandle` returns, 1 is
past the cap of the length, 2 makes the call of `WriteFile` or `ReadFile`, 3 is where that
returns, 4 restores the registers and returns, 5 calls `ExitProcess`, and 6 is a jump to itself
after it. -/
def sysFn (rt : Rt := {}) : Asm.Fn arch where
  name := sysSym
  entry :=
    ops [.push .rbp, .movRR .rbp .rsp, .push .rbx, .push .r8, .push .r9, .push .r10,
      .aluRI .and .rsp 0xFFFFFFF0, .aluRI .sub .rsp (UInt32.ofNat rt.frame)] ++
    [.lea .rbx (.sym endSym)] ++
    ops [.aluRI .add .rbx (UInt32.ofNat (endSize + 4095)), .aluRI .and .rbx 0xFFFFF000,
      .aluRI .cmp .rax 60] ++
    [.jcc .e (.label 5)] ++
    ops [.store (fr rt.saved) .rax, .store (fr (rt.saved + 8)) .rsi, .store (fr (rt.saved + 16)) .rdx,
      .movRI .rcx (0 - 10), .aluRR .sub .rcx .rdi] ++
    callSlot rt 1 0
  blocks := [
    -- 0: the handle is in `rax`; the length, capped at `2^31 - 1`, goes to `r8`
    ops [.movRR .rcx .rax, .load .rdx (fr (rt.saved + 8)), .load .r8 (fr (rt.saved + 16)),
      .movRI .rax 0x7FFFFFFF, .aluRR .cmp .r8 .rax] ++ [.jcc .be (.label 1)] ++
      ops [.movRR .r8 .rax],
    -- 1: the count word, the null `OVERLAPPED` pointer, and `WriteFile` or `ReadFile`
    ops [.lea .r9 (fr 40), .storeI (fr 40) 0, .storeI (fr 32) 0, .load .rax (fr rt.saved),
      .aluRI .cmp .rax 1, .load .rax (slotMem rt 2)] ++ [.jcc .e (.label 2)] ++
      ops [.load .rax (slotMem rt 3)],
    -- 2
    callRax 3,
    -- 3: the result is the count when the low 32 bits of `rax` are not zero, else `2^64 - 1`
    ops [.movRI .rcx 32, .shiftCL .shl .rax, .aluRI .cmp .rax 0, .load .rax (fr 40)] ++
      [.jcc .ne (.label 4)] ++ ops [.movRI .rax (0 - 1)],
    -- 4
    ops [.lea .rsp (.base .rbp (0 - 32)), .pop .r10, .pop .r9, .pop .r8, .pop .rbx, .pop .rbp,
      .ret],
    -- 5
    ops [.movRR .rcx .rdi] ++ callSlot rt 0 6,
    -- 6
    [.jmp (.label 6)]]

/-- `mp_win_start`, the start sequence and a jump to `main`. -/
def startFn (mainSym : String) : Asm.Fn arch where
  name := startSym
  entry := ops startIs ++ [.jmp (.sym mainSym)]
  blocks := []

/-! ## The platform -/

/-- The machine steps of a `write` or `read` through the routine: the call, the routine's longest
path, which is that of `write` or `read` (55 instructions), and the model code of `GetStdHandle`
(16) and of `WriteFile` or `ReadFile` (32). -/
def sysSteps : Nat := 104

/-- The machine steps of an `exit` through the routine until the world halts: the call, the
routine's 19 instructions up to the call of `ExitProcess`, and the 11 instructions of its model
code up to and including the system call. -/
def exitSteps : Nat := 31

/-- A program selected on `plat` with the start function, which `plat` adds first of its two
functions, as the entry function, so that its object exports `mp_win_start`. -/
def startMain (A : Asm.Prog arch) : Asm.Prog arch := { A with main := A.funs.length - 2 }

/-! ## The model of the system -/

/-- The Windows process model: the Linux system calls of `X64.linux`, which only the model code of
`k32Page` makes, a stack below `0x7ffffffe0000`, and 4 KiB pages. At entry every register but
`rsp` is zero, which is what the start sequence makes true. -/
def windows : Abi isa := { linux with stackTop := 0x7ffffffe0000 }

/-- The address of the page of model code that stands for `kernel32.dll`. -/
def k32Base : UInt64 := 0x100000000

/-- The encoded length of a list of instructions. -/
def len (is : List Instr) : Nat := (is.flatMap encode).length

/-- A `jcc c` that jumps over the instructions `skip` when `c` holds. -/
def jccOver (c : Cond) (skip : List Instr) : Instr := .jcc c (UInt32.ofNat (len skip))

/-- A byte sequence that decodes to no modelled instruction, `ud2`, where the model gets stuck. -/
def stuck : List UInt8 := [0x0F, 0x0B]

/-- The registers that a Windows function may change besides `rax`, set to a fixed value. -/
def clobber : List Instr :=
  [.rcx, .rdx, .r8, .r9, .r10, .r11].map fun r => .movRI r 0x5A5A5A5A5A5A5A5A

/-- The shadow space above the return address, given a fixed value. -/
def shadow : List Instr :=
  [8, 16, 24, 32].map fun d => .storeI (.base .rsp (UInt32.ofNat d)) 0x5A5A5A5A

/-- A model function: unless `rsp + 8` is a multiple of 16 the model is stuck; the shadow space
gets a fixed value; unless the flags that `guard` sets say equal, the model is stuck; then `body`
runs and the function returns. The stuck bytes follow the function. -/
def withChecks (guard body : List Instr) : List UInt8 :=
  let tail := body ++ [.ret]
  let rest := shadow ++ guard ++ (if guard.isEmpty then [] else [jccOver .ne tail]) ++ tail
  ([Instr.movRR .rax .rsp, .aluRI .and .rax 15, .aluRI .cmp .rax 8, jccOver .ne rest] ++ rest).flatMap
    encode ++ stuck

/-- `ExitProcess(code)`: the system call `exit(rcx)`. -/
def exitProcess : List UInt8 :=
  withChecks [] [.movRR .rdi .rcx, .movRI .rax 60, .syscall]

/-- `GetStdHandle(n)`: the model's handle of `n` is `n` itself. -/
def getStdHandle : List UInt8 := withChecks [] ([.movRR .rax .rcx] ++ clobber)

/-- `WriteFile(h, buf, n, &count, overlapped)` or `ReadFile` (`nr` 1 or 0): unless the fifth
argument, at `[rsp + 40]`, is zero the model is stuck; the system call on descriptor `-10 - h`
with `buf` and the low 32 bits of `n`; then the count as 8 bytes at `&count` and `rax` 1 when the
call returned a non-negative word, and 0 at `&count` and `rax` 0 otherwise. -/
def fileIo (nr : UInt64) : List UInt8 :=
  let ok := [Instr.store (.base .r9 0) .rax, .movRI .rax 1]
  let bad := [Instr.storeI (.base .r9 0) 0, .movRI .rax 0]
  withChecks [.load .r10 (.base .rsp 40), .aluRI .cmp .r10 0]
    ([.movRI .rdi (0 - 10), .aluRR .sub .rdi .rcx, .movRR .rsi .rdx, .movRR .rdx .r8,
      .movRI .rcx 32, .shiftCL .shl .rdx, .shiftCL .shr .rdx, .movRI .rax nr, .syscall,
      .aluRI .cmp .rax 0, jccOver .l (ok ++ [.jmp (UInt32.ofNat (len bad))])] ++
      ok ++ [.jmp (UInt32.ofNat (len bad))] ++ bad ++ clobber)

/-- The model functions in the order of the imports, `ExitProcess`, `GetStdHandle`,
`WriteFile` and `ReadFile`, each at a multiple of 512 bytes from `k32Base`. -/
def k32Fns : List (List UInt8) := [exitProcess, getStdHandle, fileIo 1, fileIo 0]

/-- The address of model function `k`. -/
def k32Addr (k : Nat) : UInt64 := k32Base + UInt64.ofNat (512 * k)

set_option maxRecDepth 20000 in
/-- Each model function fits in its 512 bytes. -/
theorem k32Fns_fit : k32Fns.all (·.length ≤ 512) = true := by decide

/-- The page of model code, read and execute. -/
def k32Page : Segment where
  vaddr := k32Base
  bytes := (k32Fns.map fun f => f ++ List.replicate (512 - f.length) 0).flatten
  memSize := 4096
  perm := Perm.rx

/-- Where the model's `kernel32.dll` has each function. -/
def k32Resolve (dll f : List UInt8) : Option UInt64 :=
  if dll = Pe.ascii "kernel32.dll" then
    match (Pe.Config.win64.funcs.zip (List.range 4)).find? (·.1 = f) with
    | some (_, k) => some (k32Addr k)
    | none => none
  else none

/-- The address of the import section that the routine computes from the address `D` of
`mp_win_end`: `D + endSize` rounded up to a page. -/
def idataAt (D : UInt64) : UInt64 := (D + UInt64.ofNat (endSize + 4095)) &&& 0xFFFFFFFFFFFFF000

/-- The offset of the import address table in the import section. -/
def iatOff : Nat := Pe.iatOff Pe.Config.win64.funcs.length

/-- The bytes of the import address table after loading: the addresses of the model functions. -/
def iatBytes : List UInt8 :=
  [k32Addr 0, k32Addr 1, k32Addr 2, k32Addr 3].flatMap fun a => natBytes 8 a.toNat

/-- What the routine relies on in memory: the model code at `k32Base`, executable and fixed, and
the import address table, in the import section on the page after `mp_win_end`, below `2^47` so
that its addresses are canonical, holding the model functions' addresses and fixed. -/
def Sys (symTab : String → Option UInt64) (m : Memory) : Prop :=
  (m.CodeAt k32Base k32Page.bytes ∧ Load.Fixed m k32Base k32Page.bytes) ∧
    ∀ D, symTab endSym = some D → (idataAt D).toNat + iatOff + iatBytes.length ≤ 2 ^ 47 ∧
      Load.Fixed m (idataAt D + UInt64.ofNat iatOff) iatBytes

theorem Sys.frame {symTab : String → Option UInt64} {m m' : Memory} (h : Sys symTab m)
    (hF : Memory.Frame m m') : Sys symTab m' :=
  ⟨⟨Load.codeAt_frame h.1.2 h.1.1 hF, h.1.2.frame hF⟩, fun D hD => ⟨(h.2 D hD).1, (h.2 D hD).2.frame hF⟩⟩

/-- The bytes of stack below the deepest frame that a system call of the routine and the model code
use: the return address, five saved registers, up to 15 bytes of alignment, the 80-byte frame,
and the two words pushed to enter a function. The alignment takes 15 bytes when `rsp` is not a
multiple of 8, which the shared law allows. -/
def sysStack : Nat := 8 + 40 + 15 + 80 + 16

/-- An oracle whose result words a Windows function can report through `mp_win_sys`: each is
a count below `2^63`, or `2^64 - 1` for a failure. -/
def _root_.Millipede.Oracle.WinResults (oracle : Oracle) : Prop :=
  ∀ h c, (oracle.answer h c).result.toNat < 2 ^ 63 ∨ (oracle.answer h c).result = 0 - 1

/-- The Windows platform of the x64 selector, with the routine of settings `rt`: a system call is
`call mp_win_sys`, the start function and the routine are added after the selected functions, and
`mp_win_end` after `mp_mem`. The routine and the model code use `sysStack` bytes below `rsp`.
They report the result of a call as the Linux model does when the oracle's result words are those
of `Oracle.WinResults`, and they pass on whole a length below `2^31`. -/
def plat (rt : Rt := {}) : Plat where
  trap := .call (.sym sysSym)
  sysSteps := sysSteps
  exitSteps := exitSteps
  extraFns ms := [startFn ms, sysFn rt]
  extraBss := [(endSym, endSize)]
  sys := Sys
  sys_frame _ _ _ h hF := h.frame hF
  sysWin := sysStack
  oracleOk := Oracle.WinResults
  lenOk n := n < 2 ^ 31
  lenChk n := decide (n < 2 ^ 31)
  lenChk_ok _ := of_decide_eq_true

/-- The address where the start sequence at the entry of `img` jumps to, or `none` when the bytes
at the entry are not the start sequence followed by `jmp rel32`. -/
def startAt (img : Image) : Option UInt64 :=
  let n := startBytes.length + 5
  let bs := (List.range n).map fun i => img.byteAt (img.entry + UInt64.ofNat i)
  if bs.take startBytes.length = startBytes ∧ bs[startBytes.length]? = some 0xE9 then
    (get32 (bs.drop (startBytes.length + 1))).map fun (rel, _) =>
      img.entry + UInt64.ofNat n + sext32 rel
  else none

/-- The format of x64 Windows: the PE32+ writer, and as loader model the process model
`Pe.loadSys`, which maps the program, its headers and import section, and the model of
`kernel32.dll`, fills the import slots with the addresses of the model functions, and starts the
process after the start sequence. -/
def fmt : Format isa windows where
  write := Pe.write Pe.Config.win64 windows.pageBits windows.stackTop
  load := Pe.loadSys Pe.Config.win64 windows k32Resolve [k32Page] startAt

/-- The base of the image, whose headers take the page below the code. -/
def imageBase : Nat := 0x140000000

/-- The bytes of stack the PE file asks for beyond the proved bound, for the frames of the
functions of `kernel32.dll`, which the model does not count. -/
def k32Stack : Nat := 0x10000

/-- The linker settings for Windows: 4 KiB pages, the code on the page after the headers, the
entry at `mp_win_start`, and the stack bound with `k32Stack` more. -/
def linkConfig (stackSize : Nat) : Link.Config :=
  { pageBits := 12, stackTop := windows.stackTop, base := imageBase + 4096, entry := startSym,
    stackSize := stackSize + k32Stack }

/-! ## Resource hooks -/

/-- The Windows frame model, which charges each activation the routine's stack as well, so that a
stack bound covers a system call made from the deepest frame. -/
def frameModel : FrameModel := ⟨fun w => 8 * (w + 3) + sysStack, fun h => by omega⟩

/-- The instructions a system call adds to its block on Windows, the steps of `sysSteps` less the
`syscall` that the call replaces. -/
def sysInstrs : Nat := sysSteps - 1


/-- The Windows cost model, which is `X64.costModel` with `ext` raised by `sysInstrs`. -/
def costModel : CostModel := { X64.costModel with ext := X64.costModel.ext + sysInstrs }

end Millipede.X64.Win
