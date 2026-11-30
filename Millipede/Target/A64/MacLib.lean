module

public import Millipede.Target.A64.MacOS
public import Millipede.RegAlloc.A64Reg

@[expose] public section

/-!
# arm64 macOS through libSystem

This target reaches the system through the functions `write`, `read`, `_exit` and `__error` of
libSystem, which the program calls through the global offset table, or GOT, that the Mach-O
writer adds and that dyld fills (Millipede/Object/MachO/Format.lean). The backend selects every
program with the arm64 register selector on the platform `plat`, which differs from Linux in
three things, so register allocation and the shape of every other block are those of Linux:

* a system call is `bl mp_mac_sys` in place of `svc #0`, a call of a routine that takes the Linux
  call number in `x8` and the arguments in `x0` to `x2`, as `svc #0` does on Linux;
* two functions follow the selected ones, the routine and `mp_mac_start`, the start sequence of
  `A64.Mac.startIs` followed by a branch to the program's `main`, which is the entry point;
* two zero-initialised regions follow `mp_mem`, `mp_mac_save` of 96 bytes and `mp_mac_end` of 16
  bytes. The GOT starts at `mp_mac_end + 16` rounded up to a 16 KiB page, because the writer puts
  it on the page after the image.

`mp_mac_sys` saves `x3` to `x7`, `x10` to `x14` and its return address `x30` in `mp_mac_save`,
because a libSystem function may change `x0` to `x17` and `x30`, and the selector keeps values in
those registers across a system call. It keeps `sp` unchanged, since the frames that the selector
lays out are multiples of 16 bytes, as AAPCS64 requires at a call. A call through GOT slot `k`
is `ldr x16, [GOT + 8 k]; adr x30, back; ret x16`, which enters the function with `back` as its
return address and uses only modelled instructions. For `exit` the routine calls `_exit`. For
`write` and `read` it calls the function, keeps the result in `mp_mac_save`, calls `__error`,
which returns the address of the thread's `errno`, and returns the negated `errno` when the result
is `-1` and the result otherwise. The function returns `-1` exactly when the Linux call returns an
error word `-e` and then stores `e` in `errno`, so the routine returns the Linux result word in
every case. The choice is made by `csel`, so each path has one length.

The model of the system is `macos`, the Linux system-call model of `A64.linux` with 16 KiB pages
and the stack below `A64.Mac.stackTop`, together with the page of model code `libPage` that the
loader model maps where the GOT points, and the page `libData` that holds the model's `errno`.
Only the model code makes Linux system calls.
-/

namespace Millipede.A64.MacLib

/-- The region where the routine saves registers. -/
def saveSym : String := "mp_mac_save"
/-- The region that ends the image. -/
def endSym : String := "mp_mac_end"

/-- The size of `mp_mac_save`: eleven saved registers and the result of the call. -/
def saveSize : Nat := 96
/-- The size of `mp_mac_end`. -/
def endSize : Nat := 16

/-! ## The system-call routine -/

/-- The settings of the routine, which the tests change to seed bugs: the offset of each GOT slot
(`write`, `read`, `_exit`, `__error`), the registers it saves, those of them it does not
restore, and whether it negates `errno`. -/
structure Rt where
  slots : List Nat := [0, 8, 16, 24]
  saved : List Nat := [3, 4, 5, 6, 7, 10, 11, 12, 13, 14]
  unrestored : List Nat := []
  negate : Bool := true
deriving Repr, Inhabited

/-- The word `k` of `mp_mac_save` from `x9`, which holds its address. -/
def saveAt (k : Nat) : Addr := .uimm 9 (BitVec.ofNat 12 k)

/-- The instructions that round the address in `x16` up from `mp_mac_end` to the GOT: add
`endSize + 0x3fff`, then clear the low 14 bits by a right and a left shift. -/
def gotTail : List Instr :=
  [.addImm true false false 16 16 4 true,
    .addImm true false false 16 16 (BitVec.ofNat 12 (endSize - 1)) false,
    .bfm false true 16 16 14 63, .bfm false true 16 16 50 49]

/-- The address of the GOT in `x16`: `mp_mac_end + endSize`, rounded up to 16 KiB. -/
def gotBase : List SI := symAddr 16 endSym ++ ops gotTail

/-- The call of the function at the address in `x16`, which returns to label `back`. -/
def callX16 (back : Nat) : List SI := [.fix .adr21 (.adr false 30 0) (.label back), .op (.ret 16)]

/-- The load of GOT slot `k` into `x16`, which holds the GOT's address. -/
def slot (rt : Rt) (k : Nat) : Instr :=
  .ldr .x 16 (.uimm 16 (BitVec.ofNat 12 (rt.slots.getD k 0 / 8)))

/-- The stores of the saved registers and of `x30` into `mp_mac_save`, whose address is in `x9`. -/
def saveIs (rt : Rt) : List Instr :=
  (rt.saved.zipIdx.map fun (r, k) => Instr.str .x (BitVec.ofNat 5 r) (saveAt k)) ++
    [.str .x 30 (saveAt 10)]

/-- The choice of the GOT slot of `write` or `read` by the number in `x8`, and its load into
`x16`, which holds the GOT's address. -/
def pickIs (rt : Rt) : List Instr :=
  [.mov .z true 17 (BitVec.ofNat 16 (rt.slots.getD 0 0)) 0,
    .mov .z true 15 (BitVec.ofNat 16 (rt.slots.getD 1 0)) 0,
    .addImm true true true 31 8 64 false, .csel .csel true 17 17 15 .eq,
    .ldr .x 16 (.reg 16 17)]

/-- The load of `errno` into `x1` from the address in `x0`, negated. -/
def errnoIs (rt : Rt) : List Instr :=
  [.ldr .w 1 (.uimm 0 0)] ++ (if rt.negate then [.addReg true true false 1 31 1] else [])

/-- The choice of the result, the restores and the return, with the address of `mp_mac_save` in
`x9`. -/
def restoreIs (rt : Rt) : List Instr :=
  [.ldr .x 0 (saveAt 11), .addImm true false true 31 0 1 false, .csel .csel true 0 1 0 .eq] ++
    ((rt.saved.zipIdx.filter fun (r, _) => r ∉ rt.unrestored).map fun (r, k) =>
      Instr.ldr .x (BitVec.ofNat 5 r) (saveAt k)) ++
    [.ldr .x 30 (saveAt 10), .ret 30]

/-- `mp_mac_sys`. Block 0 is where `write` or `read` returns, block 1 where `__error` returns,
block 2 calls `_exit`, and block 3 is a branch to itself after it. -/
def sysFn (rt : Rt := {}) : Asm.Fn arch where
  name := Mac.sysSym
  entry :=
    symAddr 9 saveSym ++ ops (saveIs rt) ++ gotBase ++
    ops [.addImm true true true 31 8 93 false] ++ [.fix .cond19 (.bcond .eq 0) (.label 2)] ++
    ops (pickIs rt) ++ callX16 0
  blocks := [
    -- 0: the result of `write` or `read` is in `x0`
    symAddr 9 saveSym ++ ops [.str .x 0 (saveAt 11)] ++ gotBase ++ ops [slot rt 3] ++ callX16 1,
    -- 1: the address of `errno` is in `x0`
    ops (errnoIs rt) ++ symAddr 9 saveSym ++ ops (restoreIs rt),
    -- 2
    ops [slot rt 2] ++ callX16 3,
    -- 3
    [.fix .branch26 (.b false 0) (.label 3)]]

/-! ## The model of the system -/

/-- The macOS process model: the Linux system calls of `A64.linux`, which only the model code of
`libPage` makes, 16 KiB pages, and a stack below `A64.Mac.stackTop`. At entry every register but
`sp` is zero, which is what the start sequence makes true. -/
def macos : Abi isa := { linux with pageBits := 14, stackTop := Mac.stackTop }

/-- The address of the page of model code that stands for libSystem. It lies in the 4 GiB that the
file reserves as `__PAGEZERO`, so the model's pages lie below the image and below the stack. -/
def libBase : UInt64 := 0xffff8000

/-- The address of the page that holds the model's `errno`, the page after `libPage`. -/
def errnoAddr : UInt64 := libBase + 0x4000

/-- A word that decodes to no modelled instruction, `udf #0`, where the model gets stuck. -/
def stuck : List UInt8 := [0, 0, 0, 0]

/-- The registers that a libSystem function may change besides `x0`, set to a fixed value, and
the flags, set by `subs xzr, xzr, xzr`. -/
def clobber : List Instr :=
  (List.range 17).map (fun k => .mov .z true (BitVec.ofNat 5 (k + 1)) 0x5a5a 0) ++
    [.addReg true true true 31 31 31]

/-- The check of `sp` that starts a model function: `x9` gets `sp` modulo 16, and the function
branches `off` instructions ahead of the `cbnz` unless it is zero. -/
def alignPre (off : Nat) : List Instr :=
  [Instr.addImm true false false 9 31 0 false, .bfm false true 9 9 0 3,
    .cbz true true 9 (BitVec.ofNat 19 off)]

/-- The instructions of a model function, which branch to the stuck word after the function unless
`sp` is a multiple of 16 and then run `body`. -/
def alignedIs (body : List Instr) : List Instr := alignPre (body.length + 1) ++ body

theorem flatMap_bytes_length : ∀ is : List Instr, (is.flatMap bytes).length = 4 * is.length
  | [] => rfl
  | i :: is => by rw [List.flatMap_cons, List.length_append, bytes_length, flatMap_bytes_length is,
      List.length_cons]; omega

/-- The bytes of a model function, `alignedIs body` followed by the stuck word. -/
def aligned (body : List Instr) : List UInt8 := (alignedIs body).flatMap bytes ++ stuck

/-- `adr d, errno` at instruction `k` of the model function at `libBase + 512 n`. -/
def adrErrno (n k : Nat) (d : Reg) : Instr :=
  .adr false d (BitVec.ofNat 21 (0x4000 - 512 * n - 4 * k))

/-- `write(fd, buf, n)` or `read` (Linux number `nr`, model function `n`): the Linux call; when it
returns an error word `-e`, `errno` becomes `e` and the result `-1`; then the registers the
convention lets a callee change get a fixed value, and the function returns. -/
def fileIoBody (n : Nat) (nr : BitVec 16) : List Instr :=
  [.mov .z true 8 nr 0, .svc 0, .addImm true false true 31 0 4095 false,
    .addReg true true false 9 31 0, adrErrno n 7 10, .ldr .w 11 (.uimm 10 0),
    .csel .csel true 11 9 11 .cs, .str .w 11 (.uimm 10 0), .mov .n true 9 0 0,
    .csel .csel true 0 9 0 .cs] ++ clobber

/-- The bytes of `write` or `read`. -/
def fileIo (n : Nat) (nr : BitVec 16) : List UInt8 := aligned (fileIoBody n nr ++ [.ret 30])

/-- `_exit(code)`: the Linux call `exit(x0)`, after which the model is stuck. -/
def exitFn : List UInt8 := aligned [.mov .z true 8 93 0, .svc 0]

/-- `__error()`: the address of `errno`. -/
def errorBody : List Instr := [adrErrno 3 0 0] ++ clobber

/-- The bytes of `__error`. -/
def errorFn : List UInt8 := (errorBody ++ [Instr.ret 30]).flatMap bytes

/-- The model functions in the order of the imports, `write`, `read`, `_exit` and `__error`,
each at a multiple of 512 bytes from `libBase`. -/
def libFns : List (List UInt8) := [fileIo 0 64, fileIo 1 63, exitFn, errorFn]

/-- The address of model function `k`. -/
def libAddr (k : Nat) : UInt64 := libBase + UInt64.ofNat (512 * k)

set_option maxRecDepth 20000 in
/-- Each model function fits in its 512 bytes. -/
theorem libFns_fit : libFns.all (·.length ≤ 512) = true := by decide

/-- The page of model code, read and execute. -/
def libPage : Segment where
  vaddr := libBase
  bytes := (libFns.map fun f => f ++ List.replicate (512 - f.length) 0).flatten
  memSize := 0x4000
  perm := Perm.rx

/-- The page of the model's `errno`, read and write, zero at the start. -/
def libData : Segment where
  vaddr := errnoAddr
  bytes := []
  memSize := 0x4000
  perm := Perm.rw

/-- Where the model's libSystem has each function. -/
def libResolve (lib f : List UInt8) : Option UInt64 :=
  if lib = MachO.libSystemPath then
    match (MachO.Config.a64MacosLib.imports.zip (List.range 4)).find? (·.1 = f) with
    | some (_, k) => some (libAddr k)
    | none => none
  else none

/-! ## The platform of the selector -/

/-- The address of the GOT of an image whose region `mp_mac_end` is at `e`, which is
`e + endSize` rounded up to 16 KiB, as `gotBase` computes it. -/
def gotAt (e : UInt64) : UInt64 := (e + 0x400f) >>> 14 <<< 14

/-- The bytes of the GOT: the addresses of the four model functions, in order. -/
def gotBytes : List UInt8 := (List.range 4).flatMap fun k => natBytes 8 (libAddr k).toNat

/-- The bytes `bs` at `a` in `m`, readable and not writable, so that no store changes them. -/
def Fixed (m : Memory) (a : UInt64) (bs : List UInt8) : Prop :=
  ∀ i < bs.length, m.readable (a + UInt64.ofNat i) = true ∧ m.writable (a + UInt64.ofNat i) = false ∧
    m.bytes (a + UInt64.ofNat i) = bs.getD i 0

theorem Fixed.frame {m m' : Memory} {a : UInt64} {bs : List UInt8} (h : Fixed m a bs)
    (hF : Memory.Frame m m') : Fixed m' a bs := fun i hi => by
  obtain ⟨h1, h2, h3⟩ := h i hi
  have hw : m'.writable (a + UInt64.ofNat i) = m.writable (a + UInt64.ofNat i) := by
    simp [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  have hr : m'.readable (a + UInt64.ofNat i) = m.readable (a + UInt64.ofNat i) := by
    simp [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  exact ⟨hr.trans h1, hw.trans h2, (hF.2.2 _ h2).trans h3⟩

/-- The `saveSize` bytes at `b` lie above the first 4 GiB, so above the model's pages, without
wrapping, and are readable and writable. -/
def SaveAt (m : Memory) (b : UInt64) : Prop :=
  2 ^ 32 ≤ b.toNat ∧ b.toNat + saveSize < 2 ^ 64 ∧
    ∀ i < saveSize, m.readable (b + UInt64.ofNat i) = true ∧ m.writable (b + UInt64.ofNat i) = true

/-- `mp_mac_save` is at a place that `SaveAt` describes. -/
def SaveOk (symTab : String → Option UInt64) (m : Memory) : Prop :=
  ∀ b, symTab saveSym = some b → SaveAt m b

/-- What the routine relies on in memory: the model code at `libBase`, executable and fixed, the
GOT after the image holding the model functions' addresses, the `errno` word readable and
writable, and `mp_mac_save` as `SaveOk` says. -/
def Sys (symTab : String → Option UInt64) (m : Memory) : Prop :=
  (m.CodeAt libBase libPage.bytes ∧ Fixed m libBase libPage.bytes) ∧
    (∀ e, symTab endSym = some e → Fixed m (gotAt e) gotBytes) ∧
    (∀ i < 4, m.readable (errnoAddr + UInt64.ofNat i) = true ∧
      m.writable (errnoAddr + UInt64.ofNat i) = true) ∧ SaveOk symTab m

theorem Sys.frame {symTab : String → Option UInt64} {m m' : Memory} (h : Sys symTab m) (hF : Memory.Frame m m') :
    Sys symTab m' := by
  obtain ⟨⟨hc, hx⟩, hg, he, hs⟩ := h
  have hpw : ∀ a, m'.writable a = m.writable a ∧ m'.readable a = m.readable a := fun a => by
    simp [Memory.writable, Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]
  refine ⟨⟨?_, hx.frame hF⟩, fun e he' => (hg e he').frame hF, fun i hi => ?_, fun b hb => ?_⟩
  · have key : ∀ (bs : List UInt8) (a : UInt64), m.CodeAt a bs →
        (∀ i < bs.length, m.writable (a + UInt64.ofNat i) = false) → m'.CodeAt a bs := by
      intro bs
      induction bs with
      | nil => intro _ _ _; trivial
      | cons b bs ih =>
        intro a ⟨hxa, hb, hr⟩ hw
        have hx' : m'.executable a = m.executable a := by
          simp [Memory.executable, Memory.permAt, Memory.page, hF.1, hF.2.1]
        have hw0 := hw 0 (by simp)
        rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at hw0
        refine ⟨hx'.trans hxa, (hF.2.2 a hw0).trans hb, ih (a + 1) hr fun i hi => ?_⟩
        have := hw (i + 1) (by simp; omega)
        rw [show a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i + 1) by
          rw [UInt64.add_assoc]; congr 1; simp [UInt64.add_comm]]
        exact this
    exact key _ _ hc fun i hi => (hx i hi).2.1
  · have hw : m'.writable (errnoAddr + UInt64.ofNat i) = m.writable (errnoAddr + UInt64.ofNat i) := by
      simp [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]
    have hr : m'.readable (errnoAddr + UInt64.ofNat i) = m.readable (errnoAddr + UInt64.ofNat i) := by
      simp [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]
    exact ⟨hr.trans (he i hi).1, hw.trans (he i hi).2⟩
  · obtain ⟨h1, h2, h3⟩ := hs b hb
    exact ⟨h1, h2, fun i hi => by rw [(hpw _).1, (hpw _).2]; exact h3 i hi⟩

/-- The bytes a system call writes besides its own: `mp_mac_save` and the `errno` word. -/
def Scr (symTab : String → Option UInt64) (_lo : Nat) (_sp y : UInt64) : Prop :=
  (∃ b, symTab saveSym = some b ∧ ∃ i < saveSize, y = b + UInt64.ofNat i) ∨
    ∃ i < 4, y = errnoAddr + UInt64.ofNat i

/-- The longest run of the routine and the model code, from `bl mp_mac_sys` to the instruction
after it: `bl`, the routine's entry (28), `write` or `read` (32), the routine's block 0 (12),
`__error` (20) and block 1 (19). -/
def sysSteps : Nat := 112

/-- The run of `exit`: `bl`, the entry up to the branch to block 2 (21), block 2 (3) and `_exit`
up to its system call (5). -/
def exitSteps : Nat := 30

/-- The macOS platform of the register selector, with the routine of settings `rt`: a system call
is `bl mp_mac_sys`, the routine and the start function are added after the selected functions,
and `mp_mac_save` and `mp_mac_end` after `mp_mem`. -/
def plat (rt : Rt := {}) : RegAlloc.A64Reg.Plat where
  trap := .fix .branch26 (.b true 0) (.sym Mac.sysSym)
  sysSteps := sysSteps
  exitSteps := exitSteps
  extraFns ms := [Mac.startFn ms, sysFn rt]
  extraBss := [(saveSym, saveSize), (endSym, endSize)]
  sys := Sys
  sys_frame _ _ _ h hF := h.frame hF
  scr := Scr
  keepsRa := false

/-- A program selected on `plat` with the start function, which `plat` adds first of its two
functions, as the entry function, so that its object exports `mp_mac_start`. -/
def startMain (A : Asm.Prog arch) : Asm.Prog arch := { A with main := A.funs.length - 2 }

/-- The format of arm64 macOS through libSystem: the Mach-O writer with the four imports, and as
loader model `MachO.loadSys`, which maps the program, its GOT filled with the addresses of the
model functions, the model code and `errno`, and starts the process after the start sequence. -/
def fmt : Format isa macos where
  write := MachO.write MachO.Config.a64MacosLib macos.pageBits macos.stackTop
  load := MachO.loadSys MachO.Config.a64MacosLib macos libResolve [libPage, libData] Mac.startAt

/-- The bytes of stack the Mach-O file asks for beyond the proved bound, for the frames of the
libSystem functions, which the model does not count. -/
def libStack : Nat := 0x10000

/-- The linker settings: 16 KiB pages filled to the end, the code above `__PAGEZERO` and the
header page, the entry at `mp_mac_start`, and the stack bound with `libStack` more, rounded up to
whole pages. -/
def linkConfig (stackSize : Nat) : Link.Config :=
  { pageBits := 14, stackTop := macos.stackTop, base := 2 ^ 32 + 2 ^ 14, entry := Mac.startSym,
    stackSize := (stackSize + libStack + 2 ^ 14 - 1) / 2 ^ 14 * 2 ^ 14, fullPages := true }

/-- The instructions a system call adds to its block: `bl` and the routine's longest path, which
is that of `write` or `read` (59 instructions), and the model code of `write` or `read` (32) and of
`__error` (20), less the `svc` that `bl` replaces. -/
def sysInstrs : Nat := 111

/-- The cost model, which is `A64.costModel` with `ext` raised by `sysInstrs`. -/
def costModel : CostModel := { A64.costModel with ext := A64.costModel.ext + sysInstrs }

end Millipede.A64.MacLib
