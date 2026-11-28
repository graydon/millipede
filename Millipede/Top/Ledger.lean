module

public import Millipede.Top.Compile

@[expose] public section

/-!
# The assumption ledger

`ledger` renders the trust table for one compiled image. It names the program and its externs,
the target and its models, the theorem that covers the bytes and the open claims it depends on,
the quantities it bounds, which are the stack bytes and the instructions per reactor step, and
what is trusted and what is checked. `mpc` writes the ledger next to the bytes.

The trust table is described in doc/design/trust.md.
-/

namespace Millipede

/-- The extern symbols that a term calls, with repetitions. -/
def Exp.externs : {Γ : List Ty} → {t : Ty} → Exp [] Γ t → List String
  | _, _, .atom _ => []
  | _, _, .let_ e₁ e₂ => e₁.externs ++ e₂.externs
  | _, _, .ite _ e₁ e₂ => e₁.externs ++ e₂.externs
  | _, _, .prim _ _ => []
  | _, _, .callB _ body _ => body.externs
  | _, _, .ok _ => []
  | _, _, .err _ => []
  | _, _, .match_ _ eE eO => eE.externs ++ eO.externs
  | _, _, .ext sig _ => [sig.sym]
  | _, _, .extMut sig _ k => sig.sym :: k.externs
  | _, _, .mk _ _ => []
  | _, _, .read _ => []
  | _, _, .assign _ _ k => k.externs
  | _, _, .case _ _ eP eQ => eP.externs ++ eQ.externs
  | _, _, .put _ _ _ k => k.externs
  | _, _, .take (dflt := _) _ _ k => k.externs
  | _, _, .borrowShr _ body k => body.externs ++ k.externs
  | _, _, .borrowMut _ body k => body.externs ++ k.externs
  | _, _, .callRefB _ _ body _ k => body.externs ++ k.externs
  | _, _, .guard _ => []
  | _, _, .loop _ _ _ c body k => c.externs ++ body.externs ++ k.externs

/-- Removes repetitions, keeping the first occurrence. -/
def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The extern symbols that a program calls, each once. -/
def Program.externs (p : Program) : List String := dedup (p.init.externs ++ p.step.externs)

/-- The open claims that the theorem covering the bytes of a program depends on. There are none,
because `compile_sound` covers every image `compile` produces without hypotheses. -/
def openClaims : List (String × String) := []

/-- What the ledger says about a target. It names the theorem that covers the target's images and
whether that theorem has hypotheses, the target's models, the frame and cost models, the
stack-pointer register, and the trust statements of the target, each of which names its evidence.
`Tests/Ledger.lean` checks that every script and test file named exists. -/
structure LedgerTarget where
  thm : String
  /-- the hypotheses of the theorem beyond those of `CompileSound.Statement` -/
  hyp : String := "no hypotheses"
  isa : String
  abi : String
  /-- the executable format and its loader model -/
  fmt : String
  /-- the file of the loader model -/
  loaderFile : String
  phi : FrameModel
  phiName : String
  kappa : CostModel
  kappaName : String
  sp : String
  abiText : List String
  /-- the ISA model and its evidence -/
  isaText : List String
  /-- how the images are run, and whether a model run is compared with the source -/
  runText : List String
  /-- the loader model's page, stack top and user-space top -/
  loaderText : List String
  /-- the modules in which `bv_decide` is used, which are those `#audit` allows it in -/
  trustedEnc : String

/-- The ledger's view of `t`, which is that of `x64Linux` unless `t` is another known target. -/
def LedgerTarget.of (t : Target) : LedgerTarget :=
  if t.name == x64Windows.name then
    { thm := "Millipede.compile_sound_windows",
      hyp := "for the oracles of Oracle.WinResults only", isa := "Millipede.X64.isa",
      abi := "Millipede.X64.Win.windows", fmt := "PE32+ Millipede.X64.Win.fmt",
      loaderFile := "Millipede/Object/Pe/Load.lean, Pe.loadSys", phi := X64.Win.φ,
      phiName := "X64.Win.phi", kappa := X64.Win.κ, kappaName := "X64.Win.kappa", sp := "rsp",
      abiText := [
        "- System model Millipede.X64.Win.windows with the model of kernel32.dll (X64.Win.k32Page): the",
        "  program calls ExitProcess, GetStdHandle, WriteFile and ReadFile through the import address table",
        "  by the Windows x64 convention; each model function checks the stack alignment and the null",
        "  OVERLAPPED pointer, writes its shadow space, makes the Linux-shaped call (exit, write or read of",
        "  descriptor -10 - handle) and returns as the Windows function does. Evidence: scripts/win-check.sh",
        "  compares runs under wine with the x64 Linux images and the model's runs with the Linux model's.",
        "  The theorem assumes every result word of the oracle is below 2^63 or equals 2^64 - 1, since a",
        "  failed WriteFile or ReadFile returns 2^64 - 1."],
      isaText := [
        "- ISA model (Millipede/Target/X64/*): x64 subset, canonical encodings only. Evidence: objdump cross-check",
        "  (scripts/x64-encode-check.sh) and co-simulation with qemu (scripts/cosim.sh)."],
      runText := [
        "  Evidence: scripts/win-check.sh runs the images under wine and the model (Tests/Platforms.lean)."],
      loaderText := [
        "  - the OS page size is 4096; the image is mapped at its preferred base 0x140000000 with its headers",
        "    and import section, and the import slots hold the addresses of the model functions;",
        "  - the process starts after the start sequence at the entry point, with every register 0 but rsp;",
        "  - the stack is the image's stack size directly below 0x7ffffffe0000 (the file asks for 64 KiB",
        "    more for the frames of kernel32.dll and 64 KiB more for the loader's);"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this target uses" }
  else if t.name == arm64MacOS.name then
    { thm := "Millipede.compile_sound_macos", isa := "Millipede.A64.isa",
      abi := "Millipede.A64.MacLib.macos", fmt := "Mach-O Millipede.A64.MacLib.fmt",
      loaderFile := "Millipede/Object/MachO/Load.lean, MachO.loadSys", phi := A64.φ,
      phiName := "A64.phi", kappa := A64.MacLib.κ, kappaName := "A64.MacLib.kappa", sp := "sp",
      abiText := [
        "- System model Millipede.A64.MacLib.macos with the model of libSystem (A64.MacLib.libPage): the program",
        "  calls write, read, _exit and __error through the GOT that dyld fills; each model function checks",
        "  that sp is 16-byte aligned, makes the Linux-shaped call, stores the error number in errno and",
        "  returns -1 on an error, and overwrites x1 to x17 and the flags. All registers are 0 at entry except",
        "  sp. Evidence: scripts/macos-check.sh compares the model's runs with the arm64 Linux model's;",
        "  scripts/macos-run.sh runs the images on a Mac."],
      isaText := [
        "- ISA model (Millipede/Target/A64/*): an AArch64 subset, one 32-bit word per instruction. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/a64-encode-check.sh) and native",
        "  co-simulation of random instruction sequences against the model (scripts/a64-cosim.sh)."],
      runText := [
        "  Evidence: scripts/macos-check.sh checks the images with llvm-readobj, llvm-otool, llvm-objdump and",
        "  scripts/macho.py and runs the model (Tests/Platforms.lean); scripts/macos-run.sh runs them on a Mac."],
      loaderText := [
        "  - the model maps memory in pages of 16384 bytes, the program at the addresses in the file",
        "    (macOS slides it), and checks the ad-hoc code signature;",
        "  - the GOT holds the addresses of the model functions of libSystem, mapped at 0xffff8000 with",
        "    the page of errno after them;",
        "  - the process starts after the start sequence at the entry point, with every register 0 but sp;",
        "  - the stack is LC_MAIN's stack size less 512 KiB for dyld directly below 0x7ff000000000, and the",
        "    file asks for 64 KiB more for the frames of libSystem;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean" }
  else if t.name == rv64Linux.name then
    { thm := "Millipede.compile_sound_rv64", isa := "Millipede.RV64.isa",
      abi := "Millipede.RV64.linux", fmt := "static ELF64 Millipede.Elf.rv64Linux",
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := RV64.Select.φ,
      phiName := "RV64.Select.phi", kappa := RV64.κ, kappaName := "RV64.kappa", sp := "sp",
      abiText := [
        "- ABI model Millipede.RV64.linux: ecall with the number in a7: exit = 93 (a0), write = 64 (a0, a1, a2),",
        "  read = 63 (a0, a1, a2; the kernel writes the bytes the oracle supplies to [a1, a1 + a2));",
        "  result in a0; all registers 0 at entry except sp."],
      isaText := [
        "- ISA model (Millipede/Target/RV64/*): an RV64IM subset without compressed instructions. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/rv64-encode-check.sh) and co-simulation",
        "  of hand-written cases with qemu-riscv64 (scripts/rv64-cosim.sh)."],
      runText := [
        "  Evidence: MP_TARGET=rv64-linux scripts/mpc-check.sh runs the images under qemu-riscv64 -cpu rv64,c=false."],
      loaderText := [
        "  - the OS page size is 4096 (2^abi.pageBits);",
        "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to pages, at most 4 MiB) directly below",
        "    0x3ffffff000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
        "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^38 - 2^12 of Sv39;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this target uses" }
  else if t.name == arm64Linux.name then
    { thm := "Millipede.compile_sound_arm64", isa := "Millipede.A64.isa",
      abi := "Millipede.A64.linux", fmt := "static ELF64 Millipede.Elf.a64Linux",
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := A64.φ,
      phiName := "A64.phi", kappa := A64.κ, kappaName := "A64.kappa", sp := "sp",
      abiText := [
        "- ABI model Millipede.A64.linux: svc #0 with the number in x8: exit = 93 (x0), write = 64 (x0, x1, x2),",
        "  read = 63 (x0, x1, x2; the kernel writes the bytes the oracle supplies to [x1, x1 + x2));",
        "  result in x0; all registers 0 at entry except sp. Evidence: scripts/loader-a64.sh compares the",
        "  model's initial state with the kernel's (gdb, natively)."],
      isaText := [
        "- ISA model (Millipede/Target/A64/*): an AArch64 subset, one 32-bit word per instruction. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/a64-encode-check.sh), native co-simulation",
        "  of random instruction sequences against the model (scripts/a64-cosim.sh), the ELF layer against",
        "  readelf, eu-elflint and ld.lld (scripts/a64-elf-check.sh), and native runs of the differential",
        "  suite (scripts/differential-a64.sh)."],
      runText := [
        "  Evidence: MP_TARGET=arm64-linux scripts/mpc-check.sh runs the images natively (the host is aarch64);",
        "  Tests/Top.lean compares the model run with the source."],
      loaderText := [
        "  - the model maps memory in pages of 65536 bytes (2^abi.pageBits, the layout's alignment); kernels",
        "    use 4, 16 or 64 KiB pages, and every segment is padded in the file to whole 64 KiB, so each",
        "    of them maps every byte of the model's pages;",
        "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to 64 KiB, at most 4 MiB) directly below",
        "    0x7fffff0000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
        "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^39 - 2^16;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean" }
  else
    { thm := "Millipede.compile_sound", isa := "Millipede.X64.isa",
      abi := "Millipede.X64.linux", fmt := "static ELF64 Millipede.Elf.x64Linux",
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := X64.φ,
      phiName := "X64.phi", kappa := X64.κ, kappaName := "X64.kappa", sp := "rsp",
      abiText := [
        "- ABI model Millipede.X64.linux: exit = syscall 60 (rdi), write = syscall 1 (rdi, rsi, rdx),",
        "  read = syscall 0 (rdi, rsi, rdx; the kernel writes the bytes the oracle supplies to [rsi, rsi + rdx));",
        "  result in rax; all registers 0 at entry except rsp."],
      isaText := [
        "- ISA model (Millipede/Target/X64/*): x64 subset, canonical encodings only. Evidence: objdump cross-check",
        "  (scripts/x64-encode-check.sh) and co-simulation with qemu (scripts/cosim.sh)."],
      runText := [
        "  Evidence: scripts/mpc-check.sh runs the images under qemu; Tests/Top.lean compares the model run with the source."],
      loaderText := [
        "  - the OS page size is 4096 (2^abi.pageBits);",
        "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to pages, at most 4 MiB) directly below",
        "    0x7ffffffff000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
        "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^47 - 2^12;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this theorem depends on" }

/-- The backend passes that the ledger names for `t` under options `o`, which are the allocation
with its kind of locations and the selector, as the backend runs them. -/
def backendText (t : Target) (o : Compile.Options) : String :=
  if t.name == arm64Linux.name || t.name == arm64MacOS.name then
    let k := Compile.a64K o
    let c := Compile.a64C o
    let cregs := ["x4", "x5", "x6", "x7", "x10", "x11", "x12", "x13", "x14", "x8", "x3", "x2", "x1", "x0"]
    let cs := if c = 0 then "" else s!" and {c} caller-saved register locations ({" ".intercalate (cregs.take c)}, not live across an instruction that destroys them)"
    let alloc := if !o.regalloc then "no register allocation (frame slots as linearized), "
      else if k + c = 0 then "validated register allocation with 0 register locations (frame slots only; RegAlloc.check, a refused proposal is not used), "
      else s!"validated register allocation with {k} register locations x19..x{18 + k}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := if c = 0 then s!"select (A64Reg.select {k}; slot locations if it refuses)"
      else s!"select (A64Reg.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then A64Reg.select {k} {c}, A64Reg.select {k} 0 or slot locations)"
    alloc ++ sel
  else if t.name == rv64Linux.name then
    let k := Compile.rv64K o
    let c := Compile.rv64C o
    let pregs := ["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s0"]
    let cregs := ["t5", "t6", "a4", "a5", "a6", "a7", "a0", "a1", "a2", "a3"]
    let cs := if c = 0 then "" else s!" and {c} caller-saved register locations ({" ".intercalate (cregs.take c)}, not live across an instruction that destroys them)"
    let alloc := if !o.regalloc then "no register allocation (frame slots as linearized), "
      else if k + c = 0 then "validated register allocation with 0 register locations (frame slots only; RegAlloc.check, a refused proposal is not used), "
      else s!"validated register allocation with {k} register locations {" ".intercalate (pregs.take k)}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := if c = 0 then s!"select (RV64.Select.select {k}; slot locations if it refuses)"
      else s!"select (RV64.Select.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then RV64.Select.select {k} {c}, RV64.Select.select {k} 0 or slot locations)"
    alloc ++ sel
  else
    let k := Compile.x64K o
    let c := Compile.x64C o
    let regs := ["rbx", "rbp", "r12", "r13", "r14", "r15"].take k
    let cs := if c = 0 then "" else s!" and {c} caller-saved register locations ({" ".intercalate (["r8", "r9", "r10", "rdi", "rsi", "rdx"].take c)}, not live across an instruction that destroys them)"
    let alloc := if !o.regalloc then "no register allocation (frame slots as linearized), "
      else if k + c = 0 then "validated register allocation with 0 register locations (frame slots only; RegAlloc.check, a refused proposal is not used), "
      else s!"validated register allocation with {k} register locations {" ".intercalate regs}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := if c = 0 then s!"select (X64.select {k}; slot locations if it refuses)"
      else s!"select (X64.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then X64.select {k} {c}, X64.select {k} 0 or slot locations)"
    alloc ++ sel

/-- What the ledger says about the program, computed from the source by `Ledger.Facts.of`: its
extern symbols, its static memory, its stack bound and the instructions of its reactor steps 0
and 1 under the target's models. -/
structure Ledger.Facts where
  externs : List String
  memBytes : Nat
  stack : Nat
  cost0 : Nat
  cost1 : Nat

/-- The ledger's facts about `p` for target `t`, with the instructions counted for the oracle
answering 0. -/
def Ledger.Facts.of (p : Program) (t : Target) : Ledger.Facts :=
  let L := LedgerTarget.of t
  let ω0 : Oracle := ⟨fun _ _ => ⟨0, []⟩⟩
  { externs := p.externs, memBytes := p.memBytes,
    stack := p.stackBytes L.phi, cost0 := p.stepCost 0 ω0 L.kappa,
    cost1 := p.stepCost 1 ω0 L.kappa }

/-- The stack size that the image `b` compiled for `t` asks for, as the loader model's parser reads
it from the file. `compile_stack_tight` proves that the machine's stack stays within the stack
size of the image that `compile` writes. -/
def imageStack (t : Target) (b : ByteArray) : Option Nat :=
  if t.name == arm64Linux.name then
    (Elf.parse Elf.Config.a64Linux A64.linux.pageBits A64.linux.stackTop b.data.toList).map
      (·.stackSize)
  else if t.name == rv64Linux.name then
    (Elf.parse Elf.Config.rv64Linux RV64.linux.pageBits RV64.linux.stackTop b.data.toList).map
      (·.stackSize)
  else
    (Elf.parse Elf.Config.x64Linux X64.linux.pageBits X64.linux.stackTop b.data.toList).map
      (·.stackSize)

/-- The theorem that bounds the stack of an image compiled for `t` by the image's stack size. -/
def stkThm (t : Target) : String :=
  if t.name == arm64Linux.name then "Millipede.compile_stack_tight_arm64"
  else if t.name == rv64Linux.name then "Millipede.compile_stack_tight_rv64"
  else "Millipede.compile_stack_tight"

/-- The ledger's trusted statements about the C functions `cs`: each takes at most its declared
cost and stack, and a function without one leaves the program's work or stack without a bound. -/
def cLines (cs : List (String × CExt)) : List String :=
  if cs.isEmpty then [] else
  let names (f : CExt → Bool) := ", ".intercalate (cs.filter (f ·.2) |>.map (·.1))
  ["- C functions (Millipede/Extern/CExt.lean): each C function listed with the externs takes at most its",
   "  declared cost in instructions and at most its declared stack in bytes, counted from the stack pointer",
   "  at the call with everything it calls included; the oracle gives its result and the bytes it writes."] ++
  (if cs.all (·.2.cost.isSome) then []
   else [s!"- Work unbounded: no declared cost for {names (·.cost.isNone)}."]) ++
  (if cs.all (·.2.stack.isSome) then []
   else [s!"- Stack unbounded: no declared stack for {names (·.stack.isNone)}."])

/-- The ledger for the instance `name` described by `desc`, with the facts `f`, compiled for `t`
to `size` bytes whose image asks for `stk` bytes of stack. `safeThm` names the proof of `p.Safe`
that the driver checked, `o` gives the compiler's options, `opt` the Core passes that ran, and
`cexts` the C functions the program calls with what it assumes about them. -/
def ledgerOf (name desc : String) (f : Ledger.Facts) (size : Nat) (safeThm : String := "")
    (t : Target := x64Linux) (o : Compile.Options := {}) (opt : String := "none")
    (stk : Option Nat := none) (cexts : List (String × CExt) := []) : String :=
  let L := LedgerTarget.of t
  let dflt := o.regalloc && o.regs == ({} : Compile.Options).regs && o.opt == Opt.Config.all
  let L := if dflt then L else { L with thm := "Millipede.compileWith_sound" }
  let comp := if dflt then "compile"
    else s!"(compileWith \{ regalloc := {o.regalloc}, regs := {o.regs}, opt := {o.opt.on} })"
  let ext := f.externs
  let κ := L.kappa
  let costLines : List String := [
    s!"  - instructions: reactor step 0 (init) <= {f.cost0}, every later step <= {f.cost1}",
    s!"    (for the oracle answering 0; the bound p.stepCost k omega {L.kappaName} is per oracle)",
    "    and the machine's work adds the kernel's declared cost of each system call the step makes",
    s!"    (cost model {L.kappaName}: atom {κ.atom}, let {κ.let_}, ite {κ.ite}, prim {κ.prim}, div {κ.div}, loop {κ.loop}, iter {κ.iter}, call {κ.call}, ctor {κ.ctor}, match {κ.match_}, ext {κ.ext}, word {κ.word}, place {κ.place}, mem {κ.mem})",
    s!"  (compile checked the instruction budget of the selected code against {L.kappaName}.)"]
  let thm : List String := [
      "pipeline  : values in byte memory, root in static storage mp_mem: lower, linearize,",
      s!"            {backendText t o},",
      "            budget check, assemble, link, write;",
      s!"            static data region {f.memBytes} bytes",
      "",
      "== What is proved about these bytes ==",
      s!"{L.thm} ({L.hyp}): the {if L.hyp == "no hypotheses" then "full " else ""}statement CompileSound.Statement {comp}",
      s!"  {t.name} (Millipede/Top/Statement.lean). Lawfulness holds by construction: every lens, constructor",
      "  and split of the program carries a certificate that it agrees with the byte layout, which compile",
      "  checked (Exp.certified; Millipede.compile_lawful). With the program's safety, the bytes load, and",
      "  for every oracle the machine never gets stuck, its event trace equals the source trace p.events,",
      (match stk with
       | some n =>
         s!"  {L.sp} stays within the image's stack size of {n} bytes below its start ({if dflt then stkThm t else "Millipede.compileWith_stack_of_backend"}), " ++
           s!"which is at most p.stackBytes {L.phiName} = {f.stack}, and:"
       | none =>
         if cexts.all (·.2.stack.isSome) then
           s!"  {L.sp} stays within p.stackBytes {L.phiName} = {f.stack} bytes below its start, and:"
         else s!"  {L.sp} has no stack bound, because a C function listed with the externs declares no stack, and:")] ++
      costLines ++ [
      "  compile also checked (decidably): the lowered fragment (Exp.memOk; references are pointers,",
      "  justified by the borrow checker Program.wf, which implies the block rule), the certificates of",
      "  the building blocks (Exp.certified); the Lin stack bound <= p.stackBytes is a theorem",
      "  (Lin.linearize_stackBytes_le)."]
  let lines : List String := [
    "Millipede assumption ledger (doc/design/trust.md)",
    "",
    s!"program   : {name} -- {desc}",
    s!"externs   : {if ext.isEmpty then "none" else ", ".intercalate (ext.map fun e =>
      match cexts.lookup e with
      | some x => s!"{e} (C function, cost {x.costText}, stack {x.stackText})"
      | none => s!"{e} (kernel {κ.sys.describe e})")}",
    s!"target    : {t.name} (ISA model {L.isa}, ABI model {L.abi}, {L.fmt})",
    s!"image     : {size} bytes",
    s!"optimised : {opt} (Core passes; the theorem covers every configuration)",
    s!"safety    : {if safeThm.isEmpty then "NOT CHECKED" else safeThm ++ " : p.Safe (proved; the premise of compile_sound)"}"] ++
    thm ++ [
    "",
    "== Open claims (doc/open-claims.md) =="] ++
    (if openClaims.isEmpty then ["none"] else openClaims.map (fun (n, d) => s!"- {n}: {d}")) ++ [
    "",
    "== Trusted ==",
    s!"- Lean kernel. bv_decide is used only in {L.trustedEnc}; #audit refuses it in any other module and",
    "  scripts/audit.sh lists the lemmas the theorem depends on.",
    "- Lean's compiler and runtime, to execute `compile` (these bytes come from running it natively)."] ++
    L.runText ++ L.isaText ++ L.abiText ++ [
    s!"- Loader / process-entry model ({L.loaderFile}):"] ++ L.loaderText ++ [
    "    a segment's bytes beyond its file size are zero (.bss);",
    "  - argv/envp/auxv and the vDSO are not modelled (the program never reads them).",
    "- Extern bindings: the oracle answers `write` and `read` with an arbitrary result word and `read` with",
    "  arbitrary bytes (any oracle is allowed, so every OS answer, every input, is covered); `exit` ends the trace.",
    "- Kernel costs (Millipede/Extern/SysCost.lean, SysCost.std): the kernel's work for each extern call is at",
    "  most its declared bound, listed with the externs above; the machine model does not run the kernel.",
    "- The statement: CompileSound.Statement (Millipede/Top/Statement.lean). Review."] ++
    cLines cexts ++ [
    "",
    "== Not trusted (proved) ==",
    "mp def elaboration (each function re-checked by the kernel), lower (the open claims above, if any),",
    "linearize, the register-allocation checker (the allocator itself is untrusted: a proposal the checker",
    "refuses is not used), select, assemble, link, the writer, the arena library (Millipede/Lib)."]
  "\n".intercalate lines ++ "\n"

/-- The ledger for program `p`, the instance `name` described by `desc`, compiled for `t` to
`size` bytes, as `ledgerOf` renders it with the facts of `p`. -/
def ledger (name desc : String) (p : Program) (size : Nat) (safeThm : String := "")
    (t : Target := x64Linux) (o : Compile.Options := {}) (opt : String := "none") : String :=
  ledgerOf name desc (Ledger.Facts.of p t) size safeThm t o opt (cexts := p.cExts)

end Millipede
