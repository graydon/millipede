module

public import Millipede.Top.Ledger
public import Millipede.Top.CompileOther

@[expose] public section

/-!
# The ledger of the targets other than x64 Linux

The ledger's view, backend passes, image stack and stack theorem of the arm64 Linux, RV64 Linux,
x64 Windows and arm64 macOS targets, frozen in the library `MillipedeOther` with their backends.
-/

namespace Millipede

/-- The ledger's view of `t`, which is that of `x64Linux` unless `t` is another known target. -/
def LedgerTarget.ofOther (t : Target) : LedgerTarget :=
  if t.name == x64Windows.name then
    { thm := "Millipede.compile_sound_windows",
      hyp := "for the oracles of Oracle.WinResults only", isa := "Millipede.X64.isa",
      abi := "Millipede.X64.Win.windows", fmt := "PE32+ Millipede.X64.Win.fmt",
      loaderFile := "Millipede/Object/Pe/Load.lean, Pe.loadSys", phi := X64.Win.frameModel,
      phiName := "X64.Win.phi", kappa := X64.Win.costModel, kappaName := "X64.Win.kappa", sp := "rsp",
      abiText := [
        "- System model Millipede.X64.Win.windows with the model of kernel32.dll (X64.Win.k32Page): the",
        "  program calls ExitProcess, GetStdHandle, WriteFile and ReadFile through the import address table",
        "  by the Windows x64 convention; each model function checks the stack alignment and the null",
        "  OVERLAPPED pointer, writes its shadow space, makes the Linux-shaped call (exit, write or read of",
        "  descriptor -10 - handle) and returns as the Windows function does. Evidence: scripts/targets/win-check.sh",
        "  compares runs under wine with the x64 Linux images and the model's runs with the Linux model's.",
        "  The theorem assumes every result word of the oracle is below 2^63 or equals 2^64 - 1, since a",
        "  failed WriteFile or ReadFile returns 2^64 - 1."],
      isaText := [
        "- ISA model (Millipede/Target/X64/*): x64 subset, canonical encodings only. Evidence: objdump cross-check",
        "  (scripts/targets/x64-encode-check.sh) and co-simulation with qemu (scripts/targets/cosim.sh)."],
      runText := [
        "  Evidence: scripts/targets/win-check.sh runs the images under wine and the model (Tests/Platforms.lean)."],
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
      loaderFile := "Millipede/Object/MachO/Load.lean, MachO.loadSys", phi := A64.frameModel,
      phiName := "A64.phi", kappa := A64.MacLib.costModel, kappaName := "A64.MacLib.kappa", sp := "sp",
      abiText := [
        "- System model Millipede.A64.MacLib.macos with the model of libSystem (A64.MacLib.libPage): the program",
        "  calls write, read, _exit and __error through the GOT that dyld fills; each model function checks",
        "  that sp is 16-byte aligned, makes the Linux-shaped call, stores the error number in errno and",
        "  returns -1 on an error, and overwrites x1 to x17 and the flags. All registers are 0 at entry except",
        "  sp. Evidence: scripts/targets/macos-check.sh compares the model's runs with the arm64 Linux model's;",
        "  scripts/targets/macos-run.sh runs the images on a Mac."],
      isaText := [
        "- ISA model (Millipede/Target/A64/*): an AArch64 subset, one 32-bit word per instruction. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/targets/a64-encode-check.sh) and native",
        "  co-simulation of random instruction sequences against the model (scripts/targets/a64-cosim.sh)."],
      runText := [
        "  Evidence: scripts/targets/macos-check.sh checks the images with llvm-readobj, llvm-otool, llvm-objdump and",
        "  scripts/targets/macho.py and runs the model (Tests/Platforms.lean); scripts/targets/macos-run.sh runs them on a Mac."],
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
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := RV64.Select.frameModel,
      phiName := "RV64.Select.phi", kappa := RV64.costModel, kappaName := "RV64.kappa", sp := "sp",
      abiText := [
        "- ABI model Millipede.RV64.linux: ecall with the number in a7: exit = 93 (a0), write = 64 (a0, a1, a2),",
        "  read = 63 (a0, a1, a2; the kernel writes the bytes the oracle supplies to [a1, a1 + a2));",
        "  result in a0; all registers 0 at entry except sp."],
      isaText := [
        "- ISA model (Millipede/Target/RV64/*): an RV64IM subset without compressed instructions. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/targets/rv64-encode-check.sh) and co-simulation",
        "  of hand-written cases with qemu-riscv64 (scripts/targets/rv64-cosim.sh)."],
      runText := [
        "  Evidence: MP_TARGET=rv64-linux scripts/check/mpc-check.sh runs the images under qemu-riscv64 -cpu rv64,c=false."],
      loaderText := [
        "  - the OS page size is 4096 (2^abi.pageBits);",
        "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to pages, at most 4 MiB) directly below",
        "    0x3ffffff000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
        "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^38 - 2^12 of Sv39;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this target uses" }
  else if t.name == arm64Linux.name then
    { thm := "Millipede.compile_sound_arm64", isa := "Millipede.A64.isa",
      abi := "Millipede.A64.linux", fmt := "static ELF64 Millipede.Elf.a64Linux",
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := A64.frameModel,
      phiName := "A64.phi", kappa := A64.costModel, kappaName := "A64.kappa", sp := "sp",
      abiText := [
        "- ABI model Millipede.A64.linux: svc #0 with the number in x8: exit = 93 (x0), write = 64 (x0, x1, x2),",
        "  read = 63 (x0, x1, x2; the kernel writes the bytes the oracle supplies to [x1, x1 + x2));",
        "  result in x0; all registers 0 at entry except sp. Evidence: scripts/targets/loader-a64.sh compares the",
        "  model's initial state with the kernel's (gdb, natively)."],
      isaText := [
        "- ISA model (Millipede/Target/A64/*): an AArch64 subset, one 32-bit word per instruction. Evidence:",
        "  llvm-mc and objdump cross-check of the encodings (scripts/targets/a64-encode-check.sh), native co-simulation",
        "  of random instruction sequences against the model (scripts/targets/a64-cosim.sh), the ELF layer against",
        "  readelf, eu-elflint and ld.lld (scripts/targets/a64-elf-check.sh), and native runs of the differential",
        "  suite (scripts/check/differential-a64.sh)."],
      runText := [
        "  Evidence: MP_TARGET=arm64-linux scripts/check/mpc-check.sh runs the images natively (the host is aarch64);",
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
      loaderFile := "Millipede/Object/Elf/Load.lean", phi := X64.frameModel,
      phiName := "X64.phi", kappa := X64.costModel, kappaName := "X64.kappa", sp := "rsp",
      abiText := [
        "- ABI model Millipede.X64.linux: exit = syscall 60 (rdi), write = syscall 1 (rdi, rsi, rdx),",
        "  read = syscall 0 (rdi, rsi, rdx; the kernel writes the bytes the oracle supplies to [rsi, rsi + rdx));",
        "  result in rax; all registers 0 at entry except rsp."],
      isaText := [
        "- ISA model (Millipede/Target/X64/*): x64 subset, canonical encodings only. Evidence: objdump cross-check",
        "  (scripts/targets/x64-encode-check.sh) and co-simulation with qemu (scripts/targets/cosim.sh)."],
      runText := [
        "  Evidence: scripts/check/mpc-check.sh runs the images under qemu; Tests/Top.lean compares the model run with the source."],
      loaderText := [
        "  - the OS page size is 4096 (2^abi.pageBits);",
        "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to pages, at most 4 MiB) directly below",
        "    0x7ffffffff000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
        "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^47 - 2^12;"],
      trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this theorem depends on" }

def backendTextOther (t : Target) (o : Compile.Options) : String :=
  if t.name == arm64Linux.name || t.name == arm64MacOS.name then
    let k := Compile.a64K o
    let c := Compile.a64C o
    let cregs := ["x4", "x5", "x6", "x7", "x10", "x11", "x12", "x13", "x14", "x8", "x3", "x2", "x1", "x0"]
    let cs := s!" and {c} caller-saved register locations ({" ".intercalate (cregs.take c)}, not live across an instruction that destroys them)"
    let alloc := s!"validated register allocation with {k} register locations x19..x{18 + k}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := s!"select (A64Reg.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then A64Reg.select {k} {c}, A64Reg.select {k} 0 or slot locations)"
    alloc ++ sel
  else if t.name == rv64Linux.name then
    let k := Compile.rv64K o
    let c := Compile.rv64C o
    let pregs := ["s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s0"]
    let cregs := ["t5", "t6", "a4", "a5", "a6", "a7", "a0", "a1", "a2", "a3"]
    let cs := s!" and {c} caller-saved register locations ({" ".intercalate (cregs.take c)}, not live across an instruction that destroys them)"
    let alloc := s!"validated register allocation with {k} register locations {" ".intercalate (pregs.take k)}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := s!"select (RV64.Select.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then RV64.Select.select {k} {c}, RV64.Select.select {k} 0 or slot locations)"
    alloc ++ sel
  else
    let k := Compile.x64K o
    let c := Compile.x64C o
    let regs := ["rbx", "rbp", "r12", "r13", "r14", "r15"].take k
    let cs := s!" and {c} caller-saved register locations ({" ".intercalate (["r8", "r9", "r10", "rdi", "rsi", "rdx"].take c)}, not live across an instruction that destroys them)"
    let alloc := s!"validated register allocation with {k} register locations {" ".intercalate regs}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
    let sel := s!"select (X64.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then X64.select {k} {c}, X64.select {k} 0 or slot locations)"
    alloc ++ sel

def imageStackOther (t : Target) (b : ByteArray) : Option Nat :=
  if t.name == arm64Linux.name then
    (Elf.parse Elf.Config.a64Linux A64.linux.pageBits A64.linux.stackTop b.data.toList).map
      (·.stackSize)
  else if t.name == rv64Linux.name then
    (Elf.parse Elf.Config.rv64Linux RV64.linux.pageBits RV64.linux.stackTop b.data.toList).map
      (·.stackSize)
  else
    (Elf.parse Elf.Config.x64Linux X64.linux.pageBits X64.linux.stackTop b.data.toList).map
      (·.stackSize)

def stkThmOther (t : Target) : String :=
  if t.name == arm64Linux.name then "Millipede.compile_stack_tight_arm64"
  else if t.name == rv64Linux.name then "Millipede.compile_stack_tight_rv64"
  else "Millipede.compile_stack_tight"

end Millipede
