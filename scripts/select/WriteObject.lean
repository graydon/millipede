import Millipede.Target.X64.Emit
import Millipede.Target.A64.Toolchain
import Millipede.Target.RV64.Toolchain
import Millipede.Object.Elf
import Millipede.Tests.SelectSamples

/-!
Write the sample Lin module of `Millipede.Tests.SelectSamples` as an ELF relocatable file for
`x86_64`, `aarch64`, or `riscv64`.

Usage: `WriteObject.lean PATH [ARCH] [seed]` (or `WriteObject.lean PATH seed` for `x86_64`).
With `seed`, `sub` instructions that do not touch the stack pointer become `add`, and the scratch
move that breaks a cycle of argument moves is dropped.
-/

open Millipede Millipede.Lin

/-- Replace every register location in a `Loc` using `reg`. -/
def mapLoc {A B : Type} (reg : A → B) : Loc A → Loc B
  | .reg r => .reg (reg r)
  | .stack n => .stack n

/-- Replace every register location in an `Operand` using `reg`. -/
def mapOperand {A B : Type} (reg : A → B) : Operand (Loc A) → Operand (Loc B)
  | .loc l => .loc (mapLoc reg l)
  | .imm v => .imm v

/-- Replace every register location in a Lin instruction using `reg`. -/
def mapInstr {A B : Type} (reg : A → B) : Instr (Loc A) → Instr (Loc B)
  | .mov dst src => .mov (mapLoc reg dst) (mapOperand reg src)
  | .bin dst op lhs rhs =>
    .bin (mapLoc reg dst) op (mapOperand reg lhs) (mapOperand reg rhs)
  | .frameAddr dst off => .frameAddr (mapLoc reg dst) off
  | .load dst w addr off => .load (mapLoc reg dst) w (mapOperand reg addr) off
  | .store w addr off src => .store w (mapOperand reg addr) off (mapOperand reg src)
  | .loadIdx dst w base idx scale off =>
    .loadIdx (mapLoc reg dst) w (mapOperand reg base) (mapOperand reg idx) scale off
  | .storeIdx w base idx scale off src =>
    .storeIdx w (mapOperand reg base) (mapOperand reg idx) scale off (mapOperand reg src)
  | .call sym args dsts cCall =>
    .call sym (args.map (mapOperand reg)) (dsts.map (mapLoc reg)) cCall
  | .syscall args dst => .syscall (args.map (mapOperand reg)) (mapLoc reg dst)
  | .label l => .label l
  | .jmp l => .jmp l
  | .jnz cond l => .jnz (mapOperand reg cond) l
  | .jcmp cmp lhs rhs l => .jcmp cmp (mapOperand reg lhs) (mapOperand reg rhs) l
  | .ret vals => .ret (vals.map (mapOperand reg))
  | .tick n => .tick n

/-- Replace every register location in a Lin function using `reg`. -/
def mapFn {A B : Type} (reg : A → B) (fn : Fn (Loc A)) : Fn (Loc B) :=
  { fn with params := fn.params.map (mapLoc reg), code := fn.code.map (mapInstr reg) }

/-- Replace every register location in a Lin module using `reg`. -/
def mapModule {A B : Type} (reg : A → B) (mod : Module (Loc A)) : Module (Loc B) :=
  { mod with fns := mod.fns.map (mapFn reg) }

/-- Map each x86-64 register used in `SelectSamples` to a distinct AArch64 register of the same
role (argument, caller-saved, or callee-saved). -/
def x64ToA64 : X64.Reg → A64.Reg
  | .rdi => .x0 | .rsi => .x1 | .rdx => .x2 | .rcx => .x3 | .r8 => .x4 | .r9 => .x5
  | .rax => .x9 | .rbx => .x19 | .r12 => .x20 | .r13 => .x21 | .r14 => .x22 | .r15 => .x23
  | .r10 => .x16 | .r11 => .x17 | .rsp => .sp | .rbp => .x29

/-- Map each x86-64 register used in `SelectSamples` to a distinct RISC-V 64 register of the same
role (argument, caller-saved, or callee-saved). -/
def x64ToRV64 : X64.Reg → RV64.Reg
  | .rdi => .a0 | .rsi => .a1 | .rdx => .a2 | .rcx => .a3 | .r8 => .a4 | .r9 => .a5
  | .rax => .t0 | .rbx => .s1 | .r12 => .s2 | .r13 => .s3 | .r14 => .s4 | .r15 => .s5
  | .r10 => .t5 | .r11 => .t6 | .rsp => .sp | .rbp => .s0

/-- The seeded bug for x86-64: `sub` becomes `add` and the move into `r10` that breaks a cycle of
argument moves is dropped. -/
def seedBugX64 (instrs : List X64.Instr) : List X64.Instr :=
  instrs.filterMap fun
    | .aluRR .sub dst src => some (.aluRR .add dst src)
    | .aluRI .sub dst imm =>
      if dst == .rsp then some (.aluRI .sub dst imm) else some (.aluRI .add dst imm)
    | .movRR .r10 src => if src == .rcx then some (.movRR .r10 src) else none
    | instr => some instr

/-- The seeded bug for AArch64: `sub` becomes `add` (keeping `sp` unchanged) and the move into
`x16` that breaks a cycle of argument moves is dropped. -/
def seedBugA64 (instrs : List A64.Instr) : List A64.Instr :=
  instrs.filterMap fun
    | .reg .sub dst lhs rhs =>
      if dst == .sp then some (.reg .sub dst lhs rhs) else some (.reg .add dst lhs rhs)
    | .subImm dst src imm =>
      if dst == .sp then some (.subImm dst src imm) else some (.addImm dst src imm)
    | .addImm .x16 _ 0 => none
    | instr => some instr

/-- The seeded bug for RISC-V 64: `sub` becomes `add` (keeping `sp` unchanged) and the move into
`t5` that breaks a cycle of argument moves is dropped. -/
def seedBugRV64 (instrs : List RV64.Instr) : List RV64.Instr :=
  instrs.filterMap fun
    | .reg .sub dst lhs rhs =>
      if dst == .sp then some (.reg .sub dst lhs rhs) else some (.reg .add dst lhs rhs)
    | .imm .addi .t5 _ 0 => none
    | instr => some instr

/-- Emit `SelectSamples` as an object for `arch`, optionally applying its seeded bug. -/
def emitFor (arch : String) (seeded : Bool) : Except String Obj.Object :=
  let samples := Tests.SelectSamples.sampleModule
  match arch with
  | "x86_64" =>
    let selectFn := if seeded then fun fn => seedBugX64 <$> X64.select fn else X64.select
    X64.emitModuleWith selectFn samples
  | "aarch64" =>
    let selectFn := if seeded then fun fn => seedBugA64 <$> A64.select fn else A64.select
    Backend.emitModule A64.textLayout (fun fn => do A64.assemble (← selectFn fn))
      (mapModule x64ToA64 samples)
  | "riscv64" =>
    let selectFn := if seeded then fun fn => seedBugRV64 <$> RV64.select fn else RV64.select
    Backend.emitModule RV64.textLayout (fun fn => do RV64.assemble (← selectFn fn))
      (mapModule x64ToRV64 samples)
  | other => .error s!"unknown architecture: {other}"

/-- Parse CLI arguments `(path, arch, seeded)`. -/
def parseArgs (args : List String) : Except String (String × String × Bool) :=
  match args with
  | [] => .ok ("select.o", "x86_64", false)
  | [path] => .ok (path, "x86_64", false)
  | [path, "seed"] => .ok (path, "x86_64", true)
  | [path, arch] => .ok (path, arch, false)
  | [path, arch, "seed"] => .ok (path, arch, true)
  | _ => .error "usage: WriteObject.lean PATH [x86_64|aarch64|riscv64] [seed]"

def main (args : List String) : IO Unit := do
  let (path, arch, seeded) ← IO.ofExcept (parseArgs args)
  let obj ← IO.ofExcept (emitFor arch seeded)
  IO.FS.writeBinFile path (Elf.writeRelocatable obj)
