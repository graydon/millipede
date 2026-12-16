module

public import Millipede.Target.X64.Encode

/-!
# Sample x86-64 instructions

`samples` lists machine instructions over every register and over immediates, displacements,
indexed memory operands and jump offsets at the edges of each encoding form. The round-trip tests in
`Millipede.Tests.X64Encode` decode their bytes, and `scripts/test-x64-encode.sh` disassembles
their bytes with `objdump` and compares each line with `MachInstr.toIntel`, the text `objdump`
prints for the instruction in Intel syntax.
-/

@[expose] public section

namespace Millipede.X64.Tests

/-- Every register. -/
def allRegs : List Reg :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- Displacements at the edges of each form. -/
def sampleDisps : List Int := [0, 1, -1, 127, -128, 128, -129, 0x12345, -0x80000000, 0x7fffffff]

/-- Signed immediates at the edges of each form. -/
def sampleInts : List Int := [0, 1, -1, 100, 127, -128, 128, -129, 0x7fffffff, -0x80000000]

/-- Unsigned immediates of `mov` at the edges of each form. -/
def sampleNats : List Nat :=
  [0, 1, 0xffffffff, 0x100000000, 2 ^ 64 - 1, 2 ^ 64 - 2 ^ 31, 2 ^ 64 - 2 ^ 31 - 1, 2 ^ 63]

/-- Jump offsets at the edges of each form. -/
def sampleOffsets : List Int := [0, 2, -126, 129, 130, -127, 0x1000, -0x1000, 0x7fffffff]

/-- The sample instructions. -/
def samples : List MachInstr :=
  let aluOps : List AluOp := [.add, .sub, .and, .or, .xor, .cmp]
  let conds : List Cond := [.e, .ne, .b, .be, .a, .ae, .l, .le]
  let shifts : List ShiftOp := [.shl, .shr, .sar]
  let mems : List Mem := allRegs.flatMap fun base => sampleDisps.map fun disp => { base, disp }
  let indexed : List Mem :=
    [Reg.rax, .rsp, .rbp, .r12, .r13, .r15].flatMap fun base =>
      [Reg.rax, .rbp, .rdi, .r8, .r12, .r13, .r15].flatMap fun index =>
        (List.range 4).flatMap fun scale => [0, 8, -129, 0x12345].map fun disp =>
          { base, disp, index := some (index, scale) }
  let memOps : List (Reg → Mem → Instr) :=
    [.load64, .load32, .load16, .load8, .lea, fun r m => .store64 m r, fun r m => .store32 m r,
     fun r m => .store16 m r, fun r m => .store8 m r]
  let plain : List Instr :=
    (allRegs.flatMap fun a => allRegs.flatMap fun b =>
      [.movRR a b, .movRR32 a b, .imulRR a b, .testRR a b] ++ aluOps.map fun op => .aluRR op a b) ++
    (allRegs.flatMap fun r =>
      [.div r, .idiv r, .mulR r, .notR r, .push r, .pop r] ++ sampleNats.map (.movRI r) ++
      (aluOps.flatMap fun op => sampleInts.map (.aluRI op r)) ++
      (shifts.flatMap fun op => [.shiftCL op r, .shiftI op r 1, .shiftI op r 0, .shiftI op r 63]) ++
      [.rotl32CL r, .rotl32I r 1, .rotl32I r 7, .rotl32I r 31] ++
      conds.map fun c => .setcc c r) ++
    (memOps.flatMap fun op => [Reg.rax, .rsi, .rdi, .r9, .r12, .r15].flatMap fun r =>
      mems.map (op r)) ++
    (memOps.flatMap fun op => [Reg.rax, .r9].flatMap fun r => indexed.map (op r)) ++
    [.ret, .syscall]
  plain.map .plain ++
    sampleOffsets.flatMap fun offset =>
      [.jmpRel offset, .callRel offset] ++ (conds.map fun c => .jccRel c offset) ++
        [Reg.rax, .rsp, .rbp, .r12, .r13, .r15].map fun dst => .leaRel dst offset

end Millipede.X64.Tests

namespace Millipede.X64

/-- The name of the low `bits` bits of a register, as Intel syntax spells it. -/
def Reg.name (bits : Nat) (reg : Reg) : String :=
  let legacy : List String := ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"]
  let low := legacy.getD reg.num ""
  if reg.num < 8 then
    match bits with
    | 64 => "r" ++ low
    | 32 => "e" ++ low
    | 16 => low
    | _ => ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"].getD reg.num ""
  else
    let suffix := match bits with | 64 => "" | 32 => "d" | 16 => "w" | _ => "b"
    "r" ++ toString reg.num ++ suffix

/-- A number in hexadecimal, as `objdump` prints it. -/
def intelHex (value : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 value)

/-- A memory operand, as `objdump` prints it with the size keyword `size`. -/
def Mem.intel (size : String) (mem : Mem) : String :=
  let disp : String :=
    if mem.disp = 0 && mem.base.lo != 5 then ""
    else if mem.disp < 0 then "-" ++ intelHex mem.disp.natAbs else "+" ++ intelHex mem.disp.toNat
  let index : String := match mem.index with
    | none => ""
    | some (reg, scale) => "+" ++ Reg.name 64 reg ++ "*" ++ toString (2 ^ scale)
  size ++ "[" ++ Reg.name 64 mem.base ++ index ++ disp ++ "]"

/-- A signed immediate of a 64-bit operation, as `objdump` prints it sign-extended. -/
def intelImm64 (value : Int) : String := intelHex (value % (2 ^ 64 : Int)).toNat

/-- The suffix of a condition in `jcc` and `setcc`. -/
def Cond.suffix : Cond → String
  | .e => "e" | .ne => "ne" | .b => "b" | .be => "be" | .a => "a" | .ae => "ae"
  | .l => "l" | .le => "le"

/-- The mnemonic of an operation. -/
def AluOp.mnemonic : AluOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor" | .cmp => "cmp"

/-- The mnemonic of a shift. -/
def ShiftOp.mnemonic : ShiftOp → String
  | .shl => "shl" | .shr => "shr" | .sar => "sar"

/-- The lines `objdump` prints for a plain instruction, one for each machine instruction. -/
def Instr.intel : Instr → List String
  | .movRR dst src => [s!"mov {Reg.name 64 dst},{Reg.name 64 src}"]
  | .movRR32 dst src => [s!"mov {Reg.name 32 dst},{Reg.name 32 src}"]
  | .movRI dst imm =>
    if imm < 2 ^ 32 then [s!"mov {Reg.name 32 dst},{intelHex imm}"]
    else if 2 ^ 64 - 2 ^ 31 ≤ imm then [s!"mov {Reg.name 64 dst},{intelHex imm}"]
    else [s!"movabs {Reg.name 64 dst},{intelHex imm}"]
  | .load64 dst src => [s!"mov {Reg.name 64 dst}," ++ src.intel "QWORD PTR "]
  | .load32 dst src => [s!"mov {Reg.name 32 dst}," ++ src.intel "DWORD PTR "]
  | .load16 dst src => [s!"movzx {Reg.name 32 dst}," ++ src.intel "WORD PTR "]
  | .load8 dst src => [s!"movzx {Reg.name 32 dst}," ++ src.intel "BYTE PTR "]
  | .store64 dst src => ["mov " ++ dst.intel "QWORD PTR " ++ s!",{Reg.name 64 src}"]
  | .store32 dst src => ["mov " ++ dst.intel "DWORD PTR " ++ s!",{Reg.name 32 src}"]
  | .store16 dst src => ["mov " ++ dst.intel "WORD PTR " ++ s!",{Reg.name 16 src}"]
  | .store8 dst src => ["mov " ++ dst.intel "BYTE PTR " ++ s!",{Reg.name 8 src}"]
  | .lea dst src => [s!"lea {Reg.name 64 dst}," ++ src.intel ""]
  | .aluRR op dst src => [s!"{op.mnemonic} {Reg.name 64 dst},{Reg.name 64 src}"]
  | .aluRI op dst imm => [s!"{op.mnemonic} {Reg.name 64 dst},{intelImm64 imm}"]
  | .imulRR dst src => [s!"imul {Reg.name 64 dst},{Reg.name 64 src}"]
  | .div src => ["xor edx,edx", s!"div {Reg.name 64 src}"]
  | .idiv src => ["cqo", s!"idiv {Reg.name 64 src}"]
  | .mulR src => [s!"mul {Reg.name 64 src}"]
  | .shiftCL op dst => [s!"{op.mnemonic} {Reg.name 64 dst},cl"]
  | .shiftI op dst amount =>
    [s!"{op.mnemonic} {Reg.name 64 dst}," ++ (if amount = 1 then "1" else intelHex amount)]
  | .rotl32CL dst => [s!"rol {Reg.name 32 dst},cl"]
  | .rotl32I dst amount =>
    [s!"rol {Reg.name 32 dst}," ++ (if amount = 1 then "1" else intelHex amount)]
  | .notR dst => [s!"not {Reg.name 64 dst}"]
  | .setcc c dst =>
    [s!"set{c.suffix} {Reg.name 8 dst}", s!"movzx {Reg.name 32 dst},{Reg.name 8 dst}"]
  | .testRR a b => [s!"test {Reg.name 64 a},{Reg.name 64 b}"]
  | .push src => [s!"push {Reg.name 64 src}"]
  | .pop dst => [s!"pop {Reg.name 64 dst}"]
  | .ret => ["ret"]
  | .syscall => ["syscall"]
  | .label _ | .jmp _ | .jcc _ _ | .call _ | .leaSym _ _ _ => []

/-- The lines `objdump` prints for a machine instruction at address `addr`. -/
def MachInstr.intel (addr : Nat) : MachInstr → List String
  | .plain instr => instr.intel
  | .jmpRel offset => [s!"jmp {intelHex (addr + offset).toNat}"]
  | .jccRel c offset => [s!"j{c.suffix} {intelHex (addr + offset).toNat}"]
  | .callRel offset => [s!"call {intelHex (addr + offset).toNat}"]
  | .leaRel dst offset =>
    [s!"lea {Reg.name 64 dst},[rip+{intelImm64 (offset - 7)}] # {intelHex (addr + offset).toNat}"]

end Millipede.X64
