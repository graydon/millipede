module

public import Millipede.Target.X86.Isa
meta import Millipede.Target.X86.Isa

@[expose] public section

/-!
# Tests of the i386 encoder and decoder

`sample` holds every form of the subset with pseudo-random operands, and every operation, shift,
condition, register and kind of memory operand. The checks below decode each encoding back,
check a few encodings taken from `llvm-mc -triple=i386 -show-encoding`, and check that some
non-canonical encodings decode to `none`.

`listing` feeds the cross-check `scripts/targets/x86-encode-check.sh`. For every instruction of `sample`
it prints the bytes `encode` emits, the Intel-syntax text that `llvm-mc` should assemble to those
bytes, and a kind. The kind `x` means the bytes must be exactly what `llvm-mc` gives, `a` means
that `llvm-mc` may choose a shorter encoding of the same instruction, as it does for an
immediate that fits in a byte or for `mov eax, [abs]`, and `b` marks a branch, whose text gives
the offset of the target from the end of the instruction. The script also disassembles the bytes
with `llvm-objdump` and GNU `objdump`. The last argument of `listing` seeds an encoder bug, and
the script's `--selftest` requires each to be caught.
-/

namespace Millipede.X86.Tests

open Millipede Millipede.X86


/-! ## Known encodings and rejections -/

#guard encode (.movRR .ecx .ebx) == [0x89, 0xd9]
#guard encode (.load .eax (.base .esp 4)) == [0x8b, 0x84, 0x24, 0x04, 0, 0, 0]
#guard encode (.load .eax (.sib .ebx ⟨.esi, nofun⟩ .s2 4)) == [0x8b, 0x84, 0x73, 0x04, 0, 0, 0]
#guard encode (.lea .eax (.base .ebp 0xfffffff8)) == [0x8d, 0x85, 0xf8, 0xff, 0xff, 0xff]
#guard encode (.store8 (.base .ecx 0) .esp) == [0x88, 0xa1, 0, 0, 0, 0]
#guard encode (.store16 (.base .ecx 0) .esi) == [0x66, 0x89, 0xb1, 0, 0, 0, 0]
#guard encode (.setcc .e .edi) == [0x0f, 0x94, 0xc7]
#guard encode (.movzx .eax .esp) == [0x0f, 0xb6, 0xc4]
#guard encode (.shiftCL .shl .eax) == [0xd3, 0xe0]
#guard encode (.shiftI .sar .ebx 3) == [0xc1, 0xfb, 0x03]
#guard encode (.imulI .eax .ebx 100000) == [0x69, 0xc3, 0xa0, 0x86, 0x01, 0x00]
#guard encode (.imul .eax .ebx) == [0x0f, 0xaf, 0xc3]
#guard encode (.mul .ecx) == [0xf7, 0xe1]
#guard encode (.div .ecx) == [0xf7, 0xf1]
#guard encode (.aluRR .adc .eax .ebx) == [0x11, 0xd8]
#guard encode (.aluRI .add .ebx 0x12345) == [0x81, 0xc3, 0x45, 0x23, 0x01, 0x00]
#guard encode (.push .ebp) == [0x55]
#guard encode (.pop .edi) == [0x5f]
#guard encode .ret == [0xc3]
#guard encode .int80 == [0xcd, 0x80]
-- `mov ecx, ebx` as `8B CB`, `add eax, 5` as `83 C0 05`, a SIB byte of scale 2 without an index,
-- `[ebx + 4]` with an 8-bit displacement, and a cut-off `jmp rel32` are not canonical.
#guard decode [0x8b, 0xcb] == none
#guard decode [0x83, 0xc0, 0x05] == none
#guard decode [0x8b, 0x84, 0x63, 0x04, 0, 0, 0] == none
#guard decode [0x8b, 0x43, 0x04] == none
#guard decode [0xe9, 0, 0] == none
#guard decode [0x66, 0x89, 0xb1, 0, 0, 0, 0, 0xc3] == some (.store16 (.base .ecx 0) .esi, 7)

/-! ## The sample -/

/-- A linear congruential generator. -/
def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

def conds : List X64.Cond := [.o, .no, .b, .ae, .e, .ne, .be, .a, .s, .ns, .l, .ge, .le, .g]
def shifts : List Shift := [.shl, .shr, .sar]
def scales : List Scale := [.s1, .s2, .s4, .s8]

/-- A memory operand from the random number `x`. -/
def randMem (x : Nat) : Mem :=
  let b := Reg.all[x / 3 % 8]!
  let d := UInt32.ofNat (if x / 97 % 2 = 0 then x / 5 % 4096 else 2 ^ 32 - x / 5 % 4096)
  match x % 3 with
  | 0 => .base b d
  | 1 =>
    let i := Reg.all[x / 11 % 8]!
    if h : i = .esp then .base b d else .sib b ⟨i, h⟩ scales[x / 13 % 4]! d
  | _ => .abs (UInt32.ofNat (x * 7919))

/-- One instruction of form `k` from the random number `x`. -/
def randInstr (k x : Nat) : Instr :=
  let g (j : Nat) : Reg := Reg.all[x / 8 ^ j % 8]!
  let m := randMem (x / 7)
  let op := Alu.all[x % 8]!
  let sh := shifts[x % 3]!
  let imm := UInt32.ofNat (x * 2654435761)
  match k with
  | 0 => .movRR (g 1) (g 2)
  | 1 => .movRI (g 1) imm
  | 2 => .load (g 1) m
  | 3 => .store m (g 1)
  | 4 => .load8 (g 1) m
  | 5 => .load16 (g 1) m
  | 6 => .store8 m (g 1)
  | 7 => .store16 m (g 1)
  | 8 => .lea (g 1) m
  | 9 => .aluRR op (g 1) (g 2)
  | 10 => .aluRI op (g 1) imm
  | 11 => .aluRM op (g 1) m
  | 12 => .imul (g 1) (g 2)
  | 13 => .imulI (g 1) (g 2) imm
  | 14 => .shiftI sh (g 1) (UInt8.ofNat (x / 3 % 32))
  | 15 => .shiftCL sh (g 1)
  | 16 => .setcc conds[x % 14]! (g 1)
  | 17 => .movzx (g 1) (g 2)
  | 18 => .jcc conds[x % 14]! imm
  | 19 => .jcc8 conds[x % 14]! (UInt8.ofNat (x / 3))
  | 20 => .jmp imm
  | 21 => .jmp8 (UInt8.ofNat (x / 3))
  | 22 => .call imm
  | 23 => if x % 2 = 0 then .push (g 1) else .pop (g 1)
  | _ => if x % 2 = 0 then .mul (g 1) else .div (g 1)

/-- Every form with 30 random operand sets, plus every operation, condition, register and
scale. -/
def sample : List Instr :=
  let rnd := ((List.range 25).flatMap fun k => (List.range 30).map fun j => (k, j)).foldl
    (fun (acc : List Instr × Nat) (kj : Nat × Nat) =>
      let x := next acc.2
      (acc.1 ++ [randInstr kj.1 x], x)) ([], 20261125)
  rnd.1 ++
  Alu.all.map (fun o => Instr.aluRR o .ecx .edx) ++ Alu.all.map (fun o => Instr.aluRI o .eax 7) ++
  Reg.all.flatMap (fun r => [.setcc .ne r, .movzx .eax r, .store8 (.base r 1) r, .push r, .pop r,
    .movRI r 0xffffffff, .load r (.base r 0x80000000), .shiftI .shl r 1]) ++
  scales.map (fun s => Instr.load .edx (.sib .ebp ⟨.edi, nofun⟩ s 0xfffffffc)) ++
  conds.map (fun c => Instr.jcc8 c 0x80) ++ conds.map (fun c => Instr.setcc c .ebx) ++
  [.aluRM .cmp .esp (.abs 0x7fffffff), .imulI .esp .esp 0x7f, .jmp8 0x7f, .jmp 0x80000000,
   .call 0xfffffffb, .ret, .int80, .shiftCL .sar .ebp, .mul .esp, .div .edi]

/-! ## Checks -/

#guard sample.all fun i => decode (encode i ++ [0x0f, 0xff]) == some (i, (encode i).length)
#guard sample.length > 800

/-! ## The listing for the cross-check -/

def sdisp (d : UInt32) : String :=
  if d.toNat < 2 ^ 31 then s!" + {d.toNat}" else s!" - {2 ^ 32 - d.toNat}"

def Scale.num : Scale → Nat
  | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- The address of a memory operand in Intel syntax. -/
def memText : Mem → String
  | .base b d => s!"[{b.name}{sdisp d}]"
  | .sib b i sc d => s!"[{b.name} + {Scale.num sc}*{i.1.name}{sdisp d}]"
  | .abs d => s!"[{d.toNat}]"

/-- The `{disp32}` prefix that makes `llvm-mc` keep a 32-bit displacement. -/
def d32 : Mem → String
  | .abs _ => ""
  | _ => "{disp32} "

def sint8 (x : UInt8) : Int := x.toBitVec.toInt
def sint32 (x : UInt32) : Int := x.toBitVec.toInt

/-- The kind, the text of an instruction as `llvm-mc` reads it in Intel syntax, and for a branch
its offset from the end of the instruction. -/
def asm : Instr → String × String
  | .movRR d s => ("x", s!"mov {d.name}, {s.name}")
  | .movRI d imm => ("x", s!"mov {d.name}, {imm.toNat}")
  | .load d m => (if d = .eax ∧ m matches .abs _ then "a" else "x",
      s!"{d32 m}mov {d.name}, dword ptr {memText m}")
  | .store m s => (if s = .eax ∧ m matches .abs _ then "a" else "x",
      s!"{d32 m}mov dword ptr {memText m}, {s.name}")
  | .load8 d m => ("x", s!"{d32 m}movzx {d.name}, byte ptr {memText m}")
  | .load16 d m => ("x", s!"{d32 m}movzx {d.name}, word ptr {memText m}")
  | .store8 m s => (if s = .eax ∧ m matches .abs _ then "a" else "x",
      s!"{d32 m}mov byte ptr {memText m}, {s.name8}")
  | .store16 m s => (if s = .eax ∧ m matches .abs _ then "a" else "x",
      s!"{d32 m}mov word ptr {memText m}, {s.name16}")
  | .lea d m => ("x", s!"{d32 m}lea {d.name}, {memText m}")
  | .aluRR op d s => ("x", s!"{op.name} {d.name}, {s.name}")
  | .aluRI op d imm => ("a", s!"{op.name} {d.name}, {imm.toNat}")
  | .aluRM op d m => ("x", s!"{d32 m}{op.name} {d.name}, dword ptr {memText m}")
  | .imul d s => ("x", s!"imul {d.name}, {s.name}")
  | .imulI d s imm => ("a", s!"imul {d.name}, {s.name}, {sint32 imm}")
  | .mul s => ("x", s!"mul {s.name}")
  | .div s => ("x", s!"div {s.name}")
  | .shiftI op d k => ("a", s!"{op.name} {d.name}, {k.toNat}")
  | .shiftCL op d => ("x", s!"{op.name} {d.name}, cl")
  | .setcc c d => ("x", s!"set{c.name} {d.name8}")
  | .movzx d s => ("x", s!"movzx {d.name}, {s.name8}")
  | .jcc c rel => ("b", s!"j{c.name} {sint32 rel}")
  | .jcc8 c rel => ("b", s!"j{c.name} {sint8 rel}")
  | .jmp rel => ("b", s!"jmp {sint32 rel}")
  | .jmp8 rel => ("b", s!"jmp {sint8 rel}")
  | .call rel => ("b", s!"call {sint32 rel}")
  | .ret => ("x", "ret")
  | .push r => ("x", s!"push {r.name}")
  | .pop r => ("x", s!"pop {r.name}")
  | .int80 => ("x", "int 0x80")

/-- The encoder with a seeded bug, each of which `scripts/targets/x86-encode-check.sh --selftest` must
catch: 1 the base and index of a SIB byte swapped, 2 the two register fields of the ModRM byte
of the register forms of the ALU operations swapped. -/
def encodeBug (bug : Nat) (i : Instr) : List UInt8 :=
  match bug, i with
  | 1, .load d (.sib b ⟨ix, _⟩ sc disp) =>
    0x8b :: X64.modrm 2 d.lo 4 :: X64.modrm sc.bits b.lo ix.lo :: X64.le32 disp
  | 2, .aluRR op d s => op.rr :: encModRM d.lo (.reg s)
  | _, i => encode i

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length < 2 then "0" ++ s else s

/-- The lines `bytes<TAB>kind<TAB>text` of the cross-check, with the encoder bug `bug`. -/
def listing (bug : Nat) : List String :=
  sample.map fun i => s!"{String.join ((encodeBug bug i).map hexByte)}\t{(asm i).1}\t{(asm i).2}"

def printListing (bug : Nat := 0) : IO Unit :=
  for l in listing bug do IO.println l

end Millipede.X86.Tests
