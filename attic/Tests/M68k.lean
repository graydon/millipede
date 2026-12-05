module

public import Millipede.Target.M68k.Isa
meta import Millipede.Target.M68k.Isa

@[expose] public section

/-!
# Tests of the 68020 encoder and decoder

`sample` holds every form of the subset with pseudo-random operands, and every addressing mode,
operation, condition and size. The checks below decode each encoding back and check the bytes of a
few encodings taken from GNU `as`. `listing` feeds the cross-check `scripts/targets/m68k-encode-check.sh`:
for every instruction of `sample` it prints the bytes `bytes` emits, the assembly text that GNU
`as -mcpu=68020` should assemble to those bytes, and whether `llvm-mc -triple=m68k` parses that
text, which it does for the register, indirect, displacement and immediate forms but not for indexed
or absolute operands, `movea`, `addq`, `swap`, `extb`, `tst`, the branches and most immediate forms.
It also leaves out `divu.l`, which `llvm-mc` 19 encodes with `d0` as the remainder register instead
of the quotient register, so that the bytes it emits are those of `divul.l` and write the remainder
to `d0`. A branch operand is written as an offset from the branch's own address. The last argument
of `listing` seeds an encoder bug, and the script's `--selftest` requires each to be caught.
-/

namespace Millipede.M68k.Tests

open Millipede Millipede.M68k

def dn (k : Reg) : String := s!"%d{k.toNat}"
def an (k : Reg) : String := s!"%a{k.toNat}"

def sizeSfx : Size → String
  | .b => "b" | .w => "w" | .l => "l"

def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The assembly text of an operand. -/
def eaText : Ea → String
  | .dr n => dn n
  | .ar n => an n
  | .ind n => s!"({an n})"
  | .disp n d => s!"({d.toInt},{an n})"
  | .idx n x d =>
    s!"({d.toInt},{an n},{if x.addr then an x.r else dn x.r}.{if x.long then "l" else "w"}*{2 ^ x.scale.toNat})"
  | .abs a => s!"({hex a.toNat}).l"
  | .imm v => s!"#{v.toNat}"

def aluName : AluOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .eor => "eor" | .cmp => "cmp"

def shName : ShOp → String
  | .lsl => "lsl" | .lsr => "lsr" | .asr => "asr" | .rol => "rol" | .ror => "ror"

def condName : Cond → String
  | .t => "t" | .f => "f" | .hi => "hi" | .ls => "ls" | .cc => "cc" | .cs => "cs" | .ne => "ne"
  | .eq => "eq" | .vc => "vc" | .vs => "vs" | .pl => "pl" | .mi => "mi" | .ge => "ge"
  | .lt => "lt" | .gt => "gt" | .le => "le"

/-- A branch operand: the target as an offset from the branch's address. -/
def target (d : Disp) : String :=
  let off : Int := 2 + match d with
    | .b x => x.toInt | .w x => x.toInt | .l x => x.toInt
  if off < 0 then s!".-{-off}" else s!".+{off}"

def dispSfx : Disp → String
  | .b _ => "b" | .w _ => "w" | .l _ => "l"

/-- The assembly text of an instruction, as GNU `as` reads it. -/
def asm : Instr → String
  | .move sz s d => s!"move.{sizeSfx sz} {eaText s},{eaText d}"
  | .movea sz s a => s!"movea.{sizeSfx sz} {eaText s},{an a}"
  | .moveq d v => s!"moveq #{v.toInt},{dn d}"
  | .lea s a => s!"lea {eaText s},{an a}"
  | .alu op s d => s!"{aluName op}.l {eaText s},{dn d}"
  | .aluImm op v d => s!"{aluName op}i.l #{v.toNat},{dn d}"
  | .addq sub q d => s!"{if sub then "subq" else "addq"}.l #{if q = 0 then 8 else q.toNat},{eaText d}"
  | .addx sub s d => s!"{if sub then "subx" else "addx"}.l {dn s},{dn d}"
  | .neg d => s!"neg.l {dn d}"
  | .not d => s!"not.l {dn d}"
  | .swap d => s!"swap {dn d}"
  | .shImm op q d => s!"{shName op}.l #{if q = 0 then 8 else q.toNat},{dn d}"
  | .shReg op c d => s!"{shName op}.l {dn c},{dn d}"
  | .mul sg s d => s!"{if sg then "muls" else "mulu"}.l {eaText s},{dn d}"
  | .divu s d => s!"divu.l {eaText s},{dn d}"
  | .ext k d => s!"{match k with | .bw => "ext.w" | .wl => "ext.l" | .bl => "extb.l"} {dn d}"
  | .tst sz s => s!"tst.{sizeSfx sz} {eaText s}"
  | .scc c d => s!"s{condName c} {dn d}"
  | .bcc c d => s!"{if c = .t then "bra" else "b" ++ condName c}.{dispSfx d} {target d}"
  | .bsr d => s!"bsr.{dispSfx d} {target d}"
  | .jsr s => s!"jsr {eaText s}"
  | .jmp s => s!"jmp {eaText s}"
  | .rts => "rts"
  | .link a d => s!"link.w {an a},#{d.toInt}"
  | .unlk a => s!"unlk {an a}"
  | .trap => "trap #0"

/-- An operand that `llvm-mc` parses. -/
def eaLlvmOk : Ea → Bool
  | .idx .. | .abs _ => false
  | _ => true

/-- Whether `llvm-mc -triple=m68k` parses the text of an instruction. -/
def llvmOk : Instr → Bool
  | .move _ s d => eaLlvmOk s && eaLlvmOk d
  | .lea (.disp ..) _ => true
  | .mul _ (.dr _) _ | .jsr (.ind _) | .jmp (.ind _) => true
  | .alu _ s _ => eaLlvmOk s
  | .aluImm op _ _ => op == .eor || op == .cmp
  | .moveq .. | .addx .. | .neg _ | .not _ | .shImm .. | .shReg .. | .scc .. | .rts | .link ..
  | .unlk _ | .trap => true
  | .ext k _ => k != .bl
  | _ => false

/-! ## The sample -/

/-- A linear congruential generator. -/
def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

def aluOps : List AluOp := [.add, .sub, .and, .or, .eor, .cmp]
def shOps : List ShOp := [.lsl, .lsr, .asr, .rol, .ror]
def conds : List Cond := [.t, .f, .hi, .ls, .cc, .cs, .ne, .eq, .vc, .vs, .pl, .mi, .ge, .lt, .gt, .le]
def sizes : List Size := [.b, .w, .l]

/-- An operand of kind `k % 7` from the random number `x`. GNU `as` writes a zero displacement
as the indirect mode, so the displacement mode has a nonzero one. -/
def randEa (k x : Nat) (sz : Size) : Ea :=
  let r : Reg := BitVec.ofNat 3 (x / 7)
  match k % 7 with
  | 0 => .dr r
  | 1 => .ar r
  | 2 => .ind r
  | 3 => .disp r (BitVec.ofNat 16 (x / 61 % 65535 + 1))
  | 4 => .idx r ⟨x / 3 % 2 = 1, BitVec.ofNat 3 (x / 13), x / 5 % 2 = 1, BitVec.ofNat 2 (x / 17)⟩
      (BitVec.ofNat 8 (x / 101))
  | 5 => .abs (BitVec.ofNat 32 (x * 977))
  | _ => .imm (BitVec.ofNat 32 (x * 31 % 2 ^ (8 * sz.bytes)))

/-- A displacement of kind `k % 3`. -/
def randDisp (k x : Nat) : Disp :=
  match k % 3 with
  | 0 => .b (BitVec.ofNat 8 (x % 254 + 1))
  | 1 => .w (BitVec.ofNat 16 (x * 7))
  | _ => .l (BitVec.ofNat 32 (x * 977))

/-- One instruction of form `k` from the random number `x`. -/
def randInstr (k x : Nat) : Instr :=
  let r (j : Nat) : Reg := BitVec.ofNat 3 (x / 8 ^ j)
  let sz := sizes[x % 3]!
  let e (j : Nat) (sz : Size) := randEa (x / 7 ^ j) (x / 11 ^ j) sz
  match k with
  | 0 => .move sz (e 1 sz) (e 2 sz)
  | 1 => .movea (if x % 2 = 0 then .w else .l) (e 1 (if x % 2 = 0 then .w else .l)) (r 1)
  | 2 => .moveq (r 1) (BitVec.ofNat 8 (x / 3))
  | 3 => .lea (e 1 .l) (r 1)
  | 4 => .alu aluOps[x % 6]! (e 1 .l) (r 3)
  | 5 => .aluImm aluOps[x % 6]! (BitVec.ofNat 32 (x * 977)) (r 1)
  | 6 => .addq (x % 2 = 0) (r 1) (if x / 2 % 2 = 0 then .dr (r 2) else .ar (r 2))
  | 7 => .addx (x % 2 = 0) (r 1) (r 2)
  | 8 => [Instr.neg (r 1), .not (r 1), .swap (r 1), .ext .bw (r 1), .ext .wl (r 1), .ext .bl (r 1),
      .unlk (r 1), .link (r 1) (BitVec.ofNat 16 (x / 7))][x % 8]!
  | 9 => .shImm shOps[x % 5]! (r 1) (r 2)
  | 10 => .shReg shOps[x % 5]! (r 1) (r 2)
  | 11 => .mul (x % 2 = 0) (e 1 .l) (r 3)
  | 12 => .divu (e 1 .l) (r 3)
  | 13 => .tst sz (e 1 sz)
  | 14 => .scc conds[x % 16]! (r 1)
  | 15 => .bcc conds[x % 16]! (randDisp (x / 16) (x / 48))
  | 16 => .bsr (randDisp x (x / 3))
  | 17 => .jsr (e 1 .l)
  | _ => .jmp (e 1 .l)

/-- Whether GNU `as` would choose another encoding for the text of the instruction: it writes a
long move of a small immediate to a data register as `moveq`. -/
def gasRewrites : Instr → Bool
  | .move .l (.imm v) (.dr _) => v.toNat < 128 || 2 ^ 32 - 128 ≤ v.toNat
  | _ => false

/-- Every form with 50 random operand sets, plus fixed cases at the edges of each field. -/
def sample : List Instr :=
  let rnd := ((List.range 19).flatMap fun k => (List.range 50).map fun j => (k, j)).foldl
    (fun (acc : List Instr × Nat) (kj : Nat × Nat) =>
      let x := next acc.2
      (acc.1 ++ [randInstr kj.1 x], x)) ([], 20261125)
  (rnd.1.filter fun i => i.valid && !gasRewrites i) ++
  aluOps.map (fun o => Instr.aluImm o 0xffffffff 7) ++ shOps.map (fun o => Instr.shImm o 0 7) ++
  conds.map (fun c => Instr.scc c 0) ++ (conds.filter (· != .f)).map (fun c => Instr.bcc c (.b 0xfe)) ++
  sizes.map (fun s => Instr.tst s (.idx 7 ⟨true, 7, true, 3⟩ 0x80)) ++
  [.move .b (.imm 0xff) (.abs 0xffffffff), .move .w (.disp 7 0x8000) (.idx 0 ⟨false, 0, false, 0⟩ 0x7f),
   .move .l (.imm 0x80000000) (.dr 0), .movea .w (.imm 0xffff) 7, .moveq 0 0x80, .moveq 7 0x7f,
   .addq false 0 (.ar 7), .addq true 7 (.dr 0), .bcc .t (.w 0x8000), .bcc .le (.l 0xfffffffe),
   .bsr (.b 0x80), .bsr (.w 0x7fff), .bsr (.l 0x10000), .link 6 0x8000, .unlk 0, .rts, .trap,
   .mul false (.imm 0xffffffff) 7, .divu (.abs 0x10000) 0, .jsr (.abs 0x10000), .jmp (.ind 7)]

/-! ## Checks -/

#guard sample.all Instr.valid

#guard sample.all fun i => decode (bytes i ++ [0xff, 0xff]) == some (i, (bytes i).length)
#guard sample.length > 750

-- Encodings taken from GNU `as -mcpu=68020`.
#guard bytes (.move .l (.idx 1 ⟨true, 2, true, 1⟩ 0xf8) (.dr 3)) == [0x26, 0x31, 0xaa, 0xf8]
#guard bytes (.move .l (.imm 0x12345678) (.abs 0x12345678)) ==
  [0x23, 0xfc, 0x12, 0x34, 0x56, 0x78, 0x12, 0x34, 0x56, 0x78]
#guard bytes (.addq true 3 (.dr 1)) == [0x57, 0x81]
#guard bytes (.shImm .lsl 3 0) == [0xe7, 0x88]
#guard bytes (.divu (.imm 0) 1) == [0x4c, 0x7c, 0x10, 0x01, 0x00, 0x00, 0x00, 0x00]
#guard bytes (.bcc .t (.l 0x40000)) == [0x60, 0xff, 0x00, 0x04, 0x00, 0x00]
#guard bytes (.ext .bl 0) == [0x49, 0xc0]
-- The decoder refuses an operation word outside the subset, a cut-off extension word, a byte
-- displacement of 0xFF without its long, and a brief extension word with bit 8 set.
#guard decode [0x4e, 0x71] == none
#guard decode [0x20, 0x3c, 0x12, 0x34] == none
#guard decode [0x60, 0xff, 0x00, 0x00] == none
#guard decode [0x26, 0x31, 0x29, 0x08] == none

/-! ## The listing for the cross-check -/

/-- The encoder with a seeded bug, each of which `scripts/targets/m68k-encode-check.sh --selftest` must
catch: 1 the bytes of each word stored little-endian, 2 the mode and register fields of the
destination of `move` swapped, 3 the scale of an index register one place too high, 4 a byte
branch displacement counted from the branch itself instead of from it plus 2. -/
def bytesBug (bug : Nat) (i : Instr) : List UInt8 :=
  let swap (x : Xn) : Xn := { x with scale := x.scale + 1 }
  let fixEa : Ea → Ea
    | .idx n x d => .idx n (swap x) d
    | e => e
  match bug, i with
  | 1, i => (words i).flatMap fun w => [UInt8.ofNat w, UInt8.ofNat (w / 256)]
  | 2, .move sz s d =>
    let w := sz.moveBits * 4096 + d.mode * 512 + d.reg * 64 + s.field
    (w :: extWords (.move sz s d)).flatMap wordBytes
  | 3, .move sz s d => bytes (.move sz (fixEa s) (fixEa d))
  | 3, .tst sz s => bytes (.tst sz (fixEa s))
  | 4, .bcc c (.b d) => bytes (.bcc c (.b (d + 2)))
  | _, i => bytes i

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length < 2 then "0" ++ s else s

/-- The lines `bytes<TAB>text<TAB>llvm` of the cross-check, with the encoder bug `bug`. -/
def listing (bug : Nat) : List String :=
  sample.map fun i =>
    s!"{String.join ((bytesBug bug i).map hexByte)}\t{asm i}\t{if llvmOk i then 1 else 0}"

def printListing (bug : Nat := 0) : IO Unit :=
  for l in listing bug do IO.println l

end Millipede.M68k.Tests
