module

public import Millipede.Target.Thumb.Isa
meta import Millipede.Target.Thumb.Isa

@[expose] public section

/-!
# Tests of the Thumb-2 encoder and decoder

`sample` holds every form of the subset with pseudo-random operands, and every operation, shift,
condition and width. The checks below decode each encoding back and check the length and the
fixed bytes of a few encodings taken from `llvm-mc`. `listing` feeds the cross-check
`scripts/targets/thumb-encode-check.sh`: for every valid instruction of `sample` it prints the bytes
`bytes` emits and the assembly text that `llvm-mc -triple=thumbv7m` should assemble to those
bytes, with `.w` forcing the 32-bit form and branch operands written as offsets from `pc + 4`.
The script also disassembles the bytes with `llvm-objdump` and GNU `objdump`. The last argument
of `listing` seeds an encoder bug, and the script's `--selftest` requires each to be caught.
-/

namespace Millipede.Thumb.Tests

open Millipede Millipede.Thumb

def r (k : Reg) : String :=
  match k.toNat with
  | 13 => "sp" | 14 => "lr" | 15 => "pc" | n => s!"r{n}"

def dpName : DpOp → String
  | .and => "and" | .orr => "orr" | .eor => "eor" | .add => "add" | .sub => "sub" | .rsb => "rsb"

def shName : ShOp → String
  | .lsl => "lsl" | .lsr => "lsr" | .asr => "asr"

def condName : Cond → String
  | .eq => "eq" | .ne => "ne" | .cs => "hs" | .cc => "lo" | .mi => "mi" | .pl => "pl"
  | .vs => "vs" | .vc => "vc" | .hi => "hi" | .ls => "ls" | .ge => "ge" | .lt => "lt"
  | .gt => "gt" | .le => "le"

def wdSfx : Width → String
  | .b => "b" | .h => "h" | .w => ""

def sflag (s : Bool) : String := if s then "s" else ""

def boffInt {k : Nat} (imm : BitVec k) : Int := 2 * imm.toInt

/-- The assembly text of an instruction, as `llvm-mc` prints it. -/
def asm : Instr → String
  | .dpImm op s d n imm => s!"{dpName op}{sflag s}.w {r d}, {r n}, #{(expandImm imm false).1.toNat}"
  | .dpReg op s d n m => s!"{dpName op}{sflag s}.w {r d}, {r n}, {r m}"
  | .addw sub d n imm => s!"{if sub then "subw" else "addw"} {r d}, {r n}, #{imm.toNat}"
  | .movImm s d imm => s!"mov{sflag s}.w {r d}, #{(expandImm imm false).1.toNat}"
  | .movw top d imm => s!"{if top then "movt" else "movw"} {r d}, #{imm.toNat}"
  | .shImm op s d m sh =>
    if op = .lsl ∧ sh = 0 then s!"mov{sflag s}.w {r d}, {r m}"
    else s!"{shName op}{sflag s}.w {r d}, {r m}, #{op.amount sh}"
  | .shReg op s d n m => s!"{shName op}{sflag s}.w {r d}, {r n}, {r m}"
  | .cmpImm neg n imm => s!"{if neg then "cmn" else "cmp"}.w {r n}, #{(expandImm imm false).1.toNat}"
  | .cmpReg neg n m => s!"{if neg then "cmn" else "cmp"}.w {r n}, {r m}"
  | .mul _ d n m => s!"mul {r d}, {r n}, {r m}"
  | .div sg d n m => s!"{if sg then "sdiv" else "udiv"} {r d}, {r n}, {r m}"
  | .ldst ld wd t n imm =>
    s!"{if ld then "ldr" else "str"}{wdSfx wd}.w {r t}, [{r n}, #{imm.toNat}]"
  | .ldstReg ld wd t n m sh =>
    if sh = 0 then s!"{if ld then "ldr" else "str"}{wdSfx wd}.w {r t}, [{r n}, {r m}]"
    else s!"{if ld then "ldr" else "str"}{wdSfx wd}.w {r t}, [{r n}, {r m}, lsl #{sh.toNat}]"
  | .b imm => s!"b.w #{boffInt (brOff imm)}"
  | .bcond c imm => s!"b{condName c}.w #{boffInt imm}"
  | .bl imm => s!"bl #{boffInt (brOff imm)}"
  | .bx m => s!"bx {r m}"
  | .svc => "svc #0"

/-! ## The sample -/

/-- A linear congruential generator. -/
def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2 ^ 31

def dpOps : List DpOp := [.and, .orr, .eor, .add, .sub, .rsb]
def shOps : List ShOp := [.lsl, .lsr, .asr]
def conds : List Cond := [.eq, .ne, .cs, .cc, .mi, .pl, .vs, .vc, .hi, .ls, .ge, .lt, .gt, .le]
def widths : List Width := [.b, .h, .w]

/-- One instruction of form `k` from the random number `x`. -/
def randInstr (k x : Nat) : Instr :=
  let g (j : Nat) : Reg := BitVec.ofNat 4 ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14][x / 7 ^ j % 14]!)
  let b (j : Nat) : Bool := x / 2 ^ (20 + j) % 2 = 1
  let op := dpOps[x % 6]!
  let sh := shOps[x % 3]!
  match k with
  | 0 => .dpImm op (b 0) (g 1) (g 2) (BitVec.ofNat 12 (x / 3))
  | 1 => .dpReg op (b 0) (g 1) (g 2) (g 3)
  | 2 => .addw (b 0) (g 1) (g 2) (BitVec.ofNat 12 (x / 5))
  | 3 => .movImm (b 0) (g 1) (BitVec.ofNat 12 (x / 3))
  | 4 => .movw (b 0) (g 1) (BitVec.ofNat 16 (x / 3))
  | 5 => .shImm sh (b 0) (g 1) (g 2) (BitVec.ofNat 5 (x / 11))
  | 6 => .shReg sh (b 0) (g 1) (g 2) (g 3)
  | 7 => .cmpImm (b 0) (g 1) (BitVec.ofNat 12 (x / 3))
  | 8 => .cmpReg (b 0) (g 1) (g 2)
  | 9 => .mul false (g 1) (g 2) (g 3)
  | 10 => .div (b 0) (g 1) (g 2) (g 3)
  | 11 => .ldst (b 0) widths[x % 3]! (g 1) (if b 1 then 13 else g 2) (BitVec.ofNat 12 (x / 5))
  | 12 => .ldstReg (b 0) widths[x % 3]! (g 1) (g 2) (g 3) (BitVec.ofNat 2 (x / 5))
  | 13 => .b (BitVec.ofNat 24 (x / 3 * 977))
  | 14 => .bl (BitVec.ofNat 24 (x / 3 * 977))
  | _ => .bcond conds[x % 14]! (BitVec.ofNat 20 (x / 3 * 31))

/-- Every form with 50 random operand sets, plus fixed cases at the edges of each field. -/
def sample : List Instr :=
  let rnd := ((List.range 16).flatMap fun k => (List.range 50).map fun j => (k, j)).foldl
    (fun (acc : List Instr × Nat) (kj : Nat × Nat) =>
      let x := next acc.2
      (acc.1 ++ [randInstr kj.1 x], x)) ([], 20261125)
  rnd.1.filter (·.valid) ++
  dpOps.map (fun o => Instr.dpImm o true 1 2 0xfff) ++ shOps.map (fun o => Instr.shImm o false 3 4 0) ++
  shOps.map (fun o => Instr.shImm o true 5 6 31) ++ conds.map (fun c => Instr.bcond c 0x80000) ++
  [.dpImm .add false 13 13 8, .dpImm .sub false 13 13 0xf80, .addw true 13 13 0xfff,
   .addw false 0 13 4, .shImm .lsl false 13 0 0, .shImm .lsl false 0 13 0, .movImm false 14 0x4ff,
   .movw true 12 0xffff, .ldst true .w 0 13 0xfff, .ldstReg false .h 14 13 12 3,
   .b 0x7fffff, .b 0x800000, .bl 0, .bl 0xffffff, .bcond .le 0x7ffff, .bx 14, .bx 3, .svc]

/-! ## Checks -/

#guard sample.all Instr.valid

#guard sample.all fun i => decode (bytes i ++ [0xff, 0xff]) == some (i, i.len)
#guard sample.length > 600

-- Encodings taken from `llvm-mc -triple=thumbv7m -show-encoding`.
#guard bytes (.dpImm .add false 0 1 1) == [0x01, 0xf1, 0x01, 0x00]
#guard bytes (.b 0xfffffc) == [0xff, 0xf7, 0xfc, 0xbf]
#guard brOff 0xfffffc == BitVec.ofInt 24 (-4)
#guard bytes (.bl 0x600032) == [0x00, 0xf0, 0x32, 0xf8]
#guard bytes (.bcond .eq 10) == [0x00, 0xf0, 0x0a, 0x80]
#guard bytes (.ldstReg true .w 0 1 2 2) == [0x51, 0xf8, 0x22, 0x00]
#guard bytes (.bx 14) == [0x70, 0x47]
#guard bytes .svc == [0x00, 0xdf]
-- 16-bit encodings decode: `adds r0, r1, #3`, `movs r2, #200`, `ldr r3, [sp, #8]`, `bx lr`,
-- `mov r8, sp`, `b .-4` and a 32-bit prefix that is cut off.
#guard decode [0xc8, 0x1c] == some (.dpImm .add true 0 1 3, 2)
#guard decode [0xc8, 0x22] == some (.movImm true 2 200, 2)
#guard decode [0x02, 0x9b] == some (.ldst true .w 3 13 8, 2)
#guard decode [0x70, 0x47] == some (.bx 14, 2)
#guard decode [0xe8, 0x46] == some (.shImm .lsl false 8 13 0, 2)
#guard decode [0xfc, 0xe7] == some (.b (BitVec.ofInt 24 (-4)), 2)
#guard decode [0x01, 0xf1] == none

/-! ## The listing for the cross-check -/

/-- The encoder with a seeded bug, each of which `scripts/targets/thumb-encode-check.sh --selftest`
must catch: 1 the `i` bit of a modified immediate dropped, 2 `J1` and `J2` of `b.w` and `bl`
inverted, 3 the byte and halfword size fields swapped, 4 the two
halves of a shift amount swapped. -/
def bytesBug (bug : Nat) (i : Instr) : List UInt8 :=
  let wide (n : Nat) := natBytes 2 (n / 65536) ++ natBytes 2 (n % 65536)
  match bug, i with
  | 1, .dpImm op s d n imm => bytes (.dpImm op s d n (imm &&& 0x7ff))
  | 2, .b imm => wide (encN (.b (imm ^^^ 0x600000)))
  | 2, .bl imm => wide (encN (.bl (imm ^^^ 0x600000)))
  | 3, .ldst ld .b t n imm => bytes (.ldst ld .h t n imm)
  | 3, .ldst ld .h t n imm => bytes (.ldst ld .b t n imm)
  | 4, .shImm op s d m sh => bytes (.shImm op s d m ((sh >>> 2) ||| (sh <<< 3)))
  | _, i => bytes i

def hexByte (b : UInt8) : String :=
  let s := String.ofList (Nat.toDigits 16 b.toNat)
  if s.length < 2 then "0" ++ s else s

/-- The lines `bytes<TAB>text` of the cross-check, with the encoder bug `bug`. -/
def listing (bug : Nat) : List String :=
  sample.map fun i => s!"{String.join ((bytesBug bug i).map hexByte)}\t{asm i}"

def printListing (bug : Nat := 0) : IO Unit :=
  for l in listing bug do IO.println l

end Millipede.Thumb.Tests
