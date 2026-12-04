module

public import Millipede.Compile.AssembleProof
public import Millipede.Target.X64.SelectProof
public import Millipede.Top.Compile
public import Tests.Lin
meta import Millipede.Compile.AssembleProof
meta import Millipede.Target.X64.SelectProof
meta import Millipede.Top.Compile
meta import Tests.Lin

@[expose] public section

/-!
# Tests for instruction selection and assembly (x64)

This suite lowers, linearizes and selects Core terms and programs to x64 assembly, places them
in memory and runs them in the x64 ISA model. Functions follow one another from `0x400000`, data
starts at `0x800000`, and each function's data block lies in its stack frame. The machine's
events and result bytes are compared with the Lin interpreter and with the source, with no register locations and
with six. A runner that returns wrong bytes makes the same checks fail.

The assembler is checked against the same placement, since applying its relocations to its
`.text` section must reproduce exactly the code the machine ran.
-/

namespace Millipede.Tests.Select

open Millipede Millipede.Flat Millipede.Lin Millipede.X64 Millipede.Tests.Core Millipede.Sel
  Millipede.Tests.Lower Millipede.Tests.Lin

set_option maxRecDepth 100000

/-- Offsets of consecutive items of the given sizes from `base`, by name. -/
def layout : Nat → List (String × Nat) → List (String × Nat)
  | _, [] => []
  | a, (n, sz) :: rest => (n, a) :: layout (a + sz) rest

/-- The address of a symbol in a table. -/
def symOf (tbl : List (String × Nat)) (s : String) : Option UInt64 :=
  (tbl.lookup s).map UInt64.ofNat

def textBase : Nat := 0x400000
def dataBase : Nat := 0x800000
def bssBase : Nat := 0x900000

/-- The placement used by the tests, with functions in order from `textBase`, data from
`dataBase` and the writable regions from `bssBase`. -/
def placement {Ar : Asm.Arch} (A : Asm.Prog Ar) (db : Nat := dataBase) (bb : Nat := bssBase) :
    List (String × Nat) :=
  layout textBase (A.funs.map fun f => (f.name, Asm.seqSize Ar f.code)) ++
    layout db (A.data.map fun d => (d.1, d.2.length)) ++ layout bb A.bss

/-- The machine code of all functions, placed by `placement`. -/
def textOf {Ar : Asm.Arch} (A : Asm.Prog Ar) (db : Nat := dataBase) (bb : Nat := bssBase) :
    Option (List UInt8) :=
  let symTab := symOf (placement A db bb)
  A.funs.foldr (fun f acc => do
    let a ← symTab f.name
    let b ← f.bytes symTab a
    let r ← acc
    pure (b ++ r)) (some [])

/-- The image, with code `r-x` at `textBase`, data `r--` at `dataBase`, the zero-filled writable
regions `rw-` at `bssBase` and 64 KiB of stack. -/
def imageOf {Ar : Asm.Arch} (A : Asm.Prog Ar) (db : Nat := dataBase) (bb : Nat := bssBase) :
    Option Image := do
  let text ← textOf A db bb
  let main ← A.funs[A.main]?
  let entry ← symOf (placement A db bb) main.name
  let rodata := A.data.flatMap (·.2)
  let bss := (A.bss.map (·.2)).sum
  pure ⟨⟨UInt64.ofNat textBase, text, text.length, Perm.rx⟩ ::
      (if rodata.isEmpty then [] else [⟨UInt64.ofNat db, rodata, rodata.length, Perm.r_⟩]) ++
      (if bss = 0 then [] else [⟨UInt64.ofNat bb, [], bss, Perm.rw⟩]),
    entry, 65536⟩

/-- The backend's Lin passes with `k` preserved register locations, which allocate the program's
locations and pin each parameter to its argument location, and then selection. -/
def selectAt (k : Nat) (P : Lin.Prog) : Except String (Asm.Prog arch) :=
  (Compile.x64Prep { regs := some k } P).bind fun Q => select k (Compile.x64C {}) Q

/-- Selects a Lin program with `k` preserved register locations and places it. -/
def imageOfLin (k : Nat) (P : Lin.Prog) : Option Image :=
  match selectAt k P with
  | .ok A => imageOf A
  | .error _ => none

/-- Runs the machine from an image for `fuel` steps. -/
def runImage (oracle : Oracle) (img : Image) (fuel : Nat) : Option (X64.State × Nat) :=
  (Asm.msem isa linux).run oracle (img.init linux, 0) fuel

/-- The events of a program compiled to x64 and run for `fuel` machine steps. -/
def x64Events (k : Nat) (oracle : Oracle) (p : Program) (fuel : Nat) : Option (List Event) := do
  let img ← imageOfLin k (linearize (lowerProg p) p.mainData)
  let s ← runImage oracle img fuel
  pure s.1.world.events

/-- Stores of the bytes `bs` into the block whose address slot `BP` holds, one byte each, from
offset 0. -/
def storeBytes (bs : List UInt8) : Flat.Stmt :=
  bs.zipIdx.foldr (fun (b, i) rest => .seq (.store .w8 (.slot BP) (UInt64.ofNat i) (.imm b.toUInt64)) rest) .skip

/-- `linOf e` with `block BP` first, which points `main`'s base pointer at its own block as
`lowerProg` does, and then stores of the bytes of the parameters `env` into the block. -/
def linOfB {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes) : Lin.Prog :=
  let d := ctxSize varTypes
  linearize ⟨.seq (.block BP) (.seq (storeBytes (envBytes env))
      (lowerM e .none ⟨(paramOffs varTypes 0).map .own, d + t.size, d⟩)),
    FR + e.slotNeed⟩ (d + t.size + e.ownData)

/-- The displacement from `rsp` of `main`'s block in a selected program, read from the `lea` that
`block BP` selects to at the start of `main`'s body. -/
def mainBlockDisp (A : Asm.Prog arch) : Option UInt64 := do
  let f ← A.funs[A.main]?
  match f.blocks.head?.bind List.head? with
  | some (.op (.lea _ (.base .rsp disp))) => some disp.toUInt64
  | _ => none

/-- Runs the x64 code of a Core term for `fuel` machine steps, with its parameters' bytes stored
into `main`'s block first. It returns the result's bytes, read from `main`'s block at the end, and
the events. -/
def x64Run (k : Nat) (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes) (fuel : Nat) :
    Option (List UInt8 × List Event) := do
  let A ← (selectAt k (linOfB e env)).toOption
  let img ← imageOf A
  let disp ← mainBlockDisp A
  let s ← runImage oracle img fuel
  pure (bytesFrom s.1.mem (s.1.regs.gpr .rsp + disp + UInt64.ofNat (ctxSize varTypes)) t.size,
    s.1.world.events)

/-- The Lin interpreter's result bytes and events. -/
def linRes (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes) (fuel : Nat) :
    Option (List UInt8 × List Event) :=
  (linRun costModel1 oracle e env fuel).map fun r => (r.1, r.2.1)

/-! ## Terms: result bytes and events agree with Lin and with the source

Machine runs are slow under kernel reduction, so they are checked by compiled evaluation with
`#guard`. -/

/-- A target's machine run of a Core term, giving result bytes and events, and of a program,
giving events. The checks below are stated once for any runner, and run for x64 here and for
arm64 in `Tests/A64Select.lean`. -/
structure Runner where
  run : Oracle → {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Env varTypes → Nat → Option (List UInt8 × List Event)
  events : Oracle → Program → Nat → Option (List Event)

/-- The machine agrees with Lin on every `U64` primitive for the arguments `x y`. -/
def primsAgree (r : Runner) (x y : UInt64) : Bool :=
  let env : Env [.u64, .u64] := .cons y (.cons x .nil)
  [binU .add, binU .sub, binU .mul, binU .udiv, binU .umod, binU .band, binU .bor, binU .bxor,
    binU .shl, binU .shr].all (fun e => r.run oracle0 e env 2000 == linRes oracle0 e env 1000) &&
  [binU .eq, binU .ne, binU .ult, binU .ule, binU .ugt, binU .uge].all
    (fun e => r.run oracle0 e env 2000 == linRes oracle0 e env 1000)

/-- The result bytes of a term with two `U64` parameters. -/
def res2 (r : Runner) {t : Ty} (e : Exp [] [.u64, .u64] t) (y x : UInt64) : Option (List UInt8) :=
  (r.run oracle0 e (.cons y (.cons x .nil)) 2000).map (·.1)

/-- The names of the checks that fail. For terms, the result bytes and events must agree with
Lin and with the expected values, including `x / 0 = 0`, `x % 0 = x` and shift counts taken
mod 64. For programs, the machine trace must be the source trace. -/
def failing (r : Runner) : List String :=
  let w (n : UInt64) := some (Data.encodeBytes n)
  let checks : List (String × Bool) := [
    ("f 7", r.run oracle0 f_exp (.cons 7 .nil) 2000 == linRes oracle0 f_exp (.cons 7 .nil) 1000),
    ("f 7 = 50", (r.run oracle0 f_exp (.cons 7 .nil) 2000).map (·.1) == w 50),
    ("f 11 = 121", (r.run oracle0 f_exp (.cons 11 .nil) 2000).map (·.1) == w 121),
    ("f 2^32", r.run oracle0 f_exp (.cons 4294967296 .nil) 2000 ==
      linRes oracle0 f_exp (.cons 4294967296 .nil) 1000),
    ("clampAdd", r.run oracle0 clampAdd.fn.body (.cons 1 (.cons 18446744073709551615 .nil)) 4000 ==
      linRes oracle0 clampAdd.fn.body (.cons 1 (.cons 18446744073709551615 .nil)) 2000),
    ("clamp3 = 6", (r.run oracle0 clamp3 (.cons 1 (.cons 2 (.cons 3 .nil))) 8000).map (·.1) == w 6),
    ("clamp3", r.run oracle0 clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 8000 ==
      linRes oracle0 clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 4000),
    -- A wrong value is noticed.
    ("f 7 ≠ 49", (r.run oracle0 f_exp (.cons 7 .nil) 2000).map (·.1) != w 49),
    ("prims", [(3, 5), (7, 0), (0, 0), (18446744073709551615, 2),
      (18446744073709551615, 18446744073709551615), (1, 65), (12345678901, 64),
      (0x123456789abcdef0, 0xfedcba9876543210)].all fun (x, y) => primsAgree r x y),
    ("9 / 0", res2 r (binU .udiv) 0 9 == w 0), ("9 % 0", res2 r (binU .umod) 0 9 == w 9),
    ("9 % 4", res2 r (binU .umod) 4 9 == w 1), ("9 / 4", res2 r (binU .udiv) 4 9 == w 2),
    ("1 << 65", res2 r (binU .shl) 65 1 == w 2),
    ("useDiv", r.run oracle0 useDiv (.cons 3 (.cons 20 .nil)) 10000 ==
      linRes oracle0 useDiv (.cons 3 (.cons 20 .nil)) 5000),
    ("useDiv 0", r.run oracle0 useDiv (.cons 0 (.cons 20 .nil)) 10000 ==
      linRes oracle0 useDiv (.cons 0 (.cons 20 .nil)) 5000),
    ("twoWrites", r.run histOracle twoWrites .nil 5000 == linRes histOracle twoWrites .nil 2000),
    ("exitLoop", r.run histOracle exitLoop .nil 30000 == linRes histOracle exitLoop .nil 10000),
    ("hello", r.events histOracle hello 2000 == some (hello.events histOracle 5)),
    ("hello oracle0", r.events oracle0 hello 2000 == some (helloEvents oracle0)),
    ("counter", r.events histOracle counter 30000 == some (counter.events histOracle 10)),
    ("resProg", r.events histOracle resProg 60000 == some (resProg.events histOracle 10)),
    ("callProg", r.events histOracle callProg 60000 == some (callProg.events histOracle 10)),
    -- A short run sees a prefix of the source trace.
    ("counter prefix", (r.events histOracle counter 300).map (·.isPrefixOf (counter.events histOracle 10)) ==
      some true)]
  checks.filterMap fun (n, b) => if b then none else some n

/-- The x64 runner with `k` register locations, where `k = 0` puts every location in a frame
slot. -/
def x64Runner (k : Nat) : Runner := ⟨x64Run k, x64Events k⟩

#guard failing (x64Runner 0) == []
-- With 5 register locations, as in `compile`, where `r15` is reserved, every location below 5 is
-- a register and the others are frame slots.
#guard failing (x64Runner 5) == []
-- A runner that returns the wrong bytes fails.
#guard failing ⟨fun oracle _ _ e env n => (x64Run 0 oracle e env n).map fun r => (r.1.map (· + 1), r.2),
  x64Events 0⟩ != []
-- The slower runs of `sumTo 10`, `sumWhile` and `resLoop` are in `Tests/SelectLoops.lean`.

/-! ## The assembler -/

/-- Assembles, places `.text` at `textBase` with each function at its offset from `placement`,
applies the relocations with the placement's symbols and compares the result with the code the
machine ran. -/
def asmAgrees (P : Lin.Prog) (k : Nat := 0) : Bool :=
  match selectAt k P with
  | .error _ => false
  | .ok A =>
    match assemble A with
    | .error _ => false
    | .ok obj =>
      match obj.sections[Asm.textSec]? with
      | none => false
      | some sec =>
        applyRelocs (symOf (placement A)) (UInt64.ofNat textBase) Asm.textSec obj.relocs sec.bytes ==
          textOf A

#guard asmAgrees (linearize (lowerProg hello) hello.mainData)
#guard asmAgrees (linearize (lowerProg callProg) callProg.mainData)
#guard asmAgrees (linearize (lowerProg counter) counter.mainData)
#guard asmAgrees (linOf clamp3)
#guard asmAgrees (linOf sumWhile)
#guard asmAgrees (linearize (lowerProg callProg) callProg.mainData) 5
#guard asmAgrees (linOf sumWhile) 5
-- Each call between functions is a relocation, because `assemble` does not know the callee's
-- address.
#guard (match selectAt 0 (linOf clamp3) with
    | .ok A => (assemble A).toOption.map (fun o => o.relocs.length)
    | .error _ => none) == some 2

/-! ## Data blocks and refusals -/

-- `main`'s data block lives in its frame, so the program has no writable region.
#guard (select 0 0 (memProg 16 8)).toOption.map (·.bss) == some []
-- A store and a byte load are selected to three instructions each, which access `[a + off]`
-- with `a` in `rax`, and the entry is `push rbp; mov rbp, rsp; sub rsp, 8F` alone.
#guard (select 0 0 (memProg 16 8)).toOption.map (fun A => A.funs.map (·.blocks.map List.length)) ==
    some [[3, 3, 3, 1]]
#guard (select 0 0 (memProg 16 8)).toOption.map (fun A => A.funs.map (·.blocks.take 1)) ==
    some [[[.op (.movRI .rax 8),
      .op (.movRI .r10 0x1122334455667788), .op (.store (.base .rax 0) .r10)]]]
#guard (select 0 0 (memProg 16 8)).toOption.map (fun A => A.funs.map (·.entry.drop 3)) ==
    some [[]]
/-! ### `write` from a memory buffer

A memory buffer is a pointer and a length. -/

/-- A hand-built Flat program whose `main` has a 16-byte block. It puts the block's address into
slot 0 by `block`, computes the little-endian word `"hi!\n"` at run time and stores it at the
block's start, writes the 4 bytes from there and then the first 2 of them, and exits with status 0.
`scripts/check/differential.sh` runs its ELF image under qemu and expects the output `hi!\nhi`. -/
def membufFlat : Flat.Prog :=
  ⟨.seq (.block 0)
    (.seq (.bin .add 1 (.imm 0x0a216900) (.imm 0x68))
    (.seq (.store .w64 (.slot 0) 0 (.slot 1))
    (.seq (.ext "write" false 2 [.word (.imm 1), .mem (.slot 0) (.imm 4)])
    (.seq (.ext "write" false 2 [.word (.imm 1), .mem (.slot 0) (.imm 2)])
    (.ext "exit" true 2 [.word (.imm 0)]))))), 4⟩

/-- The events hold the bytes of the buffers and never their addresses. -/
example : ((Flat.nextN costModel1 oracle0 40 (membufFlat.init Millipede.Tests.Lower.zeroStart)).world.events.map
    fun e => (e.sym, e.args, e.bytesIn)) =
    [("write", [1], [[104, 105, 33, 10]]), ("write", [1], [[104, 105]]), ("exit", [0], [])] := by
  decide +kernel

-- The selected block of each memory `write` has eight instructions, which compute the address
-- (with `add rax, imm32`), set `rsi`, `rdi`, `rdx` and `rax := 1`, run `syscall` and store the
-- result. The first block is `block`, which puts the address of `main`'s block, above its four
-- slots, into `rax` and stores it in slot 0, and the second adds an immediate by `add rax, 104`.
#guard (select 0 0 (linearize membufFlat 16)).toOption.map
    (fun A => A.funs.map (·.blocks.map List.length)) == some [[2, 3, 3, 8, 8, 4, 1]]
#guard (select 0 0 (linearize membufFlat 16)).toOption.map (fun A => A.funs.map (·.blocks.take 2)) ==
    some [[[.op (.lea .rax (.base .rsp 32)), .op (.store (.base .rsp 0) .rax)],
      [.op (.movRI .rax 0x0a216900), .op (.aluRI .add .rax 104), .op (.store (.base .rsp 8) .rax)]]]
-- An addition of an immediate into another register is one `lea`, and into the same register
-- one `add`.
example : binImm .add .rdx .rbx 0x6a = some [.lea .rdx (.base .rbx 0x6a)] := by decide
example : binImm .add .rbx .rbx 0x6a = some [.aluRI .add .rbx 0x6a] := by decide
/-- Lin executes a memory buffer only inside a live block and is stuck outside it, so the proof of
`select` may assume that the bytes are in the running activation's block. -/
example : (Lin.Instr.ext "write" false 0 [.word (.imm 1), .mem (.imm 12) (.imm 4)]).memOk
    (Blocks.start ⟨StackOracle.zero, fun _ => 0, ⟨0, 16, 0⟩⟩) Flat.Frame.zero = true := by decide
example : (Lin.Instr.ext "write" false 0 [.word (.imm 1), .mem (.imm 13) (.imm 4)]).memOk
    (Blocks.start ⟨StackOracle.zero, fun _ => 0, ⟨0, 16, 0⟩⟩) Flat.Frame.zero = false := by decide

-- `.block x` in a function with data selects as `lea` of `rsp` plus the frame words below the
-- block, here one slot, followed by the store into slot 0. In a function without data it is
-- refused, and a `main` with data selects it in the same way.
def blockProg : Lin.Prog :=
  ⟨[⟨"f", 1, [.block 0, .ret], [], 24⟩, ⟨"m", 1, [.call 0 [] 0, .ext "exit" true 0 [.word (.imm 0)]], [], 0⟩], 1⟩
#guard (select 0 0 blockProg).toOption.map (fun A => (A.funs[0]?.bind (·.blocks[0]?)).bind (·.head?)) ==
  some (some (.op (.lea .rax (.base .rsp 8))))
#guard (select 0 0 ⟨[⟨"m", 1, [.block 0], [], 0⟩], 0⟩).toOption.isNone == true
#guard (select 0 0 ⟨[⟨"m", 1, [.block 0, .ext "exit" true 0 [.word (.imm 0)]], [], 24⟩], 0⟩).toOption.map
  (fun A => (A.funs[0]?.bind (·.blocks[0]?)).bind (·.head?)) == some (some (.op (.lea .rax (.base .rsp 8))))
-- An unknown extern is refused.
#guard (select 0 0 ⟨[⟨"m", 1, [.ext "open" false 0 []], [], 0⟩], 0⟩).toOption.isNone == true
-- A frame too large for 32-bit displacements is refused.
#guard (select 0 0 ⟨[⟨"m", 2 ^ 24, [], [], 0⟩], 0⟩).toOption.isNone == true
-- A call with more arguments than the callee's frame is refused.
#guard (select 0 0 ⟨[⟨"g", 0, [.ret], [], 0⟩, ⟨"m", 1, [.call 0 [.imm 1] 0], [], 0⟩], 1⟩).toOption.isNone
    == true

end Millipede.Tests.Select

