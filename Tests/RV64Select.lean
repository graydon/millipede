module

public import Tests.Select
public import Millipede.Target.RV64.Select
meta import Tests.Select
meta import Millipede.Target.RV64.Select

@[expose] public section

/-!
# RV64 selection on the Lean model against Lin

These tests select Core terms for RV64, with slot locations and with register locations, place the
code from `0x400000` and the data region at `0x900000`, and run them on the RV64 model with the
RV64 Linux ABI. The terms make no extern calls, so a term's code ends at the `ret` of `main`,
where both Lin and the machine are stuck. Each side therefore runs until it is stuck, and the
result bytes in the data region must agree. Every `U64` primitive agrees on a range of arguments,
including a division by zero, which RISC-V's `divu` answers with all ones and the selector masks
to zero. The assembler's object, with its relocations applied for the same placement, must be the
code the machine ran.

A selector with a seeded bug, the division without its mask or a branch on the wrong condition,
makes the checks fail.
-/

namespace Millipede.Tests.RV64Select

open Millipede Millipede.Flat Millipede.Tests.Core Millipede.Tests.Select Millipede.Sel
  Millipede.Tests.Lower Millipede.Tests.Lin

/-- Runs a semantics for at most `fuel` steps, and returns the state at which it is stuck. -/
def runStuck (S : Sem) (oracle : Oracle) : S.State → Nat → S.State
  | s, 0 => s
  | s, n + 1 => match S.step oracle s with
    | some s' => runStuck S oracle s' n
    | none => s

/-- The result bytes of a term under Lin, run until stuck. -/
def linOut {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (env : Env varTypes) (fuel : Nat) : List UInt8 :=
  let P := linOf e
  let bs := envBytes env
  let s := runStuck (Lin.sem costModel1 0 P) oracle0
    ⟨P.main, 0, Frame.zero, [], fun a => bs.getD a.toNat 0, World.init, 0⟩ fuel
  rd s.mem (ctxSize varTypes) t.size

/-- A change made to the selected program, for seeding bugs. -/
abbrev Mutation := Asm.Prog RV64.arch → Asm.Prog RV64.arch

/-- The selection of `P` with `k` preserved and `c` caller-saved register locations, with far
branches when `far` and otherwise as `select` decides. -/
def selFar (far : Bool) (k c : Nat) (P : Lin.Prog) : Except String (Asm.Prog RV64.arch) :=
  if far then Sel.select (RV64.Select.selector k c {} (RegAlloc.Live.of P) true) P
  else RV64.Select.select k c P

/-- The result bytes of a term selected for RV64 with `k` preserved and `c` caller-saved register
locations, far when `far`, run on the model until stuck. -/
def rvOut (far : Bool) (k c : Nat) (mu : Mutation) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (env : Env varTypes) (fuel : Nat) : Option (List UInt8) := do
  let A ← (selFar far k c (linOfB e)).toOption
  let img ← imageOf (mu A)
  let s₀ := img.init RV64.linux
  let mem ← s₀.mem.write (UInt64.ofNat bssBase) (envBytes env)
  let s := runStuck (Asm.msem RV64.isa RV64.linux) oracle0 ({ s₀ with mem := mem }, 0) fuel
  pure (bytesFrom s.1.mem (UInt64.ofNat (bssBase + ctxSize varTypes)) t.size)

/-- The machine agrees with Lin on every `U64` primitive for the arguments `x y`. -/
def rvPrimsAgree (far : Bool) (k c : Nat) (mu : Mutation) (x y : UInt64) : Bool :=
  let env : Env [.u64, .u64] := .cons y (.cons x .nil)
  [binU .add, binU .sub, binU .mul, binU .udiv, binU .umod, binU .band, binU .bor, binU .bxor,
    binU .shl, binU .shr].all (fun e => rvOut far k c mu e env 400 == some (linOut e env 400)) &&
  [binU .eq, binU .ne, binU .ult, binU .ule, binU .ugt, binU .uge].all
    (fun e => rvOut far k c mu e env 400 == some (linOut e env 400))

/-- The names of the checks that fail. -/
def rvFailing (far : Bool) (k c : Nat) (mu : Mutation) : List String :=
  let w (n : UInt64) := some (Data.encodeBytes n)
  let checks : List (String × Bool) := [
    ("f 7 = 50", rvOut far k c mu f_exp (.cons 7 .nil) 2000 == w 50),
    ("f 7", rvOut far k c mu f_exp (.cons 7 .nil) 2000 == some (linOut f_exp (.cons 7 .nil) 2000)),
    ("f 2^32", rvOut far k c mu f_exp (.cons 4294967296 .nil) 2000 ==
      some (linOut f_exp (.cons 4294967296 .nil) 2000)),
    ("clamp3 = 6", rvOut far k c mu clamp3 (.cons 1 (.cons 2 (.cons 3 .nil))) 4000 == w 6),
    ("clamp3", rvOut far k c mu clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 4000 ==
      some (linOut clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 4000)),
    ("useDiv", rvOut far k c mu useDiv (.cons 3 (.cons 20 .nil)) 4000 ==
      some (linOut useDiv (.cons 3 (.cons 20 .nil)) 4000)),
    ("useDiv 0", rvOut far k c mu useDiv (.cons 0 (.cons 20 .nil)) 4000 ==
      some (linOut useDiv (.cons 0 (.cons 20 .nil)) 4000)),
    ("sumWhile", rvOut far k c mu sumWhile .nil 20000 == some (linOut sumWhile .nil 20000)),
    ("prims", [(3, 5), (7, 0), (0, 0), (18446744073709551615, 2),
      (18446744073709551615, 18446744073709551615), (1, 65), (12345678901, 64),
      (0x123456789abcdef0, 0xfedcba9876543210), (2047, 2048), (0x7fffffff, 0x80000000)].all
        fun (x, y) => rvPrimsAgree far k c mu x y),
    ("9 / 0", rvOut far k c mu (binU .udiv) (.cons 0 (.cons 9 .nil)) 400 == w 0),
    ("9 % 0", rvOut far k c mu (binU .umod) (.cons 0 (.cons 9 .nil)) 400 == w 9)]
  checks.filterMap fun (n, b) => if b then none else some n

#guard rvFailing false 0 0 id == []
#guard rvFailing false 6 0 id == []
#guard rvFailing false 6 10 id == []
-- Far branches, each a branch on the comparison over a `jal` to the label.
#guard rvFailing true 0 0 id == []
#guard rvFailing true 6 10 id == []

/-! ## Seeded bugs -/

/-- Changes every instruction of a selected program. -/
def mapInstrs (f : RV64.Instr → RV64.Instr) : Mutation := fun A =>
  let g : RV64.Select.SI → RV64.Select.SI
    | .op i => .op (f i)
    | .fix k i r => .fix k (f i) r
  { A with funs := A.funs.map fun fn =>
      { fn with entry := fn.entry.map g, blocks := fn.blocks.map (·.map g) } }

/-- The division without its mask, which leaves all ones for a zero divisor. -/
def noMask : Mutation := mapInstrs fun
  | RV64.Instr.op .and d _ 7 => RV64.Select.mv d d
  | i => i

/-- Branches on the opposite condition. -/
def badBranch : Mutation := mapInstrs fun
  | RV64.Instr.branch .bgeu s t imm => RV64.Instr.branch .bltu s t imm
  | RV64.Instr.branch .bltu s t imm => RV64.Instr.branch .bgeu s t imm
  | RV64.Instr.branch .beq s t imm => RV64.Instr.branch .bne s t imm
  | RV64.Instr.branch .bne s t imm => RV64.Instr.branch .beq s t imm
  | i => i

/-- A far branch that skips to the `jal` instead of over it, so it always jumps. -/
def shortSkip : Mutation := mapInstrs fun
  | RV64.Instr.branch c s t 4 => RV64.Instr.branch c s t 2
  | i => i

/-- A data access that drops its displacement, so it reaches the word at its base register. Frame
accesses, based on `sp` or `t3`, keep theirs. -/
def noDisp : Mutation := mapInstrs fun
  | RV64.Instr.load w u d b imm =>
    if b = RV64.Reg.sp ∨ b = RV64.Select.t3 then .load w u d b imm else .load w u d b 0
  | RV64.Instr.store w r b imm =>
    if b = RV64.Reg.sp ∨ b = RV64.Select.t3 then .store w r b imm else .store w r b 0
  | i => i

#guard (rvFailing false 0 0 noMask).contains "9 / 0"
#guard (rvFailing false 6 10 noDisp).contains "clamp3"
#guard rvFailing false 6 0 badBranch != []
#guard rvFailing true 6 0 badBranch != []
#guard rvFailing true 6 10 shortSkip != []
#guard rvFailing false 6 10 shortSkip == []

/-! ## Far branches -/

/-- `n` additions of a constant that takes twelve instructions to build. -/
def addChain {varTypes : List Ty} : Nat → Exp [] (.u64 :: varTypes) .u64
  | 0 => .atom v0
  | n + 1 => .let_ (bin .add v0 (.lit 0x123456789abcdef1)) (addChain n)

/-- A loop of three rounds whose body is 100 additions of `addChain`, too long for its branches
to reach near. -/
def bigLoop : Exp [] [] .u64 :=
  .loop0 100 (.lit 0) (bin .ltW v0 (.lit 3))
    (.let_ (.prim .wordToU64 (.cons v0 .nil)) (.let_ (bin .add v2 v0) (addChain 100)))

-- `select` chooses far for it, and the code agrees with Lin.
#guard RV64.Select.farOf 0 0 (linOf bigLoop) {}
#guard rvOut false 0 0 id bigLoop .nil 100000 == some (linOut bigLoop .nil 100000)
-- Under the standard convention the near code also does not reach, and the far code assembles.
#guard RV64.Select.farOf 0 0 (linOf bigLoop) { abi := true }
#guard (match Sel.select (RV64.Select.selector 0 0 { abi := true } (RegAlloc.Live.of (linOf bigLoop))
    true (linOf bigLoop)) (linOf bigLoop) with
  | .ok A => (Asm.assemble RV64.asm A).toOption.isSome
  | .error _ => false)
-- Near, its branches do not reach and the assembler refuses it.
#guard (match Sel.select (RV64.Select.selector 0 0 {} (RegAlloc.Live.of (linOf bigLoop)) false)
    (linOf bigLoop) with
  | .ok A => (Asm.assemble RV64.asm A).toOption.isNone
  | .error _ => false)

/-! ## The assembler -/

/-- Assembles, applies the relocations for the test placement and compares the result with the
code the machine ran. -/
def asmAgrees (P : Lin.Prog) (k c : Nat) (far : Bool := false) : Bool :=
  match selFar far k c P with
  | .error _ => false
  | .ok A =>
    match Asm.assemble RV64.asm A with
    | .error _ => false
    | .ok obj =>
      match obj.sections[Asm.textSec]? with
      | none => false
      | some sec =>
        applyRelocs (symOf (placement A)) (UInt64.ofNat textBase) Asm.textSec obj.relocs sec.bytes ==
          textOf A

#guard asmAgrees (linOf clamp3) 0 0
#guard asmAgrees (linOf sumWhile) 6 10
#guard asmAgrees (linOf useDiv) 6 0
#guard asmAgrees (linOf sumWhile) 6 10 (far := true)
-- A call to another function is a `jal` relocation, and the address of `mp_mem` is two more.
#guard (match RV64.Select.select 0 0 (linOfB clamp3) with
    | .ok A => (Asm.assemble RV64.asm A).toOption.map (fun o => (o.relocs.filter (·.sym != memSym)).length)
    | .error _ => none) == some 2

-- A program with extern calls is selected.
#guard (RV64.Select.select 0 0 (Lin.linearize (lowerProg hello) hello.memBytes)).toOption.isSome

end Millipede.Tests.RV64Select
