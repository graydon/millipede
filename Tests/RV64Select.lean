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
def runStuck (S : Sem) (ω : Oracle) : S.State → Nat → S.State
  | s, 0 => s
  | s, n + 1 => match S.step ω s with
    | some s' => runStuck S ω s' n
    | none => s

/-- The result bytes of a term under Lin, run until stuck. -/
def linOut {Γ : List Ty} {t : Ty} (e : Exp Γ t) (env : Env Γ) (fuel : Nat) : List UInt8 :=
  let P := linOf e
  let bs := envBytes env
  let s := runStuck (Lin.sem κ1 P) ω0
    ⟨P.main, 0, Frame.zero, [], fun a => bs.getD a.toNat 0, World.init, 0⟩ fuel
  rd s.mem (ctxSize Γ) t.size

/-- A change made to the selected program, for seeding bugs. -/
abbrev Mutation := Asm.Prog RV64.arch → Asm.Prog RV64.arch

/-- The result bytes of a term selected for RV64 with `k` preserved and `c` caller-saved register
locations, run on the model until stuck. -/
def rvOut (k c : Nat) (mu : Mutation) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (env : Env Γ)
    (fuel : Nat) : Option (List UInt8) := do
  let A ← (RV64.Select.select k c (linOf e)).toOption
  let img ← imageOf (mu A)
  let s₀ := img.init RV64.linux
  let mem ← s₀.mem.write (UInt64.ofNat bssBase) (envBytes env)
  let s := runStuck (Asm.msem RV64.isa RV64.linux) ω0 ({ s₀ with mem := mem }, 0) fuel
  pure (bytesFrom s.1.mem (UInt64.ofNat (bssBase + ctxSize Γ)) t.size)

/-- The machine agrees with Lin on every `U64` primitive for the arguments `x y`. -/
def rvPrimsAgree (k c : Nat) (mu : Mutation) (x y : UInt64) : Bool :=
  let env : Env [.u64, .u64] := .cons y (.cons x .nil)
  [binU .add, binU .sub, binU .mul, binU .udiv, binU .umod, binU .band, binU .bor, binU .bxor,
    binU .shl, binU .shr].all (fun e => rvOut k c mu e env 400 == some (linOut e env 400)) &&
  [binU .eq, binU .ne, binU .ult, binU .ule, binU .ugt, binU .uge].all
    (fun e => rvOut k c mu e env 400 == some (linOut e env 400))

/-- The names of the checks that fail. -/
def rvFailing (k c : Nat) (mu : Mutation) : List String :=
  let w (n : UInt64) := some (Data.encodeBytes n)
  let checks : List (String × Bool) := [
    ("f 7 = 50", rvOut k c mu f_exp (.cons 7 .nil) 2000 == w 50),
    ("f 7", rvOut k c mu f_exp (.cons 7 .nil) 2000 == some (linOut f_exp (.cons 7 .nil) 2000)),
    ("f 2^32", rvOut k c mu f_exp (.cons 4294967296 .nil) 2000 ==
      some (linOut f_exp (.cons 4294967296 .nil) 2000)),
    ("clamp3 = 6", rvOut k c mu clamp3 (.cons 1 (.cons 2 (.cons 3 .nil))) 4000 == w 6),
    ("clamp3", rvOut k c mu clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 4000 ==
      some (linOut clamp3 (.cons 5 (.cons 7 (.cons 18446744073709551610 .nil))) 4000)),
    ("useDiv", rvOut k c mu useDiv (.cons 3 (.cons 20 .nil)) 4000 ==
      some (linOut useDiv (.cons 3 (.cons 20 .nil)) 4000)),
    ("useDiv 0", rvOut k c mu useDiv (.cons 0 (.cons 20 .nil)) 4000 ==
      some (linOut useDiv (.cons 0 (.cons 20 .nil)) 4000)),
    ("sumWhile", rvOut k c mu sumWhile .nil 20000 == some (linOut sumWhile .nil 20000)),
    ("prims", [(3, 5), (7, 0), (0, 0), (18446744073709551615, 2),
      (18446744073709551615, 18446744073709551615), (1, 65), (12345678901, 64),
      (0x123456789abcdef0, 0xfedcba9876543210), (2047, 2048), (0x7fffffff, 0x80000000)].all
        fun (x, y) => rvPrimsAgree k c mu x y),
    ("9 / 0", rvOut k c mu (binU .udiv) (.cons 0 (.cons 9 .nil)) 400 == w 0),
    ("9 % 0", rvOut k c mu (binU .umod) (.cons 0 (.cons 9 .nil)) 400 == w 9)]
  checks.filterMap fun (n, b) => if b then none else some n

#guard rvFailing 0 0 id == []
#guard rvFailing 6 0 id == []
#guard rvFailing 6 10 id == []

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

#guard (rvFailing 0 0 noMask).contains "9 / 0"
#guard rvFailing 6 0 badBranch != []

/-! ## The assembler -/

/-- Assembles, applies the relocations for the test placement and compares the result with the
code the machine ran. -/
def asmAgrees (P : Lin.Prog) (k c : Nat) : Bool :=
  match RV64.Select.select k c P with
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
-- A call to another function is a `jal` relocation, and so is every access to `mp_mem`.
#guard (match RV64.Select.select 0 0 (linOf clamp3) with
    | .ok A => (Asm.assemble RV64.asm A).toOption.map (fun o => (o.relocs.filter (·.sym != memSym)).length)
    | .error _ => none) == some 2

-- A program with extern calls is selected.
#guard (RV64.Select.select 0 0 (Lin.linearize (lowerProg hello) hello.memBytes)).toOption.isSome

end Millipede.Tests.RV64Select
