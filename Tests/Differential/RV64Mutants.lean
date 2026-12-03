module

public import Millipede.Top.Compile
meta import Millipede.Top.Compile

@[expose] public section

/-!
# RV64 selection mutants

Each mutant rewrites the RV64 Asm program that the selector of `compile` produced, before
assembly, which has the effect of a bug in instruction selection. The self-test of
`scripts/check/differential-rv64.sh` requires the runs of the mutant's functions to fail. The mutants are
these:
* `rv64-cond` branches on the opposite condition of a `bne`, `beq`, `bltu` or `bgeu`;
* `rv64-slot-scale` loads frame words from `8y(sp)` with the offset doubled;
* `rv64-no-ra` leaves the save of `ra` out of the entry sequence;
* `rv64-li-shift` shifts a constant's partial results by 10 bits instead of 11;
* `rv64-byte-sext` sign-extends a byte load instead of zero-extending it;
* `rv64-misaligned` makes frames 8 bytes smaller, so that `sp` is not 16-byte aligned and the
  saved `ra` lands on the caller's word.
-/

namespace Millipede.Tests.Differential

open Millipede RV64

/-- A mutant with its name, the functions whose runs must fail, and a rewrite of each selected
instruction into a list of instructions. -/
structure RV64Mutant where
  name : String
  funcs : List String
  rewrite : Instr → List Instr

def rv64Mutants : List RV64Mutant := [
  ⟨"rv64-cond", ["cmps", "minmax", "clamp3"], fun
    | .branch .beq s t i => [.branch .bne s t i]
    | .branch .bne s t i => [.branch .beq s t i]
    | .branch .bltu s t i => [.branch .bgeu s t i]
    | .branch .bgeu s t i => [.branch .bltu s t i]
    | i => [i]⟩,
  ⟨"rv64-slot-scale", ["addClamp", "arith", "divmod"], fun
    | .load .d false r 2 y => [.load .d false r 2 (y + y)]
    | i => [i]⟩,
  ⟨"rv64-no-ra", ["addClamp", "arith", "mop"], fun
    | .store .d 1 2 _ => []
    | i => [i]⟩,
  ⟨"rv64-li-shift", ["bigImm", "lcg", "addClamp"], fun
    | .shImm .slli d s 11 => [.shImm .slli d s 10]
    | i => [i]⟩,
  ⟨"rv64-byte-sext", ["bTok", "bOps", "ovByte"], fun
    | .load .b true d s i => [.load .b false d s i]
    | i => [i]⟩,
  ⟨"rv64-misaligned", ["addClamp", "arith", "mop"], fun
    | .opImm .addi 2 2 imm => [.opImm .addi 2 2 (if imm.toNat ≥ 2048 then imm + 8 else imm - 8)]
    | i => [i]⟩]

/-- Apply a mutation to every instruction of a symbolic sequence. -/
def rv64MutSeq (m : RV64Mutant) (is : List Select.SI) : List Select.SI :=
  is.flatMap fun
    | .op i => (m.rewrite i).map .op
    | .fix k i r => (m.rewrite i).map (.fix k · r)

/-- The RV64 pipeline with the options `o`, with each block of the selected program rewritten by
`rw`. -/
def compileRV64Rw (rw : List Select.SI → List Select.SI) (p : Program) (o : Compile.Options := {}) :
    Except String ByteArray := do
  if Compile.checks p = false then throw "checks"
  let fp ← Flat.lower p
  let P ← Compile.rv64Prep o (Lin.linearize fp p.mainData)
  let A ← Select.selectFb (Compile.rv64K o) (Compile.rv64C o) P o.selRV64
  let A' : Asm.Prog RV64.arch := { A with funs := A.funs.map fun f =>
    { f with entry := rw f.entry, blocks := f.blocks.map rw } }
  let obj ← Asm.assemble RV64.asm A'
  let kc := Select.kcUsed (Compile.rv64K o) (Compile.rv64C o) P o.selRV64
  let img ← Link.link (Compile.linkConfigRV64W kc.1 kc.2 P) [obj]
  let bs ← rv64Linux.fmt.write img
  pure ⟨bs.toArray⟩

/-- The RV64 pipeline of options `o` with a selection mutant. -/
def compileRV64Mut (m : RV64Mutant) (p : Program) (o : Compile.Options := {}) :
    Except String ByteArray := compileRV64Rw (rv64MutSeq m) p o

end Millipede.Tests.Differential
