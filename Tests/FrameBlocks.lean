module

public import Tests.Select
meta import Tests.Select

@[expose] public section

/-!
# Checks of the x64 frame layout with data blocks and of the machine oracle's count

These checks fix two facts before the x64 proof relies on them. The first is the frame layout of
a program whose functions have data blocks: each activation's slots and save words lie at its stack
pointer, its block lies above them and below its return address, the frame is rounded over both so
that `rsp` is 16-aligned at every call, and the blocks that Lin's `Blocks.push` places under the
oracle the machine defines are the machine's blocks and are nested. A block is 8-aligned, and
16-aligned only when the slot and save words are even in number. The second is the oracle's count of
calls: in a run of selected code, the states whose program counter is the address of the `call`
instruction of a Lin call are exactly Lin's calls, in the same order. The count is taken at call
sites because a frameless function's first instruction is its label 0, which a Lin jump may target.
-/

namespace Millipede.Tests.FrameBlocks

open Millipede Millipede.Flat Millipede.Lin Millipede.X64 Millipede.Tests.Select Millipede.Sel Millipede.Tests.Core Millipede.Tests.Lower

/-! ## Nested blocks -/

/-- Whether the live blocks, innermost first, are nested above `lo`, as `NestedList` says: each
block other than the root has its `below` at or above `lo` and at or below its base, and ends at or
below the address below which its caller places callees, and the root's bytes end at or below
`lo`. -/
def nested (lo : Nat) : List Block → Bool
  | [] => true
  | [root] => decide (root.base.toNat + root.size ≤ lo)
  | inner :: outer :: rest =>
    decide (inner.base.toNat + inner.size ≤ outer.below.toNat ∧ lo ≤ inner.below.toNat ∧
      inner.below.toNat ≤ inner.base.toNat) && nested lo (outer :: rest)

/-- Whether two blocks' byte ranges do not overlap. -/
def apart (x y : Block) : Bool :=
  decide (x.base.toNat + x.size ≤ y.base.toNat ∨ y.base.toNat + y.size ≤ x.base.toNat)

/-- Whether every two distinct positions of the live list hold blocks whose bytes do not overlap. -/
def pairwiseApart (bs : List Block) : Bool :=
  (List.range bs.length).all fun i => (List.range bs.length).all fun j =>
    i == j || match bs[i]?, bs[j]? with
      | some x, some y => apart x y || x.size == 0 || y.size == 0
      | _, _ => true

/-! ## Lin's placement is not nested by itself -/

/-- A block state with the caller's block `[0x1000, 0x1018)` above the stack bottom `0x800`, its
callees placed below `0xff0`, the root's data `[0x100, 0x140)` below it, and the given fill, with
drop 16, for the next call. -/
def withFill (gap : Nat) : Blocks :=
  ⟨fun _ => ⟨gap, fun _ => 0, 16⟩, 1, ⟨0x1000, 24, 0xff0⟩, [⟨0x100, 64, 0x2000⟩]⟩

/-- The caller's block lies above its `below`, and the list is nested. -/
example : nested 0x800 (withFill 48).live = true := by decide
/-- A callee's `below` is its base less the drop. -/
example : (withFill 48 |>.push 24).cur = ⟨0xfc0, 24, 0xfb0⟩ := by decide

/-- A gap of `2 ^ 64` is not clamped, so the callee's block starts at its caller's `below` and
the two blocks overlap. -/
example : (withFill (2 ^ 64)).calleeBase 24 = 0xff0 := by decide
example : nested 0x800 (withFill (2 ^ 64) |>.push 24).live = false := by decide
example : pairwiseApart (withFill (2 ^ 64) |>.push 24).live = false := by decide
/-- A gap larger than the caller's base wraps the callee's block to the top of the address space. -/
example : (withFill 0x2000).calleeBase 24 = 0xFFFFFFFFFFFFEFF0 := by decide
example : nested 0x800 (withFill 0x2000 |>.push 24).live = false := by decide
/-- A gap that the machine gives is nested. -/
example : nested 0x800 (withFill 48 |>.push 24).live = true := by decide
example : pairwiseApart (withFill 48 |>.push 24).live = true := by decide

/-! ## The frame layout of the test program -/

/-- The layout of one function's frame: its data bytes, its slot and save words (`Sel.frameW`) and
whether it returns. -/
structure Lay where
  /-- the bytes of the function's block -/
  data : Nat
  /-- the slot and save words, `Sel.frameW k c fn.frame` -/
  fw : Nat
  /-- whether the function returns, so its frame has a return-address word -/
  returns : Bool
deriving Repr

/-- The data words of a frame. -/
def Lay.dW (l : Lay) : Nat := (l.data + 7) / 8

/-- The frame words below the return address: slots and saves, then data, rounded by `alignW`. -/
def Lay.abiW (l : Lay) : Nat := alignW l.returns (l.fw + l.dW)

/-- The words from an activation's first word to its caller's. -/
def Lay.next (l : Lay) : Nat := l.abiW + 1

/-- Word intervals of one frame at word `j`: slots and saves, data, return address. -/
def Lay.parts (l : Lay) (j : Nat) : List (Nat × Nat) :=
  [(j, j + l.fw), (j + l.fw, j + l.fw + l.dW), (j + l.abiW, j + l.abiW + 1)]

/-- The fill's gap: the bytes from the caller's frame bottom down to the callee's block, which
starts after the callee's slot and save words. -/
def Lay.gap (l : Lay) : Nat := 8 * (l.next - l.fw)

/-- The fill's drop: the bytes from the callee's block down to its frame bottom. -/
def Lay.drop (l : Lay) : Nat := 8 * l.fw

/-- Whether word intervals are pairwise disjoint, empty ones aside. -/
def disjoint (xs : List (Nat × Nat)) : Bool :=
  xs.all fun a => xs.all fun b => a == b || a.2 ≤ b.1 || b.2 ≤ a.1 || a.1 == a.2 || b.1 == b.2

/-- The test program's frames as in x1b.s: `g` a leaf with 24 bytes of data and no saves, `f`
with 24 bytes of data and one save word that calls `g`, and `main` without data and with one save
word that calls `f`. -/
def gL : Lay := ⟨24, 0, true⟩
def fL : Lay := ⟨24, 1, true⟩
def mainL : Lay := ⟨0, 1, false⟩

/-- The stack region is words `[0, N)` from `lo`; `main`'s frame ends at `N` (`BotOk .main`). -/
def lo : Nat := 0x7ff00000
def N : Nat := 1000
def jm : Nat := N - mainL.abiW
def jf : Nat := jm - fL.next
def jg : Nat := jf - gL.next

/-- `f`'s frame is 40 bytes below its return address: one save word, 24 of data, no padding. -/
example : (8 * fL.next, 8 * gL.abiW, 8 * mainL.abiW) = (48, 24, 16) := by decide
/-- The fill at `f`'s call of `g` depends on `g` alone: `g`'s block starts 32 bytes below `f`'s
frame bottom and is `g`'s frame bottom, as `g` has no slot or save words. The fill at `main`'s call
of `f` places `f`'s block 40 bytes below `main`'s frame bottom and `f`'s frame bottom 8 below it. -/
example : (gL.gap, gL.drop, fL.gap, fL.drop) = (32, 0, 40, 8) := by decide
/-- Frames do not overlap and a calling function's `rsp` is 16-aligned. -/
example : disjoint (gL.parts jg ++ fL.parts jf ++ mainL.parts jm) = true := by decide
example : (lo + 8 * jf) % 16 = 0 ∧ (lo + 8 * jm) % 16 = 0 ∧ (lo + 8 * N) % 16 = 0 := by decide
/-- `f` has an odd number of slot and save words, so its block is 8-aligned and not 16-aligned. -/
example : (lo + 8 * (jf + fL.fw)) % 16 = 8 := by decide
/-- A frame rounded over the slots alone and then extended by the block misaligns `rsp` at `f`'s
call, as x1b.s's second run shows. -/
example : (8 * (alignW true fL.fw + fL.dW)) % 16 ≠ (8 * fL.abiW) % 16 := by decide

/-- The fill that the machine oracle reads at the `call` of a function with layout `l`: the gap and
drop of `l`, and the machine's bytes (here, the address's low byte, as a stand-in for stale stack
bytes). -/
def machineFill (l : Lay) : Fill := ⟨l.gap, fun off => UInt8.ofNat off, l.drop⟩

/-- Lin's block state after `main` calls `f` and `f` calls `g` under the machine oracle, from the
root block `⟨D, M, wa lo jm⟩`. -/
def rootBlock : Block := ⟨0x400000, 64, wa lo jm⟩
def afterCalls : Blocks :=
  ((⟨fun n => if n = 0 then machineFill fL else machineFill gL, 0, rootBlock, []⟩ : Blocks).push
    fL.data).push gL.data

/-- Each callee's block is the machine's block above its slot and save words, and its `below` is
its `rsp`: `⟨wa lo (j + fw), data, wa lo j⟩`. `f`'s `below` lies below its base. -/
example : afterCalls.live =
    [⟨wa lo (jg + gL.fw), 24, wa lo jg⟩, ⟨wa lo (jf + fL.fw), 24, wa lo jf⟩, rootBlock] := by
  decide
/-- The machine oracle's blocks are nested and pairwise apart, and `calls` counts both calls. -/
example : nested lo afterCalls.live = true ∧ pairwiseApart afterCalls.live = true ∧
    afterCalls.calls = 2 := by decide

/-! ## The machine oracle's count of calls -/

/-- The reactor `Tests.Lin.callProg`, whose step calls `clamp3`, which calls `clampAdd` twice,
after the backend's Lin passes with five preserved register locations. -/
def prepped : Option Lin.Prog :=
  match Compile.x64Prep { regs := some 5 } (linearize (lowerProg Lin.callProg) Lin.callProg.memBytes) with
  | .ok Q => some Q
  | .error _ => none


/-- The selected program. -/
def asmProg : Option (Asm.Prog arch) := do
  let Q ← prepped
  match select 5 (Compile.x64C {}) Q with
  | .ok A => some A
  | .error _ => none

/-- The addresses of the `call` instructions of the Lin calls of the selected program, with
their callees: the label of the call's block plus the bytes before its `call`. -/
def callSites : List (UInt64 × Nat) := Id.run do
  let some Q := prepped | return []
  let some A := asmProg | return []
  let symTab := symOf (placement A)
  let mut out : List (UInt64 × Nat) := []
  for i in List.range Q.funs.length do
    let some fn := Q.funs[i]? | continue
    let some f := A.funs[i]? | continue
    let some a := symTab f.name | continue
    for p in List.range fn.code.length do
      match fn.code[p]?, f.blocks[p]? with
      | some (.call g _ _), some b =>
        let pre := b.takeWhile fun si => match si with | .call (.sym _) => false | _ => true
        out := out ++ [(a + UInt64.ofNat (f.labelOff p + Asm.seqSize arch pre), g)]
      | _, _ => pure ()
  return out

/-- The callees of the Lin calls of a run of `fuel` steps, in order. -/
def linCalls (fuel : Nat) : List Nat := Id.run do
  let some Q := prepped | return []
  let mut s := Q.init ⟨StackOracle.zero, fun _ => 0, ⟨0, Q.mem, 0⟩⟩
  let mut out : List Nat := []
  for _ in List.range fuel do
    if s.world.halted then break
    match Q.funs[s.fn]?.bind (·.code[s.pc]?) with
    | some (.call g _ _) => out := out ++ [g]
    | _ => pure ()
    match Lin.step costModel1 0 Q oracle0 s with
    | some s' => s := s'
    | none => break
  return out

/-- The callees of the machine states of a run of `fuel` steps whose program counter is a call
site of `sites`, in order, and the number of states at the first instruction of function 0. -/
def machineCalls (sites : List (UInt64 × Nat)) (fuel : Nat) : List Nat × Nat := Id.run do
  let some A := asmProg | return ([], 0)
  let some img := imageOf A | return ([], 0)
  let some hAddr := A.funs[0]?.bind fun f => symOf (placement A) f.name | return ([], 0)
  let mut s := (img.init linux, 0)
  let mut out : List Nat := []
  let mut atH := 0
  for _ in List.range fuel do
    if s.1.world.halted then break
    let pc := s.1.regs.rip
    match sites.lookup pc with
    | some g => out := out ++ [g]
    | none => pure ()
    if pc == hAddr then atH := atH + 1
    match (Asm.msem isa linux).step oracle0 s with
    | some s' => s := s'
    | none => break
  return (out, atH)

-- `clampAdd` is frameless: its entry sequence is empty, so its label 0 is its first
-- instruction, and a Lin jump to position 0 of such a function would land there.
#guard (asmProg.bind (·.funs[0]?)).map (·.entry.length) == some 0
-- The reactor runs four steps, each calling `clamp3` once and `clampAdd` twice.
#guard linCalls 1000 == [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]
-- The machine's call-site states are Lin's calls, in order and by callee.
#guard (machineCalls callSites 5000).1 == linCalls 1000
-- A seeded bug, a table that misses a call site, is caught.
#guard (machineCalls callSites.tail 5000).1 != linCalls 1000
-- This program has no jump to position 0, so here the states at `clampAdd`'s first instruction
-- are its eight calls.
#guard (machineCalls callSites 5000).2 == 8

end Millipede.Tests.FrameBlocks
