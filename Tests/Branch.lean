module

public import Tests.Lin
public import Millipede.RegAlloc.Branch
meta import Tests.Lin
meta import Millipede.RegAlloc.Branch

@[expose] public section

/-!
# Tests for the branch pass

Each test is a small Lin program whose rewrite by `RegAlloc.Branch.branches` is compared with the
expected code, so that a change in the facts shows as a different rewrite. The checker accepts
every rewrite, and the rewritten programs run in the Lin interpreter to the source's slots and
memory.

The programs cover a loop's break flag negated by `bxor flag 1`, a conjunction `band` of two flags
that are each 1 or 0 after a join, a `jz` on a copy of such a flag, a byte store of a value masked
to its low byte, an addition of a slot known to be 0, and a `jz` on slots known to be 0 and not 0, after which
code that nothing reaches is known never to run.

Two seeded bugs are each rejected by the checker and change the run when they are not checked. The
first negates nothing at the break flag, so that the loop's exit test is inverted. The second drops
the mask of a word store, which writes the high bytes too.
-/

namespace Millipede.Tests.Branch

open Millipede Millipede.Flat Millipede.Lin Millipede.RegAlloc Millipede.Tests.Core
  Millipede.Tests.Lin

/-- A program of the one function `code`, with a data region of 16 bytes. -/
def prog (code : List Instr) : Lin.Prog := { funs := [⟨"main", 8, code, []⟩], main := 0, mem := 16 }

/-- The code of the branch pass's rewrite of `prog code`, which is `code` itself when the checker
refuses. -/
def rw (code : List Instr) : List Instr := ((Branch.branches (prog code)).funs.head?.map (·.code)).getD []

/-- The facts the pass computes for `prog code`. -/
def facts (code : List Instr) : Array (Array (List Branch.Fact)) := #[(Branch.rwFn ⟨"main", 8, code, []⟩).2]

/-- The rewrite `code'` of `code` with the facts `FS` passes the checker. -/
def accepts (code code' : List Instr) (FS : Array (Array (List Branch.Fact))) : Bool :=
  Branch.check (prog code) (prog code') FS

/-- The source and its rewrite end with the same slots and memory byte. -/
def sameRun (code : List Instr) : Bool := runSlots (prog code) 100 == runSlots (prog (rw code)) 100

/-! ## A break flag -/

/-- A loop that counts in slot 1 until its flag, slot 2, is set by `counter = 3`, and tests the
flag through `bxor flag 1`. At the loop's head the flag is 0 or 1. -/
def flagLoop : List Instr :=
  [.mov 2 (.imm 0), .mov 1 (.imm 0),
   .mov 4 (.slot 2), .bin .bxor 5 (.slot 4) (.imm 1), .jz (.slot 5) 9,
   .bin .add 1 (.slot 1) (.imm 1), .bin .eq 3 (.slot 1) (.imm 3), .mov 2 (.slot 3), .jmp 2,
   .mov 0 (.slot 1), .jmp 10]

-- The exit test branches on `flag = 0`.
#guard (rw flagLoop)[4]? == some (.jcmp [⟨.eq, .slot 2, .imm 0⟩] 9)
#guard sameRun flagLoop
#guard runSlots (prog (rw flagLoop)) 100 == some (3, 3, 0)

/-- Seeded bug: the flag taken as its own negation, with the fact and the rewrite to match. -/
def flagBug : List Instr := (rw flagLoop).set 4 (.jcmp [⟨.ne, .slot 2, .imm 0⟩] 9)
def flagBugFacts : Array (Array (List Branch.Fact)) :=
  (facts flagLoop).modify 0 fun a => a.modify 4 (.cond 5 [⟨.ne, .slot 2, .imm 0⟩] :: ·)

#guard accepts flagLoop (rw flagLoop) (facts flagLoop)
#guard !accepts flagLoop flagBug flagBugFacts
#guard runSlots (prog flagBug) 100 != runSlots (prog flagLoop) 100

/-! ## A conjunction of flags -/

/-- Flags `a` (slot 2, `x ≠ 0`) and `b` (slot 3, `x < 5`) set on one arm of a branch each, then
their conjunction through the operand slots 4 and 5. -/
def flagAnd : List Instr :=
  [.load .w64 1 (.imm 0) 0, .mov 2 (.imm 0), .jz (.slot 1) 4, .mov 2 (.imm 1),
   .mov 3 (.imm 0), .bin .ult 6 (.slot 1) (.imm 5), .jz (.slot 6) 8, .mov 3 (.imm 1),
   .mov 4 (.slot 2), .mov 5 (.slot 3), .bin .band 7 (.slot 4) (.slot 5), .jz (.slot 7) 14,
   .mov 0 (.imm 1), .jmp 15, .mov 0 (.imm 2), .jmp 15]

#guard (rw flagAnd)[11]? == some (.jcmp [⟨.ne, .slot 2, .imm 0⟩, ⟨.ne, .slot 3, .imm 0⟩] 14)
#guard (rw flagAnd)[6]? == some (.jcmp [⟨.ult, .slot 1, .imm 5⟩] 8)
#guard sameRun flagAnd

/-- A `jz` on a copy of a flag branches on the flag. -/
def flagCopy : List Instr :=
  [.load .w64 1 (.imm 0) 0, .mov 2 (.imm 0), .jz (.slot 1) 4, .mov 2 (.imm 1),
   .mov 4 (.slot 2), .jz (.slot 4) 7, .mov 0 (.imm 1), .jmp 7]

#guard (rw flagCopy)[5]? == some (.jz (.slot 2) 7)
#guard sameRun flagCopy

/-! ## A masked byte store -/

/-- A byte store of `(x + 456) &&& 255`. -/
def mask (w : Flat.Width) : List Instr :=
  [.load .w8 1 (.imm 0) 0, .bin .add 2 (.slot 1) (.imm 456), .bin .band 3 (.slot 2) (.imm 255),
   .store w (.imm 0) 8 (.slot 3), .load .w64 0 (.imm 0) 8, .jmp 5]

#guard (rw (mask .w8))[3]? == some (.store .w8 (.imm 0) 8 (.slot 2))
#guard sameRun (mask .w8)
#guard runSlots (prog (rw (mask .w8))) 100 == some (200, 0, 0)
-- A word store keeps its mask.
#guard (rw (mask .w64))[3]? == some (.store .w64 (.imm 0) 8 (.slot 3))

/-- Seeded bug: the mask of the word store dropped as for a byte store. -/
def maskBug : List Instr := (rw (mask .w64)).set 3 (.store .w64 (.imm 0) 8 (.slot 2))

#guard !accepts (mask .w64) maskBug (facts (mask .w64))
#guard runSlots (prog maskBug) 100 != runSlots (prog (mask .w64)) 100

/-! ## Known constants -/

/-- An addition of a slot known to be 0, and `jz` on slots known to be 5 and 0. -/
def consts : List Instr :=
  [.mov 2 (.imm 0), .load .w64 1 (.imm 0) 0, .bin .add 1 (.slot 1) (.slot 2), .mov 3 (.imm 5),
   .jz (.slot 3) 7, .jz (.slot 2) 7, .mov 0 (.imm 1), .jmp 7]

#guard ((rw consts).drop 2).take 4 == [.mov 1 (.slot 1), .mov 3 (.imm 5), .jmp 5, .jmp 7]
#guard sameRun consts

-- The reactor loop's `jz` on a non-zero immediate stays.
#guard (rw [.jz (.imm 1) 2, .jmp 0, .jmp 2])[0]? == some (.jz (.imm 1) 2)

end Millipede.Tests.Branch
