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
to its low byte, an addition of a slot known to be 0, and a `jz` on slots known to be 0 and not 0,
after which code that nothing reaches is known never to run.

The programs also cover a second test of a comparison on the first test's fall-through edge and a
conjunction whose failed first test jumps past the join to the false arm, a left-associated `||`
whose true arm jumps past the test of the next join, and a flag set to 0 that falls into its test.

Each seeded bug is rejected by the checker and changes the run when it is not checked. One negates
nothing at the break flag, so that the loop's exit test is inverted, one drops the mask of a word
store, which writes the high bytes too, one takes a test that holds as sure to jump, one reads a
slot that a thread left stale, one threads a failed test to the true arm, one threads a true arm
past a test as if it jumped, and one turns a move of 0 into a jump to the true target.
-/

namespace Millipede.Tests.Branch

open Millipede Millipede.Flat Millipede.Lin Millipede.RegAlloc Millipede.Tests.Core
  Millipede.Tests.Lin

/-- A program of the one function `code`, with a data region of 16 bytes. -/
def prog (code : List Instr) : Lin.Prog := { funs := [⟨"main", 8, code, [], 0⟩], main := 0, mem := 16 }

/-- The code of the branch pass's rewrite of `prog code`, which is `code` itself when the checker
refuses. -/
def rw (code : List Instr) : List Instr := ((Branch.branches (prog code)).funs.head?.map (·.code)).getD []

/-- The facts the pass computes for `prog code`. -/
def facts (code : List Instr) : Array (Array (List Branch.Fact)) := #[(Branch.rwFn ⟨"main", 8, code, [], 0⟩).2]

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

/-- A `jz` on a copy of a flag. -/
def flagCopy : List Instr :=
  [.load .w64 1 (.imm 0) 0, .mov 2 (.imm 0), .jz (.slot 1) 4, .mov 2 (.imm 1),
   .mov 4 (.slot 2), .jz (.slot 4) 7, .mov 0 (.imm 1), .jmp 7]

-- The `jz` on the flag's source goes past the copy and the second test, both sure to fail on its
-- taken edge, and the copy's test, reached only with the flag 1, becomes a jump.
#guard (rw flagCopy)[2]? == some (.jz (.slot 1) 7)
#guard (rw flagCopy)[5]? == some (.jmp 6)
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

/-- An addition of a slot known to be 0, and `jz` on slots known to be 5 and 0, after which slot 1
is stored. -/
def consts : List Instr :=
  [.mov 2 (.imm 0), .load .w64 1 (.imm 0) 0, .bin .add 1 (.slot 1) (.slot 2), .mov 3 (.imm 5),
   .jz (.slot 3) 7, .jz (.slot 2) 7, .mov 0 (.imm 1), .store .w64 (.imm 0) 8 (.slot 1), .jmp 8]

-- The move of 5 starts a path through both tests, so it becomes a jump to the store, and nothing
-- reaches the tests.
#guard ((rw consts).drop 2).take 4 == [.mov 1 (.slot 1), .jmp 7, .jz (.slot 3) 7, .jz (.slot 2) 7]
#guard sameRun consts

/-- A second test of a comparison on the first test's fall-through edge, where it holds. -/
def retest : List Instr :=
  [.load .w64 1 (.imm 0) 0, .bin .ult 2 (.slot 1) (.imm 5), .jz (.slot 2) 5, .jz (.slot 2) 5,
   .mov 0 (.imm 1), .jmp 5]

#guard ((rw retest).drop 2).take 2 == [.jcmp [⟨.ult, .slot 1, .imm 5⟩] 5, .jmp 4]
#guard sameRun retest

/-- Seeded bug: the second test taken as sure to jump. -/
def retestBug : List Instr := (rw retest).set 3 (.jmp 5)

#guard !accepts retest retestBug (facts retest)
#guard runSlots (prog retestBug) 100 != runSlots (prog retest) 100

-- The reactor loop's `jz` on a non-zero immediate stays.
#guard (rw [.jz (.imm 1) 2, .jmp 0, .jmp 2])[0]? == some (.jz (.imm 1) 2)

/-! ## A conjunction that short-circuits -/

/-- `if x = 13 && x < 20` as the lowering leaves it: the conjunction joins a flag set to 0 on the
false arm with the second test, then tests the flag, with ticks between. The byte `x` is stored
first, so the facts do not know it, and slot 6 holds 9 until the join's copy writes it. Each arm
sets slot 0, which is stored to byte 15. When `read6`, the false arm reads slot 6. -/
def andJoin (x : UInt64) (read6 : Bool) : List Instr :=
  [.mov 6 (.imm 9), .store .w8 (.imm 0) 0 (.imm x), .load .w8 1 (.imm 0) 0,
   .bin .eq 2 (.slot 1) (.imm 13), .jz (.slot 2) 9,
   .tick .let_, .bin .ult 3 (.slot 1) (.imm 20), .mov 5 (.slot 3), .jmp 11,
   .tick .let_, .mov 5 (.imm 0),
   .tick .let_, .mov 6 (.slot 5), .jz (.slot 6) 16,
   .mov 0 (.imm 1), .jmp 17,
   if read6 then .mov 0 (.slot 6) else .mov 0 (.imm 2),
   .store .w8 (.imm 0) 15 (.slot 0), .jmp 18]

-- The first test's taken edge goes straight to the false arm, past the moves to the flag.
#guard (rw (andJoin 5 false))[4]? == some (.jcmp [⟨.eq, .slot 1, .imm 13⟩] 16)
#guard sameRun (andJoin 5 false) && sameRun (andJoin 13 false) && sameRun (andJoin 15 false)
#guard runSlots (prog (rw (andJoin 5 false))) 100 == some (2, 5, 2)
#guard runSlots (prog (rw (andJoin 13 false))) 100 == some (1, 13, 1)
-- Slot 6 is read after the join, so the pass does not thread past its write.
#guard (rw (andJoin 5 true))[4]? == some (.jcmp [⟨.eq, .slot 1, .imm 13⟩] 9)
#guard sameRun (andJoin 5 true)

/-- Seeded bug: the threaded rewrite of `andJoin` whose false arm reads slot 6, which the
rewrite leaves stale, checked with the facts of the version that does not read it. -/
def staleBug : List Instr := (rw (andJoin 5 false)).set 16 (.mov 0 (.slot 6))

#guard accepts (andJoin 5 false) (rw (andJoin 5 false)) (facts (andJoin 5 false))
#guard !accepts (andJoin 5 true) staleBug (facts (andJoin 5 false))
#guard runSlots (prog staleBug) 100 != runSlots (prog (andJoin 5 true)) 100

/-- Seeded bug: the first test's taken edge threaded to the true arm. -/
def armBug : List Instr := (rw (andJoin 5 false)).set 4 (.jcmp [⟨.eq, .slot 1, .imm 13⟩] 14)

#guard !accepts (andJoin 5 false) armBug (facts (andJoin 5 false))
#guard runSlots (prog armBug) 100 != runSlots (prog (andJoin 5 false)) 100

/-! ## Joins of `||` and of a flag that falls through -/

/-- `(x = 5 || x = 7) || x = 9` as the lowering leaves a left-associated `||`: the first join's
flag, slot 3, is set to 1 on its true arm, and the second join tests it. The answer is stored to
byte 15. -/
def orJoin (x : UInt64) : List Instr :=
  [.store .w8 (.imm 0) 0 (.imm x), .load .w8 1 (.imm 0) 0,
   .bin .eq 2 (.slot 1) (.imm 5), .jz (.slot 2) 6, .mov 3 (.imm 1), .jmp 8,
   .bin .eq 4 (.slot 1) (.imm 7), .mov 3 (.slot 4),
   .jz (.slot 3) 11, .mov 0 (.imm 1), .jmp 13,
   .bin .eq 5 (.slot 1) (.imm 9), .mov 0 (.slot 5),
   .store .w8 (.imm 0) 15 (.slot 0), .jmp 14]

-- The first operand's true arm sets the flag to 1, so it jumps past the second join's test, which
-- does not jump.
#guard ((rw (orJoin 5)).drop 3).take 2 == [.jcmp [⟨.eq, .slot 1, .imm 5⟩] 6, .jmp 9]
#guard [5, 7, 9, 1].all fun x => sameRun (orJoin x)
#guard runSlots (prog (rw (orJoin 5))) 100 == runSlots (prog (orJoin 5)) 100

/-- Seeded bug: the true arm threaded past the second join as if the test jumped. -/
def orBug : List Instr := (rw (orJoin 5)).set 4 (.jmp 11)

#guard !accepts (orJoin 5) orBug (facts (orJoin 5))
#guard runSlots (prog orBug) 100 != runSlots (prog (orJoin 5)) 100

/-- `if x < 50` whose false arm, reached by falling through, sets the flag, slot 3, to 0 and runs
into the join that tests it, and whose true arm sets it to 1 and jumps to the join. -/
def fallJoin (x : UInt64) : List Instr :=
  [.store .w8 (.imm 0) 0 (.imm x), .load .w8 1 (.imm 0) 0,
   .bin .ult 2 (.slot 1) (.imm 50), .jz (.slot 2) 8, .mov 3 (.imm 0),
   .jz (.slot 3) 10, .mov 0 (.imm 1), .jmp 11,
   .mov 3 (.imm 1), .jmp 5,
   .mov 0 (.imm 2), .store .w8 (.imm 0) 15 (.slot 0), .jmp 12]

-- The move of 0 to the flag becomes a jump to the join's false target, and the test that leads to
-- the true arm jumps past its move of 1 and the join's test, so nothing reaches that move.
#guard ((rw (fallJoin 5)).drop 3).take 2 == [.jcmp [⟨.ult, .slot 1, .imm 50⟩] 6, .jmp 10]
#guard (rw (fallJoin 5))[8]? == some (.mov 3 (.imm 1))
#guard sameRun (fallJoin 5) && sameRun (fallJoin 60)

/-- Seeded bug: the move of 0 to the flag turned into a jump to the true target. -/
def fallBug : List Instr := (rw (fallJoin 5)).set 4 (.jmp 6)

#guard !accepts (fallJoin 5) fallBug (facts (fallJoin 5))
#guard runSlots (prog fallBug) 100 != runSlots (prog (fallJoin 5)) 100

end Millipede.Tests.Branch
