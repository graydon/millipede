module

public import Millipede.Backend.Pipeline
public import Millipede.Target.X64.RegConv
meta import Millipede.Backend.Pipeline
meta import Millipede.Target.X64.RegConv

/-!
# Tests of the backend's passes over Lin

Hand-written Lin functions go through `Backend.runFn`, and each test runs the function before and
after under the semantics of Lin and compares the result words. The setting after allocation
destroys the caller-saved registers at every call and fills them with junk words that differ from
call to call, so a value left in such a register across a call would show up as a wrong result.

The suite catches seeded bugs: an allocation that keeps a value across a call in a caller-saved
register, one that puts two live slots in one register, a live annotation with a slot missing,
a branch pass that fuses with the wrong comparison, and copies that outlive a write of their
source are each refused by the checkers, and the first two and the last are shown to compute
wrong results when run, so a checker that accepted them would fail the result tests as well.
-/

@[expose] public section

namespace Millipede.Tests.Backend

open Millipede.Lin
open Millipede.Backend
open Millipede.X64 (Reg)

/-- A slot operand. -/
abbrev s (n : Nat) : Operand Nat := .loc n

/-- An immediate operand. -/
abbrev im (value : Nat) : Operand Nat := .imm value

/-- An empty memory. -/
def emptyMem : Memory := { bytes := fun _ => 0, regions := [] }

/-- The callees of the tests: `inc` adds one to its argument, and `pair` returns its two
arguments swapped. -/
def testCalls : CallEnv 64 := fun sym world args mem =>
  match sym, args with
  | "inc", [a] => some { results := [a + 1], mem, world }
  | "pair", [a, b] => some { results := [b, a], mem, world }
  | _, _ => none

/-- The setting of Lin over slots. -/
def srcSetting : Setting Nat 64 where
  oracle := fun _ _ => { result := 0, bytesOut := [] }
  syscalls := .linux
  calls := testCalls
  dataAddr := 4096
  clobbered := fun _ => false
  junk := fun _ _ => 0

/-- The setting of Lin over x86-64 locations: a call destroys the caller-saved registers and
leaves junk that changes with every call. -/
def dstSetting : Setting (Loc Reg) 64 where
  oracle := fun _ _ => { result := 0, bytesOut := [] }
  syscalls := .linux
  calls := testCalls
  dataAddr := 4096
  clobbered := X64.regConv.callClobbers
  junk := fun count _ => BitVec.ofNat 64 (0xdead0000 + count)

/-- The result words of a run that returned within the steps. -/
def resultsOf {L : Type} : Option (Config L 64) → Option (List Nat)
  | some (.returned out) => some (out.outcome.results.map (·.toNat))
  | _ => none

/-- The result words of a function over slots. -/
def runSrc (fn : Fn Nat) (args : List Nat) : Option (List Nat) :=
  resultsOf (fn.run srcSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000)

/-- The result words of a function over locations. -/
def runDst (fn : Fn (Loc Reg)) (args : List Nat) : Option (List Nat) :=
  resultsOf (fn.run dstSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000)

/-- Whether a check passed. -/
def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

/-- The function the backend gives, or a function with no code when it refuses. -/
def backend (fn : Fn Nat) : Fn (Loc Reg) :=
  match runFn X64.regConv 64 fn with
  | .ok fn' => fn'
  | .error _ => { name := "refused", params := [], results := 0, dataBytes := 0, stackSlots := 0,
                  code := [] }

/-- Whether the backend accepts a function and the result computes what the function computes
on every list of arguments given. -/
def agrees (fn : Fn Nat) (argss : List (List Nat)) : Bool :=
  isOk (runFn X64.regConv 64 fn) && argss.all fun args =>
    (runSrc fn args).isSome && runSrc fn args == runDst (backend fn) args

/-- A function with its header filled in. -/
def mkFn (name : String) (params : List Nat) (results : Nat) (code : List (Instr Nat)) : Fn Nat :=
  { name, params, results, dataBytes := 0, stackSlots := 0, code }

/-! ## Functions -/

/-- `add(a, b) = a + b`. -/
def addFn : Fn Nat := mkFn "add" [0, 1] 1 [.bin 2 .add (s 0) (s 1), .ret [s 2]]

/-- `umax(a, b)`, by a comparison and a conditional jump. -/
def umaxFn : Fn Nat := mkFn "umax" [0, 1] 1
  [.bin 2 .ult (s 0) (s 1), .jnz (s 2) 1, .ret [s 0], .label 1, .ret [s 1]]

/-- `sum(n) = 0 + 1 + … + (n - 1)`, by a loop. -/
def sumFn : Fn Nat := mkFn "sum" [0] 1
  [.mov 1 (im 0), .mov 2 (im 0), .label 0, .bin 3 .ule (s 0) (s 2), .jnz (s 3) 1,
   .bin 1 .add (s 1) (s 2), .bin 2 .add (s 2) (im 1), .tick 1, .jmp 0, .label 1, .ret [s 1]]

/-- `twice(a) = a + inc(a)`, which keeps `a` across a call. -/
def acrossFn : Fn Nat := mkFn "across" [0] 1
  [.call "inc" [s 0] [1], .bin 2 .add (s 0) (s 1), .ret [s 2]]

/-- `swap(a, b)`, two result words from a call with two results, with `a` kept across it. -/
def swapFn : Fn Nat := mkFn "swap" [0, 1] 2
  [.call "pair" [s 0, s 1] [2, 3], .bin 4 .sub (s 2) (s 0), .ret [s 4, s 3]]

/-- Sixteen values live at once, more than there are registers, summed at the end. -/
def pressureFn : Fn Nat := mkFn "pressure" [0] 1
  ((List.range 16).map (fun i => .bin (i + 1) .add (s 0) (im i)) ++
   (List.range 15).map (fun i => .bin (i + 2) .add (s (i + 2)) (s (i + 1))) ++
   [.ret [s 16]])

/-- A function that reads slot 2 before writing it. -/
def uninitFn : Fn Nat := mkFn "uninit" [0] 1 [.bin 1 .add (s 0) (s 2), .ret [s 1]]

/-! ## The backend computes what the source computes -/

#guard agrees addFn [[1, 2], [2 ^ 64 - 1, 5]]
#guard agrees umaxFn [[1, 2], [7, 3], [4, 4]]
#guard agrees sumFn [[0], [1], [10]]
#guard agrees acrossFn [[5], [0]]
#guard agrees swapFn [[3, 10], [10, 3]]
#guard agrees pressureFn [[1], [100]]

-- `umax` after the branch pass: the jump is a compare and jump, and the comparison that fed it
-- is dropped as dead by the allocation.
#guard (backend umaxFn).code.any (fun | .jcmp .ult _ _ 1 => true | _ => false)
#guard !(backend umaxFn).code.any (fun | .bin .. => true | _ => false)

-- A value live across a call sits in a register that calls keep.
#guard (backend acrossFn).params.all X64.regConv.keptByCalls

-- A function with more live values than registers spills to stack slots.
#guard (backend pressureFn).stackSlots > 0

-- A parameter that is not live across a call stays in the register it arrives in.
#guard (backend addFn).params == [.reg .rdi, .reg .rsi]

-- A slot read before it is written is refused.
#guard !isOk (runFn X64.regConv 64 uninitFn)

/-! ## Seeded bugs -/

/-- An allocation of `fn` with the slot locations `locs` in place of the allocator's, and the code
renamed to match. -/
def withLocs (fn : Fn Nat) (locs : List (Loc Reg)) : Allocation (Loc Reg) :=
  let alloc : Allocation (Loc Reg) := allocate X64.regConv fn
  let loc : Nat → Loc Reg := fun slot => locs.getD slot default
  { alloc with locs, code := fn.code.map fun instr => some (renameInstr loc instr) }

/-- The allocated function, or a function with no code when the checker refuses. -/
def checked (fn : Fn Nat) (alloc : Allocation (Loc Reg)) : Except String (Fn (Loc Reg)) :=
  checkAlloc X64.regConv.callClobbers fn alloc

-- The allocator's own locations pass.
#guard isOk (checked acrossFn (allocate X64.regConv acrossFn))

/-- Seeded bug: `a` kept across the call in `rdi`, which the call destroys. The checker refuses,
and run without the check the function returns junk. -/
def acrossInRdi : Allocation (Loc Reg) := withLocs acrossFn [.reg .rdi, .reg .rax, .reg .rax]
#guard !isOk (checked acrossFn acrossInRdi)
#guard runDst (acrossInRdi.apply acrossFn) [5] != runSrc acrossFn [5]

/-- Seeded bug: the two operands of `add` in one register. The checker refuses, and the run
gives a wrong sum. -/
def addShared : Allocation (Loc Reg) := withLocs addFn [.reg .rdi, .reg .rdi, .reg .rax]
#guard !isOk (checked addFn addShared)
#guard runDst (addShared.apply addFn) [1, 2] != runSrc addFn [1, 2]

/-- Seeded bug: the live annotation misses the loop counter of `sum`. -/
def sumBadLive : Allocation (Loc Reg) :=
  let alloc : Allocation (Loc Reg) := allocate X64.regConv sumFn
  { alloc with live := alloc.live.map (·.filter (· != 2)) }
#guard isOk (checked sumFn (allocate X64.regConv sumFn))
#guard !isOk (checked sumFn sumBadLive)

/-- Seeded bug: a branch pass that fuses `ult` into `ule`. -/
def umaxBadBranch : Fn Nat :=
  { umaxFn with code := umaxFn.code.map fun
      | .jnz (.loc 2) l => .jcmp .ule (s 0) (s 1) l
      | instr => instr }
#guard isOk (checkBranch umaxFn (branchFn umaxFn))
#guard !isOk (checkBranch umaxFn umaxBadBranch)

/-! ## Copy propagation -/

/-- `copy(a) = (a + 1) + a`, through copies of `a`, one of a copy, and a join that both of its
predecessors reach with the copies. -/
def copyFn : Fn Nat := mkFn "copy" [0] 1
  [.mov 1 (s 0), .mov 2 (s 1), .bin 3 .add (s 2) (im 1), .jnz (s 3) 0, .label 0,
   .bin 4 .add (s 3) (s 1), .ret [s 4]]

/-- `stale(a) = a`, through a copy whose source is written before the copy is read. -/
def staleFn : Fn Nat := mkFn "stale" [0] 1
  [.mov 1 (s 0), .bin 0 .add (s 0) (im 1), .ret [s 1]]

#guard agrees copyFn [[0], [5], [2 ^ 64 - 1]]
#guard agrees staleFn [[0], [5]]

-- Every read of a copy reads its source, across the join too.
#guard propagateCopies copyFn.code ==
  [.mov 1 (s 0), .mov 2 (s 0), .bin 3 .add (s 0) (im 1), .jnz (s 3) 0, .label 0,
   .bin 4 .add (s 3) (s 0), .ret [s 4]]

-- The copies are then dead, and the allocation drops them.
#guard !(backend copyFn).code.any (fun | .mov .. => true | _ => false)

-- A copy whose source is written is not propagated, nor one into a loop's head.
#guard propagateCopies staleFn.code == staleFn.code
#guard propagateCopies sumFn.code == sumFn.code

/-- Seeded bug: copies that say `stale`'s slot 1 still holds slot 0 after slot 0 is written. The
check refuses them, and the code rewritten by them returns the wrong word. -/
def staleBadCopies : List Copies := [[], [(1, 0)], [(1, 0)]]
#guard checkCopies staleFn.code (analyseCopies staleFn.code)
#guard !checkCopies staleFn.code staleBadCopies
#guard runSrc { staleFn with code := rewriteCopies staleBadCopies staleFn.code } [5] !=
  runSrc staleFn [5]

end Millipede.Tests.Backend
