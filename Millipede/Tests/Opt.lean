module

public import Millipede.Backend.Pipeline
public import Millipede.Target.X64.RegConv
meta import Millipede.Backend.Pipeline
meta import Millipede.Target.X64.RegConv
public import Millipede.Backend.Pipeline.IndexAddr
meta import Millipede.Backend.Pipeline.IndexAddr
public import Millipede.Target.A64.Frame
public import Millipede.Target.RV64.Frame
meta import Millipede.Target.A64.Frame
meta import Millipede.Target.RV64.Frame

@[expose] public section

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


/-!
# Tests of addressing by base, index and scale

Each test runs `Backend.fuseIndex` on hand-written Lin code and checks which loads and stores
become indexed. Slot 0 is the base, slot 1 the index, slot 2 the product and slot 3 the address.
An element of eight bytes is indexed with a scale of 3 and one of a byte with a scale of 0, and
an access is left as it is when a label comes between it and its address, when the address
overwrites its own base, or when the element size is not a power of two up to 8.

The suite catches a seeded bug: dropping the condition `base ≠ .loc t` from `addrParts` makes the
test of `ownBase` fail.
-/

namespace Millipede.Tests.LinIndex

open Millipede.Lin
open Millipede.Backend (fuseIndex)

/-- `a[i]` of eight-byte elements, loaded, then stored back. -/
def eight : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .load 4 .w8 (.loc 3) 0,
   .bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .store .w8 (.loc 3) 8 (.loc 4),
   .ret []]

#guard fuseIndex eight =
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2), .loadIdx 4 .w8 (.loc 0) (.loc 1) 3 0,
   .bin 2 .mul (.loc 1) (.imm 8), .bin 3 .add (.loc 0) (.loc 2),
   .storeIdx .w8 (.loc 0) (.loc 1) 3 8 (.loc 4), .ret []]

/-- `a[i]` of bytes, whose address is a single add. -/
def bytes : List (Instr Nat) := [.bin 3 .add (.loc 0) (.loc 1), .load 4 .w1 (.loc 3) 0, .ret []]

#guard fuseIndex bytes = [.bin 3 .add (.loc 0) (.loc 1), .loadIdx 4 .w1 (.loc 0) (.loc 1) 0 0, .ret []]

/-- A label between the address and the load: a jump may reach the load with another address. -/
def labelled : List (Instr Nat) :=
  [.bin 3 .add (.loc 0) (.loc 1), .label 7, .load 4 .w1 (.loc 3) 0, .ret []]

#guard fuseIndex labelled = labelled

/-- An address that overwrites its own base. -/
def ownBase : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 8), .bin 0 .add (.loc 0) (.loc 2), .load 4 .w8 (.loc 0) 0, .ret []]

#guard fuseIndex ownBase = ownBase

/-- Twelve-byte elements, whose size is no scale: the product stays, and the add is the index. -/
def twelve : List (Instr Nat) :=
  [.bin 2 .mul (.loc 1) (.imm 12), .bin 3 .add (.loc 0) (.loc 2), .load 4 .w4 (.loc 3) 0, .ret []]

#guard fuseIndex twelve =
  [.bin 2 .mul (.loc 1) (.imm 12), .bin 3 .add (.loc 0) (.loc 2), .loadIdx 4 .w4 (.loc 0) (.loc 2) 0 0,
   .ret []]

end Millipede.Tests.LinIndex


/-!
# Tests of the optimiser's passes

Hand-written Lin functions go through the optimiser and `Backend.runFn`, and each test checks
that a pass fires and that the result computes what the source computes, with the helpers of
`Millipede.Tests.Backend`.

The suite catches seeded bugs: the framework refuses code that drops a tick or grows without
leave and falls back to its input when a checker refuses, and a constant folder that subtracts
without wrapping computes a wrong result, which the comparison of runs shows.
-/


namespace Millipede.Tests.Opt

open Millipede.Lin
open Millipede.Backend
open Millipede.Tests.Backend

/-! ## The framework -/

-- Code that drops a tick, or grows without leave, is refused; a `tick 0` may replace anything.
#guard !isOk (Opt.checkShape false [.tick 1, .ret []] [.tick 0, .ret []])
#guard !isOk (Opt.checkShape false [.ret []] [.tick 0, .ret []])
#guard isOk (Opt.checkShape true [.ret []] [.tick 0, .ret []])
#guard isOk (Opt.checkShape false [.jnz (s 0) 1, .tick 2, .label 1, .ret []]
  [.tick 0, .tick 2, .label 1, .ret []])

/-- A validated pass whose checker refuses everything. -/
def refusing : Opt.Pass 64 where
  name := "refusing"
  run := fun _ => []
  trust := .validated (fun _ _ => .error "refused") fun _ _ h => nomatch h

-- A refused pass leaves the function as it was, and the report says why.
#guard (Opt.optimise [refusing] addFn).code.length == addFn.code.length
#guard Opt.report [refusing] addFn == ["refusing refused: refused"]

/-! ## Constant folding -/

/-- The folded code of a function after the branch pass. -/
def folded (fn : Fn Nat) : List (Instr Nat) := ConstFold.foldCode 64 (branchFn fn).code

/-- `last(a)` reads byte `len - 1` of a buffer of the constant length 32 after checking the index,
as `k[keyLen - 1]` does: the index and the check fold, and the check's jump is gone. -/
def lastFn : Fn Nat := mkFn "last" [0] 1
  [.mov 1 (im 32), .bin 2 .sub (s 1) (im 1), .bin 3 .ult (s 2) (s 1), .jnz (s 3) 1, .tick 5,
   .ret [im 0], .label 1, .bin 4 .add (s 0) (s 2), .ret [s 4]]

#guard folded lastFn == [.mov 1 (im 32), .mov 2 (im 31), .mov 3 (im 1), .jmp 1, .tick 5,
  .ret [im 0], .label 1, .bin 4 .add (s 0) (im 31), .ret [s 4]]
#guard agrees lastFn [[0], [10]]

/-- Subtraction wraps, and a signed division reads its operands as negative. -/
def wrapFn : Fn Nat := mkFn "wrap" [] 2
  [.mov 1 (im 0), .bin 2 .sub (s 1) (im 7), .bin 3 .sdiv (s 2) (im 2), .ret [s 2, s 3]]

#guard folded wrapFn == [.mov 1 (im 0), .mov 2 (im (2 ^ 64 - 7)), .mov 3 (im (2 ^ 64 - 3)),
  .ret [s 2, s 3]]
#guard agrees wrapFn [[]]

/-- A jump on a known false comparison becomes `tick 0`, and the ticks of both paths stay. -/
def neverFn : Fn Nat := mkFn "never" [0] 1
  [.mov 1 (im 3), .jcmp .ugt (s 1) (im 4) 1, .tick 1, .ret [s 0], .label 1, .tick 2, .ret [im 0]]

#guard folded neverFn == [.mov 1 (im 3), .tick 0, .tick 1, .ret [s 0], .label 1, .tick 2,
  .ret [im 0]]
#guard agrees neverFn [[7]]

/-- Both arms of a branch set slot 1 to 4, so after they join it is known to be 4, while slot 2,
set to different constants, is not known. -/
def joinFn : Fn Nat := mkFn "join" [0] 1
  [.jnz (s 0) 1, .mov 1 (im 4), .mov 2 (im 5), .jmp 2, .label 1, .mov 1 (im 4), .mov 2 (im 6),
   .label 2, .bin 3 .add (s 1) (s 2), .ret [s 3]]

#guard folded joinFn == joinFn.code.set 8 (.bin 3 .add (im 4) (s 2))
#guard agrees joinFn [[0], [1]]

-- Facts at a label a later jump reaches, the head of a loop, are none, and facts end at a call.
#guard folded sumFn == (branchFn sumFn).code
#guard folded acrossFn == acrossFn.code
#guard agrees sumFn [[0], [1], [10]]

-- Seeded bug: facts at a label that a jump to it does not have are refused by the check.
#guard ConstFold.hintsOk 64 (ConstFold.guess 64 joinFn.code) joinFn.code
#guard !ConstFold.hintsOk 64 (fun l => if l = 2 then [(2, 5)] else []) joinFn.code

/-- `0 - 1`, which wraps to the largest word. -/
def minusOneFn : Fn Nat := mkFn "minusOne" [] 1 [.bin 1 .sub (im 0) (im 1), .ret [s 1]]

/-- Seeded bug: a folder that subtracts numbers without wrapping, so `0 - 1` is `0`. -/
def unwrapped (code : List (Instr Nat)) : List (Instr Nat) :=
  code.map fun
    | .bin dst .sub (.imm 0) (.imm _) => .mov dst (im 0)
    | instr => instr

#guard runSrc { minusOneFn with code := folded minusOneFn } [] == runSrc minusOneFn []
#guard runSrc { minusOneFn with code := unwrapped minusOneFn.code } [] != runSrc minusOneFn []

/-! ## Target-gated indexed addressing -/

/-- A function that computes `base + index * 8` and loads through it. -/
def idxLoadFn : Fn Nat := mkFn "idxLoad" [0, 1] 1
  [.bin 2 .mul (s 1) (im 8), .bin 3 .add (s 0) (s 2), .load 4 .w8 (s 3) 0, .ret [s 4]]

-- `Backend.passes` runs `fuseIndexPass` on x86-64 and AArch64, drops the dead address
-- computation in allocation, and skips `fuseIndexPass` on RISC-V, which runs strength reduction.
#guard ((Opt.optimise (passes X64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard ((Opt.optimise (passes A64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard !((Opt.optimise (passes RV64.regConv 64) idxLoadFn).code.any fun
  | .loadIdx .. => true | _ => false)
#guard (backend idxLoadFn).code.any fun | .loadIdx .. => true | _ => false
#guard !(backend idxLoadFn).code.any fun | .bin .. => true | _ => false
#guard (optReport X64.regConv 64 idxLoadFn).length == 11
#guard (optReport A64.regConv 64 idxLoadFn).length == 10
#guard (optReport RV64.regConv 64 idxLoadFn).length == 10

/-- A function that computes `base + index * 8` and stores through it. -/
def idxStoreFn : Fn Nat := mkFn "idxStore" [0, 1, 2] 0
  [.bin 3 .mul (s 1) (im 8), .bin 4 .add (s 0) (s 3), .store .w8 (s 4) 0 (s 2), .ret []]

#guard ((Opt.optimise (passes X64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard ((Opt.optimise (passes A64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard !((Opt.optimise (passes RV64.regConv 64) idxStoreFn).code.any fun
  | .storeIdx .. => true | _ => false)
#guard (backend idxStoreFn).code.any fun | .storeIdx .. => true | _ => false
#guard !(backend idxStoreFn).code.any fun | .bin .. => true | _ => false

/-- Constant folding forgets a slot overwritten by `loadIdx` and substitutes small constants in
its operands. -/
def foldIdxFn : Fn Nat := mkFn "foldIdx" [0, 1] 1
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (s 4) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

#guard folded foldIdxFn ==
  [.mov 2 (im 3), .mov 4 (im 5), .loadIdx 2 .w8 (s 0) (im 5) 3 0, .bin 3 .add (s 2) (im 1),
   .ret [s 3]]

/-! ## Strength reduction -/

/-- `addrs(base, n)` sums the addresses `base + i * 8` for `i` below `n`, computed in the loop
as an index into an array of words is. -/
def addrsFn : Fn Nat := mkFn "addrs" [0, 1] 1
  [.mov 2 (im 0), .mov 3 (im 0), .label 1, .jcmp .uge (s 3) (s 1) 0, .tick 1,
   .bin 4 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 4), .bin 2 .add (s 2) (s 5),
   .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

/-- The address is computed before the loop and stepped by 8 before each step of the index, and
the multiply and add in the loop are gone. -/
def addrsReduced : List (Instr Nat) :=
  [.mov 2 (im 0), .mov 3 (im 0), .bin 5 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 5), .label 1,
   .jcmp .uge (s 3) (s 1) 0, .tick 1, .tick 0, .tick 0, .bin 2 .add (s 2) (s 5),
   .bin 5 .add (s 5) (im 8), .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

#guard Strength.reduceCode addrsFn.code == addrsReduced
#guard isOk (Strength.check addrsFn addrsReduced)
#guard [[1000, 0], [1000, 5], [2 ^ 64 - 8, 3]].all fun args =>
  (runSrc addrsFn args).isSome && runSrc { addrsFn with code := addrsReduced } args == runSrc addrsFn args
-- Not on x86-64 and AArch64, whose selection reads indexed loads and stores, and on RISC-V, which does not.
#guard (Opt.optimise (passes X64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))
#guard (Opt.optimise (passes A64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))
#guard !(Opt.optimise (passes RV64.regConv 64) addrsFn).code.contains (.bin 4 .mul (s 3) (im 8))

-- Seeded bugs: a step by the wrong amount, and a loop without the address computed before it,
-- are refused by the checker, and each computes a wrong sum.
def addrsWrongStep : List (Instr Nat) := addrsReduced.set 10 (.bin 5 .add (s 5) (im 4))
def addrsNoInit : List (Instr Nat) := (addrsReduced.eraseIdx 2).eraseIdx 2
#guard !isOk (Strength.check addrsFn addrsWrongStep)
#guard !isOk (Strength.check addrsFn addrsNoInit)
#guard runSrc { addrsFn with code := addrsWrongStep } [1000, 5] != runSrc addrsFn [1000, 5]

/-- `addrsIdx` combines strength reduction with `loadIdx` and `storeIdx` in the same loop. -/
def addrsIdxFn : Fn Nat := mkFn "addrsIdx" [0, 1] 1
  [.mov 2 (im 0), .mov 3 (im 0), .label 1, .jcmp .uge (s 3) (s 1) 0, .tick 1,
   .bin 4 .mul (s 3) (im 8), .bin 5 .add (s 0) (s 4), .loadIdx 6 .w8 (s 0) (s 3) 3 0,
   .storeIdx .w8 (s 0) (s 3) 3 0 (s 6), .bin 2 .add (s 2) (s 5), .bin 2 .add (s 2) (s 6),
   .bin 3 .add (s 3) (im 1), .jmp 1, .label 0, .ret [s 2]]

#guard isOk (Strength.check addrsIdxFn (Strength.reduceCode addrsIdxFn.code))
#guard Strength.reduceCode addrsIdxFn.code != addrsIdxFn.code

/-! ## Loop-invariant code motion -/

/-- A loop computing an invariant chain (`k * 8 + 3`) and a `frameAddr` inside a loop: all three
pure invariant instructions hoist before the header label while preserving ticks, length, and runs. -/
def licmLoopFn : Fn Nat := mkFn "licmLoop" [0, 1] 1
  [.mov 2 (im 0),
   .label 1,
   .jcmp .ule (s 0) (im 0) 2,
   .bin 3 .mul (s 1) (im 8),
   .bin 4 .add (s 3) (im 3),
   .frameAddr 5 16,
   .bin 6 .add (s 4) (s 5),
   .bin 2 .add (s 2) (s 6),
   .bin 0 .sub (s 0) (im 1),
   .tick 1,
   .jmp 1,
   .label 2,
   .ret [s 2]]

#guard (Licm.licmCode licmLoopFn.code).length == licmLoopFn.code.length
#guard Opt.ticksOf (Licm.licmCode licmLoopFn.code) == Opt.ticksOf licmLoopFn.code
#guard match (Licm.licmCode licmLoopFn.code).take 5 with
  | [.mov 2 (.imm 0), .bin 3 .mul .., .bin 4 .add .., .frameAddr 5 16, .bin 6 .add ..] => true
  | _ => false
#guard (Licm.licmCode licmLoopFn.code)[5]? == some (.label 1)
#guard agrees licmLoopFn [[0, 7], [1, 7], [4, 7]]

/-- Nested loops: `k + 5` is invariant in both loops and hoists out of the outer loop; `x * 2` is
invariant in the inner loop only and lands between the outer header and the inner header. -/
def licmNestedFn : Fn Nat := mkFn "licmNested" [0, 1, 2, 3] 1
  [.mov 4 (im 0),
   .label 1,
   .jcmp .ule (s 0) (im 0) 4,
   .mov 5 (s 1),
   .label 2,
   .jcmp .ule (s 5) (im 0) 3,
   .bin 6 .add (s 2) (im 5),
   .bin 7 .mul (s 3) (im 2),
   .bin 8 .add (s 6) (s 7),
   .bin 4 .add (s 4) (s 8),
   .bin 5 .sub (s 5) (im 1),
   .tick 1,
   .jmp 2,
   .label 3,
   .bin 3 .add (s 3) (im 1),
   .bin 0 .sub (s 0) (im 1),
   .tick 1,
   .jmp 1,
   .label 4,
   .ret [s 4]]

#guard (Licm.licmCode licmNestedFn.code)[1]? == some (.bin 6 .add (Operand.loc 2) (Operand.imm 5))
#guard (Licm.licmCode licmNestedFn.code)[2]? == some (.label 1)
#guard (Licm.licmCode licmNestedFn.code)[5]? == some (.bin 7 .mul (Operand.loc 3) (Operand.imm 2))
#guard agrees licmNestedFn [[0, 2, 5, 3], [2, 3, 5, 3]]

/-- A loop containing a `call` is left unchanged, because `call` may clobber slots. -/
def licmCallFn : Fn Nat := mkFn "licmCall" [0, 1] 1
  [.mov 2 (im 0),
   .label 1,
   .jcmp .ule (s 0) (im 0) 2,
   .bin 3 .mul (s 1) (im 4),
   .call "helper" [s 3] [4],
   .bin 2 .add (s 2) (s 4),
   .bin 0 .sub (s 0) (im 1),
   .tick 1,
   .jmp 1,
   .label 2,
   .ret [s 2]]

#guard Licm.licmCode licmCallFn.code == licmCallFn.code

/-- A loop assigning `x` (`s 2`) whose value is live on the 0-trip exit must not hoist `x`. -/
def licmExitLiveFn : Fn Nat := mkFn "licmExitLive" [0, 1, 2] 1
  [.label 1,
   .jcmp .ule (s 0) (im 0) 2,
   .bin 2 .add (s 1) (im 5),
   .bin 0 .sub (s 0) (im 1),
   .tick 1,
   .jmp 1,
   .label 2,
   .ret [s 2]]

#guard Licm.licmCode licmExitLiveFn.code == licmExitLiveFn.code
#guard agrees licmExitLiveFn [[0, 10, 42], [3, 10, 42]]

/-- Seeded bug 1: hoisting a slot live on loop exit is refused by `checkStep`, falls back in
`applyStep`, and corrupts the 0-trip return value when applied without checking. -/
def badExitPlan : LicmCheck.LoopPlan :=
  { headerPc := 0, backPc := 5
    mask := [true, true, false, true, true, true]
    live := liveness licmExitLiveFn.code }

/-- Unchecked hoisted code built from `badExitPlan`. -/
def badExitUnchecked : List (Instr Nat) :=
  LicmCheck.preOf licmExitLiveFn.code badExitPlan ++
    LicmCheck.hoistedOf licmExitLiveFn.code badExitPlan ++
    LicmCheck.loop'Of licmExitLiveFn.code badExitPlan ++
    LicmCheck.postOf licmExitLiveFn.code badExitPlan

#guard !isOk (LicmCheck.checkStep licmExitLiveFn.code badExitPlan)
#guard Licm.applyStep licmExitLiveFn.code badExitPlan == licmExitLiveFn.code
#guard runSrc { licmExitLiveFn with code := badExitUnchecked } [0, 10, 42] !=
  runSrc licmExitLiveFn [0, 10, 42]

/-- Loop where slot 4 reads variant slot 3 (`s 3 = s 3 + 1`): hoisting `s 4` is unsound. -/
def licmVariantFn : Fn Nat := mkFn "licmVariant" [0, 1] 1
  [.mov 2 (im 0),
   .mov 3 (im 1),
   .label 1,
   .jcmp .ule (s 0) (im 0) 2,
   .bin 4 .mul (s 3) (im 2),
   .bin 2 .add (s 2) (s 4),
   .bin 3 .add (s 3) (im 1),
   .bin 0 .sub (s 0) (im 1),
   .tick 1,
   .jmp 1,
   .label 2,
   .ret [s 2]]

/-- A bad plan that hoists `bin 4` reading the variant slot 3. -/
def badVarPlan : LicmCheck.LoopPlan :=
  { headerPc := 2, backPc := 9
    mask := [true, true, false, true, true, true, true, true]
    live := liveness licmVariantFn.code }

/-- Unchecked hoisted code built from `badVarPlan`. -/
def badVarUnchecked : List (Instr Nat) :=
  LicmCheck.preOf licmVariantFn.code badVarPlan ++
    LicmCheck.hoistedOf licmVariantFn.code badVarPlan ++
    LicmCheck.loop'Of licmVariantFn.code badVarPlan ++
    LicmCheck.postOf licmVariantFn.code badVarPlan

-- Seeded bug 2: hoisting an instruction using a loop-variant slot is refused by `checkStep`, and
-- applying it unchecked gives the wrong result on multi-iteration calls.
#guard !isOk (LicmCheck.checkStep licmVariantFn.code badVarPlan)
#guard runSrc { licmVariantFn with code := badVarUnchecked } [3, 0] !=
  runSrc licmVariantFn [3, 0]

/-- A bad plan that proposes hoisting from a loop containing `call`. -/
def badCallPlan : LicmCheck.LoopPlan :=
  { headerPc := 1, backPc := 8
    mask := [true, true, false, true, true, true, true, true]
    live := liveness licmCallFn.code }

#guard !isOk (LicmCheck.checkStep licmCallFn.code badCallPlan)

/-! ## Loop unrolling -/

/-- Return the result words and charged tick cost of running a Lin function on slots. -/
def runSrcCost (fn : Fn Nat) (args : List Nat) : Option (List Nat × Nat) :=
  match fn.run srcSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000 with
  | some (.returned out) => some (out.outcome.results.map BitVec.toNat, out.cost)
  | _ => none

/-- Return the result words and charged tick cost of running a compiled Lin function. -/
def runDstCost (fn : Fn (Loc X64.Reg)) (args : List Nat) : Option (List Nat × Nat) :=
  match fn.run dstSetting (args.map (BitVec.ofNat 64)) emptyMem [] 10000 with
  | some (.returned out) => some (out.outcome.results.map BitVec.toNat, out.cost)
  | _ => none

/-- Build a constant-bound `for` loop in the shape lowered by `Linearize` and `Branch`, with optional
early exit to `lExit` or continue to `lCont` inside `body`. -/
def mkForLoop (bound? : Option Nat) (counter test lo hi lHead lThen lExit : Nat)
    (lAfter? : Option Nat := some (lThen + 1)) (body : List (Instr Nat)) : List (Instr Nat) :=
  (match bound? with | some b => [.mov b (im hi)] | none => []) ++
  [.mov counter (im lo), .label lHead, .bin test .ult (s counter) (match bound? with | some b => s b | none => im hi),
   .jcmp .ult (s counter) (match bound? with | some b => s b | none => im hi) lThen, .jmp lExit] ++
  (match lAfter? with | some la => [.jmp la, .label lThen, .label la] | none => [.label lThen]) ++
  body ++ [.bin counter .add (s counter) (im 1), .jmp lHead]

/-- A 4-iteration `for` loop summing `acc += i + x` with a dynamic `continue` and a `tick 3`
inside the loop. -/
def unrollSumFn : Fn Nat := mkFn "unrollSum" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 4 0 1 2 (some 3)
    [.tick 3, .jcmp .eq (s 2) (im 1) 4, .bin 1 .add (s 1) (s 2), .bin 1 .add (s 1) (s 0), .label 4] ++
  [.label 2, .ret [s 1]]

-- `Unroll` fires on `unrollSumFn`, passes validation, preserves results and exact tick cost (4 * 3 = 12),
-- and lets later passes eliminate the loop control flow.
#guard Unroll.unrollCode 64 unrollSumFn.code != unrollSumFn.code
#guard Opt.ticksOf (Unroll.unrollCode 64 unrollSumFn.code) == [3, 3, 3, 3]
#guard isOk (Unroll.checkUnroll 64 unrollSumFn (Unroll.unrollCode 64 unrollSumFn.code))
#guard isOk ((Unroll.pass 64).result unrollSumFn)
#guard runSrcCost unrollSumFn [5] == some ([20], 12)
#guard runSrcCost ((Unroll.pass 64).apply unrollSumFn) [5] == runSrcCost unrollSumFn [5]
#guard agrees unrollSumFn [[0], [5], [100]]
#guard runDstCost (backend unrollSumFn) [5] == runSrcCost unrollSumFn [5]
#guard !(Opt.optimise (passes X64.regConv 64) unrollSumFn).code.any fun
  | .jcmp .ult .. => true | _ => false

/-- A `wordLoop`-shaped loop (`bound = none`) with nonzero start `lo = 2` and `hi = 5`. -/
def wordRangeFn : Fn Nat := mkFn "wordRange" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop none 2 3 2 5 10 11 12 none
    [.tick 5, .bin 1 .add (s 1) (s 2)] ++
  [.label 12, .ret [s 1]]

#guard isOk (Unroll.checkUnroll 64 wordRangeFn (Unroll.unrollCode 64 wordRangeFn.code))
#guard runSrcCost wordRangeFn [10] == some ([19], 15)
#guard runSrcCost ((Unroll.pass 64).apply wordRangeFn) [10] == some ([19], 15)
#guard agrees wordRangeFn [[0], [10]]
#guard runDstCost (backend wordRangeFn) [10] == some ([19], 15)
#guard !(Opt.optimise (passes X64.regConv 64) wordRangeFn).code.any fun
  | .jmp _ | .jcmp .. => true | _ => false

/-- A 0-trip constant loop unrolls to zero iterations and keeps zero tick cost. -/
def zeroTripFn : Fn Nat := mkFn "zeroTrip" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop (some 10) 2 3 4 2 0 1 2 (some 3) [.tick 7, .bin 1 .add (s 1) (im 99)] ++
  [.label 2, .ret [s 1]]

#guard (Unroll.unrollCode 64 zeroTripFn.code).length < zeroTripFn.code.length
#guard isOk (Unroll.checkUnroll 64 zeroTripFn (Unroll.unrollCode 64 zeroTripFn.code))
#guard runSrcCost ((Unroll.pass 64).apply zeroTripFn) [42] == some ([42], 0)
#guard runDstCost (backend zeroTripFn) [42] == some ([42], 0)

/-- Loops over the trip-count cap (`17 > 16`) or body non-tick cap (`65 > 64`) are left unchanged. -/
def tooManyItersFn : Fn Nat := mkFn "tooManyIters" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 17 0 1 2 none [.bin 1 .add (s 1) (s 2)] ++
  [.label 2, .ret [s 1]]

def hugeBodyFn : Fn Nat := mkFn "hugeBody" [0] 1 <|
  [.mov 1 (im 0)] ++
  mkForLoop (some 10) 2 3 0 2 0 1 2 none (List.replicate 65 (.bin 1 .add (s 1) (im 1))) ++
  [.label 2, .ret [s 1]]

#guard Unroll.unrollCode 64 tooManyItersFn.code == tooManyItersFn.code
#guard Unroll.unrollCode 64 hugeBodyFn.code == hugeBodyFn.code

/-- `maxGrowth` rejects a pass that exceeds `1024` added instructions, while `Unroll.unrollCode`
keeps cumulative expansion across loops within `maxTotalGrowth`. -/
def unrollOverCapPass : Opt.Pass 64 :=
  { Unroll.pass 64 with maxGrowth := some 4 }

def threeLoopsFn : Fn Nat :=
  let body := List.replicate 30 (.bin 1 .add (s 1) (im 1))
  mkFn "threeLoops" [0] 1 <|
    [.mov 1 (s 0)] ++
    mkForLoop (some 10) 2 3 0 16 0 1 2 none body ++ [.label 2] ++
    mkForLoop (some 11) 4 5 0 16 10 11 12 none body ++ [.label 12] ++
    mkForLoop (some 12) 6 7 0 16 20 21 22 none body ++ [.label 22, .ret [s 1]]

#guard (Unroll.unrollCode 64 threeLoopsFn.code).length ≤ threeLoopsFn.code.length + Unroll.maxTotalGrowth
#guard isOk (Unroll.checkUnroll 64 threeLoopsFn (Unroll.unrollCode 64 threeLoopsFn.code))
#guard !isOk (unrollOverCapPass.result unrollSumFn)
#guard !isOk (Opt.checkPassShape true false (some Unroll.maxTotalGrowth)
  unrollSumFn.code (unrollSumFn.code ++ List.replicate (Unroll.maxTotalGrowth + 1) (.tick 0)))

-- Seeded bugs: skipping the last iteration, passing a wrong counter immediate, clashing labels,
-- or writing the loop counter inside the body are all refused by `checkUnroll`.
def unrollBugShort : List (Instr Nat) :=
  let good := Unroll.unrollCode 64 unrollSumFn.code
  good.dropLast.dropLast ++ [.ret [s 1]]

def unrollBugBadIter : List (Instr Nat) :=
  (Unroll.unrollCode 64 unrollSumFn.code).map fun
    | .mov 2 (.imm 3) => .mov 2 (im 9)
    | i => i

def unrollMutateCounterFn : Fn Nat := mkFn "mutateCtr" [0] 1 <|
  [.mov 1 (s 0)] ++
  mkForLoop (some 10) 2 3 0 3 0 1 2 none [.mov 2 (im 2)] ++
  [.label 2, .ret [s 1]]

#guard !isOk (Unroll.checkUnroll 64 unrollSumFn unrollBugShort)
#guard !isOk (Unroll.checkUnroll 64 unrollSumFn unrollBugBadIter)
#guard runSrcCost { unrollSumFn with code := unrollBugBadIter } [5] != runSrcCost unrollSumFn [5]
#guard Unroll.unrollCode 64 unrollMutateCounterFn.code == unrollMutateCounterFn.code
#guard !isOk (Unroll.checkUnroll 64 unrollMutateCounterFn
  (unrollMutateCounterFn.code.drop 1))

/-! ## Local 32-bit rotate fusion -/

/-- A function computing `(x32 <<< 16) ||| (x32 >>> 16) & 0xffffffff` on a 32-bit-masked input. -/
def rotFuseFn : Fn Nat := mkFn "rotFuse" [0] 1
  [.bin 1 .band (s 0) (im (2 ^ 32 - 1)),
   .bin 2 .shl (s 1) (im 16),
   .bin 3 .shr (s 1) (im 16),
   .bin 4 .bor (s 2) (s 3),
   .bin 5 .band (s 4) (im (2 ^ 32 - 1)),
   .ret [s 5]]

/-- A function computing `(x32 >>> 20) ||| (x32 <<< 12) & 0xffffffff` with swapped `bor` operands. -/
def rotSwappedFn : Fn Nat := mkFn "rotSwapped" [0] 1
  [.bin 1 .band (s 0) (im (2 ^ 32 - 1)),
   .bin 2 .shr (s 1) (im 20),
   .bin 3 .shl (s 1) (im 12),
   .bin 4 .bor (s 2) (s 3),
   .bin 5 .band (s 4) (im (2 ^ 32 - 1)),
   .ret [s 5]]

/-- Without proving the shifted value fits in 32 bits, `Rotate` must not rewrite to `rol32`. -/
def rotUnsafeFn : Fn Nat := mkFn "rotUnsafe" [0] 1
  [.bin 2 .shl (s 0) (im 16),
   .bin 3 .shr (s 0) (im 16),
   .bin 4 .bor (s 2) (s 3),
   .bin 5 .band (s 4) (im (2 ^ 32 - 1)),
   .ret [s 5]]

#guard ((Opt.optimise (passes X64.regConv 64) rotFuseFn).code.any fun
  | .bin _ .rol32 _ (.imm 16) => true | _ => false)
#guard ((Opt.optimise (passes X64.regConv 64) rotSwappedFn).code.any fun
  | .bin _ .rol32 _ (.imm 12) => true | _ => false)
#guard ((backend rotFuseFn).code.any fun | .bin _ .rol32 _ (.imm 16) => true | _ => false)
#guard !((backend rotFuseFn).code.any fun | .bin _ .shl .. | .bin _ .shr .. | .bin _ .bor .. => true | _ => false)
#guard runSrc { rotFuseFn with code := Rotate.rewriteCode 64 rotFuseFn.code } [0xdeadbeefcafebabe] ==
  runSrc rotFuseFn [0xdeadbeefcafebabe]
#guard runSrc { rotSwappedFn with code := Rotate.rewriteCode 64 rotSwappedFn.code } [0x123456789abcdef0] ==
  runSrc rotSwappedFn [0x123456789abcdef0]
#guard Rotate.rewriteCode 64 rotUnsafeFn.code == rotUnsafeFn.code

/-! ## Local peephole and redundant-move optimization -/

/-- Algebraic identities and redundant moves are simplified to `mov` or `tick 0`. -/
def peepholeIdentFn : Fn Nat := mkFn "peepholeIdent" [0, 1] 1
  [.mov 0 (s 0),
   .mov 2 (im 7),
   .mov 2 (im 7),
   .mov 3 (s 0),
   .mov 0 (s 3),
   .bin 4 .add (s 0) (im 0),
   .bin 5 .mul (s 4) (im 1),
   .bin 6 .band (s 5) (im (2 ^ 64 - 1)),
   .bin 7 .bxor (s 6) (s 6),
   .bin 8 .sub (s 6) (s 6),
   .bin 9 .eq (s 6) (s 6),
   .bin 10 .ult (s 6) (s 6),
   .bin 11 .add (s 6) (s 7),
   .bin 12 .add (s 11) (s 8),
   .bin 13 .add (s 12) (s 9),
   .bin 14 .add (s 13) (s 10),
   .bin 15 .add (s 14) (s 2),
   .ret [s 15]]

/-- Writes and labels reset local equality tracking so non-redundant moves stay. -/
def peepholeKillFn : Fn Nat := mkFn "peepholeKill" [0] 1
  [.mov 1 (s 0),
   .bin 1 .add (s 1) (im 1),
   .mov 1 (s 0),
   .label 0,
   .mov 1 (s 0),
   .ret [s 1]]

#guard (Peephole.forwardCode 64 peepholeIdentFn.code).take 11 ==
  [.tick 0, .mov 2 (im 7), .tick 0, .mov 3 (s 0), .tick 0,
   .mov 4 (s 0), .mov 5 (s 4), .mov 6 (s 5),
   .mov 7 (im 0), .mov 8 (im 0), .mov 9 (im 1)]
#guard (Peephole.rewriteCode 64 peepholeIdentFn.code).take 5 ==
  [.tick 0, .mov 2 (im 7), .tick 0, .mov 3 (im 0), .tick 0]
#guard runSrc { peepholeIdentFn with code := Peephole.rewriteCode 64 peepholeIdentFn.code }
  [42, 9] == runSrc peepholeIdentFn [42, 9]
#guard agrees peepholeIdentFn [[0, 0], [42, 9], [2 ^ 64 - 1, 1]]
#guard Peephole.forwardCode 64 peepholeKillFn.code == peepholeKillFn.code
#guard Peephole.rewriteCode 64 peepholeKillFn.code ==
  [.mov 1 (im 0), .mov 1 (im 0), .mov 1 (im 0), .label 0, .mov 1 (s 0), .ret [s 1]]
#guard agrees peepholeKillFn [[0], [5]]

/-! ## Branch fusion across ticks, dead-def elimination, base rebasing, and dead stores -/

/-- Comparison followed by `tick` and `jnz` fuses into `jcmp` and drops the dead comparison. -/
def peepholeCmpFuseFn : Fn Nat := mkFn "peepholeCmpFuse" [0, 1] 1
  [.bin 2 .ule (s 0) (s 1),
   .tick 1,
   .jnz (s 2) 1,
   .ret [im 0],
   .label 1,
   .ret [im 1]]

/-- Clobbering an operand between comparison and `jnz` prevents fusing into `jcmp`. -/
def peepholeCmpClobberFn : Fn Nat := mkFn "peepholeCmpClobber" [0, 1] 1
  [.bin 2 .ule (s 0) (s 1),
   .bin 0 .add (s 0) (im 1),
   .jnz (s 2) 1,
   .ret [s 0],
   .label 1,
   .ret [s 1]]

#guard Peephole.rewriteCode 64 peepholeCmpFuseFn.code ==
  [.mov 2 (im 0), .tick 1, .jcmp .ule (s 0) (s 1) 1, .ret [im 0], .label 1, .ret [im 1]]
#guard agrees peepholeCmpFuseFn [[2, 5], [5, 5], [8, 5]]
#guard (Peephole.rewriteCode 64 peepholeCmpClobberFn.code).any fun
  | .jnz (.loc 2) 1 => true | _ => false
#guard agrees peepholeCmpClobberFn [[2, 5], [5, 5], [8, 5]]

/-- A chain of dead pure definitions (pointer bumps, `mov`, `frameAddr`) collapses to droppable
`mov dst 0` placeholders that `RegAlloc` removes completely. -/
def peepholeDeadChainFn : Fn Nat := mkFn "peepholeDeadChain" [0] 1
  [.mov 2 (s 0),
   .bin 3 .add (s 2) (im 8),
   .bin 4 .add (s 3) (im 8),
   .frameAddr 5 0,
   .ret [s 0]]

#guard Peephole.dropDeadDefs peepholeDeadChainFn.code ==
  [.mov 2 (im 0), .mov 3 (im 0), .mov 4 (im 0), .mov 5 (im 0), .ret [s 0]]
#guard (backend peepholeDeadChainFn).code == [.ret [.loc (.reg .rdi)]]

-- Seeded bugs: `checkDeadDefs` refuses dropping a live definition or dropping a side-effecting store.
def deadDefsLiveFn : Fn Nat := mkFn "deadDefsLive" [0] 1
  [.bin 1 .add (s 0) (im 7), .ret [s 1]]

def deadDefsBugLive : List (Instr Nat) :=
  [.mov 1 (im 0), .ret [s 1]]

def deadDefsStoreCode : List (Instr Nat) :=
  [.frameAddr 1 0, .store .w8 (s 1) 0 (s 0), .ret [s 0]]

def deadDefsBugStore : List (Instr Nat) :=
  [.frameAddr 1 0, .mov 1 (im 0), .ret [s 0]]

#guard !Peephole.checkDeadDefs deadDefsLiveFn.code deadDefsBugLive (liveness deadDefsBugLive)
#guard runSrc { deadDefsLiveFn with code := deadDefsBugLive } [5] != runSrc deadDefsLiveFn [5]
#guard !Peephole.checkDeadDefs deadDefsStoreCode deadDefsBugStore (liveness deadDefsBugStore)

/-- Non-frame pointer bump chains rebase onto the base slot; overwriting the base stops rebasing. -/
def frameMemRebaseCode : List (Instr Nat) :=
  [.mov 1 (s 0),
   .bin 2 .add (s 1) (im 8),
   .bin 3 .add (s 2) (im 8),
   .load 4 .w8 (s 3) 0,
   .store .w8 (s 3) 8 (s 4),
   .ret [s 4]]

def frameMemRebaseClobberCode : List (Instr Nat) :=
  [.bin 2 .add (s 0) (im 8),
   .mov 0 (im 0),
   .load 4 .w8 (s 2) 0,
   .ret [s 4]]

#guard (FrameMem.rewriteCode 64 frameMemRebaseCode).any fun
  | .load 4 .w8 (.loc 0) 16 => true | _ => false
#guard (FrameMem.rewriteCode 64 frameMemRebaseCode).any fun
  | .store .w8 (.loc 0) 24 (.loc 4) => true | _ => false
#guard (Peephole.rewriteCode 64 (FrameMem.rewriteCode 64 frameMemRebaseCode)).take 3 ==
  [.mov 1 (im 0), .mov 2 (im 0), .mov 3 (im 0)]
#guard (FrameMem.rewriteCode 64 frameMemRebaseClobberCode).any fun
  | .load 4 .w8 (.loc 2) 0 => true | _ => false

/-- `DeadStore` drops a zeroing frame store overwritten immediately after a `.label`,
but keeps one that is read before the overwrite. -/
def deadStoreLabelFn : Fn Nat :=
  { mkFn "deadStoreLabel" [0] 1
      [.frameAddr 1 0,
       .store .w8 (s 1) 0 (im 0),
       .label 1,
       .store .w8 (s 1) 0 (s 0),
       .load 2 .w8 (s 1) 0,
       .ret [s 2]] with
    dataBytes := 8 }

def deadStoreLabelReadFn : Fn Nat :=
  { mkFn "deadStoreLabelRead" [0] 1
      [.frameAddr 1 0,
       .store .w8 (s 1) 0 (im 7),
       .label 1,
       .load 2 .w8 (s 1) 0,
       .store .w8 (s 1) 0 (s 0),
       .ret [s 2]] with
    dataBytes := 8 }

#guard (dropDeadStoresFn deadStoreLabelFn).code ==
  [.frameAddr 1 0, .tick 0, .label 1, .store .w8 (s 1) 0 (s 0), .load 2 .w8 (s 1) 0, .ret [s 2]]
#guard agrees deadStoreLabelFn [[0], [99]]
#guard (dropDeadStoresFn deadStoreLabelReadFn).code == deadStoreLabelReadFn.code
#guard agrees deadStoreLabelReadFn [[0], [99]]

/-! ## Masked-shift 32-bit rotate fusion, CFG cleanup, loop dataflow, and allocation priority -/

/-- `(x32 >>> 17) ||| ((x32 <<< 15) &&& 0xffffffff)` fuses directly into `rol32 x32 15`. -/
def rotMaskShlFn : Fn Nat := mkFn "rotMaskShl" [0] 1
  [.bin 1 .band (s 0) (im (2 ^ 32 - 1)),
   .bin 2 .shr (s 1) (im 17),
   .bin 3 .shl (s 1) (im 15),
   .bin 4 .band (s 3) (im (2 ^ 32 - 1)),
   .bin 5 .bor (s 2) (s 4),
   .ret [s 5]]

/-- Swapped operand order `((x32 <<< 15) &&& 0xffffffff) ||| (x32 >>> 17)` also fuses. -/
def rotMaskShlSwapFn : Fn Nat := mkFn "rotMaskShlSwap" [0] 1
  [.bin 1 .band (s 0) (im (2 ^ 32 - 1)),
   .bin 2 .shl (s 1) (im 15),
   .bin 3 .band (s 2) (im (2 ^ 32 - 1)),
   .bin 4 .shr (s 1) (im 17),
   .bin 5 .bor (s 3) (s 4),
   .ret [s 5]]

/-- Without proving `s 0 < 2 ^ 32`, masked-shift rotate fusion must not fire. -/
def rotMaskShlUnsafeFn : Fn Nat := mkFn "rotMaskShlUnsafe" [0] 1
  [.bin 2 .shr (s 0) (im 17),
   .bin 3 .shl (s 0) (im 15),
   .bin 4 .band (s 3) (im (2 ^ 32 - 1)),
   .bin 5 .bor (s 2) (s 4),
   .ret [s 5]]

#guard (Rotate.rewriteCode 64 rotMaskShlFn.code).any fun
  | .bin 5 .rol32 (.loc 1) (.imm 15) => true | _ => false
#guard (Rotate.rewriteCode 64 rotMaskShlSwapFn.code).any fun
  | .bin 5 .rol32 (.loc 1) (.imm 15) => true | _ => false
#guard !((backend rotMaskShlFn).code.any fun
  | .bin _ .shl .. | .bin _ .shr .. | .bin _ .bor .. => true | _ => false)
#guard agrees rotMaskShlFn [[0], [0x123456789abcdef0], [0xffffffffffffffff]]
#guard agrees rotMaskShlSwapFn [[0], [0x123456789abcdef0]]
#guard Rotate.rewriteCode 64 rotMaskShlUnsafeFn.code == rotMaskShlUnsafeFn.code

/-- A `for`-shaped loop guard (`jcmp .ult; jmp exit; jmp after; label then; label after`):
`Peephole.cleanCfg` drops the fall-through jump and inverts the loop guard. -/
def cleanCfgLoopFn : Fn Nat := mkFn "cleanCfgLoop" [0] 1
  [.mov 1 (im 0), .mov 2 (im 0),
   .label 0,
   .jcmp .ult (s 2) (s 0) 1,
   .jmp 2,
   .jmp 3,
   .label 1,
   .label 3,
   .bin 1 .add (s 1) (s 2),
   .bin 2 .add (s 2) (im 1),
   .tick 1,
   .jmp 0,
   .label 2,
   .ret [s 1]]

/-- A `bin .ne` + `jnz` + `jmp` guard fuses into `jcmp .ne` in `forwardCode` and inverts to
`jcmp .eq` in `cleanCfg`, letting `dropDeadDefs` remove the comparison. -/
def cleanCfgCmpJmpFn : Fn Nat := mkFn "cleanCfgCmpJmp" [0, 1] 1
  [.bin 2 .ne (s 0) (im 0), .jnz (s 2) 1, .jmp 2, .label 1, .ret [s 1], .label 2, .ret [im 0]]

#guard (Peephole.cleanCfg cleanCfgLoopFn.code)[3]? == some (.jcmp .uge (s 2) (s 0) 2)
#guard (Peephole.cleanCfg cleanCfgLoopFn.code)[4]? == some (.mov 0 (s 0))
#guard (Peephole.cleanCfg cleanCfgLoopFn.code)[5]? == some (.mov 0 (s 0))
#guard Opt.ticksOf (Peephole.cleanCfg cleanCfgLoopFn.code) == Opt.ticksOf cleanCfgLoopFn.code
#guard agrees cleanCfgLoopFn [[0], [1], [8]]
#guard (Peephole.rewriteCode 64 cleanCfgCmpJmpFn.code)[0]? == some (.mov 2 (im 0))
#guard (Peephole.rewriteCode 64 cleanCfgCmpJmpFn.code)[1]? == some (.jcmp .eq (s 0) (im 0) 2)
#guard (Peephole.rewriteCode 64 cleanCfgCmpJmpFn.code)[2]? == some (.mov 0 (im 0))
#guard agrees cleanCfgCmpJmpFn [[0, 7], [1, 7], [5, 7]]

-- Seeded bugs for `Peephole.checkCfg`: wrong comparison inversion (`.ult` -> `.ule`) and
-- dropping a non-fall-through jump are refused, and produce wrong results.
def cleanCfgBadInvert : List (Instr Nat) :=
  (Peephole.cleanCfg cleanCfgLoopFn.code).set 3 (.jcmp .ule (s 2) (s 0) 2)

def cleanCfgBadDropJmp : List (Instr Nat) :=
  cleanCfgLoopFn.code.set 11 (.mov 0 (s 0))

#guard Peephole.checkCfg (Peephole.maskDead cleanCfgLoopFn.code)
  (Peephole.cleanCfg cleanCfgLoopFn.code)
#guard !Peephole.checkCfg (Peephole.maskDead cleanCfgLoopFn.code) cleanCfgBadInvert
#guard runSrc { cleanCfgLoopFn with code := cleanCfgBadInvert } [4] !=
  runSrc cleanCfgLoopFn [4]
#guard !Peephole.checkCfg (Peephole.maskDead cleanCfgLoopFn.code) cleanCfgBadDropJmp
#guard runSrc { cleanCfgLoopFn with code := cleanCfgBadDropJmp } [4] !=
  runSrc cleanCfgLoopFn [4]

/-- Loop-invariant constant (`s 3 = 10`) propagates across a call-free loop header, while the
loop-variant counter (`s 2`) and accumulator (`s 1`) do not. -/
def loopInvDataflowFn : Fn Nat := mkFn "loopInvDataflow" [0] 1
  [.mov 1 (im 0), .mov 2 (im 0), .mov 3 (im 10),
   .label 0,
   .jcmp .uge (s 2) (s 3) 1,
   .bin 1 .add (s 1) (s 0),
   .bin 2 .add (s 2) (im 1),
   .tick 1,
   .jmp 0,
   .label 1,
   .ret [s 1]]

#guard ConstFold.hintsOk 64 (ConstFold.guess 64 loopInvDataflowFn.code) loopInvDataflowFn.code
#guard (ConstFold.foldCode 64 loopInvDataflowFn.code)[4]? == some (.jcmp .uge (s 2) (im 10) 1)
#guard agrees loopInvDataflowFn [[0], [3], [7]]

/-- Nonzero-offset frame root rebasing + `frameAddr` CSE: a derived store at `s 1 + 8` rebases onto
the offset-16 root `s 1` so `DeadStore` drops the overwritten zero store, and a duplicate
`frameAddr 3 16` reuses `s 1`. -/
def frameMemNonzeroRootFn : Fn Nat :=
  { mkFn "frameMemNonzeroRoot" [0] 1
      [.frameAddr 1 16,
       .bin 2 .add (s 1) (im 8),
       .store .w8 (s 2) 0 (im 0),
       .frameAddr 3 16,
       .label 1,
       .store .w8 (s 1) 8 (s 0),
       .load 4 .w8 (s 1) 8,
       .ret [s 4]] with
    dataBytes := 32 }

#guard (FrameMem.rewriteCode 64 frameMemNonzeroRootFn.code)[2]? == some (.store .w8 (s 1) 8 (im 0))
#guard (FrameMem.rewriteCode 64 frameMemNonzeroRootFn.code)[3]? == some (.mov 3 (s 1))
#guard (dropDeadStoresFn { frameMemNonzeroRootFn with
  code := FrameMem.rewriteCode 64 frameMemNonzeroRootFn.code }).code[2]? == some (.tick 0)
#guard agrees frameMemNonzeroRootFn [[0], [12345]]

/-- Under register pressure across calls, a hot loop-carried call-crossing variable (`s 7`) receives
a callee-saved register instead of spilling behind cold call-crossing slots (`s 1..s 6`). -/
def hotLoopCallSpillFn : Fn Nat := mkFn "hotLoopCallSpill" [0] 1
  [.bin 1 .add (s 0) (im 1), .bin 2 .add (s 0) (im 2), .bin 3 .add (s 0) (im 3),
   .bin 4 .add (s 0) (im 4), .bin 5 .add (s 0) (im 5), .bin 6 .add (s 0) (im 6),
   .mov 7 (im 0), .mov 8 (im 0),
   .label 0,
   .jcmp .uge (s 8) (s 0) 1,
   .call "inc" [s 7] [9],
   .bin 7 .add (s 7) (s 9),
   .bin 8 .add (s 8) (im 1),
   .tick 1,
   .jmp 0,
   .label 1,
   .bin 7 .add (s 7) (s 1), .bin 7 .add (s 7) (s 2), .bin 7 .add (s 7) (s 3),
   .bin 7 .add (s 7) (s 4), .bin 7 .add (s 7) (s 5), .bin 7 .add (s 7) (s 6),
   .ret [s 7]]

#guard match (allocate X64.regConv hotLoopCallSpillFn).locs[7]? with
  | some (Loc.reg _) => true | _ => false
#guard match (allocate X64.regConv hotLoopCallSpillFn).locs[8]? with
  | some (Loc.reg _) => true | _ => false
#guard agrees hotLoopCallSpillFn [[0], [3], [5]]

end Millipede.Tests.Opt
