module

public import Millipede.Compile.LowerCorrect
meta import Millipede.Compile.LowerCorrect

/-!
# The statement of lower's correctness on compiled examples

Each test takes one call of a compiled function and evaluates every part of `Lower.Statement`
that the call decides: the premises that are `Bool` checks, the representation of the arguments
by `Lower.callView`, and each field of `Lower.Represents` for the outcome of the Flat run, with
`Lower.Untouched` checked on every address of a window that covers the whole memory in use. The
calls are `kindOf` on a word, `bump` on a reference to a word outside the free stack, and
`twice`, whose callee `bump` runs as its lowered code.

The suite catches a seeded bug: writing the final value of `bump` one byte too high, by making
`Lower.resolvePlace` give `.mem n 1` for a dereference, makes the tests of `bump` and `twice`
fail.
-/

namespace Millipede.Tests.FrontLowerCorrect

open Millipede.Core
open Millipede.Lower

/-- The oracle of the tests, which answers every call with the word 5 and no bytes. -/
def oracle : Oracle := fun _ _ => ⟨5, []⟩

/-- The free stack of the tests, `[4096, 12288)`. -/
def free (a : Nat) : Bool := 4096 ≤ a && a < 12288

/-- A memory of zeros with one writable region `[12288, 20480)` above the free stack, which holds
the caller's own data. -/
def mem0 : Memory := { bytes := fun _ => 0, regions := [⟨12288, 8192, true⟩] }

/-- `bump (p : &mut UInt64) : Unit`, which adds one through its reference. -/
def bump : Fn where
  name := "bump"
  sig := ⟨[.ref true .u64], .unit⟩
  body :=
    .letIn .u64 (.read (.deref (.var 0))) <|
    .assign (.deref (.var 1)) (.bin .add .u64 (.var 0) (.lit .u64 1))

/-- `twice (x : UInt64) : UInt64`, which calls `bump` twice on a local copy of `x`. -/
def twice : Fn where
  name := "twice"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.atom (.var 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .seq (.call (.fn "bump") bump.sig [.var 0]) <|
    .ret (.var 1)

/-- `kindOf` of the language document. -/
def kindOf : Fn where
  name := "kindOf"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 3) (.mk (.arr .u64 3) [.lit .u64 40, .lit .u64 91, .lit .u64 123]) <|
    .seq
      (.loop .u64 (.lit .u64 0) (.lit .u64 3) 3 <|
        .letIn .usize (.un .toUsize .u64 (.var 0)) <|
        .letIn .u64 (.read (.index (.var 2) (.var 0))) <|
        .letIn .bool (.bin .eq .u64 (.var 0) (.var 4)) <|
        .ite (.var 0) (.ret (.var 3)) (.atom .unit))
      (.ret (.lit .u64 3))

/-- The Core context in which `bump` means its body. -/
def coreCtx : Ctx where
  width := .w64
  env := fun sym => if sym = "bump" then bump.meaning
    { width := .w64, env := fun _ _ _ => none, oracle } else fun _ _ => none
  oracle := oracle

/-- The Flat context in which `bump` means its lowered code, with its data block at 4096. -/
def flatCtx : Flat.Ctx 64 where
  env := fun sym world args mem =>
    if sym = "bump" then
      match lowerFn .w64 bump with
      | .ok f =>
        match f.run { env := fun _ _ _ _ => none, oracle, syscalls := .linux } 1000 4096 world
            args mem with
        | .returned r => some r.outcome
        | _ => none
      | .error _ => none
    else none
  oracle := oracle
  syscalls := .linux

/-- Every decidable part of the statement for one call of `f`, with its data block at
`dataAddr`, on the Core arguments `vals` represented by `words` in `mem`. -/
def check (f : Fn) (dataAddr : Nat) (vals : List Val) (words : List Nat) (mem : Memory) : Bool :=
  match lowerFn .w64 f, Convention.ofSig .w64 f.sig with
  | .ok flatFn, .ok conv =>
    let view := callView .w64 f.sig conv vals words mem
    -- the premises that are checks
    let premises := dataAddr % flatFn.dataAlign == 0 &&
      (List.range flatFn.dataBytes).all (fun k => free (dataAddr + k)) &&
      (Check.fn .w64 (callSites f.body) f).toOption.isSome && (Borrow.fn .w64 f).toOption.isSome
    -- the hypotheses of `Realises` on this call
    let input := view.represents &&
      (List.range 20480).all (fun a => !free a || !mem.regions.any (·.contains a))
    match f.meaning coreCtx vals [], flatFn.run flatCtx 10000 dataAddr []
        (words.map (BitVec.ofNat 64)) mem with
    | some r, .returned ret =>
      let out := ret.outcome
      premises && input && out.world == r.world &&
        resultRepresents .w64 conv.result f.sig.result r.result words
          (out.results.map (·.toNat)) out.mem &&
        finalsRepresent .w64 out.mem f.sig.params view.spans r.finals &&
        out.mem.regions == mem.regions &&
        (List.range 20480).all fun a => free a ||
          view.spans.any (fun span => span.exclusive && span.contains a) ||
          out.mem.bytes a == mem.bytes a
    | _, _ => false
  | _, _ => false

#guard [40, 91, 123, 7].all fun c => check kindOf 8192 [.u64 c] [c] mem0

/-- A memory that holds the word 41 at 16384, above the free stack. -/
def memRef : Memory := mem0.writeNat 16384 8 41

#guard check bump 8192 [.u64 41] [16384] memRef
#guard check twice 8192 [.u64 40] [40] mem0

/-- `same8 (x : UInt8) : UInt8`, which returns its narrow argument. -/
def same8 : Fn where
  name := "same8"
  sig := ⟨[.u8], .u8⟩
  body := .ret (.var 0)

/-- A structure of a word and a byte, which returns in two words, the second narrow. -/
def wordByte : Ty := .struct (TyList.ofList [.u64, .u8]) false

/-- `pair (x : UInt64) : wordByte`, which builds the structure `(x, 7)` and returns it. -/
def pair : Fn where
  name := "pair"
  sig := ⟨[.u64], wordByte⟩
  body := .letIn wordByte (.mk wordByte [.var 0, .lit .u8 7]) (.ret (.var 0))

/-! A narrow result returns zero-extended, so `resultRepresents` compares its words exactly. The
argument word `0x1ff` of `same8` has its byte `0xff` and junk above it, which the function's
entry drops. Taking the argument word as it came, by removing the mask of `lowerParams`, makes the
first test fail. -/

#guard check same8 8192 [.u8 255] [0x1ff] mem0
#guard check pair 8192 [.u64 41] [41] mem0
/-- The structure without fields, a type of no bytes. -/
def emptyTy : Ty := .struct .nil false

/-- `empty () : emptyTy`, which returns the empty structure, of result class `none`. Its result
is not `()`, so a `resultRepresents` that asks a result of no words to be `()` fails this test. -/
def empty : Fn where
  name := "empty"
  sig := ⟨[], emptyTy⟩
  body := .letIn emptyTy (.mk emptyTy []) (.ret (.var 0))

#guard check empty 8192 [] [] mem0
#guard resultRepresents .w64 (.words 1 1) .u8 (.u8 255) [] [0xff] mem0
#guard !resultRepresents .w64 (.words 1 1) .u8 (.u8 255) [] [0x1ff] mem0

end Millipede.Tests.FrontLowerCorrect


/-! ### LowerSimCounter -/

/-!
# Programs that lower once miscompiled or the checks once let through

Each program here is one on which `Lower.Statement` failed, and each test shows what now rules it
out. On `dangle` a reference outlives the variable it borrows, so Core returns a reference as a
`UInt64`, which no words represent. On `late` Core resolved the assigned place after the right
side runs and the lowered code before; `lower` now resolves it after, too. On `fromPair` and `repoint` two exclusive references to
one place reach a call, where Core passes copies and the lowered code passes one address twice.
The checks now refuse these four. On `alias` the hidden result pointer of a call was the address
of a variable whose reference the call also receives, and `lower` now passes a fresh buffer.

Each test is its own seeded bug: the checks that accepted the first four, and the `lower` that
passed the destination as the hidden pointer, make the tests fail, as they did before the
fixes.
-/

namespace Millipede.Tests.LowerSimCounter

open Millipede.Core
open Millipede.Lower

/-- The oracle of the tests, which answers every call with the word 0 and no bytes. -/
def oracle : Oracle := fun _ _ => ⟨0, []⟩

/-- A Core context with no functions to call. -/
def coreCtx : Ctx := { width := .w64, env := fun _ _ _ => none, oracle }

/-- A Flat context with no functions to call. -/
def flatCtx : Flat.Ctx 64 := { env := fun _ _ _ _ => none, oracle, syscalls := .linux }

/-- `dangle (x : UInt64) : UInt64`, which binds a reference to a variable of an inner `let`,
dereferences it after that variable's scope has ended, and returns what it reads. -/
def dangle : Fn where
  name := "dangle"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.ref false .u64) (.letIn .u64 (.atom (.lit .u64 5)) (.borrow false (.var 0))) <|
    .letIn .u64 (.read (.deref (.var 0))) <|
    .ret (.var 0)

-- the borrow checker refuses it
#guard (Check.fn .w64 [] dangle).toOption.isSome && (Borrow.fn .w64 dangle).toOption.isNone

-- Core reads the reference's own cell, which now sits where the inner variable was
#guard (dangle.meaning coreCtx [.u64 7] []).map (·.result) == some (.ref ⟨1, []⟩)

/-- Memory with no regions, so the whole address space is free stack. -/
def emptyMem : Memory := { bytes := fun _ => 0, regions := [] }

/-- `late`, which assigns `5` to `a[i]` while the right side of the assignment sets `i` to 1. -/
def late : Fn where
  name := "late"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn (.arr .u64 2) (.mk (.arr .u64 2) [.lit .u64 0, .lit .u64 0]) <|
    .letIn .usize (.atom (.lit .usize 0)) <|
    .seq (.assign (.index (.var 1) (.var 0))
            (.seq (.assign (.var 0) (.atom (.lit .usize 1))) (.atom (.lit .u64 5)))) <|
    .letIn .u64 (.read (.index (.var 1) (.lit .usize 0))) <|
    .ret (.var 0)

/-- The result words of a run of a lowered function with its data block at 4096 and nothing
mapped below the caller's memory. -/
def flatResult (ctx : Flat.Ctx 64) (f : Fn) (args : List Nat) : Option (List Nat) :=
  match lowerFn .w64 f with
  | .ok flatFn =>
    match flatFn.run ctx 10000 4096 [] (args.map (BitVec.ofNat 64)) emptyMem with
    | .returned r => some (r.outcome.results.map (·.toNat))
    | _ => none
  | .error _ => none

-- Core writes `a[1]`, so `a[0]` stays 0, and the lowered code, which resolves the place after the
-- right side as Core does, writes `a[1]` too; the type checker also refuses the assignment nested
-- in the right side of another
#guard (Check.fn .w64 [] late).toOption.isNone
#guard (late.meaning coreCtx [.u64 7] []).map (·.result) == some (.u64 0)
#guard flatResult flatCtx late [7] == some [0]

/-- `writeTwo (a b : &mut UInt64) : UInt64`, which writes 1 through `a` and 2 through `b` and
returns the value behind `a`. -/
def writeTwo : Fn where
  name := "writeTwo"
  sig := ⟨[.ref true .u64, .ref true .u64], .u64⟩
  body :=
    .seq (.assign (.deref (.var 1)) (.atom (.lit .u64 1))) <|
    .seq (.assign (.deref (.var 0)) (.atom (.lit .u64 2))) <|
    .read (.deref (.var 1))

/-- A function that reads the first reference of a double borrow's pair twice and passes both
copies to `writeTwo`. -/
def fromPair : Fn where
  name := "fromPair"
  sig := ⟨[], .u64⟩
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.pair (.ref true .u64) (.ref true .u64)) (.borrow2 (.var 1) (.var 0)) <|
    .letIn (.ref true .u64) (.read (.field (.var 0) 0)) <|
    .letIn (.ref true .u64) (.read (.field (.var 1) 0)) <|
    .letIn .u64 (.call (.fn "writeTwo") writeTwo.sig [.var 1, .var 0]) <|
    .ret (.var 0)

/-- A function that points a reference at `y`, then assigns it a borrow of `x`, borrows `x`
again and passes both references to `writeTwo`. -/
def repoint : Fn where
  name := "repoint"
  sig := ⟨[], .u64⟩
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .letIn (.ref true .u64) (.borrow true (.var 0)) <|
    .seq (.assign (.var 0) (.borrow true (.var 2))) <|
    .letIn (.ref true .u64) (.borrow true (.var 2)) <|
    .letIn .u64 (.call (.fn "writeTwo") writeTwo.sig [.var 0, .var 1]) <|
    .ret (.var 0)

/-- The Core context in which `writeTwo` means its body. -/
def twoCore : Ctx :=
  { coreCtx with env := fun sym => if sym = "writeTwo" then writeTwo.meaning coreCtx
                                   else fun _ _ => none }

/-- The Flat context in which `writeTwo` means its lowered code, with its data block at 8192. -/
def twoFlat : Flat.Ctx 64 where
  env := fun sym world args mem =>
    if sym = "writeTwo" then
      match lowerFn .w64 writeTwo with
      | .ok f =>
        match f.run flatCtx 1000 8192 world args mem with
        | .returned r => some r.outcome
        | _ => none
      | .error _ => none
    else none
  oracle := oracle
  syscalls := .linux

-- Core's copies give 1, and the lowered code, whose two pointers are equal, gives 2, which is
-- outside what `Realises` constrains of `writeTwo`; the checks refuse both functions
#guard [fromPair, repoint].all fun f =>
  !((Check.fn .w64 [(writeTwo.name, writeTwo.sig)] f).toOption.isSome &&
    (Borrow.fn .w64 f).toOption.isSome) &&
  (f.meaning twoCore [] []).map (·.result) == some (.u64 1) &&
  flatResult twoFlat f [] == some [2]

/-- An array of three words, which a call returns through a hidden pointer. -/
def big : Ty := .arr .u64 3

/-- The signature of `g (r : &Arr UInt64 3) : Arr UInt64 3`. -/
def gSig : Sig := ⟨[.ref false big], big⟩

/-- `alias`, which assigns to `x` the result of a call that receives a reference to `x`, and
returns `x[0]`. -/
def alias : Fn where
  name := "alias"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn big (.mk big [.lit .u64 1, .lit .u64 2, .lit .u64 3]) <|
    .letIn (.ref false big) (.borrow false (.var 0)) <|
    .seq (.assign (.var 1) (.call (.fn "g") gSig [.var 0])) <|
    .letIn .u64 (.read (.index (.var 1) (.lit .usize 0))) <|
    .ret (.var 0)

/-- The Core context in which `g` returns `[7, 8, 9]`. -/
def gCore : Ctx :=
  { coreCtx with env := fun sym args world =>
      if sym = "g" then some ⟨.agg [.u64 7, .u64 8, .u64 9], [], world⟩ else coreCtx.env sym args world }

/-- A Flat `g` that realises `gCore`'s and is stuck when its hidden buffer is the address of its
reference argument, which `Lower.Realises` allows because those spans are not apart. -/
def gFlat : Flat.Ctx 64 :=
  { flatCtx with env := fun sym world args mem =>
      match sym, args with
      | "g", [hidden, ref] =>
        if hidden = ref then none
        else
          let mem' := ((mem.writeNat hidden.toNat 8 7).writeNat (hidden.toNat + 8) 8 8).writeNat
            (hidden.toNat + 16) 8 9
          some ⟨[hidden], mem', world⟩
      | _, _ => none }

-- the lowered call passes a fresh buffer as the hidden pointer, so it runs and gives Core's 7;
-- passing the address of `x` there, as `lower` once did, makes the run stuck
#guard (Check.fn .w64 [("g", gSig)] alias).toOption.isSome &&
  (Borrow.fn .w64 alias).toOption.isSome &&
  (alias.meaning gCore [.u64 0] []).map (·.result) == some (.u64 7) &&
  flatResult gFlat alias [0] == some [7]

/-- A system call whose number does not fit in a word. -/
def hugeSyscall : Fn where
  name := "hugeSyscall"
  sig := ⟨[], .u64⟩
  body := .letIn .u64 (.call (.syscall (2 ^ 64 + 1)) ⟨[], .u64⟩ []) (.ret (.var 0))

-- `lower` refuses it, because the event's number would be taken modulo the word
#guard (lowerFn .w64 hugeSyscall).toOption.isNone

end Millipede.Tests.LowerSimCounter
