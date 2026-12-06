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
