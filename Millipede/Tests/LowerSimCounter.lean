module

public import Millipede.Compile.LowerCorrect
meta import Millipede.Compile.LowerCorrect

/-!
# Programs on which lower's correctness fails

Each program here passes the checks and is accepted by `lower`, and yet its lowered code does
not realise it. `not_statement` proves that `Lower.Statement` is false on `dangle`, whose
reference outlives the variable it borrows: Core then returns a reference as a `UInt64`, which no
words represent. The other programs are evaluated. On `late` Core resolves the assigned place
after the right side runs and the lowered code before. On `fromPair` and `repoint` the borrow
checker lets two exclusive references to one place reach a call. On `alias` the hidden result
pointer of a call is the address of a variable whose reference the call also receives.

The suite catches a seeded bug: making `Check.typeOf` refuse a `let` of a reference bound to a
`let` makes the first `#guard` on `dangle` fail.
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

#guard (Check.fn .w64 [] dangle).toOption.isSome && (Borrow.fn .w64 dangle).toOption.isSome

-- Core reads the reference's own cell, which now sits where the inner variable was
#guard (dangle.meaning coreCtx [.u64 7] []).map (·.result) == some (.ref ⟨1, []⟩)

/-- Memory with no regions, so the whole address space is free stack. -/
def emptyMem : Memory := { bytes := fun _ => 0, regions := [] }

/-- `Lower.Statement` is false: `dangle` passes the checks and `lower` accepts it, but its Core
meaning returns a reference as its `UInt64` result, which no result word represents. The proof
applies the statement to one call of `dangle` and finds that `Represents.result` is false. -/
theorem not_statement : ¬ Lower.Statement := by
  intro statement
  obtain ⟨flatFn, lowered⟩ : ∃ flatFn, lowerFn .w64 dangle = .ok flatFn := ⟨_, rfl⟩
  have premises : Premises .w64 coreCtx flatCtx dangle flatFn 0 (fun _ => true) :=
    { sameWidth := rfl
      sameOracle := rfl
      placed := by
        refine ⟨?_, fun _ _ _ => rfl⟩
        cases lowered; decide
      callees := by intro sym sig h; simp [callSites, dangle] at h
      externs := by intro sym sig h; simp [externSites, dangle] at h
      syscalls := by intro number sig h; simp [syscallSites, dangle] at h
      checked := ⟨rfl, rfl⟩ }
  have realises := statement .w64 coreCtx flatCtx dangle flatFn 0 (fun _ => true) lowered premises
  obtain ⟨out, _, represents⟩ := realises ⟨[.word 8], .words 1 8⟩ rfl [.u64 7] []
    ⟨.ref ⟨1, []⟩, [], []⟩ [7] emptyMem (by decide) (fun _ _ => rfl) rfl
  -- a reference has no encoding as a `UInt64`, so no result words represent it
  have result := represents.result
  simp [resultRepresents, Ty.encode, dangle] at result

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

-- Core writes `a[1]`, so `a[0]` stays 0, and the lowered code writes `a[0]`
#guard (Check.fn .w64 [] late).toOption.isSome && (Borrow.fn .w64 late).toOption.isSome
#guard (late.meaning coreCtx [.u64 7] []).map (·.result) == some (.u64 0)
#guard flatResult flatCtx late [7] == some [5]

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

-- both pass the checks; Core's copies give 1, and the lowered code, whose two pointers are
-- equal, gives 2, which is outside what `Realises` constrains of `writeTwo`
#guard [fromPair, repoint].all fun f =>
  (Check.fn .w64 [(writeTwo.name, writeTwo.sig)] f).toOption.isSome &&
  (Borrow.fn .w64 f).toOption.isSome &&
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
