module

public import Millipede.Compile.Lower
public import Millipede.Compile.LowerSim
public import Millipede.Compile.FlatSem
public import Millipede.Core.Sem
meta import Millipede.Compile.Lower
meta import Millipede.Compile.FlatSem
meta import Millipede.Core.Sem

/-!
# 32-bit lowering and simulation tests

Verifies `Lower.lowerFn .w32` and `Flat.Ctx` at `bits = 32` against `Core.Exp.eval` at
`Core.Width.w32` across `UInt64`/`Int64` arithmetic, shifts, comparisons, divisions, checked
operations, scalar conversions, wide `switch`/`loop`, slices, and wide calls/returns.
-/

namespace Millipede.Tests.Lower32

open Millipede.Core

/-- The word width of 32-bit tests in bits. -/
abbrev bits : Nat := 32

/-- A memory of zeros with one writable region `[12288, 20480)`. -/
def mem0 : Memory := { bytes := fun _ => 0, regions := [⟨12288, 8192, true⟩] }

/-- Oracle for 32-bit tests. -/
def oracle : Oracle := fun _ _ => ⟨5, [1, 2, 3]⟩

/-- Flat call environment at 32 bits. -/
def flatEnv (fns : List Flat.Fn) : Nat → CallEnv bits
  | 0 => fun _ _ _ _ => none
  | depth + 1 => fun sym world args mem =>
    match fns.find? (·.name == sym) with
    | none => none
    | some f =>
      let ctx : Flat.Ctx bits := { env := flatEnv fns depth, oracle, syscalls := .linux }
      match f.run ctx 10000 (4096 + 1024 * (8 - depth)) world args mem with
      | .returned r => some r.outcome
      | _ => none

/-- Lower a list of Core functions for 32-bit (`Core.Width.w32`). -/
def lowerAll (fns : List Core.Fn) : Option (List Flat.Fn) :=
  match fns.mapM (Lower.lowerFn .w32) with
  | .ok fs => some fs
  | .error _ => none

/-- Run the lowered form of the last function in `fns` at 32 bits. -/
def runFlat (fns : List Core.Fn) (args : List Nat) (mem : Memory := mem0) :
    Option (Flat.Returned bits) :=
  match lowerAll fns with
  | none => none
  | some flats =>
    match flats.getLast? with
    | none => none
    | some f =>
      let ctx : Flat.Ctx bits := { env := flatEnv flats 8, oracle, syscalls := .linux }
      match f.run ctx 10000 4096 [] (args.map (BitVec.ofNat bits)) mem with
      | .returned r => some r
      | _ => none

/-- The result words of a 32-bit Flat run as natural numbers. -/
def flatWords (fns : List Core.Fn) (args : List Nat) (mem : Memory := mem0) : Option (List Nat) :=
  (runFlat fns args mem).map fun r => r.outcome.results.map (·.toNat)

/-- The Core result of the last function in `fns` at `Core.Width.w32`. -/
def coreResult (fns : List Core.Fn) (args : List Val) : Option CallResult :=
  let rec env : List Core.Fn → Env
    | [] => fun _ _ _ => none
    | f :: rest => fun sym =>
      if sym = f.name then f.meaning { width := .w32, env := env rest, oracle } else env rest sym
  match fns.reverse with
  | [] => none
  | f :: rest => f.meaning { width := .w32, env := env rest, oracle } args []

/-- Encode a Core scalar argument into 32-bit Flat argument words (splitting 64-bit scalars into
little-endian `(lo, hi)` pairs). -/
def argWords : Val → List Nat
  | .scalar s n =>
    if s.bytes .w32 > 4 then [n % 2 ^ 32, n / 2 ^ 32]
    else [Scalar.word .w32 s n]
  | _ => []

/-- Whether a 64-bit Core scalar result equals the two 32-bit Flat result words `(lo, hi)`. -/
def agreeWide (fns : List Core.Fn) (args : List Val) : Bool :=
  let words := args.flatMap argWords
  let coreVal : Option Val := (coreResult fns args).map (·.result)
  match coreVal, flatWords fns words with
  | some (.scalar _ n), some [lo, hi] => n == lo + hi * 2 ^ 32
  | _, _ => false

/-- Whether a single-word Core scalar result equals the single 32-bit Flat result word. -/
def agreeWord (fns : List Core.Fn) (args : List Val) : Bool :=
  let words := args.flatMap argWords
  let coreVal : Option Val := (coreResult fns args).map (·.result)
  match coreVal, flatWords fns words with
  | some (.scalar s n), some [w] => Scalar.word .w32 s n == w
  | _, _ => false

/-- Check `Lower.statement` instantiated at `Core.Width.w32`. -/
theorem lower32_statement (core : Core.Ctx) (flat : Flat.Ctx 32) (f : Core.Fn) (flatFn : Flat.Fn)
    (dataAddr : Nat) (free : Nat → Bool)
    (lowered : Lower.lowerFn .w32 f = .ok flatFn)
    (premises : Lower.Premises .w32 core flat f flatFn dataAddr free) :
    Lower.RealisesAt .w32 free f.sig (f.meaning core) fun vals =>
      Lower.Runs .w32 flat flatFn dataAddr (Lower.tickBoundAt .w32 f flatFn vals) :=
  Lower.statement .w32 core flat f flatFn dataAddr free lowered premises

/-! ## 64-bit arithmetic, bitwise, and unary operations on 32-bit -/

def addW64 : Core.Fn where
  name := "addW64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .addW .u64 (.var 1) (.var 0)

def subW64 : Core.Fn where
  name := "subW64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .subW .u64 (.var 1) (.var 0)

def mulW64 : Core.Fn where
  name := "mulW64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .mulW .u64 (.var 1) (.var 0)

def mulHi64 : Core.Fn where
  name := "mulHi64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .mulHi .u64 (.var 1) (.var 0)

def bitOps64 : Core.Fn where
  name := "bitOps64"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    .letIn .u64 (.bin .band .u64 (.var 1) (.var 0)) <|
    .letIn .u64 (.bin .bor .u64 (.var 0) (.var 2)) <|
    .letIn .u64 (.un .not .u64 (.var 2)) <|
    .bin .bxor .u64 (.var 1) (.var 0)

def negI64 : Core.Fn where
  name := "negI64"
  sig := ⟨[.i64], .i64⟩
  body := .bin .subW .i64 (.lit .i64 0) (.var 0)

#guard agreeWide [addW64] [.u64 0x00000001_ffffffff, .u64 0x00000002_00000005]
#guard agreeWide [subW64] [.u64 0x00000005_00000001, .u64 0x00000002_00000003]
#guard agreeWide [mulW64] [.u64 0x12345678_9abcdef0, .u64 0x00000003_00000007]
#guard agreeWide [mulHi64] [.u64 0xffffffff_ffffffff, .u64 0xffffffff_ffffffff]
#guard agreeWide [bitOps64] [.u64 0xdeadbeef_cafebabe, .u64 0x12345678_9abcdef0]
#guard agreeWide [negI64] [.i64 0x00000001_00000005]
#guard agreeWide [negI64] [.i64 0]

/-! ## 64-bit shifts (both < 32 and ≥ 32) -/

def shl64 : Core.Fn where
  name := "shl64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .shl .u64 (.var 1) (.var 0)

def shrU64 : Core.Fn where
  name := "shrU64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .shr .u64 (.var 1) (.var 0)

def shrI64 : Core.Fn where
  name := "shrI64"
  sig := ⟨[.i64, .i64], .i64⟩
  body := .bin .shr .i64 (.var 1) (.var 0)

#guard agreeWide [shl64] [.u64 0x12345678_9abcdef0, .u64 0]
#guard agreeWide [shl64] [.u64 0x12345678_9abcdef0, .u64 17]
#guard agreeWide [shl64] [.u64 0x12345678_9abcdef0, .u64 40]
#guard agreeWide [shrU64] [.u64 0xf2345678_9abcdef0, .u64 17]
#guard agreeWide [shrU64] [.u64 0xf2345678_9abcdef0, .u64 40]
#guard agreeWide [shrI64] [.i64 0x80000001_00000000, .i64 17]
#guard agreeWide [shrI64] [.i64 0x80000001_00000000, .i64 40]

/-! ## 64-bit comparisons (unsigned and signed) -/

def ltU64 : Core.Fn where
  name := "ltU64"
  sig := ⟨[.u64, .u64], .bool⟩
  body := .bin .lt .u64 (.var 1) (.var 0)

def ltI64 : Core.Fn where
  name := "ltI64"
  sig := ⟨[.i64, .i64], .bool⟩
  body := .bin .lt .i64 (.var 1) (.var 0)

def eq64 : Core.Fn where
  name := "eq64"
  sig := ⟨[.u64, .u64], .bool⟩
  body := .bin .eq .u64 (.var 1) (.var 0)

#guard agreeWord [ltU64] [.u64 0x00000001_ffffffff, .u64 0x00000002_00000000]
#guard agreeWord [ltU64] [.u64 0x00000002_00000000, .u64 0x00000001_ffffffff]
#guard agreeWord [ltI64] [.i64 0xffffffff_ffffffff, .i64 1]
#guard agreeWord [ltI64] [.i64 1, .i64 0xffffffff_ffffffff]
#guard agreeWord [eq64] [.u64 0x12345678_9abcdef0, .u64 0x12345678_9abcdef0]
#guard agreeWord [eq64] [.u64 0x12345678_9abcdef0, .u64 0x12345678_9abcdef1]

/-! ## 64-bit division and remainder -/

def divU64 : Core.Fn where
  name := "divU64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .div .u64 (.var 1) (.var 0)

def modU64 : Core.Fn where
  name := "modU64"
  sig := ⟨[.u64, .u64], .u64⟩
  body := .bin .mod .u64 (.var 1) (.var 0)

def divI64 : Core.Fn where
  name := "divI64"
  sig := ⟨[.i64, .i64], .i64⟩
  body := .bin .div .i64 (.var 1) (.var 0)

#guard agreeWide [divU64] [.u64 0x00000005_00000007, .u64 0x00000000_00000003]
#guard agreeWide [modU64] [.u64 0x00000005_00000007, .u64 0x00000000_00000003]
#guard agreeWide [divI64] [.i64 0xffffffff_ffffffec, .i64 3]

/-! ## Checked 64-bit arithmetic (normal + overflow) -/

def checkedAdd64 : Core.Fn where
  name := "checkedAdd64"
  sig := ⟨[.u64, .u64], .u64⟩
  body :=
    .letIn (.enum (.ofList [Ty.u64, Ty.unit]) true) (.checked .add .u64 (.var 1) (.var 0)) <|
    .matchEnum (.var 0) (.ofList [.atom (.var 0), .atom (.lit .u64 0)])

#guard agreeWide [checkedAdd64] [.u64 0x00000001_ffffffff, .u64 2]
#guard agreeWide [checkedAdd64] [.u64 0xffffffff_ffffffff, .u64 1]

/-! ## Wide call/return, switch/loop, and slices on 32-bit -/

def wideHelper : Core.Fn where
  name := "wide_helper"
  sig := ⟨[.u64, .u32], .u64⟩
  body :=
    .letIn .u64 (.un .toU64 .u32 (.var 0)) <|
    .bin .addW .u64 (.var 2) (.var 0)

def wideCaller : Core.Fn where
  name := "wide_caller"
  sig := ⟨[.u64], .u64⟩
  body :=
    .letIn .u64 (.call (.fn "wide_helper") ⟨[.u64, .u32], .u64⟩ [.var 0, .lit .u32 7]) <|
    .letIn .u64 (.atom (.var 0)) <|
    .seq
      (.loop .u64 (.lit .u64 0) (.lit .u64 3) 10
        (.letIn .u64 (.bin .addW .u64 (.var 1) (.var 0))
          (.assign (.var 1) (.atom (.var 0)))))
      (.atom (.var 0))

#guard agreeWide [wideHelper, wideCaller] [.u64 0x00000001_fffffffe]

def sumSlice32 : Core.Fn where
  name := "sum_slice32"
  sig := ⟨[.slice false .u8], .u32⟩
  body :=
    .letIn .usize (.len (.var 0)) <|
    .letIn .u32 (.atom (.lit .u32 0)) <|
    .seq
      (.loop .usize (.lit .usize 0) (.var 1) 16
        (.letIn .u8 (.read (.index (.var 3) (.var 0))) <|
        .letIn .u32 (.un (.conv .u32) .u8 (.var 0)) <|
        .letIn .u32 (.bin .addW .u32 (.var 3) (.var 0))
          (.assign (.var 4) (.atom (.var 0)))))
      (.atom (.var 0))

def memBytes : Memory := mem0.writeBytes 12288 [10, 20, 30, 40]
#guard flatWords [sumSlice32] [12288, 4] memBytes == some [100]

end Millipede.Tests.Lower32
