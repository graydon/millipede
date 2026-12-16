module

public import Millipede.Core.Sem
public import Millipede.Compile.CCall
meta import Millipede.Core.Sem
meta import Millipede.Compile.CCall
public import Millipede.Compile.LowerCorrect
meta import Millipede.Compile.LowerCorrect

@[expose] public section

/-!
# Tests of Core's extern calls

The tests make C calls that pass memory and return results wider than a word, and check the
exact event of each call, the final value of its exclusive reference and its result. The call
`mix` takes an exclusive reference to a structure of a byte and a word, a shared reference to an
array of two words and a byte, and returns three words, so its answer's bytes hold the
structure's new value and then the result. The call `two` takes a shared byte slice and a word
and returns two words in the answer's word. Further checks show that an answer which does not
encode a value is stuck. On a 32-bit target the call `put` passes two `UInt64`s and returns one,
each in two words, and its event's words match the word convention of its signature.

The suite catches seeded bugs: leaving the exclusive reference's bytes out of the bytes the call
reads makes the check of `mix`'s event fail, reading the high word of a two-word result as
`result / 2^32` makes the check of `two`'s result fail, and passing the high word of a `UInt64`
first on a 32-bit target makes the check of `put`'s event fail.
-/


namespace Millipede.Core.Tests.Extern

/-- A structure of a byte and a word, sixteen bytes with seven of padding after the byte. -/
def pairTy : Ty := .pair .u8 .u64

/-- An array of two words. -/
def arrTy : Ty := .arr .u64 2

/-- A structure of three words, which a C function returns through a hidden pointer. -/
def tripleTy : Ty := .struct (.cons .u64 (.cons .u64 (.cons .u64 .nil))) false

/-- `mix (p : &mut (UInt8 × UInt64)) (a : &Arr UInt64 2) (k : UInt8) : UInt64 × UInt64 × UInt64`. -/
def mixSig : Sig := ⟨[.ref true pairTy, .ref false arrTy, .u8], tripleTy⟩

/-- `two (s : &[UInt8]) (x : UInt64) : UInt64 × UInt64`. -/
def twoSig : Sig := ⟨[.slice false .u8, .u64], .pair .u64 .u64⟩

/-- `flag (b : &mut Bool) : Unit`. -/
def flagSig : Sig := ⟨[.ref true .bool], .unit⟩

/-- The values a call of `mix` passes: the target of `p`, the array `a` refers to, and `k`. -/
def mixArgs : List Val := [.agg [.u8 1, .u64 2], .agg [.u64 3, .u64 4], .u8 5]

/-- The values a call of `two` passes: the slice's elements and `x`. -/
def twoArgs : List Val := [.agg [.u8 10, .u8 11, .u8 12], .u64 6]

/-- The bytes of `(b, w) : UInt8 × UInt64`, with zero padding. -/
def pairBytes (b w : Nat) : List UInt8 :=
  Memory.natBytes b 1 ++ List.replicate 7 0 ++ Memory.natBytes w 8

/-- The oracle: `mix` writes `(9, 300)` over `p` and returns `(7, 8, 9)`, `two` returns the words
20 and 30, `flag` writes the byte 2, which is no `Bool`, `pad` writes a byte into padding, and
`short` writes too few bytes for its result. -/
def oracle : Oracle := fun _ call =>
  match call.name with
  | .cfn "mix" =>
    { result := 0,
      bytesOut := pairBytes 9 300 ++ Memory.natBytes 7 8 ++ Memory.natBytes 8 8 ++ Memory.natBytes 9 8 }
  | .cfn "two" => { result := 20 + 2 ^ 64 * 30, bytesOut := [] }
  | .cfn "flag" => { result := 0, bytesOut := [2] }
  | .cfn "pad" => { result := 0, bytesOut := [9, 1] }
  | .cfn "short" => { result := 0, bytesOut := pairBytes 9 300 ++ Memory.natBytes 7 8 }
  | .cfn "put" => { result := 5 + 2 ^ 32 * 7, bytesOut := [] }
  | _ => { result := 0, bytesOut := [] }

/-- The context of the tests: 64-bit words, no functions and the oracle above. -/
def ctx : Ctx where
  width := .w64
  env := fun _ _ _ => none
  oracle := oracle

/-- The C call of `sym` with signature `sig` and passed values `args`, in the empty world. -/
def coreCall (sym : String) (sig : Sig) (args : List Val) : Option CallResult :=
  ctx.callExtern (.cfn sym) sig args []

/-! `mix` records only `k` as a word, reads the bytes of `p`'s target and then of `a`, gives back
the structure the answer's first sixteen bytes encode, and returns the next twenty-four. -/

#guard (coreCall "mix" mixSig mixArgs).map (·.world.map (·.call)) == some
  [{ name := .cfn "mix", args := [5],
     bytesIn := [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
                 3, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0] }]
#guard (coreCall "mix" mixSig mixArgs).map (·.finals) == some [.agg [.u8 9, .u64 300]]
#guard (coreCall "mix" mixSig mixArgs).map (·.result) == some (.agg [.u64 7, .u64 8, .u64 9])

/-! `two` records the slice's length and `x`, reads the slice's bytes, and splits the answer's
word into the low word and the high word. -/

#guard (coreCall "two" twoSig twoArgs).map (·.world.map (·.call)) == some
  [{ name := .cfn "two", args := [3, 6], bytesIn := [10, 11, 12] }]
#guard (coreCall "two" twoSig twoArgs).map (·.result) == some (.agg [.u64 20, .u64 30])

/-! An answer that encodes no value makes the call stuck: the byte 2 written over a `Bool`, a
byte written into the padding of `p`'s target, and bytes that end before a wide result does. -/

#guard (coreCall "flag" flagSig [.bool true]).isNone
#guard (coreCall "pad" ⟨[.ref true pairTy], .unit⟩ [.agg [.u8 1, .u64 2]]).isNone
#guard (coreCall "short" mixSig mixArgs).isNone

/-! On a 32-bit target, `put (fd : UInt64) (x : UInt64) : UInt64` passes each `UInt64` as its low
word and then its high word, and returns one in the answer's two words. The convention of the
signature gives each parameter two words, of which the event records four bytes each, and the
result two words. -/

/-- `put (fd : UInt64) (x : UInt64) : UInt64`. -/
def putSig : Sig := ⟨[.u64, .u64], .u64⟩

/-- The C call of `put` on a 32-bit target, in the empty world. -/
def putCall : Option CallResult :=
  { ctx with width := .w32 }.callExtern (.cfn "put") putSig [.u64 1, .u64 (3 + 2 ^ 32 * 4)] []

#guard putCall.map (·.world.map (·.call)) == some
  [{ name := .cfn "put", args := [1, 0, 3, 4], bytesIn := [] }]
#guard putCall.map (·.result) == some (.u64 (5 + 2 ^ 32 * 7))
#guard (Lower.Convention.ofSig .w32 putSig).toOption ==
  some { params := [.wide, .wide], result := .words 2 8 }
#guard ((Lower.Convention.ofSig .w32 putSig).toOption.map fun conv =>
  (conv.argWords, conv.argBytes .w32)) == some (4, [4, 4, 4, 4])
#guard ((Lower.Convention.ofSig .w64 putSig).toOption.map fun conv =>
  (conv.params, conv.argWords, conv.argBytes .w64)) == some ([.word 8, .word 8], 2, [8, 8])
#guard (ctx.callExtern (.cfn "put") putSig [.u64 1, .u64 (3 + 2 ^ 32 * 4)] []).map
  (·.world.map (·.call.args)) == some [[1, 3 + 2 ^ 32 * 4]]

end Millipede.Core.Tests.Extern


/-!
# `Pending.CCall.Statement` on real calls

The conclusion of `Millipede.Link.Pending.CCall.Statement`, evaluated at calls of C functions:
Core's extern call and a machine's one-step call of the C entry that `CEntry.ofSig` makes
from the same signature answer from the same oracle, and the machine's outcome, with its result
words cut to the bytes of the result, represents Core's result as `Lower.Represents` says. The
calls are those of `Tests/CoreExtern.lean`: `mix`, which passes two references and returns three
words through the hidden result pointer and writes an exclusive reference, `two`, which passes a
byte slice and returns two words, and `narrow`, whose answer has more bytes than its `UInt8`
result. Each check compares the events, the result words, the final values of the exclusive
references and every byte of memory outside the spans the call may write, and it fails when a
buffer's bytes land in the wrong order or the hidden pointer is not returned.
-/


namespace Millipede.Link.Tests.CCallRealises

open Millipede.Core Millipede.Lower Millipede.Core.Tests.Extern

/-- The answers of this file: those of `CoreExtern`, and `narrow`, whose result word is wider than
a byte. -/
def answers : Oracle := fun world call =>
  match call.name with
  | .cfn "narrow" => { result := 0x1FF, bytesOut := [] }
  | _ => oracle world call

/-- The context of Core's calls. -/
def coreCtx : Ctx := { width := .w64, env := fun _ _ _ => none, oracle := answers }

/-- A memory with one writable region, `[0x1000, 0x2000)`, holding the encodings of `placed`
values at their addresses. -/
def memory (placed : List (Ty × Nat × Val)) : Memory :=
  placed.foldl (fun mem (ty, addr, v) => match ty.encode .w64 v with
    | some bytes => mem.writeBytes addr bytes
    | none => mem) { bytes := fun _ => 0, regions := [⟨0x1000, 0x1000, true⟩] }

/-- Whether the machine's call of the C entry that `CEntry.ofSig` makes for `sig` realises Core's
extern call at one call, as `Pending.CCall.Statement` says: both answer, and the machine's
outcome, cut to the bytes of the result, represents Core's. -/
def realisesAt (sym : String) (sig : Sig) (vals : List Val) (words : List Nat) (mem : Memory) :
    Bool :=
  match Convention.ofSig .w64 sig, CEntry.ofSig 0x5000 sym sig with
  | .ok conv, .ok entry =>
    let view := callView .w64 sig conv vals words mem
    match coreCtx.callExtern (.cfn sym) sig vals [],
        cCallMeaning answers entry [] (words.map (BitVec.ofNat 64)) mem with
    | some r, some raw =>
      let out : CallOutcome 64 := { raw with results := cutResults .w64 sig raw.results }
      view.represents && decide (raw.world = r.world) &&
        resultRepresents .w64 conv.result sig.result r.result words (out.results.map (·.toNat))
          out.mem &&
        finalsRepresent .w64 out.mem sig.params view.spans r.finals &&
        out.mem.regions == mem.regions &&
        (List.range 0x3000).all fun a =>
          decide (0x2000 ≤ a) || view.spans.any (fun s => s.exclusive && s.contains a) ||
            out.mem.bytes a == mem.bytes a
    | _, _ => false
  | _, _ => false

/-- The arguments of `mix` in memory: the target of `p` at `0x1100`, the array at `0x1200` and the
hidden result at `0x1300`. -/
def mixMemory : Memory := memory [(pairTy, 0x1100, mixArgs[0]!), (arrTy, 0x1200, mixArgs[1]!)]

-- `mix` writes through its exclusive reference and the hidden pointer.
#guard realisesAt "mix" mixSig mixArgs [0x1300, 0x1100, 0x1200, 5] mixMemory

/-- `two`'s slice, three bytes at `0x1100`. -/
def twoMemory : Memory := memory [(.arr .u8 3, 0x1100, twoArgs[0]!)]

-- `two` reads a byte slice and returns two words.
#guard realisesAt "two" twoSig twoArgs [0x1100, 3, 6] twoMemory

-- `narrow` is answered by a word wider than its result, which a caller reads cut to a byte.
#guard realisesAt "narrow" ⟨[.u64], .u8⟩ [.u64 7] [7] (memory [])

-- The check has teeth: a call at the wrong number of words is not realised.
#guard !realisesAt "two" twoSig twoArgs [0x1100, 3] twoMemory

end Millipede.Link.Tests.CCallRealises
