module

public import Millipede.Core.Sem
public import Millipede.Compile.CCall
meta import Millipede.Core.Sem
meta import Millipede.Compile.CCall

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

@[expose] public section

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
