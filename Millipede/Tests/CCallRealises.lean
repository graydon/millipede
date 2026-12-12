module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Compile.LowerCorrect
public import Millipede.Tests.CoreExtern
meta import Millipede.Target.X64.SelectCorrect
meta import Millipede.Compile.LowerCorrect
meta import Millipede.Tests.CoreExtern

/-!
# `Pending.CCall.Statement` on real calls

The conclusion of `Millipede.Link.Pending.CCall.Statement`, evaluated at calls of C functions:
Core's extern call and the x86-64 machine's one-step call of the C entry that `CEntry.ofSig` makes
from the same signature answer from the same oracle, and the machine's outcome, with its result
words cut to the bytes of the result, represents Core's result as `Lower.Represents` says. The
calls are those of `Tests/CoreExtern.lean`: `mix`, which passes two references and returns three
words through the hidden result pointer and writes an exclusive reference, `two`, which passes a
byte slice and returns two words, and `narrow`, whose answer has more bytes than its `UInt8`
result. Each check compares the events, the result words, the final values of the exclusive
references and every byte of memory outside the spans the call may write, and it fails when a
buffer's bytes land in the wrong order or the hidden pointer is not returned.
-/

@[expose] public section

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
  match Convention.ofSig .w64 sig, X64.CEntry.ofSig 0x5000 sym sig with
  | .ok conv, .ok entry =>
    let view := callView .w64 sig conv vals words mem
    match coreCtx.callExtern (.cfn sym) sig vals [],
        X64.cCallMeaning answers entry [] (words.map (BitVec.ofNat 64)) mem with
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
