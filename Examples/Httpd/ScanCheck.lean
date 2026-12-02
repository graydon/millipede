module

public import Examples.Httpd.Bytes
public import Millipede.Target.X64.Select
meta import Examples.Httpd.Bytes
meta import Millipede.Target.X64.Select

@[expose] public section

/-!
# Runs of `scan` against its cost contract

`scan` searches a slice of 64 bytes, none of which is a CR, for a CR from `lo` to `hi`, so its
loop runs from `lo` up to `hi`. The run stays within the contract, a contract with the count of
a search of one byte is too small for it, and the static cost charges the whole slice. The checks
run the compiled semantics, so they live in this module rather than in a module of proofs.
-/

namespace Httpd

open Millipede

/-- 64 bytes `A`. -/
def costBuf : Slots UInt8 64 := Vector.replicate 64 (some 65)

/-- The steps of `scan` for a CR from `lo` to `hi` in `costBuf`, under `X64.costModel`. -/
def scanSteps (lo hi : UInt64) : Nat :=
  ((scan.exp 64 (by decide)).exec ⟨fun _ _ => ⟨0, [], 0⟩⟩ .nil X64.costModel .nil .copy
    (.cons true (.cons (Cls.byte 13) (.cons hi (.cons lo (.cons 64 (.cons costBuf .nil)))))) World.init).steps

#guard scanSteps 3 40 ≤ scanAt X64.costModel (40 - 3 + 2)
#guard !(scanSteps 3 40 ≤ scanAt X64.costModel 2)
#guard 10 * scanAt X64.costModel (5 - 3 + 2) < (scan.exp 64 (by decide)).cost X64.costModel .nil .copy

end Httpd
