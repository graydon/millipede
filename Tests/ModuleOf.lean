module

public import Millipede.Link.ModuleOf
meta import Millipede.Link.ModuleOf

@[expose] public section

/-!
# Tests for the imports of a contract module

An import enters a module's open semantics through `Export.imp`, which picks the contract's
argument words out of the Lin call's words, word `j` from the location `k + x64Args[j]`, and
charges the bound that the contract gives for the call's entry.
The suite uses an export `echo` whose meaning returns its second argument word and whose bound is
the sum of its argument words. A call of `echo` with argument words `[3, 99]`, in the Lin words of
locations 3 and 4 when no location is preserved and 4 and 5 when one is, returns 99 and costs 102.
An import that took the words from the locations without the preserved count returns 3 for the
second call, which the third check catches.

A caller need not pass an argument word that the callee does not read, and the import then takes
0 for it. The suite uses an export `skip` that returns its first argument word and does not read
it. A call of `skip` with the Lin word 3 at location 3 returns 0. An import that read every word
returns 3, which the check catches.

A module resolves each signature it was compiled against to the contract of that name among the
exports before it. The suite resolves the names `echo` and `skip` among both contracts. A resolver
that took the first contract whatever its name gives `echo` for `skip`, and the library's proof
that a resolved import carries its name then fails before this suite runs.

The answer of a call keeps the bytes of the callee's outcome only within the ranges lent to it,
and the bytes at entry everywhere else. The suite keeps an outcome whose bytes are all 5 over a
memory of zeros, for 8 bytes from address 16: bytes 16 and 23 are 5, and bytes 15 and 24 are 0. A
`keep` that kept the byte at the end of the range too gives 5 at byte 24, which the last check
catches.

An import's cost in the open semantics is its bound less the part `over` that the caller's budget
pays. The suite gives `echo` an `over` of 1, and the same call then costs 101.

A signature records what a caller's potential pays for the callee: its entry potential, at least
0, two moves of returned words in its return, and the moves of its returned words after the call
beyond one move per word, rounded up. A function returning two words records 16 with entry
potential -50 or 6, and 112 with 100. A signature that kept the negative potential would record
less for the first, which the checks catch.
-/

namespace Millipede.Tests.ModuleOf

open Millipede Millipede.Comp.X64

def echo : Export :=
  { name := "echo",
    sig := { args := 2, rets := 1, stack := 0, data := fun _ => [],
             cost := fun _ vs _ _ => vs.sum.toNat },
    mean := fun _ vs h w => { rets := [vs.getD 1 0], bytes := h, world := w } }

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ((echo.imp 0).mean oracle [0, 0, 0, 3, 99] h w).rets = [99] := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    (echo.imp 0).cost oracle [0, 0, 0, 3, 99] h w = 102 := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ((echo.imp 1).mean oracle [0, 0, 0, 0, 3, 99] h w).rets = [99] := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ({ echo with over := 1 }.imp 0).cost oracle [0, 0, 0, 3, 99] h w = 101 := rfl

def skip : Export :=
  { name := "skip",
    sig := { args := 2, rets := 1, stack := 0, data := fun _ => [],
             cost := fun _ _ _ _ => 0, reads := fun i => i != 0 },
    mean := fun _ vs h w => { rets := [vs.getD 0 0], bytes := h, world := w } }

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ((skip.imp 0).mean oracle [0, 0, 0, 3, 99] h w).rets = [0] := rfl

#guard (resolve [echo, skip] { (default : Mod.Sig) with name := "echo" }).name == "echo"
#guard (resolve [echo, skip] { (default : Mod.Sig) with name := "skip" }).name == "skip"

example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ [(16, 8)] fun _ => 0).bytes 16 = 5 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ [(16, 8)] fun _ => 0).bytes 23 = 5 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ [(16, 8)] fun _ => 0).bytes 15 = 0 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ [(16, 8)] fun _ => 0).bytes 24 = 0 := rfl

#guard Mod.sigPot 2 (-50) == 16
#guard Mod.sigPot 2 6 == 16
#guard Mod.sigPot 2 100 == 112

end Millipede.Tests.ModuleOf
