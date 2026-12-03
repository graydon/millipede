module

public import Millipede.Link.ModuleOf
meta import Millipede.Link.ModuleOf

@[expose] public section

/-!
# Tests for the imports of a contract module

An import enters a module's open semantics through `Export.imp`, which picks the contract's
argument words out of the Lin call's words, word `j` from the location `k + x64Args[j]`, reads the
callee's region base where its contract does and charges the bound that the contract gives for the
call's entry.
The suite uses an export `echo` whose meaning returns its region base and whose bound grows with
its argument words and its base, and an export `keep` that takes its base in `r15`. A call of
`echo` with the caller's base 7 and argument words `[3, 99]`, in the Lin words of locations 3 and 4
when no location is preserved and 4 and 5 when one is, returns 99 and costs 101, and a call
of `keep` returns the caller's base. An import that passed the caller's base in place of the
argument word returns 7 and costs 9, which the first two checks catch.

A caller need not pass an argument word that the callee does not read, and the import then takes
the caller's base for it. The suite uses an export `skip` that returns its first argument word and
does not read it. A call of `skip` with the caller's base 7 and the Lin word 3 at location 3
returns 7. An import that read every word returns 3, which the check catches.

A module resolves each signature it was compiled against to the contract of that name among the
exports before it. The suite resolves the names `echo` and `keep` among both contracts. A resolver
that took the first contract whatever its name gives `echo` for `keep`, and the library's proof
that a resolved import carries its name then fails before this suite runs.

The answer of a module's export keeps the bytes of the open call only within the export's memory
need from its region base, and the bytes at entry everywhere else. The suite keeps an outcome whose
bytes are all 5 over a memory of zeros, for 8 bytes from base 16: bytes 16 and 23 are 5, and bytes
15 and 24 are 0. A `keep` that kept the byte at the end of the range too gives 5 at byte 24, which
the last check catches.

An import's cost in the open semantics is its bound less the part `over` that the caller's budget
pays. The suite gives `echo` an `over` of 1, and the same call then costs 100. An import that
charged the whole bound costs 101, which the check catches.

A signature records what a caller's potential pays for the callee: its entry potential, at least
0, two moves of returned words in its return, and the moves of its returned words after the call
beyond one move per word, rounded up. A function returning two words records 8 with entry
potential -50, as one whose ticks pay for its code, 16 with entry potential 6, and 104 with 100. A
signature that kept the negative potential gives -40 for the first, and one that left out the
moves in the return gives 8 for the second, which the checks catch.
-/

namespace Millipede.Tests.ModuleOf

open Millipede Millipede.Comp.X64

def echo : Export :=
  { name := "echo",
    sig := { args := 2, rets := 1, stack := 0, memNeed := 0, data := fun _ => [],
             cost := fun _ b vs _ _ => vs.length + b.toNat, base := .arg 1 },
    mean := fun _ b _ h w => { rets := [b], bytes := h, world := w } }

def keep : Export :=
  { name := "keep",
    sig := { args := 1, rets := 1, stack := 0, memNeed := 0, data := fun _ => [],
             cost := fun _ _ _ _ _ => 0, base := .r15 },
    mean := fun _ b _ h w => { rets := [b], bytes := h, world := w } }

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ((echo.imp 0).mean oracle 7 [0, 0, 0, 3, 99] h w).rets = [99] := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    (echo.imp 0).cost oracle 7 [0, 0, 0, 3, 99] h w = 101 := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    (echo.imp 1).cost oracle 7 [0, 0, 0, 0, 3, 99] h w = 101 := rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) : ((keep.imp 0).mean oracle 7 [0, 0, 0, 3] h w).rets = [7] :=
  rfl

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ({ echo with over := 1 }.imp 0).cost oracle 7 [0, 0, 0, 3, 99] h w = 100 := rfl

def skip : Export :=
  { name := "skip",
    sig := { args := 2, rets := 1, stack := 0, memNeed := 0, data := fun _ => [],
             cost := fun _ _ _ _ _ => 0, base := .arg 1, reads := fun i => i != 0 },
    mean := fun _ _ vs h w => { rets := [vs.getD 0 0], bytes := h, world := w } }

example (oracle : Oracle) (h : Flat.Heap) (w : World) :
    ((skip.imp 0).mean oracle 7 [0, 0, 0, 3, 99] h w).rets = [7] := rfl

#guard (resolve [echo, keep] { (default : Mod.Sig) with name := "echo" }).name == "echo"
#guard (resolve [echo, keep] { (default : Mod.Sig) with name := "keep" }).name == "keep"

example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ 16 8 fun _ => 0).bytes 16 = 5 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ 16 8 fun _ => 0).bytes 23 = 5 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ 16 8 fun _ => 0).bytes 15 = 0 := rfl
example (w : World) : (Outcome.keep ⟨[], fun _ => 5, w⟩ 16 8 fun _ => 0).bytes 24 = 0 := rfl

#guard Mod.sigPot 2 (-50) == 16
#guard Mod.sigPot 2 6 == 16
#guard Mod.sigPot 2 100 == 112

end Millipede.Tests.ModuleOf
