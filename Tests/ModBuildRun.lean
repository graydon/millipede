module

public import Tests.ModSrcs
public import Examples.Httpd.Decimal
public import Millipede.Object.ModuleC
meta import Tests.ModSrcs
meta import Examples.Httpd.Decimal
meta import Millipede.Object.ModuleC

@[expose] public section

/-!
# Programs whose modules `Mod.build` compiles alone, for the system linker

The three modules of `Tests.Sep.C`, which `#mp_mod_srcs` writes in Tests/ModSrcs.lean, compile
alone by `Mod.build`, each against the signatures of the modules before it, and `sepObj` is their
object for the system linker. `B` and the root `C` call `A`'s functions, and `C` calls `A`'s `sum2`
with a view of some of an array's cells, which the slice's length word lends.

The program `pDec` reaches three modules of the HTTP server: `OutBuf`, `Lib.Slice` and `Decimal`,
whose `putDec` calls `Slice.reverse` on a view of part of its digit buffer and `OutBuf.put` with a
slice of it. Its root makes an output buffer with `OutBuf.new`, whose 528-byte result comes back
through the result pointer, appends the digits of 907, and calls the C function `c_dec` of
Tests/cext/moddec.c, which calls `new`, `putDec`, `reverse` and `put` by their C names on its own
locals and checks the buffer's bytes. `decObj` is the object of the four modules, each compiled
alone. scripts/check/modbuild-check.sh links both objects, runs them and checks their exit
statuses: `Sep.C.expected` for `sepObj`, and `3 + 46 = 49` for `decObj` when every call reads and
writes its caller's memory as its signature records.
-/

namespace Millipede.Tests.ModBuildRun

open Millipede Httpd

set_option mp.autoSafe false

/-- The C function of Tests/cext/moddec.c, which calls the server's buffer functions on its own
locals and returns 40 plus the buffer's length when the bytes are right. -/
mp extern c "c_dec" cDec (x : UInt64) : UInt64
  cost 4000
  stack 2048

mp extern noreturn "exit" decExit (code : UInt64) : UInt64

/-- The root starts at 0. -/
mp def dInit : UInt64 := 0

/-- Exits with the length of a buffer holding the digits of 907 plus what `c_dec` returns. -/
mp def dStep (r : &mut UInt64) : Unit := do
  let mut o : OutBuf 512 := OutBuf.new
  OutBuf.putDec (&mut o) 907
  let c := cDec 0
  let _x := decExit (o.len +% c)
  ()

mp program pDec (root : UInt64) init dInit step dStep

/-- info: declared the sources of 4 modules of `Millipede.Tests.ModBuildRun.pDec` and `Millipede.Tests.ModBuildRun.pDec.modSrcs_resolved`; a function of the library has a type that is not built, so there is no `Millipede.Tests.ModBuildRun.pDec.modSrcs_built` -/
#guard_msgs in
#mp_mod_srcs Millipede.Tests.ModBuildRun.pDec

/-- The object of the modules of `Tests.Sep.C`, each compiled alone. -/
def sepObj : Except String Compile.SysObject := do
  Mod.objectC (Mod.x64TgtC {}) (← Mod.buildAll {} Sep.C.prog.modSrcs)

/-- The object of the modules of `pDec`, each compiled alone, with the root module declaring the C
function `c_dec`, which `#mp_mod_srcs` leaves to the caller. -/
def decObj : Except String Compile.SysObject := do
  let ms := pDec.modSrcs.map fun m => if m.root.isSome then { m with cImports := pDec.cExts } else m
  Mod.objectC (Mod.x64TgtC {}) (← Mod.buildAll {} ms)

#guard sepObj.toBool
#guard decObj.toBool

-- The server's first eight modules compile alone, the input buffer's exports zeroing the padding
-- after its last field. `scan` takes a copy of a byte class, a sum whose padding depends on the
-- variant, which it only reads, so the copy keeps its caller's bytes; `fill` writes its copy of the
-- input buffer. The ninth module, `Headers`, is refused: two copies of its functions take a seventh
-- argument word, and the convention passes six in registers.
/-- The flags of parameter `j` of export `n` of module number `i` of the server: whether its type
has no padding and whether the body never writes it. -/
def copyFlags (i : Nat) (n : String) (j : Nat) : Option (Bool × Bool) :=
  match Httpd.httpd.modSrcs[i]? with
  | none => none
  | some m => (m.own.get? n).map fun (g : FnDef) =>
    (referentPadFree (g.params.getD j .unit), g.body.noWrite j)
#guard copyFlags 4 "Httpd.scan$1024" 1 = some (false, true)
#guard copyFlags 3 "Httpd.InBuf.fill$1024" 0 = some (false, false)
#guard (Mod.buildAll {} (Httpd.httpd.modSrcs.take 8)).toBool
#guard match Mod.buildAll {} (Httpd.httpd.modSrcs.take 9) with
  | .error e => (e.splitOn "module Examples.Httpd.Headers: under the calling convention").length > 1
  | .ok _ => false

end Millipede.Tests.ModBuildRun
