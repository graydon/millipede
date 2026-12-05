module

public import Tests.ModSrcL
meta import Tests.ModSrcL

@[expose] public section

/-!
# C interop of compiled modules

`Mod.build` compiles a module that calls C functions, and `Mod.object` writes each compiled module as
a relocatable ELF object that the system linker links with C code. The root program `pC` calls the
C functions `c_count`, `c_add` and `c_pair` of Tests/cinterop/helper.c, and its module's object
leaves their symbols undefined. Module A of `Tests.Sep.C` and module `lib` of Tests/ModSrcL.lean
export `mix`, which takes a word, `sum2`, which takes a slice, and `bump`, which takes a `&mut`
word, and the C program Tests/cinterop/main.c calls them through their C names.
scripts/check/cinterop-check.sh links and runs both programs.
-/

namespace Millipede.Tests.CInterop

open Millipede

set_option mp.autoSafe false

mp extern c "c_add" cAdd (a : UInt64) (b : UInt64) : UInt64
  cost 10
  stack 16

mp extern c "c_count" cCount (s : &[U8]) (c : UInt64) : UInt64
  cost 10 + 4 * s.len
  stack 16

mp extern c "c_pair" cPair (a : UInt64) (hi : &mut UInt64) : UInt64
  cost 10
  stack 16

mp extern noreturn "exit" cxExit (code : UInt64) : UInt64

mp def cInit : Arr UInt8 4 := #v[3, 1, 3, 3]

/-- Counts the 3s of the root with `c_count`, giving 3, adds twice that to 36 with `c_add`, which also
adds `rsp` modulo 16 at its entry, and splits the sum 42 with `c_pair` into `2 * 42` and `42`, so the
program exits with `84 - 42 = 42` when every call passes its arguments as C expects them. -/
mp def cStep (a : &mut Arr UInt8 4) : Unit := do
  let n := cCount (&a[0...<4]) 3
  let v := cAdd n 36
  let mut hi : UInt64 := 0
  let lo := cPair v (&mut hi)
  let _x := cxExit (lo - hi)
  ()

mp program pC (root : Arr UInt8 4) init cInit step cStep

/-- The root module of `pC`, which declares its three C functions. -/
def srcRoot : ModSrcI := ModSrcI.ofProgram "croot" pC

-- The module declares the C functions that its program calls.
/-- info: ["c_count", "c_add", "c_pair"] -/
#guard_msgs in
#eval srcRoot.cImports.map (·.1)

/-- The objects of the root module of `pC`, of module A of `Tests.Sep.C` and of module `lib`. -/
def objects : Except String (List (String × ByteArray)) := do
  [srcRoot, Tests.ModSrcI.srcA, Tests.ModSrcL.srcLib].mapM fun m => do
    pure (m.name, ← Mod.object (← Mod.build {} m fun _ => none))

-- The objects are written for scripts/check/cinterop-check.sh.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok objs := objects | return false
  IO.FS.createDirAll ".lake/test-cinterop"
  for (n, bs) in objs do IO.FS.writeBinFile s!".lake/test-cinterop/{n}.o" bs
  return true

end Millipede.Tests.CInterop
