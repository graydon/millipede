module

public import Millipede.Meta.MpDef
public import Millipede.Top.BuildOne
public import Millipede.Meta.EmitUnit
public import Tests.Host
meta import Millipede.Meta.MpDef
meta import Millipede.Top.BuildOne
meta import Millipede.Meta.EmitUnit
meta import Tests.Host

@[expose] public section

/-!
# A program whose call sites share a name

Inside a generic definition, a call of a generic callee whose argument is a type variable has no
key for that argument in its site name, so the instances `first2 UInt8` and `first2 UInt64` both
call their instance of `first` under the name `first$_`. The two instances of `first` have
different terms, and a library holds one term per name, so `mp program` gives the program no
library. It says so in a message, and the frontend lowers each call at its site. The program
still compiles, and its image exits with the status that the source computes.

The seeded bug `lib-clash` makes the walk over closures accept a second call site of a name
without comparing its callee with the first. The library then holds one instance of `first` for
both names, its closure differs from the program's callees, and the kernel rejects the proof that
the library closes to them.
-/

namespace Millipede.Tests.LibClash

open Millipede

section
variable (T : Type) [Data T] [Data.Copy T] [Inhabited T]

/-- Ignores its first argument, whose type is the variable `T`. -/
mp def first (_a : T) (b : UInt64) : UInt64 := b +% 1

/-- Calls `first` at its own `T`, a site whose name has no key for `T`. -/
mp def first2 (a : T) (b : UInt64) : UInt64 := first a (b +% 1)
end

mp extern noreturn "exit" cExit (code : UInt64) : UInt64

mp def cInit : UInt64 := 0

/-- Calls both instances of `first2` and exits with the sum, `(4 + 2) + (5 + 2) = 13`. -/
mp def cStep (s : &mut UInt64) : Unit := do
  let x := first2 (3 : UInt8) 4
  let y := first2 (3 : UInt64) 5
  s := x +% y
  let _ := cExit s

/--
info: the program has no library: its call sites name two instances of a generic definition alike, or have a form the walk does not know, so the frontend lowers every call at its site
-/
#guard_msgs (info) in
mp program cProg (root : UInt64) init cInit step cStep

/--
info: the program has no library: its call sites name two instances of a generic definition alike, or have a form the walk does not know, so the frontend lowers every call at its site
-/
#guard_msgs (info) in
/-- The driver's entry of `cProg`, which tries the walk again and has no library either. -/
def cEntry : Entry := mp_entry% "libclash" "" cProg

#guard cEntry.lib.isNone

-- the program compiles, and its image exits with the source's status
#eval show IO Unit from do
  let .ok b := Mod.buildOne {} cProg x64Linux | throw (IO.userError "cProg is refused")
  let f := ".lake/test-libclash"
  IO.FS.writeBinFile f b
  IO.setAccessRights f { user := { read := true, write := true, execution := true } }
  let r ← Host.run .x64 f
  unless r.exitCode == 13 do throw (IO.userError s!"cProg exits with {r.exitCode}, not 13")

-- the seeded bug gives both names one term, which the kernel rejects
/-- error: the kernel rejected the generated theorem `Millipede.Tests.LibClash.cProgM.lib_closure` -/
#guard_msgs (error, drop info, substring := true) in
set_option mp.selftest.doMutant "lib-clash" in
mp program cProgM (root : UInt64) init cInit step cStep

end Millipede.Tests.LibClash
