module

public import Millipede.Meta.MpDef
public import Millipede.Meta.Report
public import Millipede.Top.Ledger
public import Millipede.Object.ElfRel.Objects
public import Millipede.Top.Modules
public import Millipede.Top.BuildOne
public import Millipede.Top.ModFront
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.Report
meta import Millipede.Top.Ledger
meta import Millipede.Object.ElfRel.Objects
meta import Millipede.Top.Modules
meta import Millipede.Top.BuildOne
meta import Millipede.Top.ModFront

@[expose] public section

/-!
# C externs

`mp extern c` declares a C function. The program `pMem` calls `memchr` with a declared cost and
stack, `pZero` calls the same function declared with no stack use, and `pLen` calls `strlen`,
which declares neither. The suite checks the errors of the declaration, the stack bound of each
program, the declared cost of a C event, the report and the ledger, and that the compiler refuses
a program that calls a C function.

Seeded bugs, checked by hand: when a C call adds no stack (`ExtSig.cStack` is `0`), the stack
bound of `pMem` equals that of `pZero` and the `#guard` on it fails; when the report prints
`stackBytes` whatever the C functions declare, the `#guard_msgs` on the report of `pLen` fails.
-/

namespace Millipede.Tests.CExtern

open Millipede

set_option mp.autoSafe false

mp extern c "memchr" cMemchr (s : &[U8]) (c : UInt64) : UInt64
  cost 40 + s.len
  stack 64

mp extern c "memchr0" cMemchr0 (s : &[U8]) (c : UInt64) : UInt64
  cost 40 + s.len
  stack 0

mp extern c "strlen" cStrlen (s : &[U8]) : UInt64

/-! ## The declaration's errors -/

/-- error: a C function takes at most 6 argument words, and `big` takes 7: a word parameter takes one and a buffer two, its address and its length -/
#guard_msgs in
mp extern c "big" big (a b c : &[U8]) (d : UInt64) : UInt64

/-- error: a C function returning two words declares a `UInt64` result, the first word, and a `&mut UInt64` parameter, which receives the second -/
#guard_msgs in
mp extern c "pair" pair (a : UInt64) : (UInt64 × UInt64)

/-- error: a C function returns one or two `UInt64` words -/
#guard_msgs in
mp extern c "triple" triple (a : UInt64) : (UInt64 × UInt64 × UInt64)

/-- error: only a C function (`mp extern c`) declares a `cost` or a `stack` -/
#guard_msgs in
mp extern "getpid" sysPid (a : UInt64) : UInt64
  stack 8

/-- error: the cost may use the length of a buffer that the function reads (`Bytes` or `&[U8]`), and `d` is not one -/
#guard_msgs in
mp extern c "fill" cFill (d : &mut [U8]) (c : UInt64) : UInt64
  cost 10 + d.len

/-- error: the cost is written over the word parameters and the lengths `s.len` of the buffers the function reads, and `n` is neither -/
#guard_msgs in
mp extern c "bad" cBad (s : &[U8]) : UInt64
  cost 10 * n

/-- error: "write" is a system call that the compiler translates, so a C function cannot have this symbol -/
#guard_msgs in
mp extern c "write" cWrite (fd : UInt64) (s : &[U8]) : UInt64

/-- error: the extern `Millipede.Tests.CExtern.cMemchr` declares the symbol "memchr" with other assumptions (C function, cost or stack) -/
#guard_msgs in
mp extern c "memchr" cMemchr2 (s : &[U8]) (c : UInt64) : UInt64
  cost 4

/-! ## Programs -/

mp def mInit : Arr UInt8 4 := #v[1, 2, 3, 4]

mp def mStep (a : &mut Arr UInt8 4) : Unit :=
  let _n := cMemchr (&a[0...<4]) 3
  ()

mp def zStep (a : &mut Arr UInt8 4) : Unit :=
  let _n := cMemchr0 (&a[0...<4]) 3
  ()

mp def lStep (a : &mut Arr UInt8 4) : Unit :=
  let _n := cStrlen (&a[0...<4])
  ()

mp program pMem (root : Arr UInt8 4) init mInit step mStep
mp program pZero (root : Arr UInt8 4) init mInit step zStep
mp program pLen (root : Arr UInt8 4) init mInit step lStep

/-! ## The stack bound

A call of `memchr` adds its declared 64 bytes to the bound, a call of the same function declared
with no stack use adds one word for the return address that `call` pushes, and `strlen` leaves the
program without a bound. -/

#guard pMem.stackBound X64.frameModel = some (pZero.stackOwn X64.frameModel + 56)
#guard pLen.stackBound X64.frameModel = none
#guard pMem.cExts = [("memchr", { cost := some (.add (.const 40) (.len 0 "s")), stack := some 64 })]

/-! ## The declared cost

The program's kernel table charges a `memchr` event 40 plus the length of the buffer it reads,
and has no bound for `strlen`. -/

/-- A `memchr` event that searched four bytes. -/
def memEvent : Event := ⟨"memchr", [3], [[1, 2, 3, 4]], 2, []⟩

#guard (pMem.sysCost .std).event memEvent = 44
#guard (pMem.sysCost .std).Bounded "write"
#guard !(pLen.sysCost .std).Bounded "strlen"

example : (pMem.sysCost .std).event memEvent = 44 := by decide

/-! ## Compiling C calls

`compile` makes an executable with Millipede's own linker, which resolves no symbol outside the
program, so it refuses a call of a C function. `Compile.objectC` compiles the program to a
relocatable object instead. The program `pC` counts the bytes equal to 3 in its root with
`c_count` and adds 39 with `c_add`, which gives 42. It passes the sum to `c_pair`, a C function
that returns a struct of two words, the sum doubled in `rax` and the sum in `rdx`, and it exits with
the first word less the second, which is 42 again. scripts/check/cext-check.sh links
its object with the C functions of Tests/cext/cext.c by the system linker and checks the exit
status.

Seeded bug, checked by hand: with the argument registers of a C call in the order `rsi rdi`, the
program's call of `c_count` faults and scripts/check/cext-check.sh fails. With the two words of
`c_pair`'s struct swapped in Tests/cext/cext.c, which is what a selection that read `rax` and `rdx`
the wrong way round would see, the program exits with 214 and the check fails. -/

/-- info: "module main: a call of a C function that the module does not declare or that Millipede's linker would have to resolve" -/
#guard_msgs in
#eval match Mod.buildOne {} pMem x64Linux with
  | .ok _ => "compiled"
  | .error e => e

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

mp def cStep (a : &mut Arr UInt8 4) : Unit := do
  let n := cCount (&a[0...<4]) 3
  let v := cAdd n 39
  let mut hi : UInt64 := 0
  let lo := cPair v (&mut hi)
  let _x := cxExit (lo - hi)
  ()

mp program pC (root : Arr UInt8 4) init cInit step cStep

/-- The undefined symbols of `pC`'s object are its two C functions. -/
def undefsC : List String :=
  match Compile.objLinkC pC with
  | .ok (obj, _) => ElfRel.undefs obj
  | .error _ => []

#guard undefsC = ["c_count", "c_add", "c_pair"]
#guard (Compile.objectC pC).isOk

/-- The compile checks each C call against the program's declarations with `cCallsOk`, so `pC`
compiled against no declarations or against a declaration of `c_add` with a different stack is
refused, and `pC` declares a cost and a stack for each of its C functions, as `objLinkC_sound`
asks. -/
def pCAgainst (exts : List (String × CExt)) : Bool :=
  (Compile.objLinkCands Thunk.get {} exts (Compile.front {} pC x64Linux).cands).isOk

#guard pCAgainst pC.cExts
#guard !pCAgainst []
#guard !pCAgainst (pC.cExts.map fun x => if x.1 == "c_add" then (x.1, { x.2 with stack := some 8 }) else x)
#guard Comp.X64.cDeclared pC.cExts

/-- The relocation types that the object of `pC` writes for its references to undefined symbols,
read from the `r_info` word of each relocation entry. Each is `R_X86_64_PLT32`, as the psABI asks
of a call of a function the object does not define. Seeded bug, checked by hand: with `x64`'s
`relTypeUndef` set to its `relType`, the list holds `R_X86_64_PC32` and the guard fails. -/
def undefTypesC : List Nat :=
  match Compile.objLinkC pC with
  | .ok (obj, _) =>
    (obj.relocs.filter (fun r => (ElfRel.undefs obj).contains r.sym)).map fun r =>
      (ElfRel.relaEnt ElfRel.x64 obj r).getD 1 0 % 2 ^ 32
  | .error _ => []

#guard !undefTypesC.isEmpty && undefTypesC.all (· == ElfRel.R_X86_64_PLT32)

/-! ## The driver's object of a unit

`lake exe mpc --object` compiles a unit whose program calls C functions to the object of
`Compile.objectC`. The unit records the C functions with their declared cost and stack, which the
ledger's facts compute with each callee of the program's table visited once. Seeded bug, checked by
hand: with `objStackText` naming the C functions that declare a stack, the last two guards
fail. -/

/-- The C functions of `pC` with their declarations, in the order of their calls. -/
def cExtsC : List (String × CExt) :=
  [("c_count", { cost := some (.add (.const 10) (.mul (.const 4) (.len 0 "s"))), stack := some 16 }),
   ("c_add", { cost := some (.const 10), stack := some 16 }),
   ("c_pair", { cost := some (.const 10), stack := some 16 })]

#guard pC.cExtsT pC.compLib.T == cExtsC && pC.cExts == cExtsC
#guard (Ledger.Facts.ofT pC.compLib.T pC x64Linux).cExts == cExtsC

/-- The unit of `pC` for x64 without Core passes, as `#mp_emit` writes it. -/
def unitC : CompUnit :=
  { name := "pC", desc := "calls c_count, c_add and c_pair", safeThm := "", widths := [64], narrow := "",
    externs := pC.externs, cExts := pC.cExts, mainData := pC.mainData, opt := Opt.Config.none,
    secs := [{ target := x64Linux.name, stack := 0, cost0 := 0, cost1 := 0,
               code := (Compile.front { opt := Opt.Config.none } pC x64Linux).force }] }

-- The unit file keeps the declared costs, and the unit compiles to `objectC`'s object.
#guard UnitFile.readBytes (UnitFile.writeBytes unitC) == .ok unitC
#guard match unitC.objectC id { opt := Opt.Config.none }, Compile.objectC pC { opt := Opt.Config.none } with
  | .ok a, .ok b => a.bytes.data == b.bytes.data && a.entry == b.entry && a.stack == b.stack
  | _, _ => false

-- A C function without a declared stack leaves the stack to the system linker's default, and
-- the driver names it.
#guard objStackText [("f", {}), ("g", { stack := some 8 })] 96 ==
  "no bound: the object relies on the system linker's default stack, because f declares no stack"
#guard objStackText cExtsC 96 == "at most 96 bytes"

/-! ## Modules

Millipede's linker resolves no C function, so a module compiled for it refuses every call of a C
function, whether the C function declares a stack of 64 bytes, a stack of 0 bytes or no stack. -/

/-- info: ["module m: a call of a C function that the module does not declare or that Millipede's linker would have to resolve"] -/
#guard_msgs in
#eval ([pMem, pZero, pLen].map fun p =>
  match compileModular {} (fun _ => "m") "m" [] p x64Linux with
  | .ok _ => "compiled"
  | .error e => e).eraseDups

/-! ## Modules for the system linker

`Mod.build` compiles a module that calls C functions for the system linker, and `Mod.objectC`
writes compiled modules as one relocatable object whose undefined symbols are the C functions.
The module `lib` exports `libAdd`, which calls `c_add`, and the root module of `pC2` counts with
`c_count`, adds with `libAdd` and splits with `c_pair`, as `pC` does, so the linked program exits
with 42. scripts/check/cext-check.sh links the object with Tests/cext/cext.c by the system linker
and runs it, and `c_add` adds `rsp` modulo 16 at its entry to its sum, which is 0 only when the
caller's `call` was aligned as the C ABI requires.

Seeded bugs, checked by hand: when `Obj.append` leaves the section numbers of the appended
object's relocations unshifted, GNU ld refuses the object and the program that ld.lld links exits
with 254; when `c_add` reads `rsp` as if every caller were misaligned by one word, every program of
the check exits with 50. -/

mp def libAdd (a : UInt64) (b : UInt64) : UInt64 := cAdd a b

mp def stepMod (a : &mut Arr UInt8 4) : Unit := do
  let n := cCount (&a[0...<4]) 3
  let v := libAdd n 39
  let mut hi : UInt64 := 0
  let lo := cPair v (&mut hi)
  let _x := cxExit (lo - hi)
  ()

mp program pC2 (root : Arr UInt8 4) init cInit step stepMod

/-- `libAdd` as a Core function. -/
def libAddDef : FnDef :=
  ((Mod.coreDefs pC2).get? "Millipede.Tests.CExtern.libAdd").getD ⟨"", [], .unit, .atom (.lit ())⟩

/-- The module `lib`: `libAdd`, exported, which calls the C function `c_add`. -/
def modLib : ModSrc :=
  { name := "lib", own := [libAddDef], exports := [libAddDef.name], imports := [],
    cImports := pC2.cExts, root := none }

/-- The root module of `pC2`, which imports `libAdd`. -/
def modRoot : ModSrc :=
  { name := "root", own := (Mod.coreDefs pC2).filter (·.name != libAddDef.name), exports := [],
    imports := [libAddDef], cImports := pC2.cExts, root := some pC2 }

/-- The two modules compiled in order for the system linker, the root against `lib`'s signatures. -/
def outsC : Except String (List Mod.Out) := do
  let a ← Mod.build {} modLib fun _ => none
  let r ← Mod.build {} modRoot fun n => a.exports.find? (·.name == n)
  pure [a, r]

/-- The object of the two modules for the system linker. -/
def objC : Except String Compile.SysObject := do Mod.objectC (Mod.x64TgtC {}) (← outsC)

-- The stack that `lib` records for `libAdd` counts the 16 bytes that `c_add` declares, and the
-- root's entry function counts `libAdd`'s stack.
#guard match outsC with
  | .ok [a, r] => a.exports.map (fun (g : Mod.Sig) => (g.name, g.stack)) == [(libAddDef.name, 104)] &&
      r.exports.map (fun (g : Mod.Sig) => (g.name, g.stack)) == [(Mod.entrySym, 240)]
  | _ => false
#guard match objC with
  | .ok o => o.entry == Mod.entrySym && o.stack == 240
  | .error _ => false
-- Millipede's linker refuses the modules, because it resolves no C function.
#guard match (do Mod.linkImage (Mod.x64Tgt {}) (← outsC)) with
  | .ok _ => false
  | .error _ => true
-- A module that calls a C function it does not declare is refused.
#guard (Mod.build {} { modLib with cImports := [] } fun _ => none) matches .error _
-- A module that declares a C function named like a selected function's symbol is refused, because
-- the object's renaming would turn a call of it into a call of the module's own function.
#guard (Mod.build {} { modLib with cImports := pC2.cExts ++
    [("mp_f0", { cost := some (.const 1), stack := some 8 })] } fun _ => none) matches .error _
#guard (Mod.build {} { modLib with cImports := pC2.cExts ++
    [("mp_g0", { cost := some (.const 1), stack := some 8 })] } fun _ => none) matches .ok _

/-! ## The instructions of a C call in a module's budget

The budget check of a module counts the instructions of each C call. A library module's view
fails the whole-program check `X64.alignOk`, because its functions return, so this test takes a
library view, `viewL`, whose function calls `c_add` and returns, and checks that the module
target's count of the call is the length of the block its selector gives. Under a cost model that
charges an extern call 6 instructions, the ticks of `libAdd` do not pay for the call of `c_add`, so
the bound that `lib` records for `libAdd` grows from 8 to 16 to cover the call's instructions.

Seeded bug, checked by hand: when `x64TgtC` counts on the whole-program platform `Compile.cPlat`,
both guards fail, because the count of the call is 0 and the recorded bound stays 8. -/

/-- A library function that calls `c_add` on its two slots and returns. -/
def fnL : Lin.Fn :=
  { name := "lib", frame := 2, ret := [.slot 0],
    code := [.ext "c_add" false 0 [.word (.slot 0), .word (.slot 1)] (some 16), .ret] }

/-- The view of a library module whose one function is `fnL`. -/
def viewL : Lin.Prog := { funs := [fnL], main := 0 }

#guard X64.alignOk viewL == false && Mod.alignOkMod viewL
#guard
  let ins := Lin.Instr.ext "c_add" false 0 [.word (.slot 0), .word (.slot 1)] (some 16)
  let T := Mod.x64TgtC {}
  match (T.selFast none viewL (Sel.ticksOf viewL) viewL.funs.toArray #[] #[]).instr viewL 0 0 fnL ins with
  | .ok (b, _) => (T.counts none).ins viewL 0 0 fnL ins == b.length && b.length > 0
  | .error _ => false

/-- `x64TgtC` with a cost model that charges an extern call 6 instructions. -/
def tgtExt6 : Mod.Tgt := { Mod.x64TgtC {} with costModel := { X64.costModel with ext := 6 } }

#guard match (do
    let s ← Mod.front {} modLib
    Mod.compileCalls tgtExt6 {} (Mod.cCallsOkFns modLib.cImports) s fun _ => none) with
  | .ok a => a.exports.map (fun (g : Mod.Sig) => g.pot) == [some 16]
  | .error _ => false

/-! ## The report and the ledger -/

/--
info: program Millipede.Tests.CExtern.pLen
  root            4 bytes (in main's data block)
  footprint       28 bytes (root + the larger of init's and step's values)
  main data       24 bytes (the entry function's data block)
  stack           unknown (a C function declares no stack)
  steps           init ≤ 142, each step ≤ 146 instructions (X64.costModel)
                  (a bound, not a measurement: the Core term's cost under the cost model X64.costModel, which compile checks the selected code against; on the oracle answering 0 the source semantics charges init 142, step 1 146)
  C functions     strlen (cost unbounded, stack unknown) (trusted, not proved)
                  work unbounded: no declared cost for strlen
                  stack unbounded: no declared stack for strlen
  code            not compiled: select: a call of the C function strlen, which only the system linker resolves, so the program compiles only to an object
safe for sizes of bits: none proved
functions (stack ≤ bytes under X64.frameModel; obligations; contract)
  Millipede.Tests.CExtern.lStep: stack x64 unknown; obligations open; contract none
-/
#guard_msgs (substring := true) in
#mp_report pLen

/--
info: program Millipede.Tests.CExtern.pMem
  root            4 bytes (in main's data block)
  footprint       28 bytes (root + the larger of init's and step's values)
  main data       24 bytes (the entry function's data block)
  stack           ≤ 440 bytes (p.stackOwn X64.frameModel)
  steps           init ≤ 142, each step ≤ 146 instructions (X64.costModel)
                  (a bound, not a measurement: the Core term's cost under the cost model X64.costModel, which compile checks the selected code against; on the oracle answering 0 the source semantics charges init 142, step 1 146)
  C functions     memchr (cost 40 + s.len, stack 64 bytes) (trusted, not proved)
                  each C call adds its declared cost to the step's work
-/
#guard_msgs (substring := true) in
#mp_report pMem

/-- Whether `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

#guard has (ledger "pMem" "memchr" pMem 0)
  "externs   : memchr (C function, cost 40 + s.len, stack 64 bytes)"
#guard !has (ledger "pMem" "memchr" pMem 0) "unbounded"
#guard has (ledger "pLen" "strlen" pLen 0) "has no stack bound"
#guard has (ledger "pLen" "strlen" pLen 0) "- Work unbounded: no declared cost for strlen."
#guard has (ledger "pLen" "strlen" pLen 0) "- Stack unbounded: no declared stack for strlen."

end Millipede.Tests.CExtern
