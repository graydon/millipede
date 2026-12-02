module

public import Millipede.Meta.MpDef
public import Millipede.Meta.Report
public import Millipede.Top.Ledger
public import Millipede.Object.ElfRel.Objects
public import Millipede.Top.Modules
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.Report
meta import Millipede.Top.Ledger
meta import Millipede.Object.ElfRel.Objects
meta import Millipede.Top.Modules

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

#guard pMem.stackBound X64.frameModel = some (pZero.stackBytes X64.frameModel + 56)
#guard pMem.stackBound A64.frameModel = some (pZero.stackBytes A64.frameModel + 56)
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

/-- info: "select: a call of the C function memchr, which only the system linker resolves, so the program compiles only to an object" -/
#guard_msgs in
#eval match compile pMem x64Linux with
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
    externs := pC.externs, cExts := pC.cExts, memBytes := pC.memBytes, opt := Opt.Config.none,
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

A module refuses every call of a C function, because the link computes the stack bound from
frames and callees alone. It refuses the call whether the C function declares a stack of 64
bytes, a stack of 0 bytes or no stack.

Seeded bug, checked by hand: when the module check accepts a C call that declares a stack of 0
bytes, the module of `pZero` reaches instruction selection, which refuses it with another
message, and the `#guard_msgs` fails. -/

/-- info: ["module m: calls of C functions are compiled only in a whole program"] -/
#guard_msgs in
#eval ([pMem, pZero, pLen].map fun p =>
  match compileModular {} (fun _ => "m") "m" [] p x64Linux with
  | .ok _ => "compiled"
  | .error e => e).eraseDups

/-! ## The report and the ledger -/

/--
info: program Millipede.Tests.CExtern.pLen
  root            4 bytes (static storage)
  footprint       28 bytes (root + the larger of init's and step's values)
  data region     20 bytes
  stack           unknown (a C function declares no stack)
  steps           init ≤ 142, each step ≤ 146 instructions (X64.costModel)
                  (a bound, not a measurement: the Core term's cost under the cost model X64.costModel, which compile checks the selected code against; on the oracle answering 0 the source semantics charges init 142, step 1 146)
  C functions     strlen (cost unbounded, stack unknown) (trusted, not proved)
                  work unbounded: no declared cost for strlen
                  stack unbounded: no declared stack for strlen
  code            not compiled: select: a call of the C function strlen, which only the system linker resolves, so the program compiles only to an object
  arm64           stack unknown (a C function declares no stack), each step ≤ 137 instructions (A64.costModel); code not compiled: select: a call of the C function strlen: calls of C functions are compiled only for x64
safe for sizes of bits: none proved
functions (stack ≤ bytes under X64.frameModel / A64.frameModel, per target; obligations; contract)
  Millipede.Tests.CExtern.lStep: stack x64 unknown, arm64 unknown; obligations open; contract none
-/
#guard_msgs (substring := true) in
#mp_report pLen

/--
info: program Millipede.Tests.CExtern.pMem
  root            4 bytes (static storage)
  footprint       28 bytes (root + the larger of init's and step's values)
  data region     20 bytes
  stack           ≤ 368 bytes (p.stackBytes X64.frameModel)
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
