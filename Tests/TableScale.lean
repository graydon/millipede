module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests for the cost of the kernel's check of a program's library

`mp program` proves the names of its library distinct, `p.lib_distinct`, from which the program's
call sites are coherent with the library's table. The kernel checks the names from their code
points, at a cost that grows with the length of the names and with one comparison of numbers per
pair of names. This suite elaborates a chain of 40 functions with names of about sixty characters,
one of them with a character outside ASCII, under a heartbeat limit that a check comparing the names
as strings exceeds, because the kernel compares two strings by decoding their bytes. It also checks
that the certificate rejects a repeated name, in any position, and accepts distinct names in any
order, and that a list of code points spells its string.
-/

namespace Millipede.Tests.TableScale.AModuleNameOfSomeLength

open Millipede

set_option mp.autoSafe false
set_option mp.normalForm false
set_option Elab.async false

-- the certificate rejects a repeated name, also apart, accepts names in any order, rejects a
-- surrogate, and spells a string
example : codesDistinct [[104, 105], [104, 105]] = false := by decide
example : codesDistinct [[104, 105], [106], [104, 105]] = false := by decide
example : codesDistinct [[105], [104]] = true := by decide
example : codesDistinct [[104], [105, 104]] = true := by decide
example : codesDistinct [[0xd800]] = false := by decide
example : String.ofCodes [104, 0x3b1] = "hα" := rfl

/-- The first function of the chain, whose name has a character outside ASCII. -/
mp def handleRequestPartα (x : UInt64) : UInt64 := x +% 1
mp def handleRequestPart1 (x : UInt64) : UInt64 := handleRequestPartα x +% 1
mp def handleRequestPart2 (x : UInt64) : UInt64 := handleRequestPart1 x +% 2
mp def handleRequestPart3 (x : UInt64) : UInt64 := handleRequestPart2 x +% 3
mp def handleRequestPart4 (x : UInt64) : UInt64 := handleRequestPart3 x +% 4
mp def handleRequestPart5 (x : UInt64) : UInt64 := handleRequestPart4 x +% 5
mp def handleRequestPart6 (x : UInt64) : UInt64 := handleRequestPart5 x +% 6
mp def handleRequestPart7 (x : UInt64) : UInt64 := handleRequestPart6 x +% 7
mp def handleRequestPart8 (x : UInt64) : UInt64 := handleRequestPart7 x +% 8
mp def handleRequestPart9 (x : UInt64) : UInt64 := handleRequestPart8 x +% 9
mp def handleRequestPart10 (x : UInt64) : UInt64 := handleRequestPart9 x +% 10
mp def handleRequestPart11 (x : UInt64) : UInt64 := handleRequestPart10 x +% 11
mp def handleRequestPart12 (x : UInt64) : UInt64 := handleRequestPart11 x +% 12
mp def handleRequestPart13 (x : UInt64) : UInt64 := handleRequestPart12 x +% 13
mp def handleRequestPart14 (x : UInt64) : UInt64 := handleRequestPart13 x +% 14
mp def handleRequestPart15 (x : UInt64) : UInt64 := handleRequestPart14 x +% 15
mp def handleRequestPart16 (x : UInt64) : UInt64 := handleRequestPart15 x +% 16
mp def handleRequestPart17 (x : UInt64) : UInt64 := handleRequestPart16 x +% 17
mp def handleRequestPart18 (x : UInt64) : UInt64 := handleRequestPart17 x +% 18
mp def handleRequestPart19 (x : UInt64) : UInt64 := handleRequestPart18 x +% 19
mp def handleRequestPart20 (x : UInt64) : UInt64 := handleRequestPart19 x +% 20
mp def handleRequestPart21 (x : UInt64) : UInt64 := handleRequestPart20 x +% 21
mp def handleRequestPart22 (x : UInt64) : UInt64 := handleRequestPart21 x +% 22
mp def handleRequestPart23 (x : UInt64) : UInt64 := handleRequestPart22 x +% 23
mp def handleRequestPart24 (x : UInt64) : UInt64 := handleRequestPart23 x +% 24
mp def handleRequestPart25 (x : UInt64) : UInt64 := handleRequestPart24 x +% 25
mp def handleRequestPart26 (x : UInt64) : UInt64 := handleRequestPart25 x +% 26
mp def handleRequestPart27 (x : UInt64) : UInt64 := handleRequestPart26 x +% 27
mp def handleRequestPart28 (x : UInt64) : UInt64 := handleRequestPart27 x +% 28
mp def handleRequestPart29 (x : UInt64) : UInt64 := handleRequestPart28 x +% 29
mp def handleRequestPart30 (x : UInt64) : UInt64 := handleRequestPart29 x +% 30
mp def handleRequestPart31 (x : UInt64) : UInt64 := handleRequestPart30 x +% 31
mp def handleRequestPart32 (x : UInt64) : UInt64 := handleRequestPart31 x +% 32
mp def handleRequestPart33 (x : UInt64) : UInt64 := handleRequestPart32 x +% 33
mp def handleRequestPart34 (x : UInt64) : UInt64 := handleRequestPart33 x +% 34
mp def handleRequestPart35 (x : UInt64) : UInt64 := handleRequestPart34 x +% 35
mp def handleRequestPart36 (x : UInt64) : UInt64 := handleRequestPart35 x +% 36
mp def handleRequestPart37 (x : UInt64) : UInt64 := handleRequestPart36 x +% 37
mp def handleRequestPart38 (x : UInt64) : UInt64 := handleRequestPart37 x +% 38
mp def handleRequestPart39 (x : UInt64) : UInt64 := handleRequestPart38 x +% 39

mp def chainInit : UInt64 := 0
mp def chainStep (s : &mut UInt64) : Unit := do
  s := handleRequestPart39 s

-- The library, its proofs and the bundle for the frontend are made within the limit, which the
-- check is far below and a check by string comparison exceeds.
set_option maxHeartbeats 4000 in
mp program chainProg (root : UInt64) init chainInit step chainStep

#guard chainProg.compLib.T.length = 41
#check (chainProg.lib_distinct : chainProg.libProg.lib.closure.table.Distinct)
#check (chainProg.compLib : Compile.Lib chainProg)

end Millipede.Tests.TableScale.AModuleNameOfSomeLength
