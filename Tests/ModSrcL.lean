module

public import Millipede.Top.ModFrontL
public import Tests.ModSrcI
public import Tests.RefExport
meta import Millipede.Top.ModFrontL
meta import Tests.ModSrcI
meta import Tests.RefExport

@[expose] public section

/-!
# Modules whose libraries are lowered by signature

`Mod.buildAll` compiles modules A, B and C of `Tests.Sep.C`, written by hand as `ModSrcI`s in
`Tests.ModSrcI`, with every call by signature and every own function compiled once at the convention
its types give. A exports the reference function `sum2`, and module C's step passes it a view of part
of an array. A second program of two modules exports `RefExport.bump`, whose `&mut` parameter is
updated in place, from module `lib` and calls it from the root of module `main`. A third program of
two modules exports `addVia`, whose body addresses its word parameter, so its entry code stores the
word to its own memory. The images are written to `.lake/test-modsrcl`, and scripts/check/modsrcl-check.sh runs each and checks its exit
status.
-/

namespace Millipede.Tests.ModSrcL

open Millipede Tests.Sep Tests.ModSrcI

set_option mp.autoSafe false

/-! ## The modules of `Tests.Sep.C` -/

/-- The outputs of modules A, B and C of `Tests.Sep.C` under options `o`. C's step passes a view of
part of an array to `A.sum2`, as the address of the view's first cell. -/
def outsL (o : Compile.Options) : Except String (List Mod.Out) :=
  Mod.buildAll o [srcA, srcB, srcC]

-- The number of exported symbols and of imports of each part.
/-- info: Except.ok [("Millipede.Tests.Sep.A.mix", 1, 0),
 ("Millipede.Tests.Sep.A.twist", 1, 1),
 ("Millipede.Tests.Sep.A.keep", 1, 0),
 ("Millipede.Tests.Sep.A.big", 1, 0),
 ("Millipede.Tests.Sep.A.extra", 1, 0),
 ("Millipede.Tests.Sep.A.sum2", 1, 0),
 ("Millipede.Tests.Sep.A.addN$3", 1, 0),
 ("Millipede.Tests.Sep.A.addN$5", 1, 0),
 ("Millipede.Tests.Sep.B.blend", 1, 3),
 ("Tests.Sep.C.Millipede.Tests.Sep.C.cStep", 1, 6),
 ("Tests.Sep.C", 1, 7)] -/
#guard_msgs in
#eval (outsL {}).map (·.map fun o => (o.name, o.exports.length, o.imports.length))

/-! ## The length of a view passed by signature

A view `a[0..2]` passed to a slice parameter by signature must follow its own length atom, because
the callee reads as many cells as that length word says. The seeded bug passes the length 3 with
a view of two cells, which the memory lowering refuses. -/

/-- The arguments `(len, &a[0..len'])` of a call of a function with a slice of four words, over the
local array `a`. -/
def viewArgs (len len' : UInt64) : RArgs [Ty.u64.arr 4] [Ty.usize, Ty.u64.view 4] [] :=
  .own (.lit len) (.shr (.range (.var .here) (.lit 0) (.lit len')) .nil)

#guard (viewArgs 2 2).lensOk none
#guard !(viewArgs 3 2).lensOk none

-- `sum2`'s signature records its slice and the length word before it, so C calls it as
-- `sum2(const uint64_t *s, size_t len)`.
#guard ((do
    let a ← Mod.build {} srcA
    pure (((a.flatMap fun (o : Mod.Out) => o.exports).find? fun (sg : Mod.Sig) => sg.name == "Millipede.Tests.Sep.A.sum2").map fun (sg : Mod.Sig) =>
      (sg.conv.kinds, sg.conv.sizes))) |>.toOption) ==
  some (some (([.word, .slice false], [0, 8]) : List ParamKind × List Nat))

/-! ## `bump` across two modules -/

/-- The signature of `bump`, which returns the final value of its `&mut` word. -/
abbrev bumpSig : FSig := ⟨[Ty.u64], Ty.unit.pair (Ty.tup [Ty.u64]), fun env => env.wf ∧ RefExport.bump.req env⟩

/-- The interface of `bump`: its word passed by reference and updated in place. -/
def bumpDecl : IfaceDecl :=
  { name := "Millipede.Tests.RefExport.bump", fsig := bumpSig, post := fun _ _ _ => True,
    conv := SigConv.ofModes (.mut .nil : RModes [Ty.u64] [Ty.u64]) Ty.unit,
    decl := ⟨"Millipede.Tests.RefExport.bump", 0⟩, ceil := 0, stackCeil := 4096 }

/-- `bump`'s interface with the split of its result. -/
def ifBump : IfaceConv := .ofRef bumpDecl (.mut .nil) rfl

/-- The module that exports `bump`. -/
def srcLib : ModSrcI where
  name := "lib"
  imports := []
  ownSigs := _
  own := (FLib.nil (importSigs := [])).cons "Millipede.Tests.RefExport.bump" bumpSig .nil RefExport.bump.lexp
  members := [{ conv := ifBump, mem := .here, ref? := some ⟨Ty.unit, _, .mut .nil, rfl⟩ }]
  root := none
  cImports := []
  decls := []

/-- Bumps the root by `bump` and exits with it once it reaches 20. -/
mp def mainStep (r : &mut UInt64) : Unit := do
  RefExport.bump (&mut r)
  if r == 20 then
    let _x := C.sepExit r
    ()
  else ()

/-- The root module, which calls `bump` by its interface from its step. -/
def srcMain : ModSrcI where
  name := "main"
  imports := [ifBump]
  ownSigs := _
  own := FLib.nil.cons "Millipede.Tests.ModSrcL.mainStep"
    ⟨[Ty.u64], Ty.unit.pair (Ty.tup [Ty.u64]), fun env => env.wf ∧ mainStep.req env⟩ (.cons .here .nil) mainStep.lexp
  members := [refMember "Millipede.Tests.ModSrcL.mainStep" (.mut .nil) .here]
  root := some ⟨Ty.u64, C.cInit.lexp.rename .nil,
    .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))⟩
  cImports := []
  decls := []

/-- The outputs of `lib` and `main`. -/
def outsBump : Except String (List Mod.Out) := Mod.buildAll {} [srcLib, srcMain]

/-! ## A reference member that addresses its word parameter

`addVia` takes a word `n` and a `&mut` word, and its body passes `&n` to `peekW`, so the body keeps
`n` in its own memory. Its convention still passes `n` as a word, as its modes give it
(`SigConv.ofModes`), and its entry code stores the word to the bytes where the body keeps `n`. -/

/-- The word that `x` refers to. -/
mp def peekW (x : &UInt64) : UInt64 := x

/-- Adds `n` to `r`, reading `n` through a reference. -/
mp def addVia (n : UInt64) (r : &mut UInt64) : Unit := do
  r := r +% peekW (&n)

/-- The signature of `addVia`. -/
abbrev addViaSig : FSig :=
  ⟨[Ty.u64, Ty.u64], Ty.unit.pair (Ty.tup [Ty.u64]), fun env => env.wf ∧ addVia.req env⟩

/-- The interface of `addVia`: `n` in a word and `r` by reference, updated in place. -/
def addViaDecl : IfaceDecl :=
  { name := "Millipede.Tests.ModSrcL.addVia", fsig := addViaSig, post := fun _ _ _ => True,
    conv := SigConv.ofModes (.mut (.own .nil) : RModes [Ty.u64, Ty.u64] [Ty.u64]) Ty.unit,
    decl := ⟨"Millipede.Tests.ModSrcL.addVia", 0⟩, ceil := 0, stackCeil := 4096 }

/-- `addVia`'s interface with the split of its result. -/
def ifAddVia : IfaceConv := .ofRef addViaDecl (.mut (.own .nil)) rfl

/-- The module that exports `addVia` and keeps `peekW` to itself. -/
def srcVia : ModSrcI where
  name := "via"
  imports := []
  ownSigs := _
  own := ((FLib.nil (importSigs := [])).cons "Millipede.Tests.ModSrcL.peekW"
      ⟨[Ty.u64], Ty.u64.pair (Ty.tup []), fun env => env.wf ∧ peekW.req env⟩ .nil peekW.lexp).cons
    "Millipede.Tests.ModSrcL.addVia" addViaSig (.cons .here .nil) addVia.lexp
  members := [{ conv := ifAddVia, mem := .here, ref? := some ⟨Ty.unit, _, .mut (.own .nil), rfl⟩ },
    refMember "Millipede.Tests.ModSrcL.peekW" (.shr .nil) (.there .here)]
  root := none
  cImports := []
  decls := []

/-- Adds 2 to the root by `addVia` and exits with it once it reaches 20. -/
mp def viaStep (r : &mut UInt64) : Unit := do
  addVia 2 (&mut r)
  if r == 20 then
    let _x := C.sepExit r
    ()
  else ()

/-- The root module, which calls `addVia` by its interface from its step. -/
def srcViaMain : ModSrcI where
  name := "viaMain"
  imports := [ifAddVia]
  ownSigs := _
  own := FLib.nil.cons "Millipede.Tests.ModSrcL.viaStep"
    ⟨[Ty.u64], Ty.unit.pair (Ty.tup [Ty.u64]), fun env => env.wf ∧ viaStep.req env⟩ (.cons .here .nil) viaStep.lexp
  members := [refMember "Millipede.Tests.ModSrcL.viaStep" (.mut .nil) .here]
  root := some ⟨Ty.u64, C.cInit.lexp.rename .nil,
    .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))⟩
  cImports := []
  decls := []

/-- The outputs of `via` and `viaMain`. -/
def outsVia : Except String (List Mod.Out) := Mod.buildAll {} [srcVia, srcViaMain]

open Flat in
/-- A statement of the table form stores a frame slot from `FR` up to the function's own bytes. -/
def storesParam : Flat.Tab.Stmt → Bool
  | .seq a b | .ite _ a b | .while a _ b => storesParam a || storesParam b
  | .store _ (.slot b) _ (.slot r) => b == BP && FR ≤ r
  | _ => false

-- `addVia`'s body addresses `n`, its parameter number 1 counted from the last, which its
-- convention passes as a word
#guard !(addVia.lexp.wordParam 1)
#guard (SigConv.ofModes (.mut (.own .nil) : RModes [Ty.u64, Ty.u64] [Ty.u64]) Ty.unit).wordParam 1
-- so its function stores the arriving word to its own bytes at entry
#guard ((srcVia.parts.filterMap fun p => (Mod.frontOf p).toOption).findSome? fun s =>
  (s.fns.find? (·.name == "Millipede.Tests.ModSrcL.addVia")).map (storesParam ·.body)) == some true

/-! ## The images -/

-- The images are written for scripts/check/modsrcl-check.sh, each with the exit status it must give.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok sep := (outsL {}).bind (Mod.link (Mod.x64Tgt {})) | return false
  let .ok sepN := (outsL optNone).bind (Mod.link (Mod.x64Tgt optNone)) | return false
  let .ok bump := outsBump.bind (Mod.link (Mod.x64Tgt {})) | return false
  let .ok via := outsVia.bind (Mod.link (Mod.x64Tgt {})) | return false
  IO.FS.createDirAll ".lake/test-modsrcl"
  IO.FS.writeBinFile ".lake/test-modsrcl/sep" ⟨sep.toArray⟩
  IO.FS.writeBinFile ".lake/test-modsrcl/sepN" ⟨sepN.toArray⟩
  IO.FS.writeBinFile ".lake/test-modsrcl/bump" ⟨bump.toArray⟩
  IO.FS.writeBinFile ".lake/test-modsrcl/via" ⟨via.toArray⟩
  IO.FS.writeFile ".lake/test-modsrcl/expected" s!"sep {C.expected}\nsepN {C.expected}\nbump 20\nvia 20\n"
  return true

/-! ## Refusals -/

-- Without its reference shape `sum2` has the convention of its parameter and result types, which is
-- not the convention of its interface.
/-- info: Except.error "module Tests.Sep.A: the interface of Millipede.Tests.Sep.A.sum2 names another member or has another convention than its types give" -/
#guard_msgs in
#eval (Mod.build {} { srcA with members := srcA.members.map fun e => { e with ref? := none } }).map
  (·.map (·.name))

-- An interface of `mix` that passes its word by reference is not the convention of its types.
/-- info: Except.error "module Tests.Sep.A: the interface of Millipede.Tests.Sep.A.mix names another member or has another convention than its types give" -/
#guard_msgs in
#eval (Mod.build {} (srcAMix (withConv ifMix { ifMix.decl.conv with kinds := [.ref true] }) rfl)).map (·.map (·.name))

-- An import name may not hold `#`, which the table's naming appends to a name two functions share,
-- so that a call of a callee reaches only the function of the callee's own name.
/-- info: Except.error "module Millipede.Tests.Sep.B.blend: a function or import name contains `#`, which names the table's functions" -/
#guard_msgs in
#eval (Mod.build {} { srcB with
  imports := [{ ifAddN3 with decl := { ifAddN3.decl with name := ifAddN3.decl.name ++ "#1" } }, ifMix, ifTwist] }).map
  (·.map (·.name))

-- C compiled against an interface of `blend` that takes its word by reference does not link with
-- B, whose `blend` takes the word in a register: the link compares the two conventions.
#guard (Mod.build {} srcCRef).toBool
/-- The link of A and B with C compiled against `blend` by reference. -/
def linkCRef : Except String (List UInt8) := do
  let outs ← Mod.buildAll {} [srcA, srcB]
  let c ← Mod.build {} srcCRef
  Mod.link (Mod.x64Tgt {}) (outs ++ c)

#guard !linkCRef.toBool

-- A call by body in `viaMain`'s root named as its function `viaStep` is refused; under a fresh name
-- the module passes its checks.
def viaMainCalling (n : String) : ModSrcI :=
  { srcViaMain with root := some ⟨Ty.u64, .callB n (C.cInit.lexp.rename .nil) .nil,
      .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))⟩ }
#guard !(Mod.checkModule (viaMainCalling "Millipede.Tests.ModSrcL.viaStep")).toBool
#guard (Mod.checkModule (viaMainCalling "fresh")).toBool

-- Two interfaces of one function are refused.
/-- info: Except.error "module lib: two interfaces name the same function" -/
#guard_msgs in
#eval Mod.checkModule { srcLib with members := srcLib.members ++ srcLib.members }

/-- `srcMain` with `mainStep` inlined, its body calling the functions `callees` reaches. -/
def mainInlining {bodySigs : List FSig} (callees : FRen bodySigs srcMain.ownSigs)
    (body : Exp bodySigs [Ty.u64] (Ty.unit.pair (Ty.tup [Ty.u64]))) : ModSrcI :=
  { srcMain with inl := [⟨.here, ⟨_, callees, body⟩⟩] }

-- An inline function whose body calls itself is refused; calling `bump`, defined before it, passes.
/-- info: Except.error "module main: inline function Millipede.Tests.ModSrcL.mainStep calls an own function not defined before it" -/
#guard_msgs in
#eval Mod.checkModule (mainInlining (.cons (.there .here) (.cons .here .nil)) (mainStep.lexp.rename (FRen.inl _ _)))
#guard (Mod.checkModule (mainInlining (.cons (.there .here) .nil) mainStep.lexp)).toBool

/-- `bump`'s interface with no stack. -/
def bumpNoStack : IfaceDecl := { bumpDecl with stackCeil := 0 }

-- An export that declares less stack than its body's static bound is refused.
/-- info: Except.error "module lib: export Millipede.Tests.RefExport.bump declares 0 bytes of stack, below its static bound of 208 bytes" -/
#guard_msgs in
#eval Mod.checkModule { srcLib with
  members := [{ conv := .ofRef bumpNoStack (.mut .nil) rfl, mem := .here, ref? := some ⟨Ty.unit, _, .mut .nil, rfl⟩ }] }

-- Each part's recorded stacks against its source's: `bump` rounded to words against its member's
-- static stack, and the entry function against the root's bound.
/-- info: Except.ok [("Millipede.Tests.RefExport.bump", 88, 208),
 ("main.Millipede.Tests.ModSrcL.mainStep", 4200, 4328),
 ("mp_main", 4424, 4512)] -/
#guard_msgs in
#eval do
  let outs ← outsBump
  pure ((srcLib.parts ++ srcMain.parts).zip outs |>.flatMap fun (p, out) => (Mod.stackLimits p).checks out)

-- An output whose export records more stack than its member's static stack is refused.
/-- info: Except.error "module lib: function Millipede.Tests.RefExport.bump uses 1048576 bytes of stack, above its static bound of 208 bytes" -/
#guard_msgs in
#eval do
  let outs ← outsBump
  let some (p, out) := (srcLib.parts.zip outs).head? | throw "no part"
  (Mod.stackLimits p).check "lib" { out with exports := out.exports.map fun (sg : Mod.Sig) => { sg with stack := 1 <<< 20 } }

-- Each part compiles against its own interfaces, so B built before A gives B's and A's outputs
-- of the build in order.
/-- Whether the parts of B built before A's give the outputs that they give after A's. -/
def orderFree : Except String Bool := do
  let outs ← Mod.buildAll {} [srcB, srcA, srcC]
  let ref ← Mod.buildAll {} [srcA, srcB, srcC]
  let nB := srcB.parts.length
  let nA := srcA.parts.length
  let key := fun (outs : List Mod.Out) => outs.map fun o => (o.exports, o.imports, o.calls, o.frames, o.datas)
  pure (key (outs.take nB) == key ((ref.drop nA).take nB) && key ((outs.drop nB).take nA) == key (ref.take nA))

#guard orderFree == .ok true

end Millipede.Tests.ModSrcL
