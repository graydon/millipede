module

public import Millipede.Top.ModFrontI
public import Millipede.Object.ModuleIfaceView
public import Tests.ModSrcs
meta import Millipede.Top.ModFrontI
meta import Millipede.Object.ModuleIfaceView
meta import Tests.ModSrcs

@[expose] public section

/-!
# The modules of `Tests.Sep.C`, each compiled from the interfaces of its imports

The three modules of `Tests.Sep.C`'s program are written here by hand as `ModSrcI`s. Each module's
own functions are its `mp def`s' terms that call by member, `f.lexp`, and each import is an
`IfaceConv`, an `IfaceDecl` with the split of its result, that names the function, its signature and its convention, so no module's source holds
a body of another module. `Mod.buildAllI` compiles A, then B against A's signatures, then C
against both, and `Mod.link` links the three. The image and the image of the current module path
are written to `.lake/test-modsrci` with the image built with every Core pass off, and
scripts/check/modsrci-check.sh runs the three and checks that each exits with `Sep.C.expected`.

The interfaces here have the postcondition `True`, which the compile does not read.
-/

namespace Millipede.Tests.ModSrcI

open Millipede Tests.Sep

set_option mp.autoSafe false

/-- The signature of a function from one word to a word. -/
abbrev wordSig : FSig := ⟨[Ty.u64], Ty.u64, fun _ => True⟩
/-- The signature of a function from two words to a word. -/
abbrev word2Sig : FSig := ⟨[Ty.u64, Ty.u64], Ty.u64, fun _ => True⟩
/-- The signature of `A.sum2`, which returns its result with no `&mut` parameter's value. -/
abbrev sum2Sig : FSig := ⟨[Ty.usize, Ty.u64.view 4], Ty.u64.pair (Ty.tup []), fun env => env.wf ∧ A.sum2.req env⟩
/-- The signature of `C.cStep`, which returns the final value of its `&mut` root. -/
abbrev stepSig : FSig := ⟨[Ty.u64], Ty.unit.pair (Ty.tup [Ty.u64]), fun env => env.wf ∧ C.cStep.req env⟩

/-- The modes of `A.sum2`'s parameters: its length word owned and its slice shared. -/
abbrev sum2Modes : RModes [Ty.usize, Ty.u64.view 4] [] := .own (.shr .nil)

/-- The interface of a function of one word with symbol `n`, which declares at most 4096 bytes of stack. -/
def wordDecl (n : String) : IfaceDecl :=
  { name := n, fsig := wordSig, post := fun _ _ _ => True, decl := ⟨n, 0⟩, ceil := 0, stackCeil := 4096 }

/-- The interface of a function of one word with symbol `n`, whose result is its whole Core result. -/
def wordIface (n : String) : IfaceConv := .ofValue (wordDecl n)

/-! ## Module A -/

def ifMix := wordIface "Millipede.Tests.Sep.A.mix"
def ifTwist : IfaceConv := .ofValue
  { name := "Millipede.Tests.Sep.A.twist", fsig := word2Sig, post := fun _ _ _ => True,
    decl := ⟨"Millipede.Tests.Sep.A.twist", 0⟩, ceil := 0, stackCeil := 4096 }
def ifKeep := wordIface "Millipede.Tests.Sep.A.keep"
def ifBig := wordIface "Millipede.Tests.Sep.A.big"
def ifExtra := wordIface "Millipede.Tests.Sep.A.extra"
/-- The interface of `sum2`, whose Core result is its declared result with no `&mut` value. -/
def sum2Decl : IfaceDecl :=
  { name := "Millipede.Tests.Sep.A.sum2", fsig := sum2Sig, post := fun _ _ _ => True,
    conv := SigConv.ofModes sum2Modes Ty.u64, decl := ⟨"Millipede.Tests.Sep.A.sum2", 0⟩,
    ceil := 0, stackCeil := 4096 }
def ifSum2 : IfaceConv := .ofRef sum2Decl sum2Modes rfl
def ifAddN3 := wordIface "Millipede.Tests.Sep.A.addN$3"
def ifAddN5 := wordIface "Millipede.Tests.Sep.A.addN$5"

/-- Module A's functions, each over the ones before it: `twist` calls `mix`. -/
def aOwn := ((((((((FLib.nil (importSigs := [])).cons "Millipede.Tests.Sep.A.mix" wordSig .nil A.mix.lexp).cons
  "Millipede.Tests.Sep.A.twist" word2Sig (.cons .here .nil) A.twist.lexp).cons
  "Millipede.Tests.Sep.A.keep" wordSig .nil A.keep.lexp).cons
  "Millipede.Tests.Sep.A.big" wordSig .nil A.big.lexp).cons
  "Millipede.Tests.Sep.A.extra" wordSig .nil A.extra.lexp).cons
  "Millipede.Tests.Sep.A.sum2" sum2Sig .nil A.sum2.lexp).cons
  "Millipede.Tests.Sep.A.addN$3" wordSig .nil (A.addN.lexp 3)).cons
  "Millipede.Tests.Sep.A.addN$5" wordSig .nil (A.addN.lexp 5)

/-- The source of module A, which imports nothing. -/
def srcA : ModSrcI where
  name := "Tests.Sep.A"
  imports := []
  ownSigs := _
  own := aOwn
  exports := [⟨ifMix, .there (.there (.there (.there (.there (.there (.there .here))))))⟩,
    ⟨ifTwist, .there (.there (.there (.there (.there (.there .here)))))⟩,
    ⟨ifKeep, .there (.there (.there (.there (.there .here))))⟩,
    ⟨ifBig, .there (.there (.there (.there .here)))⟩, ⟨ifExtra, .there (.there (.there .here))⟩,
    ⟨ifSum2, .there (.there .here)⟩, ⟨ifAddN3, .there .here⟩, ⟨ifAddN5, .here⟩]
  root := none
  cImports := []
  decls := []
  refs := [⟨_, _, Ty.u64, _, sum2Modes, .there (.there .here)⟩]
  stubs := .nil

/-! ## Module B -/

def ifBlend := wordIface "Millipede.Tests.Sep.B.blend"

/-- The source of module B, whose `blend` calls A's `addN$3`, `mix` and `twist` by interface. -/
def srcB : ModSrcI where
  name := "Tests.Sep.B"
  imports := [ifAddN3, ifMix, ifTwist]
  ownSigs := _
  own := FLib.nil.cons "Millipede.Tests.Sep.B.blend" wordSig
    (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil))) B.blend.lexp
  exports := [⟨ifBlend, .here⟩]
  root := none
  cImports := []
  decls := []
  stubs := .cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) .nil))

/-! ## Module C -/

/-- The source of module C, the root module, whose step `cStep` calls five functions of A and
`blend` of B by interface. -/
def srcC : ModSrcI where
  name := "Tests.Sep.C"
  imports := [ifAddN5, ifBig, ifKeep, ifMix, ifSum2, ifBlend]
  ownSigs := _
  own := FLib.nil.cons "Millipede.Tests.Sep.C.cStep" stepSig
    (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) (.cons (.there (.there (.there .here)))
      (.cons (.there (.there (.there (.there .here)))) (.cons (.there (.there (.there (.there (.there .here))))) .nil))))))
    C.cStep.lexp
  exports := []
  root := some ⟨Ty.u64, C.cInit.lexp.rename .nil,
    .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))⟩
  cImports := []
  decls := []
  refs := [⟨_, _, Ty.unit, _, .mut .nil, .here⟩]
  stubs := .cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64))
    (.cons (.val (0 : UInt64)) (.cons (.ref sum2Modes (0 : UInt64) rfl) (.cons (.val (0 : UInt64)) .nil)))))

/-! ## The build and the link -/

/-- The outputs of the three modules, each compiled from its own functions and its imports'
interfaces. -/
def outsI : Except String (List Mod.Out) := Mod.buildAllI {} [srcA, srcB, srcC]

/-- The image of the three modules linked. -/
def imageI : Except String (List UInt8) := do Mod.link (Mod.x64Tgt {}) (← outsI)

/-- The options with every Core pass off. -/
def optNone : Compile.Options := { opt := Opt.Config.none }

/-- The outputs of the three modules compiled with every Core pass off. -/
def outsN : Except String (List Mod.Out) := Mod.buildAllI optNone [srcA, srcB, srcC]

/-- The image of the three modules compiled with every Core pass off. -/
def imageN : Except String (List UInt8) := do Mod.link (Mod.x64Tgt optNone) (← outsN)

/-- The image of the current module path, from the sources that `#mp_mod_srcs` writes. -/
def imageCur : Except String (List UInt8) := do Mod.link (Mod.x64Tgt {}) (← Mod.buildAll {} Sep.C.prog.modSrcs)

-- Each module compiles: A alone, B against A's signatures and C against both.
/-- info: Except.ok [("Tests.Sep.A", 8, 0), ("Tests.Sep.B", 1, 3), ("Tests.Sep.C", 2, 6)] -/
#guard_msgs in
#eval outsI.map (·.map fun o => (o.name, o.exports.length, o.imports.length))

-- The images are written for scripts/check/modsrci-check.sh, with the exit status both must give.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let .ok bs := imageI | return false
  let .ok cur := imageCur | return false
  IO.FS.createDirAll ".lake/test-modsrci"
  IO.FS.writeBinFile ".lake/test-modsrci/bodyfree" ⟨bs.toArray⟩
  let .ok unopt := imageN | return false
  IO.FS.writeBinFile ".lake/test-modsrci/current" ⟨cur.toArray⟩
  IO.FS.writeBinFile ".lake/test-modsrci/unopt" ⟨unopt.toArray⟩
  IO.FS.writeFile ".lake/test-modsrci/expected" s!"{C.expected}\n"
  return true

-- Each module's optimised form passes the front, so the build compiles it and not the source, and
-- the optimised image differs from the image without Core passes.
#guard [srcA, srcB, srcC].all fun m =>
  match Mod.frontIOf {} (m.optimize (Mod.libOpt {})) with | .ok _ => true | .error _ => false
#guard match imageI, imageN with
  | .ok bs, .ok ns => bs != ns
  | _, _ => false

-- The signature that A records for each export enters and reads only the ABI view of its
-- convention.
#guard match outsI with
  | .ok (a :: _) => a.exports.all (Mod.Sig.withinAbi (Compile.x64K {}) (Compile.x64C {}))
  | _ => false

-- The interface that `mp def` generates for `blend`, whose callee `addN` is generic, bounds one
-- call's stack, and B's compile records no more stack for `blend` than that bound.
example : B.blend.iface.stackCeil = 768 := by decide
#guard match outsI with
  | .ok (_ :: b :: _) => b.exports.all fun sig => sig.name != "Millipede.Tests.Sep.B.blend" || sig.stack ≤ 768
  | _ => false

/-! ## Refusals -/

/-- An interface `x` with the convention `conv` in place of its own. -/
def withConv (x : IfaceConv) (conv : SigConv) : IfaceConv :=
  { x with decl := { x.decl with conv := conv } }

/-- A with the interface of `mix` replaced by `x`, whose signature is `mix`'s. -/
def srcAMix (x : IfaceConv) (h : x.decl.fsig = wordSig) : ModSrcI :=
  { srcA with exports := ⟨x, h ▸ .there (.there (.there (.there (.there (.there (.there .here))))))⟩ :: srcA.exports.tail }

/-- C with an interface of `blend` that takes its word by reference. -/
def srcCRef : ModSrcI :=
  { srcC with
    imports := [ifAddN5, ifBig, ifKeep, ifMix, ifSum2, withConv ifBlend { ifBlend.decl.conv with kinds := [.ref true] }]
    stubs := .cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64))
      (.cons (.val (0 : UInt64)) (.cons (.ref sum2Modes (0 : UInt64) rfl) (.cons (.val (0 : UInt64)) .nil))))) }

/-- B with an interface of `twist` whose result has 16 bytes. -/
def srcBWide : ModSrcI :=
  { srcB with
    imports := [ifAddN3, ifMix, withConv ifTwist { ifTwist.decl.conv with resSize := 16 }]
    stubs := .cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) .nil)) }

-- Without the reference view of `sum2`, A would compile it by value, so the front refuses it.
/-- info: Except.error "module Tests.Sep.A: export Millipede.Tests.Sep.A.sum2 takes a reference that the compile cannot update in place" -/
#guard_msgs in
#eval (Mod.buildI {} { srcA with refs := [] } fun _ => none).map (·.name)

-- An interface of `mix` that passes its word by reference would need a reference view of `mix`.
/-- info: Except.error "module Tests.Sep.A: export Millipede.Tests.Sep.A.mix takes a reference that the compile cannot update in place" -/
#guard_msgs in
#eval (Mod.buildI {} (srcAMix (withConv ifMix { ifMix.decl.conv with kinds := [.ref true] }) rfl)
  fun _ => none).map (·.name)

-- An interface of `sum2` whose result has 16 bytes is not the convention A compiles.
/-- info: Except.error "module Tests.Sep.A: export Millipede.Tests.Sep.A.sum2 is compiled at another convention than its interface's" -/
#guard_msgs in
#eval (Mod.buildI {} { srcA with exports := srcA.exports.map fun e =>
    if e.conv.decl.name == ifSum2.decl.name then ⟨withConv e.conv { e.conv.decl.conv with resSize := 16 }, e.mem⟩ else e }
  fun _ => none).map (·.name)

-- An interface of `keep` placed on the member `mix` is refused.
/-- info: Except.error "module Tests.Sep.A: the interface of export Millipede.Tests.Sep.A.keep names another function than its member" -/
#guard_msgs in
#eval (Mod.buildI {} { srcA with exports := ⟨ifKeep, .there (.there (.there (.there (.there (.there (.there .here))))))⟩ :: srcA.exports.tail }
  fun _ => none).map (·.name)

-- A stub of `blend` in C that takes its word by reference is lowered at another convention than
-- its interface's.
/-- info: Except.error "module Tests.Sep.C: the calls of import Millipede.Tests.Sep.B.blend are lowered at another convention than its interface's" -/
#guard_msgs in
#eval (Mod.frontI {} srcCRef).map (·.name)

-- B's view of `twist` with another convention than A records is refused at B's build.
/-- info: Except.error "module Tests.Sep.B: the signature of import Millipede.Tests.Sep.A.twist records another convention or more stack than its interface" -/
#guard_msgs in
#eval show Except String String from do
  let outs ← Mod.buildAllI {} [srcA]
  (Mod.buildI {} srcBWide (Mod.sigsOf outs)).map (·.name)

/-- B with an interface of `twist` that declares no stack. -/
def srcBNoStack : ModSrcI :=
  { srcB with
    imports := [ifAddN3, ifMix, { ifTwist with decl := { ifTwist.decl with stackCeil := 0 } }]
    stubs := .cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) (.cons (.val (0 : UInt64)) .nil)) }

-- B's view of `twist` with a smaller stack ceiling than the stack A records is refused at B's build.
/-- info: Except.error "module Tests.Sep.B: the signature of import Millipede.Tests.Sep.A.twist records another convention or more stack than its interface" -/
#guard_msgs in
#eval show Except String String from do
  let outs ← Mod.buildAllI {} [srcA]
  (Mod.buildI {} srcBNoStack (Mod.sigsOf outs)).map (·.name)

-- B built before A finds no signature for its imports.
#guard !(Mod.buildAllI {} [srcB, srcA, srcC]).toBool

end Millipede.Tests.ModSrcI
