module

public import Millipede.Top.ModFrontL
public import Tests.Sep.C

@[expose] public section

/-!
# The modules of `Tests.Sep.C` as sources that know their imports by interface

The three modules of `Tests.Sep.C`'s program are written here by hand as `ModSrcI`s. Each module's
own functions are its `mp def`s' terms that call by member, `f.lexp`, and each import is an
`IfaceConv`, an `IfaceDecl` with the split of its result, that names the function, its signature
and its convention, so no module's source holds a body of another module. Tests/ModSrcL.lean
compiles them with `Mod.build`.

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

/-- The own function `name` at member `mem`, of signature `⟨ps, .pair r (.tup os), req⟩` and modes
`modes`, which its module keeps to itself, with an interface that promises nothing beyond its type. -/
def refMember {ownSigs : List FSig} (name : String) {ps os : List Ty} {r : Ty} {req : Env ps → Prop}
    (modes : RModes ps os) (mem : FMem ⟨ps, .pair r (.tup os), req⟩ ownSigs) : MemberI ownSigs where
  conv := .ofRef (IfaceDecl.mk name ⟨ps, .pair r (.tup os), req⟩ (fun _ _ _ => True)
    (SigConv.ofModes modes r) ⟨name, 0⟩ none none 0 0 none) modes rfl
  mem := mem
  ref? := some ⟨r, os, modes, rfl⟩
  exported := false

/-! ## Module A -/

def ifMix := wordIface "Millipede.Tests.Sep.A.mix"
def ifTwist : IfaceConv := .ofValue
  { name := "Millipede.Tests.Sep.A.twist", fsig := word2Sig, post := fun _ _ _ => True,
    decl := ⟨"Millipede.Tests.Sep.A.twist", 0⟩, ceil := 0, stackCeil := 8192 }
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
  members := [{ conv := ifMix, mem := .there (.there (.there (.there (.there (.there (.there .here)))))) },
    { conv := ifTwist, mem := .there (.there (.there (.there (.there (.there .here))))) },
    { conv := ifKeep, mem := .there (.there (.there (.there (.there .here)))) },
    { conv := ifBig, mem := .there (.there (.there (.there .here))) },
    { conv := ifExtra, mem := .there (.there (.there .here)) },
    { conv := ifSum2, mem := .there (.there .here), ref? := some ⟨Ty.u64, [], sum2Modes, rfl⟩ },
    { conv := ifAddN3, mem := .there .here }, { conv := ifAddN5, mem := .here }]
  root := none
  cImports := []
  decls := []

/-! ## Module B -/

/-- `blend`'s interface, which declares the stack of its three calls of A's functions. -/
def ifBlend : IfaceConv := .ofValue { wordDecl "Millipede.Tests.Sep.B.blend" with stackCeil := 16384 }

/-- The source of module B, whose `blend` calls A's `addN$3`, `mix` and `twist` by interface. -/
def srcB : ModSrcI where
  name := "Tests.Sep.B"
  imports := [ifAddN3, ifMix, ifTwist]
  ownSigs := _
  own := FLib.nil.cons "Millipede.Tests.Sep.B.blend" wordSig
    (.cons .here (.cons (.there .here) (.cons (.there (.there .here)) .nil))) B.blend.lexp
  members := [{ conv := ifBlend, mem := .here }]
  root := none
  cImports := []
  decls := []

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
  members := [refMember "Millipede.Tests.Sep.C.cStep" (.mut .nil) .here]
  root := some ⟨Ty.u64, C.cInit.lexp.rename .nil,
    .callRef .here (.mut (.var .here) .nil) (.atom (.var (.there .here)))⟩
  cImports := []
  decls := []

/-! ## Variants that the build refuses -/

/-- The options with every Core pass off. -/
def optNone : Compile.Options := { opt := Opt.Config.none }

/-- An interface `x` with the convention `conv` in place of its own. -/
def withConv (x : IfaceConv) (conv : SigConv) : IfaceConv :=
  { x with decl := { x.decl with conv := conv } }

/-- A with the interface of `mix` replaced by `x`, whose signature is `mix`'s. -/
def srcAMix (x : IfaceConv) (h : x.decl.fsig = wordSig) : ModSrcI :=
  { srcA with members := { conv := x, mem := h ▸ .there (.there (.there (.there (.there (.there (.there .here)))))) } ::
    srcA.members.tail }

/-- C with an interface of `blend` that takes its word by reference. -/
def srcCRef : ModSrcI :=
  { srcC with
    imports := [ifAddN5, ifBig, ifKeep, ifMix, ifSum2, withConv ifBlend { ifBlend.decl.conv with kinds := [.ref true] }] }

end Millipede.Tests.ModSrcI
