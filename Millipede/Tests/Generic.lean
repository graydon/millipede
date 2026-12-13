module

public import Millipede.Tests.E2EPrograms
meta import Millipede.Tests.E2EPrograms

/-!
# Generic functions compiled as instances

A program of three Core modules written by hand, which checks that generic functions are compiled
one instance at a time from their declarations. `gA` defines the generic functions `gA_fill`,
generic over a type `T` and a size `n`, which writes `x` into every element of an `Arr T n`, and
`gA_total`, generic over `n`, which sums an `Arr UInt64 n`. `gB` fills the words of the root with
7 through the instance of `gA_fill` at `UInt64` and 4. `gC` fills the bytes of the root with 3
through the instance at `UInt8` and 16, fills the words again through the instance `gB` uses, and
exits with the total of the words plus one byte, 31.

Each module is compiled by `Driver.compileUnit` against the interfaces of the modules before it,
and the units list the instances they call. `Driver.withInstances` collects the lists, removes
the duplicate, and compiles each instance once from `gA`'s declaration of the generic function,
placing its unit after `gA`'s.
The declaration of a generic function holds its parameters, signature and bounds, and the unit
of its module holds its body, which only the compile of its instances reads. The guards check the
instance symbols, that the program runs on the machine model as the source
reactor does, and that an instance of an unknown generic function, an instance whose arguments
do not fit, an instance whose generic function no unit defines, and an instance whose body's
signature differs from its declaration's are refused. A module `gD` whose generic function calls
`gA_fill` at its own parameters checks that the driver finds the instance of `gA_fill` that an
instance of it calls, and a forged unit whose instances grow without end checks that the search
stops. Seeding a bug in
`Core.Ty.inst`, such as leaving the element type of an array as it was, makes the guard on the
run fail, and removing the duplicate check makes the guard on the number of instance units
fail.
-/

@[expose] public section

namespace Millipede.Tests.Generic

open Millipede.Core
open Millipede.Tests.E2E

/-- The type parameter `T` of `gA_fill`. -/
def tyT : Ty := Generic.typeHole 0

/-- The size parameter `n`, the first of `gA_fill`'s sizes and the only one of `gA_total`'s. -/
def sizeN (k : Nat) : Nat := Generic.sizeHole k

/-- `gA_fill (a : &mut Arr T n) (x : T) : Unit`, which writes `x` into every element of `a`. -/
def fill : Fn where
  name := "gA_fill"
  sig := ⟨[.ref true (.arr tyT (sizeN 1)), tyT], .unit⟩
  params := [.type "T", .size "n"]
  body :=
    .loop .usize (.lit .usize 0) (.lit .usize (sizeN 1)) (sizeN 1) <|
      -- the counter is 0, `x` 1, `a` 2
      .assign (.index (.deref (.var 2)) (.var 0)) (.atom (.var 1))

/-- `gA_total (a : &Arr UInt64 n) : UInt64`, the wrapping sum of the elements of `a`. -/
def total : Fn where
  name := "gA_total"
  sig := ⟨[.ref false (.arr .u64 (sizeN 0))], .u64⟩
  params := [.size "n"]
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    -- the sum is 0, `a` 1
    .seq (.loop .usize (.lit .usize 0) (.lit .usize (sizeN 0)) (sizeN 0) <|
      -- the counter is 0, the sum 1, `a` 2
      .letIn .u64 (.read (.index (.deref (.var 2)) (.var 0))) <|
      -- the element is 0, the counter 1, the sum 2
      .assign (.var 2) (.bin .addW .u64 (.var 2) (.var 0)))
    (.atom (.var 0))

/-- The module `gA`, which defines the two generic functions. -/
def moduleA : Module := { name := "gA", fns := [fill, total], imports := [] }

/-- The root of the program: four words and sixteen bytes. -/
def rootTy : Ty := .struct (.cons (.arr .u64 4) (.cons (.arr .u8 16) .nil)) false

/-- The instance of `gA_fill` at `UInt64` and 4. -/
def fillWords : Instance := { generic := "gA_fill", args := [.type .u64, .size 4] }

/-- The instance of `gA_fill` at `UInt8` and 16. -/
def fillBytes : Instance := { generic := "gA_fill", args := [.type .u8, .size 16] }

/-- The instance of `gA_total` at 4. -/
def total4 : Instance := { generic := "gA_total", args := [.size 4] }

/-- A call of the instance of `gA_fill` under `inst` on field `field` of the root, behind the
reference in variable `root`, with the value `x`. -/
def callFill (inst : Instance) (elem : Ty) (len field root : Nat) (x : Atom) : Exp :=
  let target : Ty := .arr elem len
  .letIn (.ref true target) (.borrow true (.field (.deref (.var root)) field)) <|
    -- the reference is 0
    .call (.fn inst.symbol) ⟨[.ref true target, elem], .unit⟩ [.var 0, x]

/-- `gB_init (r : &mut Root)`: fill the words with 7. -/
def initB : Fn where
  name := "gB_init"
  sig := ⟨[.ref true rootTy], .unit⟩
  body := callFill fillWords .u64 4 0 0 (.lit .u64 7)

/-- The module `gB`, which calls the instance of `gA_fill` at `UInt64` and 4. -/
def moduleB : Module :=
  { name := "gB", fns := [initB], imports := [], instances := [fillWords] }

/-- `gC_step (r : &mut Root)`: fill the bytes with 3 and the words with 7, then exit with the
total of the words plus the byte at index 5. -/
def stepC : Fn where
  name := "gC_step"
  sig := ⟨[.ref true rootTy], .unit⟩
  body :=
    .seq (callFill fillBytes .u8 16 1 0 (.lit .u8 3)) <|
    .seq (callFill fillWords .u64 4 0 0 (.lit .u64 7)) <|
    .letIn .u64 (.letIn (.ref false (.arr .u64 4)) (.borrow false (.field (.deref (.var 0)) 0))
        (.call (.fn total4.symbol) ⟨[.ref false (.arr .u64 4)], .u64⟩ [.var 0])) <|
    -- the total is 0, the root 1
    .letIn .u8 (.read (.index (.field (.deref (.var 1)) 1) (.lit .usize 5))) <|
    -- the byte is 0, the total 1
    .letIn .u64 (.un .toU64 .u8 (.var 0)) <|
    .letIn .u64 (.bin .addW .u64 (.var 2) (.var 0)) <|
    .letIn .u64 (.call (.syscall 60) ⟨[.u64], .u64⟩ [.var 0]) (.atom .unit)

/-- The module `gC`, which calls three instances, one of them also called by `gB`. -/
def moduleC : Module :=
  { name := "gC", fns := [stepC], imports := [], instances := [fillBytes, fillWords, total4] }

/-- The units of `gA`, `gB` and `gC`, each compiled against the interfaces before it. -/
def sourceUnitsFor (toolchain : Toolchain) : Except String (List CompiledUnit) := do
  let a ← Driver.compileUnit toolchain [] moduleA
  let b ← Driver.compileUnit toolchain a.interface.exports moduleB
  let c ← Driver.compileUnit toolchain (a.interface.exports ++ b.interface.exports) moduleC
  return [a, b, c]

/-- The units of `gA`, `gB` and `gC` for x86-64 Linux. -/
def sourceUnits : Except String (List CompiledUnit) :=
  sourceUnitsFor X64.linuxToolchain

/-- The instance of `request` as a Core module, for the source meanings. -/
def instanceModule (request : Instance) (generic : Fn) : Module :=
  { name := request.symbol, fns := [generic.inst request.symbol request.args], imports := [] }

/-- The program, linked from the three units and the units of their instances. -/
def program : TestProgram where
  entry := { name := "generic", root := rootTy, init := "gB_init", step := "gC_step" }
  compile toolchain := do
    Driver.withInstances toolchain (← sourceUnitsFor toolchain)
  meaning oracle :=
    let a := Link.moduleEnv .w64 oracle (fun _ _ _ => none) moduleA
    let instances := [(fillWords, fill), (fillBytes, fill), (total4, total)].foldl
      (fun env (request, generic) =>
        Link.moduleEnv .w64 oracle env (instanceModule request generic)) a
    let b := Link.moduleEnv .w64 oracle instances moduleB
    Link.moduleEnv .w64 oracle b moduleC

/-- The names of the units of the program, in link order. -/
def unitNames : List String :=
  match program.units with
  | .ok units => units.map (·.interface.name)
  | .error message => [message]

-- each instance is compiled once, under the generic function's symbol and its arguments' keys
#guard unitNames = ["gA", "gA_fill$w$4", "gA_fill$b$16", "gA_total$4", "gB", "gC"]

-- the source reactor exits with 31, and the machine model agrees with it within the bounds
#guard runFromStart program =
  some ([{ call := { name := .syscall 60, args := [31], bytesIn := [] },
           answer := { result := 0, bytesOut := [] } }], true)
#guard machineAgrees program

/-- The declaration of `gA_fill` that `gA` publishes. -/
def fillDecl : Option Decl := do
  let units ← sourceUnits.toOption
  let a ← units.head?
  Decl.find? a.interface.exports "gA_fill"

-- the declaration holds the parameters and no body, and its cost is a function of the parameters
#guard (fillDecl.bind (·.generic)).map (·.params) = some [.type "T", .size "n"]
#guard (fillDecl.map fun decl => (decl.cost.terms.map (·.1)).contains "n") = some true

/-- The message with which `Driver.compileUnit` refuses `module` against `gA`'s interface, or
the empty string. -/
def refusal (module : Module) : String :=
  match Driver.compileUnit X64.linuxToolchain [] moduleA with
  | .error message => message
  | .ok a =>
    match Driver.compileUnit X64.linuxToolchain a.interface.exports module with
    | .error message => message
    | .ok _ => ""

-- an instance of a function that is not generic or not declared is refused
#guard (refusal { moduleB with instances := [{ fillWords with generic := "gA_nothing" }] }
  ).startsWith "imports: the module calls gA_nothing"
-- an instance whose arguments do not fit its generic function's parameters is refused
#guard (refusal { moduleB with instances := [{ fillWords with args := [.size 4, .size 4] }] }
  ).startsWith "instances: the arguments of an instance of gA_fill"
-- an instance at a linear type is refused
#guard (refusal { moduleB with instances := [{ fillWords with
    args := [.type (Ty.result .u64 .u64), .size 4] }] }).startsWith "instances:"

/-- The message with which the driver refuses the instances of `gB` and `gC` without `gA`. -/
def missingOwner : String :=
  match sourceUnits with
  | .ok units =>
    match Driver.withInstances X64.linuxToolchain (units.drop 1) with
    | .error message => message
    | .ok _ => ""
  | .error message => message

-- an instance whose generic function no unit defines is refused at the link
#guard missingOwner.startsWith "instance: no unit defines the generic function gA_fill"

/-- The message with which the driver refuses the instance of `gA_fill` at `UInt64` and 4 when the
unit of `gA` holds a body whose signature differs from its declaration's. -/
def forgedBody : String :=
  match sourceUnits with
  | .ok (a :: _) =>
    let forged := { a with generics := a.generics.map fun fn => { fn with sig := ⟨[], .unit⟩ } }
    match Driver.compileInstance X64.linuxToolchain a.interface.exports forged fillWords with
    | .error message => message
    | .ok _ => ""
  | _ => "no units"

-- an instance is compiled only from a body with its declaration's signature
#guard forgedBody.startsWith "instance: the declaration of gA_fill differs"

/-- A unit that no module of the program imports, which publishes an `inline` body that does not
check: its result is a word and it returns `()`. -/
def unrelated : CompiledUnit :=
  let sig : Sig := { params := [], result := .u64 }
  let junk : Decl := { name := "junk_f", sig, cost := .ofNat 0, stack := 0,
                       inlineBody := some { name := "junk_f", sig, body := .atom .unit } }
  { object := default, interface := { name := "junk", exports := [junk] } }

/-- The objects of the units of the instances of a program's units. -/
def instanceObjects (units : List CompiledUnit) : Option (List Obj.Object) :=
  match Driver.withInstances X64.linuxToolchain units with
  | .ok linked => some ((linked.filter (·.interface.name.contains '$')).map (·.object))
  | .error _ => none

-- the instances compile alike when an unrelated unit is linked before their owner, because each
-- is compiled against its owner's declarations and imports only
#guard (sourceUnits.toOption.bind instanceObjects).isSome
#guard (sourceUnits.toOption.bind fun units => instanceObjects (unrelated :: units)) =
  sourceUnits.toOption.bind instanceObjects
-- compiled against every earlier unit's declarations, an instance would be refused
#guard match sourceUnits with
  | .ok (a :: _) => (Driver.compileInstance X64.linuxToolchain
      (unrelated.interface.exports ++ a.interface.exports) a fillWords).toOption.isNone
  | _ => false

/-- `u (x : UInt64) : UInt64`, which calls the C function `cbar`, so its bounds are unknown. -/
def cbarCaller : Fn where
  name := "u"
  sig := ⟨[.u64], .u64⟩
  body := .call (.externC "cbar") ⟨[.u64], .u64⟩ [.var 0]

/-- `cx (a : &mut Arr UInt64 n)`, generic over `n`, which calls the C function `cfoo` and `u`, so
its declaration's bounds are unknown too. -/
def cCaller : Fn where
  name := "cx"
  sig := ⟨[.ref true (.arr .u64 (sizeN 0))], .unit⟩
  params := [.size "n"]
  body := .letIn .u64 (.call (.externC "cfoo") ⟨[.u64], .u64⟩ [.lit .u64 1]) <|
    .letIn .u64 (.call (.fn "u") ⟨[.u64], .u64⟩ [.lit .u64 2]) (.atom .unit)

/-- A Millipede function named `cfoo`, which the C call of `cx` must not reach. -/
def cfooFn : Fn := { name := "cfoo", sig := ⟨[.u64], .u64⟩, body := .atom (.var 0) }

/-- The instance of `cx` at 4. -/
def cx4 : Instance := { generic := "cx", args := [.size 4] }

/-- The link of a program whose instance of `cx` calls `cfoo`, which a Millipede unit declares,
or the empty string when the link succeeds. -/
def cCallLink : String :=
  let link : Except String Link.Build := do
    -- an object that defines `cbar` as C code, declaring nothing
    let cbar ← Driver.compileUnit X64.linuxToolchain []
      { name := "Cb", fns := [{ cfooFn with name := "cbar" }], imports := [] }
    let c : CompiledUnit := { object := cbar.object, interface := { name := "c", exports := [] } }
    let m ← Driver.compileUnit X64.linuxToolchain [] { name := "M", fns := [cfooFn], imports := [] }
    let u ← Driver.compileUnit X64.linuxToolchain [] { name := "U", fns := [cbarCaller], imports := [] }
    let a ← Driver.compileUnit X64.linuxToolchain u.interface.exports
      { name := "A", fns := [cCaller], imports := [("u", ⟨[.u64], .u64⟩)] }
    let caller : Fn := { name := "b_f", sig := ⟨[.ref true (.arr .u64 4)], .unit⟩,
                         body := .call (.fn cx4.symbol) ⟨[.ref true (.arr .u64 4)], .unit⟩ [.var 0] }
    let b ← Driver.compileUnit X64.linuxToolchain a.interface.exports
      { name := "B", fns := [caller], imports := [], instances := [cx4] }
    let units ← Driver.withInstances X64.linuxToolchain [c, m, u, a, b]
    Link.linkUnits X64.linuxToolchain units
      { name := "p", root := .arr .u64 4, init := "b_f", step := "b_f" }
  match link with
  | .error message => message
  | .ok _ => ""

-- the unit of an instance lists the C functions its body calls, so a C call that a Millipede
-- unit's symbol would answer is refused at the link
#guard cCallLink = "link: cfoo is called as a C function, but a Millipede unit defines it"

/-- The instance of `gA_fill` that a function generic over `T` and `n` calls at its own
parameters, whose arguments are their placeholders. -/
def fillOpen : Instance := { generic := "gA_fill", args := [.type tyT, .size (sizeN 1)] }

/-- `gD_fill (a : &mut Arr T n) (x : T) : Unit`, generic over `T` and `n`, which calls `gA_fill`
at `T` and `n`. -/
def fillAgain : Fn where
  name := "gD_fill"
  sig := ⟨[.ref true (.arr tyT (sizeN 1)), tyT], .unit⟩
  params := [.type "T", .size "n"]
  -- `x` is 0, `a` 1
  body := .call (.fn fillOpen.symbol) ⟨[.ref true (.arr tyT (sizeN 1)), tyT], .unit⟩
    [.var 1, .var 0]

/-- The instance of `gD_fill` at bytes and 8. -/
def fillAgainBytes : Instance := { generic := "gD_fill", args := [.type .u8, .size 8] }

/-- The names of the units that the driver links for `gA` and a module `gD` that defines
`gD_fill` and lists its instance at bytes and 8, or the message that refuses them. -/
def nestedNames : List String :=
  let units : Except String (List CompiledUnit) := do
    let a ← Driver.compileUnit X64.linuxToolchain [] moduleA
    let d ← Driver.compileUnit X64.linuxToolchain a.interface.exports
      { name := "gD", fns := [fillAgain], imports := [], instances := [fillOpen, fillAgainBytes] }
    Driver.withInstances X64.linuxToolchain [a, d]
  match units with
  | .ok units => units.map (·.interface.name)
  | .error message => [message]

-- the instance of `gD_fill` at bytes and 8 calls the instance of `gA_fill` at bytes and 8, which
-- no unit lists, and the driver finds it and compiles it in the unit of `gA`
#guard nestedNames = ["gA", "gA_fill$b$8", "gD", "gD_fill$b$8"]

/-- A unit that a forged list makes call an instance of its generic function `gF` at an array of
two of its type parameter, so each instance calls one at a type twice as large. -/
def growing : CompiledUnit :=
  let deeper : Instance := { generic := "gF", args := [.type (.arr tyT 2)] }
  let fn : Fn := { name := "gF", sig := ⟨[], .unit⟩, params := [.type "T"],
                   body := .call (.fn deeper.symbol) ⟨[], .unit⟩ [] }
  { object := default, interface := { name := "gF", exports := [] }, generics := [fn],
    genericCalls := [("gF", [deeper])],
    instances := [deeper, { generic := "gF", args := [.type .u8] }] }

-- instances that do not close within one round per generic function are refused
#guard match Driver.withInstances X64.linuxToolchain [growing] with
  | .error message => message.startsWith "instance: the instances that generic functions call"
  | .ok _ => false

-- the symbols of instances differ when an argument differs and agree when all agree
#guard fillWords.symbol ≠ fillBytes.symbol
#guard fillWords.symbol = (Instance.mk "gA_fill" [.type .u64, .size 4]).symbol
#guard (Ty.arr .u8 12).key ≠ (Ty.arr (.arr .u8 1) 2).key

end Millipede.Tests.Generic
