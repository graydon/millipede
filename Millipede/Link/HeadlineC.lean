module

public import Millipede.Link.Headline
public import Millipede.Link.C.SysLink
public import Millipede.Top.ModFront

@[expose] public section

/-!
# The headline theorem of modules that call C functions

Modules that call C functions are compiled one at a time by `Mod.build` and written by
`Mod.objectC` as one relocatable object, which the system linker links with the C code. A C call
is one event of the source semantics, answered by the oracle with the C code's result words and
the bytes it writes into its output buffer. Millipede assumes two things it does not prove: what
the system linker and the loader do with the object, `SysLink`, and that the C code conforms to the
C ABI within its declared cost and stack, `CAbi`.

`ModulesSoundC.Statement` says that a process the system linker starts from the object runs as the
root program, as `CSoundFrom` states, under those two assumptions. `ModuleC.Statement` is its case
of one module that holds the root program and imports nothing, which is a whole program compiled
by the module compiler.
-/

namespace Millipede

open Comp.X64

/-- The modules `ms` compiled for the system linker under `Mod.build` with options `o` to the
outputs `outs`, in order, each against the signatures of the modules before it, with sources that
fit together and C functions that each declare a cost and a stack (proof-only evidence). -/
structure ModulesBuiltC (o : Compile.Options) (ms : List ModSrc) (outs : List Mod.Out) : Prop where
  /-- module `i` compiled to output `i` against the signatures of the outputs before it -/
  built : ∀ (i : Nat) (m : ModSrc) (out : Mod.Out), ms[i]? = some m → outs[i]? = some out →
    Mod.build o m (Mod.sigsOf (outs.take i)) = .ok out
  /-- there is one output per module -/
  length : outs.length = ms.length
  /-- the sources fit together -/
  src : LinkSrc ms
  /-- every C function a module calls declares a cost and a stack -/
  declared : ∀ m ∈ ms, cDeclared m.cImports = true

/-- The object `o'` is the object `o` with further symbols, each a copy of a symbol of `o` under
another name. `Mod.objectC` adds such a symbol to give a function that C may call the global symbol
of its C name. -/
def Obj.Aliased (o o' : Obj) : Prop :=
  ∃ als : List Symbol, (∀ a ∈ als, ∃ sy ∈ o.symbols, a = { sy with name := a.name }) ∧
    o' = { o with symbols := o.symbols ++ als }

/-- The objects `objs'` are the objects `objs` in order, each with further names for some of its
symbols. -/
def Obj.AliasedAll (objs objs' : List Obj) : Prop :=
  objs'.length = objs.length ∧ ∀ (i : Nat) (o o' : Obj), objs[i]? = some o → objs'[i]? = some o' → Obj.Aliased o o'

/-- What the system linker is given and what a process it starts runs: the object `obj` holds the
objects `objs` of a selected program `A`, each with further names for some of its symbols
(`Obj.Aliased`), written as one relocatable ELF file, and every process
that the system linker and the loader start from it as `SysLink` says, with C code that conforms
to the C ABI as `CAbi` states for the C functions of the Lin program `P'` and lies outside `A`'s
code, runs as the root program `p` (`CSoundFrom`). -/
def SysSound (p : Program) (obj : Compile.SysObject) : Prop :=
  ∃ (P' : Lin.Prog) (A : Asm.Prog Millipede.X64.arch) (objs objs' : List Obj),
    Asm.ObjectsOf Millipede.X64.asm A objs ∧ Obj.AliasedAll objs objs' ∧
    ElfRel.writeByteArray ElfRel.x64 (Obj.concat objs') = .ok obj.bytes ∧
    ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (s₀ : MState Millipede.X64.Regs),
      SysLink A obj.entry obj.stack symTab Ctx s₀ →
      CAbi symTab Ctx (CodeAt A symTab) (cFns p.cExts P') → CSoundFrom p P' s₀

/-- The headline statement of modules that call C functions, on x64 Linux: modules compiled alone
by `Mod.build` and written by `Mod.objectC` give an object whose processes run as the root
program, under `SysLink` and `CAbi`. -/
def ModulesSoundC.Statement : Prop :=
  ∀ (o : Compile.Options) (ms : List ModSrc) (outs : List Mod.Out) (p : Program)
    (obj : Compile.SysObject), ModulesBuiltC o ms outs → RootOf ms p →
    Mod.objectC (Mod.x64TgtC o) outs = .ok obj → SysSound p obj

/-- `ModulesSoundC.Statement` for one module that holds the root program `p`, imports nothing and
declares C functions, each with a cost and a stack, so that `Mod.build` compiles it with
`Mod.compileC`: its object for the system linker runs as
`p`. This is the whole-program theorem `objectC_sound` restated for the module compiler. -/
def ModuleC.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (out : Mod.Out) (p : Program) (obj : Compile.SysObject),
    m.imports = [] → m.cImports ≠ [] → m.root = some p → p.Coh m.own → p.Safe →
    cDeclared m.cImports = true → Mod.build o m (fun _ => none) = .ok out →
    Mod.objectC (Mod.x64TgtC o) [out] = .ok obj → SysSound p obj

end Millipede
