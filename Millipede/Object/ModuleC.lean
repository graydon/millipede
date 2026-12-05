module

public import Millipede.Object.Module
public import Millipede.Object.ElfRel.Write
public import Millipede.Compile.CCheck

@[expose] public section

/-!
# C functions in a module

A module calls a C function as a C compiler does: the call is a System V `call` of the function's
symbol with the arguments in the argument registers, and the module's object leaves the symbol
undefined for the system linker. `x64TgtC` is the x64 module target whose selector accepts such
calls, and `cCallsOkFns` checks each call against the module's declarations of its C functions.
The stack that a compiled function records counts the declared stack of each C call it makes.

`Mod.object` writes the compiled parts of one module as one relocatable ELF object. Each export that C may call
also has the global symbol of its C name (`Mod.cName`), each import and each C function is an
undefined symbol, and the system linker links the objects of a program's modules with C code.
-/

namespace Millipede.Mod

/-- Whether a call of a C function in the module view `P` is made with `rsp` a multiple of 16.
The frame of a function is rounded by whether it contains `ret`, which assumes that a function
containing `ret` is entered by a `call` and one without it is the entry function, which the
process starts with `rsp` a multiple of 16. -/
def alignOkMod (P : Lin.Prog) : Bool :=
  P.funs.all fun fn =>
    if fn.name == entrySym then !X64.returns fn else !X64.makesCall fn || X64.returns fn

/-- The x64 platform of a module that calls C functions, which accepts a C call when the module
passes `alignOkMod`. -/
def cPlatMod : X64.Plat :=
  { cCalls := true, align := alignOkMod,
    alignErr := "module: a function other than the entry function makes a call and does not return, or the entry function returns, so a call of a C function would not be aligned" }

/-- The x64 module target under options `o` whose selector accepts calls of C functions. It is
`x64Tgt o` with the selector and the instruction counts of `cPlatMod`, and has its options key, so
modules compiled on either target link together. -/
def x64TgtC (o : Compile.Options) : Tgt :=
  let k := Compile.x64K o
  let c := Compile.x64C o
  { x64Tgt o with
    selFast := fun lvo V T fs _ _ =>
      { X64.selector k c o.sel lvo cPlatMod (P := V) with
        instr := fun P => X64.selInstrArr k c o.sel lvo T fs P (pl := cPlatMod) }
    counts := fun lvo => X64.counts k c o.sel lvo cPlatMod
    insFast := fun lvo T _ _ V => X64.instrsArr k c o.sel lvo T V (pl := cPlatMod) }

/-- Whether `n` may name a C function of a module: the renaming of a module's object changes every
name of the form of a selected function's or a buffer's symbol, so a C function with such a name
would be called at the module's own function or buffer. -/
def cNameOk (n : String) : Bool := (fnNum? n).isNone && (dataNum? n).isNone

/-- Whether the declarations `exts` of a module's C functions name each as `cNameOk` allows and
every instruction of the functions `fns` agrees with them (`Comp.X64.cInstrOk`). -/
def cCallsOkFns (exts : List (String × CExt)) (fns : List Lin.Fn) : Bool :=
  exts.all (cNameOk ·.1) && fns.all fun fn => fn.code.all (Comp.X64.cInstrOk exts)

end Millipede.Mod

namespace Millipede

/-- The object `b` appended to `a`: their sections in order, with the section numbers of `b`'s
symbols and relocations moved past `a`'s sections. -/
def Obj.append (a b : Obj) : Obj :=
  let n := a.sections.length
  { sections := a.sections ++ b.sections
    symbols := a.symbols ++ b.symbols.map fun sy => { sy with sec := sy.sec + n }
    relocs := a.relocs ++ b.relocs.map fun r => { r with sec := r.sec + n } }

/-- The objects `os` concatenated into one relocatable object. -/
def Obj.concat (os : List Obj) : Obj := os.foldl Obj.append ⟨[], [], []⟩

/-- The compiled parts `parts` of a module as one relocatable x64 ELF object: each part's
functions' objects, each export that C may call with the global symbol of its C name, and each
part's constant buffers. -/
def Mod.object (parts : List Mod.Out) : Except String ByteArray :=
  ElfRel.writeByteArray ElfRel.x64 (Obj.concat (parts.flatMap fun m => m.cObjs ++ [m.dobj]))

end Millipede
