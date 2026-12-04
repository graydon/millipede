module

public import Millipede.Object.Module
public import Millipede.Object.ElfRel.Objects
public import Millipede.Compile.CCheck

@[expose] public section

/-!
# Modules that call C functions

A module may call C functions, which only the system linker resolves. `x64TgtC` is the x64 module
target whose selector accepts such calls: it selects each one as a System V `call` of the C
function's symbol. `compileC` compiles a module on it and checks each C call against the module's
declarations of its C functions. The stack that a compiled function records counts the declared
stack of each C call it makes, because a module's stacks come from `Lin.needsFrom`.

`objectC` links compiled modules for the system linker. It runs the checks of Millipede's own
link, keeps the functions the entry function reaches, and concatenates their objects and the
modules' buffers into one relocatable object, in which the C functions are undefined symbols. The
system linker links that object with the C code, starting at the entry function, and the object
declares the entry function's recorded stack.
-/

namespace Millipede.Mod

/-- Whether a call of a C function in the module view `P` is made with `rsp` a multiple of 16. The
standard convention rounds the frame of a function by whether it contains `ret`, assuming that a
function containing `ret` is entered by a `call` and one without it is the entry function, which
the process starts with `rsp` a multiple of 16. Every function of a module but the entry function
is entered by a `call`, so each of them that makes a call must contain `ret`, and the entry
function must not. -/
def alignOkMod (P : Lin.Prog) : Bool :=
  P.funs.all fun fn =>
    if fn.name == entrySym then !X64.returns fn else !X64.makesCall fn || X64.returns fn

/-- The x64 platform of a module that calls C functions, which accepts a C call when the module's
frames keep `rsp` aligned at calls (`alignOkMod`). -/
def cPlatMod : X64.Plat :=
  Compile.cPlatOf alignOkMod
    "module: a function other than the entry function makes a call and does not return, or the entry function returns, so a call of a C function would not be aligned"

/-- The x64 module target under options `o` whose selector accepts calls of C functions, which
only the system linker resolves. It is `x64Tgt o` with the selector and the instruction counts of
the platform `cPlatMod`, so the budget check of a module counts the instructions of each C call.
Its options key is that of `x64Tgt o`, so modules compiled on either target link together. -/
def x64TgtC (o : Compile.Options) : Tgt :=
  let k := Compile.x64K o
  let c := Compile.x64C o
  { x64Tgt o with
    selFast := fun lvo V T fs _ _ =>
      { X64.selector k c o.sel lvo cPlatMod (P := V) with
        instr := fun P => X64.selInstrArr k c o.sel lvo T fs P (pl := cPlatMod) }
    counts := fun lvo => X64.counts k c o.sel lvo cPlatMod
    insFast := fun lvo T _ _ V => X64.instrsArr k c o.sel lvo T V (pl := cPlatMod) }

/-- Whether `n` may name a C function of a module. The renaming of a module's object changes every
name of the form of a selected function's symbol or a buffer's symbol, so a C function with such a
name would be called at the module's own function or buffer. -/
def cNameOk (n : String) : Bool := (fnNum? n).isNone && (dataNum? n).isNone

/-- Whether the declarations `exts` of the C functions name each of them as `cNameOk` allows and
every instruction of the functions `fns` agrees with them, as `Comp.X64.cCallsOk` checks of a whole
program. -/
def cCallsOkFns (exts : List (String × CExt)) (fns : List Lin.Fn) : Bool :=
  exts.all (cNameOk ·.1) && fns.all fun fn => fn.code.all (Comp.X64.cInstrOk exts)

/-- Compiles module `s` under options `o` for the system linker, with the signatures `sigs` of the
functions it imports and the declarations `exts` of the C functions it calls. -/
def compileC (o : Compile.Options) (exts : List (String × CExt)) (s : Src)
    (sigs : String → Option Sig) : Except String Out :=
  compileCalls (x64TgtC o) o (cCallsOkFns exts) s sigs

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

end Millipede

namespace Millipede.Mod

/-- The object that `objectC` writes for the compiled modules `ms` on target `T`, with the entry
function's recorded stack. It runs the checks of `linkChecks`, orders the modules as `linkImage`
does, keeps the functions that the entry function reaches, each with the global symbol of its C
name when C may call it (`Out.cObjs`), and concatenates their objects and the modules' buffers. -/
def objectCObj (T : Tgt) (ms : List Out) : Except String (Obj × Nat) := do
  linkChecks T ms
  let ms ← if inOrder ms (ownerIn ms) then pure ms else orderOuts ms
  let fns := fnsOf ms
  let idx := idxOf fns
  let some main := idx[entrySym]? | throw "link: no entry function"
  let fc := fcOf fns
  let keep := markedAt (reachMarks fc main)
  unless keepFcOk fc keep main do throw "link: a function calls one that comes after it"
  let kept := keptIn idx keep
  let objs := ms.flatMap fun m =>
    m.cObjs.filter (fun ob => ob.symbols.any fun sy => kept sy.name) ++ [m.dobj]
  unless Link.namesNodup (objs.flatMap fun ob => ob.symbols.map (·.name)) do
    throw "link: two objects define one name"
  pure (Obj.concat objs, ((fns[main]?).map (·.1.stack)).getD 0)

/-- Links the compiled modules `ms` for the system linker on target `T`: it writes the object of
`objectCObj` as one relocatable ELF object, whose undefined symbols are the C functions. The object
starts at the entry function and declares the entry function's recorded stack. -/
def objectC (T : Tgt) (ms : List Out) : Except String Compile.SysObject := do
  let (obj, stack) ← objectCObj T ms
  let bytes ← ElfRel.writeByteArray ElfRel.x64 obj
  pure ⟨bytes, entrySym, stack⟩

end Millipede.Mod
