module

public import Millipede.Top.ModFront
public import Millipede.Object.ModuleFile
public import Millipede.Object.ModuleC

@[expose] public section

/-!
# Module build units

A build unit is the part of compiling one module that the frontend does once, written to a file so
that `mpc --build` can finish the compile without Lean. `Mod.build` checks a module's exports,
checks each import's block against the signature of the module that exports it, runs the front on
the module's Core functions and compiles the result with the backend. Only the check of the
import blocks reads the other modules' signatures, so `ModUnit.of` runs everything else when the
unit is written and keeps the front's lowered module, the size of each import's block, the module's
C functions and its declarations. `ModUnit.build` runs the rest when the signatures are known.

A Core function's body holds Lean propositions and cannot be written to a file, so the unit holds
the lowered module, and the Core passes it ran under are fixed when the unit is written. The unit
also names the program, its safety theorem and the theorem that its modules fit together, for the
ledger.

Theorem map:
- `Mod.front_opt`: the front reads only the Core passes of its options.
- `ModUnit.firstOver_eq`: the stored blocks find the import that `ModSrc.firstBlockOver` finds.
- `ModUnit.build_eq`: building a unit that `ModUnit.of` wrote is `Mod.build` on the module, with
  the backend options of the build and the Core passes of the write. It rests on the two lemmas
  above. `ModUnit.buildAll_eq` lifts it to a list of modules compiled in order.
- `ModUnitFile.read_write`: reading a unit file gives back the unit written.
-/

namespace Millipede

/-- What `Mod.build` needs of one module once its front has run. This is data, written to a
build unit file by `#mp_emit_mods` and compiled by `mpc --build`. -/
structure ModUnit where
  /-- the module's name -/
  name : String
  /-- the Core passes the front ran -/
  opt : Opt.Config
  /-- the module after the front, as `Mod.front` gives it -/
  src : Mod.Src
  /-- each import's name with the block that a call of it pushes, in the order of the imports -/
  blocks : List (String × Nat)
  /-- the C functions the module calls, with what it assumes of each -/
  cImports : List (String × CExt)
  /-- the declaration that each own function and each import was built from, by table name -/
  decls : List (String × Mod.Decl)
  /-- the program's name and description, for the ledger -/
  prog : String × String := ("", "")
  /-- the theorems the ledger names: the program's safety theorem and the one that its module
  sources fit together -/
  thms : List String := []

namespace Mod

/-- The front reads only the Core passes of its options, so two options with the same passes give
the same front. -/
theorem front_opt {o o' : Compile.Options} (h : o.opt = o'.opt) (m : ModSrc) :
    front o m = front o' m := by
  simp only [front, frontUnit, driverSplitRefL_eq]
  unfold frontOptions driverSplitRef optimized; rw [h]

end Mod

namespace ModUnit

/-- The first import among `blocks` whose block exceeds the stack its signature in `sigs`
records. -/
def firstOver (blocks : List (String × Nat)) (sigs : String → Option Mod.Sig) : Option String :=
  (blocks.find? fun b => match sigs b.1 with
    | some sg => !decide (b.2 ≤ sg.stack)
    | none => false).map (·.1)

/-- The blocks of the imports of module `m`, by name. -/
def blocksOf (m : ModSrc) : List (String × Nat) := m.imports.map fun f => (f.name, m.importBlock f)

/-- The stored blocks find the same import as `ModSrc.firstBlockOver`. -/
theorem firstOver_eq (m : ModSrc) (sigs : String → Option Mod.Sig) :
    firstOver (blocksOf m) sigs = m.firstBlockOver sigs := by
  simp only [firstOver, blocksOf, ModSrc.firstBlockOver, List.find?_map, Option.map_map]
  rfl

/-- The unit of module `m` under options `o`, with the program's name and description `prog` and
the theorems `thms` for the ledger. It runs the checks of `Mod.build` that read only `m`, with the
same refusals, and the front. -/
def of (o : Compile.Options) (m : ModSrc) (prog : String × String := ("", ""))
    (thms : List String := []) : Except String ModUnit := do
  unless m.exports.all m.exportConvOk do
    throw s!"module {m.name}: export {(m.exports.find? (!m.exportConvOk ·)).getD ""} has a slice parameter that its length does not follow"
  let s ← Mod.front o m
  pure { name := m.name, opt := o.opt, src := s, blocks := blocksOf m, cImports := m.cImports,
         decls := m.decls, prog, thms }

/-- Compiles unit `u` with the backend options of `o` and the unit's Core passes against the
signatures `sigs`: the rest of `Mod.build` after the front. -/
def build (u : ModUnit) (o : Compile.Options) (sigs : String → Option Mod.Sig) :
    Except String Mod.Out := do
  let o := { o with opt := u.opt }
  if let some f := firstOver u.blocks sigs then
    throw s!"module {u.name}: the block that a call of import {f} pushes exceeds the stack its signature records"
  let out ← if u.cImports.isEmpty then Mod.compile (Mod.x64Tgt o) o u.src sigs
    else Mod.compileC o u.cImports u.src sigs
  pure (out.recordDecls u.decls)

/-- Building a unit that `ModUnit.of` wrote under options `o` is `Mod.build` on its module, with
the backend options of `o'` and the Core passes of `o`. The checks that read only the module ran
when the unit was written and the front reads only the Core passes (`Mod.front_opt`), so what is
left is the check of the import blocks (`firstOver_eq`) and the backend. -/
theorem build_eq {o : Compile.Options} {m : ModSrc} {prog : String × String} {thms : List String}
    {u : ModUnit} (h : of o m prog thms = .ok u) (o' : Compile.Options)
    (sigs : String → Option Mod.Sig) :
    u.build o' sigs = Mod.build { o' with opt := o.opt } m sigs := by
  have hf := Mod.front_opt (o := o) (o' := { o' with opt := o.opt }) rfl m
  unfold of at h
  unfold build Mod.build
  -- the checks that read only the module passed when the unit was written
  cases hw : m.exports.all m.exportConvOk <;>
    simp only [hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ↓reduceIte, Bool.false_eq_true] at h ⊢ <;> try cases h
  -- the front ran, and the unit holds its result
  rw [← hf]
  cases hfr : Mod.front o m with
  | error e => rw [hfr] at h; cases h
  | ok s =>
    rw [hfr] at h
    cases h
    simp only [firstOver_eq]
    cases m.firstBlockOver sigs <;> rfl

/-- The units `us` compiled in order by `ModUnit.build` with options `o`, each against the
signatures that the units before it export, or the first refusal. -/
def buildAll (o : Compile.Options) (us : List ModUnit) : Except String (List Mod.Out) :=
  us.foldlM (fun outs u => do pure (outs ++ [← u.build o (Mod.sigsOf outs)])) []

/-- The units of the modules `ms` under options `o`, each with `prog` and `thms`. -/
def ofAll (o : Compile.Options) (ms : List ModSrc) (prog : String × String := ("", ""))
    (thms : List String := []) : Except String (List ModUnit) :=
  ms.mapM fun m => of o m prog thms

/-- Building the units of modules in order is `Mod.buildAll` on the modules, with the backend
options of the build and the Core passes of the write. -/
theorem buildAll_eq {o : Compile.Options} {ms : List ModSrc} {prog : String × String}
    {thms : List String} {us : List ModUnit} (h : ofAll o ms prog thms = .ok us)
    (o' : Compile.Options) : buildAll o' us = Mod.buildAll { o' with opt := o.opt } ms := by
  unfold buildAll Mod.buildAll
  -- induction over the modules with the outputs so far as the accumulator
  suffices ∀ acc : List Mod.Out, us.foldlM (fun outs u => do pure (outs ++ [← u.build o' (Mod.sigsOf outs)])) acc =
      ms.foldlM (fun outs m => do pure (outs ++ [← Mod.build { o' with opt := o.opt } m (Mod.sigsOf outs)])) acc from
    this []
  intro acc
  induction ms generalizing us acc with
  | nil =>
    simp only [ofAll, List.mapM_nil, pure, Except.pure] at h
    cases h; rfl
  | cons m ms ih =>
    simp only [ofAll, List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hm : of o m prog thms with
    | error e => rw [hm] at h; cases h
    | ok u =>
      rw [hm] at h
      cases hr : List.mapM (fun m => of o m prog thms) ms with
      | error e => rw [hr] at h; cases h
      | ok us' =>
        rw [hr] at h
        cases h
        simp only [List.foldlM_cons, build_eq hm o', bind, Except.bind]
        cases Mod.build { o' with opt := o.opt } m (Mod.sigsOf acc) with
        | error e => rfl
        | ok out => exact ih hr _

end ModUnit

/-! ## Build unit files

A build unit file starts with the bytes `MPB\0` and the version of the module files, and holds
the unit's fields with the encodings of the module files. -/

namespace ModUnitFile

open UnitFile ModuleFile

/-- A named block. -/
def encBlock (x : String × Nat) (r : List UInt8) : List UInt8 := encStr x.1 (encNat x.2 r)

/-- Reads a named block. -/
def decBlock : Dec (String × Nat) :=
  Dec.bind decStr fun n => Dec.bind decNat fun b => Dec.pure (n, b)

theorem decBlock_encBlock (x : String × Nat) (r : List UInt8) :
    decBlock (encBlock x r) = .ok (x, r) := by
  simp [decBlock, encBlock, Dec.bind, decStr_encStr, decNat_encNat, Dec.pure]

/-- A unit's fields. -/
def encUnit (u : ModUnit) (r : List UInt8) : List UInt8 :=
  encStr u.name (encOptConfig u.opt (encSrc u.src (encList encBlock u.blocks
    (encList encCExt u.cImports (encList encNamedDecl u.decls (encStr u.prog.1 (encStr u.prog.2
    (encList encStr u.thms r))))))))

/-- Reads a unit's fields. -/
def decUnit : Dec ModUnit :=
  Dec.bind decStr fun name => Dec.bind decOptConfig fun opt => Dec.bind decSrc fun src =>
  Dec.bind (decList decBlock) fun blocks => Dec.bind (decList decCExt) fun cImports =>
  Dec.bind (decList decNamedDecl) fun decls => Dec.bind decStr fun p1 => Dec.bind decStr fun p2 =>
  Dec.bind (decList decStr) fun thms =>
  Dec.pure ⟨name, opt, src, blocks, cImports, decls, (p1, p2), thms⟩

theorem decUnit_encUnit (u : ModUnit) (r : List UInt8) : decUnit (encUnit u r) = .ok (u, r) := by
  simp [decUnit, encUnit, Dec.bind, decStr_encStr, decOptConfig_encOptConfig, decSrc_encSrc,
    decList_encList _ (fun x _ r => decBlock_encBlock x r),
    decList_encList _ (fun x _ r => decCExt_encCExt x r),
    decList_encList _ (fun x _ r => decNamedDecl_encNamedDecl x r),
    decList_encList _ (fun x _ r => decStr_encStr x r), Dec.pure]

/-- The build unit file of `u`. -/
def write (u : ModUnit) : List UInt8 := writeWith 0x42 encUnit u

/-- Reads a build unit file. -/
def read (bs : List UInt8) : Except String ModUnit := readWith 0x42 "build unit" decUnit bs

theorem read_write (u : ModUnit) : read (write u) = .ok u := readWith_writeWith decUnit_encUnit u

end ModUnitFile

/-! ## Writing, building and linking units -/

namespace ModUnit

/-- The source of a program `p` that has no library of named functions, as one module named
`name` that holds every function the program calls and the root program. -/
def oneSrc (name : String) (p : Program) : ModSrc :=
  { name, own := Mod.coreDefs p, exports := [], imports := [], cImports := [], root := some p }

/-- Writes the units of the modules `ms` of program `p` under options `o` to the directory `dir`,
one file `NAME.mpb` for each module and the list `modules.txt` of the files in the order of
compilation. Each module declares the C functions of `p`. It writes nothing when a module is
refused, and returns the number of units. -/
def writeAll (o : Compile.Options) (dir : String) (p : Program) (ms : List ModSrc)
    (prog : String × String) (thms : List String) : IO (Except String Nat) := do
  match ofAll o (ms.map fun m => { m with cImports := p.cExts }) prog thms with
  | .error e => return .error e
  | .ok us =>
    IO.FS.createDirAll dir
    for u in us do
      IO.FS.writeBinFile (System.FilePath.mk dir / (u.name ++ ".mpb")) ⟨(ModUnitFile.write u).toArray⟩
    IO.FS.writeFile (System.FilePath.mk dir / "modules.txt")
      (String.join (us.map fun u => u.name ++ ".mpb\n"))
    return .ok us.length

/-- What the link of compiled modules gives: an executable image, or an object for the system
linker when the modules call C functions. -/
inductive Linked where
  /-- the bytes of an executable ELF file -/
  | image (bytes : List UInt8)
  /-- a relocatable object, its entry symbol and its stack bound -/
  | object (obj : Compile.SysObject)

/-- Links the outputs `outs` of the units `us` under options `o`: with Millipede's linker when no
unit declares C functions, and with `Mod.objectC` for the system linker otherwise. -/
def link (o : Compile.Options) (us : List ModUnit) (outs : List Mod.Out) : Except String Linked :=
  let o := { o with opt := ((us.head?.map (·.opt)).getD o.opt) }
  if us.all (·.cImports.isEmpty) then (Mod.link (Mod.x64Tgt o) outs).map .image
  else (Mod.objectC (Mod.x64TgtC o) outs).map .object

/-- The stack that the entry function among the compiled modules `outs` records, which counts the
stacks of the functions it calls. -/
def entryStack (outs : List Mod.Out) : Option Nat :=
  ((outs.flatMap (·.exports)).find? (·.name == Mod.entrySym)).map (·.stack)

/-- The assumption ledger of the units `us`, compiled to `outs` and linked into `size` bytes, which
`what` describes. It names the program's safety theorem, the theorem that its modules fit
together, the theorems that tie each unit to `Mod.build`, and the open statement that would make
the bytes sound. -/
def ledger (us : List ModUnit) (outs : List Mod.Out) (what : String) (size : Nat) : String :=
  let prog := (us.head?.map (·.prog)).getD ("", "")
  let thms := (us.flatMap (·.thms)).eraseDups
  "\n".intercalate [
    "Millipede assumption ledger",
    "",
    s!"program   : {prog.1} -- {prog.2}",
    s!"target    : {x64Linux.name}",
    s!"output    : {what}, {size} bytes, from {us.length} build units: {" ".intercalate (us.map (·.name))}",
    s!"C imports : {let cs := (us.flatMap (·.cImports)).map (·.1) |>.eraseDups; if cs.isEmpty then "none" else ", ".intercalate cs}",
    s!"theorems  : {if thms.isEmpty then "NONE" else ", ".intercalate thms}",
    s!"stack     : {match entryStack outs with
      | some n => s!"the entry function records a stack size of {n} bytes"
      | none => "no entry function"}",
    "",
    "== What is proved about these bytes ==",
    "Each module was compiled by Mod.build: ModUnit.build_eq says that compiling a build unit is",
    "Mod.build on the module it was written from, and ModUnitFile.read_write that the file holds that",
    "unit. The theorems above say that the program is safe and, for several modules, that their",
    "sources fit together (Mod.Resolved, which gives LinkSrc). That such modules link to bytes sound",
    "for the program is ModulesSound.Statement (ModulesSoundC.Statement with C functions), which is",
    "NOT PROVED.",
    "",
    "== Trusted ==",
    "The Lean kernel and compiler, the ISA, loader and system-call models, and the system linker and",
    "the C functions' declarations when the output is an object.",
    ""]

end ModUnit

end Millipede
