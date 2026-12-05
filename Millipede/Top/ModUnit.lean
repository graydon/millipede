module

public import Millipede.Top.ModFrontL
public import Millipede.Object.ModuleFile

@[expose] public section

/-!
# Module build units

A build unit is the part of compiling one module that the frontend does once, written to a file so
that `mpc --build` can finish the compile without Lean. `Mod.build` runs the front on the module's
library, compiles the result with the backend against the signatures that its imports' interfaces
give, and then checks that every export can be called from another module. `ModUnit.of` runs the
front when the unit is written and keeps the front's lowered module, each import's name, convention
and stack ceiling, the export names and the declarations, so `ModUnit.build` compiles a unit without
any other unit's output.

A Core function's body holds Lean propositions and cannot be written to a file, so the unit holds
the lowered module, and the Core passes it ran under are fixed when the unit is written. The unit
also names the program and its safety theorem, for the ledger.

Theorem map:
- `Mod.front_opt`: the front reads only the Core passes of its options.
- `ModUnit.callable_eq`: the stored export names give the export check of `Mod.build`.
- `ModUnit.build_eq`: building a unit that `ModUnit.of` wrote is `Mod.build` on the module, with the
  backend options of the build and the Core passes of the write. It rests on the two lemmas
  above. `ModUnit.buildAll_eq` lifts it to a list of modules.
- `ModUnitFile.read_write`: reading a unit file gives back the unit written.
-/

namespace Millipede

/-- What `Mod.build` needs of one module once its front has run. This is data, written to a
build unit file and compiled by `mpc --build`. -/
structure ModUnit where
  /-- the module's name -/
  name : String
  /-- the Core passes the front ran -/
  opt : Opt.Config
  /-- the module after the front, as `Mod.front` gives it -/
  src : Mod.Src
  /-- each import's name, convention and stack ceiling, from its interface, in order -/
  imports : List (String × SigConv × Nat)
  /-- the names of the module's exports -/
  exports : List String
  /-- the declaration that each own function and each import was built from, by table name -/
  decls : List (String × Mod.Decl)
  /-- the static stacks the module's source allows its compiled functions -/
  stacks : Mod.StackLimits
  /-- the program's name and description, for the ledger -/
  prog : String × String := ("", "")
  /-- the theorems the ledger names -/
  thms : List String := []

namespace Mod

/-- The front reads only the Core passes of its options, so two options with the same passes give
the same front. -/
theorem front_opt {o o' : Compile.Options} (h : o.opt = o'.opt) (m : ModSrcI) :
    front o m = front o' m := by
  simp only [front, libOpt, h]

end Mod

namespace ModUnit

/-- Whether the compiled signature `sg` may be called from another module when it carries one of
the names `exports`, as `Mod.exportCallable` decides. -/
def callable (exports : List String) (sg : Mod.Sig) : Bool :=
  !exports.any (· == sg.name) || decide (sg.rets ≤ 2)

/-- The stored export names decide `Mod.exportCallable`. -/
theorem callable_eq (m : ModSrcI) : callable m.exportNames = Mod.exportCallable m := by
  funext sg
  simp only [callable, Mod.exportCallable, ModSrcI.exportNames, List.any_map, Function.comp_def]

/-- The unit of module `m` under options `o`, with the program's name and description `prog` and
the theorems `thms` for the ledger. It runs the front, with the refusals of `Mod.build`'s front. -/
def of (o : Compile.Options) (m : ModSrcI) (prog : String × String := ("", ""))
    (thms : List String := []) : Except String ModUnit := do
  unless m.cImports.isEmpty do
    throw s!"module {m.name}: a build unit does not record the declarations of C functions"
  let s ← Mod.front o m
  pure { name := m.name, opt := o.opt, src := s, imports := m.importDecls, exports := m.exportNames,
         decls := m.decls, stacks := Mod.stackLimits m, prog, thms }

/-- Compiles unit `u` with the backend options of `o` and the unit's Core passes against the
signatures its imports give: the rest of `Mod.buildPart` after the front. -/
def build (u : ModUnit) (o : Compile.Options) : Except String Mod.Out := do
  let o := { o with opt := u.opt }
  let out ← Mod.compile (Mod.x64Tgt o) o u.src ((Mod.x64Tgt o).importSigs u.imports)
  unless out.exports.all (callable u.exports) && u.exports.all (fun n => out.exports.any (·.name == n)) do
    throw s!"module {u.name}: an export has no compiled function or more than two result words"
  u.stacks.check u.name out
  pure (out.recordDecls u.decls)

/-- Building a unit that `ModUnit.of` wrote under options `o` is `Mod.buildPart` on its part, with
the backend options of `o'` and the Core passes of `o`. The front reads only the Core passes
(`Mod.front_opt`) and ran when the unit was written, and the stored export names give the check
that remains (`callable_eq`). -/
theorem build_eq {o : Compile.Options} {m : ModSrcI} {prog : String × String} {thms : List String}
    {u : ModUnit} (h : of o m prog thms = .ok u) (o' : Compile.Options) :
    u.build o' = Mod.buildPart { o' with opt := o.opt } m := by
  have hf := Mod.front_opt (o := o) (o' := { o' with opt := o.opt }) rfl m
  have hc : m.cImports.isEmpty = true := by
    cases hc : m.cImports.isEmpty
    · simp [of, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  unfold of at h
  simp only [hc] at h
  unfold build Mod.buildPart
  simp only [hc, ite_true]
  -- the front ran when the unit was written, and the unit holds its result
  rw [← hf]
  cases hfr : Mod.front o m with
  | error e => rw [hfr] at h; cases h
  | ok s =>
    rw [hfr] at h
    cases h
    simp only [callable_eq]; rfl

/-- The units `us` compiled by `ModUnit.build` with options `o`, each on its own, or the first
refusal. -/
def buildAll (o : Compile.Options) (us : List ModUnit) : Except String (List Mod.Out) :=
  us.mapM (·.build o)

/-- The units of the parts of the modules `ms` under options `o`, each with `prog` and `thms`,
after each module's checks (`Mod.checkModule`). -/
def ofAll (o : Compile.Options) (ms : List ModSrcI) (prog : String × String := ("", ""))
    (thms : List String := []) : Except String (List ModUnit) := do
  ms.forM Mod.checkModule
  (ms.flatMap ModSrcI.parts).mapM fun m => of o m prog thms

/-- Building the units of modules in order is `Mod.buildAll` on the modules, with the backend
options of the build and the Core passes of the write. -/
theorem buildAll_eq {o : Compile.Options} {ms : List ModSrcI} {prog : String × String}
    {thms : List String} {us : List ModUnit} (h : ofAll o ms prog thms = .ok us)
    (o' : Compile.Options) : buildAll o' us = Mod.buildAll { o' with opt := o.opt } ms := by
  unfold ofAll at h
  unfold buildAll Mod.buildAll Mod.buildParts
  -- the checks passed when the units were written
  cases hc : ms.forM Mod.checkModule with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    simp only [hc, bind, Except.bind] at h ⊢
    -- induction over the parts
    generalize ms.flatMap ModSrcI.parts = ps at h
    induction ps generalizing us with
    | nil => simp only [List.mapM_nil, pure, Except.pure] at h; cases h; rfl
    | cons p ps ih =>
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
      cases hm : of o p prog thms with
      | error e => rw [hm] at h; cases h
      | ok u =>
        rw [hm] at h
        cases hr : List.mapM (fun m => of o m prog thms) ps with
        | error e => rw [hr] at h; cases h
        | ok us' =>
          rw [hr] at h
          cases h
          simp only [List.mapM_cons, build_eq hm o', ih hr]

end ModUnit

/-! ## Build unit files

A build unit file starts with the bytes `MPB\0` and the version of the module files, and holds
the unit's fields with the encodings of the module files. -/

namespace ModUnitFile

open UnitFile ModuleFile

/-- An import's name, convention and stack ceiling. -/
def encImp (x : String × SigConv × Nat) (r : List UInt8) : List UInt8 :=
  encStr x.1 (encConv x.2.1 (encNat x.2.2 r))

/-- Reads an import's name, convention and stack ceiling. -/
def decImp : Dec (String × SigConv × Nat) :=
  Dec.bind decStr fun n => Dec.bind decConv fun c => Dec.bind decNat fun k => Dec.pure (n, c, k)

theorem decImp_encImp (x : String × SigConv × Nat) (r : List UInt8) :
    decImp (encImp x r) = .ok (x, r) := by
  simp [decImp, encImp, Dec.bind, decStr_encStr, decConv_encConv, decNat_encNat, Dec.pure]

/-- A function's name and stack limit. -/
def encLimit (x : String × Nat) (r : List UInt8) : List UInt8 := encStr x.1 (encNat x.2 r)

/-- Reads a function's name and stack limit. -/
def decLimit : Dec (String × Nat) :=
  Dec.bind decStr fun n => Dec.bind decNat fun k => Dec.pure (n, k)

/-- A part's stack limits. -/
def encStackLimits (l : Mod.StackLimits) (r : List UInt8) : List UInt8 :=
  encOpt encNat l.all (encList encLimit l.exports r)

/-- Reads a part's stack limits. -/
def decStackLimits : Dec Mod.StackLimits :=
  Dec.bind (decOpt decNat) fun all => Dec.bind (decList decLimit) fun exports => Dec.pure ⟨all, exports⟩

theorem decStackLimits_encStackLimits (l : Mod.StackLimits) (r : List UInt8) :
    decStackLimits (encStackLimits l r) = .ok (l, r) := by
  have hl : ∀ (x : String × Nat) r, decLimit (encLimit x r) = .ok (x, r) := fun x r => by
    simp [decLimit, encLimit, Dec.bind, decStr_encStr, decNat_encNat, Dec.pure]
  simp [decStackLimits, encStackLimits, Dec.bind, Dec.pure,
    decOpt_encOpt _ (fun a _ r => decNat_encNat a r), decList_encList _ (fun x _ r => hl x r)]

/-- A unit's fields. -/
def encUnit (u : ModUnit) (r : List UInt8) : List UInt8 :=
  encStr u.name (encOptConfig u.opt (encSrc u.src (encList encImp u.imports
    (encList encStr u.exports (encList encNamedDecl u.decls (encStackLimits u.stacks
    (encStr u.prog.1 (encStr u.prog.2 (encList encStr u.thms r)))))))))

/-- Reads a unit's fields. -/
def decUnit : Dec ModUnit :=
  Dec.bind decStr fun name => Dec.bind decOptConfig fun opt => Dec.bind decSrc fun src =>
  Dec.bind (decList decImp) fun imports => Dec.bind (decList decStr) fun exports =>
  Dec.bind (decList decNamedDecl) fun decls => Dec.bind decStackLimits fun stacks =>
  Dec.bind decStr fun p1 => Dec.bind decStr fun p2 => Dec.bind (decList decStr) fun thms =>
  Dec.pure ⟨name, opt, src, imports, exports, decls, stacks, (p1, p2), thms⟩

theorem decUnit_encUnit (u : ModUnit) (r : List UInt8) : decUnit (encUnit u r) = .ok (u, r) := by
  simp [decUnit, encUnit, Dec.bind, decStr_encStr, decOptConfig_encOptConfig, decSrc_encSrc,
    decList_encList _ (fun x _ r => decImp_encImp x r),
    decList_encList _ (fun x _ r => decNamedDecl_encNamedDecl x r),
    decList_encList _ (fun x _ r => decStr_encStr x r), decStackLimits_encStackLimits, Dec.pure]

/-- The build unit file of `u`. -/
def write (u : ModUnit) : List UInt8 := writeWith 0x42 encUnit u

/-- Reads a build unit file. -/
def read (bs : List UInt8) : Except String ModUnit := readWith 0x42 "build unit" decUnit bs

theorem read_write (u : ModUnit) : read (write u) = .ok u := readWith_writeWith decUnit_encUnit u

end ModUnitFile

/-! ## Writing, building and linking units -/

namespace ModUnit

/-- Writes the units of the modules `ms` under options `o` to the directory `dir`, one file
`NAME.mpb` for each module and the list `modules.txt` of the files in the order of compilation. It
writes nothing when a module is refused, and returns the number of units. -/
def writeAll (o : Compile.Options) (dir : String) (ms : List ModSrcI)
    (prog : String × String) (thms : List String) : IO (Except String Nat) := do
  match ofAll o ms prog thms with
  | .error e => return .error e
  | .ok us =>
    IO.FS.createDirAll dir
    for u in us do
      IO.FS.writeBinFile (System.FilePath.mk dir / (u.name ++ ".mpb")) ⟨(ModUnitFile.write u).toArray⟩
    IO.FS.writeFile (System.FilePath.mk dir / "modules.txt")
      (String.join (us.map fun u => u.name ++ ".mpb\n"))
    return .ok us.length

/-- Links the outputs `outs` of the units `us` under options `o` with Millipede's linker into the
bytes of an executable file. -/
def link (o : Compile.Options) (us : List ModUnit) (outs : List Mod.Out) : Except String (List UInt8) :=
  let o := { o with opt := ((us.head?.map (·.opt)).getD o.opt) }
  Mod.link (Mod.x64Tgt o) outs

/-- The stack that the entry function among the compiled modules `outs` records, which counts the
stacks of the functions it calls. -/
def entryStack (outs : List Mod.Out) : Option Nat :=
  ((outs.flatMap (·.exports)).find? (·.name == Mod.entrySym)).map (·.stack)

/-- The assumption ledger of the units `us`, compiled to `outs` and linked into `size` bytes, which
`what` describes. It names the program's safety theorem, the theorems that tie each unit to
`Mod.build`, and the open statement that would make the bytes sound. -/
def ledger (us : List ModUnit) (outs : List Mod.Out) (what : String) (size : Nat) : String :=
  let prog := (us.head?.map (·.prog)).getD ("", "")
  let thms := (us.flatMap (·.thms)).eraseDups
  "\n".intercalate [
    "Millipede assumption ledger",
    "",
    s!"program   : {prog.1} -- {prog.2}",
    s!"target    : {x64Linux.name}",
    s!"output    : {what}, {size} bytes, from {us.length} build units: {" ".intercalate (us.map (·.name))}",
    s!"theorems  : {if thms.isEmpty then "NONE" else ", ".intercalate thms}",
    s!"stack     : {match entryStack outs with
      | some n => s!"the entry function records a stack size of {n} bytes"
      | none => "no entry function"}",
    "",
    "== What is proved about these bytes ==",
    "Each module was compiled by Mod.build: ModUnit.build_eq says that compiling a build unit is",
    "Mod.build on the module it was written from, and ModUnitFile.read_write that the file holds that",
    "unit. The theorems above say that the program is safe. That modules compiled by Mod.build link",
    "to bytes sound for the program is modulesI_sound, which rests on BuildISim.Statement, which is",
    "NOT PROVED.",
    "",
    "== Trusted ==",
    "The Lean kernel and compiler, and the ISA, loader and system-call models.",
    ""]

end ModUnit

end Millipede
