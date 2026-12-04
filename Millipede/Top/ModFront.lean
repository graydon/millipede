module

public import Millipede.Top.Modules
public import Millipede.Top.RefExtras
public import Millipede.Top.RefImports
public import Millipede.Extern.CExt
public import Millipede.Compile.RefDef
public import Millipede.Object.ModuleC

@[expose] public section

/-!
# The compiler of one module

`Mod.build` compiles one module from its own source alone. The source is the module's own Core
functions, the interface definitions of the functions it imports, whose bodies serve as their
specifications, and, for the last module of a link, the root program. The compile also reads the
signatures that the earlier modules' compiles recorded for the functions they export, and nothing
else of them.

`Mod.front` is the part before the backend. It runs the Core passes on the module's program, with
the imported functions as added functions whose bodies the passes keep at their call sites, lowers
it, splits off the functions of the imports and returns the module's own unit. A module with a
root program is compiled as that program, whose module holds the entry function. A module without
one is compiled as a program that does nothing, with its own functions added, so each of them is
lowered and exported. `Mod.build` then compiles the unit and records the module's declarations in
the output. A module that declares no C functions is compiled with `Mod.compile` for Millipede's
linker, and one that declares C functions with `Mod.compileC` for the system linker, which resolves
the calls of those functions.

Before the front, `Mod.build` refuses a module unless every export can cross a module boundary and
every import's block fits in the stack its signature records. An export crosses when each parameter
passed by value is kept in a frame slot, which `ModSrc.ExportsFit` states, and each reference
parameter lends the whole of its type's bytes, a slice parameter all its cells. The front compiles an export with a reference view in place, so
its code takes each referent's address, writes its `&mut` referents and returns only its declared
result, and the build refuses such an export when a `&mut` referent or its result has padding,
whose bytes Core does not fix. Every other export is compiled as a callee by value and must take only
words and return no result through memory (`ModSrc.exportConvOk`). A call of an import pushes the
block of the import's reference view, or of a call by value for a function without reference
parameters, and `ModSrc.ImportBlocksFit` says that block fits. `Mod.build_fits` gives both facts
from a successful build, and `Mod.build_conv` gives the word conventions of the exports without a
reference view.

The front keeps every import from the inliner, so a call of an imported function stays a call into
the module that exports it, while the module's own functions may still be inlined. The own
functions of a module without a root program are lowered as they are written, so the Core passes
optimise only the root program and the functions it reaches.
-/

namespace Millipede

/-- The source of one module as its compiler sees it. This is data. -/
structure ModSrc where
  /-- the module's name -/
  name : String
  /-- the module's own Core functions -/
  own : FnTable
  /-- the names of the own functions that other modules and C may call -/
  exports : List String
  /-- the interface definitions of the imported functions, whose bodies serve as specifications -/
  imports : FnTable
  /-- the C functions the module calls, with what it assumes of each -/
  cImports : List (String × CExt)
  /-- the root program, which only the last module of a link holds -/
  root : Option Program
  /-- the declaration that each own function and each import was built from, by table name, for
  the functions whose declaration the emitter knows -/
  decls : List (String × Mod.Decl) := []
  /-- the reference view of each own function and import with reference parameters, which gives
  the modes of its parameters -/
  refs : List RefDef := []

/-- Function `f` is one of the module's own functions and is exported. -/
def ModSrc.Public (m : ModSrc) (f : FnDef) : Prop := f ∈ m.own ∧ f.name ∈ m.exports

/-- The reference view that module `m` records for the function named `n`, if it has reference
parameters. -/
def ModSrc.refOf (m : ModSrc) (n : String) : Option RefDef := m.refs.find? (·.name == n)

/-- The convention module `m` records for its own function named `n`: that of its reference view
when it has one, and that of its function with parameters by value otherwise. -/
def ModSrc.convOf (m : ModSrc) (n : String) : Option SigConv :=
  match m.refOf n with
  | some d => some d.conv
  | none => (m.own.get? n).map FnDef.conv

/-- The reference views of module `m`'s exports, which the front compiles in place. -/
def ModSrc.exportRefs (m : ModSrc) : List RefDef := m.refs.filter fun d => m.exports.contains d.name

/-- A module none of whose exports has a reference view compiles none in place. -/
theorem ModSrc.exportRefs_nil {m : ModSrc} (h : ∀ n ∈ m.exports, m.refOf n = none) :
    m.exportRefs = [] := by
  unfold ModSrc.exportRefs
  refine List.filter_eq_nil_iff.2 fun d hd he => ?_
  have hn := h d.name (by simpa using he)
  simp only [ModSrc.refOf, List.find?_eq_none, beq_iff_eq] at hn
  exact hn d hd rfl

/-- The reference views of module `m`'s imports, whose calls the importer lowers as reference calls
of the code that the exporter compiles in place. -/
def ModSrc.importRefs (m : ModSrc) : List RefDef :=
  m.refs.filter fun d => m.imports.any (·.name == d.name)

/-- A module none of whose imports has a reference view has no import reference views. -/
theorem ModSrc.importRefs_nil {m : ModSrc} (h : ∀ f ∈ m.imports, m.refOf f.name = none) :
    m.importRefs = [] := by
  unfold ModSrc.importRefs
  refine List.filter_eq_nil_iff.2 fun d hd he => ?_
  obtain ⟨f, hf, hn⟩ := List.any_eq_true.1 he
  have hn' := h f hf
  simp only [ModSrc.refOf, List.find?_eq_none, beq_iff_eq] at hn'
  exact hn' d hd (beq_iff_eq.1 hn).symm

/-- The conventions of the exports of module `m`, by name, which its compiled signatures record. -/
def ModSrc.convs (m : ModSrc) : List (String × SigConv) :=
  m.exports.filterMap fun n => (m.convOf n).map (n, ·)

/-- The parameters of reference function `d` can cross a module boundary (proof-only evidence):
every parameter passed by value is a word that the function keeps in a frame slot, so a caller
passes its value. A reference parameter lends the whole of its type's bytes, also one whose type is
laid out as cells, so a caller in another module must pass it a view of the whole referent. -/
structure RefDef.ParamsFit (d : RefDef) : Prop where
  /-- every parameter passed by value is kept in a frame slot -/
  ownSlots : ∀ j, d.modes.kinds[j]? = some .own → d.body.wordParam j = true

/-- Whether parameter `j` of reference function `d` can cross a module boundary, as
`RefDef.ParamsFit` says. -/
def RefDef.paramFits (d : RefDef) (j : Nat) : Bool :=
  match d.modes.kinds[j]? with
  | some .own => d.body.wordParam j
  | _ => true

/-- Whether the export named `n` of module `m` can cross a module boundary: for a reference
function, `RefDef.paramFits` of each parameter, and for a function with value parameters only,
every parameter kept in a frame slot. -/
def ModSrc.exportFits (m : ModSrc) (n : String) : Bool :=
  match m.refOf n with
  | some d => (List.range d.params.length).all d.paramFits
  | none => match m.own.get? n with
    | some f => (List.range f.params.length).all f.body.wordParam
    | none => false

/-- Why the export named `n` of module `m` cannot cross a module boundary: the number of its first
parameter passed by value that no frame slot keeps. -/
def ModSrc.exportMisfit (m : ModSrc) (n : String) : String :=
  match m.refOf n with
  | some d =>
    match (List.range d.params.length).find? (!d.paramFits ·) with
    | some j => s!"export {n}: parameter {j} is passed by value and not kept in a frame slot"
    | none => s!"export {n}"
  | none => match m.own.get? n with
    | some f => s!"export {n}: parameter {((List.range f.params.length).find? (!f.body.wordParam ·)).getD 0} is passed by value and not kept in a frame slot"
    | none => s!"export {n} is not one of the module's functions"

/-- Whether the export named `n` of module `m` has a convention the front compiles. An export with
a reference view is compiled in place, and its `&mut` referents and its result must have no padding,
because Core fixes no padding byte that the export would leave in its caller's memory. Any other
export is compiled as a callee by value, so the convention its signature records must take only
words and return no result through memory. -/
def ModSrc.exportConvOk (m : ModSrc) (n : String) : Bool :=
  match m.refOf n with
  | some d => d.outs.all (·.data.shape.padFree) && d.ret.data.shape.padFree
  | none =>
    match m.convOf n with
    | some c => c.kinds.all (· == .word) && c.ret != .ptr
    | none => true

/-- Why the export named `n` of module `m` fails `ModSrc.exportConvOk`. -/
def ModSrc.exportConvMisfit (m : ModSrc) (n : String) : String :=
  match m.refOf n with
  | some _ => s!"export {n} writes a referent or returns a result with padding"
  | none =>
    match m.convOf n with
    | some c => if c.kinds.all (· == .word) then s!"export {n} returns its result through memory"
      else s!"export {n} takes a reference parameter without a reference view"
    | none => s!"export {n}"

/-- What `ModSrc.exportConvOk` accepts of an export without a reference view: the convention
recorded for it takes only words. -/
theorem ModSrc.exportConvOk_spec {m : ModSrc} {n : String} (h : m.exportConvOk n = true)
    (hr : m.refOf n = none) : ∀ c, m.convOf n = some c → c.Words := by
  intro c hc
  simp only [ModSrc.exportConvOk, hr, hc, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

/-- Every export of module `m` can cross a module boundary (proof-only evidence): a reference
function meets `RefDef.ParamsFit`, and a function with value parameters only is one of the module's
own functions and keeps every parameter in a frame slot. -/
def ModSrc.ExportsFit (m : ModSrc) : Prop :=
  ∀ n ∈ m.exports, (∀ d, m.refOf n = some d → d.ParamsFit) ∧
    (m.refOf n = none → ∃ f, m.own.get? n = some f ∧ ∀ j, j < f.params.length → f.body.wordParam j = true)

/-- A reference function whose every parameter passes `RefDef.paramFits` meets
`RefDef.ParamsFit`. -/
theorem RefDef.paramsFit_of {d : RefDef} (h : ∀ j, j < d.params.length → d.paramFits j = true) :
    d.ParamsFit := by
  have hlen : ∀ {ps os : List Ty} (md : RModes ps os), md.kinds.length = ps.length := by
    intro ps os md; induction md <;> simp_all [RModes.kinds]
  constructor
  intro j hj
  have hlt : j < d.params.length := hlen d.modes ▸ (List.getElem?_eq_some_iff.1 hj).1
  have := h j hlt
  simp only [RefDef.paramFits, hj] at this
  exact this

/-- What `ModSrc.exportFits` accepts: the export meets `ModSrc.ExportsFit`'s clause for its
name. -/
theorem ModSrc.exportFits_spec {m : ModSrc} {n : String} (h : m.exportFits n = true) :
    (∀ d, m.refOf n = some d → d.ParamsFit) ∧
      (m.refOf n = none → ∃ f, m.own.get? n = some f ∧ ∀ j, j < f.params.length → f.body.wordParam j = true) := by
  unfold ModSrc.exportFits at h
  cases hr : m.refOf n with
  | some d =>
    simp only [hr, List.all_eq_true, List.mem_range] at h
    exact ⟨fun d' hd => (by cases hd; exact RefDef.paramsFit_of h), fun h' => (by cases h')⟩
  | none =>
    simp only [hr] at h
    refine ⟨fun _ h' => (by cases h'), fun _ => ?_⟩
    cases hf : m.own.get? n with
    | none => simp [hf] at h
    | some f =>
      simp only [hf, List.all_eq_true, List.mem_range] at h
      exact ⟨f, rfl, h⟩

/-- The block that a call of import `f` of module `m` pushes: the block of its reference view when
`m` records one, and the block of a call by value otherwise. -/
def ModSrc.importBlock (m : ModSrc) (f : FnDef) : Nat :=
  match m.refOf f.name with
  | some d => d.frame.data
  | none => (Flat.callFrame f.body).data

/-- Each import of module `m` whose signature `sigs` gives has a block that fits in the signature's
recorded stack (proof-only evidence). The exporter's stack then holds the block the importer
pushes for each call, whichever definition the exporter compiled. -/
def ModSrc.ImportBlocksFit (m : ModSrc) (sigs : String → Option Mod.Sig) : Prop :=
  ∀ f ∈ m.imports, ∀ sg, sigs f.name = some sg → m.importBlock f ≤ sg.stack

/-- The first import of module `m` whose block does not fit in the stack that its signature in
`sigs` records. -/
def ModSrc.firstBlockOver (m : ModSrc) (sigs : String → Option Mod.Sig) : Option String :=
  (m.imports.find? fun f => match sigs f.name with
    | some sg => !decide (m.importBlock f ≤ sg.stack)
    | none => false).map (·.name)

/-- When no import's block is over, every import's block fits. -/
theorem ModSrc.importBlocksFit_of {m : ModSrc} {sigs : String → Option Mod.Sig}
    (h : m.firstBlockOver sigs = none) : m.ImportBlocksFit sigs := by
  intro f hf sg hs
  unfold ModSrc.firstBlockOver at h
  have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) f hf
  simpa [hs] using this

namespace Mod

/-- The program that a module without a root program is compiled as: its root is the unit and its
step does nothing. -/
def libProgram : Program where
  State := .unit
  init := .atom (.lit ())
  step := .atom (.var .here)

/-- The name of the module that the front gives the imported functions and the functions their
interface definitions call. No module of a link has it, because it is not an identifier. -/
def importsModule : String := "<imports>"

end Mod

/-- The program the front compiles for module `m`: its root program, or `Mod.libProgram`. -/
def ModSrc.program (m : ModSrc) : Program := m.root.getD Mod.libProgram

/-- The functions the front adds to the program of module `m`: the interface definitions of its
imports, preceded for a module without a root program by its own functions. A root program reaches
the own functions it needs through its calls. -/
def ModSrc.extras (m : ModSrc) : FnTable :=
  match m.root with
  | some _ => m.imports
  | none => m.own ++ m.imports

/-- The module that holds the entry function in the front's split of module `m`: `m` itself when it
has a root program, and otherwise a module of its own, which the front drops. -/
def ModSrc.top (m : ModSrc) : String :=
  match m.root with
  | some _ => m.name
  | none => m.name ++ "<main>"

/-- The module of each table name in the front's split of module `m`: `m` for an own function, or
a lowering `f#h` of one, that is not also an import, and `Mod.importsModule` for every other
name. -/
def ModSrc.modOf (m : ModSrc) (n : String) : String :=
  let f := Mod.loweringOf n
  if (m.imports.get? f).isNone && (m.own.get? f).isSome then m.name else Mod.importsModule

namespace Mod

/-- The options under which the front splits module `m`: options `o` with every import kept from
the inliner, so each call of an import stays a call into the module that exports it. -/
def frontOptions (o : Compile.Options) (m : ModSrc) : Compile.Options :=
  { o with opt := { o.opt with noInline := o.opt.noInline ++ m.imports.map (·.name) } }

/-- The unit of module `m` before the backend, under options `o`. It refuses a module that
exports a name that is not one of its own functions or a function whose result or `&mut` referent
has padding, and a root module that exports. It runs `Mod.driverSplit` on the module's
program with the added functions `m.extras` under `frontOptions o m`, at x64 Linux's models, with
the reference views of the exports compiled in place (`Mod.driverSplitRef`), and takes the module that holds
the entry function when `m` has a root program, and `m`'s module otherwise, with the conventions of
`m`'s exports recorded in it. -/
def frontUnit (o : Compile.Options) (m : ModSrc) : Except String Src := do
  unless m.exports.all fun n => (m.own.get? n).isSome do
    throw s!"module {m.name}: an export is not one of the module's functions"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  if let some f := firstPadded m.own m.exports true then
    throw s!"module {m.name}: the result or a `&mut` referent of export {f} has padding"
  if let some f := m.program.shortRefCall (m.importRefs.map (·.name)) m.own then
    throw s!"module {m.name}: a call of import {f} passes a view of part of a referent"
  let srcs ← driverSplitRef (frontOptions o m) m.modOf m.top m.extras (m.exportRefs ++ m.importRefs) m.program x64Linux
  match m.root with
  | some _ =>
    match srcs.getLast? with
    | some s => pure s
    | none => throw s!"module {m.name}: no functions"
  | none =>
    match srcs.find? (·.name == m.name) with
    | some s => pure { s with convs := m.convs }
    | none => throw s!"module {m.name}: no functions"

/-- The unit of module `m` that `Mod.frontUnit` gives, after three checks of its names. No own
function of `m` may have the name of one of its interface definitions, so a name the module calls
means one function. Every name the unit imports must be the name of one of `m`'s interface
definitions, so each call that leaves the module is a call of an import, and for a module without
a root program every export must be a function of the unit, so the compiled module exports it
under its own name. -/
def front (o : Compile.Options) (m : ModSrc) : Except String Src := do
  let s ← frontUnit o m
  unless m.imports.all fun f => (m.own.get? f.name).isNone do
    throw s!"module {m.name}: own function {((m.imports.find? fun f => (m.own.get? f.name).isSome).map (·.name)).getD ""} has the name of an imported function"
  unless s.imports.all fun n => (m.imports.get? n).isSome do
    throw s!"module {m.name}: the unit calls {(s.imports.find? fun n => (m.imports.get? n).isNone).getD ""}, which is not an imported function"
  unless m.root.isSome || m.exports.all fun n => s.fns.any (·.name == n) do
    throw s!"module {m.name}: export {(m.exports.find? fun n => !s.fns.any (·.name == n)).getD ""} is not a function of the module's unit"
  pure s

/-- Output `out` with the declarations `decls` recorded for its exports and imports, each found by
its name, so that the link compares the declaration an importer was built against with the one its
exporter was built from. -/
def Out.recordDecls (out : Out) (decls : List (String × Decl)) : Out :=
  let declOf := fun n => (decls.find? (·.1 == n)).map (·.2)
  { out with expDecls := out.exports.map (declOf ·.name), impDecls := out.imports.map (declOf ·.name) }

/-- The compiler of one module for x64 Linux: from options `o`, the module's source `m` and the
signatures `sigs` of the functions that earlier modules export, it compiles the unit that
`Mod.front` gives, or refuses, and records the declarations `m.decls` in the output. A module that
declares no C functions is compiled with `Mod.compile`, whose output Millipede's linker links, and
one that declares C functions with `Mod.compileC` against those declarations, whose output
`Mod.objectC` writes for the system linker. -/
def build (o : Compile.Options) (m : ModSrc) (sigs : String → Option Sig) : Except String Out := do
  unless m.exports.all m.exportFits do
    throw s!"module {m.name}: {m.exportMisfit ((m.exports.find? (!m.exportFits ·)).getD "")}, which cannot cross a module boundary"
  unless m.exports.all m.exportConvOk do
    throw s!"module {m.name}: {m.exportConvMisfit ((m.exports.find? (!m.exportConvOk ·)).getD "")}, which separately compiled modules do not support yet"
  if let some f := m.firstBlockOver sigs then
    throw s!"module {m.name}: the block that a call of import {f} pushes exceeds the stack its signature records"
  let s ← front o m
  let out ← if m.cImports.isEmpty then compile (x64Tgt o) o s sigs else compileC o m.cImports s sigs
  pure (out.recordDecls m.decls)

/-- A successful build checked that every export of the module can cross a module boundary and
that the block of each import fits in the stack its signature records. -/
theorem build_fits {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) : m.ExportsFit ∧ m.ImportBlocksFit sigs := by
  unfold build at h
  -- each check refuses unless it holds
  cases hx : m.exports.all m.exportFits <;> cases hw : m.exports.all m.exportConvOk <;>
    cases hb : m.firstBlockOver sigs <;>
    simp only [hx, hw, hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ↓reduceIte, Bool.false_eq_true] at h <;> try cases h
  exact ⟨fun n hn => ModSrc.exportFits_spec (List.all_eq_true.1 hx n hn), ModSrc.importBlocksFit_of hb⟩

/-- A successful build recorded for each export without a reference view a convention that takes
only words and returns no result through memory, because the build refuses any other such export. -/
theorem build_conv {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) :
    ∀ n ∈ m.exports, m.refOf n = none → ∀ c, m.convOf n = some c → c.Words := by
  unfold build at h
  -- the check of the exports' conventions refuses unless it holds
  cases hx : m.exports.all m.exportFits <;> cases hw : m.exports.all m.exportConvOk <;>
    simp only [hx, hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ↓reduceIte, Bool.false_eq_true] at h <;> try cases h
  exact fun n hn => ModSrc.exportConvOk_spec (List.all_eq_true.1 hw n hn)

/-- The signature of each function that one of the compiled modules `outs` exports, from the first
module that exports it. -/
def sigsOf (outs : List Out) : String → Option Sig :=
  fun n => (outs.flatMap (·.exports)).find? (·.name == n)

/-- The modules `ms` compiled in order by `Mod.build` under options `o`, each against the
signatures that the modules before it export, or the first refusal. -/
def buildAll (o : Compile.Options) (ms : List ModSrc) : Except String (List Out) :=
  ms.foldlM (fun outs m => do pure (outs ++ [← build o m (sigsOf outs)])) []

/-- A successful build compiled the unit of a successful front, with `Mod.compile` when the module
declares no C functions and with `Mod.compileC` otherwise, and recorded the module's declarations
in the compile's output. -/
theorem build_run {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) : ∃ s out₀, front o m = .ok s ∧
      (if m.cImports.isEmpty then compile (x64Tgt o) o s sigs else compileC o m.cImports s sigs) =
        .ok out₀ ∧ out = out₀.recordDecls m.decls := by
  unfold build at h
  -- the two checks before the front
  cases hx : m.exports.all m.exportFits <;> cases hw : m.exports.all m.exportConvOk <;>
    cases hb : m.firstBlockOver sigs <;>
    simp only [hx, hw, hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ↓reduceIte, Bool.false_eq_true] at h <;> try cases h
  cases hf : front o m with
  | error e => simp [hf] at h
  | ok s =>
    -- the compile of the unit, on the target the module's C declarations choose
    refine ⟨s, ?_⟩
    cases hce : m.cImports.isEmpty <;>
    · simp only [hf, hce, Bool.false_eq_true, ite_false, ite_true] at h ⊢
      split at h
      · cases h
      · rename_i out₀ hc
        cases h; exact ⟨out₀, trivial, hc, rfl⟩

/-- A successful build of a module that declares no C functions compiled the unit of a successful
front with `Mod.compile` and recorded the module's declarations in the compile's output. -/
theorem build_ok {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (hc : m.cImports = []) (h : build o m sigs = .ok out) :
    ∃ s out₀, front o m = .ok s ∧ compile (x64Tgt o) o s sigs = .ok out₀ ∧
      out = out₀.recordDecls m.decls := by
  obtain ⟨s, out₀, hf, hr, ho⟩ := build_run h
  simp only [hc, List.isEmpty_nil, ite_true] at hr
  exact ⟨s, out₀, hf, hr, ho⟩

/-- A successful `frontUnit` ran `Mod.driverSplitRef` on the module's program with its added
functions and its exports' reference views, and
returned one of the units of that split: the last when the module has a root program, and the
module's own, with the conventions of its exports recorded, otherwise. -/
theorem frontUnit_ok {o : Compile.Options} {m : ModSrc} {s : Src} (h : frontUnit o m = .ok s) :
    ∃ srcs, driverSplitRef (frontOptions o m) m.modOf m.top m.extras (m.exportRefs ++ m.importRefs) m.program x64Linux = .ok srcs ∧
      (m.root.isSome = true → s ∈ srcs ∧ srcs.getLast? = some s) ∧
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = { s₀ with convs := m.convs }) := by
  unfold frontUnit at h
  -- the four refusals before the split
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  -- the split and the choice of the unit
  split at h
  · cases h
  · rename_i srcs hd
    refine ⟨srcs, hd, ?_⟩
    split at h
    · split at h
      · rename_i hr _ s' hl
        cases h
        exact ⟨fun _ => ⟨List.mem_of_getLast? hl, hl⟩, by simp [hr]⟩
      · cases h
    · split at h
      · rename_i hr _ s' hl
        cases h
        exact ⟨by simp [hr], fun _ => ⟨s', List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl, rfl⟩⟩
      · cases h

/-- A successful front returned the unit of a successful `frontUnit` whose names passed the
front's three checks: no own function has the name of an interface definition, each name the unit
imports is the name of an interface definition, and for a module without a root program each
export is the name of one of its functions. -/
theorem front_names {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s) :
    frontUnit o m = .ok s ∧ (∀ f ∈ m.imports, m.own.get? f.name = none) ∧
      (∀ n ∈ s.imports, ∃ f, m.imports.get? n = some f) ∧
      (m.root = none → ∀ n ∈ m.exports, ∃ fn ∈ s.fns, fn.name = n) := by
  unfold front at h
  cases hs' : frontUnit o m with
  | error e => simp [hs', bind, Except.bind] at h
  | ok s' =>
    -- each check refuses unless it holds
    cases ha : m.imports.all fun f => (m.own.get? f.name).isNone <;>
      cases hi : s'.imports.all fun n => (m.imports.get? n).isSome <;>
      cases he : m.root.isSome || m.exports.all fun n => s'.fns.any (·.name == n) <;>
      simp only [hs', ha, hi, he, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
        ↓reduceIte, Bool.false_eq_true] at h <;> try cases h
    refine ⟨rfl, fun f hf => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 ha f hf),
      fun n hn => Option.isSome_iff_exists.1 (List.all_eq_true.1 hi n hn), fun hr n hn => ?_⟩
    simp only [hr, Option.isSome_none, Bool.false_or, List.all_eq_true, List.any_eq_true, beq_iff_eq] at he
    exact he n hn

/-- A successful front split the module's program and returned one of the units of that split:
the last when the module has a root program, and the module's own, with the conventions of its
exports recorded, otherwise. -/
theorem front_ok {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s) :
    ∃ srcs, driverSplitRef (frontOptions o m) m.modOf m.top m.extras (m.exportRefs ++ m.importRefs) m.program x64Linux = .ok srcs ∧
      (m.root.isSome = true → s ∈ srcs ∧ srcs.getLast? = some s) ∧
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = { s₀ with convs := m.convs }) :=
  frontUnit_ok (front_names h).1

/-- `front_ok` for a module none of whose exports and imports has a reference view, whose split is
that of `Mod.driverSplit`. -/
theorem front_ok_words {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s)
    (hr : ∀ n ∈ m.exports, m.refOf n = none) (hi : ∀ f ∈ m.imports, m.refOf f.name = none) :
    ∃ srcs, driverSplit (frontOptions o m) m.modOf m.top m.extras m.program x64Linux = .ok srcs ∧
      (m.root.isSome = true → s ∈ srcs ∧ srcs.getLast? = some s) ∧
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = { s₀ with convs := m.convs }) := by
  have := front_ok h
  rwa [ModSrc.exportRefs_nil hr, ModSrc.importRefs_nil hi, List.append_nil, driverSplitRef_nil] at this

/-- A module with a root program that passed the front exports nothing, which `Mod.frontUnit`
checks. -/
theorem front_root_exports {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s)
    (hr : m.root.isSome = true) : m.exports = [] := by
  have hu := (front_names h).1
  unfold frontUnit at hu
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hu
  split at hu <;> try cases hu
  split at hu
  · cases hu
  · rename_i hne
    simpa [hr] using hne

end Mod

end Millipede
