module

public import Millipede.Top.Modules
public import Millipede.Top.ModTab
public import Millipede.Extern.CExt
public import Millipede.Compile.RefDef
public import Millipede.Core.Iface
public import Millipede.Compile.LowerPadCanon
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

Each export's signature records the convention its code follows. The front compiles an export
with a reference view in place, so its code takes each referent's address, writes its `&mut`
referents and returns only its declared result. A slice parameter is the address of its first cell,
and the length parameter that follows it counts the cells it lends, so a caller may pass a view of
some of an array's cells. Every other export is compiled as a callee by value. In both, an owned
parameter that the function keeps in no frame slot arrives as the address of a copy that the
caller makes, and a result without a word form comes back through the result pointer.

Before the front, `Mod.build` refuses a module with an export whose code would follow another
convention than its types give, or with a slice parameter that its length does not follow
(`ModSrc.exportConvOk`), or with an import whose block exceeds the stack its signature records.
`Mod.build_conv` gives that every export of a compiled module has the convention of its types
(`ModSrc.typeConvOf`), so a body edit that keeps an export's type keeps its signature, and
`Mod.build_fits` gives that every import's block fits (`ModSrc.ImportBlocksFit`).
The front refuses an export that may leave bytes Core does not fix in its caller's memory
(`ModSrc.firstPadded`): a `&mut` referent or a result through memory whose padding its exit stores
cannot zero, or a parameter copy with padding that the body writes, except a slice of cells
without padding.

The front keeps every import from the inliner, so a call of an imported function stays a call into
the module that exports it, while the module's own functions may still be inlined. The own
functions of a module without a root program are lowered as they are written, so the Core passes
optimise only the root program and the functions it reaches.
-/

namespace Millipede

/-- The functions that the front adds to the program of a module with root program `root`, own
functions `own` and imports `imports`: the imports, preceded for a module without a root program by
its own functions. A root program reaches the own functions it needs through its calls. -/
def Mod.extrasOf (root : Option Program) (own imports : FnTable) : FnTable :=
  match root with
  | some _ => imports
  | none => own ++ imports

theorem Mod.extrasOf_sub {root : Option Program} {own imports : FnTable} {f : FnDef}
    (h : f ∈ Mod.extrasOf root own imports) : f ∈ own ++ imports := by
  cases root <;> simp_all [Mod.extrasOf]

/-- Data with evidence: a table of named functions that agrees with a module's root program `root`
and with the body of each function `extras` that the front adds to the module's program, so that
the front checks, optimises and lowers each function of the table once. `T` is the data and the
other fields are proofs. -/
structure Mod.SrcTab (root : Option Program) (extras : FnTable) where
  /-- the functions, each under its name with its closed body -/
  T : FnTable
  /-- no two functions of `T` have one name -/
  distinct : T.Distinct
  /-- every body of `T` agrees with `T` -/
  coh : T.Coh
  /-- the root program's call sites agree with `T` -/
  rootCoh : ∀ p, root = some p → p.Coh T
  /-- the body of each added function agrees with `T` -/
  extrasCoh : ∀ f ∈ extras, f.body.Coh T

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
  /-- a table of named functions that agrees with the root program and the added functions -/
  tab : Option (Mod.SrcTab root (Mod.extrasOf root own imports)) := none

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

/-- Whether a `&mut` referent of type `t` leaves its caller's memory with bytes Core fixes: its
shape has no padding, or it is laid out as cells of a shape without padding, whose viewed cells a
slice lends. -/
def referentPadFree (t : Ty) : Bool :=
  match t.data.shape with
  | .slots _ sh => sh.padFree
  | sh => sh.padFree

/-- Whether the export's exit stores leave a `&mut` referent of type `t` with bytes Core fixes: it
has no padding (`referentPadFree`), or its padding lies at fixed offsets (`Shape.padStatic`), which
`RefDef.padExit` zeroes. An array or slice of padded elements is neither. -/
def referentCanon (t : Ty) : Bool := referentPadFree t || t.data.shape.padStatic

/-- Whether the export's exit stores leave the result of type `r` with bytes Core fixes: it has no
padding, or it goes through the result pointer and its padding lies at fixed offsets. A result in
words with padding would carry its padding bytes in registers. -/
def resultCanon (r : Ty) : Bool := r.data.shape.padFree || (Flat.resPtr r && r.data.shape.padStatic)

/-- Whether a function with parameters by value leaves fixed bytes in the copies its callers make
of the parameters that no frame slot keeps: each such parameter's type passes `referentPadFree`,
or the body never writes the parameter (`Exp.noWrite`), so the copy keeps the caller's bytes
(`Exp.restr_noWrite`). -/
def FnDef.copiesPadFree (f : FnDef) : Bool :=
  (List.range f.params.length).all fun j =>
    f.body.wordParam j || referentPadFree (f.params.getD j .unit) || f.body.noWrite j

/-- Whether reference function `d` leaves fixed bytes in the copies its callers make of its owned
parameters that no frame slot keeps: each such parameter's type passes `referentPadFree`, or the
body never writes the parameter. -/
def RefDef.copiesPadFree (d : RefDef) : Bool :=
  (List.range d.params.length).all fun j =>
    d.modes.kinds[j]? != some .own || d.body.wordParam j || referentPadFree (d.params.getD j .unit) ||
      d.body.noWrite j

/-- The name of an export of module `m` that may leave bytes Core does not fix in its caller's
memory, if there is one. An export with a reference view leaves its `&mut` referents, its result
and the copies of its owned parameters there, and its exit stores zero the padding of the first
two when it lies at fixed offsets (`referentCanon`, `resultCanon`). Any other export leaves its
result, when it returns it through memory (`Mod.firstPadded`), and the copies of its parameters. -/
def ModSrc.firstPadded (m : ModSrc) : Option String :=
  m.exports.find? fun n =>
    match m.refOf n with
    | some d => !(d.outs.all referentCanon && resultCanon d.ret && d.copiesPadFree)
    | none => !((m.own.get? n).map fun g => (g.ret.data.shape.padFree || (!g.body.wordRet && g.ret.data.shape.padStatic)) &&
        g.copiesPadFree).getD false

/-- The convention that the types of module `m`'s own function named `n` give it, which a caller in
another module or in C reads off its signature: `SigConv.ofModes` of its reference view when it
has one, and `SigConv.ofTypes` of its parameters and result otherwise. -/
def ModSrc.typeConvOf (m : ModSrc) (n : String) : Option SigConv :=
  match m.refOf n with
  | some d => some (SigConv.ofModes d.modes d.ret)
  | none => (m.own.get? n).map fun f => SigConv.ofTypes f.params f.ret

/-- Whether the export named `n` of module `m` has a convention the front compiles. The convention
its code follows (`ModSrc.convOf`) must be the one its types give (`ModSrc.typeConvOf`), so that a
body edit that keeps the export's type keeps its signature, and an export with a reference view,
which is compiled in place, must have each of its slices followed by its length. -/
def ModSrc.exportConvOk (m : ModSrc) (n : String) : Bool :=
  m.convOf n == m.typeConvOf n &&
    match m.refOf n with
    | some d => ParamKind.lensFollow d.conv.kinds.reverse
    | none => true

/-- The message of a refusal by `ModSrc.exportConvOk` of export `n` of module `m`. -/
def ModSrc.exportConvMsg (m : ModSrc) (n : String) : String :=
  if m.convOf n == m.typeConvOf n then
    s!"module {m.name}: export {n} has a slice parameter that its length does not follow"
  else
    s!"module {m.name}: export {n} has a calling convention that its type does not give: its body \
      addresses a word parameter, or computes a result of at most two words in a way its code cannot \
      return in registers"

/-- Every export of a module that passes `ModSrc.exportConvOk` has the convention its types give. -/
theorem ModSrc.convOf_typed {m : ModSrc} (h : m.exports.all m.exportConvOk = true) {n : String}
    (hn : n ∈ m.exports) : m.convOf n = m.typeConvOf n := by
  have := List.all_eq_true.1 h n hn
  simp only [ModSrc.exportConvOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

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


end Mod

/-- The program the front compiles for module `m`: its root program, or `Mod.libProgram`. -/
def ModSrc.program (m : ModSrc) : Program := m.root.getD Mod.libProgram

/-- A table that agrees with itself and with the root program, if any, agrees with the program the
front compiles. -/
theorem Mod.getD_coh {T : FnTable} {root : Option Program} (hT : T.Coh)
    (h : ∀ p, root = some p → p.Coh T) : (root.getD Mod.libProgram).Coh T := by
  cases root with
  | some p => exact h p rfl
  | none => exact ⟨hT, trivial, trivial⟩

/-- The functions the front adds to the program of module `m`: the interface definitions of its
imports, preceded for a module without a root program by its own functions (`Mod.extrasOf`). -/
def ModSrc.extras (m : ModSrc) : FnTable :=
  match m.root with
  | some _ => m.imports
  | none => m.own ++ m.imports

/-- The table of the program that the front compiles for module `m` and of its added functions,
when `m` has a table. A module without a root program compiles `Mod.libProgram`, which calls no
function. -/
def ModSrc.splitTab (m : ModSrc) : Option (Mod.SplitTab m.program m.extras) :=
  m.tab.map fun tab => ⟨⟨tab.T, Mod.getD_coh tab.coh tab.rootCoh, tab.distinct⟩, tab.extrasCoh⟩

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

/-- The stores at the exit of function `fn` of a unit of module `m` that zero the padding of its
result in its caller's memory, for an export without a reference view that returns its result
through the result pointer, which is then in `RA`. The table lowering puts the exit stores of an
export with a reference view in its code (`Mod.withRefExtras`). -/
def _root_.Millipede.ModSrc.padExitStores (m : ModSrc) (fn : Flat.Tab.Fn) : List Flat.Stmt :=
  if m.exports.contains fn.name && (m.refOf fn.name).isNone then
    match m.own.get? fn.name with
    | some g =>
      if !g.body.wordRet && fn.ret == [.slot Flat.RA] then
        Flat.padStores (Shape.padBits g.ret.data.shape) (.slot Flat.RA)
      else []
    | none => []
  else []

/-- Function `fn` of a unit of module `m`, with its exit stores (`ModSrc.padExitStores`) appended
to its code. -/
def _root_.Millipede.ModSrc.padExitFn (m : ModSrc) (fn : Flat.Tab.Fn) : Flat.Tab.Fn :=
  if (m.padExitStores fn).isEmpty then fn
  else { fn with body := .seq fn.body (Flat.Tab.hoistS (Flat.seqAll (m.padExitStores fn)) []).1 }

/-- Unit `s` with the exit stores of each export of `m` by value appended to its code, so that the
export leaves the encoding of a padded result in its caller's memory. -/
def _root_.Millipede.ModSrc.padExits (m : ModSrc) (s : Src) : Src :=
  { s with fns := s.fns.map m.padExitFn }

/-- A module whose exports return their results in words gets no exit stores. -/
theorem _root_.Millipede.ModSrc.padExits_none {m : ModSrc}
    (hret : ∀ n ∈ m.exports, ∀ g, m.own.get? n = some g → g.body.wordRet = true) (s : Src) :
    m.padExits s = s := by
  have hf : ∀ fn ∈ s.fns, m.padExitFn fn = fn := fun fn _ => by
    unfold ModSrc.padExitFn ModSrc.padExitStores
    by_cases he : m.exports.contains fn.name = true
    · have hn := List.contains_iff_mem.1 he
      cases hg : m.own.get? fn.name with
      | none => simp [hg]
      | some g => simp [hg, hret _ hn g hg]
    · simp only [he, Bool.false_and, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true]
  unfold ModSrc.padExits
  rw [List.map_congr_left hf, List.map_id']

/-- The unit of module `m` before the backend, under options `o`. It refuses a module that
exports a name that is not one of its own functions or a function that may leave bytes Core does
not fix in its caller's memory (`ModSrc.firstPadded`), and a root module that exports. It runs `Mod.driverSplit` on the module's
program with the added functions `m.extras` under `frontOptions o m`, at x64 Linux's models, with
the reference views of the exports compiled in place (`Mod.driverSplitRef`) and over the table of
the module's table when it has one (`Mod.driverSplitRefL`), and takes the module that holds
the entry function when `m` has a root program, and `m`'s module otherwise, with the conventions of
`m`'s exports recorded in it. -/
def frontUnit (o : Compile.Options) (m : ModSrc) : Except String Src := do
  unless m.exports.all fun n => (m.own.get? n).isSome do
    throw s!"module {m.name}: an export is not one of the module's functions"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  if let some f := m.firstPadded then
    throw s!"module {m.name}: the result, a `&mut` referent or a parameter copy of export {f} has padding"
  let srcs ← driverSplitRefL (frontOptions o m) m.modOf m.top m.extras (m.exportRefs ++ m.importRefs) m.program
    m.splitTab x64Linux
  match m.root with
  | some _ =>
    match srcs.getLast? with
    | some s => pure s
    | none => throw s!"module {m.name}: no functions"
  | none =>
    match srcs.find? (·.name == m.name) with
    | some s => pure (m.padExits { s with convs := m.convs })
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

/-- The front of a module is the front of the module without its table, so
the table changes the time the front takes and never its result (`Mod.driverSplitRefL_eq`). -/
theorem front_tab (o : Compile.Options) (m : ModSrc) :
    front o m = front o { m with tab := none } := by
  simp only [front, frontUnit, driverSplitRefL_eq]; rfl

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
  unless m.exports.all m.exportConvOk do
    throw (m.exportConvMsg ((m.exports.find? (!m.exportConvOk ·)).getD ""))
  if let some f := m.firstBlockOver sigs then
    throw s!"module {m.name}: the block that a call of import {f} pushes exceeds the stack its signature records"
  let s ← front o m
  let out ← if m.cImports.isEmpty then compile (x64Tgt o) o s sigs else compileC o m.cImports s sigs
  pure (out.recordDecls m.decls)

/-- The build of a module is the build of the module without its table
(`Mod.front_tab`). -/
theorem build_tab (o : Compile.Options) (m : ModSrc) (sigs : String → Option Sig) :
    build o m sigs = build o { m with tab := none } sigs := by
  unfold build; rw [front_tab]; rfl

/-- A successful build checked that the block of each import fits in the stack its signature
records. -/
theorem build_fits {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) : m.ImportBlocksFit sigs := by
  unfold build at h
  -- each check refuses unless it holds
  cases hw : m.exports.all m.exportConvOk <;> cases hb : m.firstBlockOver sigs <;>
    simp only [hw, hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      ↓reduceIte, Bool.false_eq_true] at h <;> try cases h
  exact ModSrc.importBlocksFit_of hb

/-- Every export of a module that `Mod.build` compiles has the convention its types give, so its
recorded signature does not depend on its body. -/
theorem build_conv {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) {n : String} (hn : n ∈ m.exports) :
    m.convOf n = m.typeConvOf n := by
  unfold build at h
  -- the first check refuses unless every export's convention is its types'
  cases hw : m.exports.all m.exportConvOk
  · simp only [hw, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, ↓reduceIte,
      Bool.false_eq_true] at h; cases h
  · exact ModSrc.convOf_typed hw hn

/-- An export by value of a module that `Mod.build` compiles has the convention
`SigConv.ofTypes` of its parameters and result. -/
theorem build_conv_ofTypes {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) {g : FnDef} (hn : g.name ∈ m.exports) (hr : m.refOf g.name = none)
    (hg : m.own.get? g.name = some g) : g.conv = SigConv.ofTypes g.params g.ret := by
  have hc := build_conv h hn
  simp only [ModSrc.convOf, ModSrc.typeConvOf, hr, hg, Option.map_some, Option.some.injEq] at hc
  exact hc

/-- An export with a reference view `d` of a module that `Mod.build` compiles has the convention
`SigConv.ofModes` of its modes and result. -/
theorem build_conv_ofModes {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) {n : String} (hn : n ∈ m.exports) {d : RefDef}
    (hr : m.refOf n = some d) : d.conv = SigConv.ofModes d.modes d.ret := by
  have hc := build_conv h hn
  simp only [ModSrc.convOf, ModSrc.typeConvOf, hr, Option.some.injEq] at hc
  exact hc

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
  cases hw : m.exports.all m.exportConvOk <;> cases hb : m.firstBlockOver sigs <;>
    simp only [hw, hb, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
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
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = m.padExits { s₀ with convs := m.convs }) := by
  unfold frontUnit at h
  rw [driverSplitRefL_eq] at h
  -- the three refusals before the split
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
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
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = m.padExits { s₀ with convs := m.convs }) :=
  frontUnit_ok (front_names h).1

/-- `front_ok` for a module none of whose exports and imports has a reference view, whose split is
that of `Mod.driverSplit`. -/
theorem front_ok_words {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s)
    (hr : ∀ n ∈ m.exports, m.refOf n = none) (hi : ∀ f ∈ m.imports, m.refOf f.name = none)
    (hret : ∀ n ∈ m.exports, ∀ g, m.own.get? n = some g → g.body.wordRet = true) :
    ∃ srcs, driverSplit (frontOptions o m) m.modOf m.top m.extras m.program x64Linux = .ok srcs ∧
      (m.root.isSome = true → s ∈ srcs ∧ srcs.getLast? = some s) ∧
      (m.root = none → ∃ s₀ ∈ srcs, s₀.name = m.name ∧ s = { s₀ with convs := m.convs }) := by
  have := front_ok h
  rw [ModSrc.exportRefs_nil hr, ModSrc.importRefs_nil hi, List.append_nil, driverSplitRef_nil] at this
  simpa only [ModSrc.padExits_none hret] using this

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
