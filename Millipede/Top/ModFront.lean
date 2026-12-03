module

public import Millipede.Top.Modules
public import Millipede.Extern.CExt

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
lowered and exported. `Mod.build` then compiles the unit with `Mod.compile`.

The front keeps every import from the inliner, so a call of an imported function stays a call into
the module that exports it, while the module's own functions may still be inlined. The own
functions of a module without a root program are lowered as they are written, so the Core passes
optimise only the root program and the functions it reaches.
-/

namespace Millipede

/-- The Lean declaration that a function of a module was built from: its full name and a hash of
its type and value. This is data, which the module's object is to record so that the link can
compare the declaration an importer took a function to be with the one its exporter was built
from. -/
structure Mod.DeclRef where
  /-- the declaration's full Lean name -/
  name : String
  /-- a hash of the declaration's type and value -/
  hash : UInt64
deriving Repr, Inhabited, DecidableEq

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
  decls : List (String × Mod.DeclRef) := []

/-- Function `f` is one of the module's own functions and is exported. -/
def ModSrc.Public (m : ModSrc) (f : FnDef) : Prop := f ∈ m.own ∧ f.name ∈ m.exports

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

/-- The unit of module `m` before the backend, under options `o`. It refuses a module that calls C,
exports a name that is not one of its own functions or a function whose result is returned in
words and has padding, and a root module that exports. It runs `Mod.driverSplit` on the module's
program with the added functions `m.extras` under `frontOptions o m`, at x64 Linux's models, and takes the module that holds
the entry function when `m` has a root program, and `m`'s module otherwise. -/
def front (o : Compile.Options) (m : ModSrc) : Except String Src := do
  unless m.cImports.isEmpty do
    throw s!"module {m.name}: calls of C functions are compiled only in a whole program"
  unless m.exports.all fun n => (m.own.get? n).isSome do
    throw s!"module {m.name}: an export is not one of the module's functions"
  if m.root.isSome && !m.exports.isEmpty then
    throw s!"module {m.name}: the module with the root program exports"
  if let some f := firstPadded m.own m.exports then
    throw s!"module {m.name}: the result of export {f} has padding"
  let srcs ← driverSplit (frontOptions o m) m.modOf m.top m.extras m.program x64Linux
  match m.root with
  | some _ =>
    match srcs.getLast? with
    | some s => pure s
    | none => throw s!"module {m.name}: no functions"
  | none =>
    match srcs.find? (·.name == m.name) with
    | some s => pure s
    | none => throw s!"module {m.name}: no functions"

/-- The compiler of one module for x64 Linux: from options `o`, the module's source `m` and the
signatures `sigs` of the functions that earlier modules export, it compiles the unit that
`Mod.front` gives with `Mod.compile`, or refuses. -/
def build (o : Compile.Options) (m : ModSrc) (sigs : String → Option Sig) : Except String Out := do
  let s ← front o m
  compile (x64Tgt o) o s sigs

/-- The signature of each function that one of the compiled modules `outs` exports, from the first
module that exports it. -/
def sigsOf (outs : List Out) : String → Option Sig :=
  fun n => (outs.flatMap (·.exports)).find? (·.name == n)

/-- The modules `ms` compiled in order by `Mod.build` under options `o`, each against the
signatures that the modules before it export, or the first refusal. -/
def buildAll (o : Compile.Options) (ms : List ModSrc) : Except String (List Out) :=
  ms.foldlM (fun outs m => do pure (outs ++ [← build o m (sigsOf outs)])) []

/-- A successful build compiled the unit of a successful front. -/
theorem build_ok {o : Compile.Options} {m : ModSrc} {sigs : String → Option Sig} {out : Out}
    (h : build o m sigs = .ok out) : ∃ s, front o m = .ok s ∧ compile (x64Tgt o) o s sigs = .ok out := by
  unfold build at h
  cases hf : front o m with
  | error e => simp [hf, bind, Except.bind] at h
  | ok s => exact ⟨s, rfl, by simpa [hf, bind, Except.bind] using h⟩

/-- A successful front ran `Mod.driverSplit` on the module's program with its added functions, and
returned one of the units of that split: the last when the module has a root program, and the
module's own otherwise. -/
theorem front_ok {o : Compile.Options} {m : ModSrc} {s : Src} (h : front o m = .ok s) :
    ∃ srcs, driverSplit (frontOptions o m) m.modOf m.top m.extras m.program x64Linux = .ok srcs ∧ s ∈ srcs ∧
      (m.root.isSome = true → srcs.getLast? = some s) ∧ (m.root = none → s.name = m.name) := by
  unfold front at h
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
        exact ⟨List.mem_of_getLast? hl, fun _ => hl, by simp [hr]⟩
      · cases h
    · split at h
      · rename_i hr _ s' hl
        cases h
        exact ⟨List.mem_of_find?_eq_some hl, by simp [hr], fun _ => by simpa using List.find?_some hl⟩
      · cases h

end Mod

end Millipede
