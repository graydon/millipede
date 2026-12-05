module

public import Millipede.Top.ModOpt
public import Millipede.Link.BuildIStub
public import Millipede.Link.ModBuild

@[expose] public section

/-!
# The compiler of one module from its imports' interfaces

`Mod.buildI` compiles one module from a `ModSrcI`, which holds the module's own functions and the
interfaces of its imports, and from the signatures that the earlier modules' compiles recorded for
their exports. No body of another module reaches it. `Mod.frontI` is the part before the backend.
It first optimises the module's own functions and root with the Core passes (`ModSrcI.optimize`),
which leave each call of an import a call. It then checks the module's conventions against the
interfaces and lowers the closed form of the module (`ModSrcI.toModSrc`), in which each import is a
stub built from its interface. When the optimised module is refused, the source module is compiled
instead.

The front refuses a module in five cases, before it lowers anything. The interface of each export must
name the member that implements it. An export whose interface
passes a reference must be compiled in place, so it needs a reference view whose body the in-place
lowering handles (`ModSrcI.inPlaceOk`); without one, a `&mut` parameter's final value would come
back through the result. The convention compiled for each export must be its interface's
(`ModSrcI.exportConvOk`), and the convention at which each import's call sites are lowered must be
the import's interface's (`ModSrcI.firstStubOff`). A slice parameter must be followed by its length.
`Mod.buildI` also refuses an import whose recorded signature has another convention than its
interface or records more stack than the interface's ceiling (`ModSrcI.firstSigOff`).

## Theorem map

`Mod.buildI_run` says what a successful build ran: the front, then `Mod.compile` or `Mod.compileC`.
`Mod.frontI_ok` says that a successful front is the existing front of the closed form of the
optimised or the source module, and
`Mod.frontI_top` that a module with a root program keeps the entry function. They feed
`Mod.buildIW_compiled`, the proof of `BuildI.Compiled.Statement` for `Mod.buildIW`, the build of
the modules that the link theorems cover: a module without C functions whose exports take only
words unless it holds the root program.
-/

namespace Millipede

namespace ModSrcI

/-- The convention at which the closed form lowers the call sites of the import whose stub is
`stub`: that of the stub's reference view when the import has one, and that of the stub called by
value otherwise. -/
def stubConv (m : ModSrcI) (stub : FnDef) : SigConv :=
  match RefDef.find? m.toModSrc.refs stub.name with
  | some d => d.conv
  | none => stub.conv

/-- The first import whose call sites the closed form lowers at another convention than the
import's interface gives, if any. -/
def firstStubOff (m : ModSrcI) : Option String :=
  ((m.imports.zip m.toModSrc.imports).find? fun (x, stub) => m.stubConv stub != x.decl.conv).map
    (·.1.decl.name)

/-- The convention compiled for export `n` is the one its interface records. -/
def exportConvOk (m : ModSrcI) (n : String) : Bool :=
  match m.ifaceOf n with
  | some x => m.toModSrc.convOf n == some x.decl.conv
  | none => false

/-- The first export whose interface names another function than the member that implements it,
if any. -/
def firstMemOff (m : ModSrcI) : Option String :=
  (m.exports.find? fun e => m.closure.name e.mem != e.conv.decl.name).map (·.conv.decl.name)

/-- Export `n` updates every reference it is passed in place: when its interface passes a reference,
that is when it has `&mut` parameters or its convention is not the one its types give to a
function by value, the module has a reference view of `n`, whose body is in the fragment that the
in-place lowering handles. An export without a reference view would be compiled by value, and the
final value of a `&mut` parameter would come back through its result. -/
def inPlaceOk (m : ModSrcI) (n : String) : Bool :=
  match m.ifaceOf n with
  | none => false
  | some x =>
    match m.toModSrc.refOf n with
    | some d => d.body.memOk
    | none => x.outs.isEmpty && x.decl.conv == SigConv.ofTypes x.decl.fsig.params x.decl.fsig.ret

/-- The first import whose signature in `sigs` is missing, records another convention than the
import's interface, or records more stack than the interface's ceiling, if any. The compile charges
an import the stack its signature records, so this check keeps each export's recorded stack within
the stack that the module's interfaces declare. -/
def firstSigOff (m : ModSrcI) (sigs : String → Option Mod.Sig) : Option String :=
  (m.imports.find? fun x => !((sigs x.decl.name).any fun sg =>
    sg.conv == x.decl.conv && decide (sg.stack ≤ x.decl.stackCeil))).map (·.decl.name)

end ModSrcI

namespace Mod

/-- The unit of module `m` before the backend, under options `o`, without the Core passes. It
refuses an export that is not updated in place (`ModSrcI.inPlaceOk`), an export compiled at another
convention than its interface's, an import whose call sites are lowered at another convention than
its interface's and a slice parameter that its length does not follow. It then runs `Mod.front` on
the closed form of `m`, which `Mod.options` leaves unoptimised. -/
def frontIOf (o : Compile.Options) (m : ModSrcI) : Except String Src := do
  if let some n := m.firstMemOff then
    throw s!"module {m.name}: the interface of export {n} names another function than its member"
  if let some n := m.exportNames.find? (!m.inPlaceOk ·) then
    throw s!"module {m.name}: export {n} takes a reference that the compile cannot update in place"
  if let some n := m.exportNames.find? (!m.exportConvOk ·) then
    throw s!"module {m.name}: export {n} is compiled at another convention than its interface's"
  if let some n := m.firstStubOff then
    throw s!"module {m.name}: the calls of import {n} are lowered at another convention than its interface's"
  unless m.exportNames.all m.toModSrc.exportConvOk do
    throw s!"module {m.name}: export {(m.exportNames.find? (!m.toModSrc.exportConvOk ·)).getD ""} has a slice parameter that its length does not follow"
  front (Mod.options o) m.toModSrc

/-- The optimiser of a module compiled under options `o`: the enabled Core passes at the x64 cost
model, run on the module's library before it is closed. -/
def libOpt (o : Compile.Options) : Opt.LibOpt := o.opt.libOpt Millipede.X64.costModel

/-- The unit of module `m` before the backend, under options `o`: `Mod.frontIOf` of the module
optimised by `Mod.libOpt o`, or of the source module when that refuses the optimised one, so the
passes never make an accepted module refused. -/
def frontI (o : Compile.Options) (m : ModSrcI) : Except String Src :=
  match frontIOf o (m.optimize (libOpt o)) with
  | .ok s => .ok s
  | .error _ => frontIOf o m

/-- The compiler of one module for x64 Linux from its own functions and its imports' interfaces:
from options `o`, the module's source `m` and the signatures `sigs` of the functions that earlier
modules export, it refuses an import whose signature has another convention than its interface or
more stack than its interface's ceiling,
compiles the unit that `Mod.frontI` gives with `Mod.compile`, or with `Mod.compileC` when the
module declares C functions, and records the declarations `m.decls` in the output. -/
def buildI (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Sig) : Except String Out := do
  if let some n := m.firstSigOff sigs then
    throw s!"module {m.name}: the signature of import {n} records another convention or more stack than its interface"
  let s ← frontI o m
  let out ← if m.cImports.isEmpty then compile (x64Tgt o) o s sigs else compileC o m.cImports s sigs
  pure (out.recordDecls m.decls)

/-- The modules `ms` compiled in order by `Mod.buildI` under options `o`, each against the
signatures that the modules before it export, or the first refusal. -/
def buildAllI (o : Compile.Options) (ms : List ModSrcI) : Except String (List Out) :=
  ms.foldlM (fun outs m => do pure (outs ++ [← buildI o m (sigsOf outs)])) []

/-- The convention of signature `sg` passes only words, as a test. -/
def Sig.wordsOnly (sg : Sig) : Bool := sg.kinds.all (· == .word) && sg.ret != .ptr

theorem Sig.wordsOnly_words {sg : Sig} (h : sg.wordsOnly = true) : sg.conv.Words := by
  simp only [Sig.wordsOnly, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

/-- `Mod.buildI` restricted to the modules that the link theorems cover: a module that declares no
C functions, and whose exports take only words unless it holds the root program. -/
def buildIW (o : Compile.Options) (m : ModSrcI) (sigs : String → Option Sig) : Except String Out := do
  let out ← buildI o m sigs
  unless m.cImports.isEmpty && (m.root.isSome || out.exports.all Sig.wordsOnly) do
    throw s!"module {m.name}: it declares C functions or a library export does not take only words"
  pure out

/-- A successful `Mod.frontIOf` is the existing front of the module's closed form with the Core
passes off. -/
theorem frontIOf_ok {o : Compile.Options} {m : ModSrcI} {s : Src} (h : frontIOf o m = .ok s) :
    front (Mod.options o) m.toModSrc = .ok s := by
  unfold frontIOf at h
  -- the five refusals pass, and what remains is the front
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> first | cases h | exact h

/-- A successful `Mod.frontI` is the existing front of the closed form of the module optimised by
`Mod.libOpt o` or of the source module, either of which has the source's meaning
(`ModSrcI.optimize_sem`). -/
theorem frontI_ok {o : Compile.Options} {m : ModSrcI} {s : Src} (h : frontI o m = .ok s) :
    ∃ m', (m' = m.optimize (libOpt o) ∨ m' = m) ∧ front (Mod.options o) m'.toModSrc = .ok s := by
  unfold frontI at h
  split at h
  · rename_i h'; cases h; exact ⟨_, .inl rfl, frontIOf_ok h'⟩
  · exact ⟨m, .inr rfl, frontIOf_ok h⟩

/-- A successful build compiled the unit of a successful front, with `Mod.compile` when the module
declares no C functions and with `Mod.compileC` otherwise, and recorded the module's declarations
in the compile's output. -/
theorem buildI_run {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Sig} {out : Out}
    (h : buildI o m sigs = .ok out) : ∃ s out₀, frontI o m = .ok s ∧
      (if m.cImports.isEmpty then compile (x64Tgt o) o s sigs else compileC o m.cImports s sigs) =
        .ok out₀ ∧ out = out₀.recordDecls m.decls := by
  unfold buildI at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h <;> try cases h
  -- the front, then the compile of its unit
  cases hf : frontI o m with
  | error e => simp [hf] at h
  | ok s =>
    refine ⟨s, ?_⟩
    cases hce : m.cImports.isEmpty <;>
    · simp only [hf, hce, Bool.false_eq_true, ite_false, ite_true] at h ⊢
      split at h
      · cases h
      · rename_i out₀ hc
        cases h; exact ⟨out₀, trivial, hc, rfl⟩

/-- A module with a root program that passed the front keeps the entry function in its unit. -/
theorem frontI_top {o : Compile.Options} {m : ModSrcI} {s : Src} (h : frontI o m = .ok s)
    (hr : m.root.isSome = true) : s.top.isSome = true := by
  obtain ⟨m', hm', hf⟩ := frontI_ok h
  -- the optimised module keeps the source's root
  have hr' : m'.root.isSome = true := by rcases hm' with rfl | rfl <;> simp [ModSrcI.optimize, hr]
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hr'
  exact Comp.X64.Mod.front_root_top hf (p := m'.rootProgram r) (by simp [ModSrcI.toModSrc, hr])

/-- Every output of `Mod.buildIW` is the output of a compiled part (`Part.Compiled`). The build
ran `Mod.compile` on the front's unit, and `Part.ofCompile` of that compile is compiled, because
a module without the entry function exports only functions that take words; recording the
declarations keeps it compiled. -/
theorem buildIW_compiled (o : Compile.Options) (sigs : String → Option Sig) :
    BuildI.Compiled.Statement (buildIW o · sigs) := by
  intro m out h
  unfold buildIW at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  -- the build and the check after it
  cases hb : buildI o m sigs with
  | error e => simp [hb] at h
  | ok out' =>
    simp only [hb] at h
    split at h
    · rename_i hchk
      cases h
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hchk
      obtain ⟨hc, hw⟩ := hchk
      obtain ⟨s, out₀, hf, hcomp, rfl⟩ := buildI_run hb
      simp only [hc, List.isEmpty_nil, ite_true] at hcomp
      -- a module without the entry function exports only words
      have hwords : s.top = none → ∀ sg ∈ out₀.exports, sg.conv.Words := fun ht sg hsg => by
        rcases hw with hr | hw
        · have htop := frontI_top hf hr
          rw [ht] at htop; cases htop
        · exact Sig.wordsOnly_words (List.all_eq_true.1 hw sg (by simpa [Out.recordDecls] using hsg))
      exact ⟨_, rfl, ((Comp.X64.Part.compiled_of_compile hcomp).toCompiled hwords).recordDecls m.decls⟩
    · cases h

end Mod

end Millipede
