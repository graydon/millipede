module

public import Millipede.Link.LinkImage
public import Millipede.Top.ModFront

@[expose] public section

/-!
# The link of modules that `Mod.build` compiled one at a time

Each module of a link is compiled alone by `Mod.build`, and the link theorem of modules compiled by
interface (Link/LinkComposeI.lean) reads two facts off those compiles and their link, which this
file states and proves.

Theorem map:
- `buildParts`: a module that `Mod.compile` accepts is a compiled part, by
  `Part.compiled_of_compile`.
- `Part.Compiled.recordDecls`: a compiled part stays compiled when `Mod.build` records the module's
  declarations in its output.
- `linkInOrder_of_linkImage`: `Mod.linkImage` of modules that import only from modules before them
  is `Mod.linkInOrder`.
- `buildLink`: the link of compiled parts has the linker's facts, from `linkInOrder_of_linkImage`
  and `LinkFacts.of_linkInOrder`.
- `hasMain_init`: when exactly one module of a list holds the entry function and the last does, no
  module before it does.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## The link of modules that `Mod.build` compiled, from open statements -/

/-- A module that `Mod.compile` accepts is a compiled part (`Part.Compiled`) with the compile's
options, unit and output: the compile's checks give the facts the link theorems take of a
module. -/
def BuildParts.Statement : Prop :=
  ∀ (o : Compile.Options) (s : Mod.Src) (sigs : String → Option Mod.Sig) (out : Mod.Out),
    Mod.compile (Mod.x64Tgt o) o s sigs = .ok out →
    (s.top = none → ∀ sg ∈ out.exports, sg.conv.Words) →
    ∃ P : Part, P.o = o ∧ P.s = s ∧ P.out = out ∧ P.Compiled ∧
      P.ar = fun j => min 6 (s.words.getD j 0 - Flat.FR)

/-- A module that `Mod.compile` accepts is a compiled part: the part that `Part.ofCompile` reads
off the compile, by `Part.compiled_of_compile`. -/
theorem buildParts : BuildParts.Statement := fun o s _ out h hw =>
  ⟨Part.ofCompile o s out, rfl, rfl, rfl, (Part.compiled_of_compile h).toCompiled hw, rfl⟩

/-- Each module of `ms` imports only signatures that a module before it exports. -/
def ImportsBefore (ms : List Mod.Out) : Prop :=
  ∀ (i : Nat) (m : Mod.Out), ms[i]? = some m → ∀ sg ∈ m.imports,
    ∃ (j : Nat) (m' : Mod.Out), j < i ∧ ms[j]? = some m' ∧ sg ∈ m'.exports

/-- `Mod.linkImage` links modules that each import only from modules before them in the order
given, so it returns the image of `Mod.linkInOrder`. Its checks make the exported names distinct,
so the owner of each imported name is the module before that exports it, and the order check
passes. -/
theorem linkInOrder_of_linkImage {Tg : Mod.Tgt} {ms : List Mod.Out} {img : Image}
    (hb : ImportsBefore ms) (h : Mod.linkImage Tg ms = .ok img) : Mod.linkInOrder Tg ms = .ok img := by
  unfold Mod.linkImage at h
  split at h
  · exact h
  rename_i hin
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  have hn := (Mod.linkChecks_ok hc).2.1
  -- every import's owner is the module before that exports it
  refine absurd ?_ hin
  simp only [Mod.inOrder, List.all_eq_true]
  intro x hx sg hsg
  obtain ⟨j, m', hj, hm', hmem⟩ := hb x.2 x.1 (List.mem_zipIdx_iff_getElem?.1 hx) sg hsg
  simp only [Mod.ownerIn, Mod.mapOfList_get hn (Mod.mem_expList hm' hmem)]
  simpa using hj

/-- The compiled parts `ps` followed by the part `T` that alone holds the entry function, each
importing only from parts before it, linked by `Mod.linkImage` and written as an ELF file, have the
linker's facts (`LinkFacts`): the link's checks give them. -/
def BuildLink.Statement : Prop :=
  ∀ (o : Compile.Options) (ps : List Part) (T : Part) (img : Image) (bs : List UInt8),
    (∀ P ∈ T :: ps, P.o = o ∧ P.Compiled) → T.s.top.isSome = true → (∀ P ∈ ps, P.s.top = none) →
    ImportsBefore (outsOf (ps ++ [T])) →
    Mod.linkImage (Mod.x64Tgt o) (outsOf (ps ++ [T])) = .ok img → x64Linux.fmt.write img = .ok bs →
    ∃ (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat),
      LinkFacts ps T o A objs entry sz img bs

/-- Compiled parts that import only from parts before them and that `Mod.linkImage` links have the
linker's facts: the link is `Mod.linkInOrder` (`linkInOrder_of_linkImage`), whose checks give the
facts (`LinkFacts.of_linkInOrder`). -/
theorem buildLink : BuildLink.Statement := by
  intro o ps T img bs C htop ht hb hli hw
  obtain ⟨objs, sz, L⟩ := LinkFacts.of_linkInOrder (fun P hP => (C P hP).2.toI) ht htop
    (linkInOrder_of_linkImage hb hli) hw
  exact ⟨_, objs, entrySym, sz, L⟩

/-- A compiled part stays compiled when its output records other declarations, since no fact of
`Part.Compiled` reads them. -/
theorem Part.Compiled.recordDecls {P : Part} (C : P.Compiled) (decls : List (String × Mod.Decl)) :
    ({ P with out := P.out.recordDecls decls } : Part).Compiled :=
  ⟨⟨C.run.passes, C.run.exports, C.run.stackLe, C.run.pins, C.run.base, C.run.names, C.run.noEntry, C.run.emit,
    C.run.guard, C.run.hasMain, C.run.noC, C.run.opts⟩, C.sel, C.live, C.ar, C.cg, C.conv, C.words⟩

/-- In a list of modules that ends with one that holds the entry function, and of which exactly
one holds it, no module before the last holds it. -/
theorem hasMain_init {ms : List Mod.Out} {last : Mod.Out} (hl : last.hasMain = true)
    (h : ((ms ++ [last]).filter (·.hasMain)).length = 1) : ∀ out ∈ ms, out.hasMain = false := by
  simp only [List.filter_append, List.length_append, List.filter_cons, hl, ite_true, List.filter_nil,
    List.length_singleton, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  intro out hout
  simpa using h out hout

end Millipede.Comp.X64
