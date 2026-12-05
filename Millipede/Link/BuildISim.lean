module

public import Millipede.Link.LinkComposeI

@[expose] public section

/-!
# The compile of a module's parts, reduced to the open pieces of `BuildISim.Statement`

`Mod.build` compiles a module as its parts (`ModSrcI.parts`), one per own member and one for the
root, each by `Mod.buildPart` against the signatures the parts before it export. A member's part
holds one function whose callees are all imports, and the root's part holds the entry function and
no member, so what a compiled part gives (`ModuleSimI`) splits by the kind of part. A member's part
meets its contracts wherever it is placed (`MemberPlaced.Statement`) and realizes its member's
meaning (`MemberExport.Statement`), and the root's part runs as its programs do
(`RootPart.Statement`). The other conjuncts are vacuous for each kind, and the facts that the
compile ran (`PartBuilt`) are read off `Mod.buildPart`.

## Theorem map

- `buildPart_built`: a part that `Mod.buildPart` accepts is a compiled part with `PartBuilt`, from
  `Mod.buildPart_run`, `Mod.frontOf_shape`, `compileCalls_ok` and `Part.compiled_of_compile`, with
  `front_top_isSome` for the entry function.
- `buildISim_of_pieces`: `BuildISim.Statement` for `Mod.buildPart` from the three open pieces and
  `buildPart_built`.
- `buildAll_built`: `Mod.buildAll` builds the modules' parts in order (`ModulesBuiltI`), from
  `foldlM_snoc_get`.
- `buildAll_sound`: the bytes of modules that `Mod.buildAll` compiles and `Mod.linkImage` links are
  sound for a program that the last part's root is, from `buildAll_built` and `modulesI_sound`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## The open pieces -/

/-- The compiled part of an own member of a module meets its contracts wherever a link places it,
when its machine imports stand for its imports (`ImpsAt`). The member's function may take and its
callees may receive references, so the machine contracts of reference parameters are part of this
claim. It is open. -/
def MemberPlaced.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → ModulePlaced P imps

/-- The compiled part of an own member of a module realizes the member's meaning at every meaning of
its imports that its machine imports stand for (`ExportsRealize`). It is open. -/
def MemberExport.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root = none → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → ExportsRealize m P calleeSems imps

/-- The compiled part of a module's root runs as the root's programs do at every meaning of its
imports that its machine imports stand for (`RootRealizes`). It is open. -/
def RootPart.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part)
    (calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)) (imps : List Export),
    m.IsPart → m.cImports = [] → m.root.isSome = true → PartBuilt o m sigs out P →
    ImpsAt m P calleeSems imps → RootRealizes m P calleeSems imps

/-! ## What a compile of a part ran -/

/-- A compiled part stays compiled when its output records other declarations, since no fact of
`Part.CompiledI` reads them. -/
theorem Part.CompiledI.recordDecls {P : Part} (C : P.CompiledI) (decls : List (String × Mod.Decl)) :
    ({ P with out := P.out.recordDecls decls } : Part).CompiledI :=
  ⟨⟨C.run.passes, C.run.exports, C.run.stackLe, C.run.pins, C.run.base, C.run.names, C.run.noEntry, C.run.emit,
    C.run.guard, C.run.hasMain, C.run.noC, C.run.opts⟩, C.sel, C.live, C.ar, C.cg, C.conv⟩

/-- The unit of a successful front holds the entry function exactly when the module holds a root. -/
theorem front_top_isSome {o : Compile.Options} {m : ModSrcI} {s : Src} (h : Mod.front o m = .ok s) :
    s.top.isSome = m.root.isSome := by
  cases hr : m.root with
  | some r => exact Mod.front_top h (by simp [hr])
  | none =>
    -- the table of a module without a root has no entry function
    obtain ⟨m', hm', hf⟩ := Mod.front_ok h
    have hr' : m'.root = none := by rcases hm' with rfl | rfl <;> simp [ModSrcI.optimize, hr]
    obtain ⟨tab, F⟩ := Mod.frontOf_shape hf
    have ht := F.table
    unfold Mod.tableL at ht
    simp only [bind, Except.bind, pure, Except.pure, hr'] at ht
    rw [F.top]
    split at ht
    · cases ht
    · cases ht; rfl

/-- A part without C functions that `Mod.buildPart` accepts is the compiled part of the compile it
ran, with its output recording the module's declarations (`PartBuilt`). -/
theorem buildPart_built {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} (h : Mod.buildPart o m sigs = .ok out) (hc : m.cImports = []) :
    ∃ P, PartBuilt o m sigs out P := by
  obtain ⟨hoff, s, out₀, hs, hcomp, -, rfl⟩ := Mod.buildPart_run h hc
  obtain ⟨imps, -, hi, -, himp, -⟩ := compileCalls_ok hcomp
  -- the compile's imports are the signatures of the module's imports' names
  obtain ⟨m', hm', hf⟩ := Mod.front_ok hs
  obtain ⟨tab, F⟩ := Mod.frontOf_shape hf
  have hnames : out₀.imports.map (·.name) = m.imports.map (·.decl.name) := by
    rw [himp, importSigs_names hi, F.imports]
    rcases hm' with rfl | rfl <;> rfl
  refine ⟨{ Part.ofCompile o s out₀ with out := out₀.recordDecls m.decls }, rfl, rfl, hs, hoff,
    (Part.compiled_of_compile hcomp).recordDecls m.decls, front_top_isSome hs, fun x hx => ?_,
    fun sg hsg => ?_, fun sg hsg => importSigs_name hi (himp ▸ hsg)⟩
  · have hm : x.decl.name ∈ out₀.imports.map (·.name) := hnames ▸ List.mem_map_of_mem hx
    simpa [Mod.Out.recordDecls] using hm
  · have hm : sg.name ∈ m.imports.map (·.decl.name) := hnames ▸ List.mem_map_of_mem hsg
    simpa [eq_comm] using hm

/-! ## `BuildISim.Statement` from its pieces -/

/-- Every part that `Mod.buildPart` accepts, without C functions, is a compiled part with
`ModuleSimI`, when the three open pieces hold. A member's part has no root, and the root's part holds
the entry function and exports nothing, so each conjunct of `ModuleSimI` is one piece or vacuous. -/
theorem buildISim_of_pieces {o : Compile.Options} (hplaced : MemberPlaced.Statement o)
    (hexport : MemberExport.Statement o) (hroot : RootPart.Statement o) :
    BuildISim.Statement o (Mod.buildPart o) := by
  intro m sigs out hpart hc h
  obtain ⟨P, B⟩ := buildPart_built h hc
  refine ⟨P, { B with sim := fun calleeSems imps hI => ?_ }⟩
  cases hr : m.root with
  | none =>
    exact ⟨fun _ => hplaced m sigs out P calleeSems imps hpart hc hr B hI,
      hexport m sigs out P calleeSems imps hpart hc hr B hI, fun r h => by simp [hr] at h⟩
  | some r =>
    -- the root's part holds the entry function and exports nothing
    have htop : P.s.top.isSome = true := by rw [B.top, hr]; rfl
    obtain ⟨m', hm', hf⟩ := Mod.front_ok B.front
    obtain ⟨tab, F⟩ := Mod.frontOf_shape hf
    have hx : m.exports = [] := by
      rcases hm' with rfl | rfl
      · exact F.rootNoExports (by simp [ModSrcI.optimize, hr])
      · exact F.rootNoExports (by simp [hr])
    refine ⟨fun ht => by simp [ht] at htop, fun _ e he => by simp [hx] at he,
      hroot m sigs out P calleeSems imps hpart hc (by simp [hr]) B hI⟩

/-! ## The modules' parts built in order -/

/-- A fold that appends to its accumulator the result of `f` on the accumulator and each element
gives, at each element, `f`'s result on the outputs before it. -/
theorem foldlM_snoc_get {α : Type 1} {β : Type} {f : List β → α → Except String β}
    {g : List β → α → Except String (List β)}
    (hg : ∀ outs x, g outs x = (f outs x).bind fun v => pure (outs ++ [v])) :
    ∀ (xs : List α) (acc outs : List β), xs.foldlM g acc = .ok outs →
      outs.length = acc.length + xs.length ∧ outs.take acc.length = acc ∧
      ∀ i x out, xs[i]? = some x → outs[acc.length + i]? = some out →
        f (outs.take (acc.length + i)) x = .ok out
  | [], acc, outs, h => by
    cases h
    exact ⟨by simp, by simp, fun i x out hx => by simp at hx⟩
  | x :: xs, acc, outs, h => by
    simp only [List.foldlM_cons, hg, bind, Except.bind] at h
    cases hf : f acc x with
    | error e => simp [hf] at h
    | ok y =>
      simp only [hf, pure, Except.pure] at h
      obtain ⟨hl, ht, hg⟩ := foldlM_snoc_get hg xs _ _ h
      have ht' : outs.take acc.length = acc := by
        have := congrArg (List.take acc.length) ht
        simpa [List.take_take] using this
      refine ⟨by simp [hl]; omega, ht', fun i z out hz ho => ?_⟩
      cases i with
      | zero =>
        -- the first element's output is the one appended first
        have hy : outs[acc.length]? = some y := by
          have := congrArg (·[acc.length]?) ht
          simpa [List.getElem?_take] using this
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hz ho ⊢
        rw [ho] at hy; cases hy; subst hz; rw [ht']; exact hf
      | succ i =>
        have := hg i z out (by simpa using hz) (by simpa [Nat.add_assoc, Nat.add_comm 1] using ho)
        simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- A part of a module keeps the module's C functions. -/
theorem parts_cImports {src m : ModSrcI} (h : m ∈ src.parts) : m.cImports = src.cImports := by
  simp only [ModSrcI.parts, List.mem_append, List.mem_filterMap, Option.mem_toList,
    Option.map_eq_some_iff] at h
  rcases h with ⟨⟨_, mem⟩, -, h⟩ | ⟨r, -, rfl⟩
  · split at h
    · cases h; rfl
    · cases h
  · rfl

/-- Modules without C functions that `Mod.buildAll` compiles give their parts built in order by
`Mod.buildPart`, each against the signatures that the parts before it export. -/
theorem buildAll_built {o : Compile.Options} {ms : List ModSrcI} {outs : List Mod.Out}
    (h : Mod.buildAll o ms = .ok outs) (hc : ∀ m ∈ ms, m.cImports = []) :
    ModulesBuiltI (Mod.buildPart o) (ms.flatMap ModSrcI.parts) outs := by
  unfold Mod.buildAll Mod.buildParts at h
  cases hck : ms.forM Mod.checkModule with
  | error e => simp [hck, bind, Except.bind] at h
  | ok u =>
    simp only [hck, bind, Except.bind] at h
    -- every module passed its checks
    have hchk : ∀ src ∈ ms, Mod.checkModule src = .ok () := by
      clear h
      induction ms with
      | nil => simp
      | cons a ms ih =>
        simp only [List.forM, bind, Except.bind] at hck
        cases ha : Mod.checkModule a with
        | error e => simp [ha] at hck
        | ok v =>
          simp only [ha] at hck
          intro src hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact ha
          · exact ih (fun m hm => hc m (List.mem_cons_of_mem _ hm)) hck src hs
    obtain ⟨hl, -, hg⟩ := foldlM_snoc_get (f := fun outs p => Mod.buildPart o p fun n => (none : Option Mod.Sig).orElse fun _ => Mod.sigsOf outs n)
      (fun _ _ => by simp only [Except.bind]) _ [] outs h
    refine ⟨fun i m out hm ho => by simpa using hg i m out hm (by simpa using ho), by simpa using hl,
      fun m hm => ?_, fun m hm => ?_⟩
    · obtain ⟨src, hs, hm⟩ := List.mem_flatMap.1 hm
      rw [parts_cImports hm]; exact hc src hs
    · obtain ⟨src, hs, hm⟩ := List.mem_flatMap.1 hm
      exact ⟨src, hchk src hs, hm⟩

/-- Modules without C functions that `Mod.buildAll` compiles under options `o`, linked by
`Mod.linkImage` and written as an ELF file, give bytes sound for a program `p` that the root of the
last of their parts is at the link's meaning, when the parts fit together (`LinkSrcI`) and
`BuildISim.Statement` holds for `Mod.buildPart`. -/
theorem buildAll_sound {o : Compile.Options} (hB : BuildISim.Statement o (Mod.buildPart o))
    {ms : List ModSrcI} {outs : List Mod.Out} {p : Program} {img : Image} {bs : List UInt8}
    (h : Mod.buildAll o ms = .ok outs) (hc : ∀ m ∈ ms, m.cImports = [])
    (hroot : RootOfI (ms.flatMap ModSrcI.parts) p) (hl : LinkSrcI (ms.flatMap ModSrcI.parts))
    (himg : Mod.linkImage (Mod.x64Tgt o) outs = .ok img) (hw : x64Linux.fmt.write img = .ok bs) :
    SoundFor x64Linux p bs :=
  modulesI_sound hB (buildAll_built h hc) hroot hl himg hw

end Millipede.Comp.X64
