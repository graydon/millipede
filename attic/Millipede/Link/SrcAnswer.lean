module

public import Millipede.Link.SrcOpenLower
public import Millipede.Link.SrcLock
public import Millipede.Link.SrcPlace

@[expose] public section

/-!
# The answer of a compiled export from one placement

A compiled export of an added function answers from every placement of its blocks that keeps them
apart in the allocated view, from a frame that holds the parameter words in the argument registers.
The open call there ends, every call of an import that it makes meets the import's precondition,
its clock is within the Core body's steps, and from a running world its outcome gives the Core
result.

Theorem map:
- `impsBefore_stack`: the imports before allocation have the stacks of the allocated imports.
- `ExportOpen.rootData`: the export's function in the allocated view has the block size of the
  body's frame, from `Part.viewP_data` and `OpenProgFacts.dataPre`.
- `ExportOpen.impData`: each import's stack in `openProg` holds its function's block when each
  import's stack holds the frame data of the added function its signature names
  (`openProg_impData`); `ExportOpen.stackData`: a compiled export standing as an import has such a
  stack, from `Part.sig_stack` and `ExportOpen.rootData`.
- `exportAnswer`: the claim above. The guard of the allocated view gives the guard of the view
  before the passes (`Part.apartPre`), from a frame `G` that holds the parameter words in their
  slots and agrees with the given frame under the export's entry map (`agree_slotArgs`). The open
  call before the passes then ends with the Core result (`exportRun`), and the passes carry the
  call to the allocated view (`Part.allocCall`). A halted world stops the call at its entry
  (`oreturns_halted`).
- `srcPreDom`: an entry whose words are those of an environment from which the body is safe lies in
  the export's domain when some placement keeps the blocks apart and the return type fixes the
  returned words (`ExportSrc.RetsDet`). `Part.dom_of_ends` takes the Core body's steps as the bound
  on each placement's clock, which `exportAnswer` gives.
-/

namespace Millipede.Comp.X64

open Millipede.Flat
open Millipede.Mod (viewP ModRun x64Tgt)

/-- An import before allocation has the stack of the allocated import it moves. -/
theorem impsBefore_stack {maps : Array (Array RegAlloc.LocMap)} {I : List Imp} {g : Nat} {im im' : Imp}
    (h : Imp.ofList (impsBefore maps I) g = some im) (h' : Imp.ofList I g = some im') :
    im.stack ≤ im'.stack := by
  simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at h h'
  obtain ⟨im₀, hg, rfl⟩ := h
  rw [h'] at hg; cases hg
  exact Nat.le_refl _

/-- A part that compiled some export runs the passes on some function. -/
theorem Part.exports_ne {P : Part} (hC : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {j : Nat} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) : P.passes.p ≠ [] := by
  rw [hC.exports.choose_spec] at hexp
  intro h0
  simp [Mod.expsOf, h0] at hexp

/-- A compiled export runs the passes on some function. -/
theorem ExportOpen.passes_ne {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {I : List Imp} (X : ExportOpen o modOf top extras p parts P src j I) : P.passes.p ≠ [] :=
  Part.exports_ne X.compiled.run X.exp.choose_spec.1

/-- A compiled export's function in the allocated view has the block size of the frame of the
added function's body. The passes keep the block size of the function in the view before them
(`Part.viewP_data`), which is that of its function in `openProg` (`OpenProgFacts.dataPre`). -/
theorem ExportOpen.rootData {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {I : List Imp} (X : ExportOpen o modOf top extras p parts P src j I) :
    (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data = (callFrame src.fn.body).data := by
  obtain ⟨sg, hexp, hsrc⟩ := X.exp
  obtain ⟨l, hl, -⟩ := driverSplit_openChecked X.split
  have F := openLower_prog X.split X.mem X.compiled.run X.code X.slot.wordRet hexp hsrc hl X.len
  have h := (Part.viewP_data X.compiled.run X.passes_ne (P.base + j)).trans F.dataPre
  simp only [Sel.calleeFn]
  revert h
  cases (viewP P.out P.passes).funs[P.base + j]? with
  | none => intro h; exact h
  | some fn => intro h; exact h

/-- Each import's stack in `openProg` holds its function's data block when each import's stack
holds the frame data of the added function that its signature names. The function of `openProg`
that holds an import has that block size (`openProg_impData`), and moving an import's arguments
keeps its stack. -/
theorem ExportOpen.impData {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {I : List Imp} (X : ExportOpen o modOf top extras p parts P src j I)
    (hstk : ∀ (g : Nat) (im : Imp) (sg : Mod.Sig) (f : FnDef), I[g]? = some im → P.out.imports[g]? = some sg →
      extras.get? sg.name = some f → (callFrame f.body).data ≤ im.stack) :
    ∀ l, Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l → ∀ n im gf,
      openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)) n = some im →
      (openProg extras l).funs[n]? = some gf → gf.data ≤ im.stack := by
  intro l hl n im gf hn hgf
  obtain ⟨g, sg, hJ, hg, hd⟩ := openProg_impData X.split X.mem X.compiled.run X.coh hl hn hgf
  simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hJ
  obtain ⟨im₀, hI, rfl⟩ := hJ
  obtain ⟨src', hx, hsrc⟩ := X.imps g im₀ sg hI hg
  rw [hd src'.fn hx hsrc.slot.wordRet]
  exact hstk g im₀ sg src'.fn hI hg hx

/-- A compiled export of an added function, standing as an import, has a stack that holds the
frame data of the function's body. The export's stack is its frame need (`Part.sig_stack`), which
counts its whole data block, and its function's block is the body's frame data
(`ExportOpen.rootData`). -/
theorem ExportOpen.stackData {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {imps : List Export} (X : ExportOpen o modOf top extras p parts P src j (imps.map (Export.imp P.k)))
    {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (k : Nat) :
    (callFrame src.fn.body).data ≤ (Export.imp k (P.exp imps j fn)).stack := by
  have hI : imps.length = P.base := by simpa using X.len
  have hs := (P.sig_stack hI hj).1
  have hd := X.rootData
  have hv : (viewP P.out P.passes).funs[P.base + j]? = some fn := by
    rw [← hj]; exact viewP_own P.out P.passes j
  rw [Sel.calleeFn, hv, Option.getD_some] at hd
  have hw := fn.data_le_dataW
  rw [← hd]
  show _ ≤ 8 * (((P.sig (imps.map (Export.imp P.k)) j fn).stack - 1) / 8 + 1)
  rw [hs, Lin.fnNeed]
  omega

/-- Words of an environment in the slots of a frame are its words in the slots of any frame that
agrees with it on the slots of the environment's parameters. -/
theorem EnvWords.congr {G G' : Frame} :
    {ps : List Ty} → (env : Env ps) → (∀ i < ps.length, G' (FR + i) = G (FR + i)) →
      EnvWords G env → EnvWords G' env
  | _, .nil, _, _ => trivial
  | _, .cons (varTypes := ts) _ env, h, hw => by
    simp only [EnvWords] at hw ⊢
    exact ⟨by rw [h ts.length (by simp)]; exact hw.1, EnvWords.congr env (fun i hi => h i (by simp; omega)) hw.2⟩

/-- The open call of a compiled export of an added function in the allocated view ends from every
placement of its blocks that keeps them apart, with every call of an import meeting the import's
precondition, within the Core body's steps, and with the Core result when the world is running.
The frame `f` holds the words of an environment `env` from which the body is safe in the argument
registers, the export's entry map pins its parameters, and each import's stack holds the frame data
of the added function that its signature names.
The guard goes back to the view before the passes (`Part.apartPre`) at a frame `G` holding the
words in their slots, where `exportRun` ends the call, and `Part.allocCall` carries the end
forward. -/
theorem exportAnswer {o : Compile.Options} {modOf : String → String} {top : String} {extras : FnTable}
    {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat} {I : List Imp}
    (X : ExportOpen o modOf top extras p parts P src j I)
    (hstk : ∀ (g : Nat) (im : Imp) (sg : Mod.Sig) (f : FnDef), I[g]? = some im → P.out.imports[g]? = some sg →
      extras.get? sg.name = some f → (callFrame f.body).data ≤ im.stack)
    (hpin : ∀ q ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k src.fn.params.length q)
    {oracle : Oracle} {env : Env src.fn.params} {G f : Frame} {h : Heap} {w : World}
    (hsafe : src.fn.body.safe oracle .nil env w) (hG : EnvWords G env)
    (hf : ArgsAt P.k (slotArgs G src.fn.params.length).reverse f)
    {so : StackOracle} {root : Millipede.Block} {bytes : Nat → UInt8}
    (hsz : root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data)
    (hA : OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
      (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root)))) :
    ∃ (out : Outcome) (clk : Nat),
      OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
        (rootFill h root bytes) w (Blocks.start (rootStart h so root)) out clk ∧
      CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root))) ∧
      clk ≤ (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w).steps ∧
      (w.halted = false →
        CoreOut src (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w) out) := by
  -- a frame that agrees with `G` on the parameters' slots and holds zero in every other slot
  obtain ⟨G, hG, hf, hG0⟩ : ∃ G' : Frame, EnvWords G' env ∧
      ArgsAt P.k (slotArgs G' src.fn.params.length).reverse f ∧
      ∀ y, y < FR ∨ FR + src.fn.params.length ≤ y → G' y = 0 := by
    refine ⟨fun y => if FR ≤ y ∧ y < FR + src.fn.params.length then G y else 0,
      EnvWords.congr env (fun i hi => by simp; omega) hG, ?_, fun y hy => by simp; omega⟩
    have hs : slotArgs (fun y => if FR ≤ y ∧ y < FR + src.fn.params.length then G y else 0)
        src.fn.params.length = slotArgs G src.fn.params.length := by
      simp only [slotArgs]
      apply List.map_congr_left
      intro i hi
      simp at hi; simp; omega
    rw [hs]; exact hf
  cases hw : w.halted
  case true =>
    -- a halted world stops the call at its entry
    have hO : OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
        (rootFill h root bytes) w (Blocks.start (rootStart h so root)) ⟨[], rootFill h root bytes, w⟩ 0 :=
      ⟨0, _, rfl, rfl, rfl, rfl, .inl hw⟩
    obtain ⟨hO', hM'⟩ := oreturns_halted (P' := viewP P.out P.passes) (I' := I) (g' := P.base + j)
      (f' := f) hw hO
    exact ⟨_, 0, hO', hM', Nat.zero_le _, fun h => by cases h⟩
  -- the passes' facts, and the frame before the passes
  have hp : P.passes.p ≠ [] := X.passes_ne
  have hmoved := Part.impsBefore_moved X.compiled.run (by simpa [impsBefore] using X.len) X.read
  have hlenPre : (impsBefore P.passes.maps I).length = P.base := by simp [impsBefore, X.len]
  have hAg : RegAlloc.Agree (RegAlloc.mapOf P.passes.maps (P.base + j) 0) G f := agree_slotArgs hpin hf
  have hS := fun g im im' (a : Imp.ofList (impsBefore P.passes.maps I) g = some im)
    (b : Imp.ofList I g = some im') => impsBefore_stack a b
  -- the export zeroes at its entry only fixed slots and slots past its parameters, which hold zero
  have hz : ∀ y ∈ P.zerosAt.getD (P.base + j) [], G y = 0 := by
    obtain ⟨sg, hsg, hname⟩ := X.exp
    have hw := exportWords X.split X.mem X.compiled.run X.code X.slot.wordRet hsg hname
    intro y hy
    have := Part.zerosAt_outside X.compiled.run hy
    exact hG0 y (by omega)
  -- the guard before the passes, and the open call there
  have hApre := Part.apartPre X.compiled.run hp hlenPre hmoved hS hAg hz hA
  have hwrap : root.base.toNat + root.size < 2 ^ 64 :=
    (hA 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)).1.2 _ (Blocks.cur_mem_reach _)
  obtain ⟨out, clk, hO, hM, hclk, hcore⟩ :=
    exportRun (start := rootStart (rootFill h root bytes) so root) X (X.impData hstk) hsafe hw
      (by rw [← X.rootData]; exact hsz) hwrap hG hApre
  -- the passes carry the call to the allocated view
  obtain ⟨clk', hle, hO', hM'⟩ := Part.allocCall X.compiled.run hp hlenPre hmoved hS hAg hz hO hM
  exact ⟨out, clk', hO', hM', Nat.le_trans hle hclk, fun _ => hcore⟩

/-- The returned words of an export with source `src` are fixed by the value they return: two
outcomes that both hold a value by the return convention return the same words. This holds of a
return type whose only representation of a value is its encoding, and it fails for a type with
padding, whose returned words may hold whatever bytes the stack had. This is proof-only evidence. -/
def ExportSrc.RetsDet (src : ExportSrc) : Prop :=
  ∀ (v : src.fn.ret.carrier) (out out' : Outcome), src.RetAt v out → src.RetAt v out' → out.rets = out'.rets

/-- The returned words of an export are fixed by the value they return when the return type is
canonical, so that the only bytes representing a value are its encoding. Both outcomes return
`slotN` words, and each word is the chunk of the encoding at its place. -/
theorem ExportSrc.retsDet_of_canonical (src : ExportSrc) [Data.Canonical src.fn.ret.carrier] :
    src.RetsDet := by
  intro v out out' ⟨hl, B, hB, hW⟩ ⟨hl', B', hB', hW'⟩
  rw [Data.reprBytes_canon hB] at hW
  rw [Data.reprBytes_canon hB'] at hW'
  apply List.ext_getElem (by rw [hl, hl'])
  intro i hi hi'
  have e := Flat.wordsAt_iff.1 hW i (by omega)
  have e' := Flat.wordsAt_iff.1 hW' i (by omega)
  simp only [Frame.ofList, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some] at e e'
  rw [e, e']

/-- An entry of a compiled export of an added function lies in the export's domain when its words
are those of an environment from which the body is safe, some placement of the export's blocks
keeps them apart, and the export's return type fixes its returned words (`ExportSrc.RetsDet`).
The entry's frame `f` holds the parameter words of a frame `G` in C's order in the argument
registers, and `G` holds the environment's words in its slots.
Every apart placement ends within the Core body's steps (`exportAnswer`), so `Part.dom_of_ends`
applies with that bound. A halted world ends each call at its entry with that world, and from a
running world each end gives the Core result (`CoreOut`), whose world is the Core world and whose
returned words are those of the given placement's end, by `ExportSrc.RetsDet`. -/
theorem srcPreDom {o : Compile.Options} {modOf : String → String} {top : String} {extras : FnTable}
    {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat} {I : List Imp}
    (X : ExportOpen o modOf top extras p parts P src j I)
    (hstk : ∀ (g : Nat) (im : Imp) (sg : Mod.Sig) (f : FnDef), I[g]? = some im → P.out.imports[g]? = some sg →
      extras.get? sg.name = some f → (callFrame f.body).data ≤ im.stack)
    (hpin : ∀ q ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k src.fn.params.length q)
    (hdet : src.RetsDet) (hI0 : ∀ g im, Imp.ofList I g = some im → im.LendsNone)
    {oracle : Oracle} {env : Env src.fn.params} {G f : Frame} {h : Heap} {w : World}
    (hsafe : src.fn.body.safe oracle .nil env w) (hG : EnvWords G env)
    (hf : ArgsAt P.k (slotArgs G src.fn.params.length).reverse f)
    (hplace : ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root)))) :
    P.Dom I j oracle (slotArgs G src.fn.params.length).reverse h w := by
  -- the Core result, and the words the given placement's end returns
  let r := src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (calleeTm src.fn.body).hb env w
  have hplace' := hplace
  obtain ⟨so₀, root₀, bytes₀, hsz₀, hA₀⟩ := hplace'
  obtain ⟨out₀, -, -, -, -, hcore₀⟩ := exportAnswer X hstk hpin hsafe hG hf hsz₀ hA₀
  refine Part.dom_of_ends h (P.shared_words X.words _) hI0 (clk := r.steps) (w' := if w.halted then w else r.world) (rets := out₀.rets)
    hf (by simpa only [P.blocksAt_words X.words] using hplace) fun so root bytes hsz hA => ?_
  simp only [P.blocksAt_words X.words] at hA ⊢
  -- each apart placement ends within the Core steps
  obtain ⟨out, clk, ⟨n, s, hn, hclk, -, hw, hend⟩, hM, hle, hcore⟩ :=
    exportAnswer X hstk hpin hsafe hG hf hsz hA
  refine ⟨n, s, hn, hend.imp id fun ⟨fn, a, b, c, _⟩ => ⟨fn, a, b, c⟩, hclk ▸ hle, ?_, ?_, hM,
    fun _ y hy => by simp [P.lent_words X.words] at hy⟩
  all_goals cases hwh : w.halted
  · -- a running world ends with the Core world
    simp only [Bool.false_eq_true, ↓reduceIte]; rw [hw]; exact (hcore hwh).world
  · -- a halted world stays at the entry
    have hs := ostep_run_halted (costModel := Millipede.X64.costModel) (oracle := oracle)
      (P := viewP P.out P.passes) (I := I)
      (s := linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root))) hwh n
    rw [hs] at hn; cases hn
    simp [linEntry]
  · -- the words of a running end are the Core value's, which fix them
    intro hs
    obtain ⟨fn, -, hfn, -, hr⟩ := hend.resolve_left (by rw [hs]; decide)
    have K := hcore hwh
    have K₀ := hcore₀ hwh
    have hrun : r.world.halted = false := by rw [← K.world, ← hw]; exact hs
    exact ⟨fn, hfn, hr ▸ hdet _ _ _ (K.running hrun) (K₀.running hrun)⟩
  · -- a halted world stays at the entry, which is halted
    intro hs
    have hs' := ostep_run_halted (costModel := Millipede.X64.costModel) (oracle := oracle)
      (P := viewP P.out P.passes) (I := I)
      (s := linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root))) hwh n
    rw [hs'] at hn; cases hn
    simp [linEntry, hwh] at hs

/-- An entry of a compiled export of an added function, whose imports are compiled exports that
can stand for the module's signatures, lies in the export's domain when its words are those of an
environment from which the body is safe and the return type fixes the returned words. The
placement that `srcPreDom` asks for is `Part.placement`, from the export's stack bound. -/
theorem srcPreDom_placed {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {src : ExportSrc} {j : Nat}
    {imps : List Export} (X : ExportOpen o modOf top extras p parts P src j (imps.map (Export.imp P.k)))
    (hshape : ∀ g e, imps[g]? = some e → ImpShapeW P.k (Compile.x64C P.o) P.out g e)
    (hstk : ∀ (g : Nat) (im : Imp) (sg : Mod.Sig) (f : FnDef), (imps.map (Export.imp P.k))[g]? = some im →
      P.out.imports[g]? = some sg → extras.get? sg.name = some f → (callFrame f.body).data ≤ im.stack)
    (hpin : ∀ q ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k src.fn.params.length q)
    (hdet : src.RetsDet) {oracle : Oracle} {env : Env src.fn.params} {G f : Frame} {h : Heap} {w : World}
    (hsafe : src.fn.body.safe oracle .nil env w) (hG : EnvWords G env)
    (hf : ArgsAt P.k (slotArgs G src.fn.params.length).reverse f) :
    P.Dom (imps.map (Export.imp P.k)) j oracle (slotArgs G src.fn.params.length).reverse h w := by
  obtain ⟨sg, hsg, -⟩ := X.exp
  have hI : imps.length = P.base := by simpa using X.len
  exact srcPreDom X hstk hpin hdet (ImpShapeW.lendsNoneAll hshape) hsafe hG hf
    (Part.placement X.compiled hI (fun g e he => (hshape g e he).toImpShape) hsg oracle f h w)

end Millipede.Comp.X64
