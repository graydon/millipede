module

public import Millipede.Link.LinkPlacedI
public import Millipede.Link.ImpShapeI
public import Millipede.Link.BuildIFactsHyp

@[expose] public section

/-!
# The machine side of a module compiled by interface

A module compiled by interface calls each import at the signature it recorded for the import's
name, and a link supplies, for each import, a machine function with the shape that signature
describes (`ImpShapeI`). This module proves what the machine gives such a module: wherever a link
places it, its exports meet their contracts (`ModulePlaced`), and each of its exports has the shape
of the signature the module exports for it, so it can stand for an import of another module.

Both are proved when the calls lend no memory. A module whose imports all take only words calls
each of them as the word-only machinery of `Part.exps_hold` expects, because a word-only signature
lends no range, so its import owns no byte and shares none (`ImpShapeI.toImpShape`). An export's
shape holds for every convention except that its meaning reads only the bytes lent to it, which is
proved for exports that take only words. The cases with references are open claims, stated below
with what blocks them.

## Theorem map

- `ImpShapeI.toImpShape`: an import shaped by a word-only signature has the word-only `ImpShape`.
- `ImpsShaped.impShape`: every import of a part whose imported signatures take only words has
  `ImpShape` at its index, from `ImpShapeI.toImpShape`.
- `Part.modulePlacedW`: a compiled part without the entry function whose imported signatures take
  only words meets `ModulePlaced`, from `ImpsShaped.impShape`, `Part.abiFor_of`, `Part.exps_hold`
  and `Part.exps_quiet`. `ModulePlacedRef.Statement` is the claim for imports that take references.
- `Part.exp_keepsI`, `Part.sig_stack_leI`: an export keeps every byte it does not own, and its
  stack is within the stack its signature records, for every convention.
- `Part.impShapeI_exp`: an export of a compiled part that reads only the bytes lent to it
  (`Part.ExpReadI`) has the shape of its exported signature, from the two lemmas above.
- `Part.expReadI_words`: an export of a part all of whose signatures take only words reads only
  the bytes lent to it, from `Part.expsRead`. `ExpReadLent.Statement` is the claim for references.
- `BuildIFacts.exportShape`: each export of the body-free build has a machine export of its name
  with the shape of a signature the part exports, the shape part of `ExportRealizes`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## Imports that take only words -/

/-- An import shaped by a signature that takes only words owns no byte, since the convention lends
it no range. -/
theorem ImpShapeI.ownsNone {k c : Nat} {sg : Mod.Sig} {e : Export} (h : ImpShapeI k c sg e)
    (hw : sg.conv.Words) (args : List UInt64) (a : UInt64) : ¬ e.sig.Owned args a := by
  simp [Sig.Owned, h.data, SigConv.lent, SigConv.ranges_words hw]

/-- An import shaped by a signature that takes only words shares no range. -/
theorem ImpShapeI.sharesNone {k c : Nat} {sg : Mod.Sig} {e : Export} (h : ImpShapeI k c sg e)
    (hw : sg.conv.Words) (args : List UInt64) : e.sig.shared args = [] := by
  simp [h.shared, SigConv.shared, SigConv.ranges_words hw]

/-- An import shaped by a signature that takes only words, which a module recorded as its import
`g`, has the word-only shape `ImpShape` at `g`: it owns and shares no byte, so the bytes lent to it
are the bytes it owns, and no argument word lends a range, so each word it reads is live at the
signature's entry. -/
theorem ImpShapeI.toImpShape {k c : Nat} {sg : Mod.Sig} {e : Export} (h : ImpShapeI k c sg e)
    (hw : sg.conv.Words) {out : Mod.Out} {g : Nat} (hg : out.imports[g]? = some sg) :
    ImpShape k c out g e := by
  have hsame : ∀ sg', out.imports[g]? = some sg' → sg' = sg := fun sg' h' => by
    rw [hg] at h'; exact (Option.some.inj h').symm
  exact
    { sig := ⟨sg, hg, h.name, h.rets⟩
      ownsNone := h.ownsNone hw
      sharesNone := h.sharesNone hw
      fits := h.fits
      onOwned := h.onLent.onOwned (h.sharesNone hw)
      preOnOwned := h.preOnLent.preOnOwned (h.sharesNone hw)
      keeps := h.keeps
      retsLen := h.retsLen
      reads := fun sg' h' j hj hr => by
        rw [hsame sg' h']
        exact (h.reads j hj hr).resolve_right (by simp [SigConv.lendsAt_words hw])
      stack := fun sg' h' => hsame sg' h' ▸ h.stack
      stackLe := fun sg' h' => hsame sg' h' ▸ h.stackLe
      fit := fun sg' h' => hsame sg' h' ▸ h.fit
      entryLive := fun sg' h' => hsame sg' h' ▸ h.entryLive
      liveMapped := fun sg' h' => hsame sg' h' ▸ h.liveMapped
      overLe := h.overLe
      pot := fun sg' h' => hsame sg' h' ▸ h.pot }

/-- The machine import at index `g` of a list named as a part's imported signatures carries the
name of the signature at `g`, and the list is as long as the signatures. -/
theorem imps_named {P : Part} {imps : List Export}
    (hn : imps.map (·.name) = P.out.imports.map (·.name)) :
    imps.length = P.base ∧ ∀ (g : Nat) (e : Export), imps[g]? = some e →
      ∃ sg : Mod.Sig, P.out.imports[g]? = some sg ∧ e.name = sg.name := by
  have hI : imps.length = P.base := by simpa using congrArg List.length hn
  refine ⟨hI, fun g e he => ?_⟩
  have hg : g < P.out.imports.length := by
    have := (List.getElem?_eq_some_iff.1 he).1; simp only [Part.base] at hI; omega
  have hx := congrArg (·[g]?) hn
  simp only [List.getElem?_map, he, List.getElem?_eq_getElem hg, Option.map_some,
    Option.some.injEq] at hx
  exact ⟨_, List.getElem?_eq_getElem hg, hx⟩

/-- Each machine import of a part, named as its imported signatures and shaped by them, has the
word-only shape at its index when every imported signature takes only words. -/
theorem ImpsShaped.impShape {P : Part} {imps : List Export}
    (hn : imps.map (·.name) = P.out.imports.map (·.name)) (hs : ImpsShaped P imps)
    (hw : ∀ sg ∈ P.out.imports, sg.conv.Words) :
    ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e := by
  intro g e he
  obtain ⟨sg, hsg, hname⟩ := (imps_named hn).2 g e he
  have hm := List.mem_of_getElem? hsg
  exact (hs e (List.mem_of_getElem? he) sg hm hname.symm).toImpShape (hw sg hm) hsg

/-- A compiled part without the entry function whose imported signatures take only words meets
its contracts wherever a link places it, with machine imports named and shaped by those
signatures. This is the placed conjunct of `ModuleSimI` for such a module. The imports have the
word-only shape (`ImpsShaped.impShape`), so the part's exports hold by `Part.exps_hold` and run
outside `avoid` by `Part.exps_quiet`, as in `Part.modulePlaced`. -/
theorem Part.modulePlacedW {P : Part} (C : P.CompiledI) (ht : P.s.top = none) {imps : List Export}
    (hn : imps.map (·.name) = P.out.imports.map (·.name)) (hs : ImpsShaped P imps)
    (hw : ∀ sg ∈ P.out.imports, sg.conv.Words) : ModulePlaced P imps := by
  have hI := (imps_named hn).1
  have hshape := hs.impShape hn hw
  intro symTab Ctx avoid hst hre hl hdist hown himps
  have hpl : P.Placed imps symTab Ctx :=
    { distinct := hdist
      quiet := fun e he => (himps e he).2.mono fun t h => by simp [Part.site, h] }
  have hh := Part.exps_hold (Part.abiFor_of C.run C.sel ht C.cg C.live hI hshape) C.ar hst hre hl
    (fun e he => (himps e he).1) hpl
  have hq := Part.exps_quiet avoid C.run C.sel ht C.cg C.live C.ar hI hshape hst hre hl hdist hown
    (fun e he => (himps e he).2)
  exact fun e he => ⟨hh e he, hq e he⟩

/-- Each compiled part without the entry function meets its contracts wherever a link places it,
with machine imports named and shaped by its imported signatures, references included, when every
argument word that lends a range to an import is live at the import's entry in the part's view.
`Part.modulePlacedW` proves it when every imported signature takes only words; the claim is open
for imports that take references. The machine call of such an import is proved: `callSymAt_at` runs
a call whose lent bytes lie in the caller's live blocks or outside its stack region (`ImpLent`), and
`orc_imp` keeps the caller's lent blocks related across it when the open run's invariant `OInv`
places each lent byte in a live or a lent block (`ImpLentIn`). What is missing is that invariant
for the open run of an export, which the export's answer does not give: `Part.meetsQuiet_of` gets it
from imports that lend nothing (`ImpShape.lentNone`), and the shape `ImpShape` it takes still asks
that. The call block moves an argument word into its register only when its location is live at
the import's entry, which the last premise asks and the view of an import from its convention alone
(`Mod.stubAtAbi`) gives. This is proof-only. -/
def ModulePlacedRef.Statement : Prop :=
  ∀ (P : Part) (imps : List Export), P.CompiledI → P.s.top = none →
    imps.map (·.name) = P.out.imports.map (·.name) → ImpsShaped P imps →
    (∀ sg ∈ P.out.imports, ∀ j, sg.conv.lendsAt j = true → P.k + Compile.x64Args.getD j 0 ∈ sg.live) →
    ModulePlaced P imps

/-! ## The shape of an export -/

/-- Export `j` of compiled part `P`, with code `fn` and imports `imps`, reads only the bytes lent
to it: its meaning, bound and precondition agree on two memories that agree on those bytes. This is
proof-only. -/
structure Part.ExpReadI (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) : Prop where
  /-- the meaning and the bound read only the lent bytes on entries that meet the precondition -/
  onLent : (P.exp imps j fn).OnLent
  /-- the precondition reads only the lent bytes -/
  preOnLent : (P.exp imps j fn).PreOnLent

/-- The meaning of each export of a compiled part leaves every byte it does not own as it was,
because the outcome it answers keeps the entry's bytes outside the writable lent ranges, and so
does the meaning of an entry without an answer. -/
theorem Part.exp_keepsI (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) :
    (P.exp imps j fn).Keeps := by
  intro oracle vs h w y hy
  simp only [Part.exp, Answers.mean, answerOf]
  split
  · rename_i hx
    obtain ⟨f, -, ⟨so, root, bytes, hsz, hap, -⟩, H⟩ := Classical.choose_spec hx
    obtain ⟨o', -, -, -, -, -, ho⟩ := H so root bytes hsz hap
    rw [ho]
    unfold endOf
    split
    · rfl
    · simp only [Outcome.keep]
      split
      · rename_i hin
        simp only [List.any_eq_true, decide_eq_true_eq] at hin
        obtain ⟨r, hr, hin⟩ := hin
        exact absurd ⟨r, hr, hin⟩ hy
      · rfl
  · rfl

/-- The stack of export `j` of a compiled module is within the stack its signature records, when
each import's stack is within the stack recorded for its signature. -/
theorem Part.sig_stack_leI {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    {imps : List Export} (hI : imps.length = P.base)
    (hstk : ∀ (g : Nat) (e : Export), imps[g]? = some e → ∃ sg' : Mod.Sig, P.out.imports[g]? = some sg' ∧ e.sig.stack ≤ sg'.stack)
    {j : Nat} {fn : Lin.Fn} {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) :
    (P.sig (imps.map (Export.imp P.k)) j fn).stack ≤ sg.stack := by
  have hdrop : (viewP P.out P.passes).funs.drop (imps.map (Export.imp P.k)).length = P.passes.p := by
    simp [viewP, view, hI]
  have hst : sg.stack = (Mod.stacksOf P.frameModel P.out.imports P.passes.p).getD (P.base + j) 0 := by
    rw [M.exports.choose_spec] at hsg; exact Mod.expsOf_stack hsg
  rw [hst]
  show (needsOpen P.frameModel _ _).getD (P.base + j) 0 ≤ _
  unfold needsOpen Mod.stacksOf
  rw [hdrop]
  -- each import's declared stack, rounded to words, is within its recorded one, rounded
  refine needsFrom_mono _ _ (by simp [hI]) (fun i => ?_) _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases he : imps[i]? with
  | none =>
    have : P.out.imports[i]? = none := List.getElem?_eq_none (by
      have := List.getElem?_eq_none_iff.1 he; simp only [Part.base] at hI; omega)
    simp [this]
  | some e =>
    obtain ⟨sg', hsg', hle⟩ := hstk i e he
    simp only [hsg', Option.map_some, Option.getD_some, Export.imp]
    omega

/-- Each import named and shaped by a part's imported signatures has a stack within the one its
signature records. -/
theorem ImpsShaped.stack {P : Part} {imps : List Export}
    (hn : imps.map (·.name) = P.out.imports.map (·.name)) (hs : ImpsShaped P imps) :
    ∀ (g : Nat) (e : Export), imps[g]? = some e → ∃ sg' : Mod.Sig, P.out.imports[g]? = some sg' ∧ e.sig.stack ≤ sg'.stack := by
  intro g e he
  obtain ⟨sg, hsg, hname⟩ := (imps_named hn).2 g e he
  exact ⟨sg, hsg, (hs e (List.mem_of_getElem? he) sg (List.mem_of_getElem? hsg) hname.symm).stackLe⟩

/-- Each export of a compiled part that reads only the bytes lent to it has the shape of the
signature the part exports for it, with frames from the part's own first slot, when each import's
stack is within the stack recorded for its signature. The signature records the frame, returned
words, convention, live set, stack and potential that the compile computed, and the export's
contract takes its lent ranges from that convention and its stack and words read from the same
computation. A word it reads is live at its entry or lends a range, as `Part.sig` defines. -/
theorem Part.impShapeI_exp {P : Part} (C : P.CompiledI) {imps : List Export}
    (hI : imps.length = P.base)
    (hstk : ∀ (g : Nat) (e : Export), imps[g]? = some e → ∃ sg' : Mod.Sig, P.out.imports[g]? = some sg' ∧ e.sig.stack ≤ sg'.stack)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (hread : P.ExpReadI imps j fn) {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) :
    ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn) := by
  have MR := C.run
  have hconv : P.conv j = sg.conv := by rw [C.conv]; simp [hsg]
  have hsg' := hsg
  rw [MR.exports.choose_spec] at hsg'
  obtain ⟨-, -, fp, -, -, hp, -, hfr, -, hrets, hent, hlv⟩ := expsOf_get hsg'
  rw [hj] at hp; cases hp
  have hpot := expsOf_pot hsg'
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  have h6 := C.ar j fn hj hex
  exact
    { name := Part.name_eq hsg
      rets := hrets.symm
      data := fun args => by simp [Part.exp, Part.sig, Part.lent, hconv]
      shared := fun args => by simp [Part.exp, Part.sig, Part.shared, hconv]
      fits := ⟨h6, hr2⟩
      onLent := hread.onLent
      preOnLent := hread.preOnLent
      keeps := P.exp_keepsI imps j fn
      retsLen := Part.exp_retsLen hj
      overLe := fun _ _ _ _ => Nat.le_add_left _ _
      reads := fun i _ hr => by
        rw [hlv, ← hconv]
        simpa [Part.exp, Part.sig] using hr
      stackLe := Part.sig_stack_leI MR hI hstk hsg
      stack := by
        rw [hfr]
        have hst := (P.sig_stack hI hj).1
        simp only [Part.exp]
        rw [hst, Lin.fnNeed]
        exact Nat.le_trans (Nat.le_add_right _ (8 * fn.dataW)) (Nat.le_add_right _ _)
      fit := by
        rw [hfr, hrets]
        exact ⟨by have := Part.frame_lt C.sel hj; omega, hr2⟩
      entryLive := fun x hx => by
        rw [hlv] at hx
        obtain ⟨-, -, -, -, -, hargs⟩ := MR.emit_inv
        have hA := argsFn_of (by simpa [x64Tgt] using hargs) hj
        simp only [argsFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
        exact hA.1 x hx
      liveMapped := fun x hx => by
        rw [hlv] at hx
        rw [hent]
        have F := Mod.PassFacts.of MR.passes
        have hjl : j < P.passes.q.length := by
          rw [F.lengths.2.1, ← F.lengths.2.2.1]; exact (List.getElem?_eq_some_iff.1 hj).1
        exact Mod.entryMapped_spec F.entry hjl hx
      pot := fun v hv => by
        rw [hpot] at hv
        obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
        have hent1 := Millipede.X64.entryIs_length_le (Millipede.X64.abiW P.k (Compile.x64C P.o) fn)
          (Millipede.X64.saveBase P.k (Compile.x64C P.o) fn) (Sel.abiSaveList P.k (viewP P.out P.passes) fn)
        have hsv := Sel.abiSaveList_length_le P.k (viewP P.out P.passes) fn
        have hov := over_le_sigPot sg.rets v₀
        simp only [Part.exp, C.cg, Part.cgOf, hj, hv₀, Option.getD_some]
        rw [hfr]
        omega }

/-- Each export of a compiled part all of whose imported and exported signatures take only words, reads only the bytes lent to it, with machine imports named and shaped
by the imported signatures. Such an export is lent no byte, and `Part.expsRead` shows that it reads
none. -/
theorem Part.expReadI_words {P : Part} (C : P.CompiledI) {imps : List Export}
    (hn : imps.map (·.name) = P.out.imports.map (·.name)) (hs : ImpsShaped P imps)
    (hwI : ∀ sg ∈ P.out.imports, sg.conv.Words) (hwE : ∀ sg ∈ P.out.exports, sg.conv.Words)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true) :
    P.ExpReadI imps j fn := by
  -- every function's convention is an exported signature's or the default, which takes only words
  have hW : P.Words := fun i => by
    rw [C.conv]
    show (((P.out.exports[i]?).map Mod.Sig.conv).getD {}).Words
    cases h : P.out.exports[i]? with
    | none => exact ⟨fun _ hk => by simp at hk, by decide⟩
    | some sg => exact hwE sg (List.mem_of_getElem? h)
  have C' : P.Compiled := ⟨C.run, C.sel, C.live, C.ar, C.cg, C.conv, fun _ => hW⟩
  have hR := Part.expsRead C' imps j fn (hW j) (imps_named hn).1 (hs.impShape hn hwI) hj hex
  exact ⟨hR.onOwned.onLent (P.exp_sharesNone imps (hW j) fn),
    hR.preOnOwned.preOnLent (P.exp_sharesNone imps (hW j) fn)⟩

/-- Each export of a compiled part without the entry function reads only the bytes lent to it,
with machine imports named and shaped by the part's imported signatures. `Part.expReadI_words`
proves it when every signature takes only words; the claim is open for references. The word-only
proof (`Part.expsRead`) moves the export's open run between two memories that agree on no byte,
using that every import is blind (`ImpShape.blind`) and that the run reads only bytes it wrote or
the root block fills; with references the run also reads the lent blocks, so the move must keep the
lent bytes and the imports' lent bytes, which those memories share. This is proof-only. -/
def ExpReadLent.Statement : Prop :=
  ∀ (P : Part) (imps : List Export), P.CompiledI → P.s.top = none →
    imps.map (·.name) = P.out.imports.map (·.name) → ImpsShaped P imps →
    ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ExpReadI imps j fn

/-- Each export of a module that the body-free build compiled has, among the part's machine
exports, one of its interface's name with the shape of a signature of that name the part exports,
when the part's exports read only the bytes lent to them and the machine imports are named and
shaped by the imported signatures. This is the shape part of `ExportRealizes`. The build compiles
the export as function `j` of the part under the interface's name (`BuildIFacts.exports`), whose
signature the part exports at `j`, and `Part.impShapeI_exp` gives the shape. -/
theorem BuildIFacts.exportShape {o : Compile.Options} {m : ModSrcI} {sigMap : String → Option Mod.Sig}
    {output : Mod.Out} {P : Part} {L : BuildILayout m.ownSigs} (F : BuildIFacts o m sigMap output P L)
    (C : P.CompiledI) {imps : List Export} (hn : imps.map (·.name) = P.out.imports.map (·.name))
    (hs : ImpsShaped P imps)
    (hread : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ExpReadI imps j fn)
    {e : ExportI m.ownSigs} (he : e ∈ m.exports) :
    ∃ ex ∈ (moduleOf P imps).exps, ex.name = e.conv.decl.name ∧
      ∃ sg ∈ P.out.exports, sg.name = e.conv.decl.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg ex := by
  obtain ⟨j, fn, hj, hex, hname, -, -⟩ := F.exports e he
  -- the part exports a signature at `j`, as many as its functions
  have hlen : P.out.exports.length = P.passes.p.length := by
    have L := (PassFacts.of C.run.passes).lengths
    rw [C.run.exports.choose_spec]
    simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]
    omega
  have hjl := (List.getElem?_eq_some_iff.1 hj).1
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.exports[j]? = some sg :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hmem : P.exp imps j fn ∈ (moduleOf P imps).exps := by
    simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter]
    exact ⟨(fn, j), ⟨List.mem_zipIdx_iff_getElem?.2 (by simpa using hj), hex⟩, rfl⟩
  refine ⟨_, hmem, hname, sg, List.mem_of_getElem? hsg, (Part.name_eq hsg).symm.trans hname,
    Part.impShapeI_exp C (imps_named hn).1 (hs.stack hn) hj hex (hread j fn hj hex) hsg⟩

end Millipede.Comp.X64
