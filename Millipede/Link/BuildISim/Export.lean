module

public import Millipede.Link.BuildISim.Sim

@[expose] public section

/-!
# The machine export of a member

A compiled part that holds no entry function has, for each export of its module, an exported
function of the export's name whose contract has the shape of the signature the part records for
it (`ImpShapeI`), so another module compiled against that signature can call it. This is the shape
half of `ExportRealizes`; the other half is that the function meets the export's interface.

## Theorem map

- `Part.impShapeI_exp`: an exported function of a compiled part has the shape of its recorded
  signature, from `expsOf_get`, `expsOf_pot`, `Part.sig_stack_le`, `Part.exp_keeps`,
  `Part.exp_retsLen` and the reading facts of `Part.ExpReadI`.
- `memberFn_of_lentLive`: `MemberFn.Statement` from `ExportLentLive.Statement` and
  `PartBuilt.memberExport`.
- `PartBuilt.memberExport`: each export of a module without a root has such a function in its
  compiled part (`MemberExportAt`), from `PartBuilt.exported`, which `Mod.buildPart` checks, and
  `Part.impShapeI_exp`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Each own function `j` with code `fn` that a compiled part exports has the shape of the signature
`sg` the part records for it, with frames from slot `P.k`, when the part's machine imports `imps` can
stand for the signatures it was compiled against and the function reads only the bytes lent to it
(`Part.ExpReadI`) and each argument word that a lent range depends on is live at the recorded
entry. The signature and the contract are read from the same compile, and the lent and shared ranges are the recorded convention's (`CompiledI.conv`). -/
theorem Part.impShapeI_exp {P : Part} (C : P.CompiledI) {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (hread : P.ExpReadI imps j fn) {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg)
    (hlent : ∀ i, sg.conv.lendsAt i = true → P.k + Compile.x64Args.getD i 0 ∈ sg.live) :
    ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn) := by
  have MR := C.run
  have hsg' := hsg
  rw [MR.exports.choose_spec] at hsg'
  obtain ⟨-, -, fp, -, -, hp, -, hfr, -, hrets, hent, hlv⟩ := expsOf_get hsg'
  rw [hj] at hp; cases hp
  have hpot := expsOf_pot hsg'
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  -- the function's convention is the one its signature records
  have hconv : P.conv j = sg.conv := by rw [C.conv]; simp [hsg]
  refine
    { name := Part.name_eq hsg
      rets := hrets.symm
      data := fun args => by simp only [Part.exp, Part.sig, Part.lent, hconv]
      shared := fun args => by simp only [Part.exp, Part.sig, Part.shared, hconv]
      fits := ⟨C.ar j fn hj hex, hr2⟩
      onLent := hread.onLent
      preOnLent := hread.preOnLent
      keeps := P.exp_keeps imps j fn
      retsLen := Part.exp_retsLen hj
      overLe := fun _ _ _ _ => Nat.le_add_left _ _
      reads := fun i _ hr => by
        simp only [Part.exp, Part.sig, Bool.or_eq_true, decide_eq_true_eq, hconv] at hr
        rcases hr with hr | hr
        · rw [hlv]; exact hr
        · exact hlent i hr
      stackLe := (Part.sig_stack_le MR hI hshape hsg).1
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

/-- The machine export of interface `x` in compiled part `P` with machine imports `imps`: own
function `j` with code `fn`, which the part exports with recorded signature `sg` of the interface's
name, whose export is among the part's and has the shape of `sg` (proof-only evidence). -/
structure MemberExportAt (P : Part) (imps : List Export) (x : IfaceConv) (j : Nat) (fn : Lin.Fn)
    (sg : Mod.Sig) : Prop where
  /-- function `j` of the part has code `fn` -/
  code : P.passes.p[j]? = some fn
  /-- the part exports function `j` -/
  exported : P.exported j fn = true
  /-- the part records signature `sg` for function `j` -/
  sig : P.out.exports[j]? = some sg
  /-- the signature carries the interface's name -/
  name : sg.name = x.decl.name
  /-- the function's export is one of the part's machine exports -/
  mem : P.exp imps j fn ∈ (moduleOf P imps).exps
  /-- the export has the shape of its recorded signature -/
  shape : ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn)

/-- Each export `e` of a module without a root has a machine export of its interface in the
module's compiled part (`MemberExportAt`), when the part's machine imports can stand for the
signatures it was compiled against, its exported functions read only the bytes lent to them and
each argument word a lent range depends on is live at the entry the part records.
The build checked that the part records a callable signature of the export's name
(`PartBuilt.exported`), whose function is exported because it returns at most two words, has a
certified entry and is not the entry function. -/
theorem PartBuilt.memberExport {o : Compile.Options} {m : ModSrcI} {sigMap : String → Option Mod.Sig}
    {output : Mod.Out} {P : Part} (B : PartBuilt o m sigMap output P) (hr : m.root = none)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    (hread : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ExpReadI imps j fn)
    (hlent : ∀ (j : Nat) (sg : Mod.Sig), P.out.exports[j]? = some sg → ∀ i, sg.conv.lendsAt i = true →
      P.k + Compile.x64Args.getD i 0 ∈ sg.live)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) :
    ∃ j fn sg, MemberExportAt P imps e.conv j fn sg := by
  obtain ⟨sg, hsg, hn, hc⟩ := B.exported e he
  rw [← B.out] at hsg
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hsg
  have hsg' := hj
  rw [B.compiled.run.exports.choose_spec] at hsg'
  obtain ⟨-, -, fn, -, -, hp, -, -, -, hrets, -, -⟩ := expsOf_get hsg'
  -- the signature is callable, so its function returns at most two words and has a certified entry
  have hnm : m.exports.any (·.conv.decl.name == sg.name) = true :=
    List.any_eq_true.2 ⟨e, he, by simp [hn]⟩
  simp only [exportCallable, hnm, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Option.isSome_iff_exists, decide_eq_true_eq] at hc
  obtain ⟨⟨v, hv⟩, hr2⟩ := hc
  rw [expsOf_pot hsg', Option.map_eq_some_iff] at hv
  obtain ⟨v₀, hv₀, -⟩ := hv
  have htop : P.s.top.isSome = false := by rw [B.top, hr]; rfl
  have hex : P.exported j fn = true := by
    simp only [Part.exported, htop, hv₀, Bool.false_and, Bool.not_false, Bool.and_true,
      Option.isSome_some, decide_eq_true_eq]
    omega
  refine ⟨j, fn, sg, hp, hex, hj, hn, ?_, Part.impShapeI_exp B.compiled hI hshape hp hex (hread j fn hp hex) hj (hlent j sg hj)⟩
  exact Part.exp_mem imps hp hex

/-- Each argument word that a lent range of an export of a compiled part depends on is live at the
entry the part records for the export, so an importer moves it into its register. It is open: the
compile records the body's entry live set, which need not hold a reference parameter the body never
reads. -/
def ExportLentLive.Statement (o : Compile.Options) : Prop :=
  ∀ (m : ModSrcI) (sigs : String → Option Mod.Sig) (out : Mod.Out) (P : Part),
    PartBuilt o m sigs out P → ∀ (j : Nat) (sg : Mod.Sig), P.out.exports[j]? = some sg →
      ∀ i, sg.conv.lendsAt i = true → P.k + Compile.x64Args.getD i 0 ∈ sg.live

/-- Piece P2a, `MemberFn.Statement`, holds when the lending words of every export are live at its
recorded entry: `PartBuilt.memberExport` under the imports' shapes (`ImpsAt.shapes`) and the reading
facts of `Part.expsRead`. -/
theorem memberFn_of_lentLive {o : Compile.Options} (hlive : ExportLentLive.Statement o) :
    MemberFn.Statement o := by
  intro m sigs out P calleeSems imps _ _ hr B hI e he
  have hlen : imps.length = P.base := by simpa using congrArg List.length hI.names
  obtain ⟨j, fn, sg, X⟩ := B.memberExport hr hlen hI.shapes
    (fun j fn hj hex => Part.expsRead B.compiled imps j fn hlen hI.shapes hj hex)
    (hlive m sigs out P B) he
  exact ⟨j, fn, sg, X.code, X.exported, (Part.name_eq X.sig).trans X.name, List.mem_of_getElem? X.sig,
    X.name, X.shape⟩

end Millipede.Comp.X64
