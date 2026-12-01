module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin
public import Millipede.Link.SrcOpenProg

@[expose] public section

/-!
# An export's open call from an open Flat run of its body

The open call of an export in a module's view before the passes ends and meets its imports'
preconditions when an open Flat run of the export's body does. The open Flat run (`onextN`) runs a
call of an import in one step by the import's meaning, as the open Lin semantics does. The body is
compiled into `openProg`, the whole program's linearized table, which the view renumbers into
(`openLower_prog`, SrcOpenProg.lean), and the lift `Lin.call_oreturns` and `Lin.call_callsMeet`
carries the Flat run to the Lin call in `openProg` of the function that holds the body.
`OpenLower.Statement` is the open claim that this Flat run exists, with the imports matched by
name, for every entry that meets the safety precondition `SafePre`, and `exportRun_of` derives
`ExportRun.Statement` (SrcDom.lean) from it.

Theorem map:
- `Part.passesFn`: an export of a compiled module has a function after the passes, from
  `Mod.expsOf_get`.
- `Part.exported_of`: an export that passes its stub's check `Mod.cCallable` is exported, from the
  name, potential and result count that `expsOf_name_pot` and `Mod.expsOf_get` read off its
  signature.
- `exportRun_of`: `OpenLower.Statement` gives `ExportRun.Statement`, by `Lin.call_oreturns` for the
  end of the call in `openProg` and `Lin.call_callsMeet` for its calls of imports, carried to the view by
  `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The open Flat run from `s₀` reaches, after `n` steps, the end of a call whose pending return
writes the operands `ops` into frame `saved` at slot `d`, with the data region of `mem` bytes at
`D`. This is proof-only evidence. -/
structure OpenEndsAt (costModel : CostModel) (D : UInt64) (mem : Nat) (imps : Flat.Callee → Option Imp)
    (oracle : Oracle) (s₀ : Flat.State) (ops : List Operand) (d : Nat) (saved : Frame) (n : Nat) :
    Prop where
  /-- every state before the end makes its memory access, if any, inside the data region -/
  inData : ∀ m, m < n → Lin.MemIn D mem (onextN costModel D imps oracle m s₀)
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : (onextN costModel D imps oracle n s₀).world.halted = true ∨
    ((onextN costModel D imps oracle n s₀).cur = .skip ∧
      (onextN costModel D imps oracle n s₀).kont = [.ret ops d saved])
  /-- every call of an import before the end, in a running world, meets the import's precondition -/
  callsMeet : ∀ i (im : Imp) (args : List Operand) (d' : Nat), i < n →
    (onextN costModel D imps oracle i s₀).world.halted = false →
    impCall imps (onextN costModel D imps oracle i s₀) = some (im, args, d') →
    im.pre oracle D (args.map (Operand.eval (onextN costModel D imps oracle i s₀).frame))
      (onextN costModel D imps oracle i s₀).mem (onextN costModel D imps oracle i s₀).world

/-- Every export of a compiled module has a function after the passes at its own number, read from
the signature that the compile records for it (`Mod.expsOf_get`). -/
theorem Part.passesFn {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) : ∃ fn : Lin.Fn, P.passes.p[j]? = some fn := by
  rw [hC.run.exports] at hexp
  obtain ⟨-, -, fp, -, -, hfp, -⟩ := Mod.expsOf_get hexp
  exact ⟨fp, hfp⟩

/-- The signature that a module compile records for its own function `j` carries the function's
name and the potential that the certificate gives its entry. -/
theorem expsOf_name_pot {base : Nat} {own : List Lin.Fn} {mems : List Nat} {ps : Mod.Passes}
    {N : Sel.Cert} {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own mems ps N)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg.name = fo.name ∧ sg.pot = (N (base + j) 0).map (Mod.sigPot sg.rets) := by
  simp only [Mod.expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  exact ⟨_, rfl, rfl, by rw [Nat.add_comm]⟩

/-- An export of a compiled module that C may call through an entry stub is exported: the stub's
check `Mod.cCallable` asks that its signature names another function than the entry function, has
a potential and records at most two result words, and the compile records the function's own name,
its certificate's potential and its result count in that signature. The entry function, which
comes last in the module that holds it, is named `entrySym`. -/
theorem Part.exported_of {P : Part} (hC : P.Compiled) {j q : Nat} {wordsOnly : Bool} {sg : Mod.Sig}
    {fn : Lin.Fn} (hexp : P.out.exports[j]? = some sg) (hstub : Mod.cCallable P.k q wordsOnly sg = true)
    (hfn : P.passes.p[j]? = some fn) : P.exported j fn = true := by
  have hsg := hexp
  rw [hC.run.exports] at hsg
  obtain ⟨-, -, fp, -, -, hfp, -, -, hrets, -, -⟩ := Mod.expsOf_get hsg
  obtain ⟨fo, hfo, hname, hpot⟩ := expsOf_name_pot hsg
  rw [hfn] at hfp; cases hfp
  simp only [Mod.cCallable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstub
  obtain ⟨⟨⟨⟨⟨⟨hne, hcert⟩, -⟩, hle⟩, -⟩, -⟩, -⟩ := hstub
  have L := hC.facts.lengths
  simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · -- the last function of a module that holds the entry is the entry function
    by_cases htop : P.s.top.isSome = true
    · refine Or.inr fun hj => hne ?_
      obtain ⟨⟨mn, fr, form⟩, ht⟩ := Option.isSome_iff_exists.1 htop
      have hl : P.s.lin.length = P.s.fns.length + 1 := by simp [Mod.Src.lin, ht]
      have hj' : j = P.s.fns.length := by omega
      subst hj'
      rw [hname]
      simp [Mod.Src.lin, ht] at hfo
      first | (rw [← hfo]; rfl) | (subst hfo; rfl) | simp_all [Mod.Src.lin]
    · exact Or.inl (by simpa using htop)
  · rw [hpot] at hcert
    simpa [Sel.Cert] using hcert

/-- The open lowering of an export: under the hypotheses of `ExportRun.Statement`, with `l` the
lowered program that the driver splits, the calls of imports in `openProg` call the imports of a
callee map `imps` (`Lin.ImpsMatch`), where the imports of `openProg` are the view's at their new
numbers, and the open Flat run of the export's body `exportBody` from the frame `abiFrame` of the C
argument words and the region base ends inside the data region with every call of an import
meeting the import's precondition (`OpenEndsAt`).
`openLower_prog` proves the rest of what the lift needs: the view renumbers into `openProg`, which
holds the body compiled at the export's new number and a self-jump. The run is `lowerM_sound`
(through `ExportEntry.msim`) in the open run setting `openRun` of the hooks of `imps`, whose reach
is an open Flat run up to the clock (`ReachL.onextN`), given `Exp.HookOk`. `ImpSrc.hookSound`
(SrcOpen.lean) gives the call case of each hooked callee whose import is `im.before E` of an import
`im` with an `ImpSrc` contract, which reads its words at the pinned locations of its entry map `E`,
and the importer's side of that call (B4) is proved there too (`mhyp_importArgs`). Two things
remain. `Lin.ImpsMatch` asks that every compiled call in `openProg` of a hoisted callee calls an
import exactly when the callee map says so, and that each such callee is the body of an import's
source, which asks to follow hoisted callees through the compile. The run also needs the export's
own entry facts (`ExportEntry`: its static facts, its room in the span and the stub's placement)
and the end of the `MSim` run carried to `OpenEndsAt`. -/
def OpenLower.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp) (l : Compile.Lowered),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) →
    Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M I → ImpsReadSig P.out.imports I → I.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SafePre src D M oracle ws h w →
      ∃ (imps : Flat.Callee → Option Imp) (d : Nat) (saved : Frame),
        Lin.ImpsMatch (openProg extras l M) imps
          (openImps (openRenOf modOf top o extras l P.s) P.s.imports.length
            (Imp.ofList (impsBefore P.passes.maps I))) ∧
        ∃ n, OpenEndsAt Millipede.X64.costModel D M imps oracle
          (Lin.callState (exportBody src.fn) (calleeRetOps src.fn.body) d saved
            (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
          (calleeRetOps src.fn.body) d saved n

/-- The open lowering of an export gives its open call before the passes. The open Flat run of its
body that `OpenLower.Statement` provides lifts to the open Lin call in `openProg` of the function
that holds the body (`openLower_prog`), which ends (`Lin.call_oreturns`) and whose calls of imports
meet their preconditions (`Lin.call_callsMeet`), and the renumbering carries both back to the view
(`OpenRenum.oreturns`, `OpenRenum.callsMeet`). The export is exported because its stub's check
holds (`Part.exported_of`). -/
theorem exportRun_of (hlow : OpenLower.Statement) : ExportRun.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hexp hsrc hstub hD
    hI hread hlen hwords oracle ws base h w hpre
  -- the export's function after the passes, which the recorded signature names
  obtain ⟨fn, hfn⟩ := Part.passesFn hC hexp
  -- the program the body runs in, and the run there
  obtain ⟨l, hl, -⟩ := driverSplit_open hsplit
  have F := openLower_prog (M := M) (I := I) hsplit hP hC hx hcoh hexp hsrc hl hlen
  obtain ⟨lfn, E, hret⟩ := F.entry
  obtain ⟨jf, jpc, hJ⟩ := F.selfJump
  obtain ⟨imps, d, saved, hM, n, hrun⟩ :=
    hlow o modOf top extras p parts P src j sg D M I l hsplit hl hP hC hx hcoh hslot hexp hsrc
      hstub hD hI hread hlen hwords oracle ws base h w hpre
  rw [← hret] at hrun
  -- the call in `openProg`, carried back to the view
  have hk0 : Lin.Kept (Mod.openKeep P.s.imports.length P.s.lin)
      (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w) :=
    ⟨F.kept, by simp [linEntry]⟩
  exact ⟨fn, hfn, Part.exported_of hC hexp hstub hfn, _, _,
    F.renum.oreturns F.kept (Lin.call_oreturns (P := openProg extras l M) hM E hJ d saved _ h w n
      hrun.inData hrun.ends),
    F.renum.callsMeet hk0 (Lin.call_callsMeet (P := openProg extras l M) hM E hJ d saved _ h w n
      hrun.inData hrun.ends hrun.callsMeet)⟩

end Millipede.Comp.X64
