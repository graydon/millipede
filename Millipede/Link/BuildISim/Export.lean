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

- `x64Entry_live`, `x64Entry_caller`: the entry map the standard convention gives holds every
  argument register, and only caller-saved ones.
- `Part.impShapeI_exp`: an exported function of a compiled part has the shape of its recorded
  signature, which its type gives, from `expsOf_get`, `expsOf_pot`, the compile's check `fitsSig`
  (`fitsSig_pot`), `Part.sig_stack_le`, `Part.exp_keeps`, `Part.exp_retsLen` and the reading facts
  of `Part.ExpReadI`.
- `PartBuilt.memberExport`: each export of a module without a root has such a function in its
  compiled part (`MemberExportAt`), from `PartBuilt.exported`, which `Mod.buildPart` checks, and
  `Part.impShapeI_exp`.
- `memberFn_holds`: `MemberFn.Statement`, from `PartBuilt.memberExport`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Every argument register of the first `q` argument words, up to C's six, is a location of the
entry map `x64Entry k q` that the standard convention gives a function of `q` argument words. -/
theorem x64Entry_live {k q i : Nat} (hq : i < q) (h6 : i < 6) :
    k + Compile.x64Args.getD i 0 ∈ (x64Entry k q).map (·.2) := by
  refine List.mem_map.2 ⟨(Flat.FR + i, k + Compile.x64Args.getD i 0), ?_, rfl⟩
  simp only [x64Entry, Compile.abiPins, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨(Flat.FR + i, Compile.x64Args.getD i Compile.x64Args.length), ⟨⟨i, by omega, rfl⟩, ?_⟩, ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Each register of the standard convention's entry map lies among x64's six caller-saved
locations. -/
theorem x64Entry_caller {k q x : Nat} (hx : x ∈ (x64Entry k q).map (·.2)) : k ≤ x ∧ x < k + 6 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨-, -, he⟩ := x64Entry_mem hp
  have h6 : ∀ i, Compile.x64Args.getD i 0 < 6 := fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [Compile.x64Args]
  rw [he]; have := h6 (p.1 - Flat.FR); omega

/-- Each own function `j` with code `fn` that a compiled part exports has the shape of the signature
`sg` the part records for it, with frames from slot `P.k`, when the part's machine imports `imps` can
stand for the signatures it was compiled against and the function reads only the bytes lent to it
(`Part.ExpReadI`). The signature is the one the function's type gives (`Tgt.sigOf`): every argument
register is live at its entry and pinned by its entry map, its frame is the registers', and its
potential is the allowance `entryAllow`, by which the compile's check `fitsSig` bounds the function's
own entry potential. The lent and shared ranges are the recorded convention's (`CompiledI.conv`). -/
theorem Part.impShapeI_exp {P : Part} (C : P.CompiledI) {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (hread : P.ExpReadI imps j fn) {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) :
    ImpShapeI P.k (Compile.x64C P.o) sg (P.exp imps j fn) := by
  have MR := C.run
  have hsg' := hsg
  rw [MR.exports.choose_spec] at hsg'
  -- the recorded signature is the type's, and the compile checked that the function fits it
  obtain ⟨fo, -, hsgd⟩ := expsOf_get hsg'
  have hpot := expsOf_pot hsg'
  have hfit := MR.fits j sg fn hsg hj
  -- an exported function is not the entry function
  have htop : (P.s.top.isSome && j + 1 == P.passes.p.length) = false := by
    simp only [Part.exported, Bool.and_eq_true, Bool.not_eq_true'] at hex; exact hex.1.2
  rw [htop] at hfit
  obtain ⟨v₀, hv₀, hle⟩ := fitsSig_pot hfit
  have hfit' := hfit
  simp only [fitsSig, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hfit'
  have hrets : fn.ret.length = sg.rets := hfit'.1.1.1.2
  have hws : P.s.words.getD j 0 = Flat.FR + sg.conv.argWords := hfit'.1.1.1.1
  have hfrle : Sel.frameW P.k (Compile.x64C P.o) sg.frame ≤ Sel.frameW P.k (Compile.x64C P.o) fn.frame := by
    have h := hfit'.1.2; simp only [decide_eq_true_eq] at h; exact h
  have hlv : sg.live = (x64Entry P.k sg.conv.argWords).map (·.2) := by rw [hsgd]; rfl
  have hent : sg.entry = x64Entry P.k sg.conv.argWords := by rw [hsgd]; rfl
  have hfr : sg.frame = P.k + Compile.x64C P.o := by rw [hsgd]; rfl
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  -- the function's convention is the one its signature records
  have hconv : P.conv j = sg.conv := by rw [C.conv]; simp [hsg]
  have hc6 : Compile.x64C P.o = 6 := rfl
  refine
    { name := Part.name_eq hsg
      rets := hrets
      data := fun args => by simp only [Part.exp, Part.sig, Part.lent, hconv]
      shared := fun args => by simp only [Part.exp, Part.sig, Part.shared, hconv]
      fits := ⟨C.ar j fn hj hex, hr2⟩
      onLent := hread.onLent
      preOnLent := hread.preOnLent
      keeps := P.exp_keeps imps j fn
      retsLen := Part.exp_retsLen hj
      overLe := fun _ _ _ _ => Nat.le_add_left _ _
      reads := fun i hi _ => by
        -- every argument word is live at the type's entry
        simp only [Part.exp, Part.sig, C.arity, hws] at hi
        rw [hlv]; exact x64Entry_live (by omega) (by omega)
      stackLe := (Part.sig_stack_le MR hI hshape hsg).1
      stack := by
        rw [hfr]
        have hst := (P.sig_stack hI hj).1
        simp only [Part.exp]
        rw [hst, Lin.fnNeed]
        have h0 : (Millipede.X64.frameModel.words P.k (Compile.x64C P.o)).frame (P.k + Compile.x64C P.o) ≤
            (Millipede.X64.frameModel.words P.k (Compile.x64C P.o)).frame fn.frame := by
          rw [← hfr]; exact Millipede.X64.frameModel.mono hfrle
        exact Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right _ (8 * fn.dataW)) (Nat.le_add_right _ _))
      fit := by
        rw [hfr, ← hrets, hc6]
        refine ⟨?_, hr2⟩
        have := Nat.min_le_right (P.o.regs.getD Millipede.X64.kDefault) Millipede.X64.maxK
        simp only [Part.k, Compile.x64K] at this ⊢
        simp [Millipede.X64.maxK] at this ⊢
        omega
      entryLive := fun x hx => by
        rw [hlv] at hx; rw [hc6]; exact x64Entry_caller hx
      liveMapped := fun x hx => by
        rw [hlv] at hx; rw [hent]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact ⟨p, hp, rfl⟩
      pot := fun v hv => by
        rw [hpot] at hv; cases hv
        have hent1 := Millipede.X64.entryIs_length_le (Millipede.X64.abiW P.k (Compile.x64C P.o) fn)
          (Millipede.X64.saveBase P.k (Compile.x64C P.o) fn) (Sel.abiSaveList P.k (viewP P.out P.passes) fn)
        have hsv := Sel.abiSaveList_length_le P.k (viewP P.out P.passes) fn
        have hov := over_le_sigPot sg.rets entryAllow
        have hA : entryAllow = 0 := rfl
        have hv₀' : P.passes.pot.get (P.base + j) 0 = some v₀ := hv₀
        simp only [Part.exp, C.cg, Part.cgOf, hj, hv₀', Option.getD_some]
        rw [hfr, ← hrets]
        rw [← hrets] at hov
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
signatures it was compiled against and its exported functions read only the bytes lent to them.
The build checked that the part records a signature of the export's name that returns at most two
words (`PartBuilt.exported`), and the compile checked that its function fits the signature
(`fitsSig`), so the function has a certified entry and is exported. -/
theorem PartBuilt.memberExport {o : Compile.Options} {m : ModSrcI}
    {output : Mod.Out} {P : Part} (B : PartBuilt o m output P) (hr : m.root = none)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    (hread : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ExpReadI imps j fn)
    {e : MemberI m.ownSigs} (he : e ∈ m.exports) :
    ∃ j fn sg, MemberExportAt P imps e.conv j fn sg := by
  obtain ⟨sg, hsg, hn, hc⟩ := B.exported e he
  rw [← B.out] at hsg
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hsg
  have hsg' := hj
  rw [B.compiled.run.exports.choose_spec] at hsg'
  obtain ⟨fo, hfo, -⟩ := expsOf_get hsg'
  obtain ⟨fn, hp⟩ : ∃ fn, P.passes.p[j]? = some fn := ⟨_, List.getElem?_eq_getElem (by
    rw [(PassFacts.of B.compiled.run.passes).lengths.2.2.1]; exact (List.getElem?_eq_some_iff.1 hfo).1)⟩
  -- the compile's check `fitsSig` gives the function a certified entry and the type's result words
  have hfit := B.compiled.run.fits j sg fn hj hp
  -- a part without the root holds no entry function
  have htop0 : P.s.top.isSome = false := by rw [B.top, hr]; rfl
  simp only [htop0, Bool.false_and] at hfit
  obtain ⟨v₀, hv₀, -⟩ := fitsSig_pot hfit
  have hv₀' : P.passes.pot.get (P.base + j) 0 = some v₀ := hv₀
  simp only [fitsSig, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at hfit
  -- the build checked that the export returns at most two words
  have hnm : m.exports.any (·.conv.decl.name == sg.name) = true :=
    List.any_eq_true.2 ⟨e, he, by simp [hn]⟩
  simp only [exportCallable, hnm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  have htop : P.s.top.isSome = false := by rw [B.top, hr]; rfl
  have hex : P.exported j fn = true := by
    simp only [Part.exported, htop, hv₀', Bool.false_and, Bool.not_false, Bool.and_true,
      Option.isSome_some, decide_eq_true_eq]
    omega
  refine ⟨j, fn, sg, hp, hex, hj, hn, ?_, Part.impShapeI_exp B.compiled hI hshape hp hex (hread j fn hp hex) hj⟩
  exact Part.exp_mem imps hp hex

variable (o : Compile.Options) in
/-- Piece P2a, `MemberFn.Statement`, holds: `PartBuilt.memberExport` under the imports' shapes
(`ImpsAt.shapes`) and the reading facts of `Part.expsRead`. -/
theorem memberFn_holds : MemberFn.Statement o := by
  intro m out P calleeSems imps _ _ hr B hI e he
  have hlen : imps.length = P.base := by simpa using congrArg List.length hI.names
  obtain ⟨j, fn, sg, X⟩ := B.memberExport hr hlen hI.shapes
    (fun j fn hj hex => Part.expsRead B.compiled imps j fn hlen hI.shapes hj hex) he
  exact ⟨j, fn, sg, X.code, X.exported, (Part.name_eq X.sig).trans X.name, List.mem_of_getElem? X.sig,
    X.name, X.shape⟩

end Millipede.Comp.X64
