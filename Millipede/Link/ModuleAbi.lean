module

public import Millipede.Link.ModuleFacts

@[expose] public section

/-!
# The entry of an export and the imports of a compiled module

An outside caller calls an export of a compiled module by the System V call at the export's symbol.
The proofs run the selected program of the module's view, in which each symbol has the name the
selector gave it, under the symbol assignment `Part.symAt`: each symbol of the view is assigned
what its name among the module's objects is assigned, and the data region's symbol is assigned
the region base that the caller passes. Under that assignment the caller's entry state is an entry
of the open run that `ocall_ext` simulates, and each import that can stand for a signature the
module was compiled against can stand for the stub of that signature in the view.

The end of that run is the contract's return, so each export meets its contract, as
`Part.abiFor_of` proves, when the module's code has the properties that `Part.OpenFacts` and
`Part.PassesBaseM` state. The view counts each import's stub by its frame where the contract counts
the import by its declared stack, and the first is within the second when each declared stack
covers its stub's frame.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The symbol assignment of a compiled module's view whose data region is at `b`, under the
assignment `σ` of the module's objects. -/
def Part.symAt (P : Part) (σ : String → Option UInt64) (b : UInt64) (s : String) : Option UInt64 :=
  if s = Sel.memSym then some b else σ (fwdOf P.s P.out s)

theorem Part.symAt_fnSym (P : Part) (σ : String → Option UInt64) (b : UInt64) (g : Nat) :
    P.symAt σ b (Sel.fnSym g) = σ (fwdOf P.s P.out (Sel.fnSym g)) := by
  simp [Part.symAt, fnSym_ne_memSym]

/-- The stack region of an export's entry: the words of its stack bytes below the caller's `rsp`,
and the return address. -/
abbrev Part.loOf (sg : Sig) (sp : UInt64) : Nat := sp.toNat - 8 * (sg.stack / 8)

/-- A caller's entry of export `j` of a compiled module whose code is loaded is an entry of the
view's selected program, with the data region at the region base the caller passes and the stack
region of the export's stack bytes, when no own function has a `base` instruction and each import
has an address. -/
theorem Part.extEntry {P : Part} (hs : P.Selected) (hnb : P.NoBase) {I : List Imp} {j : Nat}
    {fn : Lin.Fn} {σ : String → Option UInt64} {a : UInt64} {args : List UInt64}
    {s : MState Millipede.X64.Regs} (hl : P.asm.Loaded σ s.mem) (hwx : s.mem.WxorX)
    (himp : ∀ g, g < P.base → ∃ a, σ (fwdOf P.s P.out (Sel.fnSym g)) = some a)
    (ha : σ (P.name j) = some a) (hp : Pre (P.sig I j fn) a args s) (mb : Sel.Flags) :
    Millipede.X64.ExtEntry P.k (Compile.x64C P.o) mb (P.viewM (P.memAt j)) (P.selProg (P.memAt j))
      (P.symAt σ ((P.sig I j fn).baseOf s.regs args)) (Part.loOf (P.sig I j fn) (s.regs.gpr .rsp))
      ((P.sig I j fn).stack / 8 + 1) (P.base + j) s := by
  refine extEntry_of_pre (D := (P.sig I j fn).baseOf s.regs args) (by simp [Part.symAt])
    ⟨P.selProg_loaded hs hnb hl himp _ _, hwx⟩ (by rw [Part.symAt_fnSym]; exact ha) hp
    (fun i hi => Or.inl ?_) ?_
  · show ((P.sig I j fn).baseOf s.regs args + UInt64.ofNat i - (P.sig I j fn).baseOf s.regs args).toNat <
      P.memAt j
    rw [show (P.sig I j fn).baseOf s.regs args + UInt64.ofNat i - (P.sig I j fn).baseOf s.regs args =
      UInt64.ofNat i by grind, UInt64.toNat_ofNat']
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
  · exact hp.low ((P.sig I j fn).baseOf s.regs args, P.memAt j) (List.mem_singleton_self _)

/-- The symbol of import `g` among a compiled module's objects is the name of an export that can
stand for its signature. -/
theorem Part.fwd_imp {P : Part} {g : Nat} {e : Export} (hg : g < P.base)
    (hsh : ImpShape P.k (Compile.x64C P.o) P.out g e) : fwdOf P.s P.out (Sel.fnSym g) = e.name := by
  obtain ⟨sg, hsg, hname, -⟩ := hsh.sig
  show fwdName _ _ _ (Sel.fnSym g) = _
  have hg' : g < P.out.imports.length := hg
  rw [fwdName_fnSym (by simp; omega), List.getElem_toArray,
    List.getElem_append_left (by simpa using hg'), List.getElem_map,
    (List.getElem?_eq_some_iff.1 hsg).2, ← hname]

/-- An import that can stand for the signature of import `g` of a compiled module, and that meets
its contract at its symbol, can stand for the stub of `g` in the module's view, under the view's
symbol assignment with any data region. -/
theorem Part.impOk {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) {σ : String → Option UInt64}
    {Ctx : Memory → Prop} {b : UInt64} {lo mm g : Nat} {e : Export} (hne : P.ps.p ≠ []) (hg : g < P.base)
    (hsh : ImpShape P.k (Compile.x64C P.o) P.out g e) (hh : Holds σ Ctx e) :
    ImpOk (P.viewM mm) (.fixed P.ps.lv) (P.symAt σ b) Ctx lo P.k g e := by
  have F := PassFacts.of M.passes
  obtain ⟨sg, hsg, hname, hrets⟩ := hsh.sig
  have hst : (P.viewM mm).funs[g]? = some (stubOf sg.frame sg) := by
    simp only [viewP, view]
    rw [List.getElem?_append_left (by simpa using hg), List.getElem?_map, List.getElem?_range hg]
    simp [stubAt, hsg]
  refine ⟨?_, hsh.fits, hsh.pos, hsh.base, ⟨_, hst, by simp [stubOf, hrets]⟩, fun i hi hr => ?_,
    hsh.noData, hsh.low, hsh.onOwned, hsh.keeps⟩
  · obtain ⟨a, ha, hspec⟩ := hh
    exact ⟨a, by rw [Part.symAt_fnSym, Part.fwd_imp hg hsh]; exact ha, hspec⟩
  · have hlv : (RegAlloc.LiveFn.fixed P.ps.lv).live (P.viewM mm) = some P.ps.lv := by
      simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne mm, ite_true]
    rw [hlv]
    have := hsh.reads sg hsg i hi hr
    rw [← F.live_import hg (by simpa using hsg)] at this
    simpa [RegAlloc.Live.liveIn] using this

/-! ## Stack needs with stubs and with declared stacks -/

/-- The deepest callee is no deeper with needs that are pointwise no larger. -/
theorem callMax_mono {acc acc' : List Nat} (h : ∀ i, acc.getD i 0 ≤ acc'.getD i 0) :
    ∀ code : List Lin.Instr, Lin.callMax acc code ≤ Lin.callMax acc' code
  | [] => Nat.le_refl _
  | i :: is => by
    have ih := callMax_mono h is
    cases i <;> simp only [Lin.callMax] <;> grind

/-- The needs of functions after needs that are pointwise no larger are pointwise no larger. -/
theorem needsFrom_mono (φ : FrameModel) :
    ∀ (fs : List Lin.Fn) {acc acc' : List Nat}, acc.length = acc'.length →
      (∀ i, acc.getD i 0 ≤ acc'.getD i 0) →
      ∀ i, (Lin.needsFrom φ acc fs).getD i 0 ≤ (Lin.needsFrom φ acc' fs).getD i 0
  | [], _, _, _, h => h
  | f :: fs, acc, acc', hl, h => by
    refine needsFrom_mono φ fs (by simp [hl]) fun i => ?_
    have hc := callMax_mono h f.code
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_singleton] at h ⊢
    rw [hl]
    split
    · exact h i
    · split <;> simp [Lin.fnNeed] <;> omega

/-- The needs of functions without code are their frames. -/
theorem needsFrom_stubs (φ : FrameModel) :
    ∀ (fs : List Lin.Fn) (acc : List Nat), (∀ f ∈ fs, f.code = []) →
      Lin.needsFrom φ acc fs = acc ++ fs.map (φ.frame ·.frame)
  | [], _, _ => by simp [Lin.needsFrom]
  | f :: fs, acc, h => by
    rw [Lin.needsFrom, needsFrom_stubs φ fs _ (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp [Lin.fnNeed, h f List.mem_cons_self, Lin.callMax]

/-- The stack each own function of a compiled module's view needs, with each import's stub counted
by its frame, is within its open bound, when the declared stack of each import covers the frame of
its stub. -/
theorem Part.needs_le_open (P : Part) {I : List Imp} (hI : I.length = P.base)
    (hst : ∀ (g : Nat) (sg : Mod.Sig) (im : Imp), P.out.imports[g]? = some sg → I[g]? = some im →
      P.φ.frame sg.frame ≤ im.stack)
    (i : Nat) : (Lin.needs P.φ (viewP P.out P.ps).funs).getD i 0 ≤
      (needsOpen P.φ I (viewP P.out P.ps)).getD i 0 := by
  have hdrop : (viewP P.out P.ps).funs.drop I.length = P.ps.p := by
    simp [viewP, view, hI]
  unfold needsOpen Lin.needs
  rw [hdrop]
  simp only [viewP, view]
  rw [needsFrom_append, needsFrom_stubs P.φ (List.map _ (List.range _)) [] (by
    simp only [List.mem_map]
    rintro f ⟨g, -, rfl⟩
    unfold stubAt; split <;> rfl)]
  refine needsFrom_mono _ _ (by simp [hI]) (fun g => ?_) i
  simp only [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hg : g < P.base
  · obtain ⟨im, him⟩ : ∃ im, I[g]? = some im := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hg' : g < P.out.imports.length := hg
    have := hst g _ im (List.getElem?_eq_getElem hg') him
    simpa [hg, him, stubAt, stubOf] using this
  · have : ¬ g < I.length := by omega
    simp [hg, List.getElem?_eq_none (Nat.le_of_not_lt this)]

/-! ## The contract of each export -/

/-- What the composition needs of a compiled module beyond what its compile checks (proof-only
evidence). Every callee that makes a call returns, and so does each export, which
`OpenAbi.Statement` asks of a module without the entry function, and none of the module's own
functions has a `base` instruction. -/
structure Part.OpenFacts (P : Part) : Prop where
  callees : ∀ mm, Millipede.X64.CalleesReturn (P.viewM mm)
  returns : ∀ j fn mm, P.ps.p[j]? = some fn → P.exported j fn = true →
    Millipede.X64.returns (Sel.calleeFn (P.viewM mm) (P.base + j)) = true
  noBase : P.NoBase

/-- Every call of an import in an open run of an export of compiled module `P`, entered with the
export's region base `b` in the location of its last argument word, with any meanings `I` of the
imports, gives the import a region base whose memory need lies within the export's memory need from
`b` (a proof-only property of the module's code). The callee's memory need is at most the
export's, and every location that holds the callee's base slot at its entry is passed a word in
that range. This holds of compiled code, because the compiler passes its base raised by the memory
it keeps and the export's memory need covers the callee's. -/
def Part.PassesBaseM (P : Part) : Prop :=
  ∀ (I : List Imp) j fn, P.ps.p[j]? = some fn → ∀ ω (b : UInt64) fr h w n x,
    fr (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b → b.toNat + P.memAt j < 2 ^ 64 →
    (osem Millipede.X64.κ b (P.viewM (P.memAt j)) I).run ω (linEntry (P.base + j) fr h w) n = some x →
    ∀ fn' g' args d sg, (P.viewM (P.memAt j)).funs[x.fn]? = some fn' →
      fn'.code[x.pc]? = some (.call g' args d) → P.out.imports[g']? = some sg →
      sg.memNeed ≤ P.memAt j ∧ ∀ L, (Flat.BP, L) ∈ sg.entry →
        b.toNat ≤ ((args.map (Flat.Operand.eval x.frame)).getD L 0).toNat ∧
          ((args.map (Flat.Operand.eval x.frame)).getD L 0).toNat + sg.memNeed ≤ b.toNat + P.memAt j

/-- Every call of an import in an open run of an export of compiled module `P` with the imports
`imps`, entered with the export's region base `b` in its base location, gives the import a region
base whose memory need lies within the export's memory need from `b`. -/
def Part.PassesBase (P : Part) (imps : List Export) : Prop :=
  ∀ j fn, P.ps.p[j]? = some fn → ∀ ω (b : UInt64) fr h w n x,
    fr (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b → b.toNat + P.memAt j < 2 ^ 64 →
    (osem Millipede.X64.κ b (P.viewM (P.memAt j)) (imps.map (Export.imp P.k))).run ω
      (linEntry (P.base + j) fr h w) n = some x →
    ∀ fn' g' args d e, (P.viewM (P.memAt j)).funs[x.fn]? = some fn' →
      fn'.code[x.pc]? = some (.call g' args d) → imps[g']? = some e →
      e.InRegion b (P.memAt j)
        (e.sig.baseOfArgs b (argWords P.k e.sig b (args.map (Flat.Operand.eval x.frame))))

/-- A compiled module whose code passes region bases as `PassesBaseM` states passes them as its
imports' contracts ask, for imports that can stand for its signatures: an import that reads its
base reads it from the location where the signature's entry map holds the base slot, and one that
does not is given the caller's base, within whose memory need its own lies. -/
theorem Part.passesBase_of {P : Part} (G : P.PassesBaseM) {imps : List Export}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    P.PassesBase imps := by
  intro j fn hj ω b fr h w n x hfr hb hrun fn' g' args d e hf hc he
  have hsh := hshape g' e he
  obtain ⟨sg, hsg, -, -⟩ := hsh.sig
  obtain ⟨hmem, hloc⟩ := G _ j fn hj ω b fr h w n x hfr hb hrun fn' g' args d sg hf hc hsg
  have hm := hsh.memNeed sg hsg
  have hlt : e.sig.args - 1 < (argWords P.k e.sig b (args.map (Flat.Operand.eval x.frame))).length := by
    rw [argWords_length]; have := hsh.pos; omega
  simp only [Sig.baseOfArgs, hsh.base, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, argWords_getElem hlt]
  split
  · rename_i hr
    have := hloc _ (hsh.baseAt sg hsg hr)
    rw [List.getD_eq_getElem?_getD] at this
    unfold Export.InRegion; rw [hm]; exact this
  · unfold Export.InRegion; rw [hm]; omega

/-- The constant of export `j`'s bound under the certificate `Ct`: its entry sequence, its save
stores, the certified potential at its entry and the eight moves of its returned words at most. -/
noncomputable def Part.cgOf (P : Part) (Ct : Sel.Cert) (j : Nat) : Nat :=
  match P.ps.p[j]? with
  | some fn => (Millipede.X64.entrySub P.k (Compile.x64C P.o) P.o.selX64 fn).length +
      (Sel.abiSaveList P.k (P.viewM (P.memAt j)) fn).length + ((Ct (P.base + j) 0).getD 0).toNat + 8
  | none => 0

/-- An address at or above the stack region of `S / 8` words below `sp`, and outside the `S` stack
bytes below `sp`, is at or above `sp`. -/
theorem out_scratch {sp a : UInt64} {S : Nat} (hS : S ≤ sp.toNat)
    (hns : ¬ Memory.InRange (sp - UInt64.ofNat S) S a) (hlo : sp.toNat - 8 * (S / 8) ≤ a.toNat) :
    sp.toNat ≤ a.toNat := by
  refine Nat.le_of_not_lt fun hlt => hns ?_
  have hsp := sp.toNat_lt
  have h8 : 8 * (S / 8) ≤ S := Nat.mul_div_le _ _
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (a := S) (by omega)]
  omega

open Millipede.X64 in
/-- Each export of a compiled module meets the contract with its open Lin meaning under imports
that can stand for its signatures, when its bound's constant is `cgOf` of the module's potentials,
the module has the properties of compiled code that `OpenFacts` and `PassesBaseM` state, and every
location live at an export's entry is the pinned location of one of its argument words. The
caller's entry is an entry of the view's selection with the data region at the export's region
base, the imports meet the contracts of their stubs, and the run that `ocall_ext_foot` gives ends
at the contract's return. -/
theorem Part.abiFor_of {P : Part} (ha : P.o.abi = true)
    (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (hs : P.Selected) (F : P.OpenFacts)
    (hcg : P.cg = P.cgOf P.ps.pot.get)
    (hlive : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) (G : P.PassesBaseM) :
    P.AbiFor imps := by
  intro j fn hj hex h0 h6 σ Ctx hst hre hl himps a ha'
  intro ω args s o clk hc hp hR
  have G := Part.passesBase_of G hshape
  have hsgOf : ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg →
      ∃ e, imps[g]? = some e ∧ ImpShape P.k (Compile.x64C P.o) P.out g e := fun g sg hsg => by
    have hg : g < imps.length := by rw [hI]; exact (List.getElem?_eq_some_iff.1 hsg).1
    exact ⟨_, List.getElem?_eq_getElem hg, hshape _ _ (List.getElem?_eq_getElem hg)⟩
  obtain ⟨f, o', hargs, ⟨d, s₁, hrun, hclk, hmem, hwo, hend⟩, rfl⟩ := hR
  have hne : P.ps.p ≠ [] := by rintro h; simp [h] at hj
  have hg : (P.viewM (P.memAt j)).funs[P.base + j]? = some fn := by
    show (viewP P.out P.ps).funs[_]? = _
    rw [viewP_own]; exact hj
  have hlv : (RegAlloc.LiveFn.fixed P.ps.lv).live (P.viewM (P.memAt j)) = some P.ps.lv := by
    simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne (P.memAt j), ite_true]
  -- the signature, the region base and the stack region
  generalize hsgdef : P.sig (imps.map (Export.imp P.k)) j fn = sg at hp hrun hmem ⊢
  have hS : sg.stack =
      (needsOpen P.φ (imps.map (Export.imp P.k)) (viewP P.out P.ps)).getD (P.base + j) 0 := by
    rw [← hsgdef]; rfl
  have hmemN : sg.memNeed = P.memAt j := by rw [← hsgdef]; rfl
  have hdata : ∀ vs, sg.data vs = [] := by rw [← hsgdef]; exact fun _ => rfl
  have hE := Part.extEntry hs F.noBase (hl _ hc).1 (hl _ hc).2 ?himp ha' (hsgdef ▸ hp) P.o.selX64
  case himp =>
    intro g hg'
    obtain ⟨e, he⟩ : ∃ e, imps[g]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨a, ha, -⟩ := himps e (List.mem_of_getElem? he)
    exact ⟨a, by rw [Part.fwd_imp hg' (hshape g e he)]; exact ha⟩
  rw [hsgdef] at hE
  generalize hbdef : sg.baseOf s.regs args = b at hrun hmem hE ⊢
  have hbarg : b = args.getD (P.ar j - 1) 0 := by rw [← hbdef, ← hsgdef]; rfl
  have htop := hp.top
  have hlowb : b.toNat + P.memAt j + sg.stack ≤ (s.regs.gpr .rsp).toNat := by
    have := hp.low (b, P.memAt j) (by rw [hbdef, ← hsgdef]; exact List.mem_singleton_self _)
    simpa using this
  have hD : P.symAt σ b Sel.memSym = some b := by simp [Part.symAt]
  have hbase : (conv P.k (Compile.x64C P.o) P.o.selX64).base (P.symAt σ b) = b := by
    rw [Sel.Conv.base_of hD, conv_absData]; rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (by
    simp only [Part.exported, Bool.and_eq_true] at hex; exact hex.2)
  have hsel := Part.selectedWith M hs hne ha
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.fit sg hsg)
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.entryLive sg hsg) (P.memAt j)
  -- the open run's hypotheses
  have H : OpenHyp P.k (Compile.x64C P.o) P.o.selX64 (P.viewM (P.memAt j)) (P.selProg (P.memAt j))
      (P.symAt σ b) (Part.loOf sg (s.regs.gpr .rsp)) (sg.stack / 8 + 1) (.fixed P.ps.lv) Ctx imps
      Millipede.X64.κ P.ps.pot.get (P.base + j)
      (Sel.word s.mem (Part.loOf sg (s.regs.gpr .rsp)) (sg.stack / 8 + 1 - 1))
      (fun x => s.regs.gpr (preg x)) :=
    { abi := ha
      kc := Part.kc hs hne
      sel := hsel
      wf := Part.viewWf M hne _
      budget := by rw [hlv]; exact Part.budget M _
      stable := hst
      imps := fun g e he => by
        have hg' : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
        exact Part.impOk M hne hg' (hshape g e he) (himps e (List.mem_of_getElem? he))
      cert := fun g e v he hv => by
        obtain ⟨sg', hsg', -, hrets⟩ := (hshape g e he).sig
        have hg' : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [(PassFacts.of M.passes).pot_import hg' (by simpa using hsg')] at hv
        rw [hrets]; exact (hshape g e he).pot sg' hsg' v hv
      room := by
        show (needsOpen _ _ (viewP P.out P.ps)).getD _ 0 ≤ _
        rw [← hS]; omega
      need := P.needs_le_open (by simp [hI]) (fun g sg im hsg him => by
        obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp P.k = im := by
          simpa [List.getElem?_map] using him
        exact (hshape g e he).stack sg hsg) _
      top := by have := hp.align; have := Nat.mul_div_le sg.stack 8; simp only [Part.loOf]; omega
      callees := F.callees _
      bot := F.returns j fn _ hj hex
      own := by rw [hI]; omega
      code := fun g' hg' gf hgf => by
        rw [hI] at hg'
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
        have : P.ps.p[j']? = some gf := by
          rw [← viewP_own]; exact hgf
        exact (PassFacts.of M.passes).code_p this }
  -- the frame agrees with the argument registers on the locations live at the entry
  have hent : RegAlloc.Live.entryIn P.k (Compile.x64C P.o) (some P.ps.lv) = true := by
    have := hsel.args ha
    rw [hlv] at this
    simp only [abiArgs, Bool.and_eq_true] at this
    exact this.1
  have hfr : ∀ x, RegAlloc.Live.liveIn ((RegAlloc.LiveFn.fixed P.ps.lv).live (P.viewM (P.memAt j)))
      (P.base + j) 0 x = true → x < P.k + Compile.x64C P.o ∧ f x = s.regs.gpr (loc P.k x) := by
    intro x hx
    rw [hlv] at hx
    obtain ⟨-, hxk⟩ := RegAlloc.Live.liveIn_entry hent hx
    have hxl : x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 := by
      simpa [RegAlloc.Live.liveIn] using hx
    obtain ⟨i, hi, rfl⟩ := hlive j x hxl
    have hil : i < args.length := by rw [hp.len, ← hsgdef]; exact hi
    have hrd : sg.reads i = true := by rw [← hsgdef]; simpa [Part.sig] using hxl
    refine ⟨hxk, ?_⟩
    rw [hargs i hil, ← hp.argv i hil hrd, loc, ite_eq_right_iff.2 (by omega), Nat.add_sub_cancel_left,
      stub_reg (by omega)]
  have hrun' : (osem Millipede.X64.κ ((conv P.k (Compile.x64C P.o) P.o.selX64).base (P.symAt σ b))
      (P.viewM (P.memAt j)) (imps.map (Export.imp P.k))).run ω
      ⟨P.base + j, 0, f, [], s.mem.bytes, s.world, 0⟩ d = some s₁ := by rw [hbase]; exact hrun
  have hfb : f (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = b := by
    have hl' : P.ar j - 1 < args.length := by
      rw [hp.len, ← hsgdef]; show P.ar j - 1 < P.ar j; omega
    rw [hargs _ hl', hbarg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl', Option.getD_some]
  have hsp := (s.regs.gpr .rsp).toNat_lt
  have hinv := oinv_of (k := P.k) (c := Compile.x64C P.o) (Part.callsDown M (by simp [hI]) (P.memAt j))
    H.own (κ := Millipede.X64.κ) (ω := ω) (fr := f) (h := s.mem.bytes) (w := s.world)
    (D := (conv P.k (Compile.x64C P.o) P.o.selX64).base (P.symAt σ b)) (by
      rw [hbase]
      exact fun n x hx => G j fn hj ω b f _ _ n x hfb (by omega) hx)
  obtain ⟨e, t, hrt, hcost, hall, hend', hfoot⟩ := ocall_ext_foot H hg hv hE hD
    (hre _ _ hc) hfr hinv hrun' (hend.imp id fun ⟨fn', h1, h2, h3, _⟩ => ⟨fn', h1, h2, h3⟩) 0
  have hrt : msem.run ω (s, 0) e = some t := hrt
  have h8 : 8 * (sg.stack / 8) ≤ sg.stack := Nat.mul_div_le _ _
  have hwa : Sel.wa (Part.loOf sg (s.regs.gpr .rsp)) (sg.stack / 8 + 1) = s.regs.gpr .rsp + 8 := by
    apply UInt64.toNat_inj.mp
    simp only [Sel.wa, UInt64.toNat_ofNat', UInt64.toNat_add, Part.loOf]
    rw [Nat.mod_eq_of_lt (by omega), show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨e, t.1, t.2, hrt, ?_, fun i hi => ?_, ?_⟩
  · have := Int.self_le_toNat v
    rw [hcg]
    simp only [Part.cgOf, hj, hv, Option.getD_some]
    subst hclk
    omega
  · obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := msem) (ω := ω) (s := (s, 0)) hi (by rw [hrt]; rfl))
    refine ⟨t', ht', ?_⟩
    have hb' := hall i hi t' ht'
    unfold OSp openBound at hb'
    rw [hwa] at hb'
    rw [hS]; exact hb'
  · split
    · rename_i hh
      change o'.world.halted = true at hh
      rw [← hwo] at hh
      simp only [ExtEnd, hh, ite_true] at hend'
      rw [hend', hwo]; rfl
    · rename_i hh
      change ¬ o'.world.halted = true at hh
      rw [← hwo] at hh
      simp only [ExtEnd, hh, Bool.false_eq_true, ite_false] at hend'
      obtain ⟨fn', hfg, hfn', hrip, hsp', hwt, hres, hregs, -, D', hD', -, hrel⟩ := hend'
      rw [hfg, hg] at hfn'; cases hfn'
      obtain ⟨fn'', -, hfn'', -, hrets⟩ := hend.resolve_left hh
      rw [hfg, show (P.viewAt j).funs = (P.viewM (P.memAt j)).funs from rfl, hg] at hfn''
      cases hfn''
      rw [hD] at hD'; cases hD'
      have hfoot' := hfoot (by rw [hwt]; exact Bool.eq_false_iff.mpr hh)
      refine ⟨?_, ?_, ?_, ?_, ?_, run_frame e _ _ hrt, ?_, ?_, by rw [hwt, hwo]; rfl⟩
      · rw [hE.sp, Sel.readWord_wa hE.region (by omega), hrip]
      · rw [hsp', hwa]
      · intro r hr
        rw [savedRegs_eq, List.mem_map] at hr
        obtain ⟨y, hy, rfl⟩ := hr
        rw [List.mem_range] at hy
        exact hregs y hy
      · change o'.rets.length = sg.rets
        rw [hrets, List.length_map, ← hsgdef]; rfl
      · show ∀ i (h : i < o'.rets.length), _ = o'.rets[i]
        intro i hi
        have hi' : i < fn.ret.length := by simpa [hrets] using hi
        have hr2 : fn.ret.length ≤ 2 := by
          simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex
          exact hex.1.1
        rw [resReg_eq (by omega)]
        refine (hres i hi').trans ?_
        simp [hrets, List.getElem?_eq_getElem hi']
      · intro x hx
        rcases hx with h0 | ⟨r, hr, -⟩
        · rw [hbdef, hmemN] at h0
          have hx := (hrel _ h0).2.2
          rw [UInt64.ofNat_toNat, show b + (x - b) = x by grind] at hx
          show _ = if (x - b).toNat < P.memAt j then o'.bytes x else s.mem.bytes x
          rw [hx, ← hmem, ite_eq_left (show (x - b).toNat < P.memAt j from h0)]
          simp only [Sel.hshift]
          congr 1; grind
        · rw [hdata] at hr; cases hr
      · intro x hno hns
        have hnb : ¬ Memory.InRange b (P.memAt j) x := fun hin =>
          hno (Or.inl (by rw [hbdef, hmemN]; exact hin))
        refine hfoot' x hnb (Classical.or_iff_not_imp_left.2 fun hlo => ?_)
        have := out_scratch htop.1 hns (by simp only [Part.loOf] at hlo; omega)
        simp only [Part.loOf]
        omega

/-- A compiled module without the entry function, whose code has the properties that `OpenFacts`
and `PassesBaseM` state and whose open calls return, meets its
contract as a module with its exports' bounds given by `cgOf`, when every location live at an
export's entry is the pinned location of one of its argument words and its exports' arguments fit
the registers. -/
theorem Part.moduleSound {P : Part} (ha : P.o.abi = true)
    (M : ModRun (x64Tgt P.o) P.o P.s P.out P.ps) (hs : P.Selected) (F : P.OpenFacts)
    (hcg : P.cg = P.cgOf P.ps.pot.get)
    (hlive : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) (G : P.PassesBaseM)
    (har : ∀ j fn, P.ps.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j ∧ P.ar j ≤ 6)
    (hret : P.Returns imps) : ModuleSound (moduleOf P imps) :=
  moduleSound_of_meets (Part.abiFor_of ha M hs F hcg hlive hI hshape G) hs har hret

/-- `OpenAbi.Statement` holds when every module that it speaks of has the properties of compiled
code that `OpenFacts` and `PassesBaseM` state: the constants of the bounds are `cgOf` of the
module's potentials, and `Part.abiFor_of` gives each export's contract for any imports that can
stand for the module's signatures. -/
theorem openAbi_of
    (H : ∀ P : Part, P.o.abi = true → ModRun (x64Tgt P.o) P.o P.s P.out P.ps → P.Selected →
      P.s.top = none →
      (∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
        ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0) →
      (∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
        ((Flat.BP, x) ∈ RegAlloc.mapOf P.ps.maps (P.base + j) 0 ↔
          x = P.k + Compile.x64Args.getD (P.ar j - 1) 0)) →
      P.OpenFacts ∧ P.PassesBaseM) : OpenAbi.Statement := by
  intro P ha M hs ht hlive hbase
  obtain ⟨F, G⟩ := H P ha M hs ht hlive hbase
  exact ⟨P.cgOf P.ps.pot.get, fun imps hI hshape =>
    Part.abiFor_of (P := { P with cg := P.cgOf P.ps.pot.get }) ha M hs
      ⟨F.callees, F.returns, F.noBase⟩ rfl hlive hI hshape G⟩

end Millipede.Comp.X64
