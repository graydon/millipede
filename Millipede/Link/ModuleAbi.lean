module

public import Millipede.Link.ModuleFacts
public import Millipede.Link.OpenRun
public import Millipede.Link.X64Call
public import Millipede.Link.Lent.OpenDrive

@[expose] public section

/-!
# The entry of an export and the imports of a compiled module

An outside caller calls an export of a compiled module by the System V call at the export's symbol,
and may lend it memory: ranges it may only read and ranges it may write. The proofs run the
selected program of the module's view, in which each symbol has the name the selector gave it,
under the symbol assignment `Part.symAt`: each symbol of the view is assigned what its name among
the module's objects is assigned. Under that assignment the caller's entry state is an entry of the
open run from `extLinL`, which starts with the lent blocks and which `ocall_ext_footL` simulates,
and each import that can stand for a signature the module was compiled against can stand for the
stub of that signature in the view.

The end of that run is the contract's return, so each export of a module without the entry
function meets its contract, as `Part.abiFor_of` proves. The contract answers only from a placement
of the export's blocks that meets the guard `OSepAt` while the export's calls of imports meet their
preconditions and its run writes no read-only lent byte, and the machine's own placement is one
(`ocall_sepL`). The contract then gives that every call meets its precondition and that the run
writes no read-only lent byte, which is what `ocall_ext_footL` asks. `Pre` gives the lent blocks'
facts byte by byte, and `Part.lentEntry_of` turns them into facts of whole blocks: each is readable,
ends below `2 ^ 47` and lies wholly below or wholly above the stack window. The proof also reads two
facts of the link around the module (`Part.Placed`): the module's own functions sit at distinct
addresses, and no import's code, its first instruction included, lies in the module's code.
`lentAbi` gives `LentAbi.Statement`.

`Part.meetsQuiet_of` proves the contract together with where the run goes: when the module's own
code lies outside a set of addresses `avoid` and each import's run passes neither `avoid` nor the
module's code, no state of the export's run before its end lies in `avoid`. `Part.abiFor_of` is its
case with nothing to avoid, and `Part.exps_quiet` states it for every export as `QuietHolds`, which
a link in order reads with `avoid` the code of the later modules.

The view counts each import's stub by its frame where the contract counts the import by its
declared stack, and the first is within the second when each declared stack covers its stub's
frame (`Part.needs_le_open`).

Theorem map: `range_canon`, `range_apart_window` and `lent_window` feed `Part.lentEntry_of`;
`lentSep_of` gives that the lent blocks are apart; with `ret_of_window` and `outside_of_window`
they feed `Part.meetsQuiet_of`, which gives `Part.abiFor_of`, `lentAbi` and `Part.exps_quiet`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The open bound of an own function of a compiled module is one word or more and a whole number
of words, under any imports whose number is the module's, because its frame holds the return
address and a C call counts its declared stack rounded up to whole words. -/
theorem Part.open_words {P : Part} {imps : List Export} (hI : imps.length = P.base)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) :
    ∃ w, (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0 =
      8 * (w + 1) := by
  refine needsOpen_words P.k (Compile.x64C P.o)
    (fun im him => by
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 him
      exact Export.imp_stack_dvd P.k e)
    (by simp [hI]) (by rw [viewP_own]; exact hj)

/-- A caller's entry of export `j` of a compiled module whose code is loaded is an entry of the
view's selected program, with the stack region of the export's stack of `w + 1` words, which ends
after the return address, when the module's own functions sit at distinct addresses. -/
theorem Part.extEntry {P : Part} {I : List Imp} {j w : Nat}
    {fn : Lin.Fn} (hw : (P.sig I j fn).stack = 8 * (w + 1)) {symTab : String → Option UInt64}
    {a : UInt64} {args : List UInt64}
    {s : MState Millipede.X64.Regs} (hl : P.asm.Loaded symTab s.mem) (hwx : s.mem.WxorX)
    (ha : symTab (P.name j) = some a) (hp : Pre (P.sig I j fn) a args s)
    (hdist : Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab))
    (hsized : Sel.CodeSized (viewP P.out P.passes) P.selProg) (mb : Sel.Flags) :
    Millipede.X64.ExtEntry P.k (Compile.x64C P.o) mb (viewP P.out P.passes) P.selProg
      (P.symAt symTab) ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) (P.base + j) s :=
  extEntry_of_pre hw ⟨P.selProg_loaded hl, hwx⟩ (by rw [Part.symAt_fnSym]; exact ha) hp hdist hsized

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

/-- The view's function `g` below the imports' count is the stub of import `g`'s signature, whose
frame is the signature's frame. -/
theorem Part.view_stub (P : Part) {g : Nat} {sg : Mod.Sig} (hg : g < P.base)
    (hsg : P.out.imports[g]? = some sg) : (viewP P.out P.passes).funs[g]? = some (stubOf sg.frame sg) := by
  rw [viewP_get, ite_eq_left_iff.2 (fun h => absurd hg h)]
  simp [stubAt, hsg]

/-- An import that can stand for the signature of import `g` of a compiled module, and that meets
its contract at its symbol, can stand for the stub of `g` in the module's view, under the view's
symbol assignment. -/
theorem Part.impOk {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {symTab : String → Option UInt64}
    {Ctx : Memory → Prop} {lo g : Nat} {e : Export} (hne : P.passes.p ≠ []) (hg : g < P.base)
    (hsh : ImpShape P.k (Compile.x64C P.o) P.out g e) (hh : Holds symTab Ctx e) :
    ImpOk (viewP P.out P.passes) (.fixed P.passes.lv) (P.symAt symTab) Ctx lo P.k g e := by
  have F := PassFacts.of M.passes
  obtain ⟨sg, hsg, hname, hrets⟩ := hsh.sig
  refine ⟨?_, hsh.fits, ⟨_, P.view_stub hg hsg, by simp [stubOf, hrets]⟩, fun i hi hr => ?_,
    hsh.onLent, hsh.preOnLent, hsh.keeps,
    hsh.overLe⟩
  · intro a ha
    rw [Part.symAt_fnSym, Part.fwd_imp hg hsh] at ha
    exact hh a ha
  · have hlv : (RegAlloc.LiveFn.fixed P.passes.lv).live (viewP P.out P.passes) = some P.passes.lv := by
      simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne, ite_true]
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
theorem needsFrom_mono (frameModel : FrameModel) :
    ∀ (fs : List Lin.Fn) {acc acc' : List Nat}, acc.length = acc'.length →
      (∀ i, acc.getD i 0 ≤ acc'.getD i 0) →
      ∀ i, (Lin.needsFrom frameModel acc fs).getD i 0 ≤ (Lin.needsFrom frameModel acc' fs).getD i 0
  | [], _, _, _, h => h
  | f :: fs, acc, acc', hl, h => by
    refine needsFrom_mono frameModel fs (by simp [hl]) fun i => ?_
    have hc := callMax_mono h f.code
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_singleton] at h ⊢
    rw [hl]
    split
    · exact h i
    · split <;> simp [Lin.fnNeed] <;> omega

/-- The needs of functions without code or data are their frames. -/
theorem needsFrom_stubs (frameModel : FrameModel) :
    ∀ (fs : List Lin.Fn) (acc : List Nat), (∀ f ∈ fs, f.code = [] ∧ f.data = 0) →
      Lin.needsFrom frameModel acc fs = acc ++ fs.map (frameModel.frame ·.frame)
  | [], _, _ => by simp [Lin.needsFrom]
  | f :: fs, acc, h => by
    rw [Lin.needsFrom, needsFrom_stubs frameModel fs _ (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    simp [Lin.fnNeed, (h f List.mem_cons_self).1, Lin.callMax, Lin.Fn.dataW, (h f List.mem_cons_self).2]

/-- The stack each own function of a compiled module's view needs, with each import's stub counted
by its frame, is within its open bound, when the declared stack of each import covers the frame of
its stub. -/
theorem Part.needs_le_open (P : Part) {I : List Imp} (hI : I.length = P.base)
    (hst : ∀ (g : Nat) (sg : Mod.Sig) (im : Imp), P.out.imports[g]? = some sg → I[g]? = some im →
      P.frameModel.frame sg.frame ≤ im.stack)
    (i : Nat) : (Lin.needs P.frameModel (viewP P.out P.passes).funs).getD i 0 ≤
      (needsOpen P.frameModel I (viewP P.out P.passes)).getD i 0 := by
  have hdrop : (viewP P.out P.passes).funs.drop I.length = P.passes.p := by
    simp [viewP, view, hI]
  unfold needsOpen Lin.needs
  rw [hdrop]
  simp only [viewP, view]
  rw [needsFrom_append, needsFrom_stubs P.frameModel (List.map _ (List.range _)) [] (by
    simp only [List.mem_map]
    rintro f ⟨g, -, rfl⟩
    unfold stubAt; split <;> exact ⟨rfl, rfl⟩)]
  refine needsFrom_mono _ _ (by simp [hI]) (fun g => ?_) i
  simp only [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hg : g < P.base
  · obtain ⟨im, him⟩ : ∃ im, I[g]? = some im := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hg' : g < P.out.imports.length := hg
    have := hst g _ im (List.getElem?_eq_getElem hg') him
    simpa [hg, him, stubAt, stubOf] using this
  · have : ¬ g < I.length := by omega
    simp [hg, List.getElem?_eq_none (Nat.le_of_not_lt this)]

/-- The stack of export `j` of a compiled module under imports that can stand for its signatures is
within the stack its signature records, and so within `Mod.maxStack`, which the module's compile
checks. The recorded stack is the module's need with each import counted at its signature's
recorded stack, the contract's stack is that need with each import counted at its own declared
stack, and each declared stack is within the recorded one (`ImpShape.stackLe`), so `needsFrom_mono`
compares the two. -/
theorem Part.sig_stack_le {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) :
    (P.sig (imps.map (Export.imp P.k)) j fn).stack ≤ sg.stack ∧ sg.stack ≤ Mod.maxStack := by
  refine ⟨?_, M.stackLe sg (List.mem_of_getElem? hsg)⟩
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
      have := List.getElem?_eq_none_iff.1 he; simp only [base] at hI; omega)
    simp [this]
  | some e =>
    obtain ⟨sg', hsg', -⟩ := (hshape i e he).sig
    have hle := (hshape i e he).stackLe sg' hsg'
    simp only [hsg', Option.map_some, Option.getD_some, Export.imp]
    omega

/-- The stack of export `j` of a compiled module is the stack its signature records when each
import declares the stack its own signature records, because both are the module's need with each
import counted at the same stack rounded to words. -/
theorem Part.sig_stack_eq {P : Part} (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    {imps : List Export} (hI : imps.length = P.base)
    (hst : ∀ (g : Nat) (e : Export) (sg : Mod.Sig), imps[g]? = some e → P.out.imports[g]? = some sg →
      e.sig.stack = sg.stack)
    {j : Nat} {fn : Lin.Fn} {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) :
    (P.sig (imps.map (Export.imp P.k)) j fn).stack = sg.stack := by
  have hdrop : (viewP P.out P.passes).funs.drop (imps.map (Export.imp P.k)).length = P.passes.p := by
    simp [viewP, view, hI]
  have hrec : sg.stack = (Mod.stacksOf P.frameModel P.out.imports P.passes.p).getD (P.base + j) 0 := by
    rw [M.exports.choose_spec] at hsg; exact Mod.expsOf_stack hsg
  rw [hrec]
  show (needsOpen P.frameModel _ _).getD (P.base + j) 0 = _
  unfold needsOpen Mod.stacksOf
  rw [hdrop]
  -- the imports' stacks, rounded to words, are the recorded ones, rounded
  congr 2
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map]
  cases he : imps[i]? with
  | none =>
    have : P.out.imports[i]? = none := List.getElem?_eq_none (by
      have := List.getElem?_eq_none_iff.1 he; simp only [base] at hI; omega)
    simp [this]
  | some e =>
    obtain ⟨sg', hsg'⟩ : ∃ sg', P.out.imports[i]? = some sg' := ⟨_, List.getElem?_eq_getElem (by
      have := (List.getElem?_eq_some_iff.1 he).1; simp only [base] at hI; omega)⟩
    simp [hsg', Export.imp, hst i e sg' he hsg']

/-! ## The contract of each export -/

/-- The constant of export `j`'s bound under the certificate `Ct`: its entry sequence, its save
stores, the certified potential at its entry and the eight instructions that the run of an
outside caller's call adds at most beyond the open clock. -/
noncomputable def Part.cgOf (P : Part) (Ct : Sel.Cert) (j : Nat) : Nat :=
  match P.passes.p[j]? with
  | some fn => (Millipede.X64.entryIs (Millipede.X64.abiW P.k (Compile.x64C P.o) fn)
      (Millipede.X64.saveBase P.k (Compile.x64C P.o) fn) (Sel.abiSaveList P.k (viewP P.out P.passes) fn)).length + ((Ct (P.base + j) 0).getD 0).toNat + 8
  | none => 0

/-- The functions of compiled module `P` meet the contract with their open Lin meanings for every
choice of imports that can stand for the signatures the module was compiled against. -/
def Part.Abi (P : Part) : Prop :=
  ∀ imps : List Export, imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) → P.AbiFor imps

/-- Each module compiled for x64 that does not hold the program's entry function meets the contract
with the open Lin meanings of its functions, also when calls lend its functions memory of their
callers, when the contract gives each function as many argument words as cover the locations it
reads at its entry: there are constants, one for each function, for which `Part.Abi` holds. The
module that holds the entry is the top module of the link, whose contract is `EntrySound`. Without
the condition on the argument words, a location read at entry that no argument word fills leaves
the open call's outcome unconstrained, and no deterministic machine computes every such outcome.
The contract gives what a call that lends memory needs: the entry makes every shared lent byte
readable and keeps it apart from the owned bytes and the call's stack, and every lent byte lies
below `2^47` (`Pre.lent`), and an answer's open run writes no shared byte (`SharedApart`), so the
machine's stores land only in writable memory and every shared byte is as at entry. -/
def LentAbi.Statement : Prop :=
  ∀ P : Part, ModRun (x64Tgt P.o) P.o P.s P.out P.passes → P.Selected →
    P.s.top = none →
    (∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0) →
    ∃ cg : Nat → Nat, Part.Abi { P with cg }

/-- `Meets`, with every machine state of the run before its end outside `avoid`: the code at `m`
computes what `R` answers within `cg` instructions more than the answer's clock, within the
signature's stack, and its run passes no state that `avoid` marks before it returns or halts. -/
def MeetsQuiet (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (R : Answers) (cg : Nat)
    (avoid : MState Millipede.X64.Regs → Bool) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (s : MState Millipede.X64.Regs) (o : Outcome) (clk : Nat),
    Ctx s.mem → Pre sg m args s → sg.pre oracle args s.mem.bytes s.world →
    R oracle args s.mem.bytes s.world o clk →
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧
      (c ≤ clk + cg ∧
        (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
          (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
        (if o.world.halted then s'.world = o.world else Post sg args s s' o)) ∧
      ∀ i t, i < n → msem.run oracle (s, 0) i = some t → avoid t.1 = false

/-- A run that meets the contract outside `avoid` meets it. -/
theorem MeetsQuiet.meets {Ctx : Memory → Prop} {sg : Sig} {m : UInt64} {R : Answers} {cg : Nat}
    {avoid : MState Millipede.X64.Regs → Bool} (h : MeetsQuiet Ctx sg m R cg avoid) :
    Meets Ctx sg m R cg := fun oracle args s o clk hc hp hpre hR =>
  let ⟨n, s', c, hr, hm, _⟩ := h oracle args s o clk hc hp hpre hR
  ⟨n, s', c, hr, hm⟩

/-- An export whose code meets the contract outside `avoid`, with the signature's cost the answers'
cost and an answer from every entry, and whose symbol's address is outside `avoid`, is quiet for
`avoid` there: as in `Meets.spec`, the run of the chosen answer is the contract's run. -/
theorem MeetsQuiet.quietAt {Ctx : Memory → Prop} {e : Export} {m : UInt64} {R : Answers} {cg : Nat}
    {avoid : MState Millipede.X64.Regs → Bool} (h : MeetsQuiet Ctx e.sig m R cg avoid)
    (hmean : e.mean = R.mean) (hc : e.sig.cost = R.cost cg) (ht : R.Total Ctx e.sig m)
    (hstart : ∀ x : MState Millipede.X64.Regs, x.regs.rip = m → avoid x = false) :
    QuietAt m Ctx avoid e := by
  refine ⟨hmean ▸ h.meets.spec hc ht, hstart, fun oracle args s hs hp hpre => ?_⟩
  obtain ⟨n, s', c, hr, ⟨hle, hst, hpost⟩, hav⟩ :=
    h oracle args s _ _ hs hp hpre (answerOf_spec (ht oracle args s hs hp hpre))
  exact ⟨n, s', c, hr, ⟨by rw [hc]; exact hle, hst, by rw [hmean]; exact hpost⟩, hav⟩

/-- A byte of the stack region of `w + 1` words below the return address at `sp` that is not a
stack byte of the call is a byte of the return address. -/
theorem ret_of_window {sp a : UInt64} {w : Nat} (h : 8 * w ≤ sp.toNat) (h' : sp.toNat + 8 ≤ 2 ^ 47)
    (hin : Memory.InRange (UInt64.ofNat (sp.toNat - 8 * w)) (8 * (w + 1)) a)
    (hns : ¬ Memory.InRange (sp - UInt64.ofNat (8 * (w + 1) - 8)) (8 * (w + 1) - 8) a) :
    ∃ i, i < 8 ∧ a = sp + UInt64.ofNat i := by
  have hsp := sp.toNat_lt
  have ha := a.toNat_lt
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat'] at hin hns
  rw [Nat.mod_eq_of_lt (a := sp.toNat - 8 * w) (by omega)] at hin
  rw [Nat.mod_eq_of_lt (a := 8 * (w + 1) - 8) (by omega)] at hns
  refine ⟨a.toNat - sp.toNat, by omega, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := a.toNat - sp.toNat) (by omega)]
  omega

/-- A byte outside the stack region of `N` words from `lo`, which ends below `2 ^ 64`, is outside
the interval of the region's addresses. -/
theorem outside_of_window {lo N : Nat} {a : UInt64} (hN : lo + 8 * N < 2 ^ 64)
    (h : ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) a) : ¬ (lo ≤ a.toNat ∧ a.toNat < lo + 8 * N) := by
  rintro ⟨h1, h2⟩
  apply h
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat']
  have := a.toNat_lt
  rw [Nat.mod_eq_of_lt (a := lo) (by omega)]
  omega

/-- Byte `t` of a range that ends below `2 ^ 64` lies in the range. -/
theorem inRange_add {b : UInt64} {n t : Nat} (ht : t < n) (hn : b.toNat + n ≤ 2 ^ 64) :
    Memory.InRange b n (b + UInt64.ofNat t) := by
  simp only [Memory.InRange]
  rw [show b + UInt64.ofNat t - b = UInt64.ofNat t by first | grind | simp, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  exact ht

/-- A nonempty range whose every byte lies below `2 ^ 47` ends at or below `2 ^ 47`: otherwise
its byte at `2 ^ 47` lies in it. -/
theorem range_canon {b : UInt64} {n : Nat} (hn : 0 < n)
    (h : ∀ a, Memory.InRange b n a → a.toNat < 2 ^ 47) : b.toNat + n ≤ 2 ^ 47 := by
  have hb := h b (by simp only [Memory.InRange, UInt64.sub_self, UInt64.toNat_zero]; exact hn)
  refine Nat.le_of_not_lt fun hlt => ?_
  have hin : Memory.InRange b (2 ^ 47 - b.toNat + 1) (b + UInt64.ofNat (2 ^ 47 - b.toNat)) :=
    inRange_add (by omega) (by omega)
  have := h (b + UInt64.ofNat (2 ^ 47 - b.toNat)) (by unfold Memory.InRange at hin ⊢; omega)
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 2 ^ 47 - b.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)] at this
  omega

/-- A nonempty range that ends at or below `2 ^ 47` and has no byte in the nonempty stack region of `N`
words from `lo` lies wholly below or wholly above the region: otherwise the byte at the larger of
the two starts lies in both. -/
theorem range_apart_window {b : UInt64} {n lo N : Nat} (hn : 0 < n) (hc : b.toNat + n ≤ 2 ^ 47)
    (hN0 : 0 < N) (hN : lo + 8 * N < 2 ^ 64)
    (h : ∀ a, Memory.InRange b n a → ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) a) :
    b.toNat + n ≤ lo ∨ lo + 8 * N ≤ b.toNat := by
  refine Classical.byContradiction fun hno => ?_
  have ht : max b.toNat lo - b.toNat < n := by omega
  have hout := outside_of_window hN (h _ (inRange_add ht (by omega)))
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := max b.toNat lo - b.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)] at hout
  omega

/-- No byte that a call lends, read-only or writable, lies in the stack region of `w + 1` words that
ends after the return address: such a byte is a stack byte of the call or a byte of its return
address, which `Pre` keeps apart from both kinds of lent byte. -/
theorem lent_window {sg : Sig} {m : UInt64} {args : List UInt64} {s : MState Millipede.X64.Regs}
    {w : Nat} (hp : Pre sg m args s) (hsw : sg.stack = 8 * (w + 1)) {y : UInt64}
    (hy : sg.Shared args y ∨ sg.Owned args y) :
    ¬ Memory.InRange (UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w)) (8 * (w + 1)) y := by
  intro hin
  have htop := hp.top
  rw [hsw] at htop
  by_cases hs : sg.Scratch (s.regs.gpr .rsp) y
  · -- a stack byte
    rcases hy with hy | hy
    · exact (hp.lent.window y hy).1 hs
    · exact hp.apart y hs hy
  · -- a byte of the return address
    obtain ⟨i, hi, rfl⟩ := ret_of_window (by omega) htop.2 hin
      (by unfold Sig.Scratch at hs; rw [hsw] at hs; exact hs)
    rcases hy with hy | hy
    · exact (hp.lent.window _ hy).2 (inRange_add hi (by omega))
    · exact (hp.retApart i hi).1 hy

/-- What `Pre` gives of the blocks a call of the module's own function `j` lends, with the stack
region of `w + 1` words that ends after the return address, when the lent blocks are pairwise
apart: `LentEntry`. Each lent block is a nonempty range of the convention, writable or read-only,
so its bytes are readable by `Pre.rw` or `LentPre.readable`, it ends at or below `2 ^ 47`
(`range_canon`), and it lies wholly on one side of the stack region (`range_apart_window`). -/
theorem Part.lentEntry_of {P : Part} {I : List Imp} {j : Nat} {fn : Lin.Fn} {a : UInt64}
    {args : List UInt64} {s : MState Millipede.X64.Regs} {w : Nat}
    (hp : Pre (P.sig I j fn) a args s) (hsw : (P.sig I j fn).stack = 8 * (w + 1))
    (hsep : (P.lentBlocks j args).Pairwise Block.Apart) :
    Millipede.X64.LentEntry ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) (P.shared j args) (P.lent j args)
      s.mem (P.lentBlocks j args) := by
  -- each lent block is a nonempty range lent read-only or writable
  have hmem : ∀ blk ∈ P.lentBlocks j args, 0 < blk.size ∧
      ((blk.base, blk.size) ∈ P.shared j args ∨ (blk.base, blk.size) ∈ P.lent j args) := by
    intro blk hb
    simp only [Part.lentBlocks, List.mem_filterMap] at hb
    obtain ⟨r, hr, hb⟩ := hb
    split at hb
    · cases hb
    · cases hb
      refine ⟨Nat.pos_of_ne_zero ‹_›, ?_⟩
      cases h2 : r.2.2
      · exact Or.inl (List.mem_filterMap.2 ⟨r, hr, by simp [h2]⟩)
      · exact Or.inr (List.mem_filterMap.2 ⟨r, hr, by simp [h2]⟩)
  -- every byte of such a range is a shared or an owned byte, and the range ends below `2 ^ 47`
  have hbyte : ∀ r, r ∈ P.shared j args ∨ r ∈ P.lent j args → ∀ y, Memory.InRange r.1 r.2 y →
      (P.sig I j fn).Shared args y ∨ (P.sig I j fn).Owned args y := fun r hr y hy =>
    hr.imp (fun h => ⟨r, h, hy⟩) (fun h => ⟨r, h, hy⟩)
  have hcanon : ∀ r, r ∈ P.shared j args ∨ r ∈ P.lent j args → 0 < r.2 →
      r.1.toNat + r.2 ≤ 2 ^ 47 :=
    fun r hr hn => range_canon hn fun y hy => hp.lent.canon y (hbyte r hr y hy)
  have htop := hp.top
  rw [hsw] at htop
  refine ⟨fun blk hb t ht => ?_, fun blk hb => ?_,
    fun blk hb => hcanon _ (hmem blk hb).2 (hmem blk hb).1, hsep, fun blk hb => (hmem blk hb).2,
    fun r hr t ht => ?_⟩
  · -- readable: shared bytes by `LentPre`, owned ones by `Pre.rw`
    have hc := hcanon _ (hmem blk hb).2 (hmem blk hb).1
    have hin : Memory.InRange blk.base blk.size (blk.base + UInt64.ofNat t) :=
      inRange_add ht (by simp only at hc; omega)
    rcases (hmem blk hb).2 with h | h
    · exact hp.lent.readable _ ⟨_, h, hin⟩
    · exact (hp.rw _ (Or.inl ⟨_, h, hin⟩)).1
  · -- apart from the stack region
    exact range_apart_window (hmem blk hb).1 (hcanon _ (hmem blk hb).2 (hmem blk hb).1) (by omega) (by omega)
      fun y hy => lent_window hp hsw (hbyte _ (hmem blk hb).2 y hy)
  · -- writable: an owned byte
    have hc := hcanon r (Or.inr hr) (by omega)
    exact (hp.rw _ (Or.inl ⟨r, hr, inRange_add ht (by omega)⟩)).2

/-- The blocks a call lends are pairwise apart when some placement keeps the blocks apart at the
open run's entry. -/
theorem lentSep_of {P : Part} {I : ImpMap} {j : Nat} {oracle : Oracle} {vs : List UInt64}
    {f : Flat.Frame} {h : Flat.Heap} {w : World} {so : StackOracle} {root : Millipede.Block}
    {sh : List (UInt64 × Nat)}
    (hA : OApartSafeWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
      (linEntry (P.base + j) f h w (P.blocksAt j vs h so root)) sh) :
    (P.lentBlocks j vs).Pairwise Block.Apart := by
  have := (hA 0 _ rfl (fun _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _))
    (fun _ _ hm => absurd hm (Nat.not_lt_zero _)) (fun _ _ hn => absurd hn (Nat.not_lt_zero _))).1.1
  simp only [Blocks.reach, linEntry, Part.blocksAt, List.pairwise_append] at this
  exact this.2.1

open Millipede.X64 in
/-- Each export of a compiled module meets its contract with its open Lin answer, with every machine
state of its run before the end outside `avoid` (`MeetsQuiet`), also when its caller lends it
memory, under imports that can stand for its signatures, in a link that places the module as
`Part.Placed` says, when the module has no entry function, its bound's constant is `cgOf` of its
potentials and every location live at an export's entry is the pinned location of one of its
argument words. The run passes no state that `avoid` marks before its end when the own sites are
outside `avoid` and each import's run avoids `avoid` and the own sites.

The caller's entry is an entry of the open run from `extLinL` with the lent blocks, which
`LentEntry` relates to the entry memory; the blocks are pairwise apart because some placement
keeps them apart at entry. The machine's placement meets the guard `OApartSafeWhile`
(`ocall_sepL`), so the answer gives that the run's calls of imports meet their preconditions and
that it writes no read-only lent byte, and the run of `ocall_ext_footL` ends at the contract's
return. There an owned byte lies outside the stack region and holds Lin's byte, and a byte neither
owned nor stack is the return address's or lies outside the footprint. -/
theorem Part.meetsQuiet_of {P : Part}
    (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hs : P.Selected) (ht : P.s.top = none)
    (hcg : P.cg = P.cgOf P.passes.pot.get)
    (hlive : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    (avoid : UInt64 → Bool) {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn)
    (hex : P.exported j fn = true) (h6 : P.ar j ≤ 6) {symTab : String → Option UInt64}
    {Ctx : Memory → Prop} (hst : Stable Ctx) (hre : Restricts Ctx)
    (hl : ∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX)
    (himps : ∀ e ∈ imps, Holds symTab Ctx e)
    (hdist : Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab))
    (hquiet : ∀ e ∈ imps, QuietHolds symTab Ctx (fun t => avoid t.regs.rip ||
      Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) t.regs.rip) e)
    (hown : ∀ x, Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) x = true →
      avoid x = false)
    {a : UInt64} (ha' : symTab (P.name j) = some a) :
    Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) a = true ∧
      MeetsQuiet Ctx (P.sig (imps.map (Export.imp P.k)) j fn) a
        (P.answers (imps.map (Export.imp P.k)) j) (P.cg j) (fun t => avoid t.regs.rip) := by
  have hsgOf : ∀ (g : Nat) (sg : Mod.Sig), P.out.imports[g]? = some sg →
      ∃ e, imps[g]? = some e ∧ ImpShape P.k (Compile.x64C P.o) P.out g e := fun g sg hsg => by
    have hg : g < imps.length := by rw [hI]; exact (List.getElem?_eq_some_iff.1 hsg).1
    exact ⟨_, List.getElem?_eq_getElem hg, hshape _ _ (List.getElem?_eq_getElem hg)⟩
  have hne : P.passes.p ≠ [] := by rintro h; simp [h] at hj
  have hg : (viewP P.out P.passes).funs[P.base + j]? = some fn := by rw [viewP_own]; exact hj
  have hlv : (RegAlloc.LiveFn.fixed P.passes.lv).live (viewP P.out P.passes) = some P.passes.lv := by
    simp only [RegAlloc.LiveFn.fixed, M.viewCheck hne, ite_true]
  -- the signature and the stack region
  generalize hsgdef : P.sig (imps.map (Export.imp P.k)) j fn = sg
  have hS : sg.stack =
      (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0 := by
    rw [← hsgdef]; rfl
  obtain ⟨w, hw⟩ := Part.open_words hI hj
  have hsw : sg.stack = 8 * (w + 1) := hS.trans hw
  have hsel := Part.selectedWith M hs hne
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.fit sg hsg)
    (fun g sg hsg => by obtain ⟨e, -, hsh⟩ := hsgOf g sg hsg; exact hsh.entryLive sg hsg)
  have hsized : Sel.CodeSized (viewP P.out P.passes) P.selProg := Sel.select_codeSized hsel.sel
  -- the export's symbol is an own site: its selected code has positive size
  refine ⟨?_, fun oracle args s o clk hc hp _ hR => ?_⟩
  · obtain ⟨-, -, -, hk, -⟩ := Sel.select_spec hsel.sel
    obtain ⟨f, hf, hsf⟩ := hk (P.base + j) fn hg
    exact ownSite_of_at (List.getElem?_eq_some_iff.1 hg).1 hf (by rw [hsf.name]; exact ha')
      (hsized _ fn f hg ((PassFacts.of M.passes).code_p hj) hf)
  have hE := Part.extEntry (hsgdef ▸ hsw) (hl _ hc).1 (hl _ hc).2 ha' (hsgdef ▸ hp) hdist hsized P.o.sel
  have htop := hp.top
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (by
    simp only [Part.exported, Bool.and_eq_true] at hex; exact hex.2)
  -- the open run's hypotheses
  have H : OpenHyp P.k (Compile.x64C P.o) P.o.sel (viewP P.out P.passes) P.selProg
      (P.symAt symTab) ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) (.fixed P.passes.lv) Ctx imps
      Millipede.X64.costModel P.passes.pot.get (.ext (P.base + j)
      (Sel.word s.mem ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1 - 1))
      (fun x => s.regs.gpr (keptReg x))) avoid :=
    { kc := Part.kc hs hne
      sel := hsel
      wf := Part.viewWf M hne
      budget := by rw [hlv]; exact Part.budget M
      stable := hst
      imps := fun g e he => by
        have hg' : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
        exact Part.impOk M hne hg' (hshape g e he) (himps e (List.mem_of_getElem? he))
      quiet := fun g e he => by
        have hg' : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [P.symAt_fnSym, Part.fwd_imp hg' (hshape g e he)]
        exact hquiet e (List.mem_of_getElem? he)
      cert := fun g e v he hv => by
        obtain ⟨sg', hsg', -, hrets⟩ := (hshape g e he).sig
        have hg' : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
        rw [(PassFacts.of M.passes).pot_import hg' (by simpa using hsg')] at hv
        rw [Sel.calleeFrame, P.view_stub hg' hsg', hrets]
        exact (hshape g e he).pot sg' hsg' v hv
      room := by
        show (needsOpen _ _ (viewP P.out P.passes)).getD (P.base + j) 0 ≤ _
        rw [← hS]; omega
      need := P.needs_le_open (by simp [hI]) (fun g sg im hsg him => by
        obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp P.k = im := by
          simpa [List.getElem?_map] using him
        exact (hshape g e he).stack_imp hsg) _
      top := by have := hp.align; omega
      callees := Part.calleesReturn M
      bot := Part.ownReturns M ht hj
      own := by show imps.length ≤ P.base + j; rw [hI]; omega
      code := fun g' hg' gf hgf => by
        rw [hI] at hg'
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
        have : P.passes.p[j']? = some gf := by
          rw [← viewP_own]; exact hgf
        exact (PassFacts.of M.passes).code_p this
      size := hsized
      stubData := fun g' gf hgf hcode => by
        rcases Nat.lt_or_ge g' P.base with hg' | hg'
        · -- an import's stub has no data
          obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g']? = some sg :=
            ⟨_, List.getElem?_eq_getElem (show g' < P.out.imports.length from hg')⟩
          rw [P.view_stub hg' hsg] at hgf; cases hgf; rfl
        · -- an own function has code
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hg'
          have : P.passes.p[j']? = some gf := by rw [← viewP_own]; exact hgf
          exact absurd hcode ((PassFacts.of M.passes).code_p this) }
  -- the frame agrees with the argument registers on the locations live at the entry
  obtain ⟨f, hargs, ⟨so₁, root₁, bytes₁, hsep₁⟩, hans⟩ := P.answers_own hR
  have hent : RegAlloc.Live.entryIn P.k (Compile.x64C P.o) (some P.passes.lv) = true := by
    have := hsel.args
    rw [hlv] at this
    simp only [abiArgs, Bool.and_eq_true] at this
    exact this.1
  have hfr : ∀ x, RegAlloc.Live.liveIn ((RegAlloc.LiveFn.fixed P.passes.lv).live (viewP P.out P.passes))
      (P.base + j) 0 x = true → x < P.k + Compile.x64C P.o ∧ f x = s.regs.gpr (loc P.k x) := by
    intro x hx
    rw [hlv] at hx
    obtain ⟨-, hxk⟩ := RegAlloc.Live.liveIn_entry hent hx
    have hxl : x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 := by
      simpa [RegAlloc.Live.liveIn] using hx
    obtain ⟨i, hi, rfl⟩ := hlive j x hxl
    have hil : i < args.length := by rw [hp.len, ← hsgdef]; exact hi
    have hrd : sg.reads i = true := by rw [← hsgdef]; simp only [Part.sig, Bool.or_eq_true, decide_eq_true_eq]; exact .inl (by simpa [List.getD_eq_getElem?_getD] using hxl)
    refine ⟨hxk, ?_⟩
    rw [hargs i hil, ← hp.argv i hil (by omega) hrd, loc, ite_eq_right_iff.2 (by omega), Nat.add_sub_cancel_left,
      stub_reg (by omega)]
  have hc' : Ctx (s.mem.restrict (footL ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) (P.lent j args))) :=
    hre _ _ hc
  -- the lent blocks at entry: from the precondition, and pairwise apart because some placement
  -- keeps the blocks apart at entry
  have hL := Part.lentEntry_of (hsgdef ▸ hp) (hsgdef ▸ hsw) (lentSep_of hsep₁)
  -- a state of the open run whose calls of imports meet their preconditions and lend bytes in its
  -- blocks satisfies `OInv`, because its stack is within the open bound
  have hinvOf : ∀ n x, (osem Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k))).run
      oracle (extLinL P.k (Compile.x64C P.o) P.o.sel (.fixed P.passes.lv) (viewP P.out P.passes) P.selProg
        (P.symAt symTab) ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) (P.base + j) oracle s f
        (P.lentBlocks j args)) n = some x →
      (∀ im args' d', x.world.halted = false →
        impAt (viewP P.out P.passes) (imps.map (Export.imp P.k)) x = some (im, args', d') →
        im.pre oracle (args'.map (Flat.Operand.eval x.frame)) x.mem x.world) →
      (x.world.halted = false → LendsAt (viewP P.out P.passes) (imps.map (Export.imp P.k)) x) →
      OInv P.k (Compile.x64C P.o) (viewP P.out P.passes) imps (P.base + j) oracle x :=
    fun n x hx hpre hlend => ⟨odepth_le _ _ (Part.callsDown M (by simp [hI])) oracle (g := P.base + j)
      (by simp [hI]) _ _ _ _ n x hx, fun hw => (hlend hw).impLentIn, hpre⟩
  -- the answer from the machine's own placement, which meets the guard `OSepAt` while the calls of
  -- imports meet their preconditions and lend bytes in blocks: the states before satisfy `OInv`,
  -- and the state's stack with
  -- the import's is within the open bound, so the push of a block within the import's stack keeps
  -- the blocks apart there
  obtain ⟨o', clk', hle, ⟨d, s₁, hrun, hclk, hmem, hwo, hend⟩, hcalls, hlends, hshared, rfl⟩ :=
    hans _ _ rfl (fun n x hx hpre hlend hsafe => by
      have h := ocall_sepL H hg hv hE hc' hL hfr (fun n' y hn hy => hinvOf n' y hy
        (fun im a' d' hw hi => hpre n' y im a' d' hn hy hw hi) (hlend n' y hn hy)) hsafe hx
      exact ⟨h.1, h.2 (odepth_le _ _ (Part.callsDown M (by simp [hI])) oracle (g := P.base + j)
        (by simp [hI]) _ _ _ _ n x hx)⟩)
  have hsp := (s.regs.gpr .rsp).toNat_lt
  obtain ⟨e, t, hrt, hcost, hall, hend', hheap, hob⟩ := ocall_ext_footL H hg hv hE hc' hL hfr
    (fun n x _ hx => hinvOf n x hx (fun im a' d' hw hi => hcalls n x im a' d' hx hw hi)
      (hlends n x hx))
    (fun n x _ hx hh => hshared n x hx hh) hrun
    (hend.imp id fun ⟨fn', h1, h2, h3, _⟩ => ⟨fn', h1, h2, h3⟩)
  have hrt : msem.run oracle (s, 0) e = some t := hrt
  have hwa : Sel.wa ((s.regs.gpr .rsp).toNat - 8 * w) (w + 1) = s.regs.gpr .rsp + 8 :=
    wa_top (by omega) htop.2
  refine ⟨e, t.1, t.2, hrt, ⟨?_, fun i hi => ?_, ?_⟩, fun i u hi hu => (hob i hi u hu).elim (hown _) id⟩
  · -- the bound: the entry sequence, the saves, the entry potential, the open clock and eight
    have := Int.self_le_toNat v
    rw [hcg]
    simp only [Part.cgOf, hj, hv, Option.getD_some]
    subst hclk
    omega
  · -- the stack: every state is within the open bound below the caller's `rsp`
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := msem) (oracle := oracle) (s := (s, 0)) hi (by rw [hrt]; rfl))
    refine ⟨t', ht', ?_⟩
    have hb' := hall i hi t' ht'
    unfold OSp openBound at hb'
    rw [hwa] at hb'
    rw [hS]; exact hb'
  · -- the end: a halted world, or the return with the answer's words
    split
    · rename_i hh
      rw [endOf_world, ← hwo] at hh
      simp only [ExtEnd, hh, ite_true] at hend'
      rw [endOf_world, hend', hwo]
    · rename_i hh
      rw [endOf_world, ← hwo] at hh
      have hh' : s₁.world.halted = false := Bool.eq_false_iff.mpr hh
      simp only [ExtEnd, hh, Bool.false_eq_true, ite_false] at hend'
      obtain ⟨fn', hfg, hfn', hrip, hsp', hwt, hres, hregs, hra, hout⟩ := hend'
      rw [hfg, hg] at hfn'; cases hfn'
      obtain ⟨fn'', -, hfn'', -, hrets⟩ := hend.resolve_left hh
      rw [hfg, hg] at hfn''
      cases hfn''
      have hkeep : endOf (P.lent j args) s.mem.bytes ((P.passes.p[j]?.map (·.ret.length)).getD 0) o' =
          o'.keep (P.lent j args) s.mem.bytes := by
        simp [endOf, ← hwo, hh']
      rw [hkeep]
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
      · -- an owned byte lies outside the stack region, where the machine holds Lin's byte
        intro x hx
        have hxw : ¬ Memory.InRange (UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w)) (8 * (w + 1)) x := by
          intro hin
          by_cases hs : sg.Scratch (s.regs.gpr .rsp) x
          · exact hp.apart x hs hx
          · obtain ⟨i, hi, rfl⟩ := ret_of_window (by omega) htop.2 hin
              (by unfold Sig.Scratch at hs; rw [hsw] at hs; exact hs)
            exact (hp.retApart i hi).1 hx
        obtain ⟨r, hr, hin⟩ := hx
        replace hr : r ∈ P.lent j args := by rw [← hsgdef] at hr; exact hr
        show t.1.mem.bytes x = (if (P.lent j args).any _ then o'.bytes x else s.mem.bytes x)
        rw [ite_eq_left (List.any_eq_true.2 ⟨r, hr, by simp only [decide_eq_true_eq]; exact hin⟩), hout x hxw, hmem]
      · -- a byte outside the stack bytes is the return address's or outside the stack region
        intro x hno hns
        show t.1.mem.bytes x = s.mem.bytes x
        by_cases hin : Memory.InRange (UInt64.ofNat ((s.regs.gpr .rsp).toNat - 8 * w)) (8 * (w + 1)) x
        · exact keep_ret (by omega) htop.2 hin (by unfold Sig.Scratch at hns; rw [hsw] at hns; exact hns) hra
        · exact hheap x (footL_false (outside_of_window (by omega) hin)
            fun r hr hi => hno ⟨r, by rw [← hsgdef]; exact hr, hi⟩)

/-- Each export of a compiled module without the entry function meets its contract with its open
Lin meaning, under any imports that can stand for the module's signatures: `Part.meetsQuiet_of`
with nothing to avoid. -/
theorem Part.abiFor_of {P : Part}
    (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hs : P.Selected) (ht : P.s.top = none)
    (hcg : P.cg = P.cgOf P.passes.pot.get)
    (hlive : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0)
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    P.AbiFor imps := by
  intro j fn hj hex h6 symTab Ctx hst hre hl himps hpl a ha'
  exact (P.meetsQuiet_of M hs ht hcg hlive hI hshape (fun _ => false) hj hex h6 hst hre hl himps
    hpl.distinct hpl.quiet (fun _ _ => rfl) ha').2.meets

/-- Each module compiled for x64 that does not hold the entry function meets the contract with the
open Lin meanings of its functions, also when calls lend its functions memory, as
`LentAbi.Statement` states: the constants of the bounds are `cgOf` of the module's potentials, and
`Part.abiFor_of` gives each export's contract for any imports that can stand for the module's
signatures. -/
theorem lentAbi : LentAbi.Statement := by
  intro P M hs ht hlive
  exact ⟨P.cgOf P.passes.pot.get, fun imps hI hshape =>
    Part.abiFor_of (P := { P with cg := P.cgOf P.passes.pot.get }) M hs ht rfl hlive hI hshape⟩

/-- The machine run of each export of a compiled module without the entry function executes no code
at an address that `avoid` marks, when the module's own code lies outside `avoid` and the run of
each import avoids both `avoid` and the module's own code. The module is compiled for x64 as
`lentAbi` asks, its imports can stand for its signatures, the context keeps its code loaded and its
own functions sit at distinct addresses. Then every export whose symbol is defined meets its
contract with a run that passes no address of `avoid`, from its first instruction until it returns
or halts. Taken over a link in order, with `avoid` the code of the later modules, it says that no
export's run executes a later module's code, which is the premise of `importQuiet`.

Each export's run meets its contract outside `avoid` (`Part.meetsQuiet_of`), each import meets its
contract because it is quiet, and the export's symbol is an own site and so outside `avoid`. -/
theorem Part.exps_quiet {P : Part} {imps : List Export} {symTab : String → Option UInt64}
    {Ctx : Memory → Prop} (avoid : UInt64 → Bool)
    (M : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) (hs : P.Selected) (ht : P.s.top = none)
    (hcg : P.cg = P.cgOf P.passes.pot.get)
    (hlive : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
      ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0)
    (har : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ar j ≤ 6)
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    (hst : Stable Ctx) (hre : Restricts Ctx) (hl : ∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX)
    (hdist : Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab))
    (hown : ∀ x, Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) x = true →
      avoid x = false)
    (hquiet : ∀ e ∈ imps, QuietHolds symTab Ctx (fun t => avoid t.regs.rip ||
      Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) t.regs.rip) e) :
    ∀ e ∈ (moduleOf P imps).exps, QuietHolds symTab Ctx (fun t => avoid t.regs.rip) e := by
  intro e he a ha
  simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
  obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
  have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨hsite, hmq⟩ := P.meetsQuiet_of M hs ht hcg hlive hI hshape avoid hj hex (har j fn hj hex)
    hst hre hl (fun e he b hb => (hquiet e he b hb).1) hdist hquiet hown ha
  exact hmq.quietAt rfl rfl (fun _ _ _ _ _ hd => Part.answers_of_dom hd)
    fun x hx => by rw [hx]; exact hown _ hsite

end Millipede.Comp.X64
