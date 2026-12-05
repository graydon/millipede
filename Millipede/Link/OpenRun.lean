module

public import Millipede.Link.CallSym
public import Millipede.Link.OpenDet
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# What the open run of a module's selected code needs

A function of a module compiled on its own runs its own code and calls the functions of other
modules by their symbols. In the module's open semantics such a call is one step that runs the
callee's meaning. The open driver in `Lent/OpenDrive` relates the module's selected code to a run
of the open semantics one step at a time, matching a call of an import by the call block, the
callee and the result moves, as `callSymAt_at` proves, and every other step by the backend's cases
for one Lin step. This module states what that driver assumes of the module, `OpenHyp`, what it
assumes of each state of the open run, `OInv`, and the stack bound `OSp` it keeps.

The open run is related to the machine's state up to locations that are dead at the running
position, and each related pair sits in the module's machine run from its entry state, whose
counted calls give Lin's stack oracle. A call of an import reads the argument words of the
locations live at the import's entry, so two states related in that way make the same call and are
related after it (`argWords_live`). The machine run counts the call of an import once, because the
import's run executes none of the module's own code (`importQuiet`, in CallSym).

Theorem map. `rc_match_with` is the backend's step of one Lin instruction with a property of its
machine steps carried along. Every machine state before the run's end runs the module's own code or
lies outside the addresses `avoid` marks: the bottom return runs within its block
(`Laws.run_botRet_own`) and the entry sequence of an outside caller's call within the start of the
function's code (`ext_begin_own`). `ostep_withOracle` and `push_sep_withOracle` move an open step and
a push to another stack oracle.
-/

namespace Millipede.Sel.AbiOps

variable {A : Asm.Arch} {O : Ops A} {AO : AbiOps A O} {abi : Abi A.isa} {C : Conv A}
  {D : Selector A} {P : Lin.Prog} {cnt : Nat → Nat → Lin.Fn → Lin.Instr → Nat}
  {cnt' : Lin.Prog → Lin.Fn → Lin.Instr → Nat} {AP : Asm.Prog A} {symTab : String → Option UInt64}
  {lo N : Nat}

/-- The return of the bottom activation to a caller outside the program, as `Laws.run_botRet`
states it, runs the program's own code at every state before its end when the return tail runs
within its code (`OwnLaws`). The return block lies in the running function's code, so
`ownBefore_of_block` turns the leg's states within the block into own call sites. -/
theorem Laws.run_botRet_own (hL : AO.Laws abi C D P cnt) (hO : O.Laws abi C D cnt')
    (hE : O.ExtLaws abi C D cnt') (hown : AO.OwnLaws abi C D P) {asm : Asm.Assembler A}
    (hl : asm.Laws) (hil : A.isa.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf) {g : Nat}
    {ra : UInt64} {regs : Nat → UInt64} (hbot : C.bot = .ext g ra regs) {oracle : Oracle}
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) (hst : s.stack = [])
    (hi : fn.code[s.pc]? = some .ret) (hraOk : ∀ t : MState A.isa.Regs, A.isa.pc t.regs = ra → O.Ok t)
    (cy : Nat) :
    ∃ n t, LegE abi oracle (SpFrom lo N j) NoCall m cy n t ∧ 0 < n ∧ n ≤ cnt s.fn s.pc fn .ret ∧
      A.isa.pc t.regs = ra ∧ A.isa.sp t.regs = wa lo N ∧ t.mem = m.mem ∧ t.world = m.world ∧
      (∀ i, i < fn.ret.length →
        O.get t.regs (AO.resR i) = (fn.ret.map (Flat.Operand.eval s.frame)).getD i 0) ∧
      (∀ x, x < C.k → O.get t.regs (O.preg x) = regs x) ∧ C.tailOut lo m.mem j fn t.regs ∧
      C.botKeep lo m.mem j fn regs ∧ C.regOk symTab t.regs ∧
      OwnBefore abi P AP symTab oracle m cy n := by
  -- the selected return block is `rl` and the tail; `run_retBlock` runs it within its code
  obtain ⟨b, hC⟩ := ctx_of hl hsel hwf hM hi
  obtain ⟨dd, hsi, _⟩ := hC.instr
  rw [hL.sel_ret _ _ _ hM.hfn] at hsi
  simp only [retBlock] at hsi
  split at hsi
  · cases hsi
  rename_i rl hrl
  simp only [Except.ok.injEq, Prod.mk.injEq] at hsi
  obtain ⟨rfl, rfl⟩ := hsi
  have hF := hM.frames
  rw [hst] at hF
  have hB := hF.2.2.1
  unfold BotOk at hB
  rw [hbot] at hB
  obtain ⟨hjN, hlra, hret, hregs, hkeep⟩ := hB
  rw [calleeFn_eq hM.hfn] at hjN hlra hkeep hregs
  simp only [retVal, calleeFn_eq hM.hfn, hlra, Bool.false_eq_true, ite_false] at hret
  obtain ⟨t, L, hin, hpc, hsp, hmem, hw, hres, hcv, hT, hB'⟩ :=
    hL.run_retBlock hO hE hl hil hM hC.sel.ok hC.fwf.1 hrl (by omega) hC.code
      (fun t h => hraOk t (by rw [h, hlra]; simpa using hret)) cy
  refine ⟨_, t, L, ?_, ?_, by rw [hpc, hlra]; simpa using hret, by rw [hsp, hjN], hmem, hw,
    hres, fun x hx => by rw [hcv x hx, ← hregs x hx], hT, hkeep, hB',
    ownBefore_of_block hM hC.blk (hin hown)⟩
  · have := List.length_pos_iff.2 (hL.tail_ne (AO.record P s.fn) (C.fw fn) (C.saveB fn) (saveList C P s.fn))
    omega
  · have := hL.cnt_ret s.fn s.pc fn rl 0 hM.hfn hrl
    simp only [List.length_append] at this ⊢
    omega

end Millipede.Sel.AbiOps

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-! ## Calls of imports up to dead locations -/

/-- Lin words that agree on the locations live at the entry of function `g` give the same
contract argument words to a callee of signature `sg`, when the location of each argument word
that `sg` reads is live there. -/
theorem argWords_live {k g : Nat} {lvo : Option RegAlloc.LiveSets} {sg : Sig}
    (hlive : ∀ j, j < sg.args → sg.reads j = true →
      RegAlloc.Live.liveIn lvo g 0 (k + Compile.x64Args.getD j 0) = true)
    {vs vs' : List UInt64} (hv : ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → vs.getD x 0 = vs'.getD x 0) :
    argWords k sg vs = argWords k sg vs' := by
  simp only [argWords]
  refine List.map_congr_left fun j hj => ?_
  split
  · exact hv _ (hlive j (List.mem_range.1 hj) ‹_›)
  · rfl

/-- The import of an export reads only the argument words of the locations live at the entry of
function `g` when the location of each argument word that the export reads is live there. -/
theorem Export.imp_readsLive {k g : Nat} {lvo : Option RegAlloc.LiveSets} {e : Export}
    (hlive : ∀ j, j < e.sig.args → e.sig.reads j = true →
      RegAlloc.Live.liveIn lvo g 0 (k + Compile.x64Args.getD j 0) = true) :
    (e.imp k).ReadsLive lvo g := by
  intro oracle vs vs' hv h w
  simp [Export.imp, argWords_live hlive hv]

/-! ## The driver -/

section Driver
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
  {bt : Sel.Bottom} {avoid : UInt64 → Bool}

/-- The x64 convention below the bottom activation `bt`, with the live sets `lf`. -/
abbrev oC (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (bt : Sel.Bottom) :
    Sel.Conv Millipede.X64.arch :=
  Millipede.X64.conv k c mb {} bt lf

/-- The function of the bottom activation `bt` of `P`: `main`, or the function an outside caller
entered. -/
def botRoot (P : Lin.Prog) : Sel.Bottom → Nat
  | .main => P.main
  | .ext g _ _ => g

@[simp] theorem root_oC {k c : Nat} {mb : Sel.Flags} {lf : RegAlloc.LiveFn} {bt : Sel.Bottom}
    {P : Lin.Prog} : (oC k c mb lf bt).root P = botRoot P bt := by
  cases bt <;> rfl

/-- The open stack bound of function `g` of `P` with the imports `es`. -/
abbrev openBound (k c : Nat) (P : Lin.Prog) (es : List Export) (g : Nat) : Nat :=
  (needsOpen (Millipede.X64.frameModel.words k c) (es.map (Export.imp k)) P).getD g 0

/-- What the open run of a selected module below the bottom activation `bt` needs (evidence). The
bottom activation runs function `botRoot P bt`: `main` when the loader started the program, or the
function an outside caller entered. The selection, the budget and the imports are those of
`CallSymAt.At` and of the backend's cases, the import's certified entry potential pays for
the moves of its returned words and for the part of its bound that is not its clock, the stack
region has room for the open bound and for the bottom function's Lin need, the top of the stack
region is aligned to 16 bytes, every callee that makes a call returns, and the bottom function
returns exactly when an outside caller entered it. -/
structure OpenHyp (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (es : List Export) (costModel : CostModel) (Ct : Sel.Cert) (bt : Sel.Bottom) (avoid : UInt64 → Bool) :
    Prop where
  /-- the register counts are within x64's -/
  kc : Millipede.X64.KC k c
  /-- `A` is the selection of `P` with the live sets `lf` -/
  sel : Millipede.X64.SelectedWith k c mb lf P A
  /-- `P` is well formed -/
  wf : P.Wf
  /-- every certified position passes its local budget check; the run starts at `g`'s entry, so
  the check of `main`'s entry is not needed -/
  budget : Sel.funsOk ((Millipede.X64.counts k c mb (lf.live P)).ins P) (RegAlloc.retLen P) costModel Ct 0
    P.funs = true
  /-- the context survives the machine's own steps -/
  stable : Stable Ctx
  /-- each import can stand for its function -/
  imps : ∀ g' e, es[g']? = some e → ImpOk P lf symTab Ctx lo k g' e
  /-- the code at the symbol that a call of each import names meets the import's contract, and its
  run executes none of the module's own code and no address that `avoid` marks -/
  quiet : ∀ g' e, es[g']? = some e → ∀ a, symTab (Sel.fnSym g') = some a →
    QuietAt a Ctx (fun t => avoid t.regs.rip || Sel.ownSite P A symTab t.regs.rip) e
  /-- the certificate at an import's entry pays for the moves of its returned words after the
  call and for the part `over` of its bound beyond the entry sequence and save stores that the
  call's count includes: the potential that a compiled export's signature records covers its
  entry potential and the moves of its returned words -/
  cert : ∀ g' e v, es[g']? = some e → Ct g' 0 = some v →
    (Sel.CallOps.resFuel e.sig.rets : Int) + e.over ≤ Millipede.X64.fpEntry.length + 1 + min k (Sel.calleeFrame P g') + v + e.sig.rets
  /-- the stack region has room for the open bound -/
  room : openBound k c P es (botRoot P bt) ≤ 8 * N
  /-- the bottom function's Lin need, with each import counted as its stub, is within the open
  bound -/
  need : (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD (botRoot P bt) 0 ≤
    openBound k c P es (botRoot P bt)
  /-- the top of the stack region is aligned to 16 bytes -/
  top : (lo + 8 * N) % 16 = 0
  /-- every callee that makes a call returns -/
  callees : Millipede.X64.CalleesReturn P
  /-- the bottom function returns exactly when an outside caller entered it -/
  bot : Millipede.X64.BotParity P bt
  /-- the bottom function is a function of the module, not an import -/
  own : es.length ≤ botRoot P bt
  /-- every function of the module has code, as every function the compiler lowers does; only
  the imports' stubs have none -/
  code : ∀ g', es.length ≤ g' → Sel.HasCode P g'
  /-- every own function with code selects to code of positive size -/
  size : Sel.CodeSized P A
  /-- every function without code has no data, as the stubs of a module's imports have none -/
  stubData : ∀ (g' : Nat) (gf : Lin.Fn), P.funs[g']? = some gf → gf.code = [] → gf.data = 0

/-- Every call of an import at Lin state `s` lends bytes that lie in blocks of `s` (`LentIn`). -/
def ImpLentIn (k : Nat) (P : Lin.Prog) (es : List Export) (s : Lin.State) : Prop :=
  ∀ fn g args d e, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
    LentIn e (argWords k e.sig (args.map (Flat.Operand.eval s.frame))) s.blocks.live s.blocks.lent

/-- Every call of an import at a Lin state lends bytes in the state's blocks (`ImpLentIn`) when the
open semantics' call of the import's meaning lends them there (`LendsAt`). -/
theorem LendsAt.impLentIn {k : Nat} {P : Lin.Prog} {es : List Export} {s : Lin.State}
    (h : LendsAt P (es.map (Export.imp k)) s) : ImpLentIn k P es s := by
  intro fn g args d e hf hc he
  have hi : impAt P (es.map (Export.imp k)) s = some (e.imp k, args, d) := by
    simp [impAt, hf, hc, List.getElem?_map, he]
  exact (h _ _ _ hi).lentIn

/-- What every state of the open run gives a call of an import under oracle `oracle`: its stack with
the import's stack is within the open bound, and a call in a running world lends bytes that lie in
blocks and meets the import's precondition. -/
def OInv (k c : Nat) (P : Lin.Prog) (es : List Export) (g : Nat) (oracle : Oracle)
    (s : Lin.State) : Prop :=
  odepth (Millipede.X64.frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es g ∧
  (s.world.halted = false → ImpLentIn k P es s) ∧
  ∀ im args d, s.world.halted = false → impAt P (es.map (Export.imp k)) s = some (im, args, d) →
    im.pre oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world

/-- The machine's stack pointer is within the open bound of `g` below the top of the stack region.
-/
def OSp (k c : Nat) (P : Lin.Prog) (es : List Export) (g lo N : Nat) (x : MState Regs) : Prop :=
  (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ openBound k c P es g

theorem retLen_of {P : Lin.Prog} {g : Nat} {gf : Lin.Fn} (h : P.funs[g]? = some gf) :
    RegAlloc.retLen P g = gf.ret.length := by
  simp [RegAlloc.retLen, h]

/-- A machine state runs the code of one of the module's own functions or has its `rip` outside the
addresses that `avoid` marks. -/
abbrev OwnOr (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64)
    (avoid : UInt64 → Bool) (x : MState Regs) : Prop :=
  Sel.ownSite P A symTab x.regs.rip = true ∨ avoid x.regs.rip = false

/-- At a state where the open semantics calls no import, a call of the module calls one of the
module's own functions, which has code. -/
theorem OpenHyp.callsCode (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {s : Lin.State}
    (h : impAt P (es.map (Export.imp k)) s = none) : Sel.CallsCode P s := by
  intro fn g' args d hf hi
  refine H.code g' (Nat.not_lt.1 fun hlt => ?_)
  simp [impAt, hf, hi, List.getElem?_map, List.getElem?_eq_getElem hlt] at h

open Millipede.X64 in
/-- A machine state within the stack bound of the backend's package is within the open bound. -/
theorem OpenHyp.osp (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) :
    ∀ x : State, Sel.SpBound (oC k c mb lf bt) P lo N x → OSp k c P es (botRoot P bt) lo N x :=
  fun x hx => by
    have h1 : (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
        (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 + 0 := hx
    have := H.need
    show _ ≤ _; omega

open Millipede.X64 in
/-- `Sel.rc_match_of` for a step whose `n` machine steps also satisfy `E n`: the matched run is the
step's own, so it satisfies `E` too. -/
theorem rc_match_with {S : Sel.SimPkg (A := arch) linux P} {Nc : Sel.Cert} {cy : Nat}
    {costModel : CostModel} (E : Nat → Prop)
    (hrun : ∀ oracle m₀ s t, S.Match oracle m₀ s t → s.world.halted = false ∧ t.1.world = s.world)
    (hb : Sel.funsOk (S.counts.ins P) (RegAlloc.retLen P) costModel Nc 0 P.funs = true)
    {oracle : Oracle} {m₀ : State} {s s' : Lin.State} {m : State} (hM : S.Match oracle m₀ s (m, cy))
    (hp : Sel.PotOk P Nc s) (hs : Lin.step costModel P oracle s = some s')
    (hstep : ∃ n m', M.run oracle (m, cy) n = some (m', cy + n) ∧
      (S.Match oracle m₀ s' (m', cy + n) ∨ (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧ Sel.RunAll linux oracle S.SpOk (m, cy) n ∧
      (∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ S.counts.ins P s.fn s.pc fn ins) ∧ E n) :
    ∃ n t' q', M.run oracle (m, cy) n = some t' ∧ Sel.RcRun S Nc oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ cy + Sel.pot P Nc s + s'.clock ∧
      Sel.RunAll linux oracle S.SpOk (m, cy) n ∧ (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧ E n := by
  obtain ⟨n, m', hrun', hout, hn0, hall, hcnt, hE⟩ := hstep
  have hh := (hrun _ _ _ _ hM).1
  obtain ⟨fn, hf⟩ : ∃ fn, P.funs[s.fn]? = some fn := by
    cases h : P.funs[s.fn]? with
    | none => simp [Lin.step, hh, h] at hs
    | some fn => exact ⟨fn, rfl⟩
  obtain ⟨ins, hi, -, he⟩ := Sel.step_fetch_inv hh hf hs
  have hn : (n : Int) ≤ S.counts.ins P s.fn s.pc fn ins := by exact_mod_cast hcnt fn ins hf hi
  obtain ⟨hhalt, hrunning⟩ := Sel.pot_step hb hh hf hi hp he
  rcases hout with hM' | ⟨hh', hw'⟩
  · obtain ⟨hp', hle⟩ := hrunning (hrun _ _ _ _ hM').1
    exact ⟨n, (m', cy + n), Sel.pot P Nc s', hrun', Or.inl ⟨hM', hp', rfl⟩, by push_cast; omega,
      hall, hn0, hE⟩
  · have hle := hhalt hh'
    exact ⟨n, (m', cy + n), 0, hrun', Or.inr ⟨hh', hw', rfl⟩, by push_cast; omega, hall, hn0, hE⟩

open Millipede.X64 in
/-- The symbol of each import lies outside the module's own code, because the import's quiet run
starts there. -/
theorem OpenHyp.impSite (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (m : State) (g : Nat) (e : Export) (he : es[g]? = some e) (a : UInt64)
    (ha : symTab (Sel.fnSym g) = some a) : Sel.ownSite P A symTab a = false := by
  have h := (H.quiet g e he a ha).2.1 { m with regs := { m.regs with rip := a } } rfl
  exact (Bool.or_eq_false_iff.1 h).2

open Millipede.X64 Sel in
/-- The entry sequence of function `g`, entered by an outside caller from an `ExtEntry` state, runs
`g`'s own code at every state before its end, because the sequence lies at the start of `g`'s
code and `run_entryIs` keeps each of its states within its bytes. -/
theorem ext_begin_own (hsel : SelectedWith k c mb lf P A) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hcode : fn.code ≠ [])
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {oracle : Oracle}
    {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) :
    OwnBefore linux P A symTab oracle m₀ 0
      ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) := by
  -- `g`'s selected code at `rip`, its entry first
  obtain ⟨-, -, -, hk, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨f, hf, hsf⟩ := hk g fn hg
  obtain ⟨a, ha', hentry, _⟩ := Sel.fn_code asmLaws hE.loaded (List.mem_of_getElem? hf)
    (by rw [hsf.name]; exact hE.pc)
  rw [hsf.name, hE.pc] at ha'; cases ha'
  obtain ⟨⟨hok, -⟩, -⟩ := fnOk_iff.1 hsf.ok
  have hsym : symTab f.name = some m₀.regs.rip := by rw [hsf.name]; exact hE.pc
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  rw [hsf.entry, selector_entry _ _ _ hcode] at he
  obtain rfl := resolveAt_ops_inv he
  -- the entry's bytes are a prefix of `g`'s code
  have hsize : ∀ off, off < ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).flatMap encode).length →
      ownSite P A symTab (m₀.regs.rip + UInt64.ofNat off) = true := fun off hoff =>
    ownSite_of_code hg hf hsym (by
      rw [Asm.Fn.code, Asm.seqSize_append, hsf.entry, selector_entry _ _ _ hcode, seqSize_ops]
      omega)
  -- the frame's word count fits the window and a 32-bit immediate
  have := Sel.frameW_le k c fn.frame
  have hWle : abiW k c fn ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := abiW_le k c fn
  have hroom : abiW k c fn + 2 ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P g
    rw [frameBytes_eq hg] at h1
    omega
  have htop := hE.region.top
  -- every state of the entry before its end lies within the entry's code
  obtain ⟨_, L, -⟩ := run_entryIs (oracle := oracle) (cy := 0) (j := N - (abiW k c fn + 2))
    (fun x hx => by
      rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
      exact (save_bound (bt := .main) (lf := lf) hg hx).2)
    (by rw [hE.sp]; congr 1; omega) (by omega) (by omega) hecode hE.region hE.wx hE.running
  refine L.quiet.mono fun x hx => ?_
  obtain ⟨off, hoff, hx⟩ := hx.2
  show ownSite P A symTab x.regs.rip = true
  rw [show x.regs.rip = _ from hx]; exact hsize off hoff

/-! ## The open run under a changed stack oracle -/

/-- How one step of the open run from `s` to `s'` relates to the step from `s` under another stack
oracle `O`, which reaches `s''` (evidence). The step keeps the oracle and counts at most one call, a
halted state stutters, and the step under `O` counts as many calls and reaches the same world. When
the step counts a call into a running world and `O` agrees with the oracle at the count before it,
or otherwise, the step under `O` reaches `s'` under `O`; a call of an import reads no fill. -/
structure OStepUnder (O : StackOracle) (s s' s'' : Lin.State) : Prop where
  /-- the step keeps the stack oracle -/
  oracle : s'.blocks.oracle = s.blocks.oracle
  /-- the call count does not decrease -/
  calls_le : s.blocks.calls ≤ s'.blocks.calls
  /-- the step counts at most one call -/
  calls_succ : s'.blocks.calls ≤ s.blocks.calls + 1
  /-- a halted state stutters -/
  halted : s.world.halted = true → s' = s
  /-- the step under `O` counts as many calls -/
  calls_under : s''.blocks.calls = s'.blocks.calls
  /-- the step under `O` reaches the same world -/
  world_under : s''.world = s'.world
  /-- under an oracle that agrees at a counted call into a running world the step reaches `s'` with
  the oracle replaced -/
  agree : (s.blocks.calls < s'.blocks.calls → s'.world.halted = false →
    O s.blocks.calls = s.blocks.oracle s.blocks.calls) → s'' = Millipede.X64.withOracle O s'

/-- A step of the open run reads the stack oracle only at a call of an own function, which keeps
the world, so it succeeds under any other oracle as `OStepUnder` says. A call of an import counts a
call without reading the oracle, and every other step is Lin's (`step_withOracle`). -/
theorem ostep_withOracle {I : ImpMap} {oracle : Oracle} {s s' : Lin.State}
    (h : ostep costModel P I oracle s = some s') (O : StackOracle) :
    ∃ s'', ostep costModel P I oracle (Millipede.X64.withOracle O s) = some s'' ∧ OStepUnder O s s' s'' := by
  have himp : impAt P I (Millipede.X64.withOracle O s) = impAt P I s := rfl
  unfold ostep at h ⊢
  rw [himp, show (Millipede.X64.withOracle O s).world = s.world from rfl]
  by_cases hw : s.world.halted = true
  · simp only [hw, ite_true, Option.some.injEq] at h ⊢; subst h
    exact ⟨_, rfl, rfl, Nat.le_refl _, Nat.le_succ _, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
  cases hi : impAt P I s with
  | some x =>
    obtain ⟨im, args, d⟩ := x
    simp only [hi, Option.some.injEq] at h ⊢; subst h
    exact ⟨_, rfl, rfl, Nat.le_succ _, Nat.le_refl _, fun h => absurd h hw, rfl, rfl, fun _ => rfl⟩
  | none =>
    simp only [hi] at h ⊢
    obtain ⟨s'', hs'', hU⟩ := Millipede.X64.step_withOracle h O
    refine ⟨s'', hs'', hU.oracle, hU.calls_le, hU.calls_succ, fun h => absurd h hw, hU.calls_under,
      hU.world_under, fun hO => hU.agree fun hlt => hO hlt ?_⟩
    obtain ⟨hr, hw'⟩ := hU.call_running hlt
    rw [hw']; exact hr

/-- Lin's push of a block keeps the blocks apart under the stack oracle of the blocks `b` when it
does under an oracle `O` that agrees with `b`'s at the next call's count, because the push reads the
oracle only there. -/
theorem push_sep_withOracle {b : Blocks} {O : StackOracle} {own : Nat}
    (hO : O b.calls = b.oracle b.calls) (h : ({ b with oracle := O }.push own).Sep) :
    (b.push own).Sep := by
  have hr : ({ b with oracle := O }.push own).reach = (b.push own).reach := by
    simp [Blocks.push, Blocks.reach, Blocks.live, Blocks.calleeBase, hO]
  unfold Blocks.Sep at h ⊢
  rw [← hr]; exact h

end Driver

end Millipede.Comp.X64
