module

public import Millipede.Link.CallSym
public import Millipede.Link.OpenDet
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# The run of a module's selected code under its open semantics

A function of a module compiled on its own runs its own code and calls the functions of other
modules by their symbols. In the module's open semantics such a call is one step that runs the
callee's meaning. This module runs the selected code of the module, entered by an outside caller,
along a run of the open semantics: a call of an import is matched by the call block, the callee and
the result moves, as `callSymAt` proves, and every other step by the backend's cases for
one Lin step. The run ends at the caller's return address when the open run returns from the
function the caller entered, or in a halted world when the open run halts.

The open run is related to the machine's state up to locations that are dead at the running
position, and each related pair sits in the module's machine run from its entry state, whose
counted calls give Lin's stack oracle. A call of an import reads the argument words of the
locations live at the import's entry, so two states related in that way make the same call and are
related after it. The machine run counts the call of an import once, because the import's run
executes none of the module's own code (`importQuiet`, in CallSym).

Theorem map. `orc_imp` (a call of an import, from `callSymAt`) and the backend's cases
(`extPkg_step`) give `orc_step`, one open step; `orcRun_all` iterates it along an open run and
`openRunAt` reads off that every running state of the run sits in the machine run; `orun_ext` runs
on to the caller's return address or a halted world, and `ocall_ext` puts the entry sequence of an
outside caller's call (`ocall_begin`) in front of it. Each of them also gives that every machine
state before the run's end runs the module's own code or lies outside the addresses `avoid` marks:
the open steps carry it, the bottom return runs within its block (`Laws.run_botRet_own`) and the
entry sequence within the start of the function's code (`ext_begin_own`). `ocall_ext_foot` adds the bytes outside the
stack window: it runs `ocall_ext` from the entry state with write permission kept only on the
window, whose machine run gives Lin a stack oracle of its own, and `ocall_narrow` shows by
`ostep_withOracle` and `ocall_runAt` that the open run under that oracle passes through the same
states. `orc_sep` reads off `orcRun_upto` that each state of the open run keeps its blocks apart
when the states before it satisfy `OInv`, `orc_hook` reads off `callSym_push` that at a call of an
import the push of any block within the import's stack keeps them apart too, whether or not the
call meets the import's precondition, and `ocall_sep` carries both to an outside caller's call
through `ocall_narrow`, which is how the machine's placement of the blocks meets the premise of an
export's contract.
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
      (∀ x, x < C.k → O.get t.regs (O.preg x) = regs x) ∧ C.regOk symTab t.regs ∧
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
  obtain ⟨hjN, hlra, hret, hregs⟩ := hB
  rw [calleeFn_eq hM.hfn] at hjN hlra
  simp only [retVal, calleeFn_eq hM.hfn, hlra, Bool.false_eq_true, ite_false] at hret
  obtain ⟨t, L, hin, hpc, hsp, hmem, hw, hres, hcv, hB'⟩ :=
    hL.run_retBlock hO hE hl hil hM hC.sel.ok hC.fwf.1 hrl (by omega) hC.code
      (fun t h => hraOk t (by rw [h, hlra]; simpa using hret)) cy
  refine ⟨_, t, L, ?_, ?_, by rw [hpc, hlra]; simpa using hret, by rw [hsp, hjN], hmem, hw,
    hres, fun x hx => by rw [hcv x hx, ← hregs x hx], hB', ownBefore_of_block hM hC.blk (hin hown)⟩
  · have := List.length_pos_iff.2 (hL.tail_ne (AO.record P s.fn) (C.fw fn) (saveList C P s.fn))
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
    (Sel.CallOps.resFuel e.sig.rets : Int) + e.over ≤ 1 + min k (Sel.calleeFrame P g') + v + e.sig.rets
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

/-- Every call of an import at Lin state `s` passes argument words whose owned bytes lie in live
blocks of `s`. -/
def OwnedLive (k : Nat) (P : Lin.Prog) (es : List Export) (s : Lin.State) : Prop :=
  ∀ fn g args d e, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g args d) → es[g]? = some e →
    ∀ y, e.sig.Owned (argWords k e.sig (args.map (Flat.Operand.eval s.frame))) y →
      ∃ blk ∈ s.blocks.live, Memory.InRange blk.base blk.size y

/-- What every state of the open run gives a call of an import under oracle `oracle`: its stack with
the import's stack is within the open bound, the bytes the import owns lie in live blocks, and a
call in a running world meets the import's precondition. -/
def OInv (k c : Nat) (P : Lin.Prog) (es : List Export) (g : Nat) (oracle : Oracle)
    (s : Lin.State) : Prop :=
  odepth (Millipede.X64.frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es g ∧
  OwnedLive k P es s ∧
  ∀ im args d, s.world.halted = false → impAt P (es.map (Export.imp k)) s = some (im, args, d) →
    im.pre oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world

/-- The machine's stack pointer is within the open bound of `g` below the top of the stack region.
-/
def OSp (k c : Nat) (P : Lin.Prog) (es : List Export) (g lo N : Nat) (x : MState Regs) : Prop :=
  (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ openBound k c P es g

/-- The relation of the open driver for the module's machine run from `m₀`: a running state related
to the machine's by `extPkg`, so sitting in that run, with its potential and a memory in the
context, or halted states with one world and potential 0. -/
def ORc (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (Ct : Sel.Cert) (bt : Sel.Bottom) (oracle : Oracle) (m₀ : MState Regs)
    (s : Lin.State) (t : Millipede.X64.M.State) (q : Int) : Prop :=
  ((Millipede.X64.extPkg k c mb P A symTab lo N bt lf).Match oracle m₀ s t ∧ Sel.PotOk P Ct s ∧
      q = Sel.pot P Ct s ∧ Ctx t.1.mem) ∨
    (s.world.halted = true ∧ t.1.world = s.world ∧ q = 0)

theorem retLen_of {P : Lin.Prog} {g : Nat} {gf : Lin.Fn} (h : P.funs[g]? = some gf) :
    RegAlloc.retLen P g = gf.ret.length := by
  simp [RegAlloc.retLen, h]

open Millipede.X64 in
/-- A running state related by `ORc` sits in the machine run from `m₀`, because the state that
`extPkg` relates it to has the same blocks and sits there. -/
theorem ORc.runAt {oracle : Oracle} {m₀ : State} {s : Lin.State} {t : M.State} {q : Int}
    (h : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q) (hs : s.world.halted = false) :
    Sel.RunAt linux (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀) s t := by
  rcases h with ⟨⟨⟨-, u, hu, hRA, -⟩, -⟩, -⟩ | ⟨hh, -⟩
  · have hb : u.blocks = s.blocks := ((oC k c mb lf bt).flex P).blocks hu
    exact ⟨hRA.state, by rw [← hb]; exact hRA.oracle, by rw [← hb]; exact hRA.calls⟩
  · rw [hs] at hh; cases hh

/-- A machine state runs the code of one of the module's own functions or has its `rip` outside the
addresses that `avoid` marks. -/
abbrev OwnOr (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64)
    (avoid : UInt64 → Bool) (x : MState Regs) : Prop :=
  Sel.ownSite P A symTab x.regs.rip = true ∨ avoid x.regs.rip = false

open Millipede.X64 in
/-- A call of an import from a related state is matched by the call block, the callee and the
result moves, to a state related to the open semantics' next state, and the machine clock plus the
potential grows by at most the advance of the Lin clock. -/
theorem orc_imp (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} {s s' : Lin.State} {m : State} (cy : Nat)
    (hM : (extPkg k c mb P A symTab lo N bt lf).Match oracle m₀ s (m, cy)) (hp : Sel.PotOk P Ct s)
    (hc : Ctx m.mem) (hinv : OInv k c P es (botRoot P bt) oracle s)
    {im : Imp} {args : List Flat.Operand} {d : Nat}
    (himp : impAt P (es.map (Export.imp k)) s = some (im, args, d))
    (hs : ostep costModel P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle (m, cy) n = some t' ∧ 0 < n ∧
      ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ cy + Sel.pot P Ct s + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) (m, cy) n ∧
      (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).state (cy + n) = some t' ∧
      s.blocks.calls < (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).entryCount (cy + n) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m, cy) n := by
  obtain ⟨⟨hd, u, hu, hRA, fn₀, f₀, a₀, j₀, hMu⟩, hH⟩ := hM
  obtain ⟨hfu, hpcu, hwu⟩ := ((oC k c mb lf bt).flex P).same hu
  have hbu : u.blocks = s.blocks := ((oC k c mb lf bt).flex P).blocks hu
  have hrun : s.world.halted = false := by rw [← hwu]; exact hMu.run
  obtain ⟨fn, g', hf, hi, hI⟩ := impAt_eq_some.1 himp
  obtain ⟨e, he, rfl⟩ : ∃ e, es[g']? = some e ∧ e.imp k = im := by
    simpa [List.getElem?_map] using hI
  simp only [ostep, hrun, Bool.false_eq_true, ite_false, himp, Option.some.injEq] at hs
  subst hs
  have hfn0 : P.funs[u.fn]? = some fn := by rw [hfu]; exact hf
  rw [hMu.hfn] at hfn0; cases hfn0
  have hiu : fn₀.code[u.pc]? = some (.call g' args d) := by rw [hpcu]; exact hi
  have hok := H.imps g' e he
  have hrd : (e.imp k).ReadsLive (lf.live P) g' := Export.imp_readsLive hok.reads
  obtain ⟨gf, hgf, hgfr⟩ := hok.rets
  have hrl : RegAlloc.retLen P g' = e.sig.rets := by rw [retLen_of hgf, hgfr]
  have hck : ∀ lv, lf.live P = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true :=
    fun lv h => lf.ok P lv h
  have hu' : RegAlloc.Live.R P (lf.live P) s u := hu
  -- the owned bytes, the precondition and the stack depth at `u`
  have hagree := args_flex hck hu' hf hi
  have hvals := argWords_live (k := k) hok.reads hagree
  have hown : ∀ y, e.sig.Owned (argWords k e.sig (args.map (Flat.Operand.eval u.frame))) y →
      ∃ blk ∈ u.blocks.live, Memory.InRange blk.base blk.size y := by
    rw [← hvals, hbu]; exact hinv.2.1 fn₀ g' args d e hf hi he
  obtain ⟨humem, -⟩ := R_mem hu'
  have hpre : (e.imp k).pre oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world := by
    have h := hinv.2.2 (e.imp k) args d hrun himp
    simp only [Export.imp] at h ⊢
    rw [← hvals, humem, hwu]; exact h
  have himpu : impAt P (es.map (Export.imp k)) u = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn₀, g', hMu.hfn, hiu, hI⟩
  have hdep : odepth (oC k c mb lf bt).frameModel P (es.map (Export.imp k)) u ≤
      (needsOpen (oC k c mb lf bt).frameModel (es.map (Export.imp k)) P).getD
        ((oC k c mb lf bt).root P) 0 := by
    have h := hinv.1
    simp only [odepth, himp, himpu] at h ⊢
    rw [depth_flex hu', root_oC]; exact h
  have hal := abi_align (bt := bt) H.top H.callees H.bot hMu (.inl ⟨_, g', args, d, hiu⟩)
  have hstepu : ostep costModel P (es.map (Export.imp k)) oracle u =
      some ((e.imp k).exec oracle args d u) := by
    simp only [ostep, hMu.run, Bool.false_eq_true, ite_false, himpu]
  obtain ⟨n, m', hrunm, hpos, hn, hout, hall, hstN, hcntN, hobN⟩ :=
    callSymAt k c mb P A symTab lo N Ctx es bt lf avoid H.kc H.stable H.sel H.wf (by rw [root_oC]; exact H.room) H.imps H.quiet H.size H.stubData
    oracle costModel m₀ u _ m cy fn₀ f₀ a₀ j₀ g' args d e hc hMu hRA hal hiu he hown hpre hdep hstepu
  have hmc := hrd oracle _ _ hagree s.mem s.world
  have hcost : (e.imp k).cost oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world =
      (e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world := by
    rw [humem, hwu, hmc.2.1]
  have hworld : ((e.imp k).exec oracle args d u).world =
      ((e.imp k).exec oracle args d s).world := by
    simp only [Imp.exec, humem, hwu, hmc.1]
  -- the budget check at the call
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hp.1
  have hb := Sel.funsOk_local H.budget s.fn fn₀ hf s.pc _ hi v hv
  simp only [Sel.instrOk] at hb
  split at hb
  rotate_left
  · cases hb
  rename_i ee w hee hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have hcert := H.cert g' e ee he hee
  have hfits := hok.fits.2
  have hsp0 := Sel.stackPot_nonneg s.fn s.stack hp.2
  have hpot : Sel.pot P Ct s = v + Sel.stackPot P Ct s.fn s.stack := by simp [Sel.pot, hv]
  rw [hfu, hpcu] at hn
  rw [hrl] at hb
  generalize hmk : min k (Sel.calleeFrame P g') = mk at hn hcert
  have hclk : ((e.imp k).exec oracle args d s).clock =
      s.clock + (e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world := rfl
  have hFr := run_frame n _ _ hrunm
  -- the push of the import's block and the counted entry, read at `u`, which has `s`'s blocks
  have hcntS : s.blocks.calls < (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).entryCount (cy + n) := by
    rw [← hbu]; exact hcntN
  rcases hout with ⟨⟨s'', hR'', hRA'', fn', f', a', j', hM''⟩, hlen⟩ | ⟨hh, hwm, hnh⟩
  · -- the import returned: the next state is related, and keeps Lin's heap outside the window
    have hR1 : RegAlloc.Live.R P (lf.live P)
        ((e.imp k).exec oracle args d s) ((e.imp k).exec oracle args d u) :=
      imp_flex hck hu' hf hi hrd oracle (by rw [hlen, hrl])
    have hheap : HeapOut lo N m₀ ((e.imp k).exec oracle args d s).mem := fun y hy => by
      have hno : ¬ e.sig.Owned (argWords k e.sig (args.map (Flat.Operand.eval s.frame))) y :=
        fun ho => by
          obtain ⟨blk, hblk, hr⟩ := hinv.2.1 fn₀ g' args d e hf hi he y ho
          have hw := reach_win_of hMu blk (by rw [hbu]; exact Blocks.mem_reach_of_live hblk)
          exact hy (inWin_of (by have := hMu.region.top; omega) hw (by simp [Lin.inDataN]) hr)
      simp only [Imp.exec, Export.imp]
      rw [hok.keeps _ _ _ _ _ hno]; exact hH y hy
    have hn' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
        (Sel.CallOps.resFuel e.sig.rets : Int) + ((e.imp k).cost oracle
          (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) + e.over - 1 := by
      rw [← hcost]; omega
    refine ⟨n, (m', cy + n), w + Sel.stackPot P Ct s.fn s.stack, hrunm, hpos,
      Or.inl ⟨⟨⟨hd, s'', ((oC k c mb lf bt).flex P).trans hR1 hR'', hRA'', fn', f', a', j', hM''⟩, hheap⟩,
        ⟨by simp [Imp.exec, hw], hp.2⟩, by simp [Sel.pot, Imp.exec, hw], H.stable _ _ hFr hc⟩,
      ?_, (hall.mono fun x hx => by rw [root_oC] at hx; exact hx), hstN, hcntS, hobN⟩
    rw [hpot, hclk]; push_cast; omega
  · -- the import halted
    refine ⟨n, (m', cy + n), 0, hrunm, hpos,
      Or.inr ⟨by rw [← hworld]; exact hh, by rw [hwm, hworld], rfl⟩, ?_,
      (hall.mono fun x hx => by rw [root_oC] at hx; exact hx), hstN, hcntS, hobN⟩
    rw [hfu, hpcu] at hnh
    have hnh' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
        ((e.imp k).cost oracle (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) +
          e.over - 1 := by
      have hn2 : n + (1 + mk) ≤ (counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) +
          (e.imp k).cost oracle (args.map (Flat.Operand.eval u.frame)) u.mem u.world + e.over := by
        rw [← hmk]; exact hnh
      rw [← hcost]; omega
    have hrf : (e.sig.rets : Int) ≤ Sel.CallOps.resFuel e.sig.rets := by
      simp only [Sel.CallOps.resFuel]; omega
    rw [hpot, hclk]; push_cast; omega

/-- Every state of the open run from the entry of an own function `g` satisfies `OInv` when the
module's own functions call only functions before them, every call of an import that the run
makes passes owned bytes that lie in live blocks, and every such call meets the import's
precondition. The first holds of a compiled module, whose functions call only imports and
functions compiled before them. -/
theorem oinv_of (hP : CallsDownOpen P (es.map (Export.imp k))) (hg : es.length ≤ g)
    {oracle : Oracle} {fr : Flat.Frame} {h : Flat.Heap} {w : World} {b : Blocks}
    (hown : ∀ n x, (osem costModel P (es.map (Export.imp k))).run oracle (linEntry g fr h w b) n = some x →
      OwnedLive k P es x)
    (hpre : CallsMeet costModel P (es.map (Export.imp k)) oracle (linEntry g fr h w b)) :
    ∀ n x, (osem costModel P (es.map (Export.imp k))).run oracle (linEntry g fr h w b) n = some x →
      OInv k c P es g oracle x :=
  fun n x hx => ⟨odepth_le costModel _ hP oracle (by simpa using hg) fr h w b n x hx, hown n x hx,
    fun im args d hw hi => hpre n x im args d hx hw hi⟩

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
      Sel.RunAll linux oracle S.SpOk (m, cy) n ∧ E n := by
  obtain ⟨n, m', hrun', hout, -, hall, hcnt, hE⟩ := hstep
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
      hall, hE⟩
  · have hle := hhalt hh'
    exact ⟨n, (m', cy + n), 0, hrun', Or.inr ⟨hh', hw', rfl⟩, by push_cast; omega, hall, hE⟩

open Millipede.X64 in
/-- `extPkg_step` with the backend's cases built to run own code: every machine state of the step
before its end is at a call site of the module (`Sel.Cases.step_own`). -/
theorem extPkg_stepOwn {costModel : CostModel} (hk : KC k c)
    (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hsize : Sel.CodeSized P A) (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) {oracle : Oracle}
    {m₀ : State} {s s' : Lin.State} {m : State} (cy : Nat)
    (hM : (extPkg k c mb P A symTab lo N bt lf).Match oracle m₀ s (m, cy))
    (hs : Lin.step costModel P oracle s = some s') (hcc : Sel.CallsCode P s) :
    ∃ n m', M.run oracle (m, cy) n = some (m', cy + n) ∧
      ((extPkg k c mb P A symTab lo N bt lf).Match oracle m₀ s' (m', cy + n) ∨
        (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → Sel.ticksAt P s' < Sel.ticksAt P s) ∧
      Sel.RunAll (A := arch) linux oracle (extPkg k c mb P A symTab lo N bt lf).SpOk (m, cy) n ∧
      (∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ (extPkg k c mb P A symTab lo N bt lf).counts.ins P s.fn s.pc fn ins) ∧
      Sel.OwnBefore linux P A symTab oracle m cy n := by
  obtain ⟨⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩, hH⟩ := hM
  obtain ⟨n, m', h1, h2, h3, h4, h5, h6⟩ :=
    Sel.Cases.step_own asmLaws hsel.sel hwf
      (casesP hk platOk_linux hsel hwf (by simpa using hB) true fun _ => ⟨rfl, rfl⟩)
      oracle costModel s s' m cy trivial u hR fn f a j hMa hRA (Sel.ownFill_ok (abi := linux) hd hsize) hs hcc
  refine ⟨n, m', h1, ?_, h3, h4, h5, h6⟩
  rcases h2 with ⟨u', hR', hRA', fn', f', a', j', hM'⟩ | h
  · -- the step writes Lin's heap only inside the blocks before and after it
    refine Or.inl ⟨⟨hd, u', hR', hRA', fn', f', a', j', hM'⟩, fun y hy => ?_⟩
    obtain ⟨hfn, hpc, -⟩ := ((conv k c mb {} bt lf).flex P).same hR
    have hb := ((conv k c mb {} bt lf).flex P).blocks hR
    have hb' := ((conv k c mb {} bt lf).flex P).blocks hR'
    rw [step_heapOut (lo := lo) (N := N) (by have := hMa.region.top; omega) hs
      (fun fn₁ _ _ _ _ _ hf hi => by
        rw [← hfn] at hf; rw [hMa.hfn] at hf; cases hf
        rw [← hpc] at hi; exact extShape_of hk hsel hwf hMa hB hi)
      (hb ▸ reach_win_of hMa) (hb' ▸ reach_win_of hM') y hy]
    exact hH y hy
  · exact Or.inr h

open Millipede.X64 in
/-- One step of the open run from states related by `ORc`, where the Lin state satisfies `OInv`
and the machine's stack pointer is within the open bound, is matched by machine steps to states
related by `ORc`. The machine clock plus the potential grows by at most the advance of the Lin
clock, and every machine state of the steps is within the open bound. -/
theorem orc_step (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} {s s' : Lin.State} {t : M.State} {q : Int}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q)
    (hsp : OSp k c P es (botRoot P bt) lo N t.1) (hinv : OInv k c P es (botRoot P bt) oracle s)
    (hs : ostep costModel P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle t n = some t' ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t n ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) t n := by
  obtain ⟨m, cy⟩ := t
  rcases hR with ⟨hM, hp, rfl, hc⟩ | ⟨hh, hw, hq⟩
  · have hrun := (Sel.pkg_run _ _ _ _ hM.1).1
    cases himp : impAt P (es.map (Export.imp k)) s with
    | some x =>
      obtain ⟨im, args, d⟩ := x
      obtain ⟨n, t', q', h1, -, h2, h3, h4, -, -, h5⟩ := orc_imp H cy hM hp hc hinv himp hs
      exact ⟨n, t', q', h1, h2, h3, h4, h5⟩
    | none =>
      -- a step of the module's own code, by the backend's cases
      simp only [ostep, hrun, Bool.false_eq_true, ite_false, himp] at hs
      have hB : (conv k c mb {} bt lf).need P ≤ 8 * N := by
        show (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 ≤ 8 * N
        have := H.need; have := H.room; omega
      obtain ⟨n, t', q', hrun', hR', hle, hall, hown⟩ :=
        rc_match_with (S := extPkg k c mb P A symTab lo N bt lf)
          (Sel.OwnBefore linux P A symTab oracle m cy)
          (fun o m₀ s t h => Sel.pkg_run o m₀ s t h.1) H.budget hM hp hs
          (extPkg_stepOwn H.kc H.sel H.wf H.size hB cy hM hs (H.callsCode himp))
      refine ⟨n, t', q', hrun', ?_, hle, hall.mono fun x hx => H.osp x hx, hown.mono fun _ h => .inl h⟩
      rcases hR' with ⟨hM', hp', hq'⟩ | ⟨hh', hw', hq'⟩
      · exact Or.inl ⟨hM', hp', hq', H.stable _ _ (run_frame n _ _ hrun') hc⟩
      · exact Or.inr ⟨hh', hw', hq'⟩
  · have hs' : s' = s := by
      simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    subst hs'
    exact ⟨0, (m, cy), q, rfl, Or.inr ⟨hh, hw, hq⟩, by simp, Sel.RunAll.zero hsp,
      fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

open Millipede.X64 in
/-- `d` steps of the open run from states related by `ORc`, where every state of the open run
before step `d` satisfies `OInv`, are matched by machine steps to states related by `ORc`. The machine clock plus
the potential grows by at most the advance of the Lin clock, and every machine state of the run is
within the open bound. -/
theorem orcRun_upto (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} :
    ∀ (d : Nat) {s s' : Lin.State} {t : M.State} {q : Int},
      ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q → OSp k c P es (botRoot P bt) lo N t.1 →
      (∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s n = some x →
        OInv k c P es (botRoot P bt) oracle x) →
      (osem costModel P (es.map (Export.imp k))).run oracle s d = some s' →
      ∃ e t' q', M.run oracle t e = some t' ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
        (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
        Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t e ∧
        Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) t e
  | 0, s, s', t, q, hR, hsp, _, h => by
    cases h
    exact ⟨0, t, q, rfl, hR, by omega, Sel.RunAll.zero hsp, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | d + 1, s, s', t, q, hR, hsp, hinv, h => by
    obtain ⟨s₁, hs, hd⟩ := Sem.run_succ_some h
    obtain ⟨n, t₁, q₁, hrun₁, hR₁, hle₁, hall₁, hob₁⟩ := orc_step H hR hsp (hinv 0 s (by omega) rfl) hs
    obtain ⟨e, t', q', hrun', hR', hle', hall', hob'⟩ := orcRun_upto H d hR₁
      (hall₁ n (Nat.le_refl _) t₁ hrun₁)
      (fun n' x hn hx => hinv (n' + 1) x (by omega) (by rw [Sem.run_succ]; simp only [osem] at hs ⊢; rw [hs]; exact hx))
      hd
    exact ⟨n + e, t', q', by rw [Sem.run_add_of hrun₁]; exact hrun', hR', by omega,
      hall₁.add hrun₁ hall', hob₁.add hrun₁ hob'⟩

open Millipede.X64 in
/-- Every state of the open run from a running state related by `ORc` keeps its blocks apart when
every state before it satisfies `OInv`. The state is related by `ORc` (`orcRun_upto`): a running
state is related by `extPkg`, whose live blocks are nested in the stack window (`extPkg_sep`), and
a halted one has the live blocks of the state before it, because a step that halts, a call of an
import included, changes no block but the count of calls. -/
theorem orc_sep (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} {s₀ : Lin.State} {t₀ : M.State} {q₀ : Int}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1) (h0 : s₀.world.halted = false) :
    ∀ n s, (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s →
      (∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
        OInv k c P es (botRoot P bt) oracle x) → s.blocks.Sep := by
  intro n
  induction n with
  | zero =>
    intro s h _; cases h
    rcases hR with ⟨hM, -⟩ | ⟨hh, -⟩
    · exact extPkg_sep hM
    · rw [h0] at hh; cases hh
  | succ n ih =>
    intro s h hinv
    obtain ⟨-, t, q, -, hRs, -, -⟩ := orcRun_upto H (n + 1) hR hsp hinv h
    rcases hRs with ⟨hMs, -⟩ | ⟨hh, -⟩
    · exact extPkg_sep hMs
    -- the halted state has the live blocks of the state before it
    rw [Sem.run_add] at h
    obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s₂, hs, h0'⟩ := Sem.run_succ_some h₂
    cases h0'
    have ih₁ := ih s₁ h₁ (fun n' x hn hx => hinv n' x (by omega) hx)
    change ostep costModel P _ oracle s₁ = some _ at hs
    unfold ostep at hs
    cases hh₁ : s₁.world.halted
    · simp only [hh₁, Bool.false_eq_true, ite_false] at hs
      cases hi : impAt P (es.map (Export.imp k)) s₁ with
      | some x =>
        obtain ⟨im, args, d⟩ := x
        simp only [hi, Option.some.injEq] at hs; subst hs; exact ih₁
      | none => simp only [hi] at hs; rw [Lin.step_halt_blocks hs hh₁ hh]; exact ih₁
    · simp only [hh₁, ite_true, Option.some.injEq] at hs; subst hs; exact ih₁

open Millipede.X64 in
/-- `orcRun_upto` for an open run every state of which satisfies `OInv`. -/
theorem orcRun_all (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} (d : Nat) {s s' : Lin.State} {t : M.State} {q : Int}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q) (hsp : OSp k c P es (botRoot P bt) lo N t.1)
    (hinv : ∀ n x, (osem costModel P (es.map (Export.imp k))).run oracle s n = some x →
      OInv k c P es (botRoot P bt) oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s d = some s') :
    ∃ e t' q', M.run oracle t e = some t' ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t e := by
  obtain ⟨e, t', q', h1, h2, h3, h4, -⟩ := orcRun_upto H d hR hsp (fun n x _ hx => hinv n x hx) hrun
  exact ⟨e, t', q', h1, h2, h3, h4⟩

open Millipede.X64 in
/-- The symbol of each import lies outside the module's own code, because the import's quiet run
starts there. -/
theorem OpenHyp.impSite (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid)
    (m : State) (g : Nat) (e : Export) (he : es[g]? = some e) (a : UInt64)
    (ha : symTab (Sel.fnSym g) = some a) : Sel.ownSite P A symTab a = false := by
  have h := (H.quiet g e he a ha).2.1 { m with regs := { m.regs with rip := a } } rfl
  exact (Bool.or_eq_false_iff.1 h).2

open Millipede.X64 in
/-- A running state of the open run from a running state related by `ORc` that calls an import keeps
its blocks apart after the push of any block no larger than the import's stack, and the module's
machine run passes the call's counted entry, when every state before it satisfies `OInv` and its
own stack with the import's is within the open bound; the call need not meet the import's
precondition. The state is related by `ORc` (`orcRun_upto`), and `callSym_push` reads both off the
call block. -/
theorem orc_hook (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} {s₀ s : Lin.State} {t₀ : M.State} {q₀ : Int} {n : Nat}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s)
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
      OInv k c P es (botRoot P bt) oracle x)
    (hdep : odepth (frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es (botRoot P bt))
    (hs : s.world.halted = false) {im : Imp} {args : List Flat.Operand} {d : Nat}
    (himp : impAt P (es.map (Export.imp k)) s = some (im, args, d)) :
    (∀ dr, dr ≤ im.stack → (s.blocks.push dr).Sep) ∧ ∃ e x,
      (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).state e = some x ∧
      s.blocks.calls < (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀).entryCount e := by
  obtain ⟨-, ⟨m, cy⟩, q, -, hRs, -, -⟩ := orcRun_upto H n hR hsp hinv hrun
  rcases hRs with ⟨⟨⟨-, u, hu, hRA, fn₀, f₀, a₀, j₀, hMu⟩, -⟩, -, -, -⟩ | ⟨hh, -⟩
  · -- the related state `u` has `s`'s blocks and calls the same import
    obtain ⟨hfu, hpcu, -⟩ := ((oC k c mb lf bt).flex P).same hu
    have hbu : u.blocks = s.blocks := ((oC k c mb lf bt).flex P).blocks hu
    have hu' : RegAlloc.Live.R P (lf.live P) s u := hu
    obtain ⟨fn, g', hf, hi, hI⟩ := impAt_eq_some.1 himp
    obtain ⟨e, he, rfl⟩ : ∃ e, es[g']? = some e ∧ e.imp k = im := by
      simpa [List.getElem?_map] using hI
    have hfn0 : P.funs[u.fn]? = some fn := by rw [hfu]; exact hf
    rw [hMu.hfn] at hfn0; cases hfn0
    have hiu : fn₀.code[u.pc]? = some (.call g' args d) := by rw [hpcu]; exact hi
    have himpu : impAt P (es.map (Export.imp k)) u = some (e.imp k, args, d) :=
      impAt_eq_some.2 ⟨fn₀, g', hMu.hfn, hiu, hI⟩
    have hdepu : odepth (oC k c mb lf bt).frameModel P (es.map (Export.imp k)) u ≤
        (needsOpen (oC k c mb lf bt).frameModel (es.map (Export.imp k)) P).getD
          ((oC k c mb lf bt).root P) 0 := by
      simp only [odepth, himp, himpu] at hdep ⊢
      rw [depth_flex hu', root_oC]; exact hdep
    obtain ⟨hpush, e', x, hx, hlt⟩ := callSym_push H.kc H.sel H.wf (by rw [root_oC]; exact H.room)
      (H.impSite m) H.size H.stubData hMu hRA hiu he hdepu
    rw [hbu] at hpush hlt
    exact ⟨hpush, cy + e', x, hx, hlt⟩
  · rw [hs] at hh; cases hh

open Millipede.X64 in
/-- Along the open run of a selected module below the bottom activation `bt`, every running state
sits in the module's machine run from the entry state `m₀`, whose counted calls give Lin's stack
oracle, with a machine state related to it by `ORc`. A step of the module's own code keeps the
pair in the run by the backend's cases, and a call of an import advances Lin's count and the
machine run's count by one each, because the import's run executes none of the module's code. -/
theorem openRunAt (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt avoid) {oracle : Oracle}
    {m₀ : State} {s₀ s : Lin.State} {t₀ : M.State} {q₀ : Int} {n : Nat}
    (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s₀ t₀ q₀)
    (hsp : OSp k c P es (botRoot P bt) lo N t₀.1)
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n' = some x →
      OInv k c P es (botRoot P bt) oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some s) :
    ∃ t q, ORc k c mb P A symTab lo N lf Ctx Ct bt oracle m₀ s t q ∧
      (s.world.halted = false →
        Sel.RunAt linux (Sel.ownRun linux (oC k c mb lf bt) P A symTab oracle m₀) s t) := by
  obtain ⟨-, t, q, -, hR', -, -⟩ := orcRun_upto H n hR hsp hinv hrun
  exact ⟨t, q, hR', hR'.runAt⟩

open Millipede.X64 Sel in
/-- The selected code of a module under the standard convention, entered by an outside caller that
left return address `ra` and preserved registers `regs`, runs along the open run from a state
related by `extPkg` with a certified potential and a memory in the context, to the end of the open
run: to the caller's return address once the open run reaches `ret` with no activation suspended,
or to a halted world when it halts. Every state of the run is within the open bound, the machine
executes at most the open clock's advance plus the starting potential and eight, the most words a
function returns, and a running end keeps the start's bytes outside the stack window in its heap. -/
theorem orun_ext (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g ra regs) avoid)
    {oracle : Oracle} {m₀ m : State} {s₀ s : Lin.State} {d cy : Nat}
    (hM : (extPkg k c mb P A symTab lo N (.ext g ra regs) lf).Match oracle m₀ s₀ (m, cy))
    (hp : PotOk P Ct s₀) (hc : Ctx m.mem) (hsp : OSp k c P es g lo N m)
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle s₀ n = some x →
      OInv k c P es g oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + pot P Ct s₀ + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m, cy) e ∧
      ExtEndRegs k c mb P lo N g ra regs s t.1 ∧ (s.world.halted = false → HeapOut lo N m₀ s.mem) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m, cy) e := by
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁, hob₁⟩ :=
    orcRun_upto H d (Or.inl ⟨hM, hp, rfl, hc⟩) hsp hinv hrun
  rcases hR₁ with ⟨⟨⟨-, u, hu, -, fn, f, a, j, hMu⟩, hH⟩, hpu, rfl, -⟩ | ⟨hh, hw, rfl⟩
  · -- the open run returns from the function the caller entered
    have hrunning : s.world.halted = false := by
      obtain ⟨-, -, hw⟩ := ((oC k c mb lf (.ext g ra regs)).flex P).same hu
      rw [← hw]; exact hMu.run
    obtain ⟨fn', hst, hfn', hi⟩ := hend.resolve_left (by rw [hrunning]; decide)
    obtain ⟨hfu, hpcu, hstu, hmemu, hwu, -, hretu⟩ := flex_ret hu hfn' hi hst
    have hfnu : P.funs[u.fn]? = some fn' := by rw [hfu]; exact hfn'
    rw [hMu.hfn] at hfnu; cases hfnu
    have hiu : fn.code[u.pc]? = some .ret := by rw [hpcu]; exact hi
    obtain ⟨n, t, L, -, hn, hpc, hsp', hmem, hwt, hres, hregs, hro, hown⟩ :=
      (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main)).run_botRet_own
        (selOps_laws (lvo := lf.live P) (lf := lf) H.kc) (selOps_extP H.kc platOk_linux)
        abiOps_ownLaws asmLaws laws H.sel.sel H.wf rfl hMu hstu hiu (fun _ _ => trivial) c₁
    -- the return block's count is within the certified potential and the returned words
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpu.1
    have hok := Sel.funsOk_local H.budget u.fn fn hMu.hfn u.pc .ret hiu v
      (by rw [hfu, hpcu]; exact hv)
    simp only [Sel.instrOk, decide_eq_true_eq] at hok
    have hpot : Sel.pot P Ct s = v := by simp [Sel.pot, hv, hst, Sel.stackPot]
    have hret8 : fn.ret.length ≤ 8 := by
      have := (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main) (bt := .ext g ra regs)
        (lf := lf)).fnOk_ret fn (ctx_of asmLaws H.sel.sel H.wf hMu hiu).choose_spec.sel.ok
      simpa [abiOps, AbiOps.res] using this
    have hosp := H.osp
    refine ⟨e + n, (t, c₁ + n), by rw [Sem.run_add_of hrun₁]; exact L.run, ?_,
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => hosp x (spBound_of_match hMu h1 h2 h3)),
      ?_, fun _ => hH, hob₁.add hrun₁ (hown.mono fun _ h => .inl h)⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEndRegs, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h,
        by rw [← hfu]; exact hMu.hfn, hpc, hsp', by rw [hwt, hMu.world, hwu], fun i hi => ?_,
        fun y hy => ?_, ?_⟩
      · rw [← hretu]; exact hres i hi
      · by_cases hyk : y < k
        · rw [← loc_of_lt hyk]; exact hregs y hyk
        · exact hro y (by omega) hy
      · -- the return-address word is the bottom activation's return address
        have hbot := hMu.frames
        rw [hstu] at hbot
        obtain ⟨-, -, ⟨hjN, hlra, hra, -⟩, -⟩ := hbot
        simp only [retVal, hlra, Bool.false_eq_true, ite_false] at hra
        rw [hmem, ← hra]
        congr 1
        change j + (abiW k c (calleeFn P u.fn) + 1) = N at hjN
        change N - 1 = j + abiW k c (calleeFn P u.fn)
        omega
  · -- the open run halts
    refine ⟨e, (m₁, c₁), hrun₁, by have := hh; omega, hall₁, ?_, (fun h => by rw [hh] at h; cases h), hob₁⟩
    simp only [ExtEndRegs, hh, ite_true]
    exact hw

open Millipede.X64 Sel in
/-- The entry sequence of function `g`, entered by an outside caller from an `ExtEntry` state, runs
`g`'s own code at every state before its end. The sequence is the frame's `sub` and the save
stores, which lie at the start of `g`'s code: the `sub` is the entry state itself, at `g`'s symbol,
and the stores are straight-line code that runs within its bytes (`run_straight_pcIn`). -/
theorem ext_begin_own (hsel : SelectedWith k c mb lf P A) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hcode : fn.code ≠ [])
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {oracle : Oracle}
    {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) :
    OwnBefore linux P A symTab oracle m₀ 0
      ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) := by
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
  rw [List.flatMap_append] at hecode
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode
  -- the entry's bytes are a prefix of `g`'s code
  have hsize : ∀ off, off < (((entrySub k c fn).flatMap encode) ++
      ((Sel.abiSaveList k P fn).map fun x => Instr.store (slotMem x) (preg x)).flatMap encode).length →
      ownSite P A symTab (m₀.regs.rip + UInt64.ofNat off) = true := fun off hoff =>
    ownSite_of_code hg hf hsym (by
      rw [Asm.Fn.code, Asm.seqSize_append, hsf.entry, selector_entry _ _ _ hcode, seqSize_ops,
        List.flatMap_append]
      omega)
  -- the frame's word count fits the window and a 32-bit immediate
  have := Sel.frameW_le k c fn.frame
  obtain ⟨W, hW⟩ : ∃ W, abiW k c fn = W := ⟨_, rfl⟩
  have hWle : W ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := hW ▸ abiW_le k c fn
  have hroom : W + 1 ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P g
    rw [frameBytes_eq hg] at h1
    omega
  have htop := hE.region.top
  have h31 : 8 * W < 2 ^ 31 := by omega
  -- the `sub` leg, then the save stores
  obtain ⟨m₂, L1, hmem, hw, hsp, -, hrip2⟩ := run_subSp (oracle := oracle) (cy := 0)
    (j := N - (W + 1)) (hW ▸ entrySub_cases k c fn) (by rw [hE.sp]; congr 1; omega) h31 hcs hE.running
  obtain ⟨m₃, hr3, -⟩ := run_saveStores (oracle := oracle) (lo := lo) (N := N)
    (j := N - (W + 1)) (Sel.abiSaveList k P fn) m₂
    (fun x hx => by
      rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
      have := hW ▸ save_bound (bt := .main) (lf := lf) hg hx; exact ⟨by omega, by omega⟩)
    hsp (by rw [hmem]; exact hE.region) (by rw [hw]; exact hE.running)
  have hst : ∀ i ∈ (Sel.abiSaveList k P fn).map (fun x => Instr.store (slotMem x) (preg x)),
      i.branches = false ∧ i.keepsSp = true := fun i hi => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩
  have hin3 := run_straight_pcIn (oracle := oracle) (entrySub k c fn).length
    (by rw [hmem]; exact hE.wx) (by rw [hrip2, hmem]; exact hcr) hst hr3
  rw [List.length_map] at hin3
  -- the `sub` leg's states are its start, at `g`'s symbol
  have hin1 : OwnBefore linux P A symTab oracle m₀ 0 (entrySub k c fn).length := by
    intro i hi u hu
    rcases entrySub_cases k c fn with ⟨h0, -⟩ | h1
    · rw [h0] at hi; exact absurd hi (Nat.not_lt_zero _)
    · rw [h1] at hi
      obtain rfl : i = 0 := by simpa using hi
      cases hu
      show ownSite P A symTab m₀.regs.rip = true
      simpa using hsize 0 (by rw [h1]; simp only [List.flatMap_cons, List.length_append, encode, encW, List.length_cons]; omega)
  refine hin1.add (by rw [L1.run, Nat.zero_add]; rfl) (hin3.mono fun x ⟨off, hoff, hx⟩ => ?_)
  rw [hx, hrip2, UInt64.add_assoc, ← UInt64.ofNat_add]
  exact hsize _ (by simp only [List.length_append]; omega)

open Millipede.X64 Sel in
/-- An outside caller's call of function `g` from an `ExtEntry` state `m₀` whose memory is in the
context runs `g`'s entry sequence to a state related by `ORc` to Lin's entry `extLin`, with the
certified potential of `g`'s entry, within the open bound at every state. The entry sequence puts
Lin's entry in relation (`ext_begin`), and its stores keep the context. -/
theorem ocall_begin {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) :
    ∃ m₁, M.run oracle (m₀, 0) ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) =
        some (m₁, (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) ∧
      ORc k c mb P A symTab lo N lf Ctx Ct (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)))
        oracle m₀ (extLin k c mb lf P A symTab lo N g oracle m₀ fr)
        (m₁, (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) v ∧
      OSp k c P es g lo N m₁ ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0)
        ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) := by
  have hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N := by
    have := H.need; have := H.room; simp only [botRoot] at *; omega
  obtain ⟨m₁, hL, hall₀, hM⟩ := ext_begin H.sel (H.code g H.own) hg hB hE hfr (oracle := oracle)
  obtain ⟨-, _u, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1
  have hpot : pot P Ct (extLin k c mb lf P A symTab lo N g oracle m₀ fr) = v := by
    simp [pot, hv, stackPot]
  exact ⟨m₁, hL, hall₀.mono fun x hx => H.osp x hx,
    Or.inl ⟨hM, ⟨by simp [hv], trivial⟩, hpot.symm, H.stable _ _ (run_frame _ _ _ hL) hc⟩,
    H.osp _ (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp),
    (ext_begin_own H.sel hg (H.code g H.own fn hg) hB hE).mono fun _ h => .inl h⟩

open Millipede.X64 Sel in
/-- The selected code of a module under the standard convention, called by an outside caller at
function `g` from an `ExtEntry` state `m₀`, runs along the open run of `g` to its end, up to the
bytes outside the stack window. The open run starts from Lin's entry `extLin`: a frame that agrees
with the location registers on every location live at `g`'s entry, the bytes of memory, the world,
and `g`'s own block as the root with the stack oracle of the module's machine run from `m₀`. When
every state of that open run satisfies `OInv` and the run reaches `ret` with nothing suspended or
halts, the machine runs to the end that `ExtEndRegs` describes, with every state within the open
bound, within `g`'s entry sequence, its certified entry potential, the open clock and eight more
instructions, and a running end has the entry's bytes outside the window in its heap. The entry
sequence puts Lin's entry in relation (`ext_begin`) and `orun_ext` runs on from there. -/
theorem ocall_ext {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some x → OInv k c P es g oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m₀, 0) e = some t ∧
      (t.2 : Int) ≤ ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) e ∧
      ExtEndRegs k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (s.world.halted = false → HeapOut lo N m₀ s.mem) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0) e := by
  obtain ⟨m₁, hL, hall₀, hR, hsp1, hob₀⟩ := ocall_begin H hg hv hE hc hfr (oracle := oracle)
  rcases hR with ⟨hM, hp, hq, hc₁⟩ | ⟨hh, -⟩
  · obtain ⟨e, t, hr, hle, hall, hend', hheap, hob⟩ := orun_ext H hM hp hc₁ hsp1 hinv hrun hend
    refine ⟨_ + e, t, by rw [Sem.run_add_of hL]; exact hr, ?_, RunAll.add hall₀ hL hall, hend', hheap,
      hob₀.add hL hob⟩
    rw [← hq] at hle; push_cast at hle ⊢; omega
  · exact absurd hh (by rw [hE.running]; decide)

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

/-- `OInv` does not read the stack oracle. -/
theorem oinv_withOracle {g : Nat} {oracle : Oracle} {O : StackOracle} {s : Lin.State}
    (h : OInv k c P es g oracle s) : OInv k c P es g oracle (Millipede.X64.withOracle O s) := h

open Millipede.X64 Sel in
/-- Every running state of the open run of an outside caller's call of function `g` from an
`ExtEntry` state sits in the module's machine run from that state: the run reaches a state whose
count of entries is the state's count of calls. The entry sequence relates Lin's entry
(`ocall_begin`) and `openRunAt` follows the open run. -/
theorem ocall_runAt {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {n : Nat} {s : Lin.State}
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n' = some x → OInv k c P es g oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some s)
    (hs : s.world.halted = false) :
    ∃ e t, (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).state e = some t ∧
      (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).entryCount e = s.blocks.calls := by
  obtain ⟨m₁, -, -, hR, hsp1, -⟩ := ocall_begin H hg hv hE hc hfr (oracle := oracle)
  obtain ⟨t, q, -, hRA⟩ := openRunAt H hR hsp1 hinv hrun
  exact ⟨t.2, t, (hRA hs).state, (hRA hs).calls.symm⟩

open Millipede.X64 in
/-- A predicate of the registers that holds at every state before step `e` of a run from a narrowed
memory holds at every state before step `e` of the run from the wider memory, as `runAll_narrow`
says of every state. -/
theorem runBefore_narrow {oracle : Oracle} {Q : State → Prop}
    (hQ : ∀ x y : State, x.regs = y.regs → Q x → Q y) {e : Nat} {p : M.State} {m : Memory}
    (h : Memory.Narrow p.1.mem m) (hb : Sel.RunBefore (A := arch) linux oracle Q p e)
    (hr : (M.run oracle p e).isSome) :
    Sel.RunBefore (A := arch) linux oracle Q ({ p.1 with mem := m }, p.2) e := by
  intro k hk x hx
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le (Nat.le_of_lt hk) hr)
  obtain ⟨m', hy', -⟩ := run_narrow k h hy
  rw [hy'] at hx
  cases hx
  exact hQ y.1 _ rfl (hb k hk y hy)

open Millipede.X64 Sel in
/-- The open run of an outside caller's call of function `g` from an `ExtEntry` state `m₀` passes,
up to step `d` and with the stack oracle replaced, through the states of the open run from `m₀`
with write permission narrowed to the stack window, when the context holds that narrowed memory
and every state of the run before step `d` satisfies `OInv`. By induction along the run: a step
that calls an own function into a running world runs under either oracle (`ostep_withOracle`), and
`ocall_runAt` finds the call among the narrowed machine run's counted entries (`ownRun_narrow`), so
the two oracles agree below the call count of every running state. -/
theorem ocall_narrow {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx (m₀.mem.restrict (footW lo N)))
    {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat}
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some x → OInv k c P es g oracle x) :
    ∀ n x, n ≤ d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some x →
      (osem costModel P (es.map (Export.imp k))).run oracle
        (extLin k c mb lf P A symTab lo N g oracle { m₀ with mem := m₀.mem.restrict (footW lo N) } fr) n =
        some (withOracle (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
          { m₀ with mem := m₀.mem.restrict (footW lo N) }).oracle x) ∧
      x.blocks.oracle = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle := by
  have hE' := extEntry_restrict hE
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State).mem := hc
  -- the narrowed run and its stack oracle
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State) = mN at hE' hc ⊢
  generalize hO : (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle mN).oracle = O
  have hstart : extLin k c mb lf P A symTab lo N g oracle mN fr =
      withOracle O (extLin k c mb lf P A symTab lo N g oracle m₀ fr) := by
    subst hmN hO; rfl
  -- each state of the open run up to `d` is, with the oracle replaced, a state of the narrowed
  -- open run, and the oracles agree below the call count of each running one
  have key : ∀ j, j ≤ d → ∀ n x, n ≤ j → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some x →
      (osem costModel P (es.map (Export.imp k))).run oracle
        (extLin k c mb lf P A symTab lo N g oracle mN fr) n = some (withOracle O x) ∧
      x.blocks.oracle = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle ∧
      (x.world.halted = false → ∀ i, i < x.blocks.calls →
        O i = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle i) := by
    intro j
    induction j with
    | zero =>
      intro _ n x hn hx
      obtain rfl : n = 0 := by omega
      cases hx
      exact ⟨by rw [hstart]; rfl, rfl, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hjd n x hn hx
      by_cases hnj : n ≤ j
      · exact ih (by omega) n x hnj hx
      obtain rfl : n = j + 1 := by omega
      rw [Sem.run_add] at hx
      obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp hx
      obtain ⟨s₂, hs, h0⟩ := Sem.run_succ_some h₂
      have h0' : s₂ = x := Option.some.inj h0
      subst s₂
      obtain ⟨hn₁, ho₁, ha₁⟩ := ih (by omega) j s₁ (Nat.le_refl _) h₁
      obtain ⟨s'', hs'', hU⟩ := ostep_withOracle hs O
      have hrun'' : (osem costModel P (es.map (Export.imp k))).run oracle
          (extLin k c mb lf P A symTab lo N g oracle mN fr) (j + 1) = some s'' :=
        (Sem.run_add_of hn₁ 1).trans (Sem.run_one (S := osem costModel P (es.map (Export.imp k))) hs'')
      -- the oracles agree below the count of `x` when `x` is running
      have hag : x.world.halted = false → ∀ i, i < x.blocks.calls →
          O i = (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle i := by
        intro hx' i hi
        have hr₁ : s₁.world.halted = false := by
          cases hh : s₁.world.halted
          · rfl
          · rw [hU.halted hh, hh] at hx'; cases hx'
        by_cases hlt : i < s₁.blocks.calls
        · exact ha₁ hr₁ i hlt
        -- the step from `s₁` makes call `i`, which the narrowed machine run counts
        obtain ⟨e, t, he, hc'⟩ := ocall_runAt (m₀ := mN) (by subst hmN; exact H) hg hv hE' hc
          (by subst hmN; exact hfr)
          (fun n' y hn' hy => by
            obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le
              (S := osem costModel P (es.map (Export.imp k))) (oracle := oracle) (by omega : n' ≤ j)
              (by rw [h₁]; rfl))
            obtain ⟨h1, -, -⟩ := ih (by omega) n' y' (by omega) hy'
            rw [h1] at hy; cases hy
            exact oinv_withOracle (hinv n' y' (by omega) hy'))
          hrun'' (by rw [hU.world_under]; exact hx')
        subst hmN hO
        exact ownRun_narrow _ he (Nat.lt_of_lt_of_eq
          (by have := hU.calls_under; have := hU.calls_succ; omega) hc'.symm)
      refine ⟨?_, hU.oracle.trans ho₁, hag⟩
      rw [hrun'', hU.agree fun hlt hx' => by
        rw [ho₁]; exact hag hx' _ (by have := hU.calls_succ; omega)]
  intro n x hn hx
  have h := key d (Nat.le_refl _) n x hn hx
  subst hO hmN
  exact ⟨h.1, h.2.1⟩

open Millipede.X64 Sel in
/-- `ocall_ext`, with the bytes outside the stack window: an outside caller's call of function `g`
from an `ExtEntry` state `m₀` runs along the open run of `g` to the end that `ExtEnd` describes,
when the context holds `m₀`'s memory with write permission kept only on the stack window.
The proof runs `ocall_ext` from that narrowed entry state, whose stores and imports cannot write
outside the window, along the same open run with the oracle replaced (`ocall_narrow`), and moves
the machine run to `m₀` by `narrow_end`. -/
theorem ocall_ext_foot {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx (m₀.mem.restrict (footW lo N)))
    {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hinv : ∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some x → OInv k c P es g oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m₀, 0) e = some t ∧
      (t.2 : Int) ≤ ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) e ∧
      ExtEnd k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (s.world.halted = false → HeapOut lo N m₀ s.mem) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0) e := by
  have hnar := ocall_narrow H hg hv hE hc hfr hinv
  have hE' := extEntry_restrict hE
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State).mem := hc
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State) = mN at hE' hc hnar
  have hrunN := (hnar d s (Nat.le_refl _) hrun).1
  -- the narrowed entry runs to its end
  obtain ⟨e, t, hr, hle, hall, hendR, hheap, hob⟩ := ocall_ext (m₀ := mN) (by subst hmN; exact H) hg hv hE' hc
    (by subst hmN; exact hfr)
    (fun n x hn hx => by
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le
        (S := osem costModel P (es.map (Export.imp k))) (oracle := oracle) (by omega : n ≤ d)
        (by rw [hrun]; rfl))
      rw [(hnar n x' (by omega) hx').1] at hx; cases hx
      exact oinv_withOracle (hinv n x' hn hx'))
    hrunN hend
  subst hmN
  obtain ⟨t', hr', ht', hall', hend'⟩ :=
    narrow_end hE (fun x y h hx => by unfold OSp at hx ⊢; rw [← h]; exact hx) hr hall hendR hheap
  -- the narrowed run's states before its end run own code or avoid nothing, and so do `m₀`'s
  exact ⟨e, t', hr', by rw [ht']; exact hle, hall', hend', hheap,
    runBefore_narrow (fun x y h hx => by unfold OwnOr at hx ⊢; rw [← h]; exact hx)
      (Memory.restrict_narrow m₀.mem (footW lo N)) hob (by rw [hr]; rfl)⟩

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

open Millipede.X64 Sel in
/-- Every state of the open run of an outside caller's call of function `g` from an `ExtEntry` state
`m₀` keeps its blocks apart when every state before it satisfies `OInv` and the context holds `m₀`'s
memory with write permission narrowed to the stack window. When the state also satisfies `OInv` and
calls an import in a running world, its blocks stay apart after the push of the import's block.
With the stack oracle replaced, the state is one of the open run from the narrowed entry
(`ocall_narrow`), which `ORc` relates to the narrowed machine run (`ocall_begin`), so `orc_sep` and
`orc_hook` apply there. The live blocks do not depend on the oracle, and the narrowed machine run
passes the import's counted entry, so its oracle agrees with the wide one at the call's count
(`ownRun_narrow`), which is the only fill the push reads. -/
theorem ocall_sep {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) avoid)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx (m₀.mem.restrict (footW lo N)))
    {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {n : Nat} {s : Lin.State}
    (hinv : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n' = some x → OInv k c P es g oracle x)
    (hrun : (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle m₀ fr) n = some s) :
    s.blocks.Sep ∧ (odepth (frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es g →
      s.world.halted = false → ∀ im args d, impAt P (es.map (Export.imp k)) s = some (im, args, d) →
      ∀ dr, dr ≤ im.stack → (s.blocks.push dr).Sep) := by
  have hnar := ocall_narrow H hg hv hE hc hfr hinv
  have hE' := extEntry_restrict hE
  replace hc : Ctx ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State).mem := hc
  generalize hmN : ({ m₀ with mem := m₀.mem.restrict (footW lo N) } : State) = mN at hE' hc hnar
  have H' : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word mN.mem lo (N - 1))
      (fun x => mN.regs.gpr (preg x))) avoid := by subst hmN; exact H
  obtain ⟨m₁, -, -, hR, hsp1, -⟩ := ocall_begin H' hg hv hE' hc (by subst hmN; exact hfr) (oracle := oracle)
  -- each state of the narrowed run before step `n` is one of the wide run under the narrowed
  -- oracle, and satisfies `OInv` as the wide one does
  have hinvN : ∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLin k c mb lf P A symTab lo N g oracle mN fr) n' = some x → OInv k c P es g oracle x := by
    intro n' x hn hx
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (Sem.run_isSome_of_le
      (S := osem costModel P (es.map (Export.imp k))) (oracle := oracle) (by omega : n' ≤ n)
      (by rw [hrun]; rfl))
    rw [(hnar n' x' (by omega) hx').1] at hx; cases hx
    exact oinv_withOracle (hinv n' x' hn hx')
  have hsep := orc_sep H' hR hsp1 hE'.running n (withOracle _ s) (hnar n s (Nat.le_refl _) hrun).1 hinvN
  refine ⟨hsep, fun hdep hw im args d himp dr hdr => ?_⟩
  -- the narrowed state calls the import at the count where the narrowed and wide oracles agree
  obtain ⟨hpush, e, x, he, hlt⟩ := orc_hook H' hR hsp1 (hnar n s (Nat.le_refl _) hrun).1 hinvN hdep hw himp
  have hag : (ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle
      { regs := m₀.regs, mem := m₀.mem.restrict (footW lo N), world := m₀.world }).oracle s.blocks.calls =
      s.blocks.oracle s.blocks.calls := by
    rw [(hnar n s (Nat.le_refl _) hrun).2]
    subst hmN
    exact ownRun_narrow _ he hlt
  exact push_sep_withOracle hag (hpush dr hdr)

end Driver

end Millipede.Comp.X64
