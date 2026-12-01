module

public import Millipede.Link.CallSym
public import Millipede.Target.X64.AbiAlign

@[expose] public section

/-!
# The run of a module's selected code under its open semantics

A function of a module compiled on its own runs its own code and calls the functions of other
modules by their symbols. In the module's open semantics such a call is one step that runs the
callee's meaning. This module runs the selected code of the module, entered by an outside caller,
along a run of the open semantics: a call of an import is matched by the call block, the callee and
the result moves, as `callSym` proves, and every other step by the backend's cases for one Lin
step. The run ends at the caller's return address when the open run returns from the function the
caller entered, or in a halted world when the open run halts. The step of the driver holds below
any bottom activation, so the run of the entry module from the loader's start uses it too.

The open run is related to the machine's state up to locations that are dead at the running
position. A call of an import reads the argument words of the locations live at the import's entry,
so two states related in that way make the same call and are related after it.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Regs)

/-! ## Calls of imports up to dead locations -/

/-- An import whose meaning, bound and precondition read only the argument words of the locations
live at the entry of function `g` under the live sets `lvo`. -/
def Imp.ReadsLive (im : Imp) (lvo : Option RegAlloc.LiveSets) (g : Nat) : Prop :=
  ∀ oracle D (vs vs' : List UInt64), (∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → vs.getD x 0 = vs'.getD x 0) →
    ∀ h w, im.mean oracle D vs h w = im.mean oracle D vs' h w ∧ im.cost oracle D vs h w = im.cost oracle D vs' h w ∧
      (im.pre oracle D vs h w ↔ im.pre oracle D vs' h w)

/-- Lin words that agree on the locations live at the entry of function `g` give the same
contract argument words to a callee of signature `sg`, when the location of each argument word
that `sg` reads is live there. -/
theorem argWords_live {k g : Nat} {lvo : Option RegAlloc.LiveSets} {sg : Sig}
    (hlive : ∀ j, j < sg.args → sg.reads j = true →
      RegAlloc.Live.liveIn lvo g 0 (k + Compile.x64Args.getD j 0) = true)
    {vs vs' : List UInt64} (hv : ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true → vs.getD x 0 = vs'.getD x 0)
    (D : UInt64) : argWords k sg D vs = argWords k sg D vs' := by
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
  intro oracle D vs vs' hv h w
  have ha := argWords_live hlive hv D
  simp only [Export.imp, ha]
  exact ⟨trivial, trivial, trivial⟩

/-- Two Lin states related up to dead locations pass the same argument word for each location live
at the callee's entry. -/
theorem args_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets}
    (hck : ∀ lv, lvo = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true)
    {s u : Lin.State} (hR : RegAlloc.Live.R P lvo s u) {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn)
    {g d : Nat} {args : List Flat.Operand} (hi : fn.code[s.pc]? = some (.call g args d)) :
    ∀ x, RegAlloc.Live.liveIn lvo g 0 x = true →
      (args.map (Flat.Operand.eval s.frame)).getD x 0 = (args.map (Flat.Operand.eval u.frame)).getD x 0 := by
  cases lvo with
  | none =>
    simp only [RegAlloc.Live.R] at hR
    subst hR
    exact fun _ _ => rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR
    have hc := RegAlloc.checked_of (hck lv rfl)
    obtain ⟨fn', hf', hok⟩ := hc.fn s.fn fn hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, hk⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
    rw [hi] at hi'; cases hi'
    simp only [RegAlloc.instrOk, Bool.and_eq_true, beq_iff_eq] at hins
    have hargs := RegAlloc.argsOk_agree hR.frame hins.1.2
    rw [RegAlloc.mapOf_idMaps] at hargs
    intro x hx
    have := hargs (x, x) (List.mem_map.2 ⟨x, by simpa [RegAlloc.Live.liveIn] using hx, rfl⟩)
    simpa [Flat.Frame.ofList] using this.symm

/-- Two Lin states related up to dead locations are related after the same call of an import, when
the import returns the callee's number of words and reads only the argument words of the locations
live at its entry. -/
theorem imp_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets}
    (hck : ∀ lv, lvo = some lv → RegAlloc.check P P (RegAlloc.idMaps lv) = true)
    {s u : Lin.State} (hR : RegAlloc.Live.R P lvo s u) {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn)
    {g d : Nat} {args : List Flat.Operand} (hi : fn.code[s.pc]? = some (.call g args d))
    {im : Imp} (hrd : im.ReadsLive lvo g) (D : UInt64) (oracle : Oracle)
    (hlen : (im.mean oracle D (args.map (Flat.Operand.eval u.frame)) u.mem u.world).rets.length =
      RegAlloc.retLen P g) :
    RegAlloc.Live.R P lvo (im.exec D oracle args d s) (im.exec D oracle args d u) := by
  have hv := args_flex hck hR hf hi
  cases lvo with
  | none =>
    simp only [RegAlloc.Live.R] at hR
    subst hR
    rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR ⊢
    have hc := RegAlloc.checked_of (hck lv rfl)
    obtain ⟨fn', hf', hok⟩ := hc.fn s.fn fn hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, hk⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hk s.pc _ hi
    rw [hi] at hi'; cases hi'
    simp only [RegAlloc.instrOk, Bool.and_eq_true, beq_iff_eq] at hins
    have hA := hR.frame
    obtain ⟨hm, hc', -⟩ := hrd oracle D _ _ hv s.mem s.world
    have hfn := hR.fn; have hpc := hR.pc; have hmem := hR.mem; have hw := hR.world
    have hclk := hR.clock
    refine ⟨hfn, by simp [Imp.exec, hpc], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Imp.exec, hmem, hw, hm]
    · simp only [Imp.exec, hmem, hw, hm]
    · simp only [Imp.exec, hmem, hw, hc', hclk]
    · rw [hmem, hw, ← hm] at hlen
      simp only [Imp.exec, hmem, hw, ← hm]
      exact RegAlloc.resOk_agree hA hins.2 _ hlen
    · exact hR.stack

/-- Two Lin states related up to dead locations have the same memory and clock. -/
theorem R_mem {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets} {s u : Lin.State}
    (hR : RegAlloc.Live.R P lvo s u) : u.mem = s.mem ∧ u.clock = s.clock := by
  cases lvo with
  | none => simp only [RegAlloc.Live.R] at hR; subst hR; exact ⟨rfl, rfl⟩
  | some lv => exact ⟨hR.mem, hR.clock⟩

/-- Two Lin states related up to dead locations have the same stack depth. -/
theorem depth_flex {P : Lin.Prog} {lvo : Option RegAlloc.LiveSets} {s u : Lin.State}
    (hR : RegAlloc.Live.R P lvo s u) (frameModel : FrameModel) : u.depth frameModel P = s.depth frameModel P := by
  cases lvo with
  | none => simp only [RegAlloc.Live.R] at hR; subst hR; rfl
  | some lv =>
    simp only [RegAlloc.Live.R] at hR
    have hst : ∀ (g : Nat) (st st' : List Lin.Act), RegAlloc.StackRel P (RegAlloc.idMaps lv) g st st' →
        st'.map (·.fn) = st.map (·.fn) := by
      intro g st
      induction st generalizing g with
      | nil => intro st' h; cases st' <;> simp_all [RegAlloc.StackRel]
      | cons a st ih =>
        intro st' h
        cases st' with
        | nil => exact h.elim
        | cons b st' => simp only [List.map_cons, h.1, ih a.fn st' h.2.2.2]
    have h := hst _ _ _ hR.stack
    unfold Lin.State.depth
    rw [hR.fn]
    congr 1
    have e1 : u.stack.map (fun a => P.frameBytes frameModel a.fn) = (u.stack.map (·.fn)).map (P.frameBytes frameModel) := by
      simp [Function.comp_def]
    have e2 : s.stack.map (fun a => P.frameBytes frameModel a.fn) = (s.stack.map (·.fn)).map (P.frameBytes frameModel) := by
      simp [Function.comp_def]
    rw [e1, e2, h]

/-! ## The driver -/

section Driver
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
  {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
  {bt : Sel.Bottom}

/-- The x64 convention below an outside caller of function `g` that left return address `ra` and
preserved registers `regs`, with the live sets `lf`. -/
abbrev extC (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (g : Nat) (ra : UInt64)
    (regs : Nat → UInt64) : Sel.Conv Millipede.X64.arch :=
  Millipede.X64.conv k c mb {} (.ext g ra regs) lf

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
`callSym` and of the backend's cases, the import's certified entry potential pays for the moves of
its returned words and for the part of its bound that is not its clock, the stack region has room
for the open bound and for the bottom function's Lin need, the top of the stack region is aligned
to 16 bytes, every callee that makes a call returns, and the bottom function returns exactly when
an outside caller entered it. -/
structure OpenHyp (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (es : List Export) (costModel : CostModel) (Ct : Sel.Cert) (bt : Sel.Bottom) : Prop where
  abi : mb.abi = true
  kc : Millipede.X64.KC k c
  sel : Millipede.X64.SelectedWith k c mb lf P A
  wf : P.Wf
  /-- every certified position passes its local budget check; the run starts at `g`'s entry, so
  the check of `main`'s entry is not needed -/
  budget : Sel.funsOk ((Millipede.X64.counts k c mb (lf.live P)).ins P) (RegAlloc.retLen P) costModel Ct 0
    P.funs = true
  stable : Stable Ctx
  imps : ∀ g' e, es[g']? = some e → ImpOk P lf symTab Ctx lo k g' e
  /-- the certificate at an import's entry pays for the moves of its returned words after the
  call and for the part `over` of its bound beyond the entry sequence and save stores that the
  call's count includes: the potential that a compiled export's signature records covers its
  entry potential and the moves of its returned words -/
  cert : ∀ g' e v, es[g']? = some e → Ct g' 0 = some v →
    (Sel.CallOps.resFuel e.sig.rets : Int) + e.over ≤ 1 + min k (Sel.calleeFrame P g') + v + e.sig.rets
  room : openBound k c P es (botRoot P bt) ≤ 8 * N
  /-- the bottom function's Lin need, with each import counted as its stub, is within the open
  bound -/
  need : (Lin.needs (Millipede.X64.frameModel.words k c) P.funs).getD (botRoot P bt) 0 ≤
    openBound k c P es (botRoot P bt)
  top : (lo + 8 * N) % 16 = 0
  callees : Millipede.X64.CalleesReturn P
  bot : Millipede.X64.BotParity P bt
  /-- the bottom function is a function of the module, not an import -/
  own : es.length ≤ botRoot P bt
  /-- every function of the module has code, as every function the compiler lowers does; only
  the imports' stubs have none -/
  code : ∀ g', es.length ≤ g' → Sel.HasCode P g'

/-- What every state of the open run gives a call of an import under oracle `oracle`: its stack with
the import's stack is within the open bound, the bytes the import owns lie in the data region at
`D`, as an import from a module of the same program owns that program's region, and a call in a
running world meets the import's precondition. -/
def OInv (k c : Nat) (P : Lin.Prog) (es : List Export) (g : Nat) (D : UInt64) (oracle : Oracle)
    (s : Lin.State) : Prop :=
  odepth (Millipede.X64.frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es g ∧
  (∀ fn g' args d e, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some (.call g' args d) →
    es[g']? = some e →
    e.InRegion D P.mem (e.sig.baseOfArgs D (argWords k e.sig D (args.map (Flat.Operand.eval s.frame))))) ∧
  ∀ im args d, s.world.halted = false → impAt P (es.map (Export.imp k)) s = some (im, args, d) →
    im.pre oracle D (args.map (Flat.Operand.eval s.frame)) s.mem s.world

/-- The machine's stack pointer is within the open bound of `g` below the top of the stack region.
-/
def OSp (k c : Nat) (P : Lin.Prog) (es : List Export) (g lo N : Nat) (x : MState Regs) : Prop :=
  (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ openBound k c P es g

/-- The relation of the open driver: a running state related to the machine's with its potential
and a memory in the context, or halted states with one world and potential 0. -/
def ORc (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog Millipede.X64.arch)
    (symTab : String → Option UInt64) (lo N : Nat) (lf : RegAlloc.LiveFn) (Ctx : Memory → Prop)
    (Ct : Sel.Cert) (bt : Sel.Bottom)
    (s : Lin.State) (t : Millipede.X64.M.State) (q : Int) : Prop :=
  ((Millipede.X64.extPkg k c mb P A symTab lo N bt lf).Match s t.1 ∧ Sel.PotOk P Ct s ∧
      q = Sel.pot P Ct s ∧ Ctx t.1.mem) ∨
    (s.world.halted = true ∧ t.1.world = s.world ∧ q = 0)

theorem retLen_of {P : Lin.Prog} {g : Nat} {gf : Lin.Fn} (h : P.funs[g]? = some gf) :
    RegAlloc.retLen P g = gf.ret.length := by
  simp [RegAlloc.retLen, h]

open Millipede.X64 in
/-- A call of an import from a related state is matched by the call block, the callee and the
result moves, to a state related to the open semantics' next state, and the machine clock plus the
potential grows by at most the advance of the Lin clock. -/
theorem orc_imp (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) {oracle : Oracle}
    {s s' : Lin.State} {m : State} (cy : Nat)
    (hM : (extPkg k c mb P A symTab lo N bt lf).Match s m) (hp : Sel.PotOk P Ct s)
    (hc : Ctx m.mem) (hinv : OInv k c P es (botRoot P bt) ((oC k c mb lf bt).base symTab) oracle s)
    {im : Imp} {args : List Flat.Operand} {d : Nat}
    (himp : impAt P (es.map (Export.imp k)) s = some (im, args, d))
    (hs : ostep costModel ((oC k c mb lf bt).base symTab) P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle (m, cy) n = some t' ∧ 0 < n ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ cy + Sel.pot P Ct s + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) (m, cy) n := by
  obtain ⟨u, hu, fn₀, f₀, a₀, j₀, hMu⟩ := hM
  obtain ⟨hfu, hpcu, hwu⟩ := ((oC k c mb lf bt).flex P).same hu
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
  -- the base argument and the stack depth at `u`
  have hagree := args_flex hck hu' hf hi
  have hbase : e.InRegion ((oC k c mb lf bt).base symTab) P.mem
      (e.sig.baseOfArgs ((oC k c mb lf bt).base symTab) (argWords k e.sig
        ((oC k c mb lf bt).base symTab) (args.map (Flat.Operand.eval u.frame)))) := by
    rw [← argWords_live hok.reads hagree]; exact hinv.2.1 fn₀ g' args d e hf hi he
  have hpre : (e.imp k).pre oracle ((oC k c mb lf bt).base symTab) (args.map (Flat.Operand.eval u.frame))
      u.mem u.world := by
    have h := hinv.2.2 (e.imp k) args d hrun himp
    obtain ⟨humem, -⟩ := R_mem hu'
    simp only [Export.imp] at h ⊢
    rw [← argWords_live hok.reads hagree, humem, hwu]; exact h
  have himpu : impAt P (es.map (Export.imp k)) u = some (e.imp k, args, d) :=
    impAt_eq_some.2 ⟨fn₀, g', hMu.hfn, hiu, hI⟩
  have hdep : odepth (oC k c mb lf bt).frameModel P (es.map (Export.imp k)) u ≤
      (needsOpen (oC k c mb lf bt).frameModel (es.map (Export.imp k)) P).getD
        ((oC k c mb lf bt).root P) 0 := by
    have h := hinv.1
    simp only [odepth, himp, himpu] at h ⊢
    rw [depth_flex hu']; exact h
  have hal := abi_align (bt := bt) H.abi H.top H.callees H.bot hMu (.inl ⟨_, g', args, d, hiu⟩)
  have hstepu : ostep costModel ((oC k c mb lf bt).base symTab) P (es.map (Export.imp k)) oracle u =
      some ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d u) := by
    simp only [ostep, hMu.run, Bool.false_eq_true, ite_false, himpu]
  obtain ⟨n, m', hrunm, hpos, hn, hout, hall⟩ := callSym k c mb P A symTab lo N Ctx es bt lf
    H.abi H.kc H.stable H.sel H.wf H.room H.imps oracle costModel u _ m cy fn₀ f₀ a₀ j₀ g' args d e hc hMu hal
    hiu he hbase hpre hdep hstepu
  obtain ⟨humem, -⟩ := R_mem hu'
  have hmc := hrd oracle ((oC k c mb lf bt).base symTab) _ _ hagree s.mem s.world
  have hcost : (e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
      (args.map (Flat.Operand.eval u.frame)) u.mem u.world =
      (e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
      (args.map (Flat.Operand.eval s.frame)) s.mem s.world := by rw [humem, hwu, hmc.2.1]
  have hworld : ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d u).world =
      ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d s).world := by
    simp only [Imp.exec, humem, hwu, hmc.1]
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
  have hn' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
      (Sel.CallOps.resFuel e.sig.rets : Int) + ((e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
        (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) + e.over - 1 := by
    have hn2 : n + (1 + mk) ≤ (counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) +
        Sel.CallOps.resFuel e.sig.rets + (e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
          (args.map (Flat.Operand.eval u.frame)) u.mem u.world + e.over := hn
    rw [← hcost]; omega
  have hclk : ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d s).clock =
      s.clock + (e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
        (args.map (Flat.Operand.eval s.frame)) s.mem s.world := rfl
  have hFr := run_frame n _ _ hrunm
  rcases hout with ⟨⟨s'', hR'', fn', f', a', j', hM''⟩, hlen⟩ | ⟨hh, hwm, hnh⟩
  · have hR1 : RegAlloc.Live.R P (lf.live P)
        ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d s)
        ((e.imp k).exec ((oC k c mb lf bt).base symTab) oracle args d u) :=
      imp_flex hck hu' hf hi hrd _ oracle (by rw [hlen, hrl])
    refine ⟨n, (m', cy + n), w + Sel.stackPot P Ct s.fn s.stack, hrunm, hpos,
      Or.inl ⟨⟨s'', ((oC k c mb lf bt).flex P).trans hR1 hR'', fn', f', a', j', hM''⟩,
        ⟨by simp [Imp.exec, hw], hp.2⟩, by simp [Sel.pot, Imp.exec, hw], H.stable _ _ hFr hc⟩,
      ?_, hall.mono fun x hx => hx⟩
    rw [hpot, hclk]; push_cast; omega
  · refine ⟨n, (m', cy + n), 0, hrunm, hpos,
      Or.inr ⟨by rw [← hworld]; exact hh, by rw [hwm, hworld], rfl⟩, ?_,
      hall.mono fun x hx => hx⟩
    rw [hfu, hpcu] at hnh
    have hnh' : (n : Int) + mk ≤ ((counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) : Int) +
        ((e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
          (args.map (Flat.Operand.eval s.frame)) s.mem s.world : Int) + e.over - 1 := by
      have hn2 : n + (1 + mk) ≤ (counts k c mb (lf.live P)).ins P s.fn s.pc fn₀ (.call g' args d) +
          (e.imp k).cost oracle ((oC k c mb lf bt).base symTab)
            (args.map (Flat.Operand.eval u.frame)) u.mem u.world + e.over := by
        rw [← hmk]; exact hnh
      rw [← hcost]; omega
    have hrf : (e.sig.rets : Int) ≤ Sel.CallOps.resFuel e.sig.rets := by
      simp only [Sel.CallOps.resFuel]; omega
    rw [hpot, hclk]; push_cast; omega

/-- Every state of the open run from the entry of an own function `g` satisfies `OInv` when the
module's own functions call only functions before them, every call of an import that the run
makes calls an import whose owned bytes lie in the data region at `D`, and every such call meets
the import's precondition. The first holds of a compiled module, whose functions call only
imports and functions compiled before them. -/
theorem oinv_of (hP : CallsDownOpen P (es.map (Export.imp k))) (hg : es.length ≤ g) {D : UInt64}
    {oracle : Oracle} {fr : Flat.Frame} {h : Flat.Heap} {w : World}
    (hbase : ∀ n x, (osem costModel D P (es.map (Export.imp k))).run oracle (linEntry g fr h w) n = some x →
      ∀ fn g' args d e, P.funs[x.fn]? = some fn → fn.code[x.pc]? = some (.call g' args d) →
        es[g']? = some e →
        e.InRegion D P.mem (e.sig.baseOfArgs D (argWords k e.sig D (args.map (Flat.Operand.eval x.frame)))))
    (hpre : CallsMeet costModel D P (es.map (Export.imp k)) oracle (linEntry g fr h w)) :
    ∀ n x, (osem costModel D P (es.map (Export.imp k))).run oracle (linEntry g fr h w) n = some x →
      OInv k c P es g D oracle x :=
  fun n x hx => ⟨odepth_le costModel D _ hP oracle (by simpa using hg) fr h w n x hx, hbase n x hx,
    fun im args d hw hi => hpre n x im args d hx hw hi⟩

/-- At a state where the open semantics calls no import, a call of the module calls one of the
module's own functions, which has code. -/
theorem OpenHyp.callsCode (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) {s : Lin.State}
    (h : impAt P (es.map (Export.imp k)) s = none) : Sel.CallsCode P s := by
  intro fn g' args d hf hi
  refine H.code g' (Nat.not_lt.1 fun hlt => ?_)
  simp [impAt, hf, hi, List.getElem?_map, List.getElem?_eq_getElem hlt] at h

open Millipede.X64 in
/-- One step of the open run from states related by `ORc`, where the Lin state satisfies `OInv`
and the machine's stack pointer is within the open bound, is matched by machine steps to states
related by `ORc`. The machine clock plus the potential grows by at most the advance of the Lin
clock, and every machine state of the steps is within the open bound. From a running state the
machine runs at least one instruction, or the open step is a silent instruction that brings the
next tick closer. -/
theorem orc_step (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) {oracle : Oracle}
    {s s' : Lin.State} {t : M.State} {q : Int} (hR : ORc k c mb P A symTab lo N lf Ctx Ct bt s t q)
    (hsp : OSp k c P es (botRoot P bt) lo N t.1) (hinv : OInv k c P es (botRoot P bt) ((oC k c mb lf bt).base symTab) oracle s)
    (hs : ostep costModel ((oC k c mb lf bt).base symTab) P (es.map (Export.imp k)) oracle s = some s') :
    ∃ n t' q', M.run oracle t n = some t' ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt s' t' q' ∧
      (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
      Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t n ∧
      (s.world.halted = false → 0 < n ∨ Sel.ticksAt P s' < Sel.ticksAt P s) := by
  obtain ⟨m, cy⟩ := t
  rcases hR with ⟨hM, hp, rfl, hc⟩ | ⟨hh, hw, hq⟩
  · have hrun := (Sel.pkg_run _ _ hM).1
    cases himp : impAt P (es.map (Export.imp k)) s with
    | some x =>
      obtain ⟨im, args, d⟩ := x
      obtain ⟨n, t', q', h1, h0, h2, h3, h4⟩ := orc_imp H cy hM hp hc hinv himp hs
      exact ⟨n, t', q', h1, h2, h3, h4, fun _ => Or.inl h0⟩
    | none =>
      simp only [ostep, hrun, Bool.false_eq_true, ite_false, himp] at hs
      have hB : (conv k c mb {} bt lf).need P ≤ 8 * N := by
        show (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 ≤ 8 * N
        have := H.need; have := H.room; omega
      obtain ⟨n, t', q', hrun', hR', hle, hall, hn0⟩ := Sel.rc_match_of Sel.pkg_run H.budget hM hp hs cy
        (extPkg_step H.kc H.sel H.wf hB oracle costModel s s' m cy hM hs (H.callsCode himp))
      refine ⟨n, t', q', hrun', ?_, hle, hall.mono fun x hx => ?_, fun _ => ?_⟩
      · rcases hR' with ⟨hM', hp', hq'⟩ | ⟨hh', hw', hq'⟩
        · exact Or.inl ⟨hM', hp', hq', H.stable _ _ (run_frame n _ _ hrun') hc⟩
        · exact Or.inr ⟨hh', hw', hq'⟩
      · have h1 : (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤
            (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 + 0 := hx
        have := H.need
        show _ ≤ _; omega
      · rcases Nat.eq_zero_or_pos n with h | h
        · exact Or.inr (hn0 h)
        · exact Or.inl h
  · have hs' : s' = s := by
      simp only [ostep, hh, ite_true, Option.some.injEq] at hs; exact hs.symm
    subst hs'
    exact ⟨0, (m, cy), q, rfl, Or.inr ⟨hh, hw, hq⟩, by simp, Sel.RunAll.zero hsp,
      fun h => absurd hh (by rw [h]; decide)⟩

open Millipede.X64 in
/-- `d` steps of the open run from states related by `ORc`, where every state of the open run
satisfies `OInv`, are matched by machine steps to states related by `ORc`. The machine clock plus
the potential grows by at most the advance of the Lin clock, and every machine state of the run is
within the open bound. -/
theorem orcRun_all (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) {oracle : Oracle} :
    ∀ (d : Nat) {s s' : Lin.State} {t : M.State} {q : Int},
      ORc k c mb P A symTab lo N lf Ctx Ct bt s t q → OSp k c P es (botRoot P bt) lo N t.1 →
      (∀ n x, (osem costModel ((oC k c mb lf bt).base symTab) P (es.map (Export.imp k))).run oracle s n = some x →
        OInv k c P es (botRoot P bt) ((oC k c mb lf bt).base symTab) oracle x) →
      (osem costModel ((oC k c mb lf bt).base symTab) P (es.map (Export.imp k))).run oracle s d = some s' →
      ∃ e t' q', M.run oracle t e = some t' ∧ ORc k c mb P A symTab lo N lf Ctx Ct bt s' t' q' ∧
        (t'.2 : Int) + q' + s.clock ≤ t.2 + q + s'.clock ∧
        Sel.RunAll (A := arch) linux oracle (OSp k c P es (botRoot P bt) lo N) t e
  | 0, s, s', t, q, hR, hsp, _, h => by
    cases h
    exact ⟨0, t, q, rfl, hR, by omega, Sel.RunAll.zero hsp⟩
  | d + 1, s, s', t, q, hR, hsp, hinv, h => by
    obtain ⟨s₁, hs, hd⟩ := Sem.run_succ_some h
    obtain ⟨n, t₁, q₁, hrun₁, hR₁, hle₁, hall₁, -⟩ := orc_step H hR hsp (hinv 0 s rfl) hs
    obtain ⟨e, t', q', hrun', hR', hle', hall'⟩ := orcRun_all H d hR₁
      (hall₁ n (Nat.le_refl _) t₁ hrun₁)
      (fun n' x hx => hinv (n' + 1) x (by rw [Sem.run_succ]; simp only [osem] at hs ⊢; rw [hs]; exact hx))
      hd
    exact ⟨n + e, t', q', by rw [Sem.run_add_of hrun₁]; exact hrun', hR', by omega,
      hall₁.add hrun₁ hall'⟩

open Millipede.X64 in
/-- A machine state within the stack bound of the backend's package is within the open bound. -/
theorem OpenHyp.osp (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct bt) :
    ∀ x : State, Sel.SpBound (oC k c mb lf bt) P lo N x → OSp k c P es (botRoot P bt) lo N x :=
  fun x hx => by
    have h1 : (Sel.wa lo N - x.regs.gpr .rsp).toNat ≤ (Lin.needs (frameModel.words k c) P.funs).getD (botRoot P bt) 0 + 0 := hx
    have := H.need
    show _ ≤ _; omega

open Millipede.X64 Sel in
/-- The selected code of a module under the standard convention, entered by an outside caller that
left return address `ra` and preserved registers `regs`, runs along the open run from a state
related to one that differs from it only in dead locations, with a certified potential and a memory
in the context, to the end of the open run: to the caller's return address once the open run
reaches `ret` with no activation suspended, or to a halted world when it halts. Every state of the
run is within the open bound, and the machine executes at most the open clock's advance plus the
starting potential and two. The function the caller entered returns at most two words, as
every exported function does. -/
theorem orun_ext (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g ra regs))
    (hrets : (Sel.calleeFn P g).ret.length ≤ 2) {oracle : Oracle}
    {s₀ u₀ s : Lin.State} {d : Nat} {m : State} {fn₀ : Lin.Fn} {f₀ : Asm.Fn arch} {a₀ : UInt64}
    {j₀ : Nat} (hu₀ : ((extC k c mb lf g ra regs).flex P).R s₀ u₀)
    (hM : MatchAt (bt := .ext g ra regs) (lf := lf) k c mb {} P A symTab lo N u₀ m fn₀ f₀ a₀ j₀)
    (hp : Sel.PotOk P Ct s₀) (hc : Ctx m.mem) (hsp : OSp k c P es g lo N m)
    (hinv : ∀ n x, (osem costModel ((extC k c mb lf g ra regs).base symTab) P (es.map (Export.imp k))).run oracle s₀ n =
      some x → OInv k c P es g ((extC k c mb lf g ra regs).base symTab) oracle x)
    (hrun : (osem costModel ((extC k c mb lf g ra regs).base symTab) P (es.map (Export.imp k))).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + Sel.pot P Ct s₀ + s.clock + 2 ∧
      RunAll oracle (OSp k c P es g lo N) (m, cy) e ∧
      ExtEnd k c mb P symTab lo N g ra regs s t.1 := by
  have hM' : ORc k c mb P A symTab lo N lf Ctx Ct (.ext g ra regs) s₀ (m, cy) (Sel.pot P Ct s₀) :=
    Or.inl ⟨⟨u₀, hu₀, fn₀, f₀, a₀, j₀, hM⟩, hp, rfl, hc⟩
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁⟩ := orcRun_all H d hM' hsp hinv hrun
  rcases hR₁ with ⟨⟨u, hu, fn, f, a, j, hMu⟩, hpu, rfl, -⟩ | ⟨hh, hw, hq1⟩
  · -- the open run returns from the function the caller entered
    have hrunning : s.world.halted = false := by
      obtain ⟨-, -, hw⟩ := ((extC k c mb lf g ra regs).flex P).same hu
      rw [← hw]; exact hMu.run
    obtain ⟨fn', hst, hfn', hi⟩ := hend.resolve_left (by rw [hrunning]; decide)
    obtain ⟨hfu, hpcu, hstu, hmemu, hwu, -, hretu⟩ := flex_ret hu hfn' hi hst
    have hfnu : P.funs[u.fn]? = some fn' := by rw [hfu]; exact hfn'
    rw [hMu.hfn] at hfnu; cases hfnu
    have hiu : fn.code[u.pc]? = some .ret := by rw [hpcu]; exact hi
    obtain ⟨n, t, L, -, hn, hpc, hsp', hmem, hwt, hres, hregs, hro⟩ :=
      (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main) H.abi).run_botRet
        (selOps_laws (lvo := lf.live P) (lf := lf) H.kc H.sel.base) (selOps_extP H.kc platOk_linux)
        asmLaws laws H.sel.sel H.wf rfl hMu hstu hiu (fun _ _ => trivial) c₁
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpu.1
    have hok := Sel.funsOk_local H.budget u.fn fn hMu.hfn u.pc .ret hiu v
      (by rw [hfu, hpcu]; exact hv)
    simp only [Sel.instrOk, decide_eq_true_eq] at hok
    have hpot : Sel.pot P Ct s = v := by simp [Sel.pot, hv, hst, Sel.stackPot]
    have hret2 : fn.ret.length ≤ 2 := by
      have h := hMu.chain
      rw [hstu] at h
      change u.fn = g at h
      have h2 := hrets
      simp only [Sel.calleeFn] at h2
      rw [← h, hMu.hfn] at h2
      exact h2
    have hosp := H.osp
    refine ⟨e + n, (t, c₁ + n), by rw [Sem.run_add_of hrun₁]; exact L.run, ?_,
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => hosp x (spBound_of_match hMu h1 h2 h3)), ?_⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEnd, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h,
        by rw [← hfu]; exact hMu.hfn, hpc, hsp', by rw [hwt, hMu.world, hwu], fun i hi => ?_,
        fun y hy => ?_, ?_, ?_⟩
      · rw [← hretu]; exact hres i hi
      · by_cases hyk : y < k
        · rw [← loc_of_lt hyk]; exact hregs y hyk
        · exact hro H.abi y (by omega) hy
      · have hbot := hMu.frames
        rw [hstu] at hbot
        obtain ⟨⟨hjN, hlra, hra, -⟩, -⟩ := hbot
        simp only [retVal, hlra, Bool.false_eq_true, ite_false] at hra
        rw [hmem, ← hra]
        congr 1
        change j + (fwX k c mb (calleeFn P u.fn) + 1) = N at hjN
        change N - 1 = j + fwX k c mb (calleeFn P u.fn)
        omega
      · obtain ⟨D, hD, hDlo, hrel⟩ := hMu.data
        refine ⟨D, hD, hDlo, ?_⟩
        rw [hmem, ← hmemu]
        simpa [Conv.base_of hD] using hrel
  · -- the open run halts
    refine ⟨e, (m₁, c₁), hrun₁, by omega, hall₁, ?_⟩
    simp only [ExtEnd, hh, ite_true]
    exact hw

open Millipede.X64 Sel in
/-- A call of function `g` of a selected module under the standard convention from outside the
module. From an `ExtEntry` state in the context, whenever the open run of `g` from a frame that
agrees with the location registers on every location live at `g`'s entry, the bytes of memory and
the world reaches `ret` with nothing suspended or halts, and every state of that open run passes
the region base to the imports it calls, meets their preconditions and stays within the open
bound, the machine runs to the
end that `ExtEnd` describes. Every state of the run is within the open bound, and the machine
executes at most `g`'s entry sequence, the certified potential of `g`'s entry, the open clock and
two more instructions. -/
theorem ocall_ext {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))))
    (hrets : (Sel.calleeFn P g).ret.length ≤ 2) {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) (hc : Ctx m₀.mem) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hinv : ∀ n x, (osem costModel ((conv k c mb).base symTab) P (es.map (Export.imp k))).run oracle
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ n = some x → OInv k c P es g ((conv k c mb).base symTab) oracle x)
    (hrun : (osem costModel ((conv k c mb).base symTab) P (es.map (Export.imp k))).run oracle
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entrySub k c mb fn).length + (Sel.abiSaveList k P fn).length) + v +
        s.clock + 2 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, cy) e ∧
      ExtEnd k c mb P symTab lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 := by
  have hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N := by
    have := H.need; have := H.room; simp only [botRoot] at *; omega
  obtain ⟨m₁, f, j, L, hregs, hM⟩ := sim_entryExt H.abi H.sel hg (H.code g H.own fn hg) hB hE (oracle := oracle) cy
  -- the open entry from `fr` and from the frame the machine holds differ only in dead locations
  have hu : ((extC k c mb lf g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))).flex P).R
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩
      ⟨g, 0, frameAt k c lo m₁ j, [], m₀.mem.bytes, m₀.world, 0⟩ := by
    change RegAlloc.Live.R P (lf.live P) _ _
    cases hlv : lf.live P with
    | none =>
      exfalso
      have := hfr (k + c) (by simp [RegAlloc.Live.liveIn, hlv])
      omega
    | some lv =>
      refine RegAlloc.Live.R_frame P _ fun x hx => ?_
      have hl : RegAlloc.Live.liveIn (lf.live P) g 0 x = true := by
        simp [RegAlloc.Live.liveIn, hlv, hx]
      obtain ⟨hxk, hx'⟩ := hfr x hl
      show frameAt k c lo m₁ j x = fr x
      simp only [frameAt, hxk, ite_true, hx', hregs]
  have hp : Sel.PotOk P Ct ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ :=
    ⟨by simp [hv], trivial⟩
  have hF : Memory.Frame m₀.mem m₁.mem := run_frame _ _ _ L.run
  have hsp1 := H.osp _ (spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 hM.sp)
  obtain ⟨e, t, hr, hle, hall, hend'⟩ := orun_ext H hrets hu hM hp (H.stable _ _ hF hc) hsp1 hinv hrun
    hend (cy + ((entrySub k c mb fn).length + (Sel.abiSaveList k P fn).length))
  have hpot : Sel.pot P Ct ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ = v := by
    simp [Sel.pot, hv, Sel.stackPot]
  refine ⟨_ + e, t, by rw [Sem.run_add_of L.run]; exact hr, ?_, ?_, hend'⟩
  · simp only [hpot] at hle; push_cast at hle ⊢; omega
  · refine RunAll.add (L.all.mono fun x hx => ?_) L.run hall
    rcases hx with h | h
    · show (wa lo N - x.regs.gpr .rsp).toNat ≤ _
      rw [h, hE.sp]
      have h1 := Lin.frameBytes_le (frameModel.words k c) P g
      rw [frameBytes_eq hg] at h1
      have htop := hE.region.top
      have hN : 1 ≤ N := by omega
      have hd : (wa lo N - wa lo (N - 1)).toNat = 8 := by
        simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']
        have : lo + 8 * (N - 1) < 2 ^ 64 := by omega
        have : lo + 8 * N < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt (a := lo + 8 * (N - 1)) (by omega),
          Nat.mod_eq_of_lt (a := lo + 8 * N) (by omega)]
        omega
      have := H.need; simp only [botRoot] at this
      rw [hd]
      omega
    · show (wa lo N - x.regs.gpr .rsp).toNat ≤ _
      have hs1 : x.regs.gpr .rsp = m₁.regs.gpr .rsp := h
      rw [hs1]; exact hsp1

open Millipede.X64 Sel in
/-- `ocall_ext` with the bytes the run keeps: when the context also holds of the entry memory with
write permission kept only on the data region and the stack region, the machine run of `ocall_ext`
keeps every byte outside the data region and below the stack region or from the return address up,
because the same run from the narrowed memory can store nowhere else. -/
theorem ocall_ext_foot {m₀ : State}
    (H : OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))))
    (hrets : (Sel.calleeFn P g).ret.length ≤ 2) {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {v : Int} (hv : Ct g 0 = some v) {oracle : Oracle}
    (hE : ExtEntry k c mb P A symTab lo N g m₀) {D : UInt64} (hD : symTab memSym = some D)
    (hc : Ctx (m₀.mem.restrict (footW D P.mem lo N))) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hinv : ∀ n x, (osem costModel ((conv k c mb).base symTab) P (es.map (Export.imp k))).run oracle
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ n = some x → OInv k c P es g ((conv k c mb).base symTab) oracle x)
    (hrun : (osem costModel ((conv k c mb).base symTab) P (es.map (Export.imp k))).run oracle
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0⟩ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entrySub k c mb fn).length + (Sel.abiSaveList k P fn).length) + v +
        s.clock + 2 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, cy) e ∧
      ExtEnd k c mb P symTab lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (t.1.world.halted = false → ∀ a : UInt64,
        ¬ Memory.InRange D P.mem a → (a.toNat < lo ∨ lo + 8 * (N - 1) ≤ a.toNat) →
        t.1.mem.bytes a = m₀.mem.bytes a) := by
  have hn := Memory.restrict_narrow m₀.mem (footW D P.mem lo N)
  obtain ⟨e, t, hr, hle, hall, hend'⟩ :=
    ocall_ext (m₀ := { m₀ with mem := m₀.mem.restrict (footW D P.mem lo N) }) H hrets hg hv
      (extEntry_restrict hE hD) hc hfr hinv hrun hend cy
  obtain ⟨m', hr', hn'⟩ := run_narrow e (p := ({ m₀ with mem := m₀.mem.restrict (footW D P.mem lo N) }, cy)) hn hr
  have htop := hE.region.top
  refine ⟨e, ({ t.1 with mem := m' }, t.2), hr', hle,
    runAll_narrow (fun x y h hx => by unfold OSp at hx ⊢; rw [← h]; exact hx) hn hall
      (by rw [hr]; rfl),
    extEnd_narrow hn' hend', fun hh a hno ha => ?_⟩
  show m'.bytes a = m₀.mem.bytes a
  rw [← hn'.bytes]
  by_cases hhi : lo + 8 * N ≤ a.toNat ∨ a.toNat < lo
  · have hw : (m₀.mem.restrict (footW D P.mem lo N)).writable a = false := by
      simp only [Memory.restrict_writable, footW, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
        decide_eq_false_iff_not]
      exact Or.inr ⟨hno, by omega⟩
    exact (run_frame e _ _ hr).2.2 a hw
  · have hh' : s.world.halted = false := by
      unfold ExtEnd at hend'
      split at hend'
      · rename_i hs; rw [hend'] at hh; rw [hh] at hs; cases hs
      · exact Bool.eq_false_iff.mpr ‹_›
    unfold ExtEnd at hend'
    rw [ite_eq_right (by rw [hh']; decide)] at hend'
    obtain ⟨-, -, -, -, -, -, -, -, hra, -⟩ := hend'
    have hN : 1 ≤ N := by omega
    have := word_bytes (i := a.toNat - (lo + 8 * (N - 1))) hra (by omega)
    rwa [wa_add, show lo + 8 * (N - 1) + (a.toNat - (lo + 8 * (N - 1))) = a.toNat by omega,
      UInt64.ofNat_toNat] at this

end Driver

end Millipede.Comp.X64
