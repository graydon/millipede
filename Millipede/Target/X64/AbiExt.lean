module

public import Millipede.Target.X64.SelectCall
public import Millipede.Target.X64.AbiLaws

@[expose] public section

/-!
# A run of selected code entered by a caller outside the program

A caller outside the program may enter a function of the selected program by the standard call. The
frame relation then has that caller below its bottom activation, and the x64 cases of one Lin step
hold for that relation as they do with `main` at the bottom. This module runs the selected code from
a related state until the Lin run returns from the function the caller entered, or halts. The return
block then reaches the caller's return address with the stack pointer where the caller left it, the
returned words in `rax` and `rdx`, the caller's values in all six preserved registers and the return
address still in its stack word. The machine clock grows by at most the Lin clock's advance plus the
potential of the starting state and eight, the most words a function returns.
-/

namespace Millipede.X64

open Sel

/-- Two Lin states related up to dead locations agree at a `ret` with no suspended activation on
their position, memory, world and clock and on the returned words, and the second has no
suspended activation either. -/
theorem flex_ret {A : Asm.Arch} {C : Sel.Conv A} {P : Lin.Prog} {s t : Lin.State} (h : (C.flex P).R s t)
    {fn : Lin.Fn} (hf : P.funs[s.fn]? = some fn) (hi : fn.code[s.pc]? = some .ret) (hst : s.stack = []) :
    t.fn = s.fn ∧ t.pc = s.pc ∧ t.stack = [] ∧ t.mem = s.mem ∧ t.world = s.world ∧
      t.clock = s.clock ∧
      fn.ret.map (Flat.Operand.eval t.frame) = fn.ret.map (Flat.Operand.eval s.frame) := by
  change RegAlloc.Live.R P (C.live.live P) s t at h
  cases hlv : C.live.live P with
  | some lv =>
    simp only [RegAlloc.Live.R, hlv] at h
    have hc := RegAlloc.checked_of (C.live.ok P lv hlv)
    obtain ⟨fn', hf', hok⟩ := hc.fn s.fn fn hf
    rw [hf] at hf'; cases hf'
    obtain ⟨-, -, -, hk⟩ := RegAlloc.fnOk_spec hok
    obtain ⟨ins', hi', hins⟩ := hk s.pc .ret hi
    rw [hi] at hi'; cases hi'
    have hstk := h.stack
    rw [hst] at hstk
    refine ⟨h.fn, h.pc, ?_, h.mem, h.world, h.clock, RegAlloc.opsOk_eval h.frame hins⟩
    cases ht : t.stack with
    | nil => rfl
    | cons _ _ => rw [ht] at hstk; exact hstk.elim
  | none =>
    simp only [RegAlloc.Live.R, hlv] at h
    subst h; exact ⟨rfl, rfl, hst, rfl, rfl, rfl, rfl⟩

section Ext
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- x64's package for a run on Linux below the bottom activation `bt`. It has no start states,
because such a run starts from a related state, not from the loader. -/
abbrev extPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) : Sel.SimPkg (A := arch) linux P :=
  Sel.pkg linux (conv k c mb {} bt lf) P A symTab lo N ((conv k c mb {} bt lf).flex P) (fun _ => False)
    (counts k c mb (lf.live P))

/-- x64's package below any bottom activation satisfies the laws of the shared simulation, when
the stack region has room for the bottom function's need. -/
theorem extPkg_laws {bt : Sel.Bottom} (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) : (extPkg k c mb P A symTab lo N bt lf).Laws :=
  Sel.pkg_laws asmLaws hsel.sel hwf hcode (casesP hk platOk_linux hsel hwf (by simpa using hB))
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ _ h => h.elim)

/-- One Lin step from a state related by x64's package below any bottom activation is matched by
machine steps as the law `SimPkg.Laws.step` states, when the instruction, if it is a call, calls a
function with code. -/
theorem extPkg_step {bt : Sel.Bottom} (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) (oracle : Oracle) (costModel : CostModel) (s s' : Lin.State)
    (m : State) (cy : Nat) (hM : (extPkg k c mb P A symTab lo N bt lf).Match s m)
    (hs : Lin.step costModel (extPkg k c mb P A symTab lo N bt lf).D P oracle s = some s') (hcc : Sel.CallsCode P s) :
    ∃ n m', M.run oracle (m, cy) n = some (m', cy + n) ∧
      ((extPkg k c mb P A symTab lo N bt lf).Match s' m' ∨ (s'.world.halted = true ∧ m'.world = s'.world)) ∧
      (n = 0 → ticksAt P s' < ticksAt P s) ∧
      RunAll oracle (extPkg k c mb P A symTab lo N bt lf).SpOk (m, cy) n ∧
      ∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ (extPkg k c mb P A symTab lo N bt lf).counts.ins P s.fn s.pc fn ins :=
  (casesP hk platOk_linux hsel hwf (by simpa using hB)).step asmLaws hsel.sel hwf oracle costModel s s' m cy
    trivial hM hs hcc

/-- A machine state at the entry of function `g`, called from outside the program, with the stack
region of `N` words from `lo` (evidence). The program is loaded, `rip` is `g`'s address, `rsp` is
at the last word of the stack region, which holds the return address, and the data region lies
below the stack region and holds the bytes of memory. -/
structure ExtEntry (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N g : Nat) (m₀ : State) : Prop where
  loaded : A.Loaded symTab m₀.mem
  wx : m₀.mem.WxorX
  pc : symTab (fnSym g) = some m₀.regs.rip
  sp : m₀.regs.gpr .rsp = wa lo (N - 1)
  region : Region m₀.mem lo N
  data : DataOk (conv k c mb) P symTab lo m₀.mem m₀.mem.bytes
  running : m₀.world.halted = false

/-- The Lin frame that machine state `t` holds in the locations of a frame at stack word `j`:
location `x < k + c` in its register and every other location in its stack word. -/
def frameAt (k c lo : Nat) (t : State) (j : Nat) : Flat.Frame := fun x =>
  if x < k + c then t.regs.gpr (loc k x) else word t.mem lo (j + x - c)

/-- The entry of function `g` under the standard convention, called from outside the program.
From an `ExtEntry` state, `sub rsp, 8W` and the stores of `g`'s save set run to a state related to
the Lin entry of `g`, with the frame that the machine holds, the bytes of memory as the heap and
the caller below the bottom activation, and the location registers as they were. The caller's
return address is the last word of the stack region and its preserved registers are the six
preserved registers at entry. -/
theorem sim_entryExt (hsel : SelectedWith k c mb lf P A) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hcode : fn.code ≠ []) (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) (cy : Nat) :
    ∃ m₁ f j, Sel.Leg (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
        x.regs.gpr .rsp = m₁.regs.gpr .rsp) m₀ cy
        ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) m₁ ∧
      (∀ x, m₁.regs.gpr (loc k x) = m₀.regs.gpr (loc k x)) ∧
      MatchAt (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) (lf := lf) k c mb {} P A
        symTab lo N ⟨g, 0, frameAt k c lo m₁ j, [], m₀.mem.bytes, m₀.world, 0,
          Blocks.start ((conv k c mb).start P symTab)⟩ m₁ fn f m₀.regs.rip j := by
  obtain ⟨-, -, -, hk, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨f, hf, hsf⟩ := hk g fn hg
  obtain ⟨a, ha', hentry, _⟩ := Sel.fn_code asmLaws hE.loaded (List.mem_of_getElem? hf) (by rw [hsf.name]; exact hE.pc)
  rw [hsf.name, hE.pc] at ha'; cases ha'
  have hok := (fnOk_iff.1 hsf.ok).1
  obtain ⟨W, hW⟩ : ∃ W, abiW k c fn = W := ⟨_, rfl⟩
  have hWle : W ≤ Sel.frameW k c fn.frame + 1 := hW ▸ abiW_le k c fn
  have hWF : W ≤ fn.frame + 1 := by have := Sel.frameW_le k c fn.frame; omega
  have hroom : W + 1 ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P g
    rw [frameBytes_eq hg] at h1
    omega
  have hb : ∀ x ∈ Sel.abiSaveList k P fn, x < k ∧ x < W := by
    intro x hx
    rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
    exact hW ▸ save_bound (bt := .main) (lf := lf) hg hx
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  rw [hsf.entry, selector_entry _ _ _ hcode] at he
  obtain rfl := resolveAt_ops_inv he
  rw [List.flatMap_append] at hecode
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode
  have h31 : 8 * W < 2 ^ 31 := by have := hE.region.top; omega
  obtain ⟨m₂, L1, hmem, hw, hsp, hg2, hrip2⟩ := run_subSp (oracle := oracle) (cy := cy) (j := N - (W + 1))
    (hW ▸ entrySub_cases k c fn) (by rw [hE.sp]; congr 1; omega) h31 hcs hE.running
  obtain ⟨m₃, hr3, hw3, hg3, hR3, hF3', hl3, hv3, hq3⟩ := run_saveStores (oracle := oracle) (lo := lo) (N := N)
    (j := N - (W + 1)) (Sel.abiSaveList k P fn) m₂
    (fun x hx => by have := hb x hx; exact ⟨by omega, by omega⟩) hsp (by rw [hmem]; exact hE.region)
    (by rw [hw]; exact hE.running)
  obtain ⟨hrun3, hF3, hwx3, hrip3, hall3⟩ := run_straight (oracle := oracle) (cy + (entrySub k c fn).length)
    (by rw [hmem]; exact hE.wx) (by rw [hrip2, hmem]; exact hcr)
    (fun i hi => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact ⟨rfl, by simp [Instr.keepsSp, Instr.writes]⟩) hr3
  have hsp3 : m₃.regs.gpr .rsp = m₂.regs.gpr .rsp := by rw [hg3]
  have L1' : Sel.Leg (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₀ cy (entrySub k c fn).length m₂ :=
    L1.mono fun x hx => hx.imp (fun h => h.trans (by rw [hE.sp]; congr 1; omega))
      (fun h => h.trans (hsp3.trans hsp).symm)
  have L2 : Sel.Leg (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) m₂ (cy + (entrySub k c fn).length)
      ((Sel.abiSaveList k P fn).map fun x => Instr.store (slotMem x) (preg x)).length m₃ :=
    ⟨hrun3, hall3.mono fun x hx => Or.inr (hx.trans hsp3.symm)⟩
  have L := L1'.trans L2
  rw [List.length_map] at L
  have hF0 : Memory.Frame m₀.mem m₃.mem := by rw [← hmem]; exact hF3
  have hl0 : LowSame lo m₀.mem m₃.mem := by rw [← hmem]; exact hl3
  have hregs : ∀ x, m₃.regs.gpr (loc k x) = m₀.regs.gpr (loc k x) := fun x => by
    rw [hg3, hg2 _ (loc_ne_rsp k x)]
  refine ⟨m₃, f, N - (W + 1), L, hregs, ?_⟩
  refine ⟨hw3.trans (hw.trans rfl), hE.running, hwx3, loaded_frame hE.loaded hE.wx hF0, hR3, hg, hf,
    by rw [hsf.name]; exact hE.pc, trivial, Nat.zero_le _, ?_,
    show m₃.regs.gpr .rsp = _ by rw [hsp3]; exact hsp, ?_, rfl,
    dataOk_keep (by have := hE.region.top; omega) hE.data hF0 hl0,
    fun _ _ _ _ => trivial, fun y _ _ => by rw [hg3, hg2 _ (preg_ne (r := .rsp) rfl)], trivial,
    fun _ _ h => h.elim, Sel.BlocksOk.start _ _ _⟩
  · show m₃.regs.rip = m₀.regs.rip + UInt64.ofNat (f.labelOff 0)
    rw [hrip3, hrip2]
    simp only [Asm.Fn.labelOff, hsf.entry, Asm.blocksOff, Nat.add_zero, selector_entry _ _ _ hcode,
      seqSize_ops, List.flatMap_append, List.length_append, UInt64.ofNat_add, UInt64.add_assoc]
    rfl
  · refine ⟨?_, fun x hx => ?_⟩
    · -- the outside caller below the bottom activation
      show _ + abiW k c (calleeFn P g) + 1 = N ∧ _
      rw [calleeFn_eq hg, hW]
      refine ⟨by omega, rfl, ?_, fun x hx => ?_⟩
      · show (if false = true then _ else word m₃.mem lo (N - (W + 1) + abiW k c (calleeFn P g))) = _
        rw [calleeFn_eq hg, hW, ite_eq_right (by decide), show N - (W + 1) + W = N - 1 by omega,
          hq3 _ (by omega) (fun y hy => by have := hb y hy; omega), hmem]
      · simp only [callerView]
        split
        · rename_i hs
          have hy : x ∈ Sel.abiSaveList k P fn := by
            rw [← saveList_abi (c := c) (pl := {}) (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) (lf := lf) (mb := mb) hg]; exact mem_saveList.2 hs
          have hx' : x < k := hx
          rw [hv3 x hy, hg2 _ (by rw [← loc_of_lt hx']; exact loc_ne_rsp k x)]
        · show m₃.regs.gpr (loc k x) = _
          rw [hregs x, loc_of_lt (show x < k from hx)]
    · show (if x < k + c then m₃.regs.gpr (loc k x) else _) = frameAt k c lo m₃ (N - (W + 1)) x
      rfl

/-- How a run of function `g` entered by an outside caller ends: in a halted world equal to Lin's,
or, with Lin back in `g`, at the caller's return address `ra` with the stack pointer at the top `N`
of the stack region, the world Lin returns with, `g`'s returned words in `rax`, `rdx` and on, the
caller's value `regs y` in each preserved register `preg y`, `ra` still in the last word of the
stack region, and Lin's memory in the data region. -/
def ExtEnd (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (symTab : String → Option UInt64) (lo N g : Nat)
    (ra : UInt64) (regs : Nat → UInt64) (s : Lin.State) (t : State) : Prop :=
  if s.world.halted then t.world = s.world else
    ∃ fn, s.fn = g ∧ P.funs[s.fn]? = some fn ∧ t.regs.rip = ra ∧ t.regs.gpr .rsp = wa lo N ∧
      t.world = s.world ∧
      (∀ i, i < fn.ret.length →
        t.regs.gpr ((abiOps k c mb).resR i) = (fn.ret.map (Flat.Operand.eval s.frame)).getD i 0) ∧
      (∀ y, y < maxK → t.regs.gpr (preg y) = regs y) ∧ word t.mem lo (N - 1) = ra ∧
      ∃ D : UInt64, symTab memSym = some D ∧ D.toNat + P.mem ≤ lo ∧ DataRel D P.mem t.mem (hshift s.mem D)

/-- The selected code under the standard convention, entered by an outside caller that left
return address `ra` and preserved registers `regs`, runs from a related state with a certified
potential, or from a state related to one that differs from it only in dead locations, to the end
of the Lin run: to the caller's return address once Lin reaches `ret` with no
activation suspended, or to a halted world when Lin halts. Every state of the run is within the
stack bound, and the machine executes at most the Lin clock's advance plus the starting potential
and eight, the most words a function returns. -/
theorem run_ext (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
    (hB : (conv k c mb {} (.ext g ra regs) lf).need P ≤ 8 * N)
    {oracle : Oracle} {s₀ u₀ s : Lin.State} {d : Nat} {m : State} {fn₀ : Lin.Fn} {f₀ : Asm.Fn arch}
    {a₀ : UInt64} {j₀ : Nat} (hu₀ : ((conv k c mb {} (.ext g ra regs) lf).flex P).R s₀ u₀)
    (hM : MatchAt (bt := .ext g ra regs) (lf := lf) k c mb {} P A symTab lo N u₀ m fn₀ f₀ a₀ j₀)
    (hp : Sel.PotOk P Ct s₀)
    (hrun : (Lin.sem costModel ((conv k c mb {} (.ext g ra regs) lf).base symTab) P).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + Sel.pot P Ct s₀ + s.clock + 8 ∧
      RunAll oracle (SpBound (conv k c mb {} (.ext g ra regs) lf) P lo N) (m, cy) e ∧
      ExtEnd k c mb P symTab lo N g ra regs s t.1 := by
  have hS := extPkg_laws (symTab := symTab) (lo := lo) hk hsel hwf hcode hB
  have hM' : (extPkg k c mb P A symTab lo N (.ext g ra regs) lf).Match s₀ m :=
    ⟨u₀, hu₀, fn₀, f₀, a₀, j₀, hM⟩
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁⟩ :=
    Sel.rcRun_all (S := extPkg k c mb P A symTab lo N (.ext g ra regs) lf) (t := (m, cy)) hS hb trivial d
      (Or.inl ⟨hM', hp, rfl⟩)
      (spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 hM.sp) hrun
  rcases hR₁ with ⟨⟨u, hu, fn, f, a, j, hMu⟩, hpu, rfl⟩ | ⟨hh, hw, rfl⟩
  · -- Lin returns from the function the caller entered
    have hrunning : s.world.halted = false := by
      obtain ⟨-, -, hw⟩ := ((conv k c mb {} (.ext g ra regs) lf).flex P).same hu
      rw [← hw]; exact hMu.run
    obtain ⟨fn', hst, hfn', hi⟩ := hend.resolve_left (by rw [hrunning]; decide)
    obtain ⟨hfu, hpcu, hstu, hmemu, hwu, -, hretu⟩ := flex_ret hu hfn' hi hst
    have hfnu : P.funs[u.fn]? = some fn' := by rw [hfu]; exact hfn'
    rw [hMu.hfn] at hfnu; cases hfnu
    have hiu : fn.code[u.pc]? = some .ret := by rw [hpcu]; exact hi
    obtain ⟨n, t, L, -, hn, hpc, hsp, hmem, hwt, hres, hregs, hro⟩ :=
      (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main)).run_botRet
        (selOps_laws (lvo := lf.live P) (lf := lf) hk) (selOps_extP hk platOk_linux)
        asmLaws laws hsel.sel hwf rfl hMu hstu hiu (fun _ _ => trivial) c₁
    -- the return block's count is within the certified potential and the returned words
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hpu.1
    have hok := (Sel.budgetOk_spec hb).2 u.fn fn hMu.hfn u.pc .ret hiu v (by rw [hfu, hpcu]; exact hv)
    simp only [Sel.instrOk, decide_eq_true_eq] at hok
    have hpot : Sel.pot P Ct s = v := by simp [Sel.pot, hv, hst, Sel.stackPot]
    have hret2 : fn.ret.length ≤ 8 := by
      have := (abiOps_laws (P := P) (pl := {}) (ms := Sel.fnSym P.main) (bt := .ext g ra regs) (lf := lf)).fnOk_ret fn
        (ctx_of asmLaws hsel.sel hwf hMu hiu).choose_spec.sel.ok
      simpa [abiOps, AbiOps.res] using this
    refine ⟨e + n, (t, c₁ + n), by rw [Sem.run_add_of hrun₁]; exact L.run, ?_,
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hMu h1 h2 h3), ?_⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEnd, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h, by rw [← hfu]; exact hMu.hfn, hpc, hsp, by rw [hwt, hMu.world, hwu], fun i hi => ?_,
        fun y hy => ?_, ?_, ?_⟩
      · rw [← hretu]; exact hres i hi
      · by_cases hyk : y < k
        · rw [← loc_of_lt hyk]; exact hregs y hyk
        · exact hro y (by omega) hy
      · -- the return-address word is the bottom activation's return address
        have hbot := hMu.frames
        rw [hstu] at hbot
        obtain ⟨⟨hjN, hlra, hra, -⟩, -⟩ := hbot
        simp only [retVal, hlra, Bool.false_eq_true, ite_false] at hra
        rw [hmem, ← hra]
        congr 1
        change j + (abiW k c (calleeFn P u.fn) + 1) = N at hjN
        change N - 1 = j + abiW k c (calleeFn P u.fn)
        omega
      · obtain ⟨D, hD, hDlo, hrel⟩ := hMu.data
        refine ⟨D, hD, hDlo, ?_⟩
        rw [hmem, ← hmemu]
        simpa [Conv.base_of hD] using hrel
  · -- Lin halts
    refine ⟨e, (m₁, c₁), hrun₁, by have := hh; omega, hall₁, ?_⟩
    simp only [ExtEnd, hh, ite_true]
    exact hw

end Ext

end Millipede.X64

namespace Millipede.X64

open Sel

section Call
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- A call of function `g` under the standard convention from outside the program. From an
`ExtEntry` state, whenever the Lin run of `g` from a frame that agrees with the location registers
on every location live at `g`'s entry, the bytes of memory and the world reaches `ret` with nothing
suspended or halts, the machine runs to the end that `ExtEnd` describes. Every state of the run is
within the stack bound, and the machine executes at most `g`'s entry sequence, the certified
potential of `g`'s entry, the Lin clock and eight more instructions. -/
theorem call_ext (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {v : Int} (hv : Ct g 0 = some v)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hrun : (Lin.sem costModel ((conv k c mb).base symTab) P).run oracle ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩ d =
      some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v +
        s.clock + 8 ∧
      RunAll oracle (SpBound (conv k c mb {} (.ext g (word m₀.mem lo (N - 1))
        (fun x => m₀.regs.gpr (preg x))) lf) P lo N) (m₀, cy) e ∧
      ExtEnd k c mb P symTab lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 := by
  obtain ⟨m₁, f, j, L, hregs, hM⟩ := sim_entryExt hsel hg (hcode g fn hg) hB hE (oracle := oracle) cy
  have hneed : (conv k c mb {} (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (preg x))) lf).need P ≤ 8 * N := hB
  -- the Lin entry from `fr` and from the frame the machine holds differ only in dead locations
  have hu : ((conv k c mb {} (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) lf).flex P).R
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩
      ⟨g, 0, frameAt k c lo m₁ j, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩ := by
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
  have hp : Sel.PotOk P Ct ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩ :=
    ⟨by simp [hv], trivial⟩
  obtain ⟨e, t, hr, hle, hall, hend'⟩ := run_ext hk hsel hwf hcode hb hneed hu hM hp hrun hend
    (cy + ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length))
  have hpot : Sel.pot P Ct ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, Blocks.start ((conv k c mb).start P symTab)⟩ = v := by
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
      have hneed' : (conv k c mb {} (.ext g (word m₀.mem lo (N - 1))
          (fun x => m₀.regs.gpr (preg x))) lf).need P = (Lin.needs (frameModel.words k c) P.funs).getD g 0 := rfl
      have hd : (wa lo N - wa lo (N - 1)).toNat = 8 := by
        simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']
        have : lo + 8 * (N - 1) < 2 ^ 64 := by omega
        have : lo + 8 * N < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt (a := lo + 8 * (N - 1)) (by omega),
          Nat.mod_eq_of_lt (a := lo + 8 * N) (by omega)]
        omega
      rw [hd, hneed']
      omega
    · exact spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 (h.trans hM.sp)

end Call

end Millipede.X64
