module

public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.X64.AbiLaws

@[expose] public section

/-!
# A run of selected code entered by a caller outside the program

A caller outside the program may enter a function `g` of the selected program by the standard
call. The frame relation then has that caller below its bottom activation, and Lin's run starts
from `g`'s own block, placed in `g`'s frame just below the return address, with the stack oracle
that the machine run from the entry reads off the program's own calls. This module runs the
selected code from the entry until the Lin run returns from `g`, or halts. The return block then
reaches the caller's return address with the stack pointer where the caller left it, the returned
words in `rax` and `rdx`, the caller's values in all six preserved registers and the return address
still in its stack word. The machine clock grows by at most the entry sequence, the potential of
`g`'s entry, the Lin clock and eight, the most words a function returns.

The headline theorem is `call_ext`. `sim_entryExt` runs the entry sequence to a related state,
which sits at the start of the machine run because the entry passes no call. `extPkg_laws` gives
the shared simulation's laws for x64 below an outside caller, with Lin's heap kept outside the
stack window by `step_heapOut`, and `run_ext` runs that simulation to the return block. `ext_begin`
puts the entry sequence's end in the machine run, `call_ext` joins it to `run_ext`, and `run_shift`
moves the result from clock `0` to any clock. `ext_calls` reads Lin's call count off the machine
run at any running point of the Lin run. The bytes outside the stack window, which `ExtEnd`
adds to `ExtEndRegs`, are left to the footprint argument of `AbiFoot`.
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

/-! ## Lin's heap outside the stack window -/

/-- An access of `n` bytes at `a` inside a block that lies in the stack window of `N` words from
`lo` touches only addresses of the window. -/
theorem inWin_of {lo N : Nat} (hN : lo + 8 * N < 2 ^ 64) {base : UInt64} {size : Nat}
    (hb : lo ≤ base.toNat ∧ base.toNat + size ≤ lo + 8 * N) {a : UInt64} {n : Nat}
    (hd : Lin.inDataN base size a n = true) {y : UInt64} (hy : Memory.InRange a n y) :
    Memory.InRange (UInt64.ofNat lo) (8 * N) y := by
  simp only [Lin.inDataN, decide_eq_true_eq] at hd
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_ofNat'] at hy ⊢
  have := y.toNat_lt; have := a.toNat_lt
  rw [Nat.mod_eq_of_lt (a := lo) (by omega)]
  omega

/-- A Lin step from a running state writes the heap only inside the reachable blocks before or
after it, when its extern call, if any, is one of the five accepted shapes. So it keeps every
byte outside a stack window that holds those blocks. -/
theorem step_heapOut {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s s' : Lin.State}
    {lo N : Nat} (hN : lo + 8 * N < 2 ^ 64) (hs : Lin.step costModel P oracle s = some s')
    (hshape : ∀ fn sym nr x args cs, P.funs[s.fn]? = some fn →
      fn.code[s.pc]? = some (.ext sym nr x args cs) → Sel.ExtShape sym nr args)
    (hin : ∀ blk ∈ s.blocks.reach, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (hin' : ∀ blk ∈ s'.blocks.reach, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
    (y : UInt64) (hy : ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y) : s'.mem y = s.mem y := by
  unfold Lin.step at hs
  split at hs
  · cases hs; rfl
  split at hs
  · cases hs
  rename_i fn hf
  split at hs
  · cases hs
  rename_i i hi
  split at hs
  rotate_left
  · cases hs
  rename_i hm
  cases i with
  | store w a off b =>
    simp only [Lin.exec, Option.some.injEq] at hs; subst hs
    obtain ⟨blk, hb, hd⟩ := List.any_eq_true.1 (show s.blocks.holds _ _ = true from hm)
    exact store_outside _ _ _ _ _ fun hr => hy (inWin_of hN (hin blk hb) hd hr)
  | call g args d =>
    simp only [Lin.exec, Option.some.injEq] at hs; subst hs
    simp only [Blocks.enterHeap, Fill.initBlock]
    split
    · rename_i hr
      exfalso; apply hy
      refine inWin_of hN (hin' _ (Blocks.cur_mem_reach _)) (a := s.blocks.calleeBase _)
        (n := (P.funs[g]?.map (·.data)).getD 0) ?_ (by exact hr)
      simp [Lin.inDataN, Blocks.push]
    · rfl
  | ext sym nr x args cs =>
    rcases hshape fn sym nr x args cs hf hi with ⟨o, rfl, rfl, rfl⟩ | ⟨o, bs, rfl, rfl, rfl⟩ |
      ⟨o, p, l, rfl, rfl, rfl⟩ | ⟨o, rfl, rfl, rfl⟩ | ⟨o, p, l, rfl, rfl, rfl⟩ <;>
      simp only [Lin.exec, Option.some.injEq, Flat.extRun, Flat.extOutArg, Flat.extHiArg] at hs <;>
      subst hs
    all_goals try rfl
    -- a read into a buffer writes at most the buffer's bytes, which lie in a reachable block
    simp only [Lin.Instr.memOk, Lin.extMemOk, Bool.and_true] at hm
    obtain ⟨blk, hb, hd⟩ := List.any_eq_true.1 hm
    show (Flat.Heap.writeBytes _ _ _) y = _
    rw [← hwrite_eq]
    refine hwrite_apart _ _ _ _ fun i hil e => hy (inWin_of hN (hin blk hb) hd ?_)
    simp only [Flat.extCaps] at hil
    have hle := Nat.lt_of_lt_of_le hil (fitOut_one_le _ _)
    simp only [Lin.inDataN, decide_eq_true_eq] at hd
    have := hin blk hb
    subst e
    simp only [Memory.InRange]
    rw [show p.eval s.frame + UInt64.ofNat i - p.eval s.frame = UInt64.ofNat i by
      first | grind | simp, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  | ret =>
    simp only [Lin.exec] at hs
    split at hs
    · cases hs
    · cases hs; rfl
  | _ => simp only [Lin.exec, Option.some.injEq] at hs; subst hs; rfl

section Ext
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- Lin's heap `h` holds the byte of machine state `m₀` at every address outside the stack window
of `N` words from `lo`. -/
def HeapOut (lo N : Nat) (m₀ : State) (h : Flat.Heap) : Prop :=
  ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → h y = m₀.mem.bytes y

/-- Related states of x64's selected code agree on memory. -/
theorem flex_mem {bt : Sel.Bottom} {s t : Lin.State} (h : ((conv k c mb {} bt lf).flex P).R s t) :
    t.mem = s.mem := by
  change RegAlloc.Live.R P (lf.live P) s t at h
  cases hlv : lf.live P with
  | some lv => simp only [RegAlloc.Live.R, hlv] at h; exact h.mem
  | none => simp only [RegAlloc.Live.R, hlv] at h; subst h; rfl

/-- Every reachable block of a related state lies in the stack window. -/
theorem reach_win_of {bt : Sel.Bottom} {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb {} P A symTab lo N s m fn f a j) :
    ∀ blk ∈ s.blocks.reach, lo ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N := by
  intro blk hb
  simp only [Blocks.reach, hM.lent, List.append_nil] at hb
  have := framesB_blocks (by have := hM.region.top; omega) hM.frames blk hb
  omega

/-- An extern call of a related state is one of the five shapes the selector accepts. -/
theorem extShape_of {bt : Sel.Bottom} (hk : KC k c) (hsel : SelectedWith k c mb lf P A)
    (hwf : P.Wf) {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb {} P A symTab lo N s m fn f a j) (hN : (conv k c mb {} bt lf).need P ≤ 8 * N)
    {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg} {cs : Option Nat}
    (hi : fn.code[s.pc]? = some (.ext sym nr x args cs)) : Sel.ExtShape sym nr args := by
  obtain ⟨b, hC⟩ := ctx_of asmLaws hsel.sel hwf hM hi
  obtain ⟨d, hsi, -⟩ := hC.instr
  rcases (casesP (symTab := symTab) (lo := lo) (N := N) hk platOk_linux hsel hwf (by simpa using hN)).ext
    _ _ _ _ _ _ _ _ _ _ hsi with h | h
  · exact h.2
  · exact absurd h.1 (by decide)

/-- x64's package for a run on Linux below the bottom activation `bt`. It has no start states,
because such a run starts from a related state, not from the loader. Its relation is the shared
package's with Lin's heap holding the start state's bytes outside the stack window. -/
noncomputable abbrev extPkg (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) :
    Sel.SimPkg (A := arch) linux P :=
  { Sel.pkg linux (conv k c mb {} bt lf) P A symTab lo N ((conv k c mb {} bt lf).flex P) (fun _ => False)
      (counts k c mb (lf.live P)) 0 with
    Match := fun oracle m₀ s t =>
      (Sel.pkg linux (conv k c mb {} bt lf) P A symTab lo N ((conv k c mb {} bt lf).flex P)
        (fun _ => False) (counts k c mb (lf.live P)) 0).Match oracle m₀ s t ∧ HeapOut lo N m₀ s.mem }

/-- One Lin step from a state related by `extPkg` is matched by the backend's cases, when the
instruction, if a call, calls a function with code. The step writes Lin's heap only inside the
blocks before and after it, which lie in the stack window, so the heap outside the window stays. -/
theorem extPkg_step {bt : Sel.Bottom} {costModel : CostModel} (hk : KC k c)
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
      ∀ fn ins, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some ins →
        n ≤ (extPkg k c mb P A symTab lo N bt lf).counts.ins P s.fn s.pc fn ins := by
  obtain ⟨⟨hd, u, hR, hRA, fn, f, a, j, hMa⟩, hH⟩ := hM
  obtain ⟨n, m', h1, h2, h3, h4, h5⟩ :=
    (casesP hk platOk_linux hsel hwf (by simpa using hB)).step asmLaws hsel.sel hwf oracle costModel
      s s' m cy trivial u hR fn f a j hMa hRA (Sel.ownFill_ok (abi := linux) hd hsize) hs hcc
  refine ⟨n, m', h1, ?_, h3, h4, h5⟩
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

/-- x64's package below any bottom activation satisfies the laws of the shared simulation, when
the stack region has room for the bottom function's need and every own function with code has
code of positive size. A step keeps Lin's heap outside the window, because it writes only in
reachable blocks, which lie in the window (`step_heapOut`). -/
theorem extPkg_laws {bt : Sel.Bottom} (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g) (hsize : Sel.CodeSized P A)
    (hB : (conv k c mb {} bt lf).need P ≤ 8 * N) : (extPkg k c mb P A symTab lo N bt lf).Laws where
  run oracle m₀ s t h := Sel.pkg_run oracle m₀ s t h.1
  init_world _ h := h.elim
  init_sp _ h := h.elim
  root _ _ h := h.elim
  nested _ _ s t h := by
    obtain ⟨⟨-, u, hR, -, _, _, _, _, hM⟩, -⟩ := h
    exact ⟨lo, lo + 8 * N, by have := hM.nested.1; omega,
      ((conv k c mb {} bt lf).flex P).blocks hR ▸ hM.nested.2⟩
  entry _ _ h := h.elim
  step oracle m₀ costModel s s' m cy _ hM hs :=
    extPkg_step hk hsel hwf hsize hB cy hM hs fun _ g _ _ _ _ => hcode g

/-- How a run of `g` entered by an outside caller ends, as `ExtEnd` says, except for the bytes
outside the stack window: in a halted world equal to Lin's, or at the caller's return address with
the stack pointer at the window's top, Lin's world, `g`'s returned words, the caller's preserved
registers and the return address still in the window's last word. -/
def ExtEndRegs (k c : Nat) (mb : Sel.Flags) (P : Lin.Prog) (lo N g : Nat)
    (ra : UInt64) (regs : Nat → UInt64) (s : Lin.State) (t : State) : Prop :=
  if s.world.halted then t.world = s.world else
    ∃ fn, s.fn = g ∧ P.funs[s.fn]? = some fn ∧ t.regs.rip = ra ∧ t.regs.gpr .rsp = wa lo N ∧
      t.world = s.world ∧
      (∀ i, i < fn.ret.length →
        t.regs.gpr ((abiOps k c mb).resR i) = (fn.ret.map (Flat.Operand.eval s.frame)).getD i 0) ∧
      (∀ y, y < maxK → t.regs.gpr (preg y) = regs y) ∧ word t.mem lo (N - 1) = ra

/-- `ExtEndRegs` and the bytes outside the window give `ExtEnd`. -/
theorem extEnd_of_regs {g : Nat} {ra : UInt64} {regs : Nat → UInt64} {s : Lin.State} {t : State}
    (h : ExtEndRegs k c mb P lo N g ra regs s t)
    (hm : s.world.halted = false → ∀ a, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) a →
      t.mem.bytes a = s.mem a) : ExtEnd k c mb P lo N g ra regs s t := by
  unfold ExtEndRegs at h; unfold ExtEnd
  cases hh : s.world.halted
  · simp only [hh, Bool.false_eq_true, ite_false] at h ⊢
    obtain ⟨fn, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨fn, h1, h2, h3, h4, h5, h6, h7, h8, hm hh⟩
  · simp only [hh, ite_true] at h ⊢; exact h

/-- The entry of function `g` under the standard convention, called from outside the program.
From an `ExtEntry` state, `sub rsp, 8W` and the stores of `g`'s save set run, passing no direct
call, to a state related to the Lin entry of `g` at frame word `extRootWord`, with the frame that
the machine holds, the bytes of memory as the heap, `g`'s own block as the root block and the
caller below the bottom activation, and the location registers as they were. The caller's return
address is the last word of the stack window and its preserved registers are the six preserved
registers at entry. The block lies in `g`'s frame above its save words, which the entry writes, and
below the return address word. -/
theorem sim_entryExt (hsel : SelectedWith k c mb lf P A) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hcode : fn.code ≠ []) (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N)
    {oracle : Oracle} {so : StackOracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) (cy : Nat) :
    ∃ m₁ f, Sel.LegE (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
        x.regs.gpr .rsp = m₁.regs.gpr .rsp) Sel.NoCall m₀ cy
        ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) m₁ ∧
      (∀ x, m₁.regs.gpr (loc k x) = m₀.regs.gpr (loc k x)) ∧
      MatchAt (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) (lf := lf) k c mb {} P A
        symTab lo N ⟨g, 0, frameAt k c lo m₁ (extRootWord k c P g N), [], m₀.mem.bytes, m₀.world, 0,
          Blocks.start ((conv k c mb {} (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) lf).startOf
            P lo g so m₀.mem.bytes (extRootWord k c P g N))⟩ m₁ fn f m₀.regs.rip (extRootWord k c P g N) := by
  obtain ⟨-, -, -, hk, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨f, hf, hsf⟩ := hk g fn hg
  obtain ⟨a, ha', hentry, _⟩ := Sel.fn_code asmLaws hE.loaded (List.mem_of_getElem? hf) (by rw [hsf.name]; exact hE.pc)
  rw [hsf.name, hE.pc] at ha'; cases ha'
  obtain ⟨⟨hok, -⟩, -⟩ := fnOk_iff.1 hsf.ok
  have := Sel.frameW_le k c fn.frame
  obtain ⟨W, hW⟩ : ∃ W, abiW k c fn = W := ⟨_, rfl⟩
  have hjr : extRootWord k c P g N = N - (W + 1) := by
    simp only [extRootWord, calleeFn_eq hg, hW]; omega
  rw [hjr]
  have hWle : W ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := hW ▸ abiW_le k c fn
  have hdo : dataOff k c fn + fn.dataW ≤ W := hW ▸ dataOff_data k c fn
  have hroom : W + 1 ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P g
    rw [frameBytes_eq hg] at h1
    omega
  have hb : ∀ x ∈ Sel.abiSaveList k P fn, x < k ∧ x < W := by
    intro x hx
    rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
    exact hW ▸ save_bound (bt := .main) (lf := lf) hg hx
  have hbo : ∀ x ∈ Sel.abiSaveList k P fn, x < dataOff k c fn := by
    intro x hx
    rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
    exact (save_bound_off hg hx).2
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  rw [hsf.entry, selector_entry _ _ _ hcode] at he
  obtain rfl := resolveAt_ops_inv he
  rw [List.flatMap_append] at hecode
  obtain ⟨hcs, hcr⟩ := codeAt_append _ _ _ _ hecode
  have htop := hE.region.top
  have h31 : 8 * W < 2 ^ 31 := by omega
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
  -- the two legs: the frame's `sub` and the save stores, neither of which is a call
  have L1' : Sel.LegE (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) Sel.NoCall m₀ cy (entrySub k c fn).length m₂ :=
    L1.mono (fun x hx => hx.imp (fun h => h.trans (by rw [hE.sp]; congr 1; omega))
      (fun h => h.trans (hsp3.trans hsp).symm)) fun _ h => h
  have L2 : Sel.LegE (A := arch) linux oracle (fun x => x.regs.gpr .rsp = m₀.regs.gpr .rsp ∨
      x.regs.gpr .rsp = m₃.regs.gpr .rsp) Sel.NoCall m₂ (cy + (entrySub k c fn).length)
      ((Sel.abiSaveList k P fn).map fun x => Instr.store (slotMem x) (preg x)).length m₃ :=
    ⟨hrun3, hall3.mono fun x hx => Or.inr (hx.trans hsp3.symm), Sel.RunBefore.of_keep laws hrun3 hall3⟩
  have L := L1'.trans L2
  rw [List.length_map] at L
  have hF0 : Memory.Frame m₀.mem m₃.mem := by rw [← hmem]; exact hF3
  have hregs : ∀ x, m₃.regs.gpr (loc k x) = m₀.regs.gpr (loc k x) := fun x => by
    rw [hg3, hg2 _ (loc_ne_rsp k x)]
  refine ⟨m₃, f, L, hregs, ?_⟩
  refine ⟨hw3.trans (hw.trans rfl), hE.running, hwx3, loaded_frame hE.loaded hE.wx hF0, hR3, hg, hf,
    by rw [hsf.name]; exact hE.pc, trivial, Nat.zero_le _, ?_,
    show m₃.regs.gpr .rsp = _ by rw [hsp3]; exact hsp, ?_, rfl,
    fun _ _ _ _ => trivial, fun y _ _ => by rw [hg3, hg2 _ (preg_ne (r := .rsp) rfl)], trivial,
    fun _ _ h => h.elim, rfl⟩
  · show m₃.regs.rip = m₀.regs.rip + UInt64.ofNat (f.labelOff 0)
    rw [hrip3, hrip2]
    simp only [Asm.Fn.labelOff, hsf.entry, Asm.blocksOff, Nat.add_zero, selector_entry _ _ _ hcode,
      seqSize_ops, List.flatMap_append, List.length_append, UInt64.ofNat_add, UInt64.add_assoc]
    rfl
  · refine ⟨rfl, ?_, ?_, fun x hx => ?_⟩
    · -- `g`'s block holds the caller's bytes, since the entry writes only save words below it
      have hdw := fn.data_le_dataW
      show BlockOk m₃.mem m₀.mem.bytes (wa lo (N - (W + 1) + dataOff k c (calleeFn P g)))
        (calleeFn P g).data
      rw [calleeFn_eq hg]
      refine blockOk_congr (w := fn.dataW) (fun t ht => ?_) hdw hF0 (fun i hi1 hi2 => ?_) fun _ _ => rfl
      · have hR := hE.region.rw (8 * (N - (W + 1) + dataOff k c fn) + t) (by omega)
        rw [Sel.wa_add, Nat.add_assoc]
        exact ⟨hR.1, hR.2, rfl⟩
      · rw [hq3 i (by omega) (fun y hy => by have := hbo y hy; omega), hmem]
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
            rw [← saveList_abi (c := c) (pl := {}) (bt := .ext g (word m₀.mem lo (N - 1))
              (fun x => m₀.regs.gpr (preg x))) (lf := lf) (mb := mb) hg]; exact mem_saveList.2 hs
          have hx' : x < k := hx
          rw [hv3 x hy, hg2 _ (by rw [← loc_of_lt hx']; exact loc_ne_rsp k x)]
        · show m₃.regs.gpr (loc k x) = _
          rw [hregs x, loc_of_lt (show x < k from hx)]
    · show (if x < k + c then m₃.regs.gpr (loc k x) else _) = frameAt k c lo m₃ (N - (W + 1)) x
      rfl

/-- The selected code under the standard convention, entered by an outside caller that left
return address `ra` and preserved registers `regs`, runs from a state related by `extPkg` with a
certified potential to the end of the Lin run: to the caller's return address once Lin reaches
`ret` with no activation suspended, or to a halted world when Lin halts. Every state of the run is
within the stack bound, the machine executes at most the Lin clock's advance plus the starting
potential and eight, the most words a function returns, and a running Lin end keeps the start's
bytes outside the stack window in its heap. -/
theorem run_ext (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g) (hsize : Sel.CodeSized P A)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {ra : UInt64} {regs : Nat → UInt64}
    (hB : (conv k c mb {} (.ext g ra regs) lf).need P ≤ 8 * N)
    {oracle : Oracle} {m₀ m : State} {s₀ s : Lin.State} {d cy : Nat}
    (hM : (extPkg k c mb P A symTab lo N (.ext g ra regs) lf).Match oracle m₀ s₀ (m, cy))
    (hp : Sel.PotOk P Ct s₀)
    (hrun : (Lin.sem costModel P).run oracle s₀ d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) :
    ∃ e t, M.run oracle (m, cy) e = some t ∧
      (t.2 : Int) + s₀.clock ≤ cy + Sel.pot P Ct s₀ + s.clock + 8 ∧
      RunAll oracle (SpBound (conv k c mb {} (.ext g ra regs) lf) P lo N) (m, cy) e ∧
      ExtEndRegs k c mb P lo N g ra regs s t.1 ∧ (s.world.halted = false → HeapOut lo N m₀ s.mem) := by
  have hS := extPkg_laws (symTab := symTab) (lo := lo) hk hsel hwf hcode hsize hB
  obtain ⟨-, u₀, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1
  obtain ⟨e, ⟨m₁, c₁⟩, q₁, hrun₁, hR₁, hle₁, hall₁⟩ :=
    Sel.rcRun_all (S := extPkg k c mb P A symTab lo N (.ext g ra regs) lf) (t := (m, cy)) hS hb trivial d
      (Or.inl ⟨hM, hp, rfl⟩)
      (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp) hrun
  rcases hR₁ with ⟨⟨⟨-, u, hu, -, fn, f, a, j, hMu⟩, hH⟩, hpu, rfl⟩ | ⟨hh, hw, rfl⟩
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
      hall₁.add hrun₁ (L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hMu h1 h2 h3), ?_,
      fun _ => hH⟩
    · have hn' : (n : Int) ≤ v + fn.ret.length := by
        have : (n : Int) ≤ ((counts k c mb (lf.live P)).ins P u.fn u.pc fn .ret : Int) := by
          exact_mod_cast hn
        omega
      push_cast
      omega
    · simp only [ExtEndRegs, hrunning, Bool.false_eq_true, ite_false]
      refine ⟨fn, by have h := hMu.chain; rw [hstu] at h; exact hfu.symm.trans h, by rw [← hfu]; exact hMu.hfn,
        hpc, hsp, by rw [hwt, hMu.world, hwu], fun i hi => ?_, fun y hy => ?_, ?_⟩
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
  · -- Lin halts
    refine ⟨e, (m₁, c₁), hrun₁, by have := hh; omega, hall₁, ?_, fun h => by rw [hh] at h; cases h⟩
    simp only [ExtEndRegs, hh, ite_true]
    exact hw

/-- The machine's run does not read its clock: from clock `c + d` it reaches the states it reaches
from clock `c`, each `d` later. -/
theorem run_shift (oracle : Oracle) (d : Nat) : ∀ (n : Nat) (m : State) (c : Nat),
    M.run oracle (m, c + d) n = (M.run oracle (m, c) n).map fun t => (t.1, t.2 + d)
  | 0, _, _ => rfl
  | n + 1, m, c => by
    have hstep : M.step oracle (m, c + d) = (M.step oracle (m, c)).map fun t => (t.1, t.2 + d) := by
      show (if m.world.halted then some (m, c + d)
          else (isa.step (linux.trap oracle) m).map (fun s' => (s', c + d + 1))) =
        Option.map _ (if m.world.halted then some (m, c)
          else (isa.step (linux.trap oracle) m).map (fun s' => (s', c + 1)))
      split
      · rfl
      · cases isa.step (linux.trap oracle) m with
        | none => rfl
        | some x => exact congrArg (fun n => some (x, n)) (Nat.add_right_comm c d 1)
    show (M.step oracle (m, c + d)).bind (fun s' => M.run oracle s' n) =
      ((M.step oracle (m, c)).bind (fun s' => M.run oracle s' n)).map _
    rw [hstep]
    cases M.step oracle (m, c) with
    | none => rfl
    | some t => exact run_shift oracle d n t.1 t.2

end Ext

section Call
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn}

/-- The convention of x64's selected code entered at function `g` by an outside caller from
machine state `m₀`: the caller's return address is the last word of the stack window and its
preserved registers are `m₀`'s. -/
abbrev extConv (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (lo N g : Nat) (m₀ : State) :
    Sel.Conv arch :=
  conv k c mb {} (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) lf

/-- Lin's entry of function `g` called from outside the program from machine state `m₀` with frame
`fr`: the bytes of memory as the heap, `m₀`'s world, and the start rooted at `g`'s own block at
word `extRootWord` with the stack oracle of the program's machine run from `m₀`. -/
noncomputable abbrev extLin (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N g : Nat) (oracle : Oracle) (m₀ : State)
    (fr : Flat.Frame) : Lin.State :=
  ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0,
    Blocks.start ((extConv k c mb lf lo N g m₀).startOf P lo g
      (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle m₀.mem.bytes
      (extRootWord k c P g N))⟩

/-- The entry sequence of function `g` called from outside the program runs from an `ExtEntry`
state with clock `0` to a state related by `extPkg` to Lin's entry `extLin`, within the stack bound
throughout. The entry sequence passes no counted call, so Lin's entry sits at the start of the
program's machine run with no calls counted, and Lin's frame `fr` differs from the frame that the
machine holds only in locations dead at `g`'s entry. -/
theorem ext_begin (hsel : SelectedWith k c mb lf P A) {g : Nat} (hcode : Sel.HasCode P g)
    {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) :
    ∃ m₁, M.run oracle (m₀, 0) ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) =
        some (m₁, (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) ∧
      RunAll oracle (SpBound (extConv k c mb lf lo N g m₀) P lo N) (m₀, 0)
        ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) ∧
      (extPkg k c mb P A symTab lo N (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) lf).Match
        oracle m₀ (extLin k c mb lf P A symTab lo N g oracle m₀ fr)
        (m₁, (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) := by
  obtain ⟨m₁, f, L, hregs, hM⟩ := sim_entryExt (lf := lf) hsel hg (hcode fn hg) hB hE (oracle := oracle)
    (so := (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle) 0
  generalize hSt : Blocks.start ((extConv k c mb lf lo N g m₀).startOf P lo g
      (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle m₀.mem.bytes
      (extRootWord k c P g N)) = st at hM
  have hL : M.run oracle (m₀, 0) ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) =
      some (m₁, (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) := by simpa using L.run
  refine ⟨m₁, hL, L.all.mono fun x hx => ?_, ?_⟩
  · -- the leg stays within the stack bound: at the entry `rsp` is one word below the window's top
    rcases hx with h | h
    · show (wa lo N - x.regs.gpr .rsp).toNat ≤ _
      rw [h, hE.sp]
      have h1 := Lin.frameBytes_le (frameModel.words k c) P g
      rw [frameBytes_eq hg] at h1
      have htop := hE.region.top
      have hN : 1 ≤ N := by omega
      have hneed' : (extConv k c mb lf lo N g m₀).need P =
          (Lin.needs (frameModel.words k c) P.funs).getD g 0 := rfl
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
  -- the Lin entry from `fr` and from the frame the machine holds differ only in dead locations
  have hu : ((extConv k c mb lf lo N g m₀).flex P).R
      ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0, st⟩
      ⟨g, 0, frameAt k c lo m₁ (extRootWord k c P g N), [], m₀.mem.bytes, m₀.world, 0, st⟩ := by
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
      show frameAt k c lo m₁ _ x = fr x
      simp only [frameAt, hxk, ite_true, hx', hregs]
  -- the entry leg passes no counted entry, so Lin's entry sits in the machine run
  have h0 : (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).state 0 =
    some (m₀, 0) := rfl
  have hst := Sel.machRun_state_add h0 hL
  rw [Nat.zero_add] at hst
  have hcnt := Sel.entryCount_none (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀)
    (k := 0) (n := (entrySub k c fn).length + (Sel.abiSaveList k P fn).length) fun i hi => by
      obtain ⟨t, ht⟩ := Sel.M_run_mid (A := arch) (abi := linux) (oracle := oracle) (m' := m₁) (m := m₀)
        (c := 0) (n' := i) (by rw [Nat.zero_add]; exact hL) (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add h0 ht)).trans
        (Sel.quiet_of_noCall (P := P) (AP := A) (symTab := symTab) L.quiet i hi _ ht)
  rw [Nat.zero_add] at hcnt
  subst hSt
  exact ⟨⟨hE.distinct, _, hu, ⟨hst, rfl, (hcnt.trans rfl).symm⟩, fn, f, _, _, hM⟩, fun _ _ => rfl⟩

/-- A call of function `g` under the standard convention from outside the program, up to the
bytes outside the stack window. From an `ExtEntry` state, whenever the Lin run of `g` from a frame
that agrees with the location registers on every location live at `g`'s entry, the bytes of memory
and the world, and the start rooted at `g`'s own block with the stack oracle of the machine run
from the entry, reaches `ret` with nothing suspended or halts, the machine runs to the end that
`ExtEndRegs` describes, and a running Lin end has the entry's bytes outside the window in its heap.
Every state of the run is within the stack bound, and the machine executes at most `g`'s entry
sequence, the certified potential of `g`'s entry, the Lin clock and eight more instructions.
The entry sequence puts Lin's entry at the start of the machine run whose counted entries give the
stack oracle (`ext_begin`), `run_ext` runs on to the end, and the clock is then shifted from `0`
to `cy` (`run_shift`). -/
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
    (hrun : (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s)
    (hend : s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret)
    (cy : Nat) :
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v +
        s.clock + 8 ∧
      RunAll oracle (SpBound (extConv k c mb lf lo N g m₀) P lo N) (m₀, cy) e ∧
      ExtEndRegs k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (s.world.halted = false → HeapOut lo N m₀ s.mem) := by
  -- the run from clock `0`, shifted to `cy` at the end
  suffices H : ∃ e t, M.run oracle (m₀, 0) e = some t ∧
      (t.2 : Int) ≤ ((entrySub k c fn).length + (Sel.abiSaveList k P fn).length) + v + s.clock + 8 ∧
      RunAll oracle (SpBound (extConv k c mb lf lo N g m₀) P lo N) (m₀, 0) e ∧
      ExtEndRegs k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x)) s t.1 ∧
      (s.world.halted = false → HeapOut lo N m₀ s.mem) by
    obtain ⟨e, t, hr, hle, hall, hend', hheap⟩ := H
    have hsh := run_shift oracle cy e m₀ 0
    rw [Nat.zero_add, hr] at hsh
    refine ⟨e, (t.1, t.2 + cy), hsh, by push_cast; omega, fun i hi t' ht => ?_, hend', hheap⟩
    have := run_shift oracle cy i m₀ 0
    rw [Nat.zero_add, ht] at this
    cases hq : M.run oracle (m₀, 0) i with
    | none => rw [hq] at this; cases this
    | some q =>
      rw [hq] at this; cases this
      exact hall i hi q hq
  -- the entry sequence, then the simulation from Lin's entry
  obtain ⟨m₁, hL, hall₀, hM⟩ := ext_begin hsel (hcode g) hg hB hE hfr (oracle := oracle)
  have hp : Sel.PotOk P Ct (extLin k c mb lf P A symTab lo N g oracle m₀ fr) := ⟨by simp [hv], trivial⟩
  obtain ⟨e, t, hr, hle, hall, hend', hheap⟩ := run_ext hk hsel hwf hcode hE.sized hb hB hM hp hrun hend
  have hpot : Sel.pot P Ct (extLin k c mb lf P A symTab lo N g oracle m₀ fr) = v := by
    simp [Sel.pot, hv, Sel.stackPot]
  refine ⟨_ + e, t, by rw [Sem.run_add_of hL]; exact hr, ?_, RunAll.add hall₀ hL hall, hend', hheap⟩
  simp only [hpot] at hle; push_cast at hle ⊢; omega

/-- A Lin run of `g` called from outside the program that has not halted has made as many calls as
the program's machine run from the entry has counted entries before some state of that run. The
simulation of `extPkg` runs from Lin's entry (`ext_begin`) along the Lin run, and the related pair
it reaches sits in the machine run with Lin's call count. -/
theorem ext_calls (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {v : Int} (hv : Ct g 0 = some v)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x))
    {d : Nat} {s : Lin.State}
    (hrun : (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s)
    (hs : s.world.halted = false) :
    ∃ e t, (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).state e = some t ∧
      (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).entryCount e =
        s.blocks.calls := by
  obtain ⟨m₁, -, -, hM⟩ := ext_begin hsel (hcode g) hg hB hE hfr (oracle := oracle)
  have hS := extPkg_laws (symTab := symTab) (lo := lo) hk hsel hwf hcode hE.sized
    (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) hB
  obtain ⟨-, _u, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1
  obtain ⟨_e, t, _q, -, hR, -, -⟩ := Sel.rcRun_all (S := extPkg k c mb P A symTab lo N _ lf) hS hb trivial d
    (Or.inl ⟨hM, ⟨by simp [hv], trivial⟩, rfl⟩)
    (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp) hrun
  rcases hR with ⟨⟨⟨-, u, hu, hRA, -⟩, -⟩, -, -⟩ | ⟨hh, -, -⟩
  · exact ⟨t.2, t, hRA.state, by rw [← hRA.calls, ((extConv k c mb lf lo N g m₀).flex P).blocks hu]⟩
  · rw [hs] at hh; cases hh

/-- A Lin state related by `extPkg` keeps its blocks apart, because its live blocks are nested in
the stack window and none is lent. -/
theorem extPkg_sep {bt : Sel.Bottom} {oracle : Oracle} {m₀ : State} {s : Lin.State} {t : M.State}
    (hM : (extPkg k c mb P A symTab lo N bt lf).Match oracle m₀ s t) : s.blocks.Sep := by
  obtain ⟨⟨-, u, hu, -, _, _, _, _, hMa⟩, -⟩ := hM
  have hb : u.blocks = s.blocks := ((conv k c mb {} bt lf).flex P).blocks hu
  obtain ⟨htop, hn⟩ := hMa.nested
  rw [← hb]
  exact NestedList.sep hn (by omega) hMa.lent

/-- Every state of the Lin run of `g` called from outside the program keeps its blocks apart, so the
machine's own placement of the blocks is one from which the run keeps them apart. A running state
is related by `extPkg` (`extPkg_sep`), and a step that halts keeps the blocks of the state before
it. -/
theorem ext_sep (hk : KC k c) (hsel : SelectedWith k c mb lf P A) (hwf : P.Wf)
    (hcode : ∀ g, Sel.HasCode P g)
    {costModel : CostModel} {Ct : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true)
    {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn)
    (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N) {v : Int} (hv : Ct g 0 = some v)
    {oracle : Oracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) {fr : Flat.Frame}
    (hfr : ∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) :
    ∀ d s, (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d = some s →
      s.blocks.Sep := by
  obtain ⟨m₁, -, -, hM⟩ := ext_begin hsel (hcode g) hg hB hE hfr (oracle := oracle)
  have hS := extPkg_laws (symTab := symTab) (lo := lo) hk hsel hwf hcode hE.sized
    (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (preg x))) hB
  obtain ⟨-, _u, -, -, fn₀, f₀, a₀, j₀, hM₀⟩ := id hM.1
  -- each state of the run is related by `extPkg` or halted
  have hR := fun d s (h : (Lin.sem costModel P).run oracle (extLin k c mb lf P A symTab lo N g oracle m₀ fr) d =
      some s) => Sel.rcRun_all (S := extPkg k c mb P A symTab lo N _ lf) hS hb trivial d
    (Or.inl ⟨hM, ⟨by simp [hv], trivial⟩, rfl⟩)
    (spBound_of_match hM₀ (Nat.le_refl _) (matchAt_room hM₀).1 hM₀.sp) h
  intro d
  induction d with
  | zero => intro s h; cases h; exact extPkg_sep hM
  | succ d ih =>
    intro s h
    obtain ⟨_e, _t, _q, -, hRs, -, -⟩ := hR _ _ h
    rcases hRs with ⟨hMs, -, -⟩ | ⟨hh, -, -⟩
    · exact extPkg_sep hMs
    -- a halted state has the blocks of the state before it
    rw [Sem.run_add] at h
    obtain ⟨s₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s₂, hs, h0⟩ := Sem.run_succ_some h₂
    cases h0
    change Lin.step costModel P oracle s₁ = some _ at hs
    cases hh₁ : s₁.world.halted
    · rw [Lin.step_halt_blocks hs hh₁ hh]; exact ih s₁ h₁
    · rw [Lin.step_halted costModel P oracle s₁ hh₁] at hs
      cases hs; exact ih _ h₁

end Call

end Millipede.X64
