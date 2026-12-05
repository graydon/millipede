module

public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.X64.AbiLaws

@[expose] public section

/-!
# A run of selected code entered by a caller outside the program

A caller outside the program may enter a function `g` of the selected program by the standard
call. The frame relation then has that caller below its bottom activation, and Lin's run starts
from `g`'s own block, placed in `g`'s frame just below the return address, with the stack oracle
that the machine run from the entry reads off the program's own calls. This module proves the
start of that run, from which the open run of Millipede/Link/OpenRun.lean goes on.

`sim_entryExt` runs the entry sequence to a related state, which sits at the start of the machine
run because the entry passes no call, and `ext_begin` puts the entry sequence's end in the machine
run. A Lin step keeps Lin's heap outside the stack window (`step_heapOut`), and `run_shift` moves a
run from clock `0` to any clock. How such a run ends is `ExtEnd`, and `extEnd_of_regs` gives it from
the registers at the end (`ExtEndRegs`) and the bytes outside the stack window.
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
      (∀ y, y < maxK + 1 → t.regs.gpr (keptReg y) = regs y) ∧ word t.mem lo (N - 1) = ra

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
From an `ExtEntry` state, the entry sequence runs, passing no direct call, to a state related to
the Lin entry of `g` at frame word `extRootWord`, with the frame that the machine holds, the bytes
of memory as the heap, `g`'s own block as the root block and the caller below the bottom
activation, and the location registers as they were. The caller's return address is the last word
of the stack window, its frame pointer is the word below it, and its kept registers are the
preserved registers and `rbp` at entry. The block lies in `g`'s frame above its save words, which
the entry writes, and below the saved frame pointer. -/
theorem sim_entryExt (hsel : SelectedWith k c mb lf P A) {g : Nat} {fn : Lin.Fn}
    (hg : P.funs[g]? = some fn) (hcode : fn.code ≠ []) (hB : (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N)
    {oracle : Oracle} {so : StackOracle} {m₀ : State} (hE : ExtEntry k c mb P A symTab lo N g m₀) (cy : Nat) :
    ∃ m₁ f, Sel.LegE (A := arch) linux oracle (SpFrom lo N (extRootWord k c P g N)) Sel.NoCall m₀ cy
        (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length m₁ ∧
      (∀ x, m₁.regs.gpr (loc k x) = m₀.regs.gpr (loc k x)) ∧
      MatchAt (bt := .ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x))) (lf := lf) k c mb {} P A
        symTab lo N ⟨g, 0, frameAt k c lo m₁ (extRootWord k c P g N), [], m₀.mem.bytes, m₀.world, 0,
          Blocks.start ((conv k c mb {} (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x))) lf).startOf
            P lo g so m₀.mem.bytes (extRootWord k c P g N))⟩ m₁ fn f m₀.regs.rip (extRootWord k c P g N) := by
  obtain ⟨-, -, -, hk, -⟩ := Sel.select_spec hsel.sel
  obtain ⟨f, hf, hsf⟩ := hk g fn hg
  obtain ⟨a, ha', hentry, _⟩ := Sel.fn_code asmLaws hE.loaded (List.mem_of_getElem? hf) (by rw [hsf.name]; exact hE.pc)
  rw [hsf.name, hE.pc] at ha'; cases ha'
  obtain ⟨⟨hok, -⟩, -⟩ := fnOk_iff.1 hsf.ok
  have hkK : k ≤ maxK := (fnOk_iff.1 hsf.ok).2.1.1
  have := Sel.frameW_le k c fn.frame
  obtain ⟨W, hW⟩ : ∃ W, abiW k c fn = W := ⟨_, rfl⟩
  have hjr : extRootWord k c P g N = N - (W + 2) := by
    simp only [extRootWord, calleeFn_eq hg, hW]; omega
  rw [hjr]
  have hWle : W ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := hW ▸ abiW_le k c fn
  have hdo : dataOff k c fn + fn.dataW ≤ W := hW ▸ dataOff_data k c fn
  have hroom : W + 2 ≤ N := by
    have h1 := Lin.frameBytes_le (frameModel.words k c) P g
    rw [frameBytes_eq hg] at h1
    omega
  have hb : ∀ x ∈ Sel.abiSaveList k P fn, x < k ∧ saveBase k c fn + x < W := by
    intro x hx
    rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
    exact hW ▸ save_bound (bt := .main) (lf := lf) hg hx
  have hbo : ∀ x ∈ Sel.abiSaveList k P fn, saveBase k c fn + x < dataOff k c fn := by
    intro x hx
    rw [← saveList_abi (mb := mb) (pl := {}) (bt := .main) (lf := lf) hg] at hx
    exact (save_bound_off hg hx).2
  obtain ⟨ie, he, hecode⟩ := seqAt_x64 hentry
  rw [hsf.entry, selector_entry _ _ _ hcode] at he
  obtain rfl := resolveAt_ops_inv he
  rw [hW] at hecode ⊢
  have htop := hE.region.top
  have h31 : 8 * W < 2 ^ 31 := by omega
  -- the entry runs from the return-address word `N - 1` to the frame at `N - (W + 2)`
  obtain ⟨m₁, L, hrip1, E⟩ := run_entryIs (oracle := oracle) (cy := cy) (j := N - (W + 2))
    (fun x hx => (hb x hx).2) (by rw [hE.sp]; congr 1; omega) (by omega) h31 hecode hE.region hE.wx
    hE.running
  have hregs : ∀ x, m₁.regs.gpr (loc k x) = m₀.regs.gpr (loc k x) := fun x =>
    E.regs _ (loc_ne_rsp k x) (loc_ne_rbp k x)
  refine ⟨m₁, f, L.mono (fun _ h => h) (fun _ h => h.1), hregs, ?_⟩
  refine ⟨E.world, hE.running, E.frame.wxorx hE.wx, loaded_frame hE.loaded hE.wx E.frame, E.region, hg,
    hf, by rw [hsf.name]; exact hE.pc, trivial, Nat.zero_le _, ?_, E.sp, ?_, rfl,
    fun _ _ _ _ => trivial, fun y _ hy => by
      show _ = m₀.regs.gpr (keptReg y)
      rw [E.regs _ (preg_ne (r := .rsp) rfl) (preg_ne_rbp _), keptReg_of_lt hy], trivial,
    fun _ _ h => h.elim, rfl⟩
  · show m₁.regs.rip = m₀.regs.rip + UInt64.ofNat (f.labelOff 0)
    rw [hrip1]
    simp only [Asm.Fn.labelOff, hsf.entry, Asm.blocksOff, Nat.add_zero, selector_entry _ _ _ hcode,
      seqSize_ops, hW]
  · refine ⟨rfl, ?_, ?_, fun x hx => ?_⟩
    · -- `g`'s block holds the caller's bytes, since the entry writes only save words below it
      have hdw := fn.data_le_dataW
      show BlockOk m₁.mem m₀.mem.bytes (wa lo (N - (W + 2) + dataOff k c (calleeFn P g)))
        (calleeFn P g).data
      rw [calleeFn_eq hg]
      refine blockOk_congr (w := fn.dataW) (fun t ht => ?_) hdw E.frame (fun i hi1 hi2 => ?_) fun _ _ => rfl
      · have hR := hE.region.rw (8 * (N - (W + 2) + dataOff k c fn) + t) (by omega)
        rw [Sel.wa_add, Nat.add_assoc]
        exact ⟨hR.1, hR.2, rfl⟩
      · rw [E.rest i (by omega) (by omega) (fun y hy => by have := hbo y hy; omega)]
    · -- the outside caller below the bottom activation
      show _ + (abiW k c (calleeFn P g) + 2) = N ∧ _
      rw [calleeFn_eq hg, hW]
      refine ⟨by omega, rfl, ?_, fun x hx => ?_, ?_⟩
      · show (if false = true then _ else word m₁.mem lo (N - (W + 2) + (abiW k c (calleeFn P g) + 1))) = _
        rw [calleeFn_eq hg, hW, ite_eq_right (by decide), show N - (W + 2) + (W + 1) = N - 1 by omega,
          E.rest _ (by omega) (by omega) (fun y hy => by have := hb y hy; omega)]
      · simp only [callerView, conv_saveB, calleeFn_eq hg]
        split
        · rename_i hs
          have hy : x ∈ Sel.abiSaveList k P fn := by
            rw [← saveList_abi (c := c) (pl := {}) (bt := .ext g (word m₀.mem lo (N - 1))
              (fun x => m₀.regs.gpr (keptReg x))) (lf := lf) (mb := mb) hg]; exact mem_saveList.2 hs
          have hx' : x < k := hx
          rw [E.saves x hy, keptReg_of_lt (by omega)]
        · show m₁.regs.gpr (loc k x) = _
          rw [hregs x, loc_of_lt (show x < k from hx), keptReg_of_lt (by have : x < k := hx; omega)]
      · -- the word above the frame holds the caller's frame pointer
        rw [conv_botKeep, hW]; exact E.saved
    · show (if x < k + c then m₁.regs.gpr (loc k x) else _) = frameAt k c lo m₁ (N - (W + 2)) x
      rfl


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
  conv k c mb {} (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x))) lf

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
    ∃ m₁, M.run oracle (m₀, 0) ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) =
        some (m₁, (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) ∧
      RunAll oracle (SpBound (extConv k c mb lf lo N g m₀) P lo N) (m₀, 0)
        ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) ∧
      (extPkg k c mb P A symTab lo N (.ext g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x))) lf).Match
        oracle m₀ (extLin k c mb lf P A symTab lo N g oracle m₀ fr)
        (m₁, (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) := by
  obtain ⟨m₁, f, L, hregs, hM⟩ := sim_entryExt (lf := lf) hsel hg (hcode fn hg) hB hE (oracle := oracle)
    (so := (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle) 0
  generalize hSt : Blocks.start ((extConv k c mb lf lo N g m₀).startOf P lo g
      (Sel.ownRun linux (extConv k c mb lf lo N g m₀) P A symTab oracle m₀).oracle m₀.mem.bytes
      (extRootWord k c P g N)) = st at hM
  have hL : M.run oracle (m₀, 0) ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) =
      some (m₁, (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) := by simpa using L.run
  -- every state of the entry has `rsp` between the frame and the window's top
  refine ⟨m₁, hL, L.all.mono fun x ⟨i, h1, h2, h3⟩ => spBound_of_match hM h1 h2 h3, ?_⟩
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
    (k := 0) (n := (entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) fun i hi => by
      obtain ⟨t, ht⟩ := Sel.M_run_mid (A := arch) (abi := linux) (oracle := oracle) (m' := m₁) (m := m₀)
        (c := 0) (n' := i) (by rw [Nat.zero_add]; exact hL) (Nat.le_of_lt hi)
      exact (Sel.machRun_entryAt (Sel.machRun_state_add h0 ht)).trans
        (Sel.quiet_of_noCall (P := P) (AP := A) (symTab := symTab) L.quiet i hi _ ht)
  rw [Nat.zero_add] at hcnt
  subst hSt
  exact ⟨⟨hE.distinct, _, hu, ⟨hst, rfl, (hcnt.trans rfl).symm⟩, fn, f, _, _, hM⟩, fun _ _ => rfl⟩


end Call

end Millipede.X64
