module

public import Millipede.Target.X64.SelOkBin

/-!
# x86-64's division and the high word of a product

This module proves that the x86-64 wide-register binary patterns `selectDiv` and `selectMulHi`,
which clobber `rax` and `rdx`, compute Lin's semantics while preserving live values in `rax` and
`rdx` across their save slots. `Millipede.Target.X64.SelOk` uses `bin_div` and `bin_mulhu` to
discharge the `udiv`, `urem`, `sdiv`, `srem`, and `mulhu` arms of `SelTarget.Patterns.bin_runs`.

## Theorem map

- `run_saves` and `run_restores` save and restore the live subset of `{rax, rdx}` as `StraightRun`
  segments.
- `wide_start` and `wide_finish_runs` bracket any wide operation around `WideBracket`, reusing
  `finish_straight` from `SelOkPieces`.
- `div_runs` composes the setup, zero test, conditional `SkipIf` around `div`/`idiv`, and
  `wide_finish_runs` into `BinDoneSite`.
- `sign_fix` and `signFix_value` prove that `signFix` turns divisor `-1` into `+1` on negated
  operands so `idiv` never overflows.
- `bin_div` and `bin_mulhu` are the public headline theorems consumed by `SelOk.bin_runs`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes BlockRuns SkipIf spIn_base)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Save-slot offsets and register-save helpers -/

/-- The save slots of `rax` and `rdx` sit at the first and third save-slot positions inside the
frame when the frame uses 8-byte words and allocates all save slots. -/
private theorem saveOffset_ok (ctx : SelCtx) (hwb : ctx.frame.wordBytes = 8)
    (slots : ctx.frame.saveSlots = saveOrder.length) :
    saveOffset ctx .rax = 8 * ctx.frame.outArgWords ∧
      saveOffset ctx .rdx = 8 * ctx.frame.outArgWords + 16 ∧
      8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.stackBytes := by
  have below := ctx.frame.data_below_saved
  have rdxIdx : List.idxOf Reg.rdx saveOrder = 2 := by decide
  refine
    ⟨by simp [saveOffset, Frame.saveOffset, hwb, saveOrder], by
      simp [saveOffset, Frame.saveOffset, hwb, rdxIdx], ?_⟩
  simp only [Frame.stackBytes, Frame.rbpOffset, Frame.dataOffset, roundUp16, hwb, slots, saveOrder,
    List.length_cons, List.length_nil] at below ⊢
  omega

/-- The three registers a wide operation may clobber between `wideStart` and `wideRestore`. -/
private def wideRegs : List Reg :=
  [.r11, .rax, .rdx]

/-- Setting `rax`, `rdx`, `r11`, `flags`, and `rip` writes only `wideRegs` and leaves memory
unchanged. -/
private theorem writes_wideRegs (state : MachState) (raxVal rdxVal r11Val : BitVec 64)
    (flags : Flags) :
    target.Writes wideRegs [] state
      { ((state.setReg .rax raxVal).setReg .rdx rdxVal).setReg .r11 r11Val with
        flags, rip := state.rip } := by
  have s1 := writes_setReg state .rax raxVal
  have s2 := writes_setReg (state.setReg .rax raxVal) .rdx rdxVal
  have s3 :=
    writes_ripFlags (writes_setReg ((state.setReg .rax raxVal).setReg .rdx rdxVal) .r11 r11Val)
      state.rip flags
  exact writes_mono (writes_trans (writes_trans s1 s2) s3) (by simp [wideRegs]) (by simp)

/-- Preconditions for `run_saves` storing live wide registers to their save slots. This is
proof-only evidence. -/
private structure SaveReady (ctx : SelCtx) (base : BitVec 64) (kept : List Reg)
    (state : MachState) : Prop where
  /-- `state` lies in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- the frame uses 8-byte words -/
  wordBytes : ctx.frame.wordBytes = 8
  /-- all save slots are allocated -/
  saveSlots : ctx.frame.saveSlots = saveOrder.length
  /-- no register is saved twice -/
  nodup : kept.Nodup
  /-- every register to save is `rax` or `rdx` and holds a defined word -/
  regs : ∀ r ∈ kept, (r = .rax ∨ r = .rdx) ∧ (state.regs r).isSome

/-- Storing the live subset `kept ⊆ {rax, rdx}` to their save slots runs straight, writes only
those save-slot words, and leaves each register's word in its slot. -/
private theorem run_saves {ctx : SelCtx} {base : BitVec 64} (kept : List Reg) (state : MachState)
    (ready : SaveReady ctx base kept state) :
    ∃ next,
      StraightRun target (kept.map fun r => .store64 (slotMem (saveOffset ctx r)) r)
          ⟨[], kept.map fun r => base.toNat + saveOffset ctx r⟩ state next ∧
        ∀ r ∈ kept, target.spotValue next (.slot (saveOffset ctx r)) = state.regs r := by
  induction kept generalizing state with
  | nil => exact ⟨state, StraightRun.refl target state, by simp⟩
  | cons r rest
    ih =>
    obtain ⟨hrax, hrdx, hfits⟩ := saveOffset_ok ctx ready.wordBytes ready.saveSlots
    have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
    have hr : r = .rax ∨ r = .rdx := (ready.regs r (by simp)).1
    have offsetFits : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by
      rcases hr with rfl | rfl <;> omega
    obtain ⟨val, held⟩ := Option.isSome_iff_exists.mp (ready.regs r (by simp)).2
    have hwr0 : state.mem.writable base.toNat ctx.frame.stackBytes = true := ready.body.writable
    have hwr : state.mem.writable (base.toNat + saveOffset ctx r) 8 = true :=
      SelTarget.writable_sub hwr0 (by omega) (by omega)
    obtain ⟨m1, r1, hslot1⟩ :=
      hoare_storeSlot (offset := saveOffset ctx r) (addr := base.toNat + saveOffset ctx r) (src :=
        r) (value := val) state ⟨addr_rsp ready.body.sp (by omega), hwr, held⟩
    have body1 : target.InBody base ctx.frame.stackBytes m1 := r1.inBody ready.body
    obtain ⟨next, rRest, hsavedRest⟩ :=
      ih m1
        ⟨body1, ready.wordBytes, ready.saveSlots, (List.nodup_cons.mp ready.nodup).2, fun r' hr' =>
          ⟨(ready.regs r' (by simp [hr'])).1, by
            rw [writes_kept r1.writes List.not_mem_nil]
            exact (ready.regs r' (by simp [hr'])).2⟩⟩
    refine ⟨next, r1.append rRest, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | inRest
    · have spNext : next.regs .rsp = some base := rRest.straight.sp.trans body1.sp
      have hapart :
        ∀ w ∈ rest.map fun reg => base.toNat + saveOffset ctx reg,
          (base + BitVec.ofNat 64 (saveOffset ctx r')).toNat + target.wordBytes ≤ w ∨
            w + target.wordBytes ≤ (base + BitVec.ofNat 64 (saveOffset ctx r')).toNat := by
        intro w hw
        obtain ⟨other, hother, rfl⟩ := List.mem_map.mp hw
        have hne : r' ≠ other := fun eq => by
          have hnd := ready.nodup
          rw [eq] at hnd
          exact (List.nodup_cons.mp hnd).1 hother
        have ho : other = .rax ∨ other = .rdx := (ready.regs other (by simp [hother])).1
        erw [SelTarget.wordAt_addr base (by omega)]
        change
          base.toNat + saveOffset ctx r' + 8 ≤ base.toNat + saveOffset ctx other ∨
            base.toNat + saveOffset ctx other + 8 ≤ base.toNat + saveOffset ctx r'
        rcases hr with rfl | rfl <;> rcases ho with rfl | rfl <;>
          first
          | exact absurd rfl hne
          | omega
      rw [Writes.slot_apart rRest.writes ⟨_, spNext, body1.sp, body1.defined, hapart⟩, hslot1, held]
    · rw [hsavedRest r' inRest, writes_kept r1.writes List.not_mem_nil]

/-- Loading the registers in `kept` back from their save slots runs straight, writes only `kept`,
and restores each register's word. -/
private theorem run_restores {ctx : SelCtx} {value : Reg → BitVec 64} (kept : List Reg)
    (state : MachState) :
    (∀ r ∈ kept, r ≠ .rsp) →
      kept.Nodup →
      (∀ r ∈ kept, target.spotValue state (.slot (saveOffset ctx r)) = some (value r)) →
      ∃ next,
        StraightRun target (kept.map fun r => .load64 r (slotMem (saveOffset ctx r))) (.ofRegs kept)
            state next ∧
          ∀ r ∈ kept, next.regs r = some (value r) := by
  induction kept generalizing state with
  | nil =>
    intro _ _ _
    exact ⟨state, StraightRun.refl target state, by simp⟩
  | cons r rest ih =>
    intro notRsp hnodup hslots
    have hrNe : r ≠ .rsp := notRsp r (by simp)
    have hload : state.load 8 (slotMem (saveOffset ctx r)) = some (value r) :=
      (spotValue_slot state _).symm.trans (hslots r (by simp))
    have r1 :=
      StraightRun.setReg (instr := .load64 r (slotMem (saveOffset ctx r))) (r := r) (val := value r)
        (fl := state.flags) (state := state)
        ⟨by simp [keepsRsp, hrNe], by
          simp [execPlain, hload]
          rfl⟩
    let m1 : MachState := { state.setReg r (value r) with rip := state.rip }
    obtain ⟨next, rRest, hheldRest⟩ :=
      ih m1 (fun r' hr' => notRsp r' (by simp [hr'])) (List.nodup_cons.mp hnodup).2 fun r' hr' => by
        have hs := hslots r' (by simp [hr'])
        simp only [spotValue_slot] at hs ⊢
        simpa [m1, MachState.load, MachState.addr, slotMem, MachState.setReg, Ne.symm hrNe,
          MachState.loadAt, MachState.anyUndef] using hs
    refine ⟨next, r1.append rRest, fun r' hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | inRest
    · rw [writes_kept rRest.writes (List.nodup_cons.mp hnodup).1]
      simp [m1, MachState.setReg]
    · exact hheldRest r' inRest

/-! ## Wide-operation bundles and bracket invariants -/

/-- A kept register of a pattern on `rax` and `rdx` is one of them, and is live after it. -/
private theorem mem_wideKept {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (h : r ∈ wideKept ctx pc dst) : (r = .rax ∨ r = .rdx) ∧ ctx.keeps pc dst r = true := by
  simpa [wideKept] using List.mem_filter.mp h

/-- A kept register of a pattern on `rax` and `rdx` is neither `r11` nor `rsp`. -/
private theorem wideKept_ne {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (h : r ∈ wideKept ctx pc dst) : r ≠ .r11 ∧ r ≠ .rsp := by
  rcases (mem_wideKept h).1 with rfl | rfl <;> decide

/-- No register is kept twice. -/
private theorem wideKept_nodup (ctx : SelCtx) (pc : Nat) (dst : Spot) :
    (wideKept ctx pc dst).Nodup :=
  List.filter_sublist.nodup (by decide)

/-- The memory addresses of the save slots of the kept wide registers at `site`. -/
private def wideWords (site : PatSite) : List Nat :=
  (wideKept site.ctx site.pc site.dst).map fun r => site.base.toNat + saveOffset site.ctx r

/-- Preconditions shared by x86-64 wide-register patterns `selectDiv` and `selectMulHi`, ensuring
8-byte words, a valid frame body and destination, defined live registers, and all save slots. This
is proof-only evidence. -/
public structure WideReady (site : PatSite) : Prop where
  /-- the frame uses 8-byte words -/
  wordBytes : site.ctx.frame.wordBytes = 8
  /-- the starting state lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- the destination spot is an allocatable register or an in-bounds spill slot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- every register live after the instruction holds a value -/
  kept : target.KeptHeld site.ctx site.pc site.dst site.state
  /-- the frame allocates all seven save slots -/
  saveSlots : site.ctx.frame.saveSlots = saveOrder.length

/-- Combined preconditions for a binary wide-register pattern, pairing `WideReady` for the site
with `BinOperands` for its inputs. This is proof-only evidence. -/
public structure WideBinReady (site : PatSite) (inputs : BinInputs) : Prop where
  /-- the frame, stack body, destination, and save slots satisfy `WideReady` -/
  wide : WideReady site
  /-- both source operands are well-formed and hold their entry words -/
  operands : BinOperands site inputs

/-- Frame invariant maintained between `wideStart` and `wideRestore`, ensuring that `site.state`
lies in the frame body, only `wideRegs` and the wide save slots have changed, and each kept
register's entry word still sits in its save slot. This is proof-only evidence. -/
private structure WideBracket (site : PatSite) (mid : MachState) : Prop where
  /-- the starting state lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- only `r11`, `rax`, `rdx`, and the wide save slots were written since `site.state` -/
  writes : target.Writes wideRegs (wideWords site) site.state mid
  /-- every kept register's entry value still lives in its save slot -/
  saved :
    ∀ r ∈ wideKept site.ctx site.pc site.dst,
      target.spotValue mid (.slot (saveOffset site.ctx r)) = site.state.regs r

/-- Inside a `WideBracket`, `rsp` stays equal to `site.base`. -/
private theorem WideBracket.rsp_eq {site : PatSite} {mid : MachState}
    (bracket : WideBracket site mid) : mid.regs .rsp = some site.base :=
  (writes_kept bracket.writes (by decide)).trans bracket.body.sp

/-- Advancing from `mid` to `next` while writing only `wideRegs` and no memory preserves
`WideBracket`. -/
private theorem WideBracket.advance {site : PatSite} {mid next : MachState}
    (bracket : WideBracket site mid) (stepWrites : target.Writes wideRegs [] mid next) :
    WideBracket site next := by
  have spMid := bracket.rsp_eq
  have spNext : next.regs .rsp = some site.base := (writes_kept stepWrites (by decide)).trans spMid
  have defMid : ∀ a, mid.undef a = false := bracket.writes.defined bracket.body.defined
  exact
    { body := bracket.body
      writes := writes_mono (writes_trans bracket.writes stepWrites) (by simp [wideRegs]) (by simp)
      saved := fun r hr =>
        (Writes.slot_apart stepWrites ⟨_, spNext, spMid, defMid, by simp⟩).trans
          (bracket.saved r hr) }

/-- Updating only `flags` and `rip` preserves `WideBracket`. -/
private theorem WideBracket.withFlags {site : PatSite} {mid : MachState}
    (bracket : WideBracket site mid) (fl : Flags) :
    WideBracket site
      { mid with
        flags := fl, rip := mid.rip } :=
  { body := bracket.body
    writes := writes_ripFlags bracket.writes mid.rip fl
    saved := bracket.saved }

/-- Evidence that `mid` satisfies `WideBracket` with `rax` holding `x` and `r11` holding `y`, as
left by `wideStart` and `signFix`. This is proof-only evidence. -/
private structure WideStarted (site : PatSite) (x y : BitVec 64) (mid : MachState) : Prop where
  /-- the wide save-slot and write-frame invariant holds -/
  bracket : WideBracket site mid
  /-- `rax` holds the dividend or multiplicand `x` -/
  rax : mid.regs .rax = some x
  /-- `r11` holds the divisor or multiplier `y` -/
  r11 : mid.regs .r11 = some y

/-- After moving `rhs` into `r11` and saving the kept wide registers, `lhs` still holds its entry
word `inputs.lhsVal`. -/
private theorem wide_start_lhs_kept {site : PatSite} {inputs : BinInputs} {afterSaves : MachState}
    (ready : WideReady site) (operands : BinOperands site inputs)
    (writes12 :
      target.Writes ([.r11] ++ [] : List Reg) ([] ++ wideWords site) site.state afterSaves) :
    target.srcValue afterSaves (site.ctx.src inputs.lhs) = some inputs.lhsVal := by
  obtain ⟨hrax, hrdx, -⟩ := saveOffset_ok site.ctx ready.wordBytes ready.saveSlots
  have hnoWrap : site.base.toNat + site.ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
  have sp2 : afterSaves.regs .rsp = some site.base :=
    (writes_kept writes12 (by decide)).trans ready.body.sp
  rw [← operands.lhsHeld]
  cases hlhs : inputs.lhs with
  | loc loc =>
    cases loc with
    | reg
      r =>
      have srcEq : site.ctx.src inputs.lhs = .loc (.reg r) := by
        rw [hlhs]
        rfl
      have notR11 : (r : Reg) ≠ .r11 := (src_reg_ok operands.lhsOk r srcEq).2.2
      exact writes12.regs r fun hm => notR11 (List.mem_singleton.mp hm)
    | stack
      n =>
      have spillInFrame : site.ctx.frame.spillOffset n + 8 ≤ site.ctx.frame.stackBytes := by
        have locOk : target.LocOk site.ctx.frame (.stack n) := by
          have h := operands.lhsOk
          rw [hlhs] at h
          exact h
        exact dstOk_spot locOk
      have spillAboveSaves :
        8 * site.ctx.frame.outArgWords + 24 ≤ site.ctx.frame.spillOffset n := by
        have hwb := ready.wordBytes
        have hslots := ready.saveSlots
        have hlen : saveOrder.length = 7 := rfl
        simp only [Frame.spillOffset, hwb, hslots, hlen]
        omega
      refine Writes.slot_apart writes12 ⟨_, sp2, ready.body.sp, ready.body.defined, ?_⟩
      intro w hw
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [wideWords] using hw)
      have hnoWrapT : site.base.toNat + site.ctx.frame.spillOffset n < 2 ^ target.wordBits := by
        change site.base.toNat + site.ctx.frame.spillOffset n < 2 ^ 64
        omega
      erw [SelTarget.wordAt_addr site.base hnoWrapT]
      change
        site.base.toNat + site.ctx.frame.spillOffset n + 8 ≤
            site.base.toNat + saveOffset site.ctx r ∨
          site.base.toNat + saveOffset site.ctx r + 8 ≤
            site.base.toNat + site.ctx.frame.spillOffset n
      rcases (mem_wideKept hr).1 with rfl | rfl <;> omega
  | imm _ => rfl

/-- Running `wideStart` moves `rhs` into `r11`, stores the live registers among `{rax, rdx}` into
their save slots, and loads `lhs` into `rax`, establishing `WideStarted`. -/
private theorem wide_start (site : PatSite) (inputs : BinInputs)
    (ready : WideBinReady site inputs) :
    ∃ afterStart,
      target.Straight
          (wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
          site.state afterStart ∧
        WideStarted site inputs.lhsVal inputs.rhsVal afterStart := by
  obtain ⟨afterRhs, rRhs, hR11⟩ :=
    hoare_moveTo_reg .r11 (by decide) (site.ctx.src inputs.rhs) site.state ready.operands.rhsHeld
  obtain ⟨afterSaves, rSaves, hSaved⟩ :=
    run_saves (wideKept site.ctx site.pc site.dst) afterRhs
      ⟨rRhs.inBody ready.wide.body, ready.wide.wordBytes, ready.wide.saveSlots,
        wideKept_nodup site.ctx site.pc site.dst, fun r hr =>
        ⟨(mem_wideKept hr).1, by
          rw [keptReg rRhs r (wideKept_ne hr).1]
          exact ready.wide.kept r (mem_wideKept hr).2⟩⟩
  have r12 := rRhs.append rSaves
  have lhsKept := wide_start_lhs_kept ready.wide ready.operands r12.writes
  obtain ⟨afterStart, rLhs, hRax⟩ :=
    hoare_moveTo_reg .rax (by decide) (site.ctx.src inputs.lhs) afterSaves lhsKept
  have rAll := r12.append rLhs
  have sp2 : afterSaves.regs .rsp = some site.base := r12.straight.sp.trans ready.wide.body.sp
  have sp3 : afterStart.regs .rsp = some site.base := rLhs.straight.sp.trans sp2
  have fullWrites : target.Writes wideRegs (wideWords site) site.state afterStart :=
    writes_mono (writes_trans (writes_trans rRhs.writes rSaves.writes) rLhs.writes)
      (fun r hr => by
        simp only [SelFootprint.reg] at hr
        revert hr
        cases r <;> decide)
      (fun w hw => by
        simp only [SelFootprint.reg, List.mem_append, List.not_mem_nil, false_or, or_false] at hw
        exact hw)
  have fullBracket : WideBracket site afterStart :=
    { body := ready.wide.body
      writes := fullWrites
      saved := fun r hr => by
        rw [Writes.slot_apart rLhs.writes
            ⟨_, sp3, sp2, r12.writes.defined ready.wide.body.defined, by simp [SelFootprint.reg]⟩,
          hSaved r hr, keptReg rRhs r (wideKept_ne hr).1] }
  have r11Held : afterStart.regs .r11 = some inputs.rhsVal :=
    (keptReg rLhs .r11 (by decide)).trans ((writes_kept rSaves.writes List.not_mem_nil).trans hR11)
  exact ⟨afterStart, rAll.straight, { bracket := fullBracket, rax := hRax, r11 := r11Held }⟩

/-- The restore-and-finish instruction tail shared by wide patterns. -/
private def wideTail (site : PatSite) : List Instr :=
  wideRestore site.ctx site.pc site.dst ++ finish site.dst

/-- Running `wideRestore` followed by `finish` restores kept wide registers and moves `value`
from `r11` into `site.dst`, satisfying `StraightPatOut`. -/
private theorem wide_finish_runs {site : PatSite} {before : MachState} {value : BitVec 64}
    (ready : WideReady site) (bracket : WideBracket site before)
    (r11 : before.regs .r11 = some value) :
    ∃ final, StraightPatOut site (wideTail site) value before final := by
  have entryHeld :
    ∀ r ∈ wideKept site.ctx site.pc site.dst,
      site.state.regs r = some ((site.state.regs r).getD 0) := by
    intro r hr
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ready.kept r (mem_wideKept hr).2)
    have hv' : site.state.regs r = some v := hv
    rw [hv']
    rfl
  obtain ⟨afterRestore, rRest, hRestHeld⟩ :=
    run_restores (ctx := site.ctx) (value := fun r => (site.state.regs r).getD 0)
      (wideKept site.ctx site.pc site.dst) before (fun r hr => (wideKept_ne hr).2)
      (wideKept_nodup site.ctx site.pc site.dst) fun r hr =>
      (bracket.saved r hr).trans (entryHeld r hr)
  have restoredOk :
    ∀ r ∈ wideKept site.ctx site.pc site.dst, afterRestore.regs r = site.state.regs r := fun r hr =>
    (hRestHeld r hr).trans (entryHeld r hr).symm
  have hPat : target.PatDone site.ctx site.pc site.base site.dst site.state afterRestore :=
    patDone_mk (fp := ⟨wideRegs ++ wideKept site.ctx site.pc site.dst, wideWords site ++ []⟩)
      (writes_trans bracket.writes rRest.writes)
      ⟨by
        simp only [List.mem_append, not_or]
        exact ⟨by decide, fun h => (wideKept_ne h).2 rfl⟩, fun r hr => by
        rcases List.mem_append.mp hr with inWide | inKept
        · simp only [wideRegs, List.mem_cons, List.not_mem_nil, or_false] at inWide
          rcases inWide with rfl | rfl | rfl
          · exact .inr (.inl rfl)
          · by_cases keep : site.ctx.keeps site.pc site.dst .rax = true
            · exact
                .inr (.inr (.inr (.inr (restoredOk .rax (List.mem_filter.mpr ⟨by simp, keep⟩)))))
            · exact .inr (.inr (.inr (.inl ⟨by simpa using keep, by decide⟩)))
          · by_cases keep : site.ctx.keeps site.pc site.dst .rdx = true
            · exact
                .inr (.inr (.inr (.inr (restoredOk .rdx (List.mem_filter.mpr ⟨by simp, keep⟩)))))
            · exact .inr (.inr (.inr (.inl ⟨by simpa using keep, by decide⟩)))
        · exact .inr (.inr (.inr (.inr (restoredOk r inKept)))), fun w hw => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [wideWords] using hw)
        refine .inr ⟨saveOrder.idxOf r, ?_, rfl⟩
        rw [ready.saveSlots]
        rcases (mem_wideKept hr).1 with rfl | rfl <;> decide⟩
  have hR11 : afterRestore.regs .r11 = some value :=
    (rRest.kept .r11 fun h => (wideKept_ne h).1 rfl).trans r11
  exact finish_straight ⟨ready.body, ready.dstOk, rRest.straight, hPat, hR11, .inl rfl⟩

/-! ## Division pattern -/

/-- A division instruction `divInstr` preserves `rsp` and leaves `quotient` in `rax` and `remVal`
in `rdx` whenever `divisor ≠ 0`. This is proof-only evidence. -/
private structure Divides (divInstr : Instr) (dividend divisor quotient remVal : BitVec 64) :
    Prop where
  /-- the instruction leaves `rsp` alone -/
  keeps : keepsRsp divInstr = true
  /-- executing `divInstr` on non-zero `divisor` sets `rax` to `quotient` and `rdx` to `remVal` -/
  runs :
    ∀ state : MachState,
      state.regs .rax = some dividend →
        state.regs .r11 = some divisor →
        divisor ≠ 0 →
        execPlain state state.rip divInstr =
          some
            { (state.setReg .rax quotient).setReg .rdx remVal with
              flags := Flags.undefined, rip := state.rip }

/-- The parameters of one division or remainder pattern, holding its setup prefix, division
instruction, result selector, operands, and expected non-zero quotient and remainder. This is
data. -/
private structure DivTask where
  /-- straight-line setup code running before the zero test -/
  pre : List Instr
  /-- the division instruction executed on the non-zero path -/
  divInstr : Instr
  /-- `true` selects the remainder in `rdx` and `false` selects the quotient in `rax` -/
  remainder : Bool
  /-- the dividend loaded into `rax` by `pre` -/
  dividend : BitVec 64
  /-- the divisor loaded into `r11` by `pre` -/
  divisor : BitVec 64
  /-- the quotient produced by `divInstr` when `divisor ≠ 0` -/
  quotient : BitVec 64
  /-- the remainder produced by `divInstr` when `divisor ≠ 0` -/
  remVal : BitVec 64

/-- The register holding the selected division result after `divInstr`. -/
private def DivTask.resultReg (task : DivTask) : Reg :=
  if task.remainder then .rdx else .rax

/-- The result word when `task.divisor ≠ 0`. -/
private def DivTask.nonzeroValue (task : DivTask) : BitVec 64 :=
  if task.remainder then task.remVal else task.quotient

/-- The Lin division or remainder result word, returning `0` on a zero divisor. -/
private def DivTask.value (task : DivTask) : BitVec 64 :=
  if task.divisor = 0 then 0 else task.nonzeroValue

/-- The forward conditional skip guarding `divInstr` against a zero divisor. -/
private def DivTask.skip (task : DivTask) (site : PatSite) : SkipIf where
  target := target
  branch := .jcc .e (site.ctx.freshBase + site.pc)
  holds := fun st => Cond.e.eval st.flags
  body := [task.divInstr, .movRR .r11 task.resultReg]
  labelInstr := .label (site.ctx.freshBase + site.pc)
  label := site.ctx.freshBase + site.pc

/-- The full instruction sequence emitted for `task` at `site`. -/
private def DivTask.code (task : DivTask) (site : PatSite) : List Instr :=
  task.pre ++
    [.testRR .r11 .r11, .jcc .e (site.ctx.freshBase + site.pc), task.divInstr,
      .movRR .r11 task.resultReg, .label (site.ctx.freshBase + site.pc)] ++
    wideRestore site.ctx site.pc site.dst ++
    finish site.dst

/-- Evidence that a conditional skip block runs from `before` to `afterBranch`, preserves
`WideBracket`, and places `value` in `r11`. This is proof-only evidence. -/
private structure WideBlockOut (site : PatSite) (code : List Instr) (value : BitVec 64)
    (before afterBranch : MachState) : Prop where
  /-- the block runs with `rsp` pinned to `site.base` -/
  ran : target.BlockRuns site.base.toNat site.base.toNat code before afterBranch
  /-- the wide bracket invariant holds after the block -/
  bracket : WideBracket site afterBranch
  /-- the result word sits in `r11` -/
  r11 : afterBranch.regs .r11 = some value

/-- Runs the zero-guarded conditional skip block of a division task, joining the zero and
non-zero branches into `WideBlockOut`. -/
private theorem div_skip_runs {site : PatSite} {task : DivTask} {afterTest : MachState}
    (started : WideStarted site task.dividend task.divisor afterTest)
    (divides : Divides task.divInstr task.dividend task.divisor task.quotient task.remVal)
    (hcond : Cond.e.eval afterTest.flags = some (decide (task.divisor = 0))) :
    ∃ afterBranch,
      WideBlockOut site (show List Instr from (task.skip site).code) task.value afterTest
        afterBranch := by
  have spTest : afterTest.regs .rsp = some site.base := started.bracket.rsp_eq
  have skipWf : (task.skip site).WellFormed := by
    refine { branchCtl := rfl, bodyNoLabels := ?_, targetCtl := rfl }
    intro instr mem label hctl
    have mem' : instr ∈ [task.divInstr, Instr.movRR .r11 task.resultReg] := mem
    rcases List.mem_cons.mp mem' with rfl | memTail
    · have hplain : ctlOf task.divInstr = .label label := hctl
      rw [ctl_of_keepsRsp divides.keeps] at hplain
      cases hplain
    · obtain rfl := List.mem_singleton.mp memTail
      cases hctl
  by_cases zero : task.divisor = 0
  · have taken : (task.skip site).holds afterTest = some true := by
      simpa [DivTask.skip, zero] using hcond
    exact
      ⟨afterTest,
        { ran := (task.skip site).run_taken skipWf taken (spIn_base spTest)
          bracket := started.bracket
          r11 := by simpa [DivTask.value, zero] using started.r11 }⟩
  · have zero64 : ¬task.divisor = 0#64 := zero
    have notTaken : (task.skip site).holds afterTest = some false := by
      simpa [DivTask.skip, zero64] using hcond
    let afterDiv : MachState :=
      {
        ((afterTest.setReg .rax task.quotient).setReg .rdx task.remVal).setReg .r11
          task.nonzeroValue with
        flags := Flags.undefined, rip := afterTest.rip }
    have bodyStraight :
      target.Straight [task.divInstr, .movRR .r11 task.resultReg] afterTest afterDiv := by
      refine
        straight_of_run (code := [task.divInstr, .movRR .r11 task.resultReg])
          (by
            simp only [List.all_cons, List.all_nil, divides.keeps]
            simp [keepsRsp])
          ?_
      have divided := divides.runs afterTest started.rax started.r11 zero
      simp only [run_cons, divided, Option.bind_some]
      cases hrem : task.remainder <;>
        simp [DivTask.resultReg, DivTask.nonzeroValue, hrem, execPlain, afterDiv, MachState.setReg]
    have stepWrites :=
      writes_wideRegs afterTest task.quotient task.remVal task.nonzeroValue Flags.undefined
    exact
      ⟨afterDiv,
        { ran :=
            (task.skip site).run_fallthrough skipWf notTaken
              (bodyStraight.runsIn (spIn_base spTest))
          bracket := started.bracket.advance stepWrites
          r11 := by simp [DivTask.value, zero64, afterDiv, MachState.setReg] }⟩

/-- A division pattern puts `task.value` in `site.dst` and restores any live registers among
`rax` and `rdx`. -/
private theorem div_runs (site : PatSite) (task : DivTask) (ready : WideReady site)
    (setup :
      (∃ afterPre,
          target.Straight task.pre site.state afterPre ∧
            WideStarted site task.dividend task.divisor afterPre) ∧
        Divides task.divInstr task.dividend task.divisor task.quotient task.remVal) :
    BinDoneSite site (task.code site) task.value := by
  obtain ⟨preSetup, divides⟩ := setup
  obtain ⟨afterPre, preStraight, preStarted⟩ := preSetup
  -- Step 1: test `r11` against zero
  let testFlags : Flags := resultFlags (task.divisor &&& task.divisor) false false
  let afterTest : MachState :=
    { afterPre with
      flags := testFlags, rip := afterPre.rip }
  have rTest :=
    StraightRun.flags (instr := .testRR .r11 .r11) (fl := testFlags) (state := afterPre)
      (by simp [keepsRsp]) (by simp [execPlain, preStarted.r11, testFlags])
  have preTestStraight := preStraight.append rTest.straight
  have hcond : Cond.e.eval afterTest.flags = some (decide (task.divisor = 0)) := by
    by_cases zero : task.divisor = 0
    · simp [afterTest, testFlags, Cond.eval, resultFlags, zero]
    · have zero64 : ¬task.divisor = 0#64 := zero
      simp [afterTest, testFlags, Cond.eval, resultFlags, zero64]
  -- Step 2: conditional skip over `div`/`idiv`
  obtain ⟨afterBranch, branch⟩ :=
    div_skip_runs
      { bracket := preStarted.bracket.withFlags testFlags
        rax := preStarted.rax
        r11 := preStarted.r11 } divides hcond
  -- Step 3: restore kept wide registers and finish into `site.dst`
  obtain ⟨final, finishOut⟩ := wide_finish_runs ready branch.bracket branch.r11
  have codeEq :
    task.code site =
      (task.pre ++ [.testRR .r11 .r11]) ++ (show List Instr from (task.skip site).code) ++
        wideTail site := by
    have skipEq :
      (show List Instr from (task.skip site).code) =
        [.jcc .e (site.ctx.freshBase + site.pc), task.divInstr, .movRR .r11 task.resultReg,
          .label (site.ctx.freshBase + site.pc)] :=
      rfl
    rw [skipEq]
    simp only [DivTask.code, wideTail, List.append_assoc, List.cons_append, List.nil_append]
  have blockRan :
    target.BlockRuns site.base.toNat site.base.toNat (task.code site) site.state final := by
    rw [codeEq]
    exact (branch.ran.prependStraight preTestStraight).appendStraight finishOut.straight
  exact
    ⟨final,
      { block := blockRan
        sp := finishOut.straight.sp.trans branch.bracket.rsp_eq
        valueHeld := finishOut.valueHeld
        patDone := finishOut.patDone }⟩

/-! ## Signed division -/

/-- `1` when a divisor is `-1` and `0` otherwise, as `setcc e` leaves after `cmp r11, -1`. -/
private def minusOne (y : BitVec 64) : BitVec 64 :=
  if y = BitVec.allOnes 64 then 1 else 0

/-- The factor `-1` for divisor `-1` and `1` otherwise that `signFix` multiplies both operands
by. -/
private def signFactor (y : BitVec 64) : BitVec 64 :=
  ~~~(minusOne y + minusOne y) + BitVec.ofInt 64 2

/-- `-1` negated is `1`. -/
private theorem neg_allOnes : -BitVec.allOnes 64 = 1#64 := by decide

/-- A signed division by `-1` negates. -/
private theorem sdiv_allOnes (x : BitVec 64) : x.sdiv (BitVec.allOnes 64) = -x := by
  rw [BitVec.sdiv_eq, BitVec.msb_allOnes (by decide), neg_allOnes]
  cases x.msb <;> simp [BitVec.udiv_one]

/-- A signed remainder by `-1` is zero. -/
private theorem srem_allOnes (x : BitVec 64) : x.srem (BitVec.allOnes 64) = 0 := by
  rw [BitVec.srem_eq, BitVec.msb_allOnes (by decide), neg_allOnes]
  cases x.msb <;> simp [BitVec.umod_one]

/-- Multiplying any divisor by `signFactor` never produces `-1`, so `idiv` never overflows. -/
private theorem signFactor_ne_allOnes (y : BitVec 64) : y * signFactor y ≠ BitVec.allOnes 64 := by
  by_cases minus : y = BitVec.allOnes 64
  · subst minus
    decide
  · have factor : signFactor y = 1 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]
      decide
    rw [factor]
    simpa using minus

/-- Multiplying both operands by `signFactor y` preserves Lin's signed quotient and remainder
while eliminating division by `-1`. -/
private theorem signFix_value (x y : BitVec 64) (remainder : Bool) :
    (if y * signFactor y = 0 then 0
      else
        if remainder then (x * signFactor y).srem (y * signFactor y)
        else (x * signFactor y).sdiv (y * signFactor y)) =
      (if remainder then BinOp.srem else BinOp.sdiv).eval x y := by
  by_cases minus : y = BitVec.allOnes 64
  · have factor : signFactor y = BitVec.allOnes 64 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]
      decide
    have neg : ∀ z : BitVec 64, z * BitVec.allOnes 64 = -z := fun z => by
      rw [← BitVec.neg_one_eq_allOnes, BitVec.mul_neg, BitVec.mul_one]
    have nz : BitVec.allOnes 64 ≠ 0 := by decide
    have one : (1#64 : BitVec 64) ≠ 0 := by decide
    subst minus
    rw [factor, neg, neg, neg_allOnes]
    cases remainder <;>
      simp only [BinOp.eval, nz, one, ↓reduceIte, BitVec.sdiv_one, BitVec.srem_one, sdiv_allOnes,
        srem_allOnes, Bool.false_eq_true] <;>
      rfl
  · have factor : signFactor y = 1 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]
      decide
    cases remainder <;> simp [factor, BinOp.eval]

/-- `cmp r11, -1` sets the zero flag exactly when the divisor is `-1`, in `simp`'s normal form. -/
private theorem cmp_allOnes_zf (y : BitVec 64) :
    y - 18446744073709551615#64 = 0#64 ↔ y = BitVec.allOnes 64 := by
  simp only [BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  omega

/-- Running `signFix` from a `WideStarted` state holding `x` and `y` multiplies both operands by
`signFactor y` and preserves `WideBracket`. -/
private theorem sign_fix {site : PatSite} {x y : BitVec 64} {afterStart : MachState}
    (started : WideStarted site x y afterStart) :
    ∃ afterFix,
      target.Straight signFix afterStart afterFix ∧
        WideStarted site (x * signFactor y) (y * signFactor y) afterFix := by
  let fix := minusOne y
  let factor := signFactor y
  let ov : BitVec 64 → Bool := fun v => (v * factor).toInt != v.toInt * factor.toInt
  let fl : Flags := { zf := none, sf := none, cf := some (ov y), of := some (ov y) }
  let afterFix : MachState :=
    {
      (((((afterStart.setReg .rdx fix).setReg .rdx (fix + fix)).setReg .rdx (~~~(fix + fix))).setReg
                .rdx factor).setReg
            .rax (x * factor)).setReg
        .r11 (y * factor) with
      flags := fl, rip := afterStart.rip }
  have stepWrites : target.Writes wideRegs [] afterStart afterFix :=
    writes_mono
      (writes_ripFlags
        (writes_trans (writes_setReg afterStart .rdx _)
          (writes_trans (writes_setReg _ .rdx _)
            (writes_trans (writes_setReg _ .rdx _)
              (writes_trans (writes_setReg _ .rdx _)
                (writes_trans (writes_setReg _ .rax _) (writes_setReg _ .r11 _))))))
        afterStart.rip fl)
      (by simp [wideRegs]) (by simp)
  have ranFix : run signFix afterStart = some afterFix := by
    simp [signFix, run, execPlain, started.r11, started.rax, AluOp.eval, Cond.eval, resultFlags,
      MachState.setReg, afterFix, fix, factor, signFactor, minusOne, ov, fl, cmp_allOnes_zf]
  exact
    ⟨afterFix, straight_of_run (by simp [signFix, keepsRsp]) ranFix,
      { bracket := started.bracket.advance stepWrites
        rax := by simp [afterFix, MachState.setReg, factor]
        r11 := by simp [afterFix, MachState.setReg, factor] }⟩

/-- The division pattern computes Lin's unsigned or signed quotient or remainder into `site.dst`
and restores any live registers among `rax` and `rdx`. -/
public theorem bin_div (site : PatSite) (inputs : BinInputs) (signed remainder : Bool)
    (ready : WideBinReady site inputs) :
    BinDoneSite site
      (selectDiv site.ctx site.pc signed remainder site.dst (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs))
      ((if signed then (if remainder then BinOp.srem else BinOp.sdiv)
          else (if remainder then BinOp.urem else BinOp.udiv)).eval
        inputs.lhsVal inputs.rhsVal) := by
  let lhs : BitVec 64 := inputs.lhsVal
  let rhs : BitVec 64 := inputs.rhsVal
  obtain ⟨afterStart, startStraight, started⟩ := wide_start site inputs ready
  cases signed
  · let task : DivTask :=
      { pre :=
          wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
        divInstr := .div .r11
        remainder
        dividend := lhs
        divisor := rhs
        quotient := lhs / rhs
        remVal := lhs % rhs }
    have hdiv : Divides (.div .r11) lhs rhs (lhs / rhs) (lhs % rhs) :=
      ⟨rfl, fun state hx hy nz => by
        have nz' : ¬rhs = 0#64 := nz
        simp [execPlain, hx, hy, nz']⟩
    have done := div_runs site task ready.wide ⟨⟨afterStart, startStraight, started⟩, hdiv⟩
    cases remainder <;>
      · simp only [selectDiv, DivTask.code, DivTask.value, DivTask.nonzeroValue, DivTask.resultReg,
          BinOp.eval, task, List.append_nil, List.append_assoc, Bool.false_eq_true,
          ↓reduceIte] at done ⊢
        exact done
  · obtain ⟨afterFix, fixStraight, fixed⟩ := sign_fix started
    let task : DivTask :=
      { pre :=
          wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) ++
            signFix
        divInstr := .idiv .r11
        remainder
        dividend := lhs * signFactor rhs
        divisor := rhs * signFactor rhs
        quotient := (lhs * signFactor rhs).sdiv (rhs * signFactor rhs)
        remVal := (lhs * signFactor rhs).srem (rhs * signFactor rhs) }
    have hidiv : Divides (.idiv .r11) task.dividend task.divisor task.quotient task.remVal :=
      ⟨rfl, fun state hx hy nz => by
        have nz' : ¬rhs * signFactor rhs = 0#64 := nz
        have notMinus : ¬rhs * signFactor rhs = 18446744073709551615#64 := by
          simpa using signFactor_ne_allOnes rhs
        simp [task, execPlain, MachState.idiv, hx, hy, nz', notMinus]⟩
    have done :=
      div_runs site task ready.wide ⟨⟨afterFix, startStraight.append fixStraight, fixed⟩, hidiv⟩
    rw [show task.value = (if remainder then BinOp.srem else BinOp.sdiv).eval lhs rhs from
        signFix_value lhs rhs remainder] at done
    simpa [selectDiv, DivTask.code, DivTask.resultReg, task, lhs, rhs] using done

/-! ## High word of a product -/

/-- The high-product pattern computes the unsigned high 64 bits of the product into `site.dst`
and restores any live registers among `rax` and `rdx`. -/
public theorem bin_mulhu (site : PatSite) (inputs : BinInputs) (ready : WideBinReady site inputs) :
    BinDoneSite site
      (selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (BinOp.mulhu.eval inputs.lhsVal inputs.rhsVal) := by
  obtain ⟨afterStart, startStraight, started⟩ := wide_start site inputs ready
  let high := inputs.lhsVal.toNat * inputs.rhsVal.toNat / 2 ^ 64
  let fl : Flags := { zf := none, sf := none, cf := some (high != 0), of := some (high != 0) }
  let afterMul : MachState :=
    {
      ((afterStart.setReg .rax (BitVec.ofNat 64 (inputs.lhsVal.toNat * inputs.rhsVal.toNat))).setReg
            .rdx (BitVec.ofNat 64 high)).setReg
        .r11 (BitVec.ofNat 64 high) with
      flags := fl, rip := afterStart.rip }
  have mulStraight : target.Straight [.mulR .r11, .movRR .r11 .rdx] afterStart afterMul :=
    straight_of_run (code := [.mulR .r11, .movRR .r11 .rdx]) (by simp [keepsRsp])
      (by
        have hrax : (afterStart : MachState).regs .rax = some inputs.lhsVal := started.rax
        have hr11 : (afterStart : MachState).regs .r11 = some inputs.rhsVal := started.r11
        show run [.mulR .r11, .movRR .r11 .rdx] (afterStart : MachState) = some afterMul
        simp only [run, execPlain, hr11, hrax, Option.bind_eq_bind, MachState.setReg, afterMul,
          high, fl]
        rfl)
  have mulBracket :=
    started.bracket.advance
      (writes_wideRegs afterStart (BitVec.ofNat 64 (inputs.lhsVal.toNat * inputs.rhsVal.toNat))
        (BitVec.ofNat 64 high) (BitVec.ofNat 64 high) fl)
  obtain ⟨final, finishOut⟩ :=
    wide_finish_runs (value := BinOp.mulhu.eval inputs.lhsVal inputs.rhsVal) ready.wide mulBracket
      (by
        simp [high, BinOp.eval, MachState.setReg]
        rfl)
  have codeEq :
    selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) =
      wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) ++
        ([.mulR .r11, .movRR .r11 .rdx] ++ wideTail site) := by
    simp [selectMulHi, wideTail, List.append_assoc]
  have fullStraight :
    target.Straight
      (selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      site.state final := by
    rw [codeEq]
    exact startStraight.append (mulStraight.append finishOut.straight)
  exact
    ⟨final,
      { block := BlockRuns.ofStraight fullStraight (spIn_base ready.wide.body.sp)
        sp := fullStraight.sp.trans ready.wide.body.sp
        valueHeld := finishOut.valueHeld
        patDone := finishOut.patDone }⟩

end Millipede.X64.Sel
