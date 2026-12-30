module

public import Millipede.Target.X64.SelOkBin

/-!
# x86-64's division and the high word of a product

This module proves that the x86-64 wide-register binary patterns `selectDiv` and `selectMulHi`,
which clobber `rax` and `rdx`, compute Lin's semantics while preserving live values in `rax` and
`rdx` across their save slots. `Millipede.Target.X64.SelOk` uses `bin_div` and `bin_mulhu` to
discharge the `udiv`, `urem`, `sdiv`, `srem`, and `mulhu` arms of `SelTarget.Patterns.bin_runs`.

## Theorem map

The proof builds from register-save helpers up to the two public pattern theorems.

- `run_saves` and `run_restores` save and restore the live subset of `{rax, rdx}` in frame save
  slots.
- `wide_start`, `wide_restore`, and `wide_finish_runs` bracket any wide operation around
  `WideBracket`, which tracks `rsp`, modified registers, and save-slot preservation.
- `test_zero_runs` and `div_body_runs` prove the zero test and non-zero division body, and
  `div_runs` joins the zero and non-zero branches through `SkipIf` into `WideBlockOut`, runs
  `wide_finish_runs`, and composes the full block with `BlockRuns`.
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

/-- The save-slot offsets of `rax` and `rdx` inside an 8-byte frame with save slots. This is
proof-only evidence. -/
private structure SaveOffsets (ctx : SelCtx) : Prop where
  /-- `rax` sits at the first save slot -/
  rax : saveOffset ctx .rax = 8 * ctx.frame.outArgWords
  /-- `rdx` sits at the third save slot -/
  rdx : saveOffset ctx .rdx = 8 * ctx.frame.outArgWords + 16
  /-- both save slots fit within the frame's stack bytes -/
  fits : 8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.stackBytes

/-- The save slots of `rax` and `rdx` sit at the first and third save-slot positions inside the
frame when the frame uses 8-byte words and allocates all save slots. -/
private theorem saveOffset_ok (ctx : SelCtx) (hwb : ctx.frame.wordBytes = 8)
    (slots : ctx.frame.saveSlots = saveOrder.length) : SaveOffsets ctx := by
  have below := ctx.frame.data_below_saved
  have raxOff : saveOffset ctx .rax = 8 * ctx.frame.outArgWords := by
    simp [saveOffset, Frame.saveOffset, hwb, saveOrder]
  have rdxIdx : List.idxOf Reg.rdx saveOrder = 2 := by decide
  have rdxOff : saveOffset ctx .rdx = 8 * ctx.frame.outArgWords + 16 := by
    simp [saveOffset, Frame.saveOffset, hwb, rdxIdx]
  have fits : 8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.stackBytes := by
    simp only [Frame.stackBytes, Frame.rbpOffset, Frame.dataOffset, roundUp16, hwb, slots,
      saveOrder, List.length_cons, List.length_nil] at below ⊢
    omega
  exact { rax := raxOff, rdx := rdxOff, fits }

/-- Distinct registers among `rax` and `rdx` occupy disjoint 8-byte save slots. -/
private theorem saveOffset_apart {ctx : SelCtx} {r1 r2 : Reg} (offs : SaveOffsets ctx)
    (h1 : r1 = .rax ∨ r1 = .rdx) (h2 : r2 = .rax ∨ r2 = .rdx) (ne : r1 ≠ r2) :
    saveOffset ctx r1 + 8 ≤ saveOffset ctx r2 ∨ saveOffset ctx r2 + 8 ≤ saveOffset ctx r1 := by
  have hrax := offs.rax
  have hrdx := offs.rdx
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl ne
  · omega
  · omega
  · exact absurd rfl ne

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
  have step1 := writes_setReg state .rax raxVal
  have step2 := writes_setReg (state.setReg .rax raxVal) .rdx rdxVal
  have step3 :=
    writes_ripFlags (writes_setReg ((state.setReg .rax raxVal).setReg .rdx rdxVal) .r11 r11Val)
      state.rip flags
  exact writes_mono (writes_trans (writes_trans step1 step2) step3) (by simp [wideRegs]) (by simp)

/-- Evidence that `state` is ready for `run_saves`, meaning it lies in the frame body, words are
8 bytes, all save slots exist, and `kept` is a duplicate-free subset of `{rax, rdx}` holding
defined values. This is proof-only evidence. -/
private structure SavesReady (ctx : SelCtx) (base : BitVec 64) (kept : List Reg)
    (state : MachState) : Prop where
  /-- the state is in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- the frame has all save slots allocated -/
  slots : ctx.frame.saveSlots = saveOrder.length
  /-- every register in `kept` is `rax` or `rdx` and holds a defined word -/
  regs : ∀ r ∈ kept, (r = .rax ∨ r = .rdx) ∧ (state.regs r).isSome
  /-- no register is listed twice -/
  nodup : kept.Nodup
  /-- the frame uses 8-byte words -/
  wordBytes : ctx.frame.wordBytes = 8

/-- Evidence that saving `kept` from `state` to `next` ran, wrote only the save-slot words, and
left each saved register's word in its save slot. This is proof-only evidence. -/
private structure SavesOut (ctx : SelCtx) (base : BitVec 64) (kept : List Reg)
    (state next : MachState) : Prop where
  /-- the save stores run from `state` to `next` -/
  ran : run (kept.map fun r => .store64 (slotMem (saveOffset ctx r)) r) state = some next
  /-- only the save-slot words in memory were modified -/
  writes :
    target.Writes ([] : List Reg) (kept.map fun r => base.toNat + saveOffset ctx r) state next
  /-- each register in `kept` now sits in its save slot -/
  saved : ∀ r ∈ kept, target.spotValue next (.slot (saveOffset ctx r)) = state.regs r

/-- The head register's save slot in `SavesReady` is disjoint from every save slot in `rest`. -/
private theorem save_slot_apart_rest {ctx : SelCtx} {base : BitVec 64} {r : Reg} {rest : List Reg}
    {state : MachState} (ready : SavesReady ctx base (r :: rest) state) :
    ∀ w ∈ rest.map (fun reg => base.toNat + saveOffset ctx reg),
      (base + BitVec.ofNat 64 (saveOffset ctx r)).toNat + target.wordBytes ≤ w ∨
        w + target.wordBytes ≤ (base + BitVec.ofNat 64 (saveOffset ctx r)).toNat := by
  have offs := saveOffset_ok ctx ready.wordBytes ready.slots
  have hrax := offs.rax
  have hrdx := offs.rdx
  have hfits := offs.fits
  have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
  have hr : r = .rax ∨ r = .rdx := (ready.regs r (by simp)).1
  have rFits : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by rcases hr with rfl | rfl <;> omega
  intro w hw
  obtain ⟨other, hother, rfl⟩ := List.mem_map.mp hw
  have ne : r ≠ other := by
    intro eq
    subst eq
    exact (List.nodup_cons.mp ready.nodup).1 hother
  have slotApart := saveOffset_apart offs hr (ready.regs other (by simp [hother])).1 ne
  erw [SelTarget.wordAt_addr base (by omega)]
  change
    base.toNat + saveOffset ctx r + 8 ≤ base.toNat + saveOffset ctx other ∨
      base.toNat + saveOffset ctx other + 8 ≤ base.toNat + saveOffset ctx r
  omega

/-- Storing the registers in `kept` to their save slots leaves each register's word in its slot
and writes only those memory words. -/
private theorem run_saves {ctx : SelCtx} {base : BitVec 64} (kept : List Reg) (state : MachState)
    (ready : SavesReady ctx base kept state) : ∃ next, SavesOut ctx base kept state next := by
  induction kept generalizing state with
  | nil =>
    exact
      ⟨state,
        { ran := rfl
          writes := (Writes.refl _).mono (by simp) (by simp)
          saved := by simp }⟩
  | cons r rest ih =>
    have offs := saveOffset_ok ctx ready.wordBytes ready.slots
    have hrax := offs.rax
    have hrdx := offs.rdx
    have hfits := offs.fits
    have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
    have offsetFits : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by
      rcases (ready.regs r (by simp)).1 with rfl | rfl <;> omega
    obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (ready.regs r (by simp)).2
    have slotAddr := addr_rsp ready.body.sp (offset := saveOffset ctx r) (by omega)
    have slotWritable :=
      SelTarget.writable_sub ready.body.writable
        (show base.toNat ≤ base.toNat + saveOffset ctx r by omega)
        (show base.toNat + saveOffset ctx r + 8 ≤ base.toNat + ctx.frame.stackBytes by omega)
    -- Store the head register into its save slot
    obtain ⟨afterOne, storeOut⟩ := run_store { addrEq := slotAddr, writable := slotWritable, held }
    have ran1 := storeOut.ran
    have value1 := storeOut.held
    have writes1 := storeOut.writes
    have sp1 : afterOne.regs .rsp = some base :=
      (writes_kept writes1 List.not_mem_nil).trans ready.body.sp
    have restReady : SavesReady ctx base rest afterOne :=
      { body :=
          SelTarget.InBody.of_writes ready.body
            ⟨_, _, writes1, writes_kept writes1 List.not_mem_nil⟩
        slots := ready.slots
        regs := fun r' hr' => by
          refine ⟨(ready.regs r' (by simp [hr'])).1, ?_⟩
          rw [writes_kept writes1 (by simp)]
          exact (ready.regs r' (by simp [hr'])).2
        nodup := (List.nodup_cons.mp ready.nodup).2
        wordBytes := ready.wordBytes }
    -- Store the remaining registers
    obtain ⟨next, restOut⟩ := ih afterOne restReady
    have fullRan :
      run ((r :: rest).map fun reg => .store64 (slotMem (saveOffset ctx reg)) reg) state =
        some next := by
      rw [List.map_cons, ← List.singleton_append, run_append, ran1, Option.bind_some, restOut.ran]
    have fullWrites :
      target.Writes ([] : List Reg) ((r :: rest).map fun reg => base.toNat + saveOffset ctx reg)
        state next :=
      writes_mono (writes_trans writes1 restOut.writes) (by simp) (by simp)
    refine ⟨next, { ran := fullRan, writes := fullWrites, saved := ?_ }⟩
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | inRest
    · have spNext : next.regs .rsp = some base :=
        (writes_kept restOut.writes List.not_mem_nil).trans sp1
      have apart := save_slot_apart_rest ready
      rw [Writes.slot_apart restOut.writes
          ⟨_, spNext, sp1, writes1.defined ready.body.defined, apart⟩,
        value1, held]
    · rw [restOut.saved r' inRest, writes_kept writes1 (by simp)]

/-- Evidence that `state` is ready for `run_restores`, meaning none of `kept` is `rsp`, `kept`
has no duplicates, and each register's save slot holds its expected word. This is proof-only
evidence. -/
private structure RestoresReady (ctx : SelCtx) (value : Reg → BitVec 64) (kept : List Reg)
    (state : MachState) : Prop where
  /-- none of the registers to restore is `rsp` -/
  notRsp : ∀ r ∈ kept, r ≠ .rsp
  /-- no register is restored twice -/
  nodup : kept.Nodup
  /-- each register's save slot holds its expected word -/
  slots : ∀ r ∈ kept, target.spotValue state (.slot (saveOffset ctx r)) = some (value r)

/-- Evidence that restoring `kept` from `state` to `next` ran, wrote only `kept`, and left each
register holding its restored word. This is proof-only evidence. -/
private structure RestoresOut (ctx : SelCtx) (value : Reg → BitVec 64) (kept : List Reg)
    (state next : MachState) : Prop where
  /-- the restore loads run from `state` to `next` -/
  ran : run (kept.map fun r => .load64 r (slotMem (saveOffset ctx r))) state = some next
  /-- only registers in `kept` were written, and no memory -/
  writes : target.Writes kept [] state next
  /-- each register in `kept` holds its restored word -/
  held : ∀ r ∈ kept, next.regs r = some (value r)

/-- Loading the registers in `kept` back from their save slots restores each register's word and
writes only those registers. -/
private theorem run_restores {ctx : SelCtx} {value : Reg → BitVec 64} (kept : List Reg)
    (state : MachState) (ready : RestoresReady ctx value kept state) :
    ∃ next, RestoresOut ctx value kept state next := by
  induction kept generalizing state with
  | nil => exact ⟨state, { ran := rfl, writes := Writes.refl _, held := by simp }⟩
  | cons r rest ih =>
    have notRsp : r ≠ .rsp := ready.notRsp r (by simp)
    let afterOne : MachState := { state.setReg r (value r) with rip := state.rip }
    have restReady : RestoresReady ctx value rest afterOne :=
      { notRsp := fun r' hr' => ready.notRsp r' (by simp [hr'])
        nodup := (List.nodup_cons.mp ready.nodup).2
        slots := fun r' hr' => by
          have slot := ready.slots r' (by simp [hr'])
          simp only [spotValue_slot] at slot ⊢
          simpa [afterOne, MachState.load, MachState.addr, slotMem, MachState.setReg,
            Ne.symm notRsp, MachState.loadAt, MachState.anyUndef] using slot }
    obtain ⟨next, restOut⟩ := ih afterOne restReady
    have loadOne : state.load 8 (slotMem (saveOffset ctx r)) = some (value r) :=
      (spotValue_slot state _).symm.trans (ready.slots r (by simp))
    have fullRan :
      run ((r :: rest).map fun reg => .load64 reg (slotMem (saveOffset ctx reg))) state =
        some next := by
      simp [execPlain, loadOne, afterOne, restOut.ran]
    have fullWrites : target.Writes (r :: rest) [] state next := by
      refine
        writes_mono
          (writes_trans (writes_rip (writes_setReg state r (value r)) state.rip) restOut.writes) ?_
          (by simp)
      intro reg hreg
      exact List.mem_cons.mpr (by simpa using hreg)
    refine ⟨next, { ran := fullRan, writes := fullWrites, held := ?_ }⟩
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | inRest
    · rw [writes_kept restOut.writes (List.nodup_cons.mp ready.nodup).1]
      simp [afterOne, MachState.setReg]
    · exact restOut.held r' inRest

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
  have spMid : mid.regs .rsp = some site.base := bracket.rsp_eq
  have spNext : next.regs .rsp = some site.base := (writes_kept stepWrites (by decide)).trans spMid
  have defMid : ∀ a, mid.undef a = false := bracket.writes.defined bracket.body.defined
  refine
    { body := bracket.body
      writes := writes_mono (writes_trans bracket.writes stepWrites) (by simp [wideRegs]) (by simp)
      saved := fun r hr => ?_ }
  exact
    (Writes.slot_apart stepWrites ⟨_, spNext, spMid, defMid, by simp⟩).trans (bracket.saved r hr)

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

/-- Evidence that a wide-setup prefix `code` runs from `start` to `mid` and leaves `mid` meeting
`WideStarted` for `x` and `y`. This is proof-only evidence. -/
private structure WideStartOut (site : PatSite) (code : List Instr) (x y : BitVec 64)
    (start mid : MachState) : Prop where
  /-- the prefix runs from `start` to `mid` -/
  ran : run code start = some mid
  /-- `mid` satisfies `WideStarted` with operands `x` and `y` -/
  started : WideStarted site x y mid

/-- After moving `rhs` into `r11` and saving the kept wide registers, `lhs` still holds its entry
word `inputs.lhsVal`. -/
private theorem wide_start_lhs_kept {site : PatSite} {inputs : BinInputs} {afterSaves : MachState}
    (ready : WideReady site) (operands : BinOperands site inputs)
    (writes12 :
      target.Writes ([.r11] ++ [] : List Reg) ([] ++ wideWords site) site.state afterSaves) :
    target.srcValue afterSaves (site.ctx.src inputs.lhs) = some inputs.lhsVal := by
  have offs := saveOffset_ok site.ctx ready.wordBytes ready.saveSlots
  have hrax := offs.rax
  have hrdx := offs.rdx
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
      exact writes_kept writes12 (fun hm => notR11 (List.mem_singleton.mp hm))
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
      WideStartOut site
        (wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        inputs.lhsVal inputs.rhsVal site.state afterStart := by
  -- Move the right operand into `r11`
  obtain ⟨afterRhs, rhsMove⟩ := run_moveTo_reg .r11 (site.ctx.src inputs.rhs) ready.operands.rhsHeld
  -- Store live wide registers into their save slots
  have savesReady : SavesReady site.ctx site.base (wideKept site.ctx site.pc site.dst) afterRhs :=
    { body :=
        SelTarget.InBody.of_writes ready.wide.body
          ⟨_, _, rhsMove.writes, writes_kept rhsMove.writes (r := .rsp) (by decide)⟩
      slots := ready.wide.saveSlots
      regs := fun r hr => by
        refine ⟨(mem_wideKept hr).1, ?_⟩
        rw [writes_kept rhsMove.writes (by simpa using (wideKept_ne hr).1)]
        exact ready.wide.kept r (mem_wideKept hr).2
      nodup := wideKept_nodup site.ctx site.pc site.dst
      wordBytes := ready.wide.wordBytes }
  obtain ⟨afterSaves, savesOut⟩ :=
    run_saves (wideKept site.ctx site.pc site.dst) afterRhs savesReady
  have writes12 := writes_trans rhsMove.writes savesOut.writes
  have sp2 : afterSaves.regs .rsp = some site.base :=
    (writes_kept writes12 (by decide)).trans ready.wide.body.sp
  -- Move the left operand into `rax`
  have lhsKept := wide_start_lhs_kept ready.wide ready.operands writes12
  obtain ⟨afterStart, lhsMove⟩ := run_moveTo_reg .rax (site.ctx.src inputs.lhs) lhsKept
  have sp3 : afterStart.regs .rsp = some site.base :=
    (writes_kept lhsMove.writes (r := .rsp) (by decide)).trans sp2
  have fullRan :
    run (wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        site.state =
      some afterStart := by
    dsimp only [wideStart]
    erw [run_append, run_append, rhsMove.ran]
    simp only [Option.bind_some]
    erw [savesOut.ran]
    simp only [Option.bind_some]
    exact lhsMove.ran
  have fullWrites : target.Writes wideRegs (wideWords site) site.state afterStart := by
    refine writes_mono (writes_trans writes12 lhsMove.writes) ?_ ?_
    · intro r hr
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [wideRegs]
      · simp [wideRegs]
    · intro w hw
      simp only [List.nil_append, List.append_nil] at hw
      exact hw
  have fullBracket : WideBracket site afterStart :=
    { body := ready.wide.body
      writes := fullWrites
      saved := fun r hr => by
        rw [Writes.slot_apart lhsMove.writes
            ⟨_, sp3, sp2, savesOut.writes.defined (rhsMove.writes.defined ready.wide.body.defined),
              by simp⟩,
          savesOut.saved r hr, writes_kept rhsMove.writes (by simpa using (wideKept_ne hr).1)] }
  have r11Held : afterStart.regs .r11 = some inputs.rhsVal :=
    (writes_kept lhsMove.writes (by decide)).trans
      ((writes_kept savesOut.writes List.not_mem_nil).trans rhsMove.held)
  exact
    ⟨afterStart,
      { ran := fullRan
        started := { bracket := fullBracket, rax := lhsMove.held, r11 := r11Held } }⟩

/-- Evidence that `wideRestore` runs from `before` to `afterRestore`, completes `PatDone` from
`site.state`, and preserves `value` in `r11`. This is proof-only evidence. -/
private structure WideRestoreOut (site : PatSite) (value : BitVec 64)
    (before afterRestore : MachState) : Prop where
  /-- `wideRestore` runs from `before` to `afterRestore` -/
  ran : run (wideRestore site.ctx site.pc site.dst) before = some afterRestore
  /-- the combined writes since `site.state` satisfy `PatDone` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state afterRestore
  /-- the result word in `r11` is unchanged -/
  r11 : afterRestore.regs .r11 = some value

/-- Restoring the kept wide registers from their save slots satisfies `PatDone` and preserves the
result word in `r11`. -/
private theorem wide_restore {site : PatSite} {before : MachState} {value : BitVec 64}
    (ready : WideReady site) (bracket : WideBracket site before)
    (r11 : before.regs .r11 = some value) :
    ∃ afterRestore, WideRestoreOut site value before afterRestore := by
  have entryHeld :
    ∀ r ∈ wideKept site.ctx site.pc site.dst,
      site.state.regs r = some ((site.state.regs r).getD 0) := by
    intro r hr
    obtain ⟨v, hv⟩ : ∃ v, site.state.regs r = some v :=
      Option.isSome_iff_exists.mp (ready.kept r (mem_wideKept hr).2)
    rw [hv]
    rfl
  have restReady :
    RestoresReady site.ctx (fun r => (site.state.regs r).getD 0)
      (wideKept site.ctx site.pc site.dst) before :=
    { notRsp := fun r hr => (wideKept_ne hr).2
      nodup := wideKept_nodup site.ctx site.pc site.dst
      slots := fun r hr => (bracket.saved r hr).trans (entryHeld r hr) }
  obtain ⟨afterRestore, restOut⟩ :=
    run_restores (wideKept site.ctx site.pc site.dst) before restReady
  have restoredOk :
    ∀ r ∈ wideKept site.ctx site.pc site.dst, afterRestore.regs r = site.state.regs r := fun r hr =>
    (restOut.held r hr).trans (entryHeld r hr).symm
  have notRsp : Reg.rsp ∉ wideRegs ++ wideKept site.ctx site.pc site.dst := by
    simp only [List.mem_append, not_or]
    exact ⟨by decide, fun h => (wideKept_ne h).2 rfl⟩
  have regOk :
    ∀ r ∈ wideRegs ++ wideKept site.ctx site.pc site.dst,
      r = .r10 ∨
        r = .r11 ∨
        site.dst = .reg r ∨
        (site.ctx.keeps site.pc site.dst r = false ∧ r ∉ calleeSaved) ∨
        afterRestore.regs r = site.state.regs r := by
    intro r hr
    rcases List.mem_append.mp hr with inWide | inKept
    · simp only [wideRegs, List.mem_cons, List.not_mem_nil, or_false] at inWide
      rcases inWide with rfl | rfl | rfl
      · exact .inr (.inl rfl)
      · by_cases keep : site.ctx.keeps site.pc site.dst .rax = true
        · exact .inr (.inr (.inr (.inr (restoredOk .rax (List.mem_filter.mpr ⟨by simp, keep⟩)))))
        · exact .inr (.inr (.inr (.inl ⟨by simpa using keep, by decide⟩)))
      · by_cases keep : site.ctx.keeps site.pc site.dst .rdx = true
        · exact .inr (.inr (.inr (.inr (restoredOk .rdx (List.mem_filter.mpr ⟨by simp, keep⟩)))))
        · exact .inr (.inr (.inr (.inl ⟨by simpa using keep, by decide⟩)))
    · exact .inr (.inr (.inr (.inr (restoredOk r inKept))))
  have wordOk : ∀ w ∈ wideWords site ++ [], target.WordOk site.ctx.frame site.base site.dst w := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [wideWords] using hw)
    refine .inr ⟨saveOrder.idxOf r, ?_, rfl⟩
    rw [ready.saveSlots]
    rcases (mem_wideKept hr).1 with rfl | rfl <;> decide
  exact
    ⟨afterRestore,
      { ran := restOut.ran
        patDone := patDone_mk (writes_trans bracket.writes restOut.writes) ⟨notRsp, regOk, wordOk⟩
        r11 := (writes_kept restOut.writes (fun h => (wideKept_ne h).1 rfl)).trans r11 }⟩

/-- The restore-and-finish instruction tail shared by wide patterns. -/
private def wideTail (site : PatSite) : List Instr :=
  wideRestore site.ctx site.pc site.dst ++ finish site.dst

/-- Evidence that `wideTail site` runs straight from `before` to `final`, leaves `value` in
`site.dst`, and satisfies `PatDone` from `site.state`. This is proof-only evidence. -/
private structure WideFinishOut (site : PatSite) (value : BitVec 64) (before final : MachState) :
    Prop where
  /-- the restore and final move run as straight-line code -/
  ran : target.Straight (wideTail site) before final
  /-- the destination spot holds `value` -/
  valueHeld : target.spotValue final site.dst = some value
  /-- the combined writes since `site.state` satisfy `PatDone` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state final

/-- Running `wideRestore` followed by `finish` moves `value` from `r11` into `site.dst` as
straight-line code and satisfies `PatDone`. -/
private theorem wide_finish_runs {site : PatSite} {before : MachState} {value : BitVec 64}
    (ready : WideReady site) (bracket : WideBracket site before)
    (r11 : before.regs .r11 = some value) : ∃ final, WideFinishOut site value before final := by
  obtain ⟨afterRestore, restoreOut⟩ := wide_restore ready bracket r11
  obtain ⟨final, finOut⟩ :=
    run_finish
      { body := ready.body
        dstOk := ready.dstOk
        done := restoreOut.patDone
        held := restoreOut.r11
        resOk := .inl rfl }
  have finishRan := finOut.ran
  have valueHeld := finOut.valueHeld
  have patDone := finOut.patDone
  have tailKeepsRsp : (wideTail site).all keepsRsp = true := by
    simp only [wideTail, finish, wideRestore, List.all_append, List.all_map, Function.comp_def,
      keepsRsp, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun r hr => ?_, ?_⟩
    · simpa using (wideKept_ne hr).2
    · exact List.all_eq_true.mp (moveTo_keepsRsp _ _ (dstOk_ne_rsp ready.dstOk))
  have tailRan : run (wideTail site) before = some final := by
    simp only [wideTail, finish, run_append, restoreOut.ran, Option.bind_some]
    exact finishRan
  exact
    ⟨final,
      { ran := straight_of_run tailKeepsRsp tailRan
        valueHeld
        patDone }⟩

/-- Evidence that a straight-line wide computation body runs from `before` to `after`, preserves
`WideBracket`, and places `value` in `r11`. This is proof-only evidence. -/
private structure WideResultOut (site : PatSite) (body : List Instr) (value : BitVec 64)
    (before after : MachState) : Prop where
  /-- the computation body runs as straight-line code -/
  ran : target.Straight body before after
  /-- the wide bracket invariant holds after the computation -/
  bracket : WideBracket site after
  /-- the computed value sits in `r11` -/
  r11 : after.regs .r11 = some value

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

/-- The setup prefix followed by the zero test on `r11`. -/
private def DivTask.preTest (task : DivTask) : List Instr :=
  task.pre ++ [.testRR .r11 .r11]

/-- The two instructions executed inside the non-zero division branch. -/
private def DivTask.skipBody (task : DivTask) : List Instr :=
  [task.divInstr, .movRR .r11 task.resultReg]

/-- The forward conditional skip guarding `divInstr` against a zero divisor. -/
private def DivTask.skip (task : DivTask) (site : PatSite) : SkipIf where
  target := target
  branch := .jcc .e (site.ctx.freshBase + site.pc)
  holds := fun st => Cond.e.eval st.flags
  body := task.skipBody
  labelInstr := .label (site.ctx.freshBase + site.pc)
  label := site.ctx.freshBase + site.pc

/-- The full instruction sequence emitted for `task` at `site`. -/
private def DivTask.code (task : DivTask) (site : PatSite) : List Instr :=
  task.pre ++
    [.testRR .r11 .r11, .jcc .e (site.ctx.freshBase + site.pc), task.divInstr,
      .movRR .r11 task.resultReg, .label (site.ctx.freshBase + site.pc)] ++
    wideRestore site.ctx site.pc site.dst ++
    finish site.dst

/-- `task.code site` splits into `task.preTest`, the conditional skip block `(task.skip site).code`,
and `wideTail site`. -/
private theorem DivTask.code_eq (task : DivTask) (site : PatSite) :
    task.code site =
      task.preTest ++ (show List Instr from (task.skip site).code) ++ wideTail site := by
  have skipEq :
    (show List Instr from (task.skip site).code) =
      [.jcc .e (site.ctx.freshBase + site.pc), task.divInstr, .movRR .r11 task.resultReg,
        .label (site.ctx.freshBase + site.pc)] :=
    rfl
  rw [skipEq]
  simp only [DivTask.code, DivTask.preTest, wideTail, List.append_assoc, List.cons_append,
    List.nil_append]

/-- The conditional skip of a division task is well-formed whenever `divInstr` keeps `rsp`. -/
private theorem DivTask.skip_wellFormed (task : DivTask) (site : PatSite)
    (keeps : keepsRsp task.divInstr = true) : (task.skip site).WellFormed := by
  refine { branchCtl := rfl, bodyNoLabels := ?_, targetCtl := rfl }
  intro instr mem label hctl
  have mem' : instr ∈ [task.divInstr, Instr.movRR .r11 task.resultReg] := mem
  rcases List.mem_cons.mp mem' with rfl | memTail
  · have hplain : ctlOf task.divInstr = .label label := hctl
    rw [ctl_of_keepsRsp keeps] at hplain
    cases hplain
  · obtain rfl := List.mem_singleton.mp memTail
    cases hctl

/-- Preconditions for `div_runs`, ensuring that `task.pre` preserves `rsp` and runs `site.state`
to a `WideStarted` state and that `task.divInstr` computes `task.quotient` and `task.remVal`. This
is proof-only evidence. -/
private structure DivSetup (site : PatSite) (task : DivTask) : Prop where
  /-- every instruction in `task.pre` keeps `rsp` -/
  preKeepsRsp : task.pre.all keepsRsp = true
  /-- `task.pre` runs `site.state` to a `WideStarted` state holding `dividend` and `divisor` -/
  started : ∃ afterPre, WideStartOut site task.pre task.dividend task.divisor site.state afterPre
  /-- `task.divInstr` divides `dividend` by non-zero `divisor` -/
  divides : Divides task.divInstr task.dividend task.divisor task.quotient task.remVal

/-- Evidence that `task.preTest` runs straight from `site.state` to `afterTest`, keeping
`WideStarted` and setting flags so `Cond.e` tests whether `task.divisor = 0`. This is proof-only
evidence. -/
private structure TestZeroOut (site : PatSite) (task : DivTask) (afterTest : MachState) : Prop where
  /-- the setup prefix and `test r11, r11` run as straight-line code -/
  ran : target.Straight task.preTest site.state afterTest
  /-- the wide bracket and operands hold after the test -/
  started : WideStarted site task.dividend task.divisor afterTest
  /-- `Cond.e` evaluates to `true` iff `task.divisor = 0` -/
  branchCond : Cond.e.eval afterTest.flags = some (decide (task.divisor = 0))

/-- Running `task.pre` followed by `test r11, r11` executes as straight-line code, preserves
`WideStarted`, and sets the zero flag according to whether `task.divisor = 0`. -/
private theorem test_zero_runs (site : PatSite) (task : DivTask) (setup : DivSetup site task) :
    ∃ afterTest, TestZeroOut site task afterTest := by
  obtain ⟨afterPre, preOut⟩ := setup.started
  let testFlags : Flags := resultFlags (task.divisor &&& task.divisor) false false
  let afterTest : MachState :=
    { afterPre with
      flags := testFlags, rip := afterPre.rip }
  have preTestRan : run task.preTest site.state = some afterTest := by
    dsimp only [DivTask.preTest]
    erw [run_append, preOut.ran]
    simp [execPlain, preOut.started.r11, afterTest, testFlags]
  have preTestKeeps : task.preTest.all keepsRsp = true := by
    simp [DivTask.preTest, setup.preKeepsRsp, keepsRsp]
  have branchCond : Cond.e.eval afterTest.flags = some (decide (task.divisor = 0)) := by
    by_cases zero : task.divisor = 0
    · simp [afterTest, testFlags, Cond.eval, resultFlags, zero]
    · have zero64 : ¬task.divisor = 0#64 := zero
      simp [afterTest, testFlags, Cond.eval, resultFlags, zero64]
  exact
    ⟨afterTest,
      { ran := straight_of_run preTestKeeps preTestRan
        started :=
          { bracket := preOut.started.bracket.withFlags testFlags
            rax := preOut.started.rax
            r11 := preOut.started.r11 }
        branchCond }⟩

/-- On a non-zero divisor, executing `[task.divInstr, mov r11, res]` runs straight, preserves
`WideBracket`, and places `task.nonzeroValue` in `r11`. -/
private theorem div_body_runs {site : PatSite} {task : DivTask} {afterTest : MachState}
    (started : WideStarted site task.dividend task.divisor afterTest)
    (divides : Divides task.divInstr task.dividend task.divisor task.quotient task.remVal)
    (nonzero : task.divisor ≠ 0) :
    ∃ afterDiv, WideResultOut site task.skipBody task.nonzeroValue afterTest afterDiv := by
  let afterDiv : MachState :=
    {
      ((afterTest.setReg .rax task.quotient).setReg .rdx task.remVal).setReg .r11
        task.nonzeroValue with
      flags := Flags.undefined, rip := afterTest.rip }
  have stepWrites :=
    writes_wideRegs afterTest task.quotient task.remVal task.nonzeroValue Flags.undefined
  have bodyKeeps : task.skipBody.all keepsRsp = true := by
    simp only [DivTask.skipBody, List.all_cons, List.all_nil, divides.keeps]
    simp [keepsRsp]
  have bodyRan : run task.skipBody afterTest = some afterDiv := by
    have divided := divides.runs afterTest started.rax started.r11 nonzero
    simp only [DivTask.skipBody, run_cons, divided, Option.bind_some]
    cases hrem : task.remainder <;>
      simp [DivTask.resultReg, DivTask.nonzeroValue, hrem, execPlain, afterDiv, MachState.setReg]
  exact
    ⟨afterDiv,
      { ran := straight_of_run bodyKeeps bodyRan
        bracket := started.bracket.advance stepWrites
        r11 := by simp [afterDiv, MachState.setReg] }⟩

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

/-- A division pattern puts `task.value` in `site.dst` and restores any live registers among
`rax` and `rdx`. First `task.preTest` loads the operands and tests `r11` against zero, then the
conditional skip joins the zero and non-zero branches into `WideBlockOut`, and finally
`wide_finish_runs` restores the saved registers and moves the result into `site.dst`. -/
private theorem div_runs (site : PatSite) (task : DivTask) (ready : WideReady site)
    (setup : DivSetup site task) : BinDoneSite site (task.code site) task.value := by
  -- Run the setup prefix and test whether the divisor in `r11` is zero
  obtain ⟨afterTest, testOut⟩ := test_zero_runs site task setup
  have spTest : afterTest.regs .rsp = some site.base := testOut.started.bracket.rsp_eq
  have skipWf : (task.skip site).WellFormed := task.skip_wellFormed site setup.divides.keeps
  -- Run the conditional skip, joining both branches into `WideBlockOut`
  have branchOut :
    ∃ afterBranch,
      WideBlockOut site (show List Instr from (task.skip site).code) task.value afterTest
        afterBranch := by
    by_cases zero : task.divisor = 0
    · -- Divisor is zero, so the branch jumps over `divInstr` and leaves `0` in `r11`
      have taken : (task.skip site).holds afterTest = some true := by
        simpa [DivTask.skip, zero] using testOut.branchCond
      have skipRan := (task.skip site).run_taken skipWf taken (spIn_base spTest)
      have r11Zero : afterTest.regs .r11 = some task.value := by
        simpa [DivTask.value, zero] using testOut.started.r11
      exact ⟨afterTest, { ran := skipRan, bracket := testOut.started.bracket, r11 := r11Zero }⟩
    · -- Divisor is non-zero, so control falls through into `divInstr` and the result move
      have zero64 : ¬task.divisor = 0#64 := zero
      have notTaken : (task.skip site).holds afterTest = some false := by
        simpa [DivTask.skip, zero64] using testOut.branchCond
      obtain ⟨afterDiv, divOut⟩ := div_body_runs testOut.started setup.divides zero
      have skipRan :=
        (task.skip site).run_fallthrough skipWf notTaken (divOut.ran.runsIn (spIn_base spTest))
      have r11Val : afterDiv.regs .r11 = some task.value := by
        simpa [DivTask.value, zero64] using divOut.r11
      exact ⟨afterDiv, { ran := skipRan, bracket := divOut.bracket, r11 := r11Val }⟩
  obtain ⟨afterBranch, branch⟩ := branchOut
  -- Restore kept wide registers and move the result from `r11` into `site.dst`
  obtain ⟨final, finishOut⟩ := wide_finish_runs ready branch.bracket branch.r11
  -- Compose prefix, conditional skip, and restore-and-finish tail into one block run
  have blockRan :
    target.BlockRuns site.base.toNat site.base.toNat (task.code site) site.state final := by
    rw [task.code_eq site]
    exact (branch.ran.prependStraight testOut.ran).appendStraight finishOut.ran
  have spFinal : final.regs .rsp = some site.base := finishOut.ran.sp.trans branch.bracket.rsp_eq
  exact
    ⟨final,
      { block := blockRan
        sp := spFinal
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
      WideStartOut site signFix (x * signFactor y) (y * signFactor y) afterStart afterFix := by
  let fix := minusOne y
  let factor := signFactor y
  let overflow : BitVec 64 → Bool := fun v => (v * factor).toInt != v.toInt * factor.toInt
  let afterFix : MachState :=
    {
      (((((afterStart.setReg .rdx fix).setReg .rdx (fix + fix)).setReg .rdx (~~~(fix + fix))).setReg
                .rdx factor).setReg
            .rax (x * factor)).setReg
        .r11 (y * factor) with
      flags := { zf := none, sf := none, cf := some (overflow y), of := some (overflow y) },
      rip := afterStart.rip }
  have stepWrites : target.Writes wideRegs [] afterStart afterFix := by
    have raw :
      target.Writes ([.rdx, .rdx, .rdx, .rdx, .rax, .r11] : List Reg) [] afterStart afterFix :=
      writes_ripFlags
        ((writes_setReg afterStart .rdx _).trans
          ((writes_setReg _ .rdx _).trans
            ((writes_setReg _ .rdx _).trans
              ((writes_setReg _ .rdx _).trans
                ((writes_setReg _ .rax _).trans (writes_setReg _ .r11 _))))))
        afterStart.rip { zf := none, sf := none, cf := some (overflow y), of := some (overflow y) }
    exact writes_mono raw (by simp [wideRegs]) (by simp)
  have ranFix : run signFix afterStart = some afterFix := by
    simp [signFix, run, execPlain, started.r11, started.rax, AluOp.eval, Cond.eval, resultFlags,
      MachState.setReg, afterFix, fix, factor, signFactor, minusOne, overflow, cmp_allOnes_zf]
  exact
    ⟨afterFix,
      { ran := ranFix
        started :=
          { bracket := started.bracket.advance stepWrites
            rax := by simp [afterFix, MachState.setReg, factor]
            r11 := by simp [afterFix, MachState.setReg, factor] } }⟩

/-- `div r11` divides unsigned. -/
private theorem div_divides (x y : BitVec 64) : Divides (.div .r11) x y (x / y) (x % y) := by
  refine { keeps := rfl, runs := ?_ }
  intro state hx hy nz
  have nz' : ¬y = 0#64 := nz
  simp [execPlain, hx, hy, nz']

/-- `idiv r11` divides signed whenever the divisor is not `-1`. -/
private theorem idiv_divides {x y : BitVec 64} (notMinus : y ≠ BitVec.allOnes 64) :
    Divides (.idiv .r11) x y (x.sdiv y) (x.srem y) := by
  refine { keeps := rfl, runs := ?_ }
  intro state hx hy nz
  have nz' : ¬y = 0#64 := nz
  have notMinus' : ¬y = 18446744073709551615#64 := by simpa using notMinus
  simp [execPlain, MachState.idiv, hx, hy, nz', notMinus']

/-- Every instruction in `wideStart` preserves `rsp`. -/
private theorem wideStart_keepsRsp (site : PatSite) (inputs : BinInputs) :
    (wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)).all
        keepsRsp =
      true := by
  simp only [wideStart, List.all_append, Bool.and_eq_true]
  refine
    ⟨⟨moveTo_keepsRsp _ _
          (fun _ h => by
            cases h
            decide),
        ?_⟩,
      moveTo_keepsRsp _ _
        (fun _ h => by
          cases h
          decide)⟩
  simp [keepsRsp]

/-- `DivTask.ofUnsigned` constructs the `DivTask` for unsigned division or remainder at `site`. -/
private def DivTask.ofUnsigned (site : PatSite) (inputs : BinInputs) (remainder : Bool) :
    DivTask where
  pre := wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
  divInstr := .div .r11
  remainder
  dividend := inputs.lhsVal
  divisor := inputs.rhsVal
  quotient := inputs.lhsVal / inputs.rhsVal
  remVal := inputs.lhsVal % inputs.rhsVal

/-- `DivTask.ofSigned` constructs the `DivTask` for signed division or remainder at `site`, after
`signFix`. -/
private def DivTask.ofSigned (site : PatSite) (inputs : BinInputs) (remainder : Bool) : DivTask :=
  let lhs : BitVec 64 := inputs.lhsVal
  let rhs : BitVec 64 := inputs.rhsVal
  { pre :=
      wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) ++
        signFix
    divInstr := .idiv .r11
    remainder
    dividend := lhs * signFactor rhs
    divisor := rhs * signFactor rhs
    quotient := (lhs * signFactor rhs).sdiv (rhs * signFactor rhs)
    remVal := (lhs * signFactor rhs).srem (rhs * signFactor rhs) }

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
  obtain ⟨afterStart, startOut⟩ := wide_start site inputs ready
  have startRsp := wideStart_keepsRsp site inputs
  cases signed
  · -- Unsigned division or remainder runs `div r11` directly after `wideStart`
    let task := DivTask.ofUnsigned site inputs remainder
    have setup : DivSetup site task :=
      { preKeepsRsp := startRsp
        started := ⟨afterStart, startOut⟩
        divides := div_divides lhs rhs }
    have done := div_runs site task ready.wide setup
    cases remainder <;>
      · simp only [selectDiv, DivTask.ofUnsigned, DivTask.code, DivTask.value, DivTask.nonzeroValue,
          DivTask.resultReg, BinOp.eval, task, List.append_nil, List.append_assoc,
          Bool.false_eq_true, ↓reduceIte] at done ⊢
        exact done
  · -- Signed division or remainder runs `signFix` first so `idiv` never sees `-1`
    obtain ⟨afterFix, fixOut⟩ := sign_fix startOut.started
    let task := DivTask.ofSigned site inputs remainder
    have preRan : run task.pre site.state = some afterFix := by
      dsimp only [task, DivTask.ofSigned]
      erw [run_append, startOut.ran]
      exact fixOut.ran
    have setup : DivSetup site task :=
      { preKeepsRsp := by simp [task, DivTask.ofSigned, startRsp, signFix, keepsRsp]
        started := ⟨afterFix, { ran := preRan, started := fixOut.started }⟩
        divides := idiv_divides (signFactor_ne_allOnes rhs) }
    have done := div_runs site task ready.wide setup
    have valEq : task.value = (if remainder then BinOp.srem else BinOp.sdiv).eval lhs rhs :=
      signFix_value lhs rhs remainder
    rw [valEq] at done
    simp only [selectDiv, DivTask.ofSigned, DivTask.code, DivTask.resultReg, task, ite_true, lhs,
      rhs] at done ⊢
    exact done

/-! ## High word of a product -/

/-- Running `[mulR r11, mov r11, rdx]` leaves the unsigned high 64 bits of `x * y` in `r11` and
preserves `WideBracket`. -/
private theorem mulhu_body_runs {site : PatSite} {x y : BitVec 64} {afterStart : MachState}
    (started : WideStarted site x y afterStart) :
    ∃ afterMul,
      WideResultOut site [.mulR .r11, .movRR .r11 .rdx] (BinOp.mulhu.eval x y) afterStart
        afterMul := by
  let high := x.toNat * y.toNat / 2 ^ 64
  let fl : Flags := { zf := none, sf := none, cf := some (high != 0), of := some (high != 0) }
  let afterMul : MachState :=
    {
      ((afterStart.setReg .rax (BitVec.ofNat 64 (x.toNat * y.toNat))).setReg .rdx
            (BitVec.ofNat 64 high)).setReg
        .r11 (BitVec.ofNat 64 high) with
      flags := fl, rip := afterStart.rip }
  have stepWrites :=
    writes_wideRegs afterStart (BitVec.ofNat 64 (x.toNat * y.toNat)) (BitVec.ofNat 64 high)
      (BitVec.ofNat 64 high) fl
  have bodyKeeps : ([Instr.mulR .r11, .movRR .r11 .rdx]).all keepsRsp = true := by simp [keepsRsp]
  have bodyRan : run [.mulR .r11, .movRR .r11 .rdx] afterStart = some afterMul := by
    simp [execPlain, started.r11, started.rax, afterMul, high, fl, MachState.setReg]
  exact
    ⟨afterMul,
      { ran := straight_of_run bodyKeeps bodyRan
        bracket := started.bracket.advance stepWrites
        r11 := by simp [afterMul, high, BinOp.eval, MachState.setReg] }⟩

/-- The high-product pattern computes the unsigned high 64 bits of the product into `site.dst`
and restores any live registers among `rax` and `rdx`. -/
public theorem bin_mulhu (site : PatSite) (inputs : BinInputs) (ready : WideBinReady site inputs) :
    BinDoneSite site
      (selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (BinOp.mulhu.eval inputs.lhsVal inputs.rhsVal) := by
  -- Save live wide registers and load operands into `rax` and `r11`
  obtain ⟨afterStart, startOut⟩ := wide_start site inputs ready
  have startKeeps := wideStart_keepsRsp site inputs
  have startStraight := straight_of_run startKeeps startOut.ran
  -- Compute the wide product and move its high word into `r11`
  obtain ⟨afterMul, mulOut⟩ := mulhu_body_runs startOut.started
  -- Restore kept wide registers and move the high word from `r11` into `site.dst`
  obtain ⟨final, finishOut⟩ := wide_finish_runs ready.wide mulOut.bracket mulOut.r11
  -- Compose the three straight-line stages into a block run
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
    exact startStraight.append (mulOut.ran.append finishOut.ran)
  exact
    ⟨final,
      { block := BlockRuns.ofStraight fullStraight (spIn_base ready.wide.body.sp)
        sp := fullStraight.sp.trans ready.wide.body.sp
        valueHeld := finishOut.valueHeld
        patDone := finishOut.patDone }⟩

end Millipede.X64.Sel
