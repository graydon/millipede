module

public import Millipede.Target.X64.SelOkBin

/-!
# x86-64's division and the high word of a product

This module proves that the x86-64 wide-register binary patterns `selectDiv` and `selectMulHi`,
which clobber `rax` and `rdx`, compute Lin's semantics while preserving live values in `rax` and
`rdx` across their save slots. Conditional save/restore combinators `save_wide_cond` and
`restore_wide_cond` run the live subset of `{rax, rdx}`, and `StraightRun.of_straight` discharges
`signFix`, `mulR`, `div`/`idiv`, and `testRR`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes BlockRuns SkipIf spIn_base)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Save-slot offsets and conditional wide-register save/restore -/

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

/-- Preconditions shared by x86-64 wide-register patterns `selectDiv` and `selectMulHi`, ensuring
8-byte words, a valid frame body and destination, defined live registers, and all save slots. This
is proof-only evidence. -/
public structure WideReady (site : PatSite) : Prop where
  /-- the frame uses 8-byte words -/
  wordBytes : site.ctx.frame.wordBytes = 8
  /-- valid frame body and destination spot -/
  siteOk : PatReady site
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

/-- Decomposes `wideKept` into conditional singletons for `rax` and `rdx`. -/
private theorem wideKept_eq (ctx : SelCtx) (pc : Nat) (dst : Spot) :
    wideKept ctx pc dst =
      (if ctx.keeps pc dst .rax then [.rax] else []) ++
        (if ctx.keeps pc dst .rdx then [.rdx] else []) := by
  unfold wideKept
  cases hA : ctx.keeps pc dst .rax <;> cases hD : ctx.keeps pc dst .rdx <;> simp [hA, hD]

/-- Maps any function over `wideKept` into the concatenation of conditional singletons for `rax`
and `rdx`. -/
private theorem wideKept_map {α : Type} (ctx : SelCtx) (pc : Nat) (dst : Spot) (f : Reg → α) :
    (wideKept ctx pc dst).map f =
      (if ctx.keeps pc dst .rax then [f .rax] else []) ++
        (if ctx.keeps pc dst .rdx then [f .rdx] else []) := by
  rw [wideKept_eq, List.map_append]
  cases ctx.keeps pc dst .rax <;> cases ctx.keeps pc dst .rdx <;> simp

/-- Preconditions for conditionally saving wide register `r` to its save slot. This is proof-only
evidence. -/
private structure SaveWideReady (site : PatSite) (r : Reg) (s : MachState) : Prop where
  /-- wide-operation preconditions at `site` -/
  wide : WideReady site
  /-- stack body invariant holds in `s` -/
  body : target.InBody site.base site.ctx.frame.stackBytes s
  /-- `r` is either `rax` or `rdx` -/
  isWide : r = .rax ∨ r = .rdx
  /-- when `r` is live, `s` still holds its entry value -/
  keptEq : site.ctx.keeps site.pc site.dst r = true → s.regs r = site.state.regs r

/-- Conditionally saves wide register `r ∈ {.rax, .rdx}` to its save slot when live. -/
private theorem save_wide_cond {site : PatSite} {s : MachState} (r : Reg)
    (ready : SaveWideReady site r s) :
    ∃ s',
      StraightRun target
          (if site.ctx.keeps site.pc site.dst r then [.store64 (slotMem (saveOffset site.ctx r)) r]
          else [])
          ⟨[],
            if site.ctx.keeps site.pc site.dst r then [site.base.toNat + saveOffset site.ctx r]
            else []⟩
          s s' ∧
        (site.ctx.keeps site.pc site.dst r = true →
          target.spotValue s' (.slot (saveOffset site.ctx r)) = site.state.regs r) := by
  cases hk : site.ctx.keeps site.pc site.dst r
  · exact ⟨s, StraightRun.refl target s, fun h => absurd h (by simp)⟩
  · let base : BitVec 64 := site.base
    let ctx : SelCtx := site.ctx
    obtain ⟨hrax, hrdx, hfits⟩ := saveOffset_ok ctx ready.wide.wordBytes ready.wide.saveSlots
    have hf : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by
      rcases ready.isWide with rfl | rfl <;> omega
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ready.wide.kept r hk)
    have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
    have hsp : s.regs .rsp = some base := ready.body.sp
    have hwr0 : s.mem.writable base.toNat ctx.frame.stackBytes = true := ready.body.writable
    obtain ⟨s', r1, hs1⟩ :=
      hoare_storeSlot (offset := saveOffset ctx r) (addr := base.toNat + saveOffset ctx r) s
        ⟨addr_rsp hsp (by omega), SelTarget.writable_sub hwr0 (by omega) (by omega),
          (ready.keptEq hk).trans hv⟩
    exact ⟨s', r1, fun _ => hs1.trans hv.symm⟩

/-- Storing `wideKept`, the live subset of `{rax, rdx}`, to their save slots runs straight, writes
only their save slots, and leaves each live register's word in its slot. -/
private theorem run_saves {site : PatSite} {state : MachState}
    (hbody : target.InBody site.base site.ctx.frame.stackBytes state) (ready : WideReady site)
    (hregs : ∀ r ∈ wideKept site.ctx site.pc site.dst, state.regs r = site.state.regs r) :
    ∃ next,
      StraightRun target
          ((wideKept site.ctx site.pc site.dst).map fun r =>
            .store64 (slotMem (saveOffset site.ctx r)) r)
          ⟨[],
            (wideKept site.ctx site.pc site.dst).map fun r =>
              site.base.toNat + saveOffset site.ctx r⟩
          state next ∧
        ∀ r ∈ wideKept site.ctx site.pc site.dst,
          target.spotValue next (.slot (saveOffset site.ctx r)) = site.state.regs r := by
  let ctx : SelCtx := site.ctx
  let dst : Spot := site.dst
  let base : BitVec 64 := site.base
  obtain ⟨hrax, hrdx, hfits⟩ := saveOffset_ok ctx ready.wordBytes ready.saveSlots
  have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := hbody.noWrap
  obtain ⟨s1, r1, h1⟩ :=
    save_wide_cond .rax
      ⟨ready, hbody, .inl rfl, fun hk => hregs .rax (List.mem_filter.mpr ⟨by simp, hk⟩)⟩
  obtain ⟨s2, r2, h2⟩ :=
    save_wide_cond .rdx
      ⟨ready, r1.inBody hbody, .inr rfl, fun hk =>
        (r1.kept .rdx List.not_mem_nil).trans (hregs .rdx (List.mem_filter.mpr ⟨by simp, hk⟩))⟩
  have rAll : StraightRun target _ ⟨[], _⟩ state s2 := r1.append r2
  refine ⟨s2, ?_, fun r hr => ?_⟩
  · erw [wideKept_map ctx site.pc dst fun r => Instr.store64 (slotMem (saveOffset ctx r)) r,
      wideKept_map ctx site.pc dst fun r => base.toNat + saveOffset ctx r]
    exact rAll
  · obtain ⟨hmem, hk⟩ := List.mem_filter.mp hr
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have sp1 : s1.regs .rsp = some base := r1.straight.sp.trans hbody.sp
      have hapart :
        ∀ w ∈ (if ctx.keeps site.pc dst .rdx then [base.toNat + saveOffset ctx .rdx] else []),
          (base + BitVec.ofNat 64 (saveOffset ctx .rax)).toNat + target.wordBytes ≤ w ∨
            w + target.wordBytes ≤ (base + BitVec.ofNat 64 (saveOffset ctx .rax)).toNat := by
        intro w hw
        cases hkd : ctx.keeps site.pc dst .rdx <;> simp [hkd] at hw
        subst hw
        have hlt : base.toNat + saveOffset ctx .rax < 2 ^ target.wordBits := by
          change base.toNat + saveOffset ctx .rax < 2 ^ 64
          omega
        erw [SelTarget.wordAt_addr base hlt]
        change base.toNat + saveOffset ctx .rax + 8 ≤ base.toNat + saveOffset ctx .rdx ∨ _
        omega
      rw [Writes.slot_apart r2.writes
          ⟨_, r2.straight.sp.trans sp1, sp1, r1.writes.defined hbody.defined, hapart⟩]
      exact h1 hk
    · obtain rfl := List.mem_singleton.mp hmem
      exact h2 hk

/-- Conditionally restores wide register `r ≠ rsp` from its save slot when live. -/
private theorem restore_wide_cond {site : PatSite} {before : MachState} {value : Reg → BitVec 64}
    (r : Reg) (hne : r ≠ .rsp)
    (hslot :
      site.ctx.keeps site.pc site.dst r = true →
        target.spotValue before (.slot (saveOffset site.ctx r)) = some (value r)) :
    ∃ next,
      StraightRun target
          (if site.ctx.keeps site.pc site.dst r then [.load64 r (slotMem (saveOffset site.ctx r))]
          else [])
          (.ofRegs (if site.ctx.keeps site.pc site.dst r then [r] else [])) before next ∧
        (site.ctx.keeps site.pc site.dst r = true → next.regs r = some (value r)) := by
  cases hk : site.ctx.keeps site.pc site.dst r
  · exact ⟨before, StraightRun.refl target before, fun h => absurd h (by simp)⟩
  · have hload : before.load 8 (slotMem (saveOffset site.ctx r)) = some (value r) :=
      (spotValue_slot before _).symm.trans (hslot hk)
    exact
      ⟨{ before.setReg r (value r) with rip := before.rip },
        StraightRun.of_straight (code := [.load64 r (slotMem (saveOffset site.ctx r))]) (rs := [r])
          (by simp [pureWrites, hne]) (by simp [straightExec, execPlain, hload]),
        fun _ => by simp [MachState.setReg]⟩

/-- Loading `wideKept` back from their save slots runs straight, writes only `wideKept`, and
restores each register's word. -/
private theorem run_restores {site : PatSite} {before : MachState} {value : Reg → BitVec 64}
    (hsp : before.regs .rsp = some site.base) (hdef : ∀ a, before.undef a = false)
    (hslots :
      ∀ r ∈ wideKept site.ctx site.pc site.dst,
        target.spotValue before (.slot (saveOffset site.ctx r)) = some (value r)) :
    ∃ next,
      StraightRun target
          ((wideKept site.ctx site.pc site.dst).map fun r =>
            .load64 r (slotMem (saveOffset site.ctx r)))
          (.ofRegs (wideKept site.ctx site.pc site.dst)) before next ∧
        ∀ r ∈ wideKept site.ctx site.pc site.dst, next.regs r = some (value r) := by
  let ctx : SelCtx := site.ctx
  let dst : Spot := site.dst
  obtain ⟨s1, r1, h1⟩ :=
    restore_wide_cond .rax (by decide) fun hk => hslots .rax (List.mem_filter.mpr ⟨by simp, hk⟩)
  obtain ⟨s2, r2, h2⟩ :=
    restore_wide_cond .rdx (by decide) fun hk =>
      (Writes.slot_apart r1.writes
            ⟨_, r1.straight.sp.trans hsp, hsp, hdef, by simp [SelFootprint.ofRegs]⟩).trans
        (hslots .rdx (List.mem_filter.mpr ⟨by simp, hk⟩))
  have rAll : StraightRun target _ (.ofRegs (_ ++ _)) before s2 := r1.append r2
  refine ⟨s2, ?_, fun r hr => ?_⟩
  · erw [wideKept_map ctx site.pc dst fun r => Instr.load64 r (slotMem (saveOffset ctx r)),
      wideKept_eq]
    exact rAll
  · obtain ⟨hmem, hk⟩ := List.mem_filter.mp hr
    rcases List.mem_cons.mp hmem with rfl | hmem
    · refine (r2.kept .rax ?_).trans (h1 hk)
      cases site.ctx.keeps site.pc site.dst .rdx
      · exact fun h => nomatch h
      · exact fun h => nomatch List.mem_singleton.mp h
    · obtain rfl := List.mem_singleton.mp hmem
      exact h2 hk

/-! ## Wide-operation bundles and bracket invariants -/

/-- A kept register of a pattern on `rax` and `rdx` is one of them, and is live after it. -/
private theorem mem_wideKept {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (h : r ∈ wideKept ctx pc dst) : (r = .rax ∨ r = .rdx) ∧ ctx.keeps pc dst r = true := by
  simpa [wideKept] using List.mem_filter.mp h

/-- A kept register of a pattern on `rax` and `rdx` is neither `r11` nor `rsp`. -/
private theorem wideKept_ne {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (h : r ∈ wideKept ctx pc dst) : r ≠ .r11 ∧ r ≠ .rsp := by
  rcases (mem_wideKept h).1 with rfl | rfl <;> decide

/-- The memory addresses of the save slots of the kept wide registers at `site`. -/
private def wideWords (site : PatSite) : List Nat :=
  (wideKept site.ctx site.pc site.dst).map fun r => site.base.toNat + saveOffset site.ctx r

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
  (bracket.writes.regs .rsp
        (by
          change Reg.rsp ∉ wideRegs
          decide)).trans
    bracket.body.sp

/-- Advancing from `mid` to `next` while writing only registers in `wideRegs` and no memory
preserves `WideBracket`. -/
private theorem WideBracket.advance {site : PatSite} {mid next : MachState} {regs : List Reg}
    (bracket : WideBracket site mid) (stepWrites : target.Writes regs [] mid next)
    (hsub : ∀ r ∈ regs, r ∈ wideRegs) : WideBracket site next := by
  have wWide : target.Writes wideRegs [] mid next := stepWrites.mono hsub (fun _ h => nomatch h)
  have spMid := bracket.rsp_eq
  have spNext : next.regs .rsp = some site.base :=
    (wWide.regs .rsp
          (by
            change Reg.rsp ∉ wideRegs
            decide)).trans
      spMid
  exact
    ⟨bracket.body,
      (bracket.writes.trans wWide).mono (fun _ h => (List.mem_append.mp h).elim id id)
        (fun _ h => (List.mem_append.mp h).elim id (fun h => nomatch h)),
      fun r hr =>
      (Writes.slot_apart wWide
            ⟨_, spNext, spMid, bracket.writes.defined bracket.body.defined, by simp⟩).trans
        (bracket.saved r hr)⟩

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
  have hnoWrap : site.base.toNat + site.ctx.frame.stackBytes < 2 ^ 64 := ready.siteOk.body.noWrap
  have sp2 : afterSaves.regs .rsp = some site.base :=
    (writes12.regs .rsp
          (by
            change Reg.rsp ∉ ([.r11] ++ [] : List Reg)
            decide)).trans
      ready.siteOk.body.sp
  rw [← operands.lhsHeld]
  cases hlhs : inputs.lhs with
  | loc loc =>
    cases loc with
    | reg
      r =>
      have srcEq : site.ctx.src inputs.lhs = .loc (.reg r) := by
        rw [hlhs]
        rfl
      exact
        writes12.regs r fun hm => (src_reg_ok operands.lhsOk r srcEq).2.2 (List.mem_singleton.mp hm)
    | stack
      n =>
      have hloc : target.LocOk site.ctx.frame (.stack n) := by
        have h := operands.lhsOk
        rw [hlhs] at h
        exact h
      have spillInFrame : site.ctx.frame.spillOffset n + 8 ≤ site.ctx.frame.stackBytes :=
        dstOk_spot hloc
      have spillAboveSaves :
        8 * site.ctx.frame.outArgWords + 24 ≤ site.ctx.frame.spillOffset n := by
        simp only [Frame.spillOffset, ready.wordBytes, ready.saveSlots,
          show saveOrder.length = 7 from rfl]
        omega
      refine
        Writes.slot_apart writes12 ⟨_, sp2, ready.siteOk.body.sp, ready.siteOk.body.defined, ?_⟩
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
    run_saves (rRhs.inBody ready.wide.siteOk.body) ready.wide fun r hr =>
      keptReg rRhs r (wideKept_ne hr).1
  have r12 := rRhs.append rSaves
  obtain ⟨afterStart, rLhs, hRax⟩ :=
    hoare_moveTo_reg .rax (by decide) (site.ctx.src inputs.lhs) afterSaves
      (wide_start_lhs_kept ready.wide ready.operands r12.writes)
  have sp2 : afterSaves.regs .rsp = some site.base :=
    r12.straight.sp.trans ready.wide.siteOk.body.sp
  have fullWrites : target.Writes wideRegs (wideWords site) site.state afterStart :=
    ((rRhs.writes.trans rSaves.writes).trans rLhs.writes).mono
      (fun (r : Reg) hr => by
        change r ∈ (([.r11] ++ []) ++ [.rax] : List Reg) at hr
        change r ∈ wideRegs
        revert hr
        cases r <;> decide)
      (fun _ hw => by
        simp only [SelFootprint.reg, List.mem_append, List.not_mem_nil, false_or, or_false] at hw
        exact hw)
  exact
    ⟨afterStart, (r12.append rLhs).straight,
      ⟨⟨ready.wide.siteOk.body, fullWrites, fun r hr => by
          rw [Writes.slot_apart rLhs.writes
              ⟨_, rLhs.straight.sp.trans sp2, sp2,
                r12.writes.defined ready.wide.siteOk.body.defined, by simp [SelFootprint.reg]⟩,
            hSaved r hr]⟩,
        hRax,
        (keptReg rLhs .r11 (by decide)).trans
          ((rSaves.writes.regs .r11 List.not_mem_nil).trans hR11)⟩⟩

/-- The restore-and-finish instruction tail shared by wide patterns. -/
private def wideTail (site : PatSite) : List Instr :=
  wideRestore site.ctx site.pc site.dst ++ finish site.dst

/-- Running `wideRestore` followed by `finish` restores kept wide registers and moves `value`
from `r11` into `site.dst`, satisfying `PatFinishOut`. -/
private theorem wide_finish_runs {site : PatSite} {before : MachState} {value : BitVec 64}
    (ready : WideReady site) (bracket : WideBracket site before)
    (r11 : before.regs .r11 = some value) :
    ∃ final, PatFinishOut site (wideTail site) value before final := by
  have entryHeld :
    ∀ r ∈ wideKept site.ctx site.pc site.dst,
      site.state.regs r = some ((site.state.regs r).getD 0) :=
    fun r hr => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ready.kept r (mem_wideKept hr).2)
    rw [show site.state.regs r = some v from hv]
    rfl
  obtain ⟨afterRestore, rRest, hRestHeld⟩ :=
    run_restores (site := site) (before := before) (value := fun r => (site.state.regs r).getD 0)
      bracket.rsp_eq (bracket.writes.defined bracket.body.defined) fun r hr =>
      (bracket.saved r hr).trans (entryHeld r hr)
  have restoredOk :
    ∀ r ∈ wideKept site.ctx site.pc site.dst, afterRestore.regs r = site.state.regs r := fun r hr =>
    (hRestHeld r hr).trans (entryHeld r hr).symm
  have wideRegOk :
    ∀ r,
      (r = .rax ∨ r = .rdx) →
        (site.ctx.keeps site.pc site.dst r = false ∧ r ∉ calleeSaved) ∨
          afterRestore.regs r = site.state.regs r :=
    fun r hmem => by
    by_cases keep : site.ctx.keeps site.pc site.dst r = true
    · exact .inr (restoredOk r (List.mem_filter.mpr ⟨by rcases hmem with rfl | rfl <;> simp, keep⟩))
    · exact .inl ⟨by simpa using keep, by rcases hmem with rfl | rfl <;> decide⟩
  have hPat : target.PatDone site.ctx site.pc site.base site.dst site.state afterRestore :=
    patDone_mk (fp := ⟨wideRegs ++ wideKept site.ctx site.pc site.dst, wideWords site ++ []⟩)
      (bracket.writes.trans rRest.writes)
      ⟨by
        simp only [List.mem_append, not_or]
        exact ⟨by decide, fun h => (wideKept_ne h).2 rfl⟩, fun r hr => by
        rcases List.mem_append.mp hr with inWide | inKept
        · simp only [wideRegs, List.mem_cons, List.not_mem_nil, or_false] at inWide
          rcases inWide with rfl | rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inr (wideRegOk .rax (.inl rfl))))
          · exact .inr (.inr (.inr (wideRegOk .rdx (.inr rfl))))
        · exact .inr (.inr (.inr (.inr (restoredOk r inKept)))), fun w hw => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [wideWords] using hw)
        refine .inr ⟨saveOrder.idxOf r, ?_, rfl⟩
        rw [ready.saveSlots]
        rcases (mem_wideKept hr).1 with rfl | rfl <;> decide⟩
  exact
    finish_straight
      ⟨ready.siteOk, rRest.straight, hPat,
        (rRest.kept .r11 fun h => (wideKept_ne h).1 rfl).trans r11, .inl rfl⟩

/-! ## Division pattern -/

/-- A division instruction `divInstr` accepts `pureWrites` and computes `quotient` in `rax` and
`remVal` in `rdx` via `execPlain` whenever `divisor ≠ 0`. This is proof-only evidence. -/
private structure Divides (divInstr : Instr) (dividend divisor quotient remVal : BitVec 64) :
    Prop where
  /-- `divInstr` writes only `rax` and `rdx` -/
  writes : pureWrites divInstr = some [.rax, .rdx]
  /-- `divInstr` is plain (never a label) -/
  plain : ctlOf divInstr = .plain
  /-- `execPlain` sets `rax` to `quotient` and `rdx` to `remVal` when `divisor ≠ 0` -/
  runs :
    ∀ s : MachState,
      s.regs .rax = some dividend →
        s.regs .r11 = some divisor →
        divisor ≠ 0 →
        execPlain s s.rip divInstr =
          some
            { (s.setReg .rax quotient).setReg .rdx remVal with
              flags := Flags.undefined, rip := s.rip }

/-- The parameters of one division or remainder pattern. This is data. -/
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

/-- The Lin division or remainder result word, returning `0` on a zero divisor. -/
private def DivTask.value (task : DivTask) : BitVec 64 :=
  if task.divisor = 0 then 0 else if task.remainder then task.remVal else task.quotient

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
  have spTest := started.bracket.rsp_eq
  have skipWf : (task.skip site).WellFormed := by
    refine ⟨rfl, fun instr mem label hctl => ?_, rfl⟩
    have mem' : instr ∈ [task.divInstr, Instr.movRR .r11 task.resultReg] := mem
    rcases List.mem_cons.mp mem' with rfl | memTail
    · have hplain : ctlOf task.divInstr = .label label := hctl
      rw [divides.plain] at hplain
      cases hplain
    · obtain rfl := List.mem_singleton.mp memTail
      cases hctl
  by_cases zero : task.divisor = 0
  · exact
      ⟨afterTest,
        (task.skip site).run_taken skipWf (by simpa [DivTask.skip, zero] using hcond)
          (spIn_base spTest),
        started.bracket, by simpa [DivTask.value, zero] using started.r11⟩
  · have zero64 : ¬task.divisor = 0#64 := zero
    have hdiv := divides.runs afterTest started.rax started.r11 zero
    obtain ⟨dst, rBody, hr11⟩ :=
      StraightRun.of_straight_post (code := [task.divInstr, .movRR .r11 task.resultReg]) (rs :=
        [.rax, .rdx, .r11]) (src := afterTest) (post := fun d => d.regs .r11 = some task.value)
        (by
          simp only [codeWrites, List.mapM_cons, List.mapM_nil, bind, pure]
          rw [divides.writes]
          simp [pureWrites])
        (by
          simp only [straightExec, hdiv, Option.bind_some]
          cases hrem : task.remainder <;>
            simp [DivTask.resultReg, DivTask.value, zero64, hrem, execPlain, MachState.setReg])
    exact
      ⟨dst,
        (task.skip site).run_fallthrough skipWf (by simpa [DivTask.skip, zero64] using hcond)
          (rBody.straight.runsIn (spIn_base spTest)),
        started.bracket.advance (regs := [.rax, .rdx, .r11]) rBody.writes (by decide), hr11⟩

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
  let testFlags : Flags := resultFlags (task.divisor &&& task.divisor) false false
  have rTest :=
    StraightRun.of_straight (code := [.testRR .r11 .r11]) (rs := []) (src := afterPre) (dst :=
      { afterPre with flags := testFlags }) rfl
      (by simp [straightExec, execPlain, preStarted.r11, testFlags])
  have hcond :
    Cond.e.eval ({ afterPre with flags := testFlags } : MachState).flags =
      some (decide (task.divisor = 0)) := by
    by_cases zero : task.divisor = 0
    · simp [testFlags, Cond.eval, resultFlags, zero]
    · have zero64 : ¬task.divisor = 0#64 := zero
      simp [testFlags, Cond.eval, resultFlags, zero64]
  obtain ⟨afterBranch, branch⟩ :=
    div_skip_runs
      ⟨preStarted.bracket.advance (regs := []) rTest.writes (fun _ h => nomatch h), preStarted.rax,
        preStarted.r11⟩
      divides hcond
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
    simp [DivTask.code, wideTail, List.append_assoc]
  exact
    ⟨final, by
      rw [codeEq]
      exact
        (branch.ran.prependStraight (preStraight.append rTest.straight)).appendStraight
          finishOut.straight,
      finishOut.straight.sp.trans branch.bracket.rsp_eq, finishOut.valueHeld, finishOut.patDone⟩

/-! ## Signed division -/

/-- `1` when a divisor is `-1` and `0` otherwise, as `setcc e` leaves after `cmp r11, -1`. -/
private def minusOne (y : BitVec 64) : BitVec 64 :=
  if y = BitVec.allOnes 64 then 1 else 0

/-- The factor `-1` for divisor `-1` and `1` otherwise that `signFix` multiplies both operands
by. -/
private def signFactor (y : BitVec 64) : BitVec 64 :=
  ~~~(minusOne y + minusOne y) + BitVec.ofInt 64 2

/-- Multiplying any divisor by `signFactor` never produces `-1`, so `idiv` never overflows. -/
private theorem signFactor_ne_allOnes (y : BitVec 64) : y * signFactor y ≠ BitVec.allOnes 64 := by
  by_cases minus : y = BitVec.allOnes 64
  · subst minus
    decide
  · have factor : signFactor y = 1 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]
      decide
    simpa [factor] using minus

/-- Multiplying both operands by `signFactor y` preserves Lin's signed quotient and remainder
while eliminating division by `-1`. -/
private theorem signFix_value (x y : BitVec 64) (remainder : Bool) :
    (if y * signFactor y = 0 then 0
      else
        if remainder then (x * signFactor y).srem (y * signFactor y)
        else (x * signFactor y).sdiv (y * signFactor y)) =
      (if remainder then BinOp.srem else BinOp.sdiv).eval x y := by
  by_cases minus : y = BitVec.allOnes 64
  · subst minus
    have factor : signFactor (BitVec.allOnes 64) = BitVec.allOnes 64 := by decide
    have neg : ∀ z : BitVec 64, z * BitVec.allOnes 64 = -z := fun z => by
      rw [← BitVec.neg_one_eq_allOnes, BitVec.mul_neg, BitVec.mul_one]
    have neg1 : -BitVec.allOnes 64 = 1#64 := by decide
    have sdiv1 : x.sdiv (BitVec.allOnes 64) = -x := by
      rw [BitVec.sdiv_eq, BitVec.msb_allOnes (by decide), neg1]
      cases x.msb <;> simp [BitVec.udiv_one]
    have srem1 : x.srem (BitVec.allOnes 64) = 0 := by
      rw [BitVec.srem_eq, BitVec.msb_allOnes (by decide), neg1]
      cases x.msb <;> simp [BitVec.umod_one]
    rw [factor, neg, neg, neg1]
    cases remainder <;>
      simp only [BinOp.eval, show BitVec.allOnes 64 ≠ 0 by decide,
        show (1#64 : BitVec 64) ≠ 0 by decide, ↓reduceIte, BitVec.sdiv_one, BitVec.srem_one, sdiv1,
        srem1, Bool.false_eq_true] <;>
      rfl
  · have factor : signFactor y = 1 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]
      decide
    cases remainder <;> simp [factor, BinOp.eval]

/-- Running `signFix` from a `WideStarted` state holding `x` and `y` multiplies both operands by
`signFactor y` and preserves `WideBracket`, discharged in one `StraightRun.of_straight` call. -/
private theorem sign_fix {site : PatSite} {x y : BitVec 64} {afterStart : MachState}
    (started : WideStarted site x y afterStart) :
    ∃ afterFix,
      target.Straight signFix afterStart afterFix ∧
        WideStarted site (x * signFactor y) (y * signFactor y) afterFix := by
  have cmpZf : y - 18446744073709551615#64 = 0#64 ↔ y = BitVec.allOnes 64 := by
    simp only [BitVec.toNat_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
    omega
  obtain ⟨dst, rFix, hregs⟩ :=
    StraightRun.of_straight_post (code := signFix) (rs := [.rdx, .rdx, .rdx, .rdx, .rax, .r11])
      (src := afterStart) (post := fun d =>
      d.regs .rax = some (x * signFactor y) ∧ d.regs .r11 = some (y * signFactor y)) rfl
      (by
        simp [signFix, straightExec, execPlain, started.r11, started.rax, AluOp.eval, Cond.eval,
          resultFlags, MachState.setReg, cmpZf, signFactor, minusOne])
  exact
    ⟨dst, rFix.straight,
      ⟨started.bracket.advance (regs := [.rdx, .rdx, .rdx, .rdx, .rax, .r11]) rFix.writes
          (by decide),
        hregs.1, hregs.2⟩⟩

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
      ⟨wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs),
        .div .r11, remainder, lhs, rhs, lhs / rhs, lhs % rhs⟩
    have done :=
      div_runs site task ready.wide
        ⟨⟨afterStart, startStraight, started⟩,
          ⟨rfl, rfl, fun s hx hy nz => by
            have nz' : ¬rhs = 0#64 := nz
            simp [task, execPlain, hx, hy, nz']⟩⟩
    cases remainder <;>
      · simp only [selectDiv, DivTask.code, DivTask.value, DivTask.resultReg, BinOp.eval, task,
          List.append_nil, List.append_assoc, Bool.false_eq_true, ↓reduceIte] at done ⊢
        exact done
  · obtain ⟨afterFix, fixStraight, fixed⟩ := sign_fix started
    let task : DivTask :=
      ⟨wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) ++
          signFix,
        .idiv .r11, remainder, lhs * signFactor rhs, rhs * signFactor rhs,
        (lhs * signFactor rhs).sdiv (rhs * signFactor rhs),
        (lhs * signFactor rhs).srem (rhs * signFactor rhs)⟩
    have done :=
      div_runs site task ready.wide
        ⟨⟨afterFix, startStraight.append fixStraight, fixed⟩,
          ⟨rfl, rfl, fun s hx hy nz => by
            have nz' : ¬rhs * signFactor rhs = 0#64 := nz
            have notMinus : ¬rhs * signFactor rhs = 18446744073709551615#64 := by
              simpa using signFactor_ne_allOnes rhs
            simp [task, execPlain, MachState.idiv, hx, hy, nz', notMinus]⟩⟩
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
  let x64 : BitVec 64 := inputs.lhsVal
  let y64 : BitVec 64 := inputs.rhsVal
  obtain ⟨dst, rMul, h11⟩ :=
    StraightRun.of_straight_post (code := [.mulR .r11, .movRR .r11 .rdx]) (rs := [.rax, .rdx, .r11])
      (src := afterStart) (post := fun d => d.regs .r11 = some (BinOp.mulhu.eval x64 y64)) rfl
      (by
        have hrax : afterStart.regs .rax = some x64 := started.rax
        have hr11 : afterStart.regs .r11 = some y64 := started.r11
        simp only [straightExec, execPlain, hrax, hr11, MachState.setReg, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def, Option.some.injEq, ↓reduceIte, exists_eq_left']
        simp [BinOp.eval, x64, y64])
  obtain ⟨final, finishOut⟩ :=
    wide_finish_runs ready.wide
      (started.bracket.advance (regs := [.rax, .rdx, .r11]) rMul.writes (by decide)) h11
  have fullStraight :
    target.Straight
      (selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      site.state final := by
    rw [show
        selectMulHi site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) =
          wideStart site.ctx site.pc site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) ++
            ([.mulR .r11, .movRR .r11 .rdx] ++ wideTail site)
        by simp [selectMulHi, wideTail, List.append_assoc]]
    exact startStraight.append (rMul.straight.append finishOut.straight)
  exact
    ⟨final, BlockRuns.ofStraight fullStraight (spIn_base ready.wide.siteOk.body.sp),
      fullStraight.sp.trans ready.wide.siteOk.body.sp, finishOut.valueHeld, finishOut.patDone⟩

end Millipede.X64.Sel
