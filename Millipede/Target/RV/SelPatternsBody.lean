module

public import Millipede.Target.RV.SelPatterns

/-!
# Shared RISC-V patterns of the body on the machine

This module proves soundness of the straight-line body patterns shared between RV32 and RV64:
binary operations, frame-address computation, loads, stores, and conditional branches. It uses
`SelTarget.PatSite`, `BinInputs`, `BinOperands`, `BinDoneSite`, and `StraightBin` so callers
compose structured outcomes without raw index or projection plumbing.

## Theorem map

- `toReg_two` brings two source operands into `t5` and `t6` without clobbering each other.
- `finish_runs` appends `finishWith` to a computed result in `resultReg` to produce `StraightBin`.
- `divRem_runs`, `rol32_runs_32`, `rol32_runs_64`, and `binOpCode_runs` prove the register-level
  binary-operation sequences, and `bin_runs_site` lifts them to `BinDoneSite`.
- `frameAddr_runs_site`, `load_runs_site`, `store_runs_site`, `jnz_runs_site`, and
  `jcmp_runs_site` prove the remaining body patterns consumed by `SelProof.patternsOf`.
-/

namespace Millipede.RV

open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)
open Millipede.Backend (SelTarget Spot Src wordOf)
open Millipede.Backend.SelTarget (PatSite BinInputs BinOperands BinOutcome BinDoneSite StraightBin)

/-! ## Operands -/

/-- A register an operand selection accepts is allocatable. -/
private theorem operandOk_reg {spec : TargetSpec} {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : spec.target.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ regConv.allocatable := by
  intro r e
  rcases op with (_ | _) | _ <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e
  exact ok

/-- The scratch registers are `t4`, `t5`, and `t6`. -/
private theorem mem_scratch (spec : TargetSpec) {r : Reg} (h : r ∈ [Reg.t4, .t5, .t6]) :
    r ∈ spec.target.kit.conv.scratch := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact show _ ∈ regConv.scratch by decide

/-- Properties of the spot assigned to a valid Lin destination location. This is proof-only
evidence. -/
private structure LocSpotInfo (spec : TargetSpec) (ctx : SelCtx) (loc : Loc Reg) : Prop where
  /-- the destination spot fits inside the frame for `moveTo` -/
  dstOk : spec.target.DstOk ctx.frame.stackBytes (ctx.spot loc)
  /-- the pattern's result register is writable -/
  resultWritable : WritableReg (resultReg (ctx.spot loc))
  /-- if the spot is a register, it is not a scratch register -/
  notScratch : ∀ r, ctx.spot loc = .reg r → r ∉ regConv.scratch

/-- A location selection accepts is a spot a move may write, whose result register is writable and
not scratch. -/
private theorem locOk_spot {spec : TargetSpec} {ctx : SelCtx} {loc : Loc Reg}
    (ok : spec.target.LocOk ctx.frame loc) : LocSpotInfo spec ctx loc := by
  cases loc with
  | reg r =>
    have h := allocatable_ne ok
    exact
      { dstOk := .inl ok
        resultWritable := ⟨h.notZero, h.notSp⟩
        notScratch := fun _ e => by
          cases e
          exact h.notScratch }
  | stack n =>
    have hwb := spec.wordBytes_le_8
    have hspill := ctx.frame.spill_below_data n ok
    have hdata := SelTarget.dataOffset_le ctx.frame
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Backend.Frame.stackBytes, Backend.Frame.rbpOffset]
    exact
      { dstOk := by
          simp only [SelTarget.DstOk, TargetSpec.target_wordBytes, Backend.SelCtx.spot]
          omega
        resultWritable :=
          ⟨by simp [Backend.SelCtx.spot, resultReg, scratch0], by
            simp [Backend.SelCtx.spot, resultReg, scratch0]⟩
        notScratch := fun _ e => by cases e }

/-- The register `toRegWith` brings an operand into is no scratch register other than `scratch`. -/
private theorem toReg_not_mem (spec : TargetSpec) {scratch : Reg} {src : Src}
    (regOk : ∀ r, src = .loc (.reg r) → r ∈ regConv.allocatable) {regs : List Reg}
    (others : ∀ r ∈ regs, r ∈ [Reg.t4, .t5, .t6] ∧ r ≠ scratch) :
    (toRegWith spec.xlen spec.nDigits spec.wordWidth scratch src).reg ∉ regs := fun mem => by
  have other := others _ mem
  rcases src with (r | _) | _
  · exact (allocatable_ne (regOk r rfl)).notScratch (mem_scratch spec other.1)
  · exact other.2 rfl
  · simp only [toRegWith] at other
    split at other
    · exact absurd (show Reg.zero ∈ [Reg.t4, .t5, .t6] from other.1) (by decide)
    · exact other.2 rfl

/-- Inputs for loading two source operands into distinct scratch registers. This is data. -/
private structure TwoRegReq (spec : TargetSpec) where
  /-- scratch register used for the first operand -/
  first : Reg
  /-- scratch register used for the second operand -/
  second : Reg
  /-- first source operand -/
  lhs : Src
  /-- second source operand -/
  rhs : Src
  /-- word held by `lhs` -/
  lhsVal : BitVec spec.xlen
  /-- word held by `rhs` -/
  rhsVal : BitVec spec.xlen

/-- Preconditions for `toReg_two` at `state`. This is proof-only evidence. -/
private structure TwoRegReq.Ready {spec : TargetSpec} (req : TwoRegReq spec)
    (state : MachState spec.xlen) : Prop where
  /-- `first` and `second` are opposite operand scratch registers `t5` and `t6` -/
  scratch : req.first = .t5 ∧ req.second = .t6 ∨ req.first = .t6 ∧ req.second = .t5
  /-- any register named by `lhs` is allocatable -/
  lhsReg : ∀ r, req.lhs = .loc (.reg r) → r ∈ regConv.allocatable
  /-- any register named by `rhs` is allocatable -/
  rhsReg : ∀ r, req.rhs = .loc (.reg r) → r ∈ regConv.allocatable
  /-- `lhs` holds `req.lhsVal` at entry -/
  lhsHeld : spec.target.srcValue state req.lhs = some req.lhsVal
  /-- `rhs` holds `req.rhsVal` at entry -/
  rhsHeld : spec.target.srcValue state req.rhs = some req.rhsVal

/-- Outcome of `toReg_two` witnesses that both operands are in their chosen registers and only
scratch registers were written. This is proof-only evidence. -/
private structure TwoRegOut {spec : TargetSpec} (req : TwoRegReq spec)
    (state next : MachState spec.xlen) : Prop where
  /-- the two `toRegWith` sequences run straight and write only scratch registers -/
  ran :
    Runs spec
      ((toRegWith spec.xlen spec.nDigits spec.wordWidth req.first req.lhs).code ++
        (toRegWith spec.xlen spec.nDigits spec.wordWidth req.second req.rhs).code)
      [.t4, .t5, .t6] [] state next
  /-- the first operand's register holds `req.lhsVal` -/
  lhsHeld :
    next.get (toRegWith spec.xlen spec.nDigits spec.wordWidth req.first req.lhs).reg =
      some req.lhsVal
  /-- the second operand's register holds `req.rhsVal` -/
  rhsHeld :
    next.get (toRegWith spec.xlen spec.nDigits spec.wordWidth req.second req.rhs).reg =
      some req.rhsVal

/-- Bringing two operands into `t5` and `t6` leaves both values in their respective registers
without either clobbering the other. -/
private theorem toReg_two {spec : TargetSpec} {state : MachState spec.xlen} (req : TwoRegReq spec)
    (ready : req.Ready state) : ∃ next, TwoRegOut req state next := by
  have hscratch := ready.scratch
  have hlhsReg := ready.lhsReg
  have hrhsReg := ready.rhsReg
  have hlhsHeld := ready.lhsHeld
  have hrhsHeld := ready.rhsHeld
  rcases hscratch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  all_goals
    obtain ⟨one, runA, holdsA⟩ :=
      toReg_runs (spec := spec) (scratch := req.first) ⟨by simp [h1]⟩ (sv := ⟨req.lhs, req.lhsVal⟩)
        hlhsHeld
    have keptB : spec.target.srcValue one req.rhs = some req.rhsVal := by
      cases hrhs : req.rhs with
      | loc sp =>
        cases sp with
        | reg
          r =>
          have hnot : r ∉ [Reg.t4, req.first] := by
            have hmem :=
              toReg_not_mem spec (scratch := req.second) (src := .loc (.reg r))
                (fun _ he => hrhsReg _ (hrhs.trans he)) (regs := [.t4, req.first])
                (by
                  intro x hx
                  simp [h1] at hx
                  rcases hx with rfl | rfl <;> simp [h2])
            simpa [toRegWith] using hmem
          rw [hrhs] at hrhsHeld
          exact (runA.writes.regs r hnot).trans hrhsHeld
        | slot o =>
          rw [hrhs] at hrhsHeld
          rw [← hrhsHeld]
          show spec.target.spotValue one (.slot o) = spec.target.spotValue state (.slot o)
          rw [spotValue_slot, spotValue_slot,
            show one.get .sp = state.get .sp from runA.straight.sp,
            show one.mem = state.mem from runA.writes.mem_eq]
      | imm v =>
        rw [hrhs] at hrhsHeld
        exact hrhsHeld
    obtain ⟨two, runB, holdsB⟩ :=
      toReg_runs (spec := spec) (scratch := req.second) ⟨by simp [h2]⟩ (sv := ⟨req.rhs, req.rhsVal⟩)
        keptB
    have keptA :=
      toReg_not_mem spec (scratch := req.first) hlhsReg (regs := [.t4, req.second])
        (by
          intro x hx
          simp [h2] at hx
          rcases hx with rfl | rfl <;> simp [h1])
    exact
      ⟨two,
        { ran :=
            (runA.append runB).mono
              (by
                intro r hr
                simp [h1, h2] at hr ⊢
                rcases hr with rfl | rfl | rfl | rfl <;> simp)
              (by simp)
          lhsHeld := (runB.writes.regs _ keptA).trans holdsA
          rhsHeld := holdsB }⟩

/-! ## What a pattern changes -/

/-- Inputs for finishing a pattern that computed `value` into `resultReg site.dst`. This is
data. -/
private structure FinishTask (spec : TargetSpec) (site : spec.target.PatSite) where
  /-- Lin destination location matching `site.dst` -/
  loc : Loc Reg
  /-- straight-line computation prefix before `finishWith` -/
  code : List (Instr spec.W)
  /-- machine state after running `code` -/
  computed : MachState spec.xlen
  /-- computed word held in `resultReg site.dst` -/
  value : BitVec spec.xlen

/-- Preconditions for `finish_runs` at `site`. This is proof-only evidence. -/
private structure FinishTask.Ready {spec : TargetSpec} {site : spec.target.PatSite}
    (task : FinishTask spec site) : Prop where
  /-- `site.dst` is the spot for `task.loc` -/
  dstEq : site.dst = site.ctx.spot task.loc
  /-- `site.state` lies in the frame body -/
  body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `task.loc` is accepted by the frame -/
  locOk : spec.target.LocOk site.ctx.frame task.loc
  /-- `task.code` runs from `site.state` to `task.computed`, writing only scratch and `resultReg`
  -/
  compute : Runs spec task.code [.t4, .t5, .t6, resultReg site.dst] [] site.state task.computed
  /-- `resultReg site.dst` holds `task.value` in `task.computed` -/
  holds : task.computed.get (resultReg site.dst) = some task.value

/-- Unpacked outcome of `moveTo_runs` for `finish_runs`, parameterized by the written registers
`regs`. This is proof-only evidence. -/
private structure MoveFinishOut (spec : TargetSpec) (site : spec.target.PatSite)
    (computed next : MachState spec.xlen) (value : BitVec spec.xlen) (regs : List Reg) : Prop where
  /-- the finishing move runs straight from `computed` to `next` -/
  run :
    spec.target.Straight (finishWith spec.xlen spec.nDigits spec.wordWidth site.dst) computed next
  /-- `site.dst` holds `value` in `next` -/
  held : spec.target.spotValue next site.dst = some value
  /-- the finishing move writes only `regs` and `site.dst`'s frame word -/
  writes : spec.target.Writes regs (spec.target.spotWords site.base site.dst) computed next
  /-- every written register is allowed by `MoveToRuns` -/
  which :
    ∀ r ∈ regs,
      r ∈ spec.target.spotRegs site.dst ∨
        (r = spec.target.kit.moveScratch ∧ ∃ offset, site.dst = .slot offset) ∨
        (r ∈ spec.target.kit.conv.scratch ∧
          r ≠ spec.target.kit.temp ∧ r ≠ spec.target.kit.moveScratch)

/-- Every register written by `moveTo_runs` from `resultReg dst` to `dst` lies in
`[.t4, .t5, .t6, resultReg dst]`. -/
private theorem finish_regs_sub {spec : TargetSpec} {dst : Spot} {r : Reg}
    (which :
      r ∈ spec.target.spotRegs dst ∨
        (r = spec.target.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
        (r ∈ spec.target.kit.conv.scratch ∧
          r ≠ spec.target.kit.temp ∧ r ≠ spec.target.kit.moveScratch)) :
    r ∈ ([Reg.t4, .t5, .t6, resultReg dst] : List Reg) := by
  rcases which with h | ⟨rfl, -⟩ | ⟨h, -⟩
  · cases dst with
    | reg d =>
      have h' : r ∈ [d] := h
      simp_all [resultReg]
    | slot _ => cases h
  · simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch1]
  · change r ∈ [Reg.t5, .t6, .t4] at h
    rcases (by simpa [List.mem_cons] using h : r = .t5 ∨ r = .t6 ∨ r = .t4) with rfl | rfl | rfl <;>
      simp

/-- Every register in `[.t4, .t5, .t6, resultReg site.dst]` is permitted by `RegOk`. -/
private theorem finish_regOk {spec : TargetSpec} (site : spec.target.PatSite)
    (next : MachState spec.xlen) {r : Reg}
    (hr : r ∈ ([Reg.t4, .t5, .t6, resultReg site.dst] : List Reg)) :
    spec.target.RegOk site.ctx site.pc site.dst site.state next r := by
  rcases
    (by simpa [List.mem_cons] using hr : r = .t4 ∨ r = .t5 ∨ r = .t6 ∨ r = resultReg site.dst) with
    rfl | rfl | rfl | rfl
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · exact .inr (.inl (mem_scratch spec (by simp)))
  · cases site.dst with
    | reg d => exact .inl (List.mem_singleton_self _)
    | slot _ => exact .inr (.inl (mem_scratch spec (by simp [resultReg, scratch0])))

/-- `finish_runs` executes `moveTo_runs` for the finishing move of `task` and packs the result into
`MoveFinishOut`. -/
private theorem moveTo_finish {spec : TargetSpec} {site : spec.target.PatSite}
    (task : FinishTask spec site) (ready : task.Ready) :
    ∃ next regs, MoveFinishOut spec site task.computed next task.value regs := by
  have spotInfo := locOk_spot ready.locOk
  have dstOk : spec.target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact spotInfo.dstOk
  have notScratch : ∀ r, site.dst = .reg r → r ∉ regConv.scratch := by
    rw [ready.dstEq]
    exact spotInfo.notScratch
  obtain ⟨next, run, rest⟩ :=
    moveTo_runs spec site.base _ task.computed site.dst (.loc (.reg (resultReg site.dst)))
      task.value (ready.body.of_writes ⟨_, _, ready.compute.writes, ready.compute.straight.sp⟩)
      dstOk
      (fun r e hs => by
        cases e
        cases hdst : site.dst with
        | reg d =>
          rw [hdst] at hs
          exact absurd hs (notScratch d hdst)
        | slot _ => exact .inl rfl)
      ready.holds
  obtain ⟨regs, writes, which⟩ := rest.2
  exact ⟨next, regs, ⟨run, rest.1, writes, which⟩⟩

/-- Appending `finishWith` to a computation that leaves `task.value` in `resultReg site.dst`
produces a `StraightBin` run putting `task.value` in `site.dst`. -/
private theorem finish_runs {spec : TargetSpec} {site : spec.target.PatSite}
    (task : FinishTask spec site) (ready : task.Ready) :
    ∃ next,
      StraightBin site (task.code ++ finishWith spec.xlen spec.nDigits spec.wordWidth site.dst)
        task.value next := by
  have notSp : resultReg site.dst ≠ .sp := by
    rw [ready.dstEq]
    exact (locOk_spot ready.locOk).resultWritable.notSp
  obtain ⟨next, regs, mv⟩ := moveTo_finish task ready
  have fullRun :=
    (ready.compute.append
          ⟨mv.run,
            mv.writes.mono (fun _ hr => finish_regs_sub (mv.which _ hr)) (fun _ h => h)⟩).mono
      (by simp) (by simp) (regs' := [.t4, .t5, .t6, resultReg site.dst]) (words' :=
      spec.target.spotWords site.base site.dst)
  exact
    ⟨next,
      { spStart := ready.body.sp
        run := fullRun.straight
        valueHeld := mv.held
        patDone :=
          ⟨[.t4, .t5, .t6, resultReg site.dst], spec.target.spotWords site.base site.dst,
            fullRun.writes,
            show Reg.sp ∉ [Reg.t4, .t5, .t6, resultReg site.dst] by simp [Ne.symm notSp],
            fun _ hr => finish_regOk site next hr, fun _ hw => .inl hw⟩ }⟩

/-! ## Binary operations -/

/-- Register-level inputs for a binary-operation code sequence. This is data. -/
public structure BinRegReq (spec : TargetSpec) where
  /-- entry machine state -/
  state : MachState spec.xlen
  /-- destination register -/
  dst : Reg
  /-- left operand register -/
  lhs : Reg
  /-- right operand register -/
  rhs : Reg
  /-- word held in `lhs` -/
  lhsVal : BitVec spec.xlen
  /-- word held in `rhs` -/
  rhsVal : BitVec spec.xlen

/-- Preconditions for executing a register-level binary operation on `req`. This is proof-only
evidence. -/
public structure BinRegReq.Ready {spec : TargetSpec} (req : BinRegReq spec) : Prop where
  /-- `lhs` holds `req.lhsVal` -/
  lhsHeld : req.state.get req.lhs = some req.lhsVal
  /-- `rhs` holds `req.rhsVal` -/
  rhsHeld : req.state.get req.rhs = some req.rhsVal
  /-- `dst` is writable -/
  dstWritable : WritableReg req.dst
  /-- `rhs` is not `t5` -/
  rhsNotT5 : req.rhs ≠ .t5
  /-- `lhs` is not `t4` -/
  lhsNotT4 : req.lhs ≠ .t4
  /-- `rhs` is not `t4` -/
  rhsNotT4 : req.rhs ≠ .t4

/-- Soundness contract for the target-specific `rol32Code` sequence of `spec`. -/
@[expose]
public def Rol32Runs (spec : TargetSpec) : Prop :=
  ∀ (req : BinRegReq spec),
    req.Ready →
      ∃ next,
        Runs spec (spec.rol32Code req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst] [] req.state
            next ∧
          next.get req.dst = some (BinOp.eval .rol32 req.lhsVal req.rhsVal)

/-- The 3-instruction masked division/remainder sequence computes `op.eval req.lhsVal req.rhsVal`.
-/
private theorem divRem_runs {spec : TargetSpec} {op : BinOp} {drOp : RegOp}
    (hdr : divRemOpOf op = some drOp) {req : BinRegReq spec} (ready : req.Ready) :
    ∃ next,
      Runs spec
          [.reg drOp scratch0 req.lhs req.rhs, .reg .sltu scratch1 .zero req.rhs,
            .reg .mul req.dst scratch0 scratch1]
          [.t4, .t5, .t6, req.dst] [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  have toNat_zero : ∀ z : BitVec spec.xlen, z.toNat = 0 ↔ z = 0 := fun _ => by
    simp [BitVec.toNat_eq]
  have r1 :=
    Runs.reg (spec := spec) (state := req.state) (step :=
      ⟨drOp, .t5, req.lhs, req.rhs, req.lhsVal, req.rhsVal⟩)
      ⟨ready.lhsHeld, ready.rhsHeld, show Reg.t5 ≠ .sp by decide⟩
  dsimp only at r1
  have r2 :=
    r1.append
      (Runs.reg (spec := spec) (step := ⟨.sltu, .t6, .zero, req.rhs, 0, req.rhsVal⟩)
        ⟨MachState.get_zero _, by simp [ready.rhsNotT5, ready.rhsHeld],
          show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r2
  have r3 :=
    r2.append
      (Runs.reg (spec := spec) (step :=
        ⟨.mul, req.dst, .t5, .t6, RegOp.eval spec.xlen drOp req.lhsVal req.rhsVal,
          RegOp.eval spec.xlen .sltu 0 req.rhsVal⟩)
        ⟨by simp, by simp, ready.dstWritable.notSp⟩)
  dsimp only at r3
  refine ⟨_, r3.mono (by simp) (by simp), ?_⟩
  cases op <;> simp only [divRemOpOf, Option.some.injEq, reduceCtorEq] at hdr <;> subst hdr
  all_goals
    by_cases zero : req.rhsVal = 0#spec.xlen <;>
      simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval, zero, Nat.pos_iff_ne_zero,
        toNat_zero]

/-- Masking by `31` gives `y.toNat % 32` and subtracting from `32` gives `32 - y.toNat % 32`. -/
private theorem rol32_shift_counts {xlen : Nat} (hx : 6 ≤ xlen) (y : BitVec xlen) :
    (y &&& BitVec.ofNat xlen 31).toNat = y.toNat % 32 ∧
      (BitVec.ofNat xlen 32 - (y &&& BitVec.ofNat xlen 31)).toNat = 32 - y.toNat % 32 := by
  have h32 : 32 < 2 ^ xlen :=
    Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (Nat.pow_le_pow_right (by decide) hx)
  have hk : (y &&& BitVec.ofNat xlen 31).toNat = y.toNat % 32 := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hkl : (y &&& BitVec.ofNat xlen 31).toNat < 32 := by
    rw [hk]
    exact Nat.mod_lt _ (by decide)
  refine ⟨hk, ?_⟩
  rw [BitVec.toNat_sub_of_le
      (by
        rw [BitVec.le_def, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32]
        omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, hk]

/-- Bit-level correctness of 32-bit left rotation by shifts on 32-bit words. -/
private theorem rol32_val_32 {xlen : Nat} (hx : xlen = 32) (x y : BitVec xlen) :
    let k := y &&& BitVec.ofNat xlen 31
    let nk := BitVec.ofNat xlen 32 - k
    ((x <<< (k.toNat % xlen)) ||| (x >>> (nk.toNat % xlen))) = BinOp.eval .rol32 x y := by
  subst hx
  intro k nk
  obtain ⟨hk, hnk⟩ := rol32_shift_counts (by decide) y
  have hk32 : k.toNat % 32 = y.toNat % 32 := by
    rw [hk]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_ofNat, hk32, Flat.BinOp.eval, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi]
  dsimp only [BitVec.getLsbD]
  by_cases hy0 : y.toNat % 32 = 0
  · have hnk0 : nk.toNat % 32 = 0 := by rw [hnk, hy0]
    simp [hy0, hnk0, hi, show ¬(32 + i < 32) by omega]
  · have hnk32 : nk.toNat % 32 = 32 - y.toNat % 32 := by
      rw [hnk]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnk32]
    by_cases hik : y.toNat % 32 ≤ i
    · have hbig : x.toNat.testBit (32 - y.toNat % 32 + i) = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hik, hbig, show ¬(i < y.toNat % 32) by omega, show i - y.toNat % 32 < 32 by omega]
    · simp [hik, show i < y.toNat % 32 by omega, show i + (32 - y.toNat % 32) < 32 by omega,
        Nat.add_comm (32 - y.toNat % 32) i]

/-- 32-bit `rol32` on RV32 rotates `lhs` left by `rhs % 32`. -/
public theorem rol32_runs_32 (spec : TargetSpec) (hxlen : spec.xlen = 32)
    (hrol :
      spec.rol32Code = fun target lhs rhs =>
        [.imm .addi .t4 lhs 0, .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5,
          .imm .addi .t6 .zero 32, .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5,
          .reg .srl .t6 .t4 .t6, .reg .or target .t5 .t6]) :
    Rol32Runs spec := by
  intro req ready
  let k : BitVec spec.xlen := req.rhsVal &&& BitVec.ofNat spec.xlen 31
  let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
  have r1 :=
    Runs.imm (spec := spec) (state := req.state) (step := ⟨.addi, .t4, req.lhs, 0, req.lhsVal⟩)
      ⟨ready.lhsHeld, show Reg.t4 ≠ .sp by decide⟩
  dsimp only at r1
  have r2 :=
    r1.append
      (Runs.imm (spec := spec) (step := ⟨.addi, .t5, .zero, 31, 0⟩)
        ⟨MachState.get_zero _, show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r2
  have r3 :=
    r2.append
      (Runs.reg (spec := spec) (step :=
        ⟨.and, .t5, req.rhs, .t5, req.rhsVal, ImmOp.eval spec.xlen .addi 0 31⟩)
        ⟨by simp [ready.rhsNotT4, ready.rhsNotT5, ready.rhsHeld], by simp,
          show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r3
  have r4 :=
    r3.append
      (Runs.imm (spec := spec) (step := ⟨.addi, .t6, .zero, 32, 0⟩)
        ⟨MachState.get_zero _, show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r4
  have r5 :=
    r4.append
      (Runs.reg (spec := spec) (step := ⟨.sub, .t6, .t6, .t5, ImmOp.eval spec.xlen .addi 0 32, k⟩)
        ⟨by simp, by simp [k, RegOp.eval, ImmOp.eval], show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r5
  have r6 :=
    r5.append
      (Runs.reg (spec := spec) (step := ⟨.sll, .t5, .t4, .t5, req.lhsVal, k⟩)
        ⟨by simp [ImmOp.eval], by simp [k, RegOp.eval, ImmOp.eval], show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r6
  have r7 :=
    r6.append
      (Runs.reg (spec := spec) (step := ⟨.srl, .t6, .t4, .t6, req.lhsVal, nk⟩)
        ⟨by simp [ImmOp.eval], by simp [nk, k, RegOp.eval, ImmOp.eval],
          show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r7
  have r8 :=
    r7.append
      (Runs.reg (spec := spec) (step :=
        ⟨.or, req.dst, .t5, .t6, req.lhsVal <<< (k.toNat % spec.xlen),
          req.lhsVal >>> (nk.toNat % spec.xlen)⟩)
        ⟨by simp [RegOp.eval], by simp [RegOp.eval], ready.dstWritable.notSp⟩)
  dsimp only at r8
  rw [hrol]
  refine ⟨_, r8.mono (by simp) (by simp), ?_⟩
  have hv := rol32_val_32 hxlen req.lhsVal req.rhsVal
  simpa [ready.dstWritable.notZero, RegOp.eval, k, nk] using hv

/-- Bit-level correctness of masked 32-bit left rotation on 64-bit words. -/
private theorem rol32_val_64 {xlen : Nat} (hx : xlen = 64) (x y : BitVec xlen) :
    let m32 := BitVec.ofNat xlen (2 ^ 32 - 1)
    let x32 := x &&& m32
    let k := y &&& BitVec.ofNat xlen 31
    let nk := BitVec.ofNat xlen 32 - k
    (((x32 <<< (k.toNat % xlen)) ||| (x32 >>> (nk.toNat % xlen))) &&& m32) =
      BinOp.eval .rol32 x y := by
  subst hx
  intro m32 x32 k nk
  obtain ⟨hk, hnk⟩ := rol32_shift_counts (by decide) y
  have hx32 : ∀ i, i < 64 → x32.toNat.testBit i = (decide (i < 32) && x.toNat.testBit i) := by
    intro i hi
    simpa only [BitVec.getLsbD] using
      show x32.getLsbD i = (decide (i < 32) && x.getLsbD i)
        by
        simp only [x32, m32, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi,
          show (2 ^ 32 - 1 : Nat).testBit i = decide (i < 32) by
              rw [show (2 ^ 32 - 1 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]]
        cases hi32 : decide (i < 32) <;> simp
  have hk64 : k.toNat % 64 = y.toNat % 32 := by
    rw [hk]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk64, m32, Flat.BinOp.eval,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
    show (2 ^ 32 - 1 : Nat).testBit i = decide (i < 32) by
        rw [show (2 ^ 32 - 1 : Nat) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one]]
  by_cases hi32 : i < 32
  · simp only [hi32, decide_true, Bool.true_and, Bool.and_true]
    by_cases hy0 : y.toNat % 32 = 0
    · have hnk0 : nk.toNat % 64 = 32 := by rw [hnk, hy0]
      simp [hy0, hnk0, hx32 i hi, hi32, hx32 (32 + i) (by omega), show ¬(32 + i < 32) by omega,
        BitVec.getLsbD]
    · have hnk64 : nk.toNat % 64 = 32 - y.toNat % 32 := by
        rw [hnk]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hnk64]
      by_cases hik : y.toNat % 32 ≤ i
      · simp [hik, hx32 (i - y.toNat % 32) (by omega), show i - y.toNat % 32 < 32 by omega,
          show ¬(32 - y.toNat % 32 + i < 32) by omega, show ¬(i < y.toNat % 32) by omega,
          hx32 (32 - y.toNat % 32 + i) (by omega), BitVec.getLsbD]
      · simp [hik, show i < y.toNat % 32 by omega, show 32 - y.toNat % 32 + i < 32 by omega,
          hx32 (32 - y.toNat % 32 + i) (by omega), BitVec.getLsbD]
  · simp [hi32, show ¬(32 - y.toNat % 32 + i < 32) by omega]

/-- Loading the 32-bit mask `2^32 - 1` into `t4` on RV64 writes only `t4`. -/
private theorem load_mask32_runs (spec : TargetSpec) (hxlen : spec.xlen = 64)
    (state : MachState spec.xlen) :
    ∃ next,
      Runs spec [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1)] [.t4] [] state
          next ∧
        next.get .t4 = some (BitVec.ofNat spec.xlen (2 ^ 32 - 1)) := by
  have h1 : (BitVec.ofNat spec.xlen 1) <<< 32 = BitVec.ofNat spec.xlen (2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    simp [hxlen]
  have hsub :
    ImmOp.eval spec.xlen .addi (BitVec.ofNat spec.xlen (2 ^ 32)) (-1) =
      BitVec.ofNat spec.xlen (2 ^ 32 - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [ImmOp.eval, hxlen]
  have s1 :=
    Runs.imm (spec := spec) (state := state) (step := ⟨.addi, .t4, .zero, 1, 0⟩)
      ⟨MachState.get_zero _, show Reg.t4 ≠ .sp by decide⟩
  dsimp only at s1
  have s2 :=
    s1.append
      (Runs.setReg (spec := spec) (step := ⟨.slli .t4 .t4 32, .t4, BitVec.ofNat spec.xlen (2 ^ 32)⟩)
        rfl (by simp [execBasic, MachState.setReg, MachState.get, ImmOp.eval, h1])
        (show Reg.t4 ≠ .sp by decide))
  dsimp only at s2
  have s3 :=
    s2.append
      (Runs.imm (spec := spec) (step := ⟨.addi, .t4, .t4, -1, BitVec.ofNat spec.xlen (2 ^ 32)⟩)
        ⟨by simp, show Reg.t4 ≠ .sp by decide⟩)
  dsimp only at s3
  exact ⟨_, s3.mono (by simp) (by simp), by simp [hsub]⟩

/-- Preconditions for `rol32_shift_core_runs` at `state`. This is proof-only evidence. -/
private structure Rol32ShiftReady {spec : TargetSpec} (state : MachState spec.xlen) (rhs : Reg)
    (xVal rhsVal : BitVec spec.xlen) : Prop where
  /-- `t4` holds the masked input word `xVal` -/
  t4Held : state.get .t4 = some xVal
  /-- `rhs` holds the shift-count word `rhsVal` -/
  rhsHeld : state.get rhs = some rhsVal
  /-- `rhs` is not `t5` -/
  rhsNotT5 : rhs ≠ .t5

/-- The seven shift-and-combine instructions of `rol32Code` start from `xVal` in `t4` and `rhsVal`
in `rhs` and leave `(xVal <<< k) ||| (xVal >>> (32 - k))` in `t5`. -/
private theorem rol32_shift_core_runs {spec : TargetSpec} {state : MachState spec.xlen} {rhs : Reg}
    {xVal rhsVal : BitVec spec.xlen} (ready : Rol32ShiftReady state rhs xVal rhsVal) :
    let k : BitVec spec.xlen := rhsVal &&& BitVec.ofNat spec.xlen 31
    let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
    ∃ next,
      Runs spec
          [.imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
            .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6,
            .reg .or .t5 .t5 .t6]
          [.t5, .t6] [] state next ∧
        next.get .t5 =
          some ((xVal <<< (k.toNat % spec.xlen)) ||| (xVal >>> (nk.toNat % spec.xlen))) := by
  let k : BitVec spec.xlen := rhsVal &&& BitVec.ofNat spec.xlen 31
  let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
  have r1 :=
    Runs.imm (spec := spec) (state := state) (step := ⟨.addi, .t5, .zero, 31, 0⟩)
      ⟨MachState.get_zero _, show Reg.t5 ≠ .sp by decide⟩
  dsimp only at r1
  have r2 :=
    r1.append
      (Runs.reg (spec := spec) (step :=
        ⟨.and, .t5, rhs, .t5, rhsVal, ImmOp.eval spec.xlen .addi 0 31⟩)
        ⟨by simp [ready.rhsNotT5, ready.rhsHeld], by simp, show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r2
  have r3 :=
    r2.append
      (Runs.imm (spec := spec) (step := ⟨.addi, .t6, .zero, 32, 0⟩)
        ⟨MachState.get_zero _, show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r3
  have r4 :=
    r3.append
      (Runs.reg (spec := spec) (step := ⟨.sub, .t6, .t6, .t5, ImmOp.eval spec.xlen .addi 0 32, k⟩)
        ⟨by simp, by simp [k, RegOp.eval, ImmOp.eval], show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r4
  have r5 :=
    r4.append
      (Runs.reg (spec := spec) (step := ⟨.sll, .t5, .t4, .t5, xVal, k⟩)
        ⟨by simp [ready.t4Held], by simp [k, RegOp.eval, ImmOp.eval], show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r5
  have r6 :=
    r5.append
      (Runs.reg (spec := spec) (step := ⟨.srl, .t6, .t4, .t6, xVal, nk⟩)
        ⟨by simp [ready.t4Held], by simp [nk, k, RegOp.eval, ImmOp.eval],
          show Reg.t6 ≠ .sp by decide⟩)
  dsimp only at r6
  have r7 :=
    r6.append
      (Runs.reg (spec := spec) (step :=
        ⟨.or, .t5, .t5, .t6, xVal <<< (k.toNat % spec.xlen), xVal >>> (nk.toNat % spec.xlen)⟩)
        ⟨by simp [RegOp.eval], by simp [RegOp.eval], show Reg.t5 ≠ .sp by decide⟩)
  dsimp only at r7
  refine ⟨_, r7.mono (by simp) (by simp), ?_⟩
  simp only [MachState.get_setReg, RegOp.eval]
  rfl

/-- 32-bit `rol32` on RV64 masks `lhs` and the rotated result to 32 bits. -/
public theorem rol32_runs_64 (spec : TargetSpec) (hxlen : spec.xlen = 64)
    (hrol :
      spec.rol32Code = fun target lhs rhs =>
        [.imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1), .reg .and .t4 lhs .t4,
          .imm .addi .t5 .zero 31, .reg .and .t5 rhs .t5, .imm .addi .t6 .zero 32,
          .reg .sub .t6 .t6 .t5, .reg .sll .t5 .t4 .t5, .reg .srl .t6 .t4 .t6, .reg .or .t5 .t5 .t6,
          .imm .addi .t4 .zero 1, .slli .t4 .t4 32, .imm .addi .t4 .t4 (-1),
          .reg .and target .t5 .t4]) :
    Rol32Runs spec := by
  intro req ready
  let m32 : BitVec spec.xlen := BitVec.ofNat spec.xlen (2 ^ 32 - 1)
  let x32 : BitVec spec.xlen := req.lhsVal &&& m32
  let k : BitVec spec.xlen := req.rhsVal &&& BitVec.ofNat spec.xlen 31
  let nk : BitVec spec.xlen := BitVec.ofNat spec.xlen 32 - k
  obtain ⟨s1, r1, h1m⟩ := load_mask32_runs spec hxlen req.state
  have h1lhs : s1.get req.lhs = some req.lhsVal :=
    (r1.writes.regs req.lhs (by simp [ready.lhsNotT4])).trans ready.lhsHeld
  have h1rhs : s1.get req.rhs = some req.rhsVal :=
    (r1.writes.regs req.rhs (by simp [ready.rhsNotT4])).trans ready.rhsHeld
  have r2 :=
    r1.append
      (Runs.reg (spec := spec) (step := ⟨.and, .t4, req.lhs, .t4, req.lhsVal, m32⟩)
        ⟨h1lhs, h1m, show Reg.t4 ≠ .sp by decide⟩)
  dsimp only at r2
  obtain ⟨sCore, rCore, hCoreT5⟩ :=
    rol32_shift_core_runs (spec := spec) (state := s1.setReg .t4 x32) (rhs := req.rhs) (xVal := x32)
      (rhsVal := req.rhsVal) ⟨by simp, by simp [ready.rhsNotT4, h1rhs], ready.rhsNotT5⟩
  have rMid := r2.append rCore
  obtain ⟨s10, r10Step, h10m⟩ := load_mask32_runs spec hxlen sCore
  have r10 := rMid.append r10Step
  have h10t5 :
    s10.get .t5 = some ((x32 <<< (k.toNat % spec.xlen)) ||| (x32 >>> (nk.toNat % spec.xlen))) :=
    (r10Step.writes.regs .t5 (show Reg.t5 ∉ [Reg.t4] by decide)).trans hCoreT5
  have r11 :=
    r10.append
      (Runs.reg (spec := spec) (step :=
        ⟨.and, req.dst, .t5, .t4,
          (x32 <<< (k.toNat % spec.xlen)) ||| (x32 >>> (nk.toNat % spec.xlen)), m32⟩)
        ⟨h10t5, h10m, ready.dstWritable.notSp⟩)
  dsimp only at r11
  rw [hrol]
  refine ⟨_, r11.mono (by simp) (by simp), ?_⟩
  have hv := rol32_val_64 hxlen req.lhsVal req.rhsVal
  simpa [ready.dstWritable.notZero, RegOp.eval, m32, x32, k, nk] using hv

/-- `CmpBinOp` witnesses that `op` is one of the two-instruction comparison operations `eq`, `ne`,
`ule`, or `sle`. This is proof-only evidence. -/
private structure CmpBinOp (op : BinOp) : Prop where
  /-- `op` does not map to a single register-register instruction -/
  noReg : regOpOf op = none
  /-- `op` does not map to a masked division/remainder sequence -/
  noDivRem : divRemOpOf op = none
  /-- `op` is not `rol32` -/
  neRol32 : op ≠ .rol32

/-- The comparison binary operations `eq`, `ne`, `ule`, and `sle` evaluate via two instructions into
`req.dst`, writing only `t4`, `t5`, `t6`, and `req.dst`. -/
private theorem cmpBinOp_runs {spec : TargetSpec} {op : BinOp} (hcmp : CmpBinOp op)
    {req : BinRegReq spec} (ready : req.Ready) :
    ∃ next,
      Runs spec (binOpCodeWith spec.rol32Code op req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst]
          [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  have hnReg := hcmp.noReg
  have hnDr := hcmp.noDivRem
  have toNat_zero : ∀ z : BitVec spec.xlen, z.toNat = 0 ↔ z = 0 := fun _ => by
    simp [BitVec.toNat_eq]
  have xorRun :=
    Runs.reg (spec := spec) (state := req.state) (step :=
      ⟨.xor, .t5, req.lhs, req.rhs, req.lhsVal, req.rhsVal⟩)
      ⟨ready.lhsHeld, ready.rhsHeld, show Reg.t5 ≠ .sp by decide⟩
  dsimp only at xorRun
  unfold binOpCodeWith
  rw [hnReg, hnDr]
  cases op <;> simp only [regOpOf, divRemOpOf, reduceCtorEq] at hnReg hnDr <;> dsimp only
  case rol32 => exact absurd rfl hcmp.neRol32
  case
    eq =>
    have sltRun :=
      xorRun.append
        (Runs.imm (spec := spec) (step :=
          ⟨.sltiu, req.dst, .t5, 1, RegOp.eval spec.xlen .xor req.lhsVal req.rhsVal⟩)
          ⟨by simp, ready.dstWritable.notSp⟩)
    dsimp only at sltRun
    refine ⟨_, sltRun.mono (by simp) (by simp), ?_⟩
    have h1mod : 1 % 2 ^ spec.xlen = 1 :=
      Nat.mod_eq_of_lt (by rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> decide)
    by_cases same : req.lhsVal = req.rhsVal <;>
      simp [ready.dstWritable.notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, same, h1mod,
        toNat_zero, -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
  case
    ne =>
    have sltRun :=
      xorRun.append
        (Runs.reg (spec := spec) (step :=
          ⟨.sltu, req.dst, .zero, .t5, 0, RegOp.eval spec.xlen .xor req.lhsVal req.rhsVal⟩)
          ⟨MachState.get_zero _, by simp, ready.dstWritable.notSp⟩)
    dsimp only at sltRun
    refine ⟨_, sltRun.mono (by simp) (by simp), ?_⟩
    by_cases same : req.lhsVal = req.rhsVal <;>
      simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval, same, Nat.pos_iff_ne_zero,
        toNat_zero, -BitVec.toNat_xor, BitVec.xor_eq_zero_iff]
  case ule |
    sle =>
    refine
      ⟨_,
        ((Runs.reg (spec := spec) (state := req.state) (step :=
                  ⟨_, req.dst, req.rhs, req.lhs, req.rhsVal, req.lhsVal⟩)
                  ⟨ready.rhsHeld, ready.lhsHeld, ready.dstWritable.notSp⟩).append
              (Runs.imm (spec := spec) (step := ⟨.xori, req.dst, req.dst, 1, _⟩)
                ⟨by
                  simp [ready.dstWritable.notZero]
                  exact rfl, ready.dstWritable.notSp⟩)).mono
          (by simp) (by simp),
        ?_⟩
    simp [ready.dstWritable.notZero, RegOp.eval, ImmOp.eval, Flat.BinOp.eval, BitVec.slt,
      BitVec.sle]
    split <;> simp <;> omega

/-- A binary operation on two registers leaves its result in `req.dst`, writing only `t4`, `t5`,
`t6`, and `req.dst`. -/
private theorem binOpCode_runs {spec : TargetSpec} (hrol : Rol32Runs spec) (op : BinOp)
    {req : BinRegReq spec} (ready : req.Ready) :
    ∃ next,
      Runs spec (binOpCodeWith spec.rol32Code op req.dst req.lhs req.rhs) [.t4, .t5, .t6, req.dst]
          [] req.state next ∧
        next.get req.dst = some (op.eval req.lhsVal req.rhsVal) := by
  cases hop : regOpOf op with
  | some regOp =>
    unfold binOpCodeWith
    rw [hop]
    have r :=
      Runs.reg (spec := spec) (state := req.state) (step :=
        ⟨regOp, req.dst, req.lhs, req.rhs, req.lhsVal, req.rhsVal⟩)
        ⟨ready.lhsHeld, ready.rhsHeld, ready.dstWritable.notSp⟩
    dsimp only at r
    refine ⟨_, r.mono (by simp) (by simp), ?_⟩
    cases op <;> cases hop <;> simp [ready.dstWritable.notZero, RegOp.eval, Flat.BinOp.eval]
  | none =>
    cases hdr : divRemOpOf op with
    | some drOp =>
      unfold binOpCodeWith
      rw [hop, hdr]
      exact divRem_runs hdr ready
    | none =>
      by_cases hrolOp : op = .rol32
      · subst hrolOp
        exact hrol req ready
      · exact cmpBinOp_runs ⟨hop, hdr, hrolOp⟩ ready

/-- `addImmOfWith` only succeeds on an immediate source operand. -/
private theorem addImmOf_isImm {xlen : Nat} {op : BinOp} {rhs : Src} {imm : Int}
    (h : addImmOfWith xlen op rhs = some imm) : ∃ v, rhs = .imm v := by
  rcases rhs with _ | v
  · cases op <;> cases h
  · exact ⟨v, rfl⟩

/-- An addition or subtraction of a small immediate constant by `addi` computes `op.eval`. -/
private theorem addImmOf_eval (spec : TargetSpec) {op : BinOp} {v : Nat} {imm : Int}
    (h : addImmOfWith spec.xlen op (.imm v) = some imm) (x : BitVec spec.xlen) :
    ImmOp.eval spec.xlen .addi x imm = op.eval x (BitVec.ofNat spec.xlen v) := by
  cases op <;> simp only [addImmOfWith] at h <;>
    first
    | cases h
    | ( split at h <;> cases h
        apply BitVec.eq_of_toNat_eq
        simp only [ImmOp.eval, Flat.BinOp.eval, wordOf, BitVec.toNat_add, BitVec.toNat_sub,
          BitVec.toNat_ofInt, BitVec.toNat_ofNat]
        generalize x.toNat = xn
        rcases spec.xlen_eq with hx | hx <;> rw [hx] at * <;> omega)

/-- Binary-operation pattern inputs bundled with the destination location and operation. This is
data. -/
public structure BinSiteTask (spec : TargetSpec) where
  /-- binary operation to evaluate -/
  op : BinOp
  /-- Lin destination location -/
  dstLoc : Loc Reg
  /-- source operands and their entry words -/
  inputs : spec.target.BinInputs

/-- Preconditions for evaluating a binary-operation pattern at `site`. This is proof-only
evidence. -/
public structure BinSiteTask.Ready {spec : TargetSpec} (task : BinSiteTask spec)
    (site : spec.target.PatSite) : Prop where
  /-- `site.dst` is the spot for `task.dstLoc` -/
  dstEq : site.dst = site.ctx.spot task.dstLoc
  /-- `site.state` lies in the frame body -/
  body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `task.dstLoc` is accepted by the frame -/
  dstOk : spec.target.LocOk site.ctx.frame task.dstLoc
  /-- both source operands are valid and hold their entry words -/
  operands : BinOperands site task.inputs

/-- Register-register branch of `bin_runs_site`, loading both operands into registers, running
`binOpCodeWith`, and finishing into `site.dst`. -/
private theorem bin_runs_reg {spec : TargetSpec} (hrol : Rol32Runs spec)
    (site : spec.target.PatSite) (task : BinSiteTask spec) (ready : task.Ready site) :
    let lhsReg := toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src task.inputs.lhs)
    let rhsReg := toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 (site.ctx.src task.inputs.rhs)
    ∃ next,
      StraightBin site
        ((lhsReg.code ++ rhsReg.code ++
            binOpCodeWith spec.rol32Code task.op (resultReg site.dst) lhsReg.reg rhsReg.reg) ++
          finishWith spec.xlen spec.nDigits spec.wordWidth site.dst)
        (task.op.eval task.inputs.lhsVal task.inputs.rhsVal) next := by
  have dstW : WritableReg (resultReg site.dst) := by
    rw [ready.dstEq]
    exact (locOk_spot ready.dstOk).resultWritable
  obtain ⟨both, twoOut⟩ :=
    toReg_two
      ⟨.t5, .t6, site.ctx.src task.inputs.lhs, site.ctx.src task.inputs.rhs, task.inputs.lhsVal,
        task.inputs.rhsVal⟩
      { scratch := .inl ⟨rfl, rfl⟩
        lhsReg := operandOk_reg ready.operands.lhsOk
        rhsReg := operandOk_reg ready.operands.rhsOk
        lhsHeld := ready.operands.lhsHeld
        rhsHeld := ready.operands.rhsHeld }
  obtain ⟨computed, compute, value⟩ :=
    binOpCode_runs hrol task.op (req :=
      ⟨both, resultReg site.dst,
        (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src task.inputs.lhs)).reg,
        (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 (site.ctx.src task.inputs.rhs)).reg,
        task.inputs.lhsVal, task.inputs.rhsVal⟩)
      { lhsHeld := twoOut.lhsHeld
        rhsHeld := twoOut.rhsHeld
        dstWritable := dstW
        rhsNotT5 :=
          List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg ready.operands.rhsOk) (regs := [.t5]) (by decide))
        lhsNotT4 :=
          List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg ready.operands.lhsOk) (regs := [.t4]) (by decide))
        rhsNotT4 :=
          List.ne_of_not_mem_cons
            (toReg_not_mem spec (operandOk_reg ready.operands.rhsOk) (regs := [.t4]) (by decide)) }
  exact
    finish_runs ⟨task.dstLoc, _, computed, task.op.eval task.inputs.lhsVal task.inputs.rhsVal⟩
      { dstEq := ready.dstEq
        body := ready.body
        locOk := ready.dstOk
        compute := (twoOut.ran.append compute).mono (by simp) (by simp)
        holds := value }

/-- Executing `selectBinWith` at `site` computes `task.op.eval` into `site.dst` and satisfies
`BinDoneSite`. -/
public theorem bin_runs_site {spec : TargetSpec} (hrol : Rol32Runs spec)
    (site : spec.target.PatSite) (task : BinSiteTask spec) (ready : task.Ready site) :
    BinDoneSite site
      (selectBinWith spec.xlen spec.nDigits spec.wordWidth spec.rol32Code site.dst task.op
        (site.ctx.src task.inputs.lhs) (site.ctx.src task.inputs.rhs))
      (task.op.eval task.inputs.lhsVal task.inputs.rhsVal) := by
  have dstW : WritableReg (resultReg site.dst) := by
    rw [ready.dstEq]
    exact (locOk_spot ready.dstOk).resultWritable
  obtain ⟨next, straightBin⟩ :
    ∃ next,
      StraightBin site
        (selectBinWith spec.xlen spec.nDigits spec.wordWidth spec.rol32Code site.dst task.op
          (site.ctx.src task.inputs.lhs) (site.ctx.src task.inputs.rhs))
        (task.op.eval task.inputs.lhsVal task.inputs.rhsVal) next :=
    by
    dsimp only [selectBinWith]
    cases himm : addImmOfWith spec.xlen task.op (site.ctx.src task.inputs.rhs) with
    | some imm =>
      obtain ⟨v, hv⟩ := addImmOf_isImm himm
      have hy : task.inputs.rhsVal = BitVec.ofNat spec.xlen v := by
        have hheld := ready.operands.rhsHeld
        rw [hv] at hheld
        exact (Option.some.inj hheld).symm
      rw [hv] at himm
      obtain ⟨lhsIn, runLhs, holdsLhs⟩ :=
        toReg_runs (spec := spec) ⟨.inl rfl⟩ (sv :=
          ⟨site.ctx.src task.inputs.lhs, task.inputs.lhsVal⟩) ready.operands.lhsHeld
      have addStep :=
        Runs.imm (spec := spec) (state := lhsIn) (step :=
          ⟨.addi, resultReg site.dst,
            (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5
                (site.ctx.src task.inputs.lhs)).reg,
            imm, task.inputs.lhsVal⟩)
          ⟨holdsLhs, dstW.notSp⟩
      dsimp only at addStep
      exact
        finish_runs
          ⟨task.dstLoc, _,
            lhsIn.setReg (resultReg site.dst) (ImmOp.eval spec.xlen .addi task.inputs.lhsVal imm),
            task.op.eval task.inputs.lhsVal task.inputs.rhsVal⟩
          { dstEq := ready.dstEq
            body := ready.body
            locOk := ready.dstOk
            compute := (runLhs.append addStep).mono (by simp) (by simp)
            holds := by simp [dstW.notZero, hy, addImmOf_eval spec himm] }
    | none => exact bin_runs_reg hrol site task ready
  exact ⟨next, BinOutcome.ofStraight straightBin⟩

/-! ## Frame addresses, loads, stores, and conditional jumps -/

/-- Preconditions for `frameAddr_runs_site` at `site`. This is proof-only evidence. -/
public structure FrameAddrReady (spec : TargetSpec) (site : spec.target.PatSite) (dst : Loc Reg) :
    Prop where
  /-- `site.dst` is the spot for `dst` -/
  dstEq : site.dst = site.ctx.spot dst
  /-- `site.state` lies in the frame body -/
  body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `dst` is accepted by the frame -/
  locOk : spec.target.LocOk site.ctx.frame dst

/-- Computing the address of a frame word puts `site.base + total` in `site.dst` via `t6` when
the offset does not fit 12 bits. -/
public theorem frameAddr_runs_site {spec : TargetSpec} (site : spec.target.PatSite) {dst : Loc Reg}
    (total : Nat) (ready : FrameAddrReady spec site dst) :
    ∃ next,
      StraightBin site (selectFrameAddrWith spec.xlen spec.nDigits spec.wordWidth site.dst total)
        (BitVec.ofNat spec.xlen (site.base.toNat + total)) next := by
  have spotInfo := locOk_spot ready.locOk
  have dstW : WritableReg (resultReg site.dst) := by
    rw [ready.dstEq]
    exact spotInfo.resultWritable
  dsimp only [selectFrameAddrWith]
  split
  · have addStep :=
      Runs.imm (spec := spec) (state := site.state) (step :=
        ⟨.addi, resultReg site.dst, .sp, (total : Int), site.base⟩) ⟨ready.body.sp, dstW.notSp⟩
    dsimp only at addStep
    exact
      finish_runs
        ⟨dst, _,
          site.state.setReg (resultReg site.dst)
            (ImmOp.eval spec.xlen .addi site.base (total : Int)),
          BitVec.ofNat spec.xlen (site.base.toNat + total)⟩
        { dstEq := ready.dstEq
          body := ready.body
          locOk := ready.locOk
          compute := addStep.mono (by simp) (by simp)
          holds := by simp [dstW.notZero, ImmOp.eval, ← BitVec.toNat_inj] }
  · obtain ⟨built, run, holds⟩ :=
      movImm_runs (spec := spec) (dst := .t6) ⟨by decide, by decide⟩ total site.state
    have addStep :=
      Runs.reg (spec := spec) (state := built) (step :=
        ⟨.add, resultReg site.dst, .sp, .t6, site.base, BitVec.ofNat spec.xlen total⟩)
        ⟨(run.writes.regs .sp (show Reg.sp ∉ [Reg.t6] by decide)).trans ready.body.sp, holds,
          dstW.notSp⟩
    dsimp only at addStep
    exact
      finish_runs
        ⟨dst, _,
          built.setReg (resultReg site.dst)
            (RegOp.eval spec.xlen .add site.base (BitVec.ofNat spec.xlen total)),
          BitVec.ofNat spec.xlen (site.base.toNat + total)⟩
        { dstEq := ready.dstEq
          body := ready.body
          locOk := ready.locOk
          compute := (run.append addStep).mono (by simp) (by simp)
          holds := by simp [dstW.notZero, RegOp.eval, ← BitVec.toNat_inj] }

/-- Inputs to `load_runs_site` bundle the destination location, memory width, address operand,
offset, emitted code, base address word, and loaded value. This is data. -/
public structure LoadSiteTask (spec : TargetSpec) where
  /-- Lin destination location -/
  dstLoc : Loc Reg
  /-- Flat memory width -/
  width : Width
  /-- Lin address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- nonnegative byte offset -/
  offset : Nat
  /-- selected instruction list -/
  code : List (Instr spec.W)
  /-- word held by `addr` -/
  addrVal : BitVec spec.xlen
  /-- word loaded from memory -/
  value : BitVec spec.xlen

/-- Preconditions for `load_runs_site` at `site`. This is proof-only evidence. -/
public structure LoadSiteTask.Ready {spec : TargetSpec} (task : LoadSiteTask spec)
    (site : spec.target.PatSite) : Prop where
  /-- `site.dst` is the spot for `task.dstLoc` -/
  dstEq : site.dst = site.ctx.spot task.dstLoc
  /-- `kit.load` accepts the load and produces `task.code` -/
  selected :
    spec.target.kit.load site.ctx site.dst task.width (site.ctx.src task.addr) task.offset =
      .ok task.code
  /-- `site.state` lies in the frame body -/
  body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `task.dstLoc` is accepted by the frame -/
  dstOk : spec.target.LocOk site.ctx.frame task.dstLoc
  /-- `task.addr` is accepted by the frame -/
  addrOk : spec.target.OperandOk site.ctx.frame task.addr
  /-- `task.addr` holds `task.addrVal` -/
  addrHeld : spec.target.srcValue site.state (site.ctx.src task.addr) = some task.addrVal
  /-- memory holds `task.value` at `effectiveAddr task.addrVal task.offset` -/
  loaded :
    loadWord spec.xlen (spec.target.mem site.state) task.width.bytes
        (effectiveAddr task.addrVal task.offset) =
      some task.value

/-- Executing a selected load puts `task.value` in `site.dst` and satisfies `StraightBin`. -/
public theorem load_runs_site {spec : TargetSpec} (site : spec.target.PatSite)
    (task : LoadSiteTask spec) (ready : task.Ready site) :
    ∃ next, StraightBin site task.code task.value next := by
  have hcode := ready.selected
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
    Except.pure] at hcode
  cases htw : spec.toWidth site.ctx task.width with
  | error e => simp [htw] at hcode
  | ok mw =>
    simp only [htw, Except.ok.injEq] at hcode
    have spotInfo := locOk_spot ready.dstOk
    have dstW : WritableReg (resultReg site.dst) := by
      rw [ready.dstEq]
      exact spotInfo.resultWritable
    obtain ⟨addrIn, runAddr, holdsAddr⟩ :=
      toReg_runs (spec := spec) ⟨.inl rfl⟩ (sv := ⟨site.ctx.src task.addr, task.addrVal⟩)
        ready.addrHeld
    have hw := spec.toWidth_bytes htw
    have hmem : addrIn.mem = site.state.mem := runAddr.writes.mem_eq
    have hloaded :
      loadWord spec.xlen addrIn.mem (spec.wBytes mw)
          (task.addrVal + BitVec.ofNat spec.xlen task.offset).toNat =
        some task.value := by
      rw [hw, hmem]
      exact ready.loaded
    obtain ⟨read, load, valueHeld⟩ :=
      loadAt_runs
        ⟨mw, (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src task.addr)).reg,
          resultReg site.dst, task.addrVal, task.offset, task.value⟩
        { baseNotT4 := toReg_not_mem spec (operandOk_reg ready.addrOk) (by decide)
          dstWritable := dstW
          baseHeld := holdsAddr
          loaded := hloaded }
    obtain ⟨next, sb⟩ :=
      finish_runs ⟨task.dstLoc, _, read, task.value⟩
        { dstEq := ready.dstEq
          body := ready.body
          locOk := ready.dstOk
          compute := (runAddr.append load).mono (by simp) (by simp)
          holds := valueHeld }
    refine ⟨next, { sb with run := ?_ }⟩
    rw [← hcode]
    simpa only [selectLoadWith, scratch0, List.append_assoc] using sb.run

/-- Inputs to `store_runs_site` bundle the memory width, address and source operands, offset, emitted
code, entry words, and updated memory. This is data. -/
public structure StoreSiteTask (spec : TargetSpec) where
  /-- Flat memory width -/
  width : Width
  /-- Lin address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- nonnegative byte offset -/
  offset : Nat
  /-- Lin value operand to store -/
  src : Lin.Operand (Loc Reg)
  /-- selected instruction list -/
  code : List (Instr spec.W)
  /-- word held by `addr` -/
  addrVal : BitVec spec.xlen
  /-- word held by `src` -/
  srcVal : BitVec spec.xlen
  /-- expected memory after the store -/
  mem : Memory

/-- Preconditions for `store_runs_site` at `site`. This is proof-only evidence. -/
public structure StoreSiteTask.Ready {spec : TargetSpec} (site : spec.target.PatSite)
    (task : StoreSiteTask spec) : Prop where
  /-- `kit.store` accepts the store and produces `task.code` -/
  selected :
    spec.target.kit.store site.ctx task.width (site.ctx.src task.addr) task.offset
        (site.ctx.src task.src) =
      .ok task.code
  /-- `site.state` lies in the frame body -/
  body : spec.target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `task.addr` is accepted by the frame -/
  addrOk : spec.target.OperandOk site.ctx.frame task.addr
  /-- `task.src` is accepted by the frame -/
  srcOk : spec.target.OperandOk site.ctx.frame task.src
  /-- `task.addr` holds `task.addrVal` -/
  addrHeld : spec.target.srcValue site.state (site.ctx.src task.addr) = some task.addrVal
  /-- `task.src` holds `task.srcVal` -/
  srcHeld : spec.target.srcValue site.state (site.ctx.src task.src) = some task.srcVal
  /-- `storeWord` updates memory to `task.mem` -/
  stored :
    storeWord (spec.target.mem site.state) task.width.bytes (effectiveAddr task.addrVal task.offset)
        task.srcVal =
      some task.mem

/-- Postcondition of a selected store pattern at `site`. This is proof-only evidence. -/
public structure StorePatOut {spec : TargetSpec} (site : spec.target.PatSite)
    (task : StoreSiteTask spec) (next : MachState spec.xlen) : Prop where
  /-- the store code runs straight from `site.state` to `next` -/
  straight : spec.target.Straight task.code site.state next
  /-- memory matches `task.mem` -/
  memEq : spec.target.mem next = task.mem
  /-- no byte is marked undefined -/
  defined : ∀ a, spec.target.undef next a = false
  /-- only scratch registers were modified -/
  regWrites :
    ∃ regs,
      spec.target.RegWrites regs site.state next ∧ ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch

/-- `StorePatOut` unpacks into the conjunction required by `SelTarget.Patterns.store_runs`. -/
public theorem StorePatOut.toPost {spec : TargetSpec} {site : spec.target.PatSite}
    {task : StoreSiteTask spec} {next : MachState spec.xlen} (out : StorePatOut site task next) :
    spec.target.Straight task.code site.state next ∧
      spec.target.mem next = task.mem ∧
      (∀ a, spec.target.undef next a = false) ∧
      ∃ regs,
        spec.target.RegWrites regs site.state next ∧ ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch :=
  ⟨out.straight, out.memEq, out.defined, out.regWrites⟩

/-- Executing a selected store updates memory to `task.mem` and modifies only scratch registers. -/
public theorem store_runs_site {spec : TargetSpec} (site : spec.target.PatSite)
    (task : StoreSiteTask spec) (ready : task.Ready site) : ∃ next, StorePatOut site task next := by
  have hcode := ready.selected
  simp only [TargetSpec.target, TargetSpec.kit, kitWith, bind, Except.bind, pure,
    Except.pure] at hcode
  cases htw : spec.toWidth site.ctx task.width with
  | error e => simp [htw] at hcode
  | ok mw =>
    simp only [htw, Except.ok.injEq] at hcode
    obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
    obtain ⟨both, twoOut⟩ :=
      toReg_two ⟨.t6, .t5, site.ctx.src task.src, site.ctx.src task.addr, task.srcVal, task.addrVal⟩
        { scratch := .inr ⟨rfl, rfl⟩
          lhsReg := operandOk_reg ready.srcOk
          rhsReg := operandOk_reg ready.addrOk
          lhsHeld := ready.srcHeld
          rhsHeld := ready.addrHeld }
    have hmem : both.mem = site.state.mem := twoOut.ran.writes.mem_eq
    have hw := spec.toWidth_bytes htw
    have hwritable :
      both.mem.writable (task.addrVal + BitVec.ofNat spec.xlen task.offset).toNat (spec.wBytes mw) =
        true := by
      rw [hw, hmem]
      exact writable
    obtain ⟨next, store, memNext⟩ :=
      storeAt_runs
        ⟨mw, (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (site.ctx.src task.addr)).reg,
          (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 (site.ctx.src task.src)).reg,
          task.addrVal, task.srcVal, task.offset⟩
        { baseNotT4 := toReg_not_mem spec (operandOk_reg ready.addrOk) (by decide)
          srcNotT4 := toReg_not_mem spec (operandOk_reg ready.srcOk) (by decide)
          baseHeld := twoOut.rhsHeld
          srcHeld := twoOut.lhsHeld
          writable := hwritable }
    have fullRun :=
      (twoOut.ran.append store).mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)
    refine
      ⟨next,
        { straight := by
            rw [← hcode]
            simpa only [selectStoreWith, scratch0, scratch1, List.append_assoc] using
              fullRun.straight
          memEq := by
            rw [TargetSpec.target_mem, memNext, hmem, hw]
            exact hmemEq.symm
          defined := fun _ => rfl
          regWrites :=
            ⟨[.t4, .t5, .t6], fullRun.writes.toRegWrites, fun _ hr => mem_scratch spec hr⟩ }⟩

/-- Data produced by a conditional-jump pattern bundles the prefix instructions, trailing branch
instruction, branch predicate, and post-prefix state. This is data. -/
public structure BranchPatData (spec : TargetSpec) where
  /-- straight-line prefix preceding the branch -/
  pre : List (Instr spec.W)
  /-- trailing branch instruction -/
  branch : Instr spec.W
  /-- branch condition predicate evaluated on the post-prefix state -/
  holds : MachState spec.xlen → Option Bool
  /-- machine state reached after `pre` -/
  next : MachState spec.xlen

/-- Postcondition of a conditional-jump pattern splitting `code` into `res.pre ++ [res.branch]`
whose condition evaluates to `taken`. This is proof-only evidence. -/
public structure BranchPatOut (spec : TargetSpec) (code : List (Instr spec.W)) (label : Nat)
    (taken : Bool) (state : MachState spec.xlen) (res : BranchPatData spec) : Prop where
  /-- `code` equals `res.pre ++ [res.branch]` -/
  codeEq : code = res.pre ++ [res.branch]
  /-- `res.branch` transfers control to `label` on `res.holds` -/
  branchCtl : spec.target.ctl res.branch = .branch res.holds label
  /-- `res.pre` runs straight from `state` to `res.next` -/
  straight : spec.target.Straight res.pre state res.next
  /-- `res.holds res.next` evaluates to `some taken` -/
  evals : res.holds res.next = some taken
  /-- `res.pre` writes only scratch registers and no memory -/
  writes :
    ∃ regs, spec.target.Writes regs [] state res.next ∧ ∀ r ∈ regs, r ∈ spec.target.kit.conv.scratch

/-- A conditional jump on a register or frame word branches when the word is nonzero. -/
public theorem jnz_runs_site {spec : TargetSpec} (site : spec.target.PatSite) {loc : Loc Reg}
    (label : Nat) {value : BitVec spec.xlen}
    (holds : spec.target.spotValue site.state (site.ctx.spot loc) = some value) :
    ∃ res,
      BranchPatOut spec (spec.target.kit.jnz (.loc (site.ctx.spot loc)) label) label (value != 0)
        site.state res := by
  obtain ⟨next, run, holdsReg⟩ :=
    toReg_runs (spec := spec) ⟨.inl rfl⟩ (sv := ⟨.loc (site.ctx.spot loc), value⟩) holds
  dsimp only at holdsReg
  let srcReg := (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (.loc (site.ctx.spot loc))).reg
  exact
    ⟨{  pre := (toRegWith spec.xlen spec.nDigits spec.wordWidth .t5 (.loc (site.ctx.spot loc))).code
        branch := .branch .ne srcReg .zero label
        holds := fun s => do
          let lv ← s.get srcReg
          let rv ← s.get .zero
          return Cond.eval spec.xlen .ne lv rv
        next },
      { codeEq := rfl
        branchCtl := rfl
        straight := run.straight
        evals := by simp [srcReg, holdsReg, Cond.eval]
        writes :=
          ⟨[.t4, .t5, .t6], (run.mono (regs' := [.t4, .t5, .t6]) (by simp) (fun _ h => h)).writes,
            fun _ hr => mem_scratch spec hr⟩ }⟩

/-- A comparison and jump branches when `cmp.eval inputs.lhsVal inputs.rhsVal` holds. -/
public theorem jcmp_runs_site {spec : TargetSpec} (site : spec.target.PatSite) (cmp : Lin.Cmp)
    (label : Nat) {inputs : spec.target.BinInputs} (ops : BinOperands site inputs) :
    ∃ res,
      BranchPatOut spec
        (spec.target.kit.jcmp cmp (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) label) label
        (cmp.eval inputs.lhsVal inputs.rhsVal) site.state res := by
  obtain ⟨both, twoOut⟩ :=
    toReg_two
      ⟨.t5, .t6, site.ctx.src inputs.lhs, site.ctx.src inputs.rhs, inputs.lhsVal, inputs.rhsVal⟩
      { scratch := .inl ⟨rfl, rfl⟩
        lhsReg := operandOk_reg ops.lhsOk
        rhsReg := operandOk_reg ops.rhsOk
        lhsHeld := ops.lhsHeld
        rhsHeld := ops.rhsHeld }
  cases cmp <;>
    exact
      ⟨{  pre := _
          branch := _
          holds := _
          next := both },
        { codeEq := rfl
          branchCtl := rfl
          straight := twoOut.ran.straight
          evals := by
            simp [scratch0, scratch1, twoOut.lhsHeld, twoOut.rhsHeld, Cond.eval, Lin.Cmp.eval]
            try omega
          writes := ⟨[.t4, .t5, .t6], twoOut.ran.writes, fun _ hr => mem_scratch spec hr⟩ }⟩

end Millipede.RV
