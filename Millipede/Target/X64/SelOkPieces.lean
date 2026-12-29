module

public import Millipede.Target.X64.SelOkRun
public import Millipede.Backend.SelMoves

/-!
# x86-64's moves, frame addresses, loads, stores and conditional jumps

The straight pieces of `SelTarget.Patterns`: `moveTo_runs`, `frameAddr_runs`, `load_runs`,
`store_runs`, `jnz_runs`, and `jcmp_runs`. This module also re-exports the target-generic pattern
site and binary-operation bundles `PatSite`, `BinInputs`, `BinOperands`, `BinOutcome`,
`BinDoneSite`, and `BinDone` instantiated at `X64.target`. A pattern's code before its last move
`Computes` the value, and `finish_runs` adds the move.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-! ## Target-generic pattern bundles -/

/-- An x86-64 selection pattern site, instantiating `SelTarget.PatSite`. -/
public abbrev PatSite :=
  target.PatSite

/-- The operands and entry words of an x86-64 binary pattern, instantiating `SelTarget.BinInputs`. -/
public abbrev BinInputs :=
  target.BinInputs

/-- Both operands of a binary pattern are well-formed and hold their words at `site`. -/
public abbrev BinOperands (site : PatSite) (inputs : BinInputs) : Prop :=
  SelTarget.BinOperands site inputs

/-- Structured postcondition of a binary pattern running `code` at `site` to `final`. -/
public abbrev BinOutcome (site : PatSite) (code : List Instr) (value : BitVec 64)
    (final : MachState) : Prop :=
  SelTarget.BinOutcome site code value final

/-- A binary pattern at `site` runs to a final state meeting `BinOutcome`. -/
public abbrev BinDoneSite (site : PatSite) (code : List Instr) (value : BitVec 64) : Prop :=
  SelTarget.BinDoneSite site code value

/-- Flat postcondition matching `SelTarget.Patterns.bin_runs`. -/
public abbrev BinDone (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (code : List Instr)
    (value : BitVec 64) (state : MachState) : Prop :=
  target.BinDone ctx pc base dst code value state

/-! ## Registers and operands -/

/-- An allocatable register is neither `rsp` nor a scratch register. -/
public theorem allocatable_ne {r : Reg} (h : r ∈ regConv.allocatable) :
    r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  revert h
  cases r <;> decide

/-- `r10` and `r11` are scratch registers. -/
public theorem r10_r11_scratch : Reg.r10 ∈ regConv.scratch ∧ Reg.r11 ∈ regConv.scratch := by decide

/-- A move whose destination register is not `rsp` keeps `rsp`. -/
public theorem moveTo_keepsRsp (dst : Spot) (src : Src) (h : ∀ d, dst = .reg d → d ≠ .rsp) :
    (moveTo dst src).all keepsRsp = true := by
  cases dst <;> rcases src with (s | offset) | imm <;> simp only [moveTo] <;> (try split) <;>
    simp_all [keepsRsp]

/-- A spot a move may write is not `rsp`. -/
public theorem dstOk_ne_rsp {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    ∀ d, dst = .reg d → d ≠ .rsp := by
  rintro d rfl
  rcases (ok : d ∈ regConv.allocatable ∨ d = .r10) with h | rfl
  · exact (allocatable_ne h).1
  · exact (by decide : Reg.r10 ≠ .rsp)

/-- The spot of a location selection accepts is one a move may write. -/
public theorem dstOk_spot {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    target.DstOk ctx.frame.stackBytes (ctx.spot dst) := by
  cases dst with
  | reg => exact .inl ok
  | stack n =>
    have hspill := ctx.frame.spill_below_data n ok
    have hdata := ctx.frame.data_below_saved
    show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes
    simp only [Frame.stackBytes, Frame.rbpOffset]
    omega

/-- The source of an operand selection accepts that is a register is an allocatable one. -/
public theorem src_reg_ok {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) (r : Reg) (e : ctx.src op = .loc (.reg r)) :
    r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  rcases op with (r' | n) | imm <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e
  exact allocatable_ne ok

/-- The register `toReg .r11` brings an accepted operand into is neither `rsp` nor `r10`. -/
public theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    (toReg .r11 (ctx.src op)).reg ≠ .rsp ∧ (toReg .r11 (ctx.src op)).reg ≠ .r10 := by
  rcases h : ctx.src op with (r | n) | imm
  · exact ⟨(src_reg_ok ok r h).1, (src_reg_ok ok r h).2.1⟩
  all_goals simp [toReg]

/-- Conditions ensuring that a register-only write set `regs` preserves the value of `src` in
`state`. This is proof-only evidence. -/
public structure SrcPreserved (regs : List Reg) (src : Src) (state : MachState) : Prop where
  /-- every byte in `state` is defined -/
  defined : ∀ a, state.undef a = false
  /-- if `src` is a register, it is outside `regs` -/
  notSrc : ∀ r, src = .loc (.reg r) → r ∉ regs
  /-- `rsp` is outside `regs` -/
  notRsp : Reg.rsp ∉ regs

/-- The word of a source is kept by code that writes neither its register, nor `rsp`, nor memory. -/
public theorem srcValue_kept {regs : List Reg} {state mid : MachState} {src : Src}
    (writes : target.Writes regs [] state mid) (pres : SrcPreserved regs src state) :
    target.srcValue mid src = target.srcValue state src := by
  rcases src with (r | offset) | imm
  · exact writes.regs r (pres.notSrc r rfl)
  · have spMid : mid.regs .rsp = state.regs .rsp := writes.regs .rsp pres.notRsp
    cases sp : state.regs .rsp with
    | none =>
      show (mid.regs .rsp).bind _ = (state.regs .rsp).bind _
      rw [spMid, sp]
      rfl
    | some _ => exact Writes.slot_apart writes (spMid.trans sp) sp pres.defined (by simp)
  · rfl

/-- Evidence that `toReg scratch src` ran from `state` to `next`, left `value` in the result
register, and wrote only `scratch`. This is proof-only evidence. -/
public structure ToRegOut (scratch : Reg) (src : Src) (value : BitVec 64) (state next : MachState) :
    Prop where
  /-- `toReg` code runs from `state` to `next` -/
  ran : run (toReg scratch src).code state = some next
  /-- the target register holds `value` in `next` -/
  held : next.regs (toReg scratch src).reg = some value
  /-- only `scratch` is modified and memory is unchanged -/
  writes : target.Writes ([scratch] : List Reg) [] state next

/-- Bringing a source into a register leaves its word there, writing only the scratch register. -/
public theorem run_toReg (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next, ToRegOut scratch src value state next := by
  rcases src with (r | offset) | imm
  · exact ⟨state, ⟨rfl, held, (Writes.refl _).mono (by simp) (by simp)⟩⟩
  all_goals
    obtain ⟨next, m⟩ := run_moveTo_reg scratch _ held
    exact ⟨next, ⟨m.ran, m.held, m.writes⟩⟩

/-- Bringing a source into a register other than `rsp` keeps `rsp`. -/
public theorem toReg_keepsRsp {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    (toReg scratch src).code.all keepsRsp = true := by
  rcases src with (r | n) | imm <;> simp [toReg, moveTo, keepsRsp, hs]

/-- Preparing an ALU operand in a register other than `rsp` keeps `rsp`. -/
public theorem toAluSrc_keepsRsp {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    (toAluSrc scratch src).code.all keepsRsp = true := by
  rcases src with (r | n) | imm <;> simp only [toAluSrc, toReg] <;> (try split) <;>
    simp [moveTo, keepsRsp, hs]

/-- The word an ALU operand holds. -/
public def AluSrc.value (state : MachState) : AluSrc → Option (BitVec 64)
  | .reg r => state.regs r
  | .imm value => some (BitVec.ofInt 64 value)

/-- Evidence that `toAluSrc scratch src` ran from `state` to `next`, left `value` in the prepared
ALU operand, and wrote only `scratch`. This is proof-only evidence. -/
public structure ToAluSrcOut (scratch : Reg) (src : Src) (value : BitVec 64)
    (state next : MachState) : Prop where
  /-- `toAluSrc` code runs from `state` to `next` -/
  ran : run (toAluSrc scratch src).code state = some next
  /-- the prepared ALU operand evaluates to `value` in `next` -/
  held : (toAluSrc scratch src).operand.value next = some value
  /-- only `scratch` is modified and memory is unchanged -/
  writes : target.Writes ([scratch] : List Reg) [] state next

/-- Preparing an ALU operand leaves its word in the operand and writes only the scratch register. -/
public theorem run_toAluSrc (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next, ToAluSrcOut scratch src value state next := by
  rcases src with (r | offset) | imm
  · exact ⟨state, ⟨rfl, held, (Writes.refl _).mono (by simp) (by simp)⟩⟩
  · obtain ⟨next, out⟩ := run_toReg scratch (.loc (.slot offset)) held
    exact
      ⟨next,
        ⟨by simpa [toAluSrc] using out.ran, by simpa [toAluSrc, AluSrc.value] using out.held,
          out.writes⟩⟩
  · simp only [SelTarget.srcValue] at held
    have hval : BitVec.ofNat 64 imm = value := Option.some.inj held
    subst hval
    cases h : imm32Of imm with
    | some
      i =>
      refine ⟨state, ⟨by simp [toAluSrc, h], ?_, (Writes.refl _).mono (by simp) (by simp)⟩⟩
      simp only [toAluSrc, h, AluSrc.value, Option.some.injEq]
      simp only [imm32Of, Backend.wordOf] at h
      apply BitVec.eq_of_toNat_eq
      by_cases s : imm % 2 ^ 64 < 2 ^ 31 <;> by_cases l : 2 ^ 64 - 2 ^ 31 ≤ imm % 2 ^ 64 <;>
        simp_all [BitVec.toNat_ofInt] <;>
        omega
    | none =>
      exact
        ⟨{ state.setReg scratch (BitVec.ofNat 64 (Backend.wordOf imm)) with rip := state.rip },
          ⟨by simp [toAluSrc, h, execPlain], by
            simp [toAluSrc, h, AluSrc.value, MachState.setReg, ofNat_wordOf],
            writes_rip (writes_setReg state scratch _) state.rip⟩⟩

/-- Parameters of a single ALU instruction `aluInstr op dst operand`. This is data. -/
public structure AluCall where
  /-- ALU operation kind -/
  op : AluOp
  /-- destination register -/
  dst : Reg
  /-- right-hand ALU operand -/
  operand : AluSrc

/-- Both operands of `call` hold `lhs` and `rhs` in `state`. This is proof-only evidence. -/
public structure AluOperandsHeld (call : AluCall) (lhs rhs : BitVec 64) (state : MachState) :
    Prop where
  /-- destination register holds `lhs` -/
  dstHeld : state.regs call.dst = some lhs
  /-- ALU operand evaluates to `rhs` -/
  opHeld : call.operand.value state = some rhs

/-- `aluInstr call.op call.dst call.operand` computes the operation on `lhs` and `rhs`. -/
public theorem exec_aluInstr (call : AluCall) {state : MachState} {lhs rhs : BitVec 64}
    (rip : BitVec 64) (held : AluOperandsHeld call lhs rhs state) :
    execPlain state rip (aluInstr call.op call.dst call.operand) =
      some
        {
          (match (call.op.eval lhs rhs).value with
          | some value => state.setReg call.dst value
          | none => state) with
          flags := (call.op.eval lhs rhs).flags, rip } := by
  have hl := held.dstHeld
  have hr := held.opHeld
  cases call with
  | mk op dst operand =>
    cases operand <;> simp only [AluSrc.value, Option.some.injEq] at hr <;> (try subst hr) <;>
      simp only [aluInstr, execPlain, Option.bind_eq_bind, Option.bind_some, Option.pure_def, *] <;>
      rfl

/-- Preconditions for loading two operands into `r11` and `r10`. This is proof-only evidence. -/
public structure OperandsLoadReady (lhs rhs : Src) (x y : BitVec 64) (state : MachState) :
    Prop where
  /-- every byte in `state` is defined -/
  defined : ∀ a, state.undef a = false
  /-- `lhs` holds `x` in `state` -/
  lhsHeld : target.srcValue state lhs = some x
  /-- `rhs` holds `y` in `state` -/
  rhsHeld : target.srcValue state rhs = some y
  /-- neither operand names scratch registers `r10` or `r11` -/
  notScratch : ∀ r, lhs = .loc (.reg r) ∨ rhs = .loc (.reg r) → r ≠ .r10 ∧ r ≠ .r11

/-- Evidence that preparing `lhs` in `r11` and `rhs` in `r10` ran to `mid` and left both values
ready. This is proof-only evidence. -/
public structure OperandsLoadOut (lhs rhs : Src) (x y : BitVec 64) (state mid : MachState) :
    Prop where
  /-- the preparation sequence runs from `state` to `mid` -/
  ran : run ((toReg .r11 lhs).code ++ (toAluSrc .r10 rhs).code) state = some mid
  /-- the prepared left register holds `x` -/
  lhsReg : mid.regs (toReg .r11 lhs).reg = some x
  /-- the prepared right ALU operand holds `y` -/
  rhsOp : (toAluSrc .r10 rhs).operand.value mid = some y
  /-- only `r11` and `r10` are written and memory is unchanged -/
  writes : target.Writes ([.r11, .r10] : List Reg) [] state mid

/-- Two operands brought into `r11` and `r10` for a comparison hold their words. -/
public theorem run_operands {lhs rhs : Src} {x y : BitVec 64} {state : MachState}
    (ready : OperandsLoadReady lhs rhs x y state) :
    ∃ mid, OperandsLoadOut lhs rhs x y state mid := by
  obtain ⟨m1, o1⟩ := run_toReg .r11 lhs ready.lhsHeld
  have rhsKept :=
    (srcValue_kept o1.writes
          { defined := ready.defined
            notSrc := fun r e => by simpa using (ready.notScratch r (.inr e)).2
            notRsp := by decide }).trans
      ready.rhsHeld
  obtain ⟨m2, o2⟩ := run_toAluSrc .r10 rhs rhsKept
  have notR10 : (toReg .r11 lhs).reg ∉ ([.r10] : List Reg) := by
    rcases lhs with (r | n) | imm <;> simp [toReg]
    exact (ready.notScratch r (.inl rfl)).1
  exact
    ⟨m2,
      ⟨by rw [run_append, o1.ran, Option.bind_some, o2.ran],
        (writes_kept o2.writes notR10).trans o1.held, o2.held, writes_trans o1.writes o2.writes⟩⟩

/-- Bringing a source into a register other than `rsp` runs as `KRun`. -/
public theorem KRun.ofToReg (scratch : Reg) (hs : scratch ≠ .rsp) (src : Src) {state : MachState}
    {value : BitVec 64} (held : target.srcValue state src = some value) :
    ∃ next,
      KRun (Sel.toReg scratch src).code [scratch] [] state next ∧
        next.regs (Sel.toReg scratch src).reg = some value := by
  obtain ⟨next, o⟩ := run_toReg scratch src held
  exact ⟨next, ⟨toReg_keepsRsp src hs, o.ran, o.writes⟩, o.held⟩

/-! ## What a pattern writes -/

/-- Code writing only scratch registers and the destination's writes as a pattern may. -/
public theorem patDone_of (site : PatSite) {mid : MachState} {regs : List Reg}
    (writes : target.Writes regs [] site.state mid)
    (which : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ site.dst = .reg r) (notRsp : site.dst ≠ .reg .rsp) :
    target.PatDone site.ctx site.pc site.base site.dst site.state mid := by
  refine ⟨regs, [], writes, fun h => ?_, fun r hr => ?_, by simp⟩
  · rcases which _ h with e | e | e <;>
      first
      | exact notRsp e
      | cases e
  · rcases which r hr with rfl | rfl | heq
    · exact .inr (.inl r10_r11_scratch.1)
    · exact .inr (.inl r10_r11_scratch.2)
    · rw [heq]
      exact .inl (List.mem_singleton_self _)

/-- Preconditions for moving the computed result in `res` into `site.dst` at the end of a pattern.
This is proof-only evidence. -/
public structure FinishReady (site : PatSite) (res : Reg) (value : BitVec 64) (mid : MachState) :
    Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is an allocatable register or an in-bounds frame slot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- the prefix from `site.state` to `mid` satisfies `PatDone` -/
  done : target.PatDone site.ctx site.pc site.base site.dst site.state mid
  /-- register `res` holds `value` in `mid` -/
  held : mid.regs res = some value
  /-- `res` is either `r11` or `site.dst`'s register -/
  resOk : res = .r11 ∨ site.dst = .reg res

/-- Evidence that moving `res` into `site.dst` ran from `mid` to `next`, placed `value` in
`site.dst`, and maintained `PatDone` from `site.state`. This is proof-only evidence. -/
public structure FinishOut (site : PatSite) (res : Reg) (value : BitVec 64) (mid next : MachState) :
    Prop where
  /-- the final move runs from `mid` to `next` -/
  ran : run (moveTo site.dst (.loc (.reg res))) mid = some next
  /-- `site.dst` holds `value` in `next` -/
  valueHeld : target.spotValue next site.dst = some value
  /-- the combined writes from `site.state` to `next` satisfy `PatDone` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state next

/-- The last move of a pattern runs, still writing as `PatDone` allows. -/
public theorem run_finish {site : PatSite} {res : Reg} {value : BitVec 64} {mid : MachState}
    (ready : FinishReady site res value mid) : ∃ next, FinishOut site res value mid next := by
  obtain ⟨regs, words, hdone⟩ := ready.done
  obtain ⟨writes, noSp, hok⟩ := hdone
  obtain ⟨regOk, wordOk⟩ := hok
  have body' := SelTarget.InBody.of_writes ready.body writes (writes.regs _ noSp)
  have size : ∀ offset, site.dst = .slot offset → offset + 8 ≤ site.ctx.frame.stackBytes := by
    intro offset hslot
    have hok := ready.dstOk
    rw [hslot] at hok
    exact hok
  have hnoWrap : site.base.toNat + site.ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
  have hwr : mid.mem.writable site.base.toNat site.ctx.frame.stackBytes = true := body'.writable
  obtain ⟨next, m⟩ :=
    run_moveTo (rsp := site.base) (dst := site.dst) (src := .loc (.reg res)) (value := value)
      { sp := body'.sp
        held := ready.held
        slotOk := fun offset e =>
          ⟨show site.base.toNat + offset + 8 < 2 ^ 64
              by
              have hsz := size offset e
              omega,
            SelTarget.writable_sub hwr (show site.base.toNat ≤ site.base.toNat + offset by omega)
              (show site.base.toNat + offset + 8 ≤ site.base.toNat + site.ctx.frame.stackBytes
                by
                have hsz := size offset e
                omega)⟩ }
  obtain ⟨regs', writes', which⟩ := m.writesOk
  refine
    ⟨next,
      ⟨m.ran, m.held,
        ⟨List.append regs regs', words ++ target.spotWords site.base site.dst, writes.trans writes',
          fun h => (List.mem_append.mp h).elim noSp fun h => ?_, fun r hr => ?_, fun w hw =>
          (List.mem_append.mp hw).elim (wordOk w) .inl⟩⟩⟩
  · rcases which _ h with h | ⟨h, -⟩
    · cases hdst : site.dst with
      | reg d =>
        rw [hdst] at h
        have hrsp := List.mem_singleton.mp h
        exact dstOk_ne_rsp ready.dstOk d hdst hrsp.symm
      | slot _ =>
        rw [hdst] at h
        cases h
    · cases h
  · by_cases e : r ∈ regs'
    · rcases which r e with hdst | ⟨hr11, _⟩
      · exact .inl hdst
      · rw [hr11]
        exact .inr (.inl r10_r11_scratch.2)
    · exact
        (regOk r ((List.mem_append.mp hr).resolve_right e)).imp_right
          (·.imp_right (·.imp_right (·.imp_right ((writes'.regs r e).trans ·))))

/-- Evidence that a straight-line prefix `pre` runs from `site.state` to `mid`, writes as
`PatDone` allows, and leaves `value` in `res`. This is proof-only evidence. -/
public structure ComputesMid (site : PatSite) (pre : List Instr) (res : Reg) (value : BitVec 64)
    (mid : MachState) : Prop where
  /-- `pre` runs from `site.state` to `mid` -/
  ran : run pre site.state = some mid
  /-- only allowed registers and frame words were modified -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state mid
  /-- register `res` holds `value` in `mid` -/
  held : mid.regs res = some value

/-- What the code before a pattern's last move does. This is proof-only evidence. -/
public structure Computes (site : PatSite) (pre : List Instr) (res : Reg) (value : BitVec 64) :
    Prop where
  /-- every instruction keeps `rsp` -/
  keeps : pre.all keepsRsp = true
  /-- the code runs, writes as a pattern may, and leaves `value` in `res` -/
  ran : ∃ mid, ComputesMid site pre res value mid
  /-- `res` is `r11` or the destination's register -/
  res : res = .r11 ∨ site.dst = .reg res

/-- Evidence that straight-line pattern code runs from `site.state` to `next`, leaves `value` in
`site.dst`, and satisfies `PatDone`. This is proof-only evidence. -/
public structure StraightPatOut (site : PatSite) (code : List Instr) (value : BitVec 64)
    (next : MachState) : Prop where
  /-- `code` runs as straight-line code from `site.state` to `next` -/
  straight : target.Straight code site.state next
  /-- `site.dst` holds `value` in `next` -/
  valueHeld : target.spotValue next site.dst = some value
  /-- only allowed registers and frame words were modified -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state next

/-- Combined preconditions for `finish_runs`, pairing the frame body, valid destination, and
prefix computation evidence. This is proof-only evidence. -/
public structure FinishRunsReady (site : PatSite) (pre : List Instr) (res : Reg)
    (value : BitVec 64) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is an allocatable register or an in-bounds frame slot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- the prefix computes `value` into `res` -/
  computes : Computes site pre res value

/-- A pattern whose code before its last move computes the value puts it in the destination. -/
public theorem finish_runs {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64}
    (ready : FinishRunsReady site pre res value) :
    ∃ next, StraightPatOut site (pre ++ moveTo site.dst (.loc (.reg res))) value next := by
  obtain ⟨mid, cm⟩ := ready.computes.ran
  obtain ⟨next, fin⟩ :=
    run_finish
      { body := ready.body
        dstOk := ready.dstOk
        done := cm.patDone
        held := cm.held
        resOk := ready.computes.res }
  have fullRan : run (pre ++ moveTo site.dst (.loc (.reg res))) site.state = some next := by
    erw [run_append, cm.ran, Option.bind_some]
    exact fin.ran
  exact
    ⟨next,
      ⟨straight_of_run
          (by simp [ready.computes.keeps, moveTo_keepsRsp _ _ (dstOk_ne_rsp ready.dstOk)]) fullRan,
        fin.valueHeld, fin.patDone⟩⟩

/-! ## Moves -/

/-- A move runs, writing its destination and, for a frame word, `r11`. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro (base : BitVec 64) size (state : MachState) (dst : Spot) (src : Src) (value : BitVec 64)
    body ok _ held
  have hnoWrap : base.toNat + size < 2 ^ 64 := body.noWrap
  have hwr : state.mem.writable base.toNat size = true := body.writable
  obtain ⟨next, m⟩ :=
    run_moveTo (rsp := base) (dst := dst) (src := src) (value := value)
      { sp := body.sp
        held
        slotOk := fun offset e => by
          subst e
          have hsz : offset + 8 ≤ size := ok
          exact ⟨by omega, SelTarget.writable_sub hwr (by omega) (by omega)⟩ }
  obtain ⟨regs, writes, which⟩ := m.writesOk
  exact
    ⟨next, straight_of_run (moveTo_keepsRsp dst src (dstOk_ne_rsp ok)) m.ran, m.held, regs, writes,
      fun r hr => (which r hr).imp_right .inl⟩

/-! ## Frame addresses, loads and stores -/

/-- A displacement selection accepts is the offset. -/
public theorem disp_ok {ctx : SelCtx} {offset : Nat} {d : Int} (h : disp ctx offset = .ok d) :
    d = (offset : Int) := by
  simp only [disp] at h
  split at h <;> simp_all [Backend.SelCtx.refuse]

/-- The register `resultReg` names for an accepted spot is not `rsp`, and is `r11` or the spot's. -/
public theorem resultReg_ok {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    resultReg dst ≠ .rsp ∧ (resultReg dst = .r11 ∨ dst = .reg (resultReg dst)) := by
  cases dst with
  | reg d => exact ⟨dstOk_ne_rsp ok d rfl, .inr rfl⟩
  | slot => exact ⟨(by decide : Reg.r11 ≠ .rsp), .inl rfl⟩

/-- Preconditions for `frameAddr_runs`. This is proof-only evidence. -/
public structure FrameAddrReady (site : PatSite) (dst : Loc Reg) (total : Nat) (code : List Instr) :
    Prop where
  /-- `site.dst` is the spot of `dst` -/
  dstEq : site.dst = site.ctx.spot dst
  /-- `selectFrameAddr` produced `code` -/
  selected : selectFrameAddr site.ctx (site.ctx.spot dst) total = .ok code
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame dst

/-- The address of a frame word goes to the destination. -/
public theorem frameAddr_runs {site : PatSite} {dst : Loc Reg} {total : Nat} {code : List Instr}
    (ready : FrameAddrReady site dst total code) :
    ∃ next, StraightPatOut site code (BitVec.ofNat 64 (site.base.toNat + total)) next := by
  have selected := ready.selected
  simp only [selectFrameAddr, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    code =
      [.lea (resultReg site.dst) { base := .rsp, disp := (total : Int) }] ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, ready.dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  have sp : site.state.regs .rsp = some site.base := ready.body.sp
  have addr :
    BitVec.ofNat 64 ((site.base.toNat + total) % 18446744073709551616) =
      BitVec.ofNat 64 (site.base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp)
  let res := resultReg site.dst
  rw [hcode]
  exact
    finish_runs
      ⟨ready.body, dstOk,
        ⟨by simp [keepsRsp, resNotRsp],
          ⟨{ site.state.setReg res (BitVec.ofNat 64 (site.base.toNat + total)) with
              rip := site.state.rip },
            ⟨by
              simp [run, execPlain, MachState.addr, sp, Option.bind, res]
              erw [addr]
              simp,
              patDone_of site (writes_rip (writes_setReg site.state res _) _)
                (fun r hr => by
                  rw [List.mem_singleton.mp hr]
                  exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr))
                (fun e => dstOk_ne_rsp dstOk _ e rfl),
              by simp [MachState.setReg, res]⟩⟩,
          resOk⟩⟩

/-- Parameters of a load pattern. This is data. -/
public structure LoadSpec where
  /-- destination Lin location -/
  dst : Loc Reg
  /-- memory load width -/
  width : Width
  /-- base address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- byte offset added to `addr` -/
  offset : Nat
  /-- selected instruction sequence -/
  code : List Instr
  /-- base address word at entry -/
  addrVal : BitVec 64
  /-- word loaded from memory -/
  value : BitVec 64

/-- Preconditions for `load_runs`. This is proof-only evidence. -/
public structure LoadReady (site : PatSite) (spec : LoadSpec) : Prop where
  /-- `site.dst` is the spot of `spec.dst` -/
  dstEq : site.dst = site.ctx.spot spec.dst
  /-- `selectLoad` produced `spec.code` -/
  selected :
    selectLoad site.ctx (site.ctx.spot spec.dst) spec.width (site.ctx.src spec.addr) spec.offset =
      .ok spec.code
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `spec.dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame spec.dst
  /-- `spec.addr` is an accepted operand -/
  addrOk : target.OperandOk site.ctx.frame spec.addr
  /-- `spec.addr` holds `spec.addrVal` in `site.state` -/
  addrHeld : target.srcValue site.state (site.ctx.src spec.addr) = some spec.addrVal
  /-- reading `spec.width` bytes at `effectiveAddr spec.addrVal spec.offset` yields `spec.value` -/
  loaded :
    loadWord 64 site.state.mem spec.width.bytes (effectiveAddr spec.addrVal spec.offset) =
      some spec.value

/-- A load puts the word it reads in the destination. -/
public theorem load_runs {site : PatSite} {spec : LoadSpec} (ready : LoadReady site spec) :
    ∃ next, StraightPatOut site spec.code spec.value next := by
  have selected := ready.selected
  simp only [selectLoad, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    spec.code =
      ((toReg .r11 (site.ctx.src spec.addr)).code ++
          [loadInstr spec.width (resultReg site.dst)
              { base := (toReg .r11 (site.ctx.src spec.addr)).reg, disp := spec.offset }]) ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, ready.dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  obtain ⟨loaded, k1, held⟩ := KRun.ofToReg .r11 (by decide) (site.ctx.src spec.addr) ready.addrHeld
  have defined : ∀ a, loaded.undef a = false := k1.writes.defined ready.body.defined
  have mem1 : loaded.mem = site.state.mem := k1.writes.mem_eq
  have machLoad :
    loaded.load spec.width.bytes
        { base := (toReg .r11 (site.ctx.src spec.addr)).reg, disp := spec.offset } =
      some spec.value := by
    have hload := ready.loaded
    simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at hload
    simp [MachState.load, MachState.loadAt, MachState.addr, held, mem1, hload, MachState.anyUndef,
      defined]
  have k2 :=
    KRun.setReg (state := loaded)
      { instr :=
          loadInstr spec.width (resultReg site.dst)
            { base := (toReg .r11 (site.ctx.src spec.addr)).reg, disp := spec.offset }
        reg := resultReg site.dst
        val := spec.value
        flags := loaded.flags } (by cases h : spec.width <;> simp [loadInstr, keepsRsp, resNotRsp])
      (by
        cases h : spec.width <;>
          · simp only [h, Width.bytes] at machLoad
            simp [loadInstr, execPlain, machLoad]
            rfl)
  have k := k1.append k2
  rw [hcode]
  exact
    finish_runs
      ⟨ready.body, dstOk,
        ⟨k.keeps,
          ⟨_,
            ⟨k.ran,
              patDone_of site k.writes
                (fun r hr => by
                  rcases List.mem_cons.mp hr with rfl | hr
                  · exact .inr (.inl rfl)
                  · rw [List.mem_singleton.mp hr]
                    exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr))
                (fun e => dstOk_ne_rsp dstOk _ e rfl),
              by simp [MachState.setReg]⟩⟩,
          resOk⟩⟩

/-- Parameters of a store pattern. This is data. -/
public structure StoreSpec where
  /-- selection context -/
  ctx : SelCtx
  /-- stack pointer in the body of the frame -/
  base : BitVec 64
  /-- entry machine state -/
  state : MachState
  /-- memory store width -/
  width : Width
  /-- base address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- byte offset added to `addr` -/
  offset : Nat
  /-- stored value operand -/
  src : Lin.Operand (Loc Reg)
  /-- selected instruction sequence -/
  code : List Instr
  /-- base address word at entry -/
  addrVal : BitVec 64
  /-- stored word at entry -/
  value : BitVec 64
  /-- resulting memory after the store -/
  mem : Memory

/-- Preconditions for `store_runs`. This is proof-only evidence. -/
public structure StoreReady (spec : StoreSpec) : Prop where
  /-- `selectStore` produced `spec.code` -/
  selected :
    selectStore spec.ctx spec.width (spec.ctx.src spec.addr) spec.offset (spec.ctx.src spec.src) =
      .ok spec.code
  /-- `spec.state` lies in the body of the frame -/
  body : target.InBody spec.base spec.ctx.frame.stackBytes spec.state
  /-- `spec.addr` is an accepted operand -/
  addrOk : target.OperandOk spec.ctx.frame spec.addr
  /-- `spec.src` is an accepted operand -/
  srcOk : target.OperandOk spec.ctx.frame spec.src
  /-- `spec.addr` holds `spec.addrVal` in `spec.state` -/
  addrHeld : target.srcValue spec.state (spec.ctx.src spec.addr) = some spec.addrVal
  /-- `spec.src` holds `spec.value` in `spec.state` -/
  srcHeld : target.srcValue spec.state (spec.ctx.src spec.src) = some spec.value
  /-- storing `spec.value` yields `spec.mem` -/
  stored :
    storeWord spec.state.mem spec.width.bytes (effectiveAddr spec.addrVal spec.offset) spec.value =
      some spec.mem

/-- Evidence that a store pattern runs straight from `state` to `next`, updates memory to `mem`,
keeps all bytes defined, and writes only scratch registers. This is proof-only evidence. -/
public structure StorePatOut (code : List Instr) (state : MachState) (mem : Memory)
    (next : MachState) : Prop where
  /-- `code` runs as straight-line code from `state` to `next` -/
  straight : target.Straight code state next
  /-- memory in `next` equals `mem` -/
  memEq : next.mem = mem
  /-- every byte in `next` is defined -/
  defined : ∀ a, next.undef a = false
  /-- only scratch registers are modified -/
  regWrites : ∃ regs : List Reg, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ scratchRegs

/-- A store writes the memory as Lin's store does, and changes only scratch registers. -/
public theorem store_runs {spec : StoreSpec} (ready : StoreReady spec) :
    ∃ next, StorePatOut spec.code spec.state spec.mem next := by
  have selected := ready.selected
  simp only [selectStore, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m1, k1, held1⟩ := KRun.ofToReg .r11 (by decide) (spec.ctx.src spec.addr) ready.addrHeld
  have srcKept :=
    (srcValue_kept k1.writes
          { defined := ready.body.defined
            notSrc := fun r e => by simpa using (src_reg_ok ready.srcOk r e).2.2
            notRsp := by decide }).trans
      ready.srcHeld
  obtain ⟨m2, k2, held2⟩ := KRun.ofToReg .r10 (by decide) (spec.ctx.src spec.src) srcKept
  have k12 := k1.append k2
  obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
  have held1' : m2.regs (toReg .r11 (spec.ctx.src spec.addr)).reg = some spec.addrVal :=
    (k2.writes.regs _ fun h => (toReg_ne ready.addrOk).2 (List.mem_singleton.mp h)).trans held1
  have mem2 : m2.mem = spec.state.mem := k12.writes.mem_eq
  have ew :
    effectiveAddr spec.addrVal spec.offset = (spec.addrVal.toNat + spec.offset) % 2 ^ 64 := by
    simp [effectiveAddr, BitVec.toNat_add]
  have wr2 :
    m2.mem.writable ((spec.addrVal.toNat + spec.offset) % 2 ^ 64) spec.width.bytes = true := by
    rw [mem2, ← ew]
    exact writable
  have st :
    m2.store spec.width.bytes
        { base := (toReg .r11 (spec.ctx.src spec.addr)).reg, disp := spec.offset } spec.value =
      some (stored m2 spec.width.bytes (effectiveAddr spec.addrVal spec.offset) spec.value) := by
    simp [MachState.store, MachState.addr, held1', storeAt_some spec.value wr2, ew]
  have k3 :=
    KRun.store (state := m2)
      { instr :=
          storeInstr spec.width
            { base := (toReg .r11 (spec.ctx.src spec.addr)).reg, disp := spec.offset }
            (toReg .r10 (spec.ctx.src spec.src)).reg
        count := spec.width.bytes
        addr := effectiveAddr spec.addrVal spec.offset
        val := spec.value } (show spec.width.bytes ≤ 8 by cases spec.width <;> decide)
      (by cases spec.width <;> simp [storeInstr, keepsRsp])
      (by
        cases h : spec.width <;>
          · simp only [h, Width.bytes] at st
            simp [storeInstr, execPlain, held2, st, Width.bytes])
  have all := k12.append k3
  have hcode :
    spec.code =
      (toReg .r11 (spec.ctx.src spec.addr)).code ++ (toReg .r10 (spec.ctx.src spec.src)).code ++
        [storeInstr spec.width
            { base := (toReg .r11 (spec.ctx.src spec.addr)).reg, disp := spec.offset }
            (toReg .r10 (spec.ctx.src spec.src)).reg] := by
    rw [← selected]
  rw [hcode]
  exact
    ⟨_,
      ⟨all.straight, by simp [mem2, hmemEq], all.writes.defined ready.body.defined,
        ⟨[.r11, .r10],
          ⟨k12.writes.regs, k12.writes.defRegs, k12.writes.world, k12.writes.exitStatus⟩, by
          simp [scratchRegs]⟩⟩⟩

/-! ## Conditional jumps -/

/-- The condition code of a Lin comparison holds on the flags of `cmp` exactly when it does. -/
public theorem cmp_flags (cmp : Lin.Cmp) (lhs rhs : BitVec 64) :
    (condOfCmp cmp).eval (AluOp.eval .cmp lhs rhs).flags = some (cmp.eval lhs rhs) := by
  have zero : (lhs - rhs == 0#64) = decide (lhs.toNat = rhs.toNat) := by
    have key : lhs - rhs = 0#64 ↔ lhs.toNat = rhs.toNat := by
      rw [BitVec.toNat_eq, BitVec.toNat_sub]
      simp
      omega
    by_cases h : lhs.toNat = rhs.toNat <;> simp_all
  cases cmp <;>
    simp [condOfCmp, Cond.eval, AluOp.eval, resultFlags, Lin.Cmp.eval, zero, BitVec.toNat_inj] <;>
    · apply Bool.eq_iff_iff.mpr
      simp [BitVec.toNat_eq]
      try omega

/-- Witness of a conditional jump pattern `code` splitting into a straight-line prefix `pre` and a
final branch instruction `branch` testing `holds` for target label `label`. This is data. -/
public structure BranchSplit where
  /-- straight-line instructions preceding the branch -/
  pre : List Instr
  /-- conditional branch instruction -/
  branch : Instr
  /-- branch condition evaluated on machine state -/
  holds : MachState → Option Bool
  /-- machine state after running `pre` -/
  next : MachState

/-- Evidence that `code` decomposes via `split` into a straight prefix and a branch taken when
`taken` holds, modifying only scratch registers. This is proof-only evidence. -/
public structure BranchPatOut (code : List Instr) (label : Nat) (state : MachState) (taken : Bool)
    (split : BranchSplit) : Prop where
  /-- `code` equals `split.pre ++ [split.branch]` -/
  codeEq : code = split.pre ++ [split.branch]
  /-- `split.branch` is a conditional branch on `split.holds` to `label` -/
  ctlEq : ctlOf split.branch = .branch split.holds label
  /-- `split.pre` runs straight from `state` to `split.next` -/
  straight : target.Straight split.pre state split.next
  /-- `split.holds` evaluates to `taken` in `split.next` -/
  holdsEq : split.holds split.next = some taken
  /-- only scratch registers are modified and memory is unchanged -/
  writesOk : ∃ regs : List Reg, target.Writes regs [] state split.next ∧ ∀ r ∈ regs, r ∈ scratchRegs

/-- Preconditions for `jnz_runs`. This is proof-only evidence. -/
public structure JnzReady (ctx : SelCtx) (base : BitVec 64) (state : MachState) (loc : Loc Reg)
    (value : BitVec 64) : Prop where
  /-- `state` lies in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- `loc` is an accepted location -/
  locOk : target.LocOk ctx.frame loc
  /-- `loc`'s spot holds `value` in `state` -/
  held : target.spotValue state (ctx.spot loc) = some value

/-- A conditional jump on a register or frame word ends in a branch taken when it is nonzero. -/
public theorem jnz_runs {ctx : SelCtx} {base value : BitVec 64} {state : MachState} {loc : Loc Reg}
    (label : Nat) (ready : JnzReady ctx base state loc value) :
    ∃ split : BranchSplit,
      BranchPatOut (kit.jnz (.loc (ctx.spot loc)) label) label state (value != 0) split := by
  obtain ⟨m, k1, regHeld⟩ := KRun.ofToReg .r11 (by decide) (.loc (ctx.spot loc)) ready.held
  let r := (toReg .r11 (.loc (ctx.spot loc))).reg
  have k :=
    k1.append
      (KRun.flags (.testRR r r) (state := m) (fl := resultFlags value false false)
        (by simp [keepsRsp]) (by simp [execPlain, r, regHeld]))
  exact
    ⟨⟨_, .jcc .ne label, _, _⟩,
      ⟨by simp [kit, r], rfl, k.straight, by simp [resultFlags, bne],
        ⟨[.r11], by simpa using k.writes, by simp [scratchRegs]⟩⟩⟩

/-- Parameters of a compare-and-jump pattern. This is data. -/
public structure JcmpSpec where
  /-- selection context -/
  ctx : SelCtx
  /-- stack pointer in the body of the frame -/
  base : BitVec 64
  /-- entry machine state -/
  state : MachState
  /-- comparison kind -/
  cmp : Lin.Cmp
  /-- left operand -/
  lhs : Lin.Operand (Loc Reg)
  /-- right operand -/
  rhs : Lin.Operand (Loc Reg)
  /-- branch target label -/
  label : Nat
  /-- left operand word at entry -/
  x : BitVec 64
  /-- right operand word at entry -/
  y : BitVec 64

/-- Preconditions for `jcmp_runs`. This is proof-only evidence. -/
public structure JcmpReady (spec : JcmpSpec) : Prop where
  /-- `spec.state` lies in the body of the frame -/
  body : target.InBody spec.base spec.ctx.frame.stackBytes spec.state
  /-- `spec.lhs` is an accepted operand -/
  lhsOk : target.OperandOk spec.ctx.frame spec.lhs
  /-- `spec.rhs` is an accepted operand -/
  rhsOk : target.OperandOk spec.ctx.frame spec.rhs
  /-- `spec.lhs` holds `spec.x` in `spec.state` -/
  lhsHeld : target.srcValue spec.state (spec.ctx.src spec.lhs) = some spec.x
  /-- `spec.rhs` holds `spec.y` in `spec.state` -/
  rhsHeld : target.srcValue spec.state (spec.ctx.src spec.rhs) = some spec.y

/-- A comparison and jump ends in a branch taken when the comparison holds. -/
public theorem jcmp_runs {spec : JcmpSpec} (ready : JcmpReady spec) :
    ∃ split : BranchSplit,
      BranchPatOut (kit.jcmp spec.cmp (spec.ctx.src spec.lhs) (spec.ctx.src spec.rhs) spec.label)
        spec.label spec.state (spec.cmp.eval spec.x spec.y) split := by
  obtain ⟨mid, ops⟩ :=
    run_operands
      { defined := ready.body.defined
        lhsHeld := ready.lhsHeld
        rhsHeld := ready.rhsHeld
        notScratch := fun r e =>
          e.elim (fun e => (src_reg_ok ready.lhsOk r e).2)
            (fun e => (src_reg_ok ready.rhsOk r e).2) }
  let lr := (toReg .r11 (spec.ctx.src spec.lhs)).reg
  let ro := (toAluSrc .r10 (spec.ctx.src spec.rhs)).operand
  have k :=
    KRun.append ⟨by simp [toReg_keepsRsp, toAluSrc_keepsRsp], ops.ran, ops.writes⟩
      (KRun.flags (aluInstr .cmp lr ro) (state := mid) (fl := (AluOp.eval .cmp spec.x spec.y).flags)
        (by cases ro <;> simp [aluInstr, keepsRsp, lr, (toReg_ne ready.lhsOk).1])
        (by
          rw [exec_aluInstr ⟨.cmp, lr, ro⟩ mid.rip ⟨ops.lhsReg, ops.rhsOp⟩]
          rfl))
  exact
    ⟨⟨_, .jcc (condOfCmp spec.cmp) spec.label, _, _⟩,
      ⟨by simp [kit, lr, ro, List.append_assoc], rfl, k.straight, cmp_flags spec.cmp spec.x spec.y,
        ⟨[.r11, .r10], by simpa using k.writes, by simp [scratchRegs]⟩⟩⟩

end Millipede.X64.Sel
