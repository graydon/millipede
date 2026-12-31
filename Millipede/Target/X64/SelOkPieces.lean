module

public import Millipede.Target.X64.SelOkRun
public import Millipede.Backend.SelMoves

/-!
# x86-64's operand loaders, pattern finish combinators, memory accesses, and jumps

This module builds the reusable Hoare building blocks for x86-64 instruction selection on top of
`SelOkRun`:

- `hoare_toReg`, `hoare_toAluSrc`, `hoare_operands`, and `hoare_regPair` load operands into
  scratch registers `r11` and `r10`.
- `patDone_mk`, `finish_straight`, `finish_scratch`, `finish_load`, and `finish_store` complete
  straight-line value, load, and store patterns into `SelTarget.StraightBin` and `StorePatOut`.
- `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs`, and `jcmp_runs` discharge the
  corresponding fields of `SelTarget.Patterns`, and `StepAt`/`StepAtReady` package the common
  placed-instruction entry site shared by `ret_step`, `call_step`, `ccall_step`, and `trap_step`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes codeAddr StraightBin)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-! ## Target-generic pattern aliases and operand predicates -/

/-- An x86-64 selection pattern site, instantiating `SelTarget.PatSite`. -/
public abbrev PatSite :=
  target.PatSite

/-- The operands and entry words of an x86-64 binary pattern, instantiating `SelTarget.BinInputs`. -/
public abbrev BinInputs :=
  target.BinInputs

/-- Both operands of a binary pattern are well-formed and hold their words at `site`. -/
public abbrev BinOperands (site : PatSite) (inputs : BinInputs) : Prop :=
  SelTarget.BinOperands site inputs

/-- A binary pattern at `site` runs to a final state meeting `SelTarget.BinOutcome`. -/
public abbrev BinDoneSite (site : PatSite) (code : List Instr) (value : BitVec 64) : Prop :=
  SelTarget.BinDoneSite site code value

/-- Common site preconditions for straight-line patterns writing `site.dst`. This is proof-only
evidence. -/
public structure PatReady (site : PatSite) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is an accepted destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- `site.dst` is not the scratch register `r10` -/
  notR10 : site.dst ≠ .reg .r10

/-- Combined site and two-operand preconditions shared by binary and indexed patterns. This is
proof-only evidence. -/
public structure PatBinReady (site : PatSite) (inputs : BinInputs) : Prop where
  /-- site frame body and destination spot are valid -/
  siteOk : PatReady site
  /-- both source operands are well-formed and hold their entry words -/
  operands : BinOperands site inputs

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

/-- Builds `PatReady` from a frame body invariant and an accepted Lin location `dst`. -/
public theorem PatReady.ofLoc {site : PatSite} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst)
    (body : target.InBody site.base site.ctx.frame.stackBytes site.state)
    (locOk : target.LocOk site.ctx.frame dst) : PatReady site := by
  refine ⟨body, ?_, ?_⟩
  · rw [dstEq]
    exact dstOk_spot locOk
  · rw [dstEq]
    cases dst with
    | reg r => exact fun h => (allocatable_ne locOk).2.1 (Backend.Spot.reg.inj h)
    | stack _ => exact fun h => nomatch h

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

/-- Unpacks `disp ctx offset >>= fun d => k d = .ok v` into `k (offset : Int) = .ok v`. -/
public theorem disp_bind_ok {α : Type} {ctx : SelCtx} {offset : Nat} {k : Int → Except String α}
    {v : α} (h : (disp ctx offset >>= k) = .ok v) : k (offset : Int) = .ok v := by
  by_cases hlt : offset < 2147483648 <;> simp_all [disp, bind, Except.bind, Backend.SelCtx.refuse]

/-- The register `resultReg` names for an accepted spot is not `rsp`, and is `r11` or the spot's. -/
public theorem resultReg_ok {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    resultReg dst ≠ .rsp ∧ (resultReg dst = .r11 ∨ dst = .reg (resultReg dst)) := by
  cases dst with
  | reg d => exact ⟨dstOk_ne_rsp ok d rfl, .inr rfl⟩
  | slot => exact ⟨(by decide : Reg.r11 ≠ .rsp), .inl rfl⟩

/-- Both `r11` and `r10` belong to `scratchRegs`. -/
private theorem scratch_r11_r10 : ∀ r ∈ ([.r11, .r10] : List Reg), r ∈ scratchRegs := by decide

/-! ## `SpFrameStep` bracket algebra and single-instruction helpers -/

/-- Evidence that one plain instruction steps within an `SpFrame`, preserving the stack-pointer
window and writing only the frame's registers and words. This is proof-only evidence. -/
public structure SingleSpStep (instr : Instr) (frame : SpFrame Reg) (state next : MachState) :
    Prop where
  /-- `instr` is a plain non-control instruction -/
  plain : ctlOf instr = .plain
  /-- `execPlain` steps `state` to `next` -/
  step : execPlain state state.rip instr = some next
  /-- `rsp` lies in `frame` before the instruction -/
  spBefore : target.SpIn frame.lo frame.hi state
  /-- `rsp` lies in `frame` after the instruction -/
  spAfter : target.SpIn frame.lo frame.hi next
  /-- register and memory writes stay within `frame` -/
  writes : target.Writes frame.regs frame.words state next

/-- Lifts one plain instruction step into `SpRun`. Wraps the single step in `RunsIn.cons` and
`RunsIn.nil` via `exec_eq`. -/
public theorem spRun_plain {instr : Instr} {frame : SpFrame Reg} {state next : MachState}
    (h : SingleSpStep instr frame state next) : SpRun target [instr] frame state next :=
  ⟨.cons instr ([] : List Instr) state next next h.spBefore h.plain ((exec_eq _ _).trans h.step)
      (.nil _ h.spAfter),
    h.writes⟩

/-- Composes two adjacent `SpRun`s and widens the joined footprint into `f`. Chains
`SpRun.append` with `SpRun.weaken`. -/
public theorem SpRun.seqWiden {c1 c2 : List Instr} {f1 f2 f : SpFrame Reg} {s m e : MachState}
    (r1 : SpRun target c1 f1 s m) (r2 : SpRun target c2 f2 m e) (sub : (f1.join f2).Sub f) :
    SpRun target (c1 ++ c2) f s e :=
  (r1.append r2).weaken sub

/-- Preconditions for `loadAt_writes` showing all bytes are defined and address `a` is disjoint
from `words`. This is proof-only evidence. -/
public structure LoadAtApart (words : List Nat) (state : MachState) (a : Nat) : Prop where
  /-- every byte in `state` is defined -/
  defined : ∀ b, state.undef b = false
  /-- every 8-byte word in `words` is disjoint from `[a, a + 8)` -/
  apart : ∀ w ∈ words, w + 8 ≤ a ∨ a + 8 ≤ w

/-- A load apart from the words a run writes, with all bytes defined, reads what it read before.
Applies `MachState.loadAt_congr` using `writes.regions`, `writes.bytes`, and `writes.defined`. -/
public theorem loadAt_writes {regs : List Reg} {words : List Nat} {state next : MachState} {a : Nat}
    (writes : target.Writes regs words state next) (h : LoadAtApart words state a) :
    next.loadAt 8 a = state.loadAt 8 a :=
  MachState.loadAt_congr writes.regions
    (fun _ _ =>
      writes.bytes _ fun w hw => by
        have hdisj := h.apart w hw
        have hwb : target.wordBytes = 8 := rfl
        rw [hwb]
        omega)
    (fun i _ => (writes.defined h.defined (a + i)).trans (h.defined (a + i)).symm)

/-- Lifts one pure non-store instruction step into `StraightRun`. Delegates to
`StraightRun.of_straight` after rewriting `codeWrites_singleton` and `straightExec`. -/
public theorem StraightRun.of_plain1 {instr : Instr} {rs : List Reg} {src dst : MachState}
    (hw : pureWrites instr = some rs) (hexec : execPlain src src.rip instr = some dst) :
    StraightRun target [instr] (.ofRegs rs) src dst :=
  StraightRun.of_straight (code := [instr]) (by rwa [codeWrites_singleton])
    (by simp [straightExec, hexec])

/-- Lifts an existential single-instruction pure step into `StraightRun` and its postcondition.
Unpacks the witness and applies `StraightRun.of_plain1`. -/
public theorem StraightRun.of_plain1_post {instr : Instr} {rs : List Reg} {src : MachState}
    {post : MachState → Prop} (hw : pureWrites instr = some rs)
    (heval : ∃ dst, execPlain src src.rip instr = some dst ∧ post dst) :
    ∃ dst, StraightRun target [instr] (.ofRegs rs) src dst ∧ post dst :=
  let ⟨dst, hex, hp⟩ := heval
  ⟨dst, StraightRun.of_plain1 hw hex, hp⟩

/-! ## Hoare rules for loading operands -/

/-- The word an ALU operand holds. -/
public def AluSrc.value (regs : Reg → Option (BitVec 64)) : AluSrc → Option (BitVec 64)
  | .reg r => regs r
  | .imm value => some (BitVec.ofInt 64 value)

/-- Evidence that destination register `dst` and ALU operand `operand` hold `lhs` and `rhs` in
machine state `s`. This is proof-only evidence. -/
public structure AluOperandsHeld (dst : Reg) (operand : AluSrc) (s : MachState)
    (lhs rhs : BitVec 64) : Prop where
  /-- destination register `dst` holds `lhs` -/
  lhsHeld : s.regs dst = some lhs
  /-- ALU source `operand` evaluates to `rhs` -/
  rhsHeld : operand.value s.regs = some rhs

/-- `execPlain` on `aluInstr op dst operand` evaluates `op.eval lhs rhs`. -/
public theorem execPlain_aluInstr {op : AluOp} {dst : Reg} {operand : AluSrc} {s : MachState}
    {lhs rhs : BitVec 64} (held : AluOperandsHeld dst operand s lhs rhs) :
    execPlain s s.rip (aluInstr op dst operand) =
      some
        {
          (match (op.eval lhs rhs).value with
          | some v => s.setReg dst v
          | none => s) with
          flags := (op.eval lhs rhs).flags, rip := s.rip } := by
  have hl := held.lhsHeld
  have hr := held.rhsHeld
  cases operand <;> simp only [AluSrc.value, Option.some.injEq] at hr <;> (try subst hr) <;>
    simp only [aluInstr, execPlain, Option.bind_eq_bind, Option.bind_some, Option.pure_def, *] <;>
    rfl

/-- `pureWrites` accepts `aluInstr op dst operand` whenever `dst ≠ rsp`. -/
public theorem pureWrites_aluInstr {op : AluOp} {dst : Reg} {operand : AluSrc} (ne : dst ≠ .rsp) :
    pureWrites (aluInstr op dst operand) = some (if op == .cmp then [] else [dst]) := by
  cases operand <;> simp [aluInstr, pureWrites, ne]

/-- Bringing a source into a register other than `rsp` satisfies `StraightHoare`, writing only
`scratch`. -/
public theorem hoare_toReg (scratch : Reg) (notRsp : scratch ≠ .rsp) (src : Src)
    {value : BitVec 64} :
    StraightHoare target (toReg scratch src).code (.reg scratch)
      (fun s => target.srcValue s src = some value)
      (fun s => s.regs (toReg scratch src).reg = some value) := by
  rcases src with (r | offset) | imm
  · exact fun state held =>
      ⟨state,
        (StraightRun.refl target state).mono
          ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
        held⟩
  all_goals exact hoare_moveTo_reg scratch notRsp _

/-- Preparing an ALU operand in `scratch ≠ rsp` satisfies `StraightHoare`, writing only `scratch`. -/
public theorem hoare_toAluSrc (scratch : Reg) (notRsp : scratch ≠ .rsp) (src : Src)
    {value : BitVec 64} :
    StraightHoare target (toAluSrc scratch src).code (.reg scratch)
      (fun s => target.srcValue s src = some value)
      (fun s => (toAluSrc scratch src).operand.value s.regs = some value) := by
  rcases src with (r | offset) | imm
  · exact fun state held =>
      ⟨state,
        (StraightRun.refl target state).mono
          ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
        held⟩
  · exact hoare_toReg scratch notRsp (.loc (.slot offset))
  · cases h : imm32Of imm with
    | some i =>
      simp only [toAluSrc, h]
      refine fun state held =>
        ⟨state,
          (StraightRun.refl target state).mono
            ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
          ?_⟩
      cases (Option.some.inj held : BitVec.ofNat 64 imm = value)
      simp only [AluSrc.value, Option.some.injEq]
      simp only [imm32Of, Backend.wordOf] at h
      apply BitVec.eq_of_toNat_eq
      by_cases s : imm % 2 ^ 64 < 2 ^ 31 <;> by_cases l : 2 ^ 64 - 2 ^ 31 ≤ imm % 2 ^ 64 <;>
        simp_all [BitVec.toNat_ofInt] <;>
        omega
    | none =>
      simp only [toAluSrc, h]
      exact
        StraightHoare.of_straight (code := [.movRI scratch (wordOf imm)]) (rs := [scratch])
          (by simp [pureWrites, notRsp]) fun _ held => by
          cases (Option.some.inj held : BitVec.ofNat 64 imm = value)
          simp [straightExec, execPlain, AluSrc.value, MachState.setReg, ofNat_wordOf]

/-- Loads `inputs.lhs` via `toReg .r11` and `inputs.rhs` via `toAluSrc .r10` (`asAlu = true`) or
`toReg .r10` (`asAlu = false`), preserving `inputs.lhs` across the second load. -/
private theorem hoare_binPair {site : PatSite} {inputs : BinInputs} (asAlu : Bool)
    (defined : ∀ a, site.state.undef a = false) (ops : BinOperands site inputs) :
    ∃ m,
      StraightRun target
          ((toReg .r11 (site.ctx.src inputs.lhs)).code ++
            if asAlu then (toAluSrc .r10 (site.ctx.src inputs.rhs)).code
            else (toReg .r10 (site.ctx.src inputs.rhs)).code)
          (.ofRegs [.r11, .r10]) site.state m ∧
        (m.regs (toReg .r11 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal ∧
          if asAlu then
            (toAluSrc .r10 (site.ctx.src inputs.rhs)).operand.value m.regs = some inputs.rhsVal
          else m.regs (toReg .r10 (site.ctx.src inputs.rhs)).reg = some inputs.rhsVal) := by
  obtain ⟨m1, r1, hx1⟩ :=
    hoare_toReg .r11 (by decide) (site.ctx.src inputs.lhs) site.state ops.lhsHeld
  have hr1 : target.srcValue m1 (site.ctx.src inputs.rhs) = some inputs.rhsVal :=
    (r1.srcValue_kept _ defined fun r e hm =>
          (src_reg_ok ops.rhsOk r e).2.2 (List.mem_singleton.mp hm)).trans
      ops.rhsHeld
  cases asAlu
  · obtain ⟨m2, r2, hy2⟩ := hoare_toReg .r10 (by decide) (site.ctx.src inputs.rhs) m1 hr1
    exact ⟨m2, r1.append r2, (keptReg r2 _ (toReg_ne ops.lhsOk).2).trans hx1, hy2⟩
  · obtain ⟨m2, r2, hy2⟩ := hoare_toAluSrc .r10 (by decide) (site.ctx.src inputs.rhs) m1 hr1
    exact ⟨m2, r1.append r2, (keptReg r2 _ (toReg_ne ops.lhsOk).2).trans hx1, hy2⟩

/-- Loading `inputs.lhs` into `r11` and `inputs.rhs` as an ALU operand into `r10` writes only
`r11` and `r10`. -/
public theorem hoare_operands {site : PatSite} {inputs : BinInputs}
    (defined : ∀ a, site.state.undef a = false) (ops : BinOperands site inputs) :
    ∃ m,
      StraightRun target
          ((toReg .r11 (site.ctx.src inputs.lhs)).code ++
            (toAluSrc .r10 (site.ctx.src inputs.rhs)).code)
          (.ofRegs [.r11, .r10]) site.state m ∧
        (m.regs (toReg .r11 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal ∧
          (toAluSrc .r10 (site.ctx.src inputs.rhs)).operand.value m.regs = some inputs.rhsVal) :=
  hoare_binPair true defined ops

/-- Loading `inputs.lhs` and `inputs.rhs` into registers using `r11` and `r10` writes only `r11`
and `r10`. -/
public theorem hoare_regPair {site : PatSite} {inputs : BinInputs}
    (defined : ∀ a, site.state.undef a = false) (ops : BinOperands site inputs) :
    ∃ m,
      StraightRun target
          ((toReg .r11 (site.ctx.src inputs.lhs)).code ++
            (toReg .r10 (site.ctx.src inputs.rhs)).code)
          (.ofRegs [.r11, .r10]) site.state m ∧
        (m.regs (toReg .r11 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal ∧
          m.regs (toReg .r10 (site.ctx.src inputs.rhs)).reg = some inputs.rhsVal) :=
  hoare_binPair false defined ops

/-! ## Pattern completion combinators -/

/-- Evidence that every register and frame word in `fp` is allowed to be written by a pattern at
`site` reaching `mid`. This is proof-only evidence. -/
public structure PatDoneAllow (site : PatSite) (fp : SelFootprint Reg) (mid : MachState) :
    Prop where
  /-- `rsp` is not in the register footprint -/
  noSp : Reg.rsp ∉ fp.regs
  /-- every modified register is scratch, destination, dead caller-saved, or restored -/
  regs :
    ∀ r ∈ fp.regs,
      r = .r10 ∨
        r = .r11 ∨
        site.dst = .reg r ∨
        (site.ctx.keeps site.pc site.dst r = false ∧ r ∉ calleeSaved) ∨
        mid.regs r = site.state.regs r
  /-- every modified memory word is allowed by `WordOk` -/
  words : ∀ w ∈ fp.words, target.WordOk site.ctx.frame site.base site.dst w

/-- Code that writes scratch registers, the destination's, dead caller-saved or restored registers,
and allowed frame words writes as `PatDone` allows. -/
public theorem patDone_mk {site : PatSite} {mid : MachState} {fp : SelFootprint Reg}
    (writes : target.Writes fp.regs fp.words site.state mid) (allow : PatDoneAllow site fp mid) :
    target.PatDone site.ctx site.pc site.base site.dst site.state mid := by
  refine ⟨fp.regs, fp.words, writes, allow.noSp, fun r hr => ?_, allow.words⟩
  rcases allow.regs r hr with rfl | rfl | heq | ⟨keep, callee⟩ | same
  · exact .inr (.inl r10_r11_scratch.1)
  · exact .inr (.inl r10_r11_scratch.2)
  · rw [heq]
    exact .inl (List.mem_singleton_self _)
  · unfold Backend.SelCtx.keeps at keep
    cases h : site.ctx.live.liveAfterAt site.pc (site.ctx.regNum r)
    · exact .inr (.inr (.inr (.inl ⟨h, callee⟩)))
    · cases hdst : site.dst <;> simp [hdst, Backend.Spot.isReg, h] at keep
      subst keep
      exact .inl (List.mem_singleton_self _)
  · exact .inr (.inr (.inr (.inr same)))

/-- Preconditions for `finish_straight` appending `moveTo site.dst (.loc (.reg res))`. This is
proof-only evidence. -/
public structure FinishReady (site : PatSite) (pre : List Instr) (res : Reg) (value : BitVec 64)
    (start mid : MachState) : Prop where
  /-- `site` has a valid frame body and destination spot -/
  siteOk : PatReady site
  /-- `pre` runs straight from `start` to `mid` -/
  straight : target.Straight pre start mid
  /-- `mid` satisfies `PatDone` from `site.state` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state mid
  /-- `res` holds `value` in `mid` -/
  held : mid.regs res = some value
  /-- `res` is either `r11` or the destination register -/
  resOk : res = .r11 ∨ site.dst = .reg res

/-- Outcome of `finish_straight` running from `start` to `next`. This is proof-only evidence. -/
public structure PatFinishOut (site : PatSite) (code : List Instr) (value : BitVec 64)
    (start next : MachState) : Prop where
  /-- `code` runs straight from `start` to `next` -/
  straight : target.Straight code start next
  /-- `site.dst` holds `value` in `next` -/
  valueHeld : target.spotValue next site.dst = some value
  /-- only allowed registers and frame words changed since `site.state` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state next

/-- Appends `moveTo site.dst (.loc (.reg res))` onto a straight-line prefix from `start` to `mid`
that satisfies `PatDone` from `site.state` and leaves `value` in `res`. -/
public theorem finish_straight {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64}
    {start mid : MachState} (ready : FinishReady site pre res value start mid) :
    ∃ next, PatFinishOut site (pre ++ moveTo site.dst (.loc (.reg res))) value start next := by
  have dstOk := ready.siteOk.dstOk
  obtain ⟨regs, words, hpd⟩ := ready.patDone
  obtain ⟨writes, noSp, hok⟩ := hpd
  obtain ⟨regOk, wordOk⟩ := hok
  have body' :=
    SelTarget.InBody.of_writes ready.siteOk.body ⟨regs, words, writes, writes.regs _ noSp⟩
  have srcScratch :
    ∀ r,
      (Lin.Operand.loc (.reg res) : Src) = .loc (.reg r) →
        r ∈ target.kit.conv.scratch → r = target.kit.temp ∨ r = target.kit.moveScratch := by
    rintro r ⟨⟩ hr
    rcases ready.resOk with rfl | hdst
    · exact .inr rfl
    · rw [hdst] at dstOk
      rcases (dstOk : res ∈ regConv.allocatable ∨ res = .r10) with ha | rfl
      · have hne := allocatable_ne ha
        have hr' : res ∈ ([.r10, .r11] : List Reg) := hr
        simp [hne.2.1, hne.2.2] at hr'
      · exact .inl rfl
  obtain ⟨next, stFin, hrest⟩ :=
    moveTo_runs site.base site.ctx.frame.stackBytes mid site.dst (.loc (.reg res)) value body' dstOk
      srcScratch ready.held
  obtain ⟨valHeld, regs', hrest2⟩ := hrest
  obtain ⟨writes', which⟩ := hrest2
  refine
    ⟨next, ready.straight.append stFin, valHeld, regs ++ regs',
      words ++ target.spotWords site.base site.dst, writes.trans writes', fun hm =>
      (List.mem_append.mp hm).elim noSp fun hm => ?_, fun r hr => ?_, fun w hw =>
      (List.mem_append.mp hw).elim (wordOk w) .inl⟩
  · rcases which _ hm with hs | ⟨hs, -⟩ | ⟨hs, -⟩
    · cases hdst : site.dst with
      | reg d =>
        rw [hdst] at hs
        exact dstOk_ne_rsp dstOk d hdst (List.mem_singleton.mp hs).symm
      | slot _ => simp [hdst, SelTarget.spotRegs] at hs
    · cases hs
    · revert hs
      decide
  · by_cases e : r ∈ regs'
    · rcases which r e with hdst | ⟨rfl, _⟩ | ⟨hs, _⟩
      · exact .inl hdst
      · exact .inr (.inl r10_r11_scratch.2)
      · exact .inr (.inl hs)
    · exact
        (regOk r ((List.mem_append.mp hr).resolve_right e)).imp_right
          (·.imp_right (·.imp_right (·.imp_right ((writes'.regs r e).trans ·))))

/-- Preconditions for `finish_scratch` completing a scratch/destination-only `StraightRun`. This is
a mix: `regs` and `mid` are data, and the remaining fields are proofs. -/
public structure FinishScratchReady (site : PatSite) (pre : List Instr) (res : Reg)
    (value : BitVec 64) where
  /-- register footprint of `pre` -/
  regs : List Reg
  /-- intermediate state reached after `pre` -/
  mid : MachState
  /-- `site` has a valid frame body and destination spot -/
  siteOk : PatReady site
  /-- `pre` runs straight writing only `regs` -/
  run : StraightRun target pre (.ofRegs regs) site.state mid
  /-- every modified register is scratch or the destination register -/
  regsOk : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ site.dst = .reg r
  /-- `res` holds `value` in `mid` -/
  held : mid.regs res = some value
  /-- `res` is either `r11` or the destination register -/
  resOk : res = .r11 ∨ site.dst = .reg res

/-- Appends `moveTo site.dst (.loc (.reg res))` onto a scratch/destination-only `StraightRun`
from `site.state` to `mid` leaving `value` in `res`, producing `StraightBin`. -/
public theorem finish_scratch {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64}
    (ready : FinishScratchReady site pre res value) :
    ∃ next, StraightBin site (pre ++ moveTo site.dst (.loc (.reg res))) value next := by
  obtain ⟨next, out⟩ :=
    finish_straight
      ⟨ready.siteOk, ready.run.straight,
        patDone_mk ready.run.writes
          ⟨fun h => by
            rcases ready.regsOk .rsp h with e | e | e
            · cases e
            · cases e
            · exact dstOk_ne_rsp ready.siteOk.dstOk _ e rfl, fun r hr =>
            (ready.regsOk r hr).imp_right (·.imp_right .inl), by simp [SelFootprint.ofRegs]⟩,
        ready.held, ready.resOk⟩
  exact ⟨next, ready.siteOk.body.sp, out.straight, out.valueHeld, out.patDone⟩

/-- Target memory access specification pairing access width, addressing mode, effective address, and
word value. This is data. -/
public structure MemAccess where
  /-- byte width of the memory operation -/
  width : Width
  /-- x86-64 addressing mode -/
  addrMem : Mem
  /-- effective byte address -/
  effAddr : Nat
  /-- word read from or written to memory -/
  value : BitVec 64

/-- Preconditions for `finish_load` appending `loadInstr` and the final move onto a `[r11, r10]`
prefix. This is a mix: `mid` is data, and the remaining fields are proofs. -/
public structure FinishLoadReady (site : PatSite) (pre : List Instr) (acc : MemAccess) where
  /-- intermediate state reached after `pre` -/
  mid : MachState
  /-- `site` has a valid frame body and destination spot -/
  siteOk : PatReady site
  /-- `pre` runs straight writing only `r11` and `r10` -/
  run : StraightRun target pre (.ofRegs [.r11, .r10]) site.state mid
  /-- `acc.addrMem` evaluates to `acc.effAddr` in `mid` -/
  addr : mid.addr acc.addrMem = some acc.effAddr
  /-- reading `acc.width` bytes at `acc.effAddr` in `site.state.mem` yields `acc.value` -/
  loaded : loadWord 64 site.state.mem acc.width.bytes acc.effAddr = some acc.value

/-- Appends `loadInstr acc.width (resultReg site.dst) acc.addrMem` and the final move onto a
`[r11, r10]` prefix leaving `acc.addrMem` at `acc.effAddr`. Shared by `load_runs` and
`loadIdx_runs`. -/
public theorem finish_load {site : PatSite} {pre : List Instr} {acc : MemAccess}
    (ready : FinishLoadReady site pre acc) :
    ∃ next,
      StraightBin site
        ((pre ++ [loadInstr acc.width (resultReg site.dst) acc.addrMem]) ++
          moveTo site.dst (.loc (.reg (resultReg site.dst))))
        acc.value next := by
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok ready.siteOk.dstOk
  have machLoad : ready.mid.load acc.width.bytes acc.addrMem = some acc.value := by
    have hmem : ready.mid.mem = site.state.mem := ready.run.writes.mem_eq
    have hdef : ∀ a, ready.mid.undef a = false := ready.run.writes.defined ready.siteOk.body.defined
    simp [MachState.load, MachState.loadAt, ready.addr, hmem, ready.loaded, MachState.anyUndef,
      hdef]
  let res : Reg := resultReg site.dst
  have rLoad :=
    StraightRun.of_plain1 (instr := loadInstr acc.width res acc.addrMem) (rs := [res]) (src :=
      ready.mid) (dst := { ready.mid.setReg res acc.value with rip := ready.mid.rip })
      (by cases acc.width <;> simp [pureWrites, loadInstr, res, resNotRsp])
      (by
        cases h : acc.width <;>
          · simp only [h, Width.bytes] at machLoad
            simp [loadInstr, execPlain, machLoad])
  exact
    finish_scratch
      ⟨[Reg.r11, Reg.r10] ++ [res], _, ready.siteOk, ready.run.append rLoad, fun r hr => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with (rfl | rfl) | rfl
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr), by simp [MachState.setReg, res], resOk⟩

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

/-- Preconditions for `finish_store` appending `storeInstr acc.width acc.addrMem valReg` onto a
`[r11, r10]` prefix. This is a mix: `mid` is data, and the remaining fields are proofs. -/
public structure FinishStoreReady (pre : List Instr) (state : MachState) (acc : MemAccess)
    (valReg : Reg) (mem : Memory) where
  /-- intermediate state reached after `pre` -/
  mid : MachState
  /-- no byte in `state` is undefined -/
  defined : ∀ a, state.undef a = false
  /-- `pre` runs straight writing only `r11` and `r10` -/
  run : StraightRun target pre (.ofRegs [.r11, .r10]) state mid
  /-- `acc.addrMem` evaluates to `acc.effAddr` in `mid` -/
  addr : mid.addr acc.addrMem = some acc.effAddr
  /-- `valReg` holds `acc.value` in `mid` -/
  val : mid.regs valReg = some acc.value
  /-- storing `acc.value` at `acc.effAddr` in `state.mem` yields `mem` -/
  stored : storeWord state.mem acc.width.bytes acc.effAddr acc.value = some mem

/-- Appends `storeInstr acc.width acc.addrMem valReg` onto a `[r11, r10]` prefix leaving
`acc.addrMem` at `acc.effAddr` and `valReg` holding `acc.value`. Shared by `store_runs` and
`storeIdx_runs`. -/
public theorem finish_store {pre : List Instr} {state : MachState} {acc : MemAccess} {valReg : Reg}
    {mem : Memory} (ready : FinishStoreReady pre state acc valReg mem) :
    ∃ next, StorePatOut (pre ++ [storeInstr acc.width acc.addrMem valReg]) state mem next := by
  obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
  have hmem : ready.mid.mem = state.mem := ready.run.writes.mem_eq
  have st :
    ready.mid.store acc.width.bytes acc.addrMem acc.value =
      some (stored ready.mid acc.width.bytes acc.effAddr acc.value) := by
    simp only [MachState.store, ready.addr, Option.bind_eq_bind, Option.bind_some]
    exact
      storeAt_some acc.value
        (by
          rw [hmem]
          exact writable)
  have rAll :=
    ready.run.append
      (StraightRun.store (instr := storeInstr acc.width acc.addrMem valReg) (count :=
        acc.width.bytes) (addr := acc.effAddr) (val := acc.value) (state := ready.mid)
        (by cases acc.width <;> rfl)
        (by
          cases h : acc.width <;>
            · simp only [h, Width.bytes] at st
              simp [storeInstr, execPlain, ready.val, st, Width.bytes]))
  exact
    ⟨_, rAll.straight, by simp [hmem, hmemEq], rAll.writes.defined ready.defined, [.r11, .r10],
      ⟨ready.run.writes.regs, ready.run.writes.defRegs, ready.run.writes.world,
        ready.run.writes.exitStatus⟩,
      scratch_r11_r10⟩

/-! ## Frame addresses, loads, stores, and conditional jumps -/

/-- The address of a frame word goes to the destination. -/
public theorem frameAddr_runs {site : PatSite} {total : Nat} {code : List Instr}
    (ready : PatReady site) (selected : selectFrameAddr site.ctx site.dst total = .ok code) :
    ∃ next, StraightBin site code (BitVec.ofNat 64 (site.base.toNat + total)) next := by
  have hok := disp_bind_ok selected
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok ready.dstOk
  let base64 : BitVec 64 := site.base
  have sp : site.state.regs .rsp = some base64 := ready.body.sp
  let res : Reg := resultReg site.dst
  have rLea :=
    StraightRun.of_plain1 (instr := .lea res { base := .rsp, disp := (total : Int) }) (rs := [res])
      (src := site.state) (dst :=
      { site.state.setReg res (BitVec.ofNat 64 (base64.toNat + total)) with rip := site.state.rip })
      (by simp [pureWrites, res, resNotRsp])
      (by
        simp only [execPlain, MachState.addr, sp, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
        rw [show
            BitVec.ofNat 64 (base64 + BitVec.ofInt 64 (total : Int)).toNat =
              BitVec.ofNat 64 (base64.toNat + total)
            from BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])])
  rw [← hok]
  exact
    finish_scratch
      ⟨[res], _, ready, rLea, fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr), by
        simp [MachState.setReg, res, base64]
        rfl, resOk⟩

/-- Data parameters for a base-plus-offset load pattern. This is data. -/
public structure LoadOp where
  /-- byte width of the load -/
  width : Width
  /-- base address operand -/
  addr : Lin.Operand (Loc Reg)
  /-- byte displacement -/
  offset : Nat
  /-- base address word -/
  addrVal : BitVec 64
  /-- loaded word -/
  value : BitVec 64
  /-- selected instruction sequence -/
  code : List Instr

/-- A load puts the word it reads in the destination. -/
public theorem load_runs {site : PatSite} {op : LoadOp} (ready : PatReady site)
    (selected :
      selectLoad site.ctx site.dst op.width (site.ctx.src op.addr) op.offset = .ok op.code)
    (addrHeld : target.srcValue site.state (site.ctx.src op.addr) = some op.addrVal)
    (loaded :
      loadWord 64 site.state.mem op.width.bytes (effectiveAddr op.addrVal op.offset) =
        some op.value) :
    ∃ next, StraightBin site op.code op.value next := by
  have hok := disp_bind_ok selected
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  obtain ⟨loadedSt, r1, held⟩ :=
    hoare_toReg .r11 (by decide) (site.ctx.src op.addr) site.state addrHeld
  rw [← hok]
  exact
    finish_load (acc :=
      ⟨op.width, { base := (toReg .r11 (site.ctx.src op.addr)).reg, disp := op.offset },
        effectiveAddr op.addrVal op.offset, op.value⟩)
      ⟨loadedSt, ready,
        r1.mono
          ⟨fun _ hr => List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)), fun _ h => nomatch h⟩,
        by simp [MachState.addr, held, effectiveAddr, BitVec.toNat_add, Nat.add_mod_mod], loaded⟩

/-- Data parameters for a base-plus-offset store pattern. This is data. -/
public structure StoreOp where
  /-- byte width of the store -/
  width : Width
  /-- byte displacement -/
  offset : Nat
  /-- selected instruction sequence -/
  code : List Instr
  /-- memory after the store -/
  mem : Memory

/-- Preconditions for a base-plus-offset store pattern at `site`. This is proof-only evidence. -/
public structure StoreReady (site : PatSite) (inputs : BinInputs) : Prop where
  /-- no byte in `site.state` is undefined -/
  defined : ∀ a, site.state.undef a = false
  /-- base address and value operands are valid and hold their words -/
  operands : BinOperands site inputs

/-- A store writes the memory as Lin's store does, and changes only scratch registers. -/
public theorem store_runs {site : PatSite} {inputs : BinInputs} {op : StoreOp}
    (ready : StoreReady site inputs)
    (selected :
      selectStore site.ctx op.width (site.ctx.src inputs.lhs) op.offset (site.ctx.src inputs.rhs) =
        .ok op.code)
    (stored :
      storeWord site.state.mem op.width.bytes (effectiveAddr inputs.lhsVal op.offset)
          inputs.rhsVal =
        some op.mem) :
    ∃ next, StorePatOut op.code site.state op.mem next := by
  have hok := disp_bind_ok selected
  simp only [pure, Except.pure, Except.ok.injEq] at hok
  obtain ⟨m2, r12, hvals⟩ := hoare_regPair ready.defined ready.operands
  let x64 : BitVec 64 := inputs.lhsVal
  have hlhs : m2.regs (toReg .r11 (site.ctx.src inputs.lhs)).reg = some x64 := hvals.1
  rw [← hok]
  exact
    finish_store (acc :=
      ⟨op.width, { base := (toReg .r11 (site.ctx.src inputs.lhs)).reg, disp := op.offset },
        effectiveAddr x64 op.offset, inputs.rhsVal⟩)
      ⟨m2, ready.defined, r12, by
        simp [MachState.addr, hlhs, effectiveAddr, BitVec.toNat_add, Nat.add_mod_mod], hvals.2,
        stored⟩

/-- The condition code of a Lin comparison holds on the flags of `cmp` exactly when it does. -/
public theorem cmp_flags (cmp : Lin.Cmp) (lhs rhs : BitVec 64) :
    (condOfCmp cmp).eval (AluOp.eval .cmp lhs rhs).flags = some (cmp.eval lhs rhs) := by
  have zero : (lhs - rhs == 0#64) = decide (lhs.toNat = rhs.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.toNat_eq, BitVec.toNat_sub]
    omega
  cases cmp <;>
    simp [condOfCmp, Cond.eval, AluOp.eval, resultFlags, Lin.Cmp.eval, zero, BitVec.toNat_inj] <;>
    · apply Bool.eq_iff_iff.mpr
      simp [BitVec.toNat_eq]
      try omega

/-- Witness of a conditional jump pattern `code` targeting `label`, taken iff `taken` holds and
writing only scratch registers. This is a mix: `pre`, `branch`, `holds`, and `next` are data, and
the remaining fields are proofs. -/
public structure BranchPatOut (code : List Instr) (label : Nat) (state : MachState)
    (taken : Bool) where
  /-- straight-line prefix preceding the branch -/
  pre : List Instr
  /-- final conditional branch instruction -/
  branch : Instr
  /-- branch condition evaluated on the post-prefix state -/
  holds : MachState → Option Bool
  /-- machine state reached after `pre` -/
  next : MachState
  /-- `code` equals `pre ++ [branch]` -/
  codeEq : code = pre ++ [branch]
  /-- `branch` is a conditional branch targeting `label` under `holds` -/
  ctl : ctlOf branch = .branch holds label
  /-- `pre` runs straight from `state` to `next` -/
  straight : target.Straight pre state next
  /-- the branch condition evaluates to `taken` in `next` -/
  holdsNext : holds next = some taken
  /-- only scratch registers are modified between `state` and `next` -/
  scratchWrites : ∃ regs, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ scratchRegs

/-- A conditional jump on a register or frame word ends in a branch taken when it is nonzero. -/
public theorem jnz_runs {ctx : SelCtx} {state : MachState} {loc : Loc Reg} {label : Nat}
    {value : BitVec 64} (held : target.spotValue state (ctx.spot loc) = some value) :
    Nonempty (BranchPatOut (kit.jnz (.loc (ctx.spot loc)) label) label state (value != 0)) := by
  obtain ⟨m, r1, regHeld⟩ := hoare_toReg .r11 (by decide) (.loc (ctx.spot loc)) state held
  let r := (toReg .r11 (.loc (ctx.spot loc))).reg
  have rTest :=
    StraightRun.of_plain1 (instr := .testRR r r) (rs := []) (src := m) (dst :=
      { m with flags := resultFlags value false false }) rfl (by simp [execPlain, r, regHeld])
  have rFull := r1.append rTest
  exact
    ⟨⟨(toReg .r11 (.loc (ctx.spot loc))).code ++ [.testRR r r], .jcc .ne label,
        (Cond.ne.eval ·.flags), _, by simp [kit, r, List.append_assoc], rfl, rFull.straight, by
        simp [Cond.eval, resultFlags, bne], [.r11],
        rFull.writes.mono (fun _ hr => (List.mem_append.mp hr).elim id (fun h => nomatch h))
          (fun _ h => nomatch h),
        fun _ hr => by
        rw [List.mem_singleton.mp hr]
        exact r10_r11_scratch.2⟩⟩

/-- A comparison and jump ends in a branch taken when the comparison holds. -/
public theorem jcmp_runs {site : PatSite} {inputs : BinInputs} {cmp : Lin.Cmp} {label : Nat}
    (defined : ∀ a, site.state.undef a = false) (ops : BinOperands site inputs) :
    Nonempty
      (BranchPatOut (kit.jcmp cmp (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) label) label
        site.state (cmp.eval inputs.lhsVal inputs.rhsVal)) := by
  obtain ⟨mid, rOps, hvals⟩ := hoare_operands defined ops
  let lr := (toReg .r11 (site.ctx.src inputs.lhs)).reg
  let ro := (toAluSrc .r10 (site.ctx.src inputs.rhs)).operand
  have hstep :=
    execPlain_aluInstr (op := .cmp) (dst := lr) (operand := ro) (s := mid) ⟨hvals.1, hvals.2⟩
  have rCmp :=
    StraightRun.of_plain1 (instr := aluInstr .cmp lr ro) (rs := []) (src := mid) (dst :=
      { mid with flags := (AluOp.eval .cmp inputs.lhsVal inputs.rhsVal).flags })
      (by
        simp [pureWrites_aluInstr (op := .cmp) (dst := lr) (operand := ro) (toReg_ne ops.lhsOk).1])
      (by simpa [AluOp.eval] using hstep)
  have rFull := rOps.append rCmp
  exact
    ⟨⟨((toReg .r11 (site.ctx.src inputs.lhs)).code ++
            (toAluSrc .r10 (site.ctx.src inputs.rhs)).code) ++
          [aluInstr .cmp lr ro],
        .jcc (condOfCmp cmp) label, ((condOfCmp cmp).eval ·.flags), _, by
        simp [kit, lr, ro, List.append_assoc], rfl, rFull.straight, cmp_flags cmp _ _, [.r11, .r10],
        rFull.writes.mono (fun _ hr => (List.mem_append.mp hr).elim id (fun h => nomatch h))
          (fun _ h => nomatch h),
        scratch_r11_r10⟩⟩

/-! ## Shared placed-instruction step site for `ret`, `call`, `ccall`, and `syscall` -/

/-- Placed assembled instruction site shared by `ret_step`, `call_step`, `ccall_step`, and
`trap_step`. This is data. -/
public structure StepAt where
  /-- machine execution environment -/
  env : MachEnv
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- index of the instruction in `instrs` -/
  pc : Nat

/-- Preconditions that `site` is placed and running at instruction `instr`. This is proof-only
evidence. -/
public structure StepAtReady (site : StepAt) (instr : Instr) : Prop where
  /-- the assembled function is placed in `site.state.mem` -/
  placed : target.Placed site.env site.placement site.instrs site.asm site.state.mem
  /-- `instr` sits at index `site.pc` -/
  get : site.instrs[site.pc]? = some instr
  /-- `rip` points to instruction `site.pc` -/
  rip : site.state.rip = codeAddr site.placement site.asm site.pc
  /-- the machine is still running -/
  running : site.state.exitStatus = none

end Millipede.X64.Sel
