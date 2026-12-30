module

public import Millipede.Target.X64.SelOkRun
public import Millipede.Backend.SelMoves

/-!
# x86-64's operand loaders, pattern finish combinators, memory accesses, and jumps

This module builds the reusable Hoare building blocks for x86-64 instruction selection on top of
`Backend.MachRun.StraightHoare`:

- `hoare_toReg`, `hoare_toAluSrc`, `hoare_operands`, and `hoare_regPair` load operands into
  scratch registers `r11` and `r10`.
- `patDone_mk`, `patDone_scratch`, `finish_straight`, `finish_load`, and `finish_store` complete
  straight-line value, load, and store patterns into `StraightPatOut` and `StorePatOut`.
- `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs`, and `jcmp_runs` discharge the
  corresponding fields of `SelTarget.Patterns`, and `StepAt`/`StepAtReady` package the common
  placed-instruction entry site shared by `ret_step`, `call_step`, `ccall_step`, and `trap_step`.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes codeAddr)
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

/-! ## Hoare rules for loading operands -/

/-- The word an ALU operand holds. -/
public def AluSrc.value (state : MachState) : AluSrc → Option (BitVec 64)
  | .reg r => state.regs r
  | .imm value => some (BitVec.ofInt 64 value)

/-- `aluInstr op dst operand` computes the operation on `lhs` and `rhs`. -/
public theorem exec_aluInstr {op : AluOp} {dst : Reg} {operand : AluSrc} {state : MachState}
    {lhs rhs : BitVec 64} (held : state.regs dst = some lhs ∧ operand.value state = some rhs) :
    ∀ rip : BitVec 64,
      execPlain state rip (aluInstr op dst operand) =
        some
          {
            (match (op.eval lhs rhs).value with
            | some value => state.setReg dst value
            | none => state) with
            flags := (op.eval lhs rhs).flags, rip } := by
  intro rip
  obtain ⟨hl, hr⟩ := held
  cases operand <;> simp only [AluSrc.value, Option.some.injEq] at hr <;> (try subst hr) <;>
    simp only [aluInstr, execPlain, Option.bind_eq_bind, Option.bind_some, Option.pure_def, *] <;>
    rfl

/-- Bringing a source into a register other than `rsp` satisfies `StraightHoare`, writing only
`scratch`. -/
public theorem hoare_toReg (scratch : Reg) (notRsp : scratch ≠ .rsp) (src : Src)
    {value : BitVec 64} :
    StraightHoare target (toReg scratch src).code (.reg scratch)
      (fun s => target.srcValue s src = some value)
      (fun s => s.regs (toReg scratch src).reg = some value) := by
  intro state held
  rcases src with (r | offset) | imm
  · exact
      ⟨state,
        (StraightRun.refl target state).mono
          ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
        held⟩
  all_goals exact hoare_moveTo_reg scratch notRsp _ state held

/-- Preparing an ALU operand in `scratch ≠ rsp` satisfies `StraightHoare`, writing only `scratch`. -/
public theorem hoare_toAluSrc (scratch : Reg) (notRsp : scratch ≠ .rsp) (src : Src)
    {value : BitVec 64} :
    StraightHoare target (toAluSrc scratch src).code (.reg scratch)
      (fun s => target.srcValue s src = some value)
      (fun s => (toAluSrc scratch src).operand.value s = some value) := by
  intro state held
  rcases src with (r | offset) | imm
  · exact
      ⟨state,
        (StraightRun.refl target state).mono
          ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
        held⟩
  · exact hoare_toReg scratch notRsp (.loc (.slot offset)) state held
  · simp only [SelTarget.srcValue] at held
    have hval : BitVec.ofNat 64 imm = value := Option.some.inj held
    subst hval
    cases h : imm32Of imm with
    | some i =>
      simp only [toAluSrc, h]
      refine
        ⟨state,
          (StraightRun.refl target state).mono
            ⟨by simp [SelFootprint.empty], by simp [SelFootprint.empty]⟩,
          ?_⟩
      simp only [AluSrc.value, Option.some.injEq]
      simp only [imm32Of, Backend.wordOf] at h
      apply BitVec.eq_of_toNat_eq
      by_cases s : imm % 2 ^ 64 < 2 ^ 31 <;> by_cases l : 2 ^ 64 - 2 ^ 31 ≤ imm % 2 ^ 64 <;>
        simp_all [BitVec.toNat_ofInt] <;>
        omega
    | none =>
      simp only [toAluSrc, h]
      refine
        ⟨_,
          StraightRun.setReg (instr := .movRI scratch (wordOf imm)) (r := scratch) (val :=
            BitVec.ofNat 64 (wordOf imm)) (fl := state.flags) ⟨by simp [keepsRsp, notRsp], rfl⟩,
          ?_⟩
      simp [AluSrc.value, MachState.setReg, ofNat_wordOf]

/-- Preconditions for loading a pair of operands `lhs` and `rhs` into `r11` and `r10`. This is
proof-only evidence. -/
public structure PairReady (lhs rhs : Src) (x y : BitVec 64) (s : MachState) : Prop where
  /-- no byte in memory is undefined -/
  defined : ∀ a, s.undef a = false
  /-- `lhs` holds `x` -/
  lhsHeld : target.srcValue s lhs = some x
  /-- `rhs` holds `y` -/
  rhsHeld : target.srcValue s rhs = some y
  /-- neither operand reads the scratch registers `r10` or `r11` -/
  notScratch : ∀ r, lhs = .loc (.reg r) ∨ rhs = .loc (.reg r) → r ≠ .r10 ∧ r ≠ .r11

/-- Loads `lhs` via `toReg .r11` and `rhs` via any single-register `r10` loader, preserving `lhs`
in its register across the second load. -/
private theorem hoare_pair {lhs rhs : Src} {code2 : List Instr} {x y : BitVec 64}
    {Q2 : MachState → Prop}
    (h2 : StraightHoare target code2 (.reg .r10) (fun s => target.srcValue s rhs = some y) Q2) :
    StraightHoare target ((toReg .r11 lhs).code ++ code2) (.ofRegs [.r11, .r10])
      (PairReady lhs rhs x y) (fun s => s.regs (toReg .r11 lhs).reg = some x ∧ Q2 s) := by
  intro state ready
  obtain ⟨m1, r1, hx1⟩ := hoare_toReg .r11 (by decide) lhs state ready.lhsHeld
  have hr1 : target.srcValue m1 rhs = some y :=
    (r1.srcValue_kept rhs ready.defined fun r e hm =>
          (ready.notScratch r (.inr e)).2 (List.mem_singleton.mp hm)).trans
      ready.rhsHeld
  obtain ⟨m2, r2, hy2⟩ := h2 m1 hr1
  have notR10 : (toReg .r11 lhs).reg ≠ .r10 := by
    rcases lhs with (r | n) | imm <;> simp [toReg]
    exact (ready.notScratch r (.inl rfl)).1
  exact ⟨m2, r1.append r2, (keptReg r2 _ notR10).trans hx1, hy2⟩

/-- Loading `lhs` into `r11` and `rhs` as an ALU operand into `r10` satisfies `StraightHoare`,
writing only `r11` and `r10`. -/
public theorem hoare_operands (lhs rhs : Src) {x y : BitVec 64} :
    StraightHoare target ((toReg .r11 lhs).code ++ (toAluSrc .r10 rhs).code) (.ofRegs [.r11, .r10])
      (PairReady lhs rhs x y)
      (fun s =>
        s.regs (toReg .r11 lhs).reg = some x ∧ (toAluSrc .r10 rhs).operand.value s = some y) :=
  hoare_pair (hoare_toAluSrc .r10 (by decide) rhs)

/-- Loading two operands into registers using `r11` and `r10` satisfies `StraightHoare`, writing
only `r11` and `r10`. -/
public theorem hoare_regPair (lhs rhs : Src) {x y : BitVec 64} :
    StraightHoare target ((toReg .r11 lhs).code ++ (toReg .r10 rhs).code) (.ofRegs [.r11, .r10])
      (PairReady lhs rhs x y)
      (fun s => s.regs (toReg .r11 lhs).reg = some x ∧ s.regs (toReg .r10 rhs).reg = some y) :=
  hoare_pair (hoare_toReg .r10 (by decide) rhs)

/-! ## Pattern completion combinators (`PatDone`, `finish_straight`, `finish_load`, `finish_store`) -/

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
    · cases hdst : site.dst with
      | reg d =>
        simp [hdst, Backend.Spot.isReg, h] at keep
        subst keep
        exact .inl (List.mem_singleton_self _)
      | slot _ => simp [hdst, Backend.Spot.isReg, h] at keep
  · exact .inr (.inr (.inr (.inr same)))

/-- Code writing only scratch registers and the destination register satisfies `PatDone`. -/
private theorem patDone_scratch {site : PatSite} {mid : MachState} {regs : List Reg}
    (writes : target.Writes regs [] site.state mid)
    (which : (∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ site.dst = .reg r) ∧ site.dst ≠ .reg .rsp) :
    target.PatDone site.ctx site.pc site.base site.dst site.state mid :=
  patDone_mk (fp := .ofRegs regs) writes
    ⟨fun h => by
      rcases which.1 .rsp h with e | e | e
      · cases e
      · cases e
      · exact which.2 e, fun r hr => by
      rcases which.1 r hr with rfl | rfl | heq
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl heq)), by simp [SelFootprint.ofRegs]⟩

/-- Evidence that straight-line pattern code runs from `start` to `next`, leaves `value` in
`site.dst`, and satisfies `PatDone` from `site.state`. This is proof-only evidence. -/
public structure StraightPatOut (site : PatSite) (code : List Instr) (value : BitVec 64)
    (start next : MachState) : Prop where
  /-- `code` runs as straight-line code from `start` to `next` -/
  straight : target.Straight code start next
  /-- `site.dst` holds `value` in `next` -/
  valueHeld : target.spotValue next site.dst = some value
  /-- only allowed registers and frame words were modified since `site.state` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state next

/-- Preconditions for `finish_straight` appending `moveTo site.dst (.loc (.reg res))`. This is
proof-only evidence. -/
public structure FinishReady (site : PatSite) (pre : List Instr) (res : Reg) (value : BitVec 64)
    (start mid : MachState) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is a valid destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- `pre` runs straight from `start` to `mid` -/
  straight : target.Straight pre start mid
  /-- `mid` satisfies `PatDone` from `site.state` -/
  patDone : target.PatDone site.ctx site.pc site.base site.dst site.state mid
  /-- `res` holds `value` in `mid` -/
  held : mid.regs res = some value
  /-- `res` is either `r11` or the destination register -/
  resOk : res = .r11 ∨ site.dst = .reg res

/-- Appends `moveTo site.dst (.loc (.reg res))` onto a straight-line prefix from `start` to `mid`
that satisfies `PatDone` from `site.state` and leaves `value` in `res`. -/
public theorem finish_straight {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64}
    {start mid : MachState} (ready : FinishReady site pre res value start mid) :
    ∃ next, StraightPatOut site (pre ++ moveTo site.dst (.loc (.reg res))) value start next := by
  have body := ready.body
  have dstOk := ready.dstOk
  have straight := ready.straight
  have patDone := ready.patDone
  have held := ready.held
  have resOk := ready.resOk
  obtain ⟨regs, words, hpd⟩ := patDone
  obtain ⟨writes, noSp, hok⟩ := hpd
  obtain ⟨regOk, wordOk⟩ := hok
  have body' := SelTarget.InBody.of_writes body ⟨regs, words, writes, writes.regs _ noSp⟩
  have srcScratch :
    ∀ r,
      (Lin.Operand.loc (.reg res) : Src) = .loc (.reg r) →
        r ∈ target.kit.conv.scratch → r = target.kit.temp ∨ r = target.kit.moveScratch := by
    intro r e hr
    cases e
    rcases resOk with rfl | hdst
    · exact .inr rfl
    · rw [hdst] at dstOk
      rcases (dstOk : res ∈ regConv.allocatable ∨ res = .r10) with ha | rfl
      · have hne := allocatable_ne ha
        have hr' : res ∈ ([.r10, .r11] : List Reg) := hr
        simp [hne.2.1, hne.2.2] at hr'
      · exact .inl rfl
  obtain ⟨next, stFin, hrest⟩ :=
    moveTo_runs site.base site.ctx.frame.stackBytes mid site.dst (.loc (.reg res)) value body' dstOk
      srcScratch held
  obtain ⟨valHeld, regs', hrest2⟩ := hrest
  obtain ⟨writes', which⟩ := hrest2
  refine
    ⟨next, straight.append stFin, valHeld, regs ++ regs',
      words ++ target.spotWords site.base site.dst, writes.trans writes', fun hm =>
      (List.mem_append.mp hm).elim noSp fun hm => ?_, fun r hr => ?_, fun w hw =>
      (List.mem_append.mp hw).elim (wordOk w) .inl⟩
  · rcases which _ hm with hs | ⟨hs, -⟩ | ⟨hs, -⟩
    · cases hdst : site.dst with
      | reg d =>
        rw [hdst] at hs
        exact dstOk_ne_rsp dstOk d hdst (List.mem_singleton.mp hs).symm
      | slot _ =>
        rw [hdst] at hs
        cases hs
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
proof-only evidence. -/
public structure FinishScratchReady (site : PatSite) (pre : List Instr) (regs : List Reg)
    (res : Reg) (value : BitVec 64) (mid : MachState) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is a valid destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- `pre` runs straight writing only `regs` -/
  run : StraightRun target pre (.ofRegs regs) site.state mid
  /-- every modified register is scratch or the destination register -/
  regsOk : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ site.dst = .reg r
  /-- `res` holds `value` in `mid` -/
  held : mid.regs res = some value
  /-- `res` is either `r11` or the destination register -/
  resOk : res = .r11 ∨ site.dst = .reg res

/-- Appends `moveTo site.dst (.loc (.reg res))` onto a scratch/destination-only `StraightRun`
from `site.state` to `mid` leaving `value` in `res`. -/
public theorem finish_scratch {site : PatSite} {pre : List Instr} {res : Reg} {value : BitVec 64} :
    ∀ {regs : List Reg} {mid : MachState},
      FinishScratchReady site pre regs res value mid →
        ∃ next,
          StraightPatOut site (pre ++ moveTo site.dst (.loc (.reg res))) value site.state next :=
  fun ready =>
  finish_straight
    ⟨ready.body, ready.dstOk, ready.run.straight,
      patDone_scratch ready.run.writes ⟨ready.regsOk, fun e => dstOk_ne_rsp ready.dstOk _ e rfl⟩,
      ready.held, ready.resOk⟩

/-- Preconditions for `finish_load` appending `loadInstr` and the final move onto a scratch-only
prefix. This is proof-only evidence. -/
public structure FinishLoadReady (site : PatSite) (pre : List Instr) (width : Width) (addrMem : Mem)
    (value : BitVec 64) (regs : List Reg) (mid : MachState) (effAddr : Nat) : Prop where
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `site.dst` is a valid destination spot -/
  dstOk : target.DstOk site.ctx.frame.stackBytes site.dst
  /-- `pre` runs straight writing only `regs` -/
  run : StraightRun target pre (.ofRegs regs) site.state mid
  /-- every modified register is `r10` or `r11` -/
  regsScratch : ∀ r ∈ regs, r = .r10 ∨ r = .r11
  /-- `addrMem` evaluates to `effAddr` in `mid` -/
  addr : mid.addr addrMem = some effAddr
  /-- reading `width` bytes at `effAddr` in `site.state.mem` yields `value` -/
  loaded : loadWord 64 site.state.mem width.bytes effAddr = some value

/-- Appends `loadInstr width (resultReg site.dst) addrMem` and the final move onto a scratch-only
prefix leaving `addrMem` at `effAddr`. Shared by `load_runs` and `loadIdx_runs`. -/
public theorem finish_load {site : PatSite} {pre : List Instr} {width : Width} {addrMem : Mem}
    {value : BitVec 64} :
    ∀ {regs : List Reg} {mid : MachState} {effAddr : Nat},
      FinishLoadReady site pre width addrMem value regs mid effAddr →
        ∃ next,
          StraightPatOut site
            ((pre ++ [loadInstr width (resultReg site.dst) addrMem]) ++
              moveTo site.dst (.loc (.reg (resultReg site.dst))))
            value site.state next := by
  intro regs mid effAddr ready
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok ready.dstOk
  have hdef : ∀ a, mid.undef a = false := ready.run.writes.defined ready.body.defined
  have hmem : mid.mem = site.state.mem := ready.run.writes.mem_eq
  have machLoad : mid.load width.bytes addrMem = some value := by
    simp [MachState.load, MachState.loadAt, ready.addr, hmem, ready.loaded, MachState.anyUndef,
      hdef]
  have rLoad :=
    StraightRun.setReg (instr := loadInstr width (resultReg site.dst) addrMem) (r :=
      resultReg site.dst) (val := value) (fl := mid.flags) (state := mid)
      ⟨by cases width <;> simp [loadInstr, keepsRsp, resNotRsp], by
        cases h : width <;>
          · simp only [h, Width.bytes] at machLoad
            simp [loadInstr, execPlain, machLoad]
            rfl⟩
  exact
    finish_scratch
      ⟨ready.body, ready.dstOk, ready.run.append rLoad, fun r hr =>
        (List.mem_append.mp hr).elim (fun h => (ready.regsScratch r h).imp_right .inl) fun h => by
          rw [List.mem_singleton.mp h]
          exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr),
        by simp [MachState.setReg], resOk⟩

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

/-- Preconditions for `finish_store` appending `storeInstr width addrMem valReg` onto a
scratch-only prefix. This is proof-only evidence. -/
public structure FinishStoreReady (pre : List Instr) (state : MachState) (width : Width)
    (addrMem : Mem) (valReg : Reg) (regs : List Reg) (mid : MachState) (effAddr : Nat)
    (value : BitVec 64) (mem : Memory) : Prop where
  /-- no byte in `state` is undefined -/
  defined : ∀ a, state.undef a = false
  /-- `pre` runs straight writing only `regs` -/
  run : StraightRun target pre (.ofRegs regs) state mid
  /-- every modified register is scratch -/
  regsScratch : ∀ r ∈ regs, r ∈ scratchRegs
  /-- `addrMem` evaluates to `effAddr` in `mid` -/
  addr : mid.addr addrMem = some effAddr
  /-- `valReg` holds `value` in `mid` -/
  val : mid.regs valReg = some value
  /-- storing `value` at `effAddr` in `state.mem` yields `mem` -/
  stored : storeWord state.mem width.bytes effAddr value = some mem

/-- Appends `storeInstr width addrMem valReg` onto a scratch-only prefix leaving `addrMem` at
`effAddr` and `valReg` holding `value`. Shared by `store_runs` and `storeIdx_runs`. -/
public theorem finish_store {pre : List Instr} {state : MachState} {width : Width} {addrMem : Mem}
    {valReg : Reg} :
    ∀ {regs : List Reg} {mid : MachState} {effAddr : Nat} {value : BitVec 64} {mem : Memory},
      FinishStoreReady pre state width addrMem valReg regs mid effAddr value mem →
        ∃ next, StorePatOut (pre ++ [storeInstr width addrMem valReg]) state mem next := by
  intro regs mid effAddr value mem ready
  obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
  have hmem : mid.mem = state.mem := ready.run.writes.mem_eq
  have wrMid : mid.mem.writable effAddr width.bytes = true := by
    rw [hmem]
    exact writable
  have st : mid.store width.bytes addrMem value = some (stored mid width.bytes effAddr value) := by
    simp only [MachState.store, ready.addr, Option.bind_eq_bind, Option.bind_some]
    exact storeAt_some value wrMid
  have rStore :=
    StraightRun.store (instr := storeInstr width addrMem valReg) (count := width.bytes) (addr :=
      effAddr) (val := value) (state := mid)
      ⟨by cases width <;> decide, by cases width <;> simp [storeInstr, keepsRsp], by
        cases h : width <;>
          · simp only [h, Width.bytes] at st
            simp [storeInstr, execPlain, ready.val, st, Width.bytes]⟩
  have rAll := ready.run.append rStore
  exact
    ⟨_, rAll.straight, by simp [hmem, hmemEq], rAll.writes.defined ready.defined, regs,
      ⟨ready.run.writes.regs, ready.run.writes.defRegs, ready.run.writes.world,
        ready.run.writes.exitStatus⟩,
      ready.regsScratch⟩

/-! ## Frame addresses, loads, stores, and conditional jumps -/

/-- The address of a frame word goes to the destination. -/
public theorem frameAddr_runs {site : PatSite} {dst : Loc Reg} {total : Nat} {code : List Instr} :
    site.dst = site.ctx.spot dst →
      selectFrameAddr site.ctx (site.ctx.spot dst) total = .ok code →
      target.InBody site.base site.ctx.frame.stackBytes site.state →
      target.LocOk site.ctx.frame dst →
      ∃ next,
        StraightPatOut site code (BitVec.ofNat 64 (site.base.toNat + total)) site.state next := by
  intro dstEq selected body locOk
  simp only [selectFrameAddr, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    code =
      [.lea (resultReg site.dst) { base := .rsp, disp := (total : Int) }] ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [dstEq]
    exact dstOk_spot locOk
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  have sp : site.state.regs .rsp = some site.base := body.sp
  have haddr :
    BitVec.ofNat 64 ((site.base.toNat + total) % 18446744073709551616) =
      BitVec.ofNat 64 (site.base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp)
  let res := resultReg site.dst
  have rLea :=
    StraightRun.setReg (instr := .lea res { base := .rsp, disp := (total : Int) }) (r := res)
      (val := BitVec.ofNat 64 (site.base.toNat + total)) (fl := site.state.flags) (state :=
      site.state)
      ⟨by simp [keepsRsp, res, resNotRsp], by
        simp [execPlain, MachState.addr, sp, Option.bind, res]
        erw [haddr]
        simp [MachState.setReg]⟩
  rw [hcode]
  exact
    finish_scratch
      ⟨body, dstOk, rLea, fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr), by simp [MachState.setReg, res], resOk⟩

/-- Preconditions for `load_runs`. This is proof-only evidence. -/
public structure LoadReady (site : PatSite) (dst : Loc Reg) (width : Width)
    (addr : Lin.Operand (Loc Reg)) (offset : Nat) (code : List Instr) (addrVal value : BitVec 64) :
    Prop where
  /-- `site.dst` is the spot of `dst` -/
  dstEq : site.dst = site.ctx.spot dst
  /-- `selectLoad` succeeded with `code` -/
  selected : selectLoad site.ctx (site.ctx.spot dst) width (site.ctx.src addr) offset = .ok code
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame dst
  /-- `addr` is an accepted operand -/
  addrOk : target.OperandOk site.ctx.frame addr
  /-- `addr` holds `addrVal` -/
  addrHeld : target.srcValue site.state (site.ctx.src addr) = some addrVal
  /-- reading `width` bytes at `effectiveAddr addrVal offset` yields `value` -/
  loaded : loadWord 64 site.state.mem width.bytes (effectiveAddr addrVal offset) = some value

/-- A load puts the word it reads in the destination. -/
public theorem load_runs {site : PatSite} {dst : Loc Reg} {width : Width}
    {addr : Lin.Operand (Loc Reg)} {code : List Instr} :
    ∀ {offset : Nat} {addrVal value : BitVec 64},
      LoadReady site dst width addr offset code addrVal value →
        ∃ next, StraightPatOut site code value site.state next := by
  intro offset addrVal value ready
  have selected := ready.selected
  simp only [selectLoad, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    code =
      ((toReg .r11 (site.ctx.src addr)).code ++
          [loadInstr width (resultReg site.dst)
              { base := (toReg .r11 (site.ctx.src addr)).reg, disp := offset }]) ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, ready.dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  obtain ⟨loadedSt, r1, held⟩ :=
    hoare_toReg .r11 (by decide) (site.ctx.src addr) site.state ready.addrHeld
  rw [hcode]
  exact
    finish_load
      ⟨ready.body, dstOk, r1, fun _ hr => .inr (List.mem_singleton.mp hr), by
        simp [MachState.addr, held, effectiveAddr, BitVec.toNat_add, Nat.add_mod_mod], ready.loaded⟩

/-- Preconditions for `store_runs`. This is proof-only evidence. -/
public structure StoreReady (ctx : SelCtx) (state : MachState) (width : Width)
    (base addrVal value : BitVec 64) (addr src : Lin.Operand (Loc Reg)) (offset : Nat)
    (code : List Instr) (mem : Memory) : Prop where
  /-- `selectStore` succeeded with `code` -/
  selected : selectStore ctx width (ctx.src addr) offset (ctx.src src) = .ok code
  /-- `state` lies in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- `addr` is an accepted operand -/
  addrOk : target.OperandOk ctx.frame addr
  /-- `src` is an accepted operand -/
  srcOk : target.OperandOk ctx.frame src
  /-- `addr` holds `addrVal` -/
  addrHeld : target.srcValue state (ctx.src addr) = some addrVal
  /-- `src` holds `value` -/
  srcHeld : target.srcValue state (ctx.src src) = some value
  /-- storing `value` at `effectiveAddr addrVal offset` yields `mem` -/
  stored : storeWord state.mem width.bytes (effectiveAddr addrVal offset) value = some mem

/-- A store writes the memory as Lin's store does, and changes only scratch registers. -/
public theorem store_runs {ctx : SelCtx} {state : MachState} {width : Width} {code : List Instr}
    {mem : Memory} :
    ∀ {base addrVal value : BitVec 64} {addr src : Lin.Operand (Loc Reg)} {offset : Nat},
      StoreReady ctx state width base addrVal value addr src offset code mem →
        ∃ next, StorePatOut code state mem next := by
  intro base addrVal value addr src offset ready
  have selected := ready.selected
  simp only [selectStore, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m2, r12, hvals⟩ :=
    hoare_regPair (ctx.src addr) (ctx.src src) state
      ⟨ready.body.defined, ready.addrHeld, ready.srcHeld, fun r e =>
        e.elim (fun e => (src_reg_ok ready.addrOk r e).2) (fun e => (src_reg_ok ready.srcOk r e).2)⟩
  rw [← selected]
  exact
    finish_store
      ⟨ready.body.defined, r12, fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact r10_r11_scratch.2
        · rw [List.mem_singleton.mp hr]
          exact r10_r11_scratch.1,
        by simp [MachState.addr, hvals.1, effectiveAddr, BitVec.toNat_add, Nat.add_mod_mod],
        hvals.2, ready.stored⟩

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

/-- Split of a conditional jump pattern into its straight-line prefix, final branch instruction,
branch predicate, and post-prefix state. This is data. -/
public structure BranchSplit where
  /-- straight-line prefix preceding the branch -/
  pre : List Instr
  /-- final conditional branch instruction -/
  branch : Instr
  /-- branch condition evaluated on the post-prefix state -/
  holds : MachState → Option Bool
  /-- machine state reached after `pre` -/
  next : MachState

/-- Evidence that `split` witnesses a conditional jump pattern `code` targeting `label`, taken iff
`taken` holds and writing only scratch registers. This is proof-only evidence. -/
public structure BranchPatOut (code : List Instr) (label : Nat) (state : MachState) (taken : Bool)
    (split : BranchSplit) : Prop where
  /-- `code` equals `split.pre ++ [split.branch]` -/
  codeEq : code = split.pre ++ [split.branch]
  /-- `split.branch` is a conditional branch targeting `label` under `split.holds` -/
  ctl : ctlOf split.branch = .branch split.holds label
  /-- `split.pre` runs straight from `state` to `split.next` -/
  straight : target.Straight split.pre state split.next
  /-- the branch condition evaluates to `taken` in `split.next` -/
  holdsNext : split.holds split.next = some taken
  /-- only scratch registers are modified between `state` and `split.next` -/
  scratchWrites : ∃ regs, target.Writes regs [] state split.next ∧ ∀ r ∈ regs, r ∈ scratchRegs

/-- A conditional jump on a register or frame word ends in a branch taken when it is nonzero. -/
public theorem jnz_runs {ctx : SelCtx} {state : MachState} {loc : Loc Reg} {label : Nat}
    {value : BitVec 64} (held : target.spotValue state (ctx.spot loc) = some value) :
    ∃ split, BranchPatOut (kit.jnz (.loc (ctx.spot loc)) label) label state (value != 0) split := by
  obtain ⟨m, r1, regHeld⟩ := hoare_toReg .r11 (by decide) (.loc (ctx.spot loc)) state held
  let r := (toReg .r11 (.loc (ctx.spot loc))).reg
  have rFull :=
    r1.append
      (StraightRun.flags (instr := .testRR r r) (fl := resultFlags value false false) (state := m)
        (by simp [keepsRsp]) (by simp [execPlain, r, regHeld]))
  refine
    ⟨⟨((toReg .r11 (.loc (ctx.spot loc))).code ++ [.testRR r r] : List Instr), .jcc .ne label,
        (Cond.ne.eval ·.flags), _⟩,
      by simp [kit, r, List.append_assoc], rfl, rFull.straight, by
      simp [Cond.eval, resultFlags, bne], [.r11], by
      simpa [SelFootprint.append, SelFootprint.reg, SelFootprint.empty] using rFull.writes,
      fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact r10_r11_scratch.2⟩

/-- Preconditions for `jcmp_runs`. This is proof-only evidence. -/
public structure JcmpReady (ctx : SelCtx) (state : MachState) (base x y : BitVec 64)
    (lhs rhs : Lin.Operand (Loc Reg)) : Prop where
  /-- `state` lies in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- `lhs` is an accepted operand -/
  lhsOk : target.OperandOk ctx.frame lhs
  /-- `rhs` is an accepted operand -/
  rhsOk : target.OperandOk ctx.frame rhs
  /-- `lhs` holds `x` -/
  lhsHeld : target.srcValue state (ctx.src lhs) = some x
  /-- `rhs` holds `y` -/
  rhsHeld : target.srcValue state (ctx.src rhs) = some y

/-- A comparison and jump ends in a branch taken when the comparison holds. -/
public theorem jcmp_runs {ctx : SelCtx} {state : MachState} {cmp : Lin.Cmp}
    {lhs rhs : Lin.Operand (Loc Reg)} {label : Nat} :
    ∀ {base x y : BitVec 64},
      JcmpReady ctx state base x y lhs rhs →
        ∃ split,
          BranchPatOut (kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) label) label state (cmp.eval x y)
            split := by
  intro base x y ready
  obtain ⟨mid, rOps, hvals⟩ :=
    hoare_operands (ctx.src lhs) (ctx.src rhs) state
      ⟨ready.body.defined, ready.lhsHeld, ready.rhsHeld, fun r e =>
        e.elim (fun e => (src_reg_ok ready.lhsOk r e).2) (fun e => (src_reg_ok ready.rhsOk r e).2)⟩
  let lr := (toReg .r11 (ctx.src lhs)).reg
  let ro := (toAluSrc .r10 (ctx.src rhs)).operand
  have rCmp :=
    StraightRun.flags (instr := aluInstr .cmp lr ro) (fl := (AluOp.eval .cmp x y).flags) (state :=
      mid) (by cases ro <;> simp [aluInstr, keepsRsp, lr, (toReg_ne ready.lhsOk).1])
      (by
        rw [exec_aluInstr (op := .cmp) (dst := lr) (operand := ro) hvals mid.rip]
        rfl)
  have rFull := rOps.append rCmp
  refine
    ⟨⟨(((toReg .r11 (ctx.src lhs)).code ++ (toAluSrc .r10 (ctx.src rhs)).code) ++
            [aluInstr .cmp lr ro] :
          List Instr),
        .jcc (condOfCmp cmp) label, ((condOfCmp cmp).eval ·.flags), _⟩,
      by simp [kit, lr, ro, List.append_assoc], rfl, rFull.straight, cmp_flags cmp x y,
      [.r11, .r10], by
      simpa [SelFootprint.append, SelFootprint.ofRegs, SelFootprint.empty] using rFull.writes,
      fun r hr => by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact r10_r11_scratch.2
      · rw [List.mem_singleton.mp hr]
        exact r10_r11_scratch.1⟩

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
