module

public import Millipede.Target.A64.SelPatterns

/-!
# The AArch64 patterns that compute, load, store and branch

The patterns of the AArch64 selector that run on their own from a state in the body of a function:
`bin_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs`, and `jcmp_runs`, together
with `bin_labels`.

Operand loading (`riscSel.toReg_runs`, `riscSel.toReg_lhs`, `riscSel.toReg_two`), result
finalization (`riscSel.finish_runs`), and store completion (`riscSel.store_done`) come from the
shared load-store algebra `Backend.RiscSel` in `FixedAsmRuns`. This file proves only AArch64's
flag semantics, addressing modes, and ALU sequences (`selectRegOp`, `selectCset`, `selectRol32`,
`selectRem`).
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody PatSite BinInputs BinOperands BinOutcome BinDoneSite
  StraightBin StoreOut BranchData BranchOut)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp Width)

/-! ## Words and conditions -/

/-- An immediate as a word is the immediate modulo `2^64`. -/
private theorem ofNat_wordOf (value : Nat) :
    BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value :=
  BitVec.eq_of_toNat_eq (by simp [wordOf])

/-- A register operation computes the Lin operation it is selected for. -/
private theorem regOpOf_eval {op : BinOp} {regOp : RegOp} (selected : regOpOf op = some regOp)
    (x y : BitVec 64) : regOp.eval x y = op.eval x y := by cases op <;> cases selected <;> rfl

/-- Subtracting two 64-bit words yields zero iff the words are equal. -/
private theorem sub_beq_zero (x y : BitVec 64) : (x - y == 0) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp [BitVec.sub_eq_iff_eq_add])

/-- The condition of a Lin comparison holds after a compare exactly when the comparison does. -/
private theorem condOfCmp_eval (cmp : Lin.Cmp) (x y : BitVec 64) :
    (condOfCmp cmp).eval (Flags.ofCompare x y) = some (cmp.eval x y) := by
  have inj := @BitVec.toNat_inj 64 x y
  cases cmp <;>
    simp only [condOfCmp, Cond.eval, Flags.ofCompare, Lin.Cmp.eval, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some, Option.some.injEq, sub_beq_zero, bne] <;>
    exact
      Bool.eq_iff_iff.mpr
        (by
          simp [beq_iff_eq, ← inj]
          try omega)

/-- The difference of two words whose top bits agree is negative exactly when the first is below
the second. -/
private theorem msb_sub_of_msb_eq (x y : BitVec 64) (h : x.msb = y.msb) :
    (x - y).msb = x.ult y := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, BitVec.ult, decide_eq_decide] at h ⊢
  omega

/-- After a compare, `lt`, which reads N ≠ V, holds exactly when the first word is below the
second as signed integers. -/
private theorem lt_ofCompare (x y : BitVec 64) :
    Cond.lt.eval (Flags.ofCompare x y) = some (x.slt y) := by
  simp only [Cond.eval, Flags.ofCompare, BitVec.slt_eq_ult]
  by_cases h : x.msb = y.msb
  · simp [h, msb_sub_of_msb_eq x y h]
  · rw [BitVec.ult_eq_msb_of_msb_neq h]
    cases hx : x.msb <;> cases hy : y.msb <;> cases (x - y).msb <;> simp_all

/-- After a compare, `le` holds exactly when the first word is at most the second as signed
integers: `lt`, or a zero difference. -/
private theorem le_ofCompare (x y : BitVec 64) :
    Cond.le.eval (Flags.ofCompare x y) = some (x.sle y) := by
  have lt := lt_ofCompare x y
  simp only [Cond.eval, Flags.ofCompare, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, sub_beq_zero] at lt ⊢
  rw [BitVec.sle_eq_slt_or_eq, ← lt, Bool.or_comm]

/-- A comparison operation's condition, set as 0 or 1, is the Lin operation's word. -/
private theorem condOfBinOp_eval {op : BinOp} {cond : Cond} (selected : condOfBinOp op = some cond)
    (x y : BitVec 64) :
    ∃ holds,
      cond.eval (Flags.ofCompare x y) = some holds ∧
        (if holds then 1 else 0 : BitVec 64) = op.eval x y := by
  cases op <;> cases selected <;>
    first
    | exact ⟨_, lt_ofCompare x y, rfl⟩
    | exact ⟨_, le_ofCompare x y, rfl⟩
    | exact ⟨_, condOfCmp_eval .eq x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ne x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ult x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩
    | exact ⟨_, condOfCmp_eval .ule x y, by simp [Lin.Cmp.eval, BinOp.eval]⟩

/-- The remainder is the dividend less the quotient times the divisor. -/
private theorem sub_udiv_mul (x y : BitVec 64) : x - x / y * y = x % y := by
  have mul : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv]
    have hx := x.isLt
    have hle := Nat.div_mul_le_self x.toNat y.toNat
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, mul, Nat.div_mul_le_self]), mul,
    BitVec.toNat_umod, Nat.mod_def, Nat.mul_comm]

/-- The signed remainder is the dividend less the signed quotient times the divisor. -/
private theorem sub_sdiv_mul (x y : BitVec 64) : x - x.sdiv y * y = x.srem y := by
  have u (a b : BitVec 64) : a - a.udiv b * b = a % b := sub_udiv_mul a b
  rw [BitVec.sdiv_eq, BitVec.srem_eq]
  cases x.msb <;> cases y.msb <;> simp only
  · exact u x y
  · rw [BitVec.neg_mul, ← BitVec.mul_neg, u]
  · rw [BitVec.neg_mul, BitVec.sub_neg, ← u (-x) y, BitVec.neg_sub, BitVec.neg_neg]
  · rw [BitVec.sub_eq_add_neg, ← BitVec.mul_neg, ← u (-x) (-y), BitVec.neg_sub, BitVec.neg_neg]

/-! ## Flags, register ops, and result finishing -/

/-- A flag-setting instruction runs straight and writes no register. -/
private theorem Runs.flags {instr : Instr} {flags : Flags} {state : MachState}
    (plain : target.ctl instr = .plain)
    (ran : execBasic state state.pc instr = some { state with flags }) :
    Runs [instr] [] [] state { state with flags } :=
  ⟨SelTarget.Straight.cons (t := target) instr [] state { state with flags } { state with flags }
      plain ran rfl (.nil _),
    ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ _ => rfl⟩⟩

/-- A straight run followed by a flag-setting instruction updates only the flags. -/
private theorem Runs.then_flags {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) :
    ∀ {instr : Instr} {flags : Flags},
      target.ctl instr = .plain →
        execBasic mid mid.pc instr = some { mid with flags } →
        Runs (pre ++ [instr]) regs [] state { mid with flags } :=
  fun plain ran => by simpa using run.append (Runs.flags plain ran)

/-- The register that holds a Lin operand after `toReg scratch0` is neither `sp` nor `x17`. -/
public theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    (toReg scratch0 (ctx.src op)).reg ≠ .sp ∧ (toReg scratch0 (ctx.src op)).reg ≠ .x17 :=
  ⟨List.ne_of_not_mem_cons (riscSel.toReg_not_mem ok (regs := [.sp]) (by decide)),
    List.ne_of_not_mem_cons (riscSel.toReg_not_mem ok (regs := [.x17]) (by decide))⟩

/-- Convenience wrapper running `pre`, one final plain instruction computing `value` into
`resultReg site.dst`, and `finish site.dst` via `riscSel.finish_runs`. -/
public theorem Runs.finishStep {site : target.PatSite} {loc : Loc Reg}
    (dstEq : site.dst = site.ctx.spot loc)
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (locOk : target.LocOk site.ctx.frame loc) :
    ∀ {pre : List Instr} {regs : List Reg} {mid : MachState} {instr : Instr} {value : BitVec 64},
      Runs pre regs [] site.state mid →
        (∀ r ∈ regs, r ∈ target.spotRegs site.dst ∨ r ∈ riscSel.clobbers) →
        target.ctl instr = .plain →
        execBasic mid mid.pc instr = some (mid.setReg (resultReg site.dst) value) →
        ∃ next, StraightBin site (pre ++ instr :: finish site.dst) value next := by
  intro pre regs mid instr value preRun preRegs plain lastRan
  have notSp : resultReg site.dst ≠ .sp := by
    rw [dstEq]
    simpa using (riscSel.locOk_dst locOk).resultNotSp
  have stepRun := Runs.setReg (u := ⟨instr, resultReg site.dst, value⟩) ⟨plain, lastRan, notSp⟩
  have regsOk :
    ∀ r ∈ regs ++ [resultReg site.dst], r ∈ target.spotRegs site.dst ∨ r ∈ riscSel.clobbers :=
    fun r hr =>
    (List.mem_append.mp hr).elim (preRegs r) fun hl => by
      rw [List.mem_singleton.mp hl]
      simpa using riscSel.resultReg_mem site.dst
  simpa [List.append_assoc] using
    riscSel.finish_runs (site := site) (task :=
      ⟨loc, pre ++ [instr], regs ++ [resultReg site.dst], _, value⟩)
      ⟨dstEq, body, locOk, preRun.append stepRun, regsOk, by simp [target]⟩

/-! ## Comparisons, addresses, loads and stores -/

/-- A compare of a register with a source sets the flags as their difference, writing only `x17`. -/
private theorem Runs.compare {base : BitVec 64} {size : Nat} {state : MachState}
    (body : InBody target base size state) :
    ∀ {lhs : Reg} {rhs : Src} {x y : BitVec 64},
      state.regs lhs = some x →
        lhs ≠ .x17 →
        target.srcValue state rhs = some y →
        ∃ next, Runs (compare lhs rhs) [.x17] [] state next ∧ next.flags = Flags.ofCompare x y := by
  intro lhs rhs x y lhsHeld lhsNe rhsHeld
  cases rhs with
  | loc spot =>
    obtain ⟨next, run, rhsIn⟩ := riscSel.toReg_runs body (.inr rfl) rhsHeld
    have rhsIn' : next.regs (A64.toReg scratch1 (.loc spot)).reg = some y := rhsIn
    have lhsKept : next.regs lhs = some x :=
      (run.2.regs lhs (by simpa [kit, moves, scratch1] using lhsNe)).trans lhsHeld
    have cmpRan :
      execBasic next next.pc (.cmp lhs (A64.toReg scratch1 (.loc spot)).reg) =
        some { next with flags := Flags.ofCompare x y } := by
      simp [execBasic, lhsKept, rhsIn']
    have full :=
      (Runs.then_flags run rfl cmpRan).mono (regs' := [.x17]) (words' := [])
        (by simp [kit, moves, scratch1]) (by simp)
    exact ⟨_, full, rfl⟩
  | imm value =>
    cases rhsHeld
    by_cases small : wordOf value < 4096
    · have step :=
        (Runs.flags (instr := .cmpImm lhs (wordOf value)) (flags :=
              Flags.ofCompare x (BitVec.ofNat 64 value)) (state := state) rfl
              (by simp [execBasic, lhsHeld, ofNat_wordOf])).mono
          (regs' := [.x17]) (words' := []) (by simp) (by simp)
      exact ⟨_, by simpa [A64.compare, small] using step, rfl⟩
    · have step :=
        (Runs.then_flags (Runs.movImm (dst := scratch1) (by decide) state value) (instr :=
              .cmp lhs scratch1) (flags := Flags.ofCompare x (BitVec.ofNat 64 value)) rfl
              (by simp [execBasic, lhsHeld, lhsNe, scratch1])).mono
          (regs' := [.x17]) (words' := []) (by simp [scratch1]) (by simp)
      exact ⟨_, by simpa [A64.compare, small] using step, rfl⟩

/-- Outcome of preparing a base register for a memory access, capturing the straight-line run,
the resulting base value, the effective-address equality, and register exclusions. This is
proof-only evidence. -/
public structure AddrOut (state : MachState) (code : List Instr) (at_ : Addressed)
    (targetAddr : BitVec 64) (next : MachState) (baseVal : BitVec 64) : Prop where
  /-- the address-setup code runs straight writing at most `x16` and `x17` -/
  ran : Runs code [.x16, .x17] [] state next
  /-- the chosen base register holds `baseVal` in `next` -/
  baseHeld : next.regs at_.base = some baseVal
  /-- `baseVal + at_.offset` matches `targetAddr` -/
  addrEq : baseVal + BitVec.ofNat 64 at_.offset = targetAddr
  /-- the chosen base register is not `sp` -/
  baseNotSp : at_.base ≠ .sp
  /-- the chosen base register is not `x17` -/
  baseNotX17 : at_.base ≠ .x17

/-- An address in a register other than `sp` and `x17` brought into a base register. -/
public theorem addressAt_runs {state : MachState} {r : Reg} {a : BitVec 64}
    (held : state.regs r = some a) (notSp : r ≠ .sp) (notX17 : r ≠ .x17) :
    ∀ (width : Width) (offset : Nat),
      let at_ := addressFor width r offset
      ∃ next b, AddrOut state at_.code at_ (a + BitVec.ofNat 64 offset) next b := by
  intro width offset
  simp only [addressFor]
  split
  · exact ⟨state, a, ⟨SelTarget.Runs.nil (t := target) state, held, rfl, notSp, notX17⟩⟩
  split
  · have ran :=
      (Runs.setReg (state := state) (u :=
            ⟨.addImm scratch0 r offset, scratch0, a + BitVec.ofNat 64 offset⟩)
            ⟨rfl, by
              simp [execBasic, held]
              rfl, show scratch0 ≠ .sp by decide⟩).mono
        (regs' := [.x16, .x17]) (words' := []) (by simp [scratch0]) (by simp)
    exact
      ⟨_, a + BitVec.ofNat 64 offset,
        ⟨ran, by simp [scratch0], by simp, show scratch0 ≠ .sp by decide,
          show scratch0 ≠ .x17 by decide⟩⟩
  · have ran :=
      (Runs.then_setReg (Runs.movImm (dst := scratch1) (by decide) state offset) (u :=
            ⟨.reg .add scratch0 r scratch1, scratch0, a + BitVec.ofNat 64 offset⟩)
            ⟨rfl, by
              simp [execBasic, notX17, scratch1, held, RegOp.eval]
              rfl, show scratch0 ≠ .sp by decide⟩).mono
        (regs' := [.x16, .x17]) (words' := []) (by simp [scratch0, scratch1]) (by simp)
    exact
      ⟨_, a + BitVec.ofNat 64 offset,
        ⟨ran, by simp [scratch0], by simp, show scratch0 ≠ .sp by decide,
          show scratch0 ≠ .x17 by decide⟩⟩

/-- An address operand brought into a base register other than `sp` and `x17`. -/
private theorem Runs.address {base : BitVec 64} {size : Nat} {state : MachState}
    (body : InBody target base size state) :
    ∀ {ctx : SelCtx} {addr : Lin.Operand (Loc Reg)} {val : BitVec 64} (width : Width)
      (offset : Nat),
      target.OperandOk ctx.frame addr →
        target.srcValue state (ctx.src addr) = some val →
          let at_ := addressFor width (A64.toReg scratch0 (ctx.src addr)).reg offset
          ∃ next baseVal,
            AddrOut state ((A64.toReg scratch0 (ctx.src addr)).code ++ at_.code) at_
              (val + BitVec.ofNat 64 offset) next baseVal := by
  intro ctx addr val width offset ok held
  obtain ⟨_, run1, addrIn⟩ := riscSel.toReg_runs body (.inl rfl) held
  obtain ⟨_, baseVal, out⟩ := addressAt_runs addrIn (toReg_ne ok).1 (toReg_ne ok).2 width offset
  exact
    ⟨_, baseVal,
      { out with
        ran :=
          (run1.append out.ran).mono (regs' := [.x16, .x17]) (words' := [])
            (by simp [kit, moves, scratch0]) (by simp) }⟩

/-- Finishes a store pattern from a scratch prefix run and a single plain store instruction via
`riscSel.store_done`. -/
public theorem Runs.finishStore {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) :
    ∀ {instr : Instr} {addr : Nat} {width : Width} {value : BitVec 64} {mem : Memory},
      (∀ r ∈ regs, r ∈ target.kit.conv.scratch) →
        target.ctl instr = .plain →
        storeWord state.mem width.bytes addr value = some mem →
        execBasic mid mid.pc instr = some { mid with mem } →
        ∃ next, StoreOut target (pre ++ [instr]) state mem next := by
  intro instr addr width value mem hscr plain stored ran
  have hmem : mid.mem = state.mem := run.2.mem_eq
  have widthLe : width.bytes ≤ 8 := by cases width <;> decide
  exact
    ⟨_,
      riscSel.store_done (run.append (Runs.store plain widthLe (by rwa [hmem]) ran))
        (by simpa using hscr) rfl⟩

/-- Finishes a load from an `AddrOut` witness into `site.dst` via `Runs.finishStep`. -/
public theorem Runs.ldrAt {site : target.PatSite} {loc : Loc Reg}
    (dstEq : site.dst = site.ctx.spot loc)
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (locOk : target.LocOk site.ctx.frame loc) :
    ∀ {pre : List Instr} {at_ : Addressed} {targetAddr value : BitVec 64} {width : Width}
      {mid : MachState} {baseVal : BitVec 64},
      AddrOut site.state pre at_ targetAddr mid baseVal →
        loadWord 64 (target.mem site.state) width.bytes targetAddr.toNat = some value →
        ∃ next,
          StraightBin site
            (pre ++ .ldr width (resultReg site.dst) at_.base at_.offset :: finish site.dst) value
            next := by
  intro pre at_ targetAddr value width mid baseVal out loaded
  have hmem : mid.mem = site.state.mem := out.ran.2.mem_eq
  exact
    Runs.finishStep dstEq body locOk out.ran (by simp) rfl (instr :=
      .ldr width (resultReg site.dst) at_.base at_.offset)
      (by
        simp [execBasic, MachState.load, MachState.addr_reg out.baseNotSp out.baseHeld, out.addrEq,
          show loadWord 64 mid.mem width.bytes targetAddr.toNat = some value by rwa [hmem]]
        rfl)

/-- Finishes a store to an `AddrOut` witness after bringing `src` into `scratch1`. -/
public theorem Runs.strAt {ctx : SelCtx} {base : BitVec 64} {state : MachState}
    (body : InBody target base ctx.frame.stackBytes state) :
    ∀ {pre : List Instr} {at_ : Addressed} {targetAddr val : BitVec 64} {width : Width}
      {mid : MachState} {baseVal : BitVec 64} {src : Lin.Operand (Loc Reg)} {mem : Memory},
      AddrOut state pre at_ targetAddr mid baseVal →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src src) = some val →
        storeWord (target.mem state) width.bytes targetAddr.toNat val = some mem →
        ∃ next,
          StoreOut target
            (pre ++ (A64.toReg scratch1 (ctx.src src)).code ++
              [.str width (A64.toReg scratch1 (ctx.src src)).reg at_.base at_.offset])
            state mem next := by
  intro pre at_ targetAddr val width mid baseVal src mem out srcOk srcHeld stored
  have srcKept :=
    (riscSel.srcValue_kept out.ran.2 out.ran.1.sp (riscSel.operand_apart srcOk (by simp))).trans
      srcHeld
  obtain ⟨s3, run3, srcIn⟩ :=
    riscSel.toReg_runs (body.of_writes ⟨_, _, out.ran.2, out.ran.1.sp⟩) (.inr rfl) srcKept
  have hmem3 : s3.mem = state.mem := (out.ran.append run3).2.mem_eq
  have baseKept : s3.regs at_.base = some baseVal :=
    (run3.2.regs _ (by simpa [kit, moves, scratch1] using out.baseNotX17)).trans out.baseHeld
  simpa [kit, moves, scratch1, List.append_assoc] using
    Runs.finishStore (out.ran.append run3) (by simp [kit, moves, regConv, scratch0, scratch1]) rfl
      stored (instr := .str width (A64.toReg scratch1 (ctx.src src)).reg at_.base at_.offset)
      (by
        simp [execBasic, MachState.store, MachState.addr_reg out.baseNotSp baseKept, out.addrEq,
          show s3.regs (A64.toReg scratch1 (ctx.src src)).reg = some val from srcIn, hmem3,
          show storeWord state.mem width.bytes targetAddr.toNat val = some mem from stored])

/-! ## Binary operations -/

/-- Extracting a small 12-bit immediate from `src` matches its evaluated word. -/
private theorem smallImm_val {state : MachState} {src : Src} {imm : Nat} {y : BitVec 64}
    (h :
      (match src with
        | .imm v => if wordOf v < 4096 then some (wordOf v) else none
        | _ => none) =
        some imm)
    (held : target.srcValue state src = some y) : y = BitVec.ofNat 64 imm := by
  rcases src with _ | v
  · cases h
  by_cases lt : wordOf v < 4096
  · simp [lt] at h
    subst h
    simpa [SelTarget.srcValue, ofNat_wordOf] using held.symm
  · simp [lt] at h

/-- Register-operation binary patterns compute `op.eval` into `site.dst`. -/
private theorem bin_regOp_runs {site : target.PatSite} {inputs : target.BinInputs} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {op : BinOp} {regOp : RegOp},
      InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        BinOperands site inputs →
        regOpOf op = some regOp →
        ∃ next,
          StraightBin site
            (selectRegOp regOp site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
            (op.eval inputs.lhsVal inputs.rhsVal) next := by
  intro op regOp body locOk ops selected
  unfold selectRegOp
  dsimp only
  split
  case h_3 =>
    obtain ⟨s2, two⟩ := riscSel.toReg_two false body ops
    simpa [kit, moves, scratch0, scratch1, List.append_assoc] using
      Runs.finishStep dstEq body locOk two.ran (by simp [kit, moves, scratch0, scratch1]) rfl
        (by
          simp [execBasic, show s2.regs (toReg .x16 _).reg = some inputs.lhsVal from two.lhsHeld,
            show s2.regs (toReg .x17 _).reg = some inputs.rhsVal from two.rhsHeld,
            regOpOf_eval selected]
          rfl)
  all_goals
    rename_i imm himm
    obtain ⟨s1, lhsOut⟩ := riscSel.toReg_lhs body ops
    simpa [kit, moves, scratch0, List.append_assoc] using
      Runs.finishStep dstEq body locOk lhsOut.run (by simp [kit, moves, scratch0]) rfl
        (by
          simp [execBasic, show s1.regs (toReg .x16 _).reg = some inputs.lhsVal from lhsOut.lhsHeld,
            ← regOpOf_eval selected, RegOp.eval, smallImm_val himm ops.rhsHeld]
          rfl)

/-- Comparison binary patterns compute `op.eval` into `site.dst` via `compare` and `cset`. -/
private theorem bin_cset_runs {site : target.PatSite} {inputs : target.BinInputs} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {op : BinOp} {cond : Cond},
      InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        BinOperands site inputs →
        condOfBinOp op = some cond →
        ∃ next,
          StraightBin site
            (selectCset cond site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
            (op.eval inputs.lhsVal inputs.rhsVal) next := by
  intro op cond body locOk ops selected
  obtain ⟨s1, lhsOut⟩ := riscSel.toReg_lhs body ops
  obtain ⟨s2, run2, flags⟩ :=
    Runs.compare lhsOut.body lhsOut.lhsHeld (toReg_ne ops.lhsOk).2 lhsOut.rhsHeld
  obtain ⟨holds, eval, value⟩ := condOfBinOp_eval selected inputs.lhsVal inputs.rhsVal
  simpa [selectCset, kit, moves, scratch0, List.append_assoc] using
    Runs.finishStep dstEq body locOk (lhsOut.run.append run2) (by simp [kit, moves, scratch0]) rfl
      (instr := .cset (resultReg site.dst) cond)
      (by
        simp [execBasic, show cond.eval s2.flags = some holds by rwa [flags], ← value]
        rfl)

/-- Appending a `movz x30, #imm, lsl #0` instruction extends a straight run. -/
private theorem Runs.then_movzX30 {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) (imm : Nat) :
    Runs (pre ++ [.movz .x30 imm 0]) (regs ++ [.x30]) [] state
      (mid.setReg .x30 (BitVec.ofNat 64 imm)) :=
  Runs.then_setReg run (u := ⟨.movz .x30 imm 0, .x30, BitVec.ofNat 64 imm⟩)
    ⟨rfl, by
      simp [execBasic]
      rfl, show Reg.x30 ≠ .sp by decide⟩

/-- Appending the two-instruction load of `0xffff_ffff` into `x30` extends a straight run. -/
private theorem Runs.loadM32 {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) :
    Runs (pre ++ [.movz .x30 0xffff 0] ++ [.movk .x30 0xffff 1]) (regs ++ [.x30] ++ [.x30]) [] state
      ((mid.setReg .x30 (BitVec.ofNat 64 0xffff)).setReg .x30 (BitVec.ofNat 64 (2 ^ 32 - 1))) := by
  have hmask :
    (BitVec.ofNat 64 0xffff &&& ~~~wideMask 1) ||| BitVec.ofNat 64 (0xffff * 2 ^ 16) =
      BitVec.ofNat 64 (2 ^ 32 - 1) := by
    decide
  have step1 := Runs.then_movzX30 run 0xffff
  exact
    Runs.then_setReg step1 (u := ⟨.movk .x30 0xffff 1, .x30, BitVec.ofNat 64 (2 ^ 32 - 1)⟩)
      ⟨rfl, by
        simp [execBasic, hmask]
        rfl, show Reg.x30 ≠ .sp by decide⟩

/-- Appending a 3-register arithmetic instruction to a straight run when both sources hold known
words in `mid`. -/
private theorem Runs.then_regOp {pre : List Instr} {regs : List Reg} {state mid : MachState}
    (run : Runs pre regs [] state mid) :
    ∀ (op : RegOp) (dst lhs rhs : Reg) {x y : BitVec 64},
      dst ≠ .sp →
        mid.regs lhs = some x →
        mid.regs rhs = some y →
        Runs (pre ++ [.reg op dst lhs rhs]) (regs ++ [dst]) [] state
          (mid.setReg dst (op.eval x y)) :=
  fun op dst lhs rhs x y notSp lhsHeld rhsHeld =>
  Runs.then_setReg run (u := ⟨.reg op dst lhs rhs, dst, op.eval x y⟩)
    ⟨rfl, by
      simp [execBasic, lhsHeld, rhsHeld]
      rfl, notSp⟩

/-- Moves `inputs.lhs` into `scratch0` and `inputs.rhs` into `scratch1` sequentially. -/
private theorem Runs.moveBothScratch {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    Runs
      (moveTo (.reg scratch0) (site.ctx.src inputs.lhs) ++
        moveTo (.reg scratch1) (site.ctx.src inputs.rhs))
      [scratch0, scratch1] [] site.state
      ((site.state.setReg scratch0 inputs.lhsVal).setReg scratch1 inputs.rhsVal) := by
  have lhsIn := Runs.moveToReg body (show scratch0 ≠ .sp by decide) ops.lhsHeld
  have rhsKept :=
    (riscSel.srcValue_kept lhsIn.2 lhsIn.1.sp
          (riscSel.operand_apart ops.rhsOk (by simp [scratch0]))).trans
      ops.rhsHeld
  have rhsIn :=
    Runs.moveToReg (body.of_writes ⟨_, _, lhsIn.2, lhsIn.1.sp⟩) (show scratch1 ≠ .sp by decide)
      rhsKept
  exact lhsIn.append rhsIn

/-- The `rol32` binary pattern computes `BinOp.eval .rol32` into `site.dst`. -/
private theorem bin_rol32_runs {site : target.PatSite} {inputs : target.BinInputs} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst) :
    InBody target site.base site.ctx.frame.stackBytes site.state →
      target.LocOk site.ctx.frame dst →
      BinOperands site inputs →
      ∃ next,
        StraightBin site (selectRol32 site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
          (BinOp.eval .rol32 inputs.lhsVal inputs.rhsVal) next := by
  intro body locOk ops
  let x := inputs.lhsVal
  let y := inputs.rhsVal
  let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
  let x32 : BitVec 64 := x &&& m32
  let k : BitVec 64 := y &&& BitVec.ofNat 64 31
  let nk : BitVec 64 := BitVec.ofNat 64 32 - k
  have r1 := Runs.loadM32 (Runs.moveBothScratch body ops)
  have r2 :=
    r1.then_regOp .and scratch0 scratch0 .x30 (x := x) (y := m32) (by decide)
      (by simp [scratch0, scratch1, x]) (by simp [m32])
  have r4 :=
    (r2.then_movzX30 31).then_regOp .and scratch1 scratch1 .x30 (x := y) (y := BitVec.ofNat 64 31)
      (by decide) (by simp [scratch0, scratch1, y]) (by simp)
  have r6 :=
    (r4.then_movzX30 32).then_regOp .sub .x30 .x30 scratch1 (x := BitVec.ofNat 64 32) (y := k)
      (by decide) (by simp) (by simp [scratch1, RegOp.eval, k])
  have r7 :=
    r6.then_regOp .lsrv .x30 scratch0 .x30 (x := x32) (y := nk) (by decide)
      (by simp [scratch0, scratch1, RegOp.eval, x32]) (by simp [RegOp.eval, nk])
  have r8 :=
    r7.then_regOp .lslv scratch0 scratch0 scratch1 (x := x32) (y := k) (by decide)
      (by simp [scratch0, scratch1, RegOp.eval, x32]) (by simp [scratch0, scratch1, RegOp.eval, k])
  have r10 :=
    (r8.then_regOp .orr scratch0 scratch0 .x30 (x := x32 <<< (k.toNat % 64)) (y :=
        x32 >>> (nk.toNat % 64)) (by decide) (by simp [scratch0, RegOp.eval])
        (by simp [scratch0, RegOp.eval])).loadM32
  simpa [selectRol32, List.append_assoc] using
    Runs.finishStep dstEq body locOk r10 (by simp [scratch0, scratch1]) rfl (instr :=
      .reg .and (resultReg site.dst) scratch0 .x30) (value := BinOp.eval .rol32 x y)
      (by
        simp [execBasic, scratch0, RegOp.eval, ← rol32_bitvec_64 x y, m32, x32, k, nk]
        rfl)

/-- Remainder formula proving the `msub`-and-mask sequence equals `op.eval` for `urem` and
`srem`. -/
private theorem rem_value {op : BinOp} (isRem : op = .urem ∨ op = .srem) (x y : BitVec 64) :
    (x - (divOfRem op).eval x y * y) * (if y = 0 then 0 else 1) = op.eval x y := by
  rcases isRem with rfl | rfl <;> by_cases zero : y = 0 <;>
    simp_all [divOfRem, RegOp.eval, BinOp.eval, sub_udiv_mul, sub_sdiv_mul]

/-- The remainder binary pattern computes `urem` or `srem` into `site.dst`. -/
private theorem bin_rem_runs {site : target.PatSite} {inputs : target.BinInputs} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {op : BinOp},
      InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        BinOperands site inputs →
        (op = .urem ∨ op = .srem) →
        ∃ next,
          StraightBin site
            (selectRem (divOfRem op) site.dst (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
            (op.eval inputs.lhsVal inputs.rhsVal) next := by
  intro op body locOk ops isRem
  let x := inputs.lhsVal
  let y := inputs.rhsVal
  have r1 :=
    (Runs.moveBothScratch body ops).then_regOp (divOfRem op) .x30 scratch0 scratch1 (x := x) (y :=
      y) (by decide) (by simp [scratch0, scratch1, x]) (by simp [scratch1, y])
  have r2 :=
    Runs.then_setReg r1 (u :=
      ⟨.msub scratch0 .x30 scratch1 scratch0, scratch0, x - (divOfRem op).eval x y * y⟩)
      ⟨rfl, by
        simp [execBasic, scratch0, scratch1, x, y]
        rfl, show scratch0 ≠ .sp by decide⟩
  have r4 :=
    Runs.then_setReg
      (Runs.then_flags r2 (instr := .cmpImm scratch1 0) (flags := Flags.ofCompare y 0) rfl
        (by simp [execBasic, scratch0, scratch1, y]))
      (u := ⟨.cset .x30 .ne, .x30, if y = 0 then 0 else 1⟩)
      ⟨rfl, by by_cases zero : y = 0 <;> simp [execBasic, Cond.eval, Flags.ofCompare, zero] <;> rfl,
        show Reg.x30 ≠ .sp by decide⟩
  simpa [selectRem, List.append_assoc] using
    Runs.finishStep dstEq body locOk r4 (by simp [scratch0, scratch1]) rfl (instr :=
      .reg .mul (resultReg site.dst) scratch0 .x30) (value := op.eval x y)
      (by
        simp [execBasic, scratch0, ← rem_value isRem x y]
        rfl)

/-- A binary operation puts its value in `site.dst` and satisfies `BinDoneSite`. -/
public theorem bin_runs (site : target.PatSite) (inputs : target.BinInputs) (op : BinOp) :
    ∀ {dst : Loc Reg},
      site.dst = site.ctx.spot dst →
        InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        BinOperands site inputs →
        BinDoneSite site
          (target.kit.bin site.ctx site.pc site.dst op (site.ctx.src inputs.lhs)
            (site.ctx.src inputs.rhs))
          (op.eval inputs.lhsVal inputs.rhsVal) := by
  intro dst dstEq body locOk ops
  have straight :
    ∃ next,
      StraightBin site (selectBin site.dst op (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
        (op.eval inputs.lhsVal inputs.rhsVal) next := by
    unfold selectBin
    cases hreg : regOpOf op with
    | some regOp => exact bin_regOp_runs dstEq body locOk ops hreg
    | none =>
      cases hcond : condOfBinOp op with
      | some cond => exact bin_cset_runs dstEq body locOk ops hcond
      | none =>
        by_cases hrol : op = .rol32
        · subst hrol
          simpa using bin_rol32_runs dstEq body locOk ops
        · have isRem : op = .urem ∨ op = .srem := by
            cases op <;> simp [regOpOf, condOfBinOp] at hreg hcond <;>
              first
              | exact .inl rfl
              | exact .inr rfl
              | exact absurd rfl hrol
          simpa [hrol] using bin_rem_runs dstEq body locOk ops isRem
  obtain ⟨next, ev⟩ := straight
  exact ⟨next, BinOutcome.ofStraight (by simpa [kit] using ev)⟩

/-! ## Label-free pieces and remaining body patterns -/

/-- A label is not among the instructions of a source brought into a register. -/
@[simp]
public theorem label_not_mem_toReg (scratch : Reg) (src : Src) (l : Nat) :
    Instr.label l ∉ (toReg scratch src).code := by
  rcases src with (r | o) | imm <;> simp [A64.toReg] <;> exact fun h => moveTo_plain _ _ _ h l rfl

/-- `finish` defines no label. -/
@[simp]
public theorem label_not_mem_finish (dst : Spot) (l : Nat) : Instr.label l ∉ finish dst := fun h =>
  moveTo_plain _ _ _ h l rfl

/-- `addressFor` defines no label. -/
@[simp]
public theorem label_not_mem_addressFor (width : Width) (base : Reg) (offset l : Nat) :
    Instr.label l ∉ (addressFor width base offset).code := by
  simp only [addressFor]
  split <;> (try split) <;> simp

/-- `compare` defines no label. -/
@[simp]
public theorem label_not_mem_compare (lhs : Reg) (rhs : Src) (l : Nat) :
    Instr.label l ∉ compare lhs rhs := by
  simp only [compare]
  split <;> (try split) <;> simp

/-- Every label instruction emitted by `target.kit.bin` uses `ctx.freshBase + pc`. -/
public theorem bin_labels (ctx : SelCtx) (pc : Nat) (dst : Spot) (op : BinOp) :
    ∀ lhs rhs instr,
      instr ∈ target.kit.bin ctx pc dst op lhs rhs →
        ∀ l, target.ctl instr = .label l → l = ctx.freshBase + pc := by
  intro lhs rhs instr mem l isLabel
  rw [target_ctl_label] at isLabel
  subst isLabel
  have hmove : ∀ d src, Instr.label l ∉ moveTo d src := fun d src h => moveTo_plain d src _ h l rfl
  simp only [kit, selectBin] at mem
  split at mem <;> simp only [selectRegOp, selectCset, selectRem, selectRol32] at mem <;>
    (repeat' split at mem) <;>
    simp [hmove] at mem

/-- The address of a frame word goes to `site.dst` as a `StraightBin` run. -/
public theorem frameAddr_runs {site : target.PatSite} {dst : Loc Reg} (total : Nat)
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {code : List Instr},
      target.kit.frameAddr site.ctx site.dst total = .ok code →
        InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        ∃ next, StraightBin site code (BitVec.ofNat 64 (site.base.toNat + total)) next := by
  intro code selected body locOk
  cases selected
  have sum : site.base + BitVec.ofNat 64 total = BitVec.ofNat 64 (site.base.toNat + total) :=
    BitVec.eq_of_toNat_eq (by simp)
  have sp : site.state.regs .sp = some site.base := body.sp
  unfold selectFrameAddr
  split
  · simpa using
      Runs.finishStep dstEq body locOk (.nil (t := target) (regs := []) site.state) (by simp) rfl
        (instr := .addImm (resultReg site.dst) .sp total) (value :=
        BitVec.ofNat 64 (site.base.toNat + total))
        (by
          simp [execBasic, sp, sum]
          rfl)
  · have props := riscSel.locOk_dst locOk
    have resultNotX17 : resultReg site.dst ≠ .x17 := by
      rw [dstEq]
      simpa [kit, moves, scratch1] using props.resultNotMove
    have preStep :=
      Runs.then_setReg (Runs.movImm (dst := scratch1) (by decide) site.state total) (u :=
        ⟨.addImm (resultReg site.dst) .sp 0, resultReg site.dst, site.base⟩)
        ⟨rfl, by
          simp [execBasic, scratch1, sp]
          rfl, by
          rw [dstEq]
          simpa using props.resultNotSp⟩
    simpa [List.append_assoc] using
      Runs.finishStep dstEq body locOk preStep
        (by rcases site.dst with _ | _ <;> simp [scratch1, resultReg, scratch0, SelTarget.spotRegs])
        rfl (instr := .reg .add (resultReg site.dst) (resultReg site.dst) scratch1) (value :=
        BitVec.ofNat 64 (site.base.toNat + total))
        (by
          simp [execBasic, scratch1, resultNotX17.symm, RegOp.eval, sum]
          rfl)

/-- A load puts the word it reads in `site.dst` as a `StraightBin` run. -/
public theorem load_runs {site : target.PatSite} {dst : Loc Reg} (width : Width) (offset : Nat)
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {addr : Lin.Operand (Loc Reg)} {code : List Instr} {addrVal value : BitVec 64},
      target.kit.load site.ctx site.dst width (site.ctx.src addr) offset = .ok code →
        InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        target.OperandOk site.ctx.frame addr →
        target.srcValue site.state (site.ctx.src addr) = some addrVal →
        loadWord 64 (target.mem site.state) width.bytes (effectiveAddr addrVal offset) =
          some value →
        ∃ next, StraightBin site code value next := by
  intro addr code addrVal value selected body locOk addrOk addrHeld loaded
  cases selected
  obtain ⟨_, _, addrOut⟩ := Runs.address body width offset addrOk addrHeld
  simpa [selectLoad] using
    Runs.ldrAt dstEq body locOk addrOut (by simpa [effectiveAddr] using loaded)

/-- A store writes memory as Lin's store does and changes only scratch registers. -/
public theorem store_runs {ctx : SelCtx} {base : BitVec 64} {state : MachState} (width : Width)
    (offset : Nat) (body : InBody target base ctx.frame.stackBytes state) :
    ∀ {addr src : Lin.Operand (Loc Reg)} {code : List Instr} {addrVal val : BitVec 64}
      {mem : Memory},
      target.kit.store ctx width (ctx.src addr) offset (ctx.src src) = .ok code →
        target.OperandOk ctx.frame addr →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src addr) = some addrVal →
        target.srcValue state (ctx.src src) = some val →
        storeWord (target.mem state) width.bytes (effectiveAddr addrVal offset) val = some mem →
        ∃ next, StoreOut target code state mem next := by
  intro addr src code addrVal val mem selected addrOk srcOk addrHeld srcHeld stored
  cases selected
  obtain ⟨_, _, addrOut⟩ := Runs.address body width offset addrOk addrHeld
  simpa [selectStore, List.append_assoc] using
    Runs.strAt body addrOut srcOk srcHeld (by simpa [effectiveAddr] using stored)

/-- A conditional jump on a register or frame word ends in a branch taken when it is nonzero. -/
public theorem jnz_runs {site : target.PatSite} {loc : Loc Reg} {label : Nat} {value : BitVec 64}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (held : target.spotValue site.state (site.ctx.spot loc) = some value) :
    ∃ out : BranchData target,
      BranchOut target (target.kit.jnz (.loc (site.ctx.spot loc)) label) label (value != 0)
        site.state out := by
  obtain ⟨s1, run1, condIn⟩ :=
    riscSel.toReg_runs body (.inl rfl) (src := .loc (site.ctx.spot loc)) held
  have condIn' : s1.regs (A64.toReg scratch0 (.loc (site.ctx.spot loc))).reg = some value := condIn
  have run :=
    Runs.then_flags run1 (instr := .cmpImm (A64.toReg scratch0 (.loc (site.ctx.spot loc))).reg 0)
      (flags := Flags.ofCompare value 0) rfl (by simp [execBasic, condIn'])
  exact
    ⟨⟨_, .bcond .ne label, fun s => Cond.ne.eval s.flags, _⟩,
      { codeEq := by simp [kit, moves]
        branchCtl := rfl
        ran := run.1
        holdsEq := by simp [Cond.eval, Flags.ofCompare, bne]
        writes := ⟨_, run.2, by simp [kit, moves, regConv, scratch0]⟩ }⟩

/-- A comparison and jump ends in a branch taken when the comparison holds. -/
public theorem jcmp_runs {site : target.PatSite} {inputs : target.BinInputs} (cmp : Lin.Cmp)
    (label : Nat) (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    ∃ out : BranchData target,
      BranchOut target
        (target.kit.jcmp cmp (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) label) label
        (cmp.eval inputs.lhsVal inputs.rhsVal) site.state out := by
  obtain ⟨s1, lhsOut⟩ := riscSel.toReg_lhs body ops
  obtain ⟨s2, run2, flags⟩ :=
    Runs.compare lhsOut.body lhsOut.lhsHeld (toReg_ne ops.lhsOk).2 lhsOut.rhsHeld
  exact
    ⟨⟨_, .bcond (condOfCmp cmp) label, fun s => (condOfCmp cmp).eval s.flags, s2⟩,
      { codeEq := by simp [kit, moves]
        branchCtl := rfl
        ran := (lhsOut.run.append run2).1
        holdsEq := by simp [flags, condOfCmp_eval]
        writes := ⟨_, (lhsOut.run.append run2).2, by simp [kit, moves, regConv, scratch0]⟩ }⟩

end Millipede.A64
