module

public import Millipede.Target.A64.SelPatternsFrame

/-!
# AArch64's indexed loads and stores

`loadIdx_runs`, `storeIdx_runs`, and `idx_noLabels` supply the indexed-memory fields of
`SelTarget.Patterns` for Lin's `loadIdx` and `storeIdx`, reusing `riscSel.toReg_two`,
`Runs.finishStep`, and `Runs.finishStore` from `FixedAsmRuns` and `SelPatternsOps`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody PatSite BinInputs BinOperands StraightBin StoreOut)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-- A register offset that reaches the address has no offset beside it, and the index's factor
is `2^scale`. -/
private theorem idxShift_some {width : Width} {scale offset : Nat} {scaled : Bool}
    (h : idxShift width scale offset = some scaled) :
    offset = 0 ∧ (if scaled then width.bytes else 1) = 2 ^ scale := by
  simp only [idxShift] at h
  split at h
  · cases h
  split at h
  · cases h
    simp_all
  · split at h <;> cases h
    simp_all

/-- `addrIdx` puts `inputs.lhsVal + inputs.rhsVal * 2^scale` in `x16`, writing only `x16` and
`x17`. -/
private theorem Runs.addrIdx {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) (scale : Nat) :
    ∃ next,
      Runs (addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) scale) [.x16, .x17] []
          site.state next ∧
        next.regs .x16 = some (inputs.lhsVal + inputs.rhsVal * BitVec.ofNat 64 (2 ^ scale)) := by
  let x := inputs.lhsVal
  let y := inputs.rhsVal
  obtain ⟨s1, run1, iIn⟩ := riscSel.toReg_runs body (.inr rfl) ops.rhsHeld
  have iIn' : s1.regs (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg = some y := iIn
  have iNotX16 : (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg ≠ .x16 :=
    List.ne_of_not_mem_cons (riscSel.toReg_not_mem ops.rhsOk (regs := [.x16]) (by decide))
  have run123 :=
    Runs.then_setReg (run1.append (Runs.movImm (dst := scratch0) (by decide) s1 (2 ^ scale))) (u :=
      ⟨.reg .mul scratch0 (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg scratch0, scratch0,
        y * BitVec.ofNat 64 (2 ^ scale)⟩)
      ⟨rfl, by
        simp [execBasic, iIn', iNotX16, scratch0, RegOp.eval]
        rfl, show scratch0 ≠ .sp by decide⟩
  have bKept :=
    (riscSel.srcValue_kept run123.2 run123.1.sp
          (riscSel.operand_apart ops.lhsOk (by simp [kit, moves, scratch0, scratch1]))).trans
      ops.lhsHeld
  obtain ⟨s4, run4, bIn⟩ :=
    riscSel.toReg_runs (body.of_writes ⟨_, _, run123.2, run123.1.sp⟩) (.inr rfl) bKept
  have bIn' : s4.regs (A64.toReg scratch1 (site.ctx.src inputs.lhs)).reg = some x := bIn
  have scaledKept : s4.regs scratch0 = some (y * BitVec.ofNat 64 (2 ^ scale)) :=
    (run4.2.regs _ (by simp [kit, moves, scratch0, scratch1])).trans (by simp)
  have full :=
    (Runs.then_setReg (run123.append run4) (u :=
          ⟨.reg .add scratch0 (A64.toReg scratch1 (site.ctx.src inputs.lhs)).reg scratch0, scratch0,
            x + y * BitVec.ofNat 64 (2 ^ scale)⟩)
          ⟨rfl, by
            simp [execBasic, bIn', scaledKept, RegOp.eval]
            rfl, show scratch0 ≠ .sp by decide⟩).mono
      (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp [kit, moves, scratch0, scratch1])
      (by simp)
  exact ⟨_, by simpa [A64.addrIdx, kit, moves, scratch0, scratch1] using full, by simp [x, y]⟩

/-- The address of a register-offset access is Lin's indexed address. -/
private theorem idx_addr {state : MachState} {baseReg indexReg : Reg} {baseVal indexVal : BitVec 64}
    (notSp : baseReg ≠ .sp) :
    ∀ {width : Width} {scale offset : Nat} {scaled : Bool},
      idxShift width scale offset = some scaled →
        state.regs baseReg = some baseVal →
        state.regs indexReg = some indexVal →
        (state.idxOffset width indexReg scaled).bind (state.addr baseReg) =
          some (Lin.indexedAddr baseVal indexVal scale offset) := by
  intro width scale offset scaled shift baseHeld indexHeld
  obtain ⟨hoff, factor⟩ := idxShift_some shift
  simp [MachState.idxOffset, indexHeld, MachState.addr_reg notSp baseHeld, factor, hoff,
    Lin.indexedAddr, effectiveAddr]

/-- Computing `addrIdx` followed by `addressFor` produces a base register satisfying `AddrOut`
for the indexed address. -/
private theorem addrIdxAt {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    ∀ (scale : Nat) (width : Width) (offset : Nat),
      let at_ := addressFor width .x16 offset
      ∃ next b',
        AddrOut site.state
          (addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) scale ++ at_.code) at_
          (inputs.lhsVal + inputs.rhsVal * BitVec.ofNat 64 (2 ^ scale) + BitVec.ofNat 64 offset)
          next b' := by
  intro scale width offset
  obtain ⟨_, run1, sum⟩ := Runs.addrIdx body ops scale
  obtain ⟨_, b', out⟩ := addressAt_runs sum (by decide) (by decide) width offset
  exact
    ⟨_, b',
      { ran :=
          (run1.append out.ran).mono (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp)
            (by simp)
        baseHeld := out.baseHeld
        addrEq := out.addrEq
        baseNotSp := out.baseNotSp
        baseNotX17 := out.baseNotX17 }⟩

/-- An indexed load puts the word it reads in `site.dst` as a `StraightBin` run. -/
public theorem loadIdx_runs {site : target.PatSite} {inputs : target.BinInputs} {dst : Loc Reg}
    (dstEq : site.dst = site.ctx.spot dst) :
    ∀ {width : Width} {scale offset : Nat} {code : List Instr} {value : BitVec 64},
      target.kit.loadIdx site.ctx site.dst width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
            scale offset =
          .ok code →
        InBody target site.base site.ctx.frame.stackBytes site.state →
        target.LocOk site.ctx.frame dst →
        BinOperands site inputs →
        loadWord 64 (target.mem site.state) width.bytes
            (Lin.indexedAddr inputs.lhsVal inputs.rhsVal scale offset) =
          some value →
        ∃ next, StraightBin site code value next := by
  intro width scale offset code value selected body locOk ops loaded
  cases selected
  unfold selectLoadIdx
  split
  · rename_i scaled shift
    obtain ⟨s2, bi⟩ := riscSel.toReg_two false body ops
    have hidx := idx_addr (toReg_ne ops.lhsOk).1 shift bi.lhsHeld bi.rhsHeld
    obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
    have hoff' :
      s2.idxOffset width (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled = some off := hoff
    have hmem2 : s2.mem = site.state.mem := bi.ran.2.mem_eq
    have loaded2 :
      loadWord 64 s2.mem width.bytes (Lin.indexedAddr inputs.lhsVal inputs.rhsVal scale offset) =
        some value := by
      rw [hmem2]
      exact loaded
    simpa [kit, moves, scratch0, scratch1, List.append_assoc] using
      Runs.finishStep dstEq body locOk bi.ran (by simp [kit, moves, scratch0, scratch1]) rfl
        (instr :=
        .ldrIdx width (resultReg site.dst) (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled)
        (value := value)
        (by
          simp [execBasic, MachState.load, hoff', haddr, loaded2]
          rfl)
  · obtain ⟨_, _, out⟩ := addrIdxAt body ops scale width offset
    simpa [scratch0, List.append_assoc] using
      Runs.ldrAt dstEq body locOk out (by simpa [Lin.indexedAddr, effectiveAddr] using loaded)

/-- An indexed store writes memory as Lin's store does and changes only scratch registers. -/
public theorem storeIdx_runs {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    ∀ {width : Width} {scale offset : Nat} {src : Lin.Operand (Loc Reg)} {code : List Instr}
      {val : BitVec 64} {mem : Memory},
      target.kit.storeIdx site.ctx width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) scale
            offset (site.ctx.src src) =
          .ok code →
        target.OperandOk site.ctx.frame src →
        target.srcValue site.state (site.ctx.src src) = some val →
        storeWord (target.mem site.state) width.bytes
            (Lin.indexedAddr inputs.lhsVal inputs.rhsVal scale offset) val =
          some mem →
        ∃ next, StoreOut target code site.state mem next := by
  intro width scale offset src code val mem selected srcOk srcHeld stored
  cases selected
  unfold selectStoreIdx
  split
  · rename_i scaled r shift srcIs
    obtain ⟨s2, bi⟩ := riscSel.toReg_two false body ops
    have hidx := idx_addr (toReg_ne ops.lhsOk).1 shift bi.lhsHeld bi.rhsHeld
    obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
    have hoff' :
      s2.idxOffset width (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled = some off := hoff
    have rHeld : s2.regs r = some val :=
      (bi.ran.2.regs r
            (riscSel.operand_apart srcOk (by simp [kit, moves, scratch0, scratch1]) r srcIs)).trans
        (by simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue] using srcHeld)
    have hmem2 : s2.mem = site.state.mem := bi.ran.2.mem_eq
    have stored2 :
      storeWord s2.mem width.bytes (Lin.indexedAddr inputs.lhsVal inputs.rhsVal scale offset) val =
        some mem := by
      rw [hmem2]
      exact stored
    simpa [kit, moves, scratch0, scratch1, List.append_assoc] using
      Runs.finishStore bi.ran (by simp [kit, moves, regConv, scratch0, scratch1]) rfl stored
        (instr :=
        .strIdx width r (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled)
        (by simp [execBasic, MachState.store, hoff', haddr, rHeld, stored2])
  · obtain ⟨_, _, out⟩ := addrIdxAt body ops scale width offset
    simpa [scratch0, List.append_assoc] using
      Runs.strAt body out srcOk srcHeld (by simpa [Lin.indexedAddr, effectiveAddr] using stored)

/-- The indexed accesses define no label. -/
public theorem idx_noLabels (ctx : SelCtx) :
    (∀ dst width b i scale offset code,
        target.kit.loadIdx ctx dst width b i scale offset = .ok code → target.NoLabels code) ∧
      (∀ width b i scale offset src code,
        target.kit.storeIdx ctx width b i scale offset src = .ok code → target.NoLabels code) :=
  ⟨fun dst width b i scale offset code s =>
    noLabels_of fun l => by
      cases s
      simp only [selectLoadIdx]
      split <;> simp [addrIdx],
    fun width b i scale offset src code s =>
    noLabels_of fun l => by
      cases s
      simp only [selectStoreIdx]
      split <;> simp [addrIdx]⟩

end Millipede.A64
