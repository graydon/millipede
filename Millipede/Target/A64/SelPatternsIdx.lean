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

/-- Data inputs for an AArch64 indexed-load selection pattern. This is data. -/
public structure IdxLoadTask where
  /-- width of the loaded value -/
  width : Width
  /-- log2 index scale factor -/
  scale : Nat
  /-- byte offset added after indexing -/
  offset : Nat
  /-- selected instruction sequence -/
  code : List Instr
  /-- word read from memory -/
  value : BitVec 64

/-- An indexed load puts the word it reads in `b.site.dst` as a `StraightBin` run. -/
public theorem loadIdx_runs {b : BinSite target} {task : IdxLoadTask}
    (dstReady : BodyDstReady target b.site b.dst)
    (selected :
      target.kit.loadIdx b.site.ctx b.site.dst task.width (b.site.ctx.src b.inputs.lhs)
          (b.site.ctx.src b.inputs.rhs) task.scale task.offset =
        .ok task.code)
    (ops : BinOperands b.site b.inputs)
    (loaded :
      loadWord 64 (target.mem b.site.state) task.width.bytes
          (Lin.indexedAddr b.inputs.lhsVal b.inputs.rhsVal task.scale task.offset) =
        some task.value) :
    ∃ next, StraightBin b.site task.code task.value next := by
  have hcode := Except.ok.inj selected
  rw [← hcode]
  unfold selectLoadIdx
  split
  · rename_i scaled shift
    obtain ⟨s2, bi⟩ := riscSel.toReg_two false dstReady.body ops
    have hidx := idx_addr (toReg_ne ops.lhsOk).1 shift bi.lhsHeld bi.rhsHeld
    obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
    have hoff' :
      s2.idxOffset task.width (toReg scratch1 (b.site.ctx.src b.inputs.rhs)).reg scaled =
        some off :=
      hoff
    have hmem2 : s2.mem = b.site.state.mem := bi.ran.2.mem_eq
    have loaded2 :
      loadWord 64 s2.mem task.width.bytes
          (Lin.indexedAddr b.inputs.lhsVal b.inputs.rhsVal task.scale task.offset) =
        some task.value := by
      rw [hmem2]
      exact loaded
    simpa [kit, moves, scratch0, scratch1, List.append_assoc] using
      Runs.finishStep dstReady (instr :=
        .ldrIdx task.width (resultReg b.site.dst) (toReg scratch0 (b.site.ctx.src b.inputs.lhs)).reg
          (toReg scratch1 (b.site.ctx.src b.inputs.rhs)).reg scaled)
        (value := task.value)
        ⟨bi.ran, by simp [kit, moves, scratch0, scratch1], rfl, by
          simp [execBasic, MachState.load, hoff', haddr, loaded2]
          rfl⟩
  · obtain ⟨_, _, out⟩ := addrIdxAt dstReady.body ops task.scale task.width task.offset
    simpa [scratch0, List.append_assoc] using
      Runs.ldrAt dstReady out (by simpa [Lin.indexedAddr, effectiveAddr] using loaded)

/-- Data inputs for an AArch64 indexed-store selection pattern. This is data. -/
public structure IdxStoreTask where
  /-- selection site holding context, frame base, and entry state -/
  site : target.PatSite
  /-- base and index operands and their evaluated words -/
  inputs : target.BinInputs
  /-- width of the stored value -/
  width : Width
  /-- log2 index scale factor -/
  scale : Nat
  /-- byte offset added after indexing -/
  offset : Nat
  /-- stored value operand -/
  src : Lin.Operand (Loc Reg)
  /-- selected instruction sequence -/
  code : List Instr
  /-- evaluated stored value word -/
  val : BitVec 64
  /-- resulting memory after the store -/
  mem : Memory

/-- An indexed store writes memory as Lin's store does and changes only scratch registers. -/
public theorem storeIdx_runs {task : IdxStoreTask}
    (body : InBody target task.site.base task.site.ctx.frame.stackBytes task.site.state)
    (ops : BinOperands task.site task.inputs)
    (selected :
      target.kit.storeIdx task.site.ctx task.width (task.site.ctx.src task.inputs.lhs)
          (task.site.ctx.src task.inputs.rhs) task.scale task.offset (task.site.ctx.src task.src) =
        .ok task.code)
    (ready :
      StrAtReady task.site.ctx task.site.state task.width
        (Lin.indexedAddr task.inputs.lhsVal task.inputs.rhsVal task.scale task.offset) task.src
        task.val task.mem) :
    ∃ next, StoreOut target task.code task.site.state task.mem next := by
  have hcode := Except.ok.inj selected
  rw [← hcode]
  unfold selectStoreIdx
  split
  · rename_i scaled r shift srcIs
    obtain ⟨s2, bi⟩ := riscSel.toReg_two false body ops
    have hidx := idx_addr (toReg_ne ops.lhsOk).1 shift bi.lhsHeld bi.rhsHeld
    obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
    have hoff' :
      s2.idxOffset task.width (toReg scratch1 (task.site.ctx.src task.inputs.rhs)).reg scaled =
        some off :=
      hoff
    have rHeld : s2.regs r = some task.val :=
      (bi.ran.2.regs r
            (riscSel.operand_apart ready.srcOk (by simp [kit, moves, scratch0, scratch1]) r
              srcIs)).trans
        (by simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue] using ready.srcHeld)
    have hmem2 : s2.mem = task.site.state.mem := bi.ran.2.mem_eq
    have stored2 :
      storeWord s2.mem task.width.bytes
          (Lin.indexedAddr task.inputs.lhsVal task.inputs.rhsVal task.scale task.offset) task.val =
        some task.mem := by
      rw [hmem2]
      exact ready.stored
    simpa [kit, moves, scratch0, scratch1, List.append_assoc] using
      Runs.finishStore bi.ran (instr :=
        .strIdx task.width r (toReg scratch0 (task.site.ctx.src task.inputs.lhs)).reg
          (toReg scratch1 (task.site.ctx.src task.inputs.rhs)).reg scaled)
        ⟨by simp [kit, moves, regConv, scratch0, scratch1], rfl, ready.stored, by
          simp [execBasic, MachState.store, hoff', haddr, rHeld, stored2]⟩
  · obtain ⟨_, _, out⟩ := addrIdxAt body ops task.scale task.width task.offset
    simpa [scratch0, List.append_assoc] using
      Runs.strAt body out
        ⟨ready.srcOk, ready.srcHeld, by simpa [Lin.indexedAddr, effectiveAddr] using ready.stored⟩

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
