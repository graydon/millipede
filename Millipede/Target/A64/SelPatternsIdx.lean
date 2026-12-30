module

public import Millipede.Target.A64.SelPatternsFrame

/-!
# AArch64's indexed loads and stores

`loadIdx_runs`, `storeIdx_runs`, and `idx_noLabels` supply the indexed-memory fields of
`SelTarget.Patterns` for Lin's `loadIdx` and `storeIdx`. When a register offset reaches the
address, the base goes to `x16` and the index to `x17` when they are not in registers, and one
`ldr` or `str` reads or writes `[base, index, lsl #k]`; `idxShift_some` shows that the shift
equals Lin's scale. Otherwise `addrIdx` computes the address into `x16` via `Runs.addrIdx`, and
the access runs as a plain load or store through `addressAt_runs`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody PatSite BinInputs BinOperands StraightBin)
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

/-- The register that holds a Lin operand after `toReg` into `x17` is neither `sp` nor `x16`. -/
private theorem toReg1_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    (A64.toReg scratch1 (ctx.src op)).reg ≠ .sp ∧ (A64.toReg scratch1 (ctx.src op)).reg ≠ .x16 :=
  ⟨toReg_ne_of ok (by decide) (by decide), toReg_ne_of ok (by decide) (by decide)⟩

/-- Outcome of bringing a base operand into `x16` and an index operand into `x17`. This is
proof-only evidence. -/
private structure BaseIndexOut (site : target.PatSite) (inputs : target.BinInputs)
    (next : MachState) : Prop where
  /-- loading base and index runs straight writing at most `x16` and `x17` -/
  ran :
    Runs
      ((A64.toReg scratch0 (site.ctx.src inputs.lhs)).code ++
        (A64.toReg scratch1 (site.ctx.src inputs.rhs)).code)
      [.x16, .x17] [] site.state next
  /-- the base register holds `inputs.lhsVal` -/
  baseHeld : next.regs (A64.toReg scratch0 (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal
  /-- the index register holds `inputs.rhsVal` -/
  indexHeld : next.regs (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg = some inputs.rhsVal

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
  obtain ⟨s1, run1, iIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) body (mv :=
      ⟨scratch1, site.ctx.src inputs.rhs, y⟩) (show scratch1 ≠ .sp by decide) ops.rhsHeld
  dsimp only at run1 iIn
  have mulRan :
    execBasic (s1.setReg scratch0 (BitVec.ofNat 64 (2 ^ scale)))
        (s1.setReg scratch0 (BitVec.ofNat 64 (2 ^ scale))).pc
        (.reg .mul scratch0 (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg scratch0) =
      some
        ((s1.setReg scratch0 (BitVec.ofNat 64 (2 ^ scale))).setReg scratch0
          (y * BitVec.ofNat 64 (2 ^ scale))) := by
    simp [execBasic, iIn, (toReg1_ne ops.rhsOk).2, scratch0, RegOp.eval]
    rfl
  have run123 :=
    Runs.then_setReg (run1.append (Runs.movImm (dst := scratch0) (by decide) s1 (2 ^ scale))) (u :=
      ⟨.reg .mul scratch0 (A64.toReg scratch1 (site.ctx.src inputs.rhs)).reg scratch0, scratch0,
        y * BitVec.ofNat 64 (2 ^ scale)⟩)
      ⟨rfl, mulRan, show scratch0 ≠ .sp by decide⟩
  dsimp only at run123
  have bKept :=
    (srcValue_kept run123.2 run123.1.sp
          (operand_apart ops.lhsOk (by simp [scratch0, scratch1]))).trans
      ops.lhsHeld
  obtain ⟨s4, run4, bIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, _⟩)
      (body.of_writes ⟨_, _, run123.2, run123.1.sp⟩) (mv := ⟨scratch1, site.ctx.src inputs.lhs, x⟩)
      (show scratch1 ≠ .sp by decide) bKept
  dsimp only at run4 bIn
  have scaledKept : s4.regs scratch0 = some (y * BitVec.ofNat 64 (2 ^ scale)) :=
    (run4.2.regs _ (by simp [scratch0, scratch1])).trans (by simp)
  have addRan :
    execBasic s4 s4.pc
        (.reg .add scratch0 (A64.toReg scratch1 (site.ctx.src inputs.lhs)).reg scratch0) =
      some (s4.setReg scratch0 (x + y * BitVec.ofNat 64 (2 ^ scale))) := by
    simp [execBasic, bIn, scaledKept, RegOp.eval]
    rfl
  have full :=
    (Runs.then_setReg (run123.append run4) (u :=
          ⟨.reg .add scratch0 (A64.toReg scratch1 (site.ctx.src inputs.lhs)).reg scratch0, scratch0,
            x + y * BitVec.ofNat 64 (2 ^ scale)⟩)
          ⟨rfl, addRan, show scratch0 ≠ .sp by decide⟩).mono
      (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp [scratch0, scratch1]) (by simp)
  exact ⟨_, by simpa [A64.addrIdx, scratch0, scratch1] using full, by simp [x, y]⟩

/-- The base operand brought into `x16` and the index operand into `x17`, writing only `x16` and
`x17`. -/
private theorem Runs.baseIndex {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) : ∃ next, BaseIndexOut site inputs next := by
  obtain ⟨s1, run1, bIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, site.state⟩) body (mv :=
      ⟨scratch0, site.ctx.src inputs.lhs, inputs.lhsVal⟩) (show scratch0 ≠ .sp by decide)
      ops.lhsHeld
  dsimp only at run1 bIn
  have iKept :=
    (srcValue_kept run1.2 run1.1.sp (operand_apart ops.rhsOk (by simp [scratch0]))).trans
      ops.rhsHeld
  obtain ⟨s2, run2, iIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, s1⟩)
      (body.of_writes ⟨_, _, run1.2, run1.1.sp⟩) (mv :=
      ⟨scratch1, site.ctx.src inputs.rhs, inputs.rhsVal⟩) (show scratch1 ≠ .sp by decide) iKept
  dsimp only at run2 iIn
  exact
    ⟨s2,
      { ran :=
          (run1.append run2).mono (regs' := [.x16, .x17]) (words' := [])
            (by simp [scratch0, scratch1]) (by simp)
        baseHeld := (run2.2.regs _ (by simpa [scratch1] using (toReg_ne ops.lhsOk).2)).trans bIn
        indexHeld := iIn }⟩

/-- Parameters for checking a register-offset address calculation. This is data. -/
private structure IdxAddrSpec where
  /-- base register -/
  baseReg : Reg
  /-- index register -/
  indexReg : Reg
  /-- base register word -/
  baseVal : BitVec 64
  /-- index register word -/
  indexVal : BitVec 64
  /-- memory access width and byte offset -/
  access : MemAccess
  /-- shift scale exponent -/
  scale : Nat
  /-- whether the hardware scales the index by `access.width` -/
  scaled : Bool

/-- Preconditions for `idx_addr`. This is proof-only evidence. -/
private structure IdxAddrReady (state : MachState) (s : IdxAddrSpec) : Prop where
  /-- `idxShift` selected `s.scaled` -/
  shift : idxShift s.access.width s.scale s.access.offset = some s.scaled
  /-- the base register is not `sp` -/
  notSp : s.baseReg ≠ .sp
  /-- `s.baseReg` holds `s.baseVal` -/
  baseHeld : state.regs s.baseReg = some s.baseVal
  /-- `s.indexReg` holds `s.indexVal` -/
  indexHeld : state.regs s.indexReg = some s.indexVal

/-- The address of a register-offset access is Lin's indexed address. -/
private theorem idx_addr {state : MachState} {s : IdxAddrSpec} (ready : IdxAddrReady state s) :
    (state.idxOffset s.access.width s.indexReg s.scaled).bind (state.addr s.baseReg) =
      some (Lin.indexedAddr s.baseVal s.indexVal s.scale s.access.offset) := by
  obtain ⟨hoff, factor⟩ := idxShift_some ready.shift
  simp [MachState.idxOffset, ready.indexHeld, MachState.addr_reg ready.notSp ready.baseHeld, factor,
    hoff, Lin.indexedAddr, effectiveAddr]

/-- Computing `addrIdx` followed by `addressFor` produces a base register satisfying `AddrOut`
for the indexed address. -/
private theorem addrIdxAt {site : target.PatSite} {inputs : target.BinInputs}
    (body : InBody target site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) (scale : Nat) (acc : MemAccess) :
    let at_ := addressFor acc.width .x16 acc.offset
    ∃ next b',
      AddrOut site.state
        (addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) scale ++ at_.code) at_
        (inputs.lhsVal + inputs.rhsVal * BitVec.ofNat 64 (2 ^ scale) + BitVec.ofNat 64 acc.offset)
        next b' := by
  obtain ⟨_, run1, sum⟩ := Runs.addrIdx body ops scale
  obtain ⟨_, b', out⟩ := addressAt_runs ⟨sum, by decide, by decide⟩ acc
  exact
    ⟨_, b',
      { ran :=
          (run1.append out.ran).mono (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp)
            (by simp)
        baseHeld := out.baseHeld
        addrEq := out.addrEq
        baseNotSp := out.baseNotSp
        baseNotX17 := out.baseNotX17 }⟩

/-- Parameters for an indexed load pattern at `site`. This is data. -/
public structure LoadIdxSpec where
  /-- the access width and byte offset -/
  access : MemAccess
  /-- the shift scale exponent -/
  scale : Nat
  /-- the selected instruction sequence -/
  code : List Instr
  /-- the loaded word -/
  value : BitVec 64

/-- Preconditions for `loadIdx_runs` at `site`. This is proof-only evidence. -/
public structure LoadIdxReady (site : target.PatSite) (inputs : target.BinInputs)
    (s : LoadIdxSpec) : Prop where
  /-- `kit.loadIdx` produced `s.code` -/
  selected :
    target.kit.loadIdx site.ctx site.dst s.access.width (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs) s.scale s.access.offset =
      .ok s.code
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- there is a valid Lin destination location matching `site.dst` -/
  dstLoc : ∃ dst, site.dst = site.ctx.spot dst ∧ target.LocOk site.ctx.frame dst
  /-- both base and index operands are well-formed and hold their entry words -/
  operands : BinOperands site inputs
  /-- loading at `Lin.indexedAddr` yields `s.value` -/
  loaded :
    loadWord 64 (target.mem site.state) s.access.width.bytes
        (Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset) =
      some s.value

/-- Register-offset arm of `loadIdx_runs` when `idxShift` accepts the scale and offset. -/
private theorem loadIdx_regOff_runs {site : target.PatSite} {inputs : target.BinInputs}
    {s : LoadIdxSpec} {scaled : Bool} (ready : LoadIdxReady site inputs s)
    (shift : idxShift s.access.width s.scale s.access.offset = some scaled) :
    ∃ next,
      StraightBin site
        (((toReg scratch0 (site.ctx.src inputs.lhs)).code ++
            (toReg scratch1 (site.ctx.src inputs.rhs)).code) ++
          .ldrIdx s.access.width (resultReg site.dst) (toReg scratch0 (site.ctx.src inputs.lhs)).reg
              (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled ::
            finish site.dst)
        s.value next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  obtain ⟨s2, bi⟩ := Runs.baseIndex ready.body ready.operands
  have hidx :=
    idx_addr (state := s2) (s :=
      ⟨(toReg scratch0 (site.ctx.src inputs.lhs)).reg,
        (toReg scratch1 (site.ctx.src inputs.rhs)).reg, inputs.lhsVal, inputs.rhsVal, s.access,
        s.scale, scaled⟩)
      ⟨shift, (toReg_ne ready.operands.lhsOk).1, bi.baseHeld, bi.indexHeld⟩
  obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
  have memEq2 : s2.mem = site.state.mem := bi.ran.2.mem_eq
  have loaded2 :
    loadWord 64 s2.mem s.access.width.bytes
        (Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset) =
      some s.value := by
    rw [memEq2]
    exact ready.loaded
  have lastRan :
    execBasic s2 s2.pc
        (.ldrIdx s.access.width (resultReg site.dst) (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled) =
      some (s2.setReg (resultReg site.dst) s.value) := by
    simp [execBasic, MachState.load, hoff, haddr, loaded2]
    rfl
  exact
    Runs.result (site := site) (plan :=
      ⟨dst,
        (toReg scratch0 (site.ctx.src inputs.lhs)).code ++
          (toReg scratch1 (site.ctx.src inputs.rhs)).code,
        [.x16, .x17], s2,
        .ldrIdx s.access.width (resultReg site.dst) (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg scaled,
        s.value⟩)
      ⟨ready.body, dstEq, locOk, bi.ran, by simp, rfl, lastRan⟩

/-- Fallback arm of `loadIdx_runs` computing the address via `addrIdx` and `addressFor`. -/
private theorem loadIdx_addr_runs {site : target.PatSite} {inputs : target.BinInputs}
    {s : LoadIdxSpec} (ready : LoadIdxReady site inputs s) :
    let at_ := addressFor s.access.width .x16 s.access.offset
    ∃ next,
      StraightBin site
        ((addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) s.scale ++ at_.code) ++
          .ldr s.access.width (resultReg site.dst) at_.base at_.offset :: finish site.dst)
        s.value next := by
  obtain ⟨dst, dstEq, locOk⟩ := ready.dstLoc
  obtain ⟨s4, b', out⟩ := addrIdxAt ready.body ready.operands s.scale s.access
  have memEq4 : s4.mem = site.state.mem := out.ran.2.mem_eq
  have loaded4 :
    loadWord 64 s4.mem s.access.width.bytes
        (inputs.lhsVal + inputs.rhsVal * BitVec.ofNat 64 (2 ^ s.scale) +
            BitVec.ofNat 64 s.access.offset).toNat =
      some s.value := by
    rw [memEq4]
    simpa [Lin.indexedAddr, effectiveAddr] using ready.loaded
  simp at loaded4
  let at_ := addressFor s.access.width .x16 s.access.offset
  have lastRan :
    execBasic s4 s4.pc (.ldr s.access.width (resultReg site.dst) at_.base at_.offset) =
      some (s4.setReg (resultReg site.dst) s.value) := by
    simp [execBasic, MachState.load, at_, MachState.addr_reg out.baseNotSp out.baseHeld, out.addrEq,
      loaded4]
    rfl
  exact
    Runs.result (site := site) (plan :=
      ⟨dst, addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) s.scale ++ at_.code,
        [.x16, .x17], s4, .ldr s.access.width (resultReg site.dst) at_.base at_.offset, s.value⟩)
      ⟨ready.body, dstEq, locOk, out.ran, by simp, rfl, lastRan⟩

/-- An indexed load puts the word it reads in `site.dst` as a `StraightBin` run. -/
public theorem loadIdx_runs {site : target.PatSite} {inputs : target.BinInputs} {s : LoadIdxSpec}
    (ready : LoadIdxReady site inputs s) : ∃ next, StraightBin site s.code s.value next := by
  have hcode :
    s.code =
      selectLoadIdx site.dst s.access.width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
        s.scale s.access.offset := by
    have h := ready.selected
    simp only [kit, Except.ok.injEq] at h
    exact h.symm
  rw [hcode]
  unfold selectLoadIdx
  split
  · rename_i scaled shift
    simpa [List.append_assoc] using loadIdx_regOff_runs ready shift
  · simpa [scratch0, List.append_assoc] using loadIdx_addr_runs ready

/-- Parameters for an indexed store pattern. This is data. -/
public structure StoreIdxSpec where
  /-- the access width and byte offset -/
  access : MemAccess
  /-- the shift scale exponent -/
  scale : Nat
  /-- the Lin source operand being stored -/
  src : Lin.Operand (Loc Reg)
  /-- the selected instruction sequence -/
  code : List Instr
  /-- the word value being stored -/
  val : BitVec 64
  /-- the resulting memory after the store -/
  mem : Memory

/-- Preconditions for `storeIdx_runs` at `site`. This is proof-only evidence. -/
public structure StoreIdxReady (site : target.PatSite) (inputs : target.BinInputs)
    (s : StoreIdxSpec) : Prop where
  /-- `kit.storeIdx` produced `s.code` -/
  selected :
    target.kit.storeIdx site.ctx s.access.width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs)
        s.scale s.access.offset (site.ctx.src s.src) =
      .ok s.code
  /-- the starting state lies in the body of the frame -/
  body : InBody target site.base site.ctx.frame.stackBytes site.state
  /-- both base and index operands are well-formed and hold their entry words -/
  operands : BinOperands site inputs
  /-- the source operand is well-formed -/
  srcOk : target.OperandOk site.ctx.frame s.src
  /-- the source operand holds `s.val` -/
  srcHeld : target.srcValue site.state (site.ctx.src s.src) = some s.val
  /-- storing `s.val` at `Lin.indexedAddr` produces `s.mem` -/
  stored :
    storeWord (target.mem site.state) s.access.width.bytes
        (Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset) s.val =
      some s.mem

/-- Register-offset store selection parameters: hardware scale bit and source register. This is
data. -/
private structure RegOffStore where
  /-- whether hardware scales the index by the access width -/
  scaled : Bool
  /-- register holding the source operand -/
  reg : Reg

/-- Proof-only guard for the register-offset arm of `storeIdx_runs`. -/
private structure RegOffStoreReady (site : target.PatSite) (s : StoreIdxSpec) (ro : RegOffStore) :
    Prop where
  /-- `idxShift` accepts the access width, scale, and offset with scale bit `ro.scaled` -/
  shiftOk : idxShift s.access.width s.scale s.access.offset = some ro.scaled
  /-- the source operand already sits in register `ro.reg` -/
  srcReg : site.ctx.src s.src = .loc (.reg ro.reg)

/-- Register-offset arm of `storeIdx_runs` when `idxShift` accepts the scale and offset and the
source is already in `ro.reg`. -/
private theorem storeIdx_regOff_runs {site : target.PatSite} {inputs : target.BinInputs}
    {s : StoreIdxSpec} {ro : RegOffStore} (ready : StoreIdxReady site inputs s)
    (cond : RegOffStoreReady site s ro) :
    ∃ next,
      StoreOut
        (((toReg scratch0 (site.ctx.src inputs.lhs)).code ++
            (toReg scratch1 (site.ctx.src inputs.rhs)).code) ++
          [.strIdx s.access.width ro.reg (toReg scratch0 (site.ctx.src inputs.lhs)).reg
              (toReg scratch1 (site.ctx.src inputs.rhs)).reg ro.scaled])
        site.state s.mem next := by
  obtain ⟨s2, bi⟩ := Runs.baseIndex ready.body ready.operands
  have hidx :=
    idx_addr (state := s2) (s :=
      ⟨(toReg scratch0 (site.ctx.src inputs.lhs)).reg,
        (toReg scratch1 (site.ctx.src inputs.rhs)).reg, inputs.lhsVal, inputs.rhsVal, s.access,
        s.scale, ro.scaled⟩)
      ⟨cond.shiftOk, (toReg_ne ready.operands.lhsOk).1, bi.baseHeld, bi.indexHeld⟩
  obtain ⟨off, hoff, haddr⟩ := Option.bind_eq_some_iff.mp hidx
  have rHeld : s2.regs ro.reg = some s.val :=
    (bi.ran.2.regs ro.reg (operand_apart ready.srcOk (by simp) ro.reg cond.srcReg)).trans
      (by simpa [cond.srcReg, SelTarget.srcValue, SelTarget.spotValue] using ready.srcHeld)
  have memEq2 : s2.mem = site.state.mem := bi.ran.2.mem_eq
  have stored2 :
    storeWord s2.mem s.access.width.bytes
        (Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset) s.val =
      some s.mem := by
    rw [memEq2]
    exact ready.stored
  have strRan :
    execBasic s2 s2.pc
        (.strIdx s.access.width ro.reg (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg ro.scaled) =
      some { s2 with mem := s.mem } := by
    simp [execBasic, MachState.store, hoff, haddr, rHeld, stored2]
  exact
    Runs.finishStore (state := site.state) (s :=
      ⟨(toReg scratch0 (site.ctx.src inputs.lhs)).code ++
          (toReg scratch1 (site.ctx.src inputs.rhs)).code,
        .strIdx s.access.width ro.reg (toReg scratch0 (site.ctx.src inputs.lhs)).reg
          (toReg scratch1 (site.ctx.src inputs.rhs)).reg ro.scaled,
        [.x16, .x17], s2, Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset,
        s.access.width, s.val, s.mem⟩)
      ⟨bi.ran, by simp [kit, moves, regConv], rfl, ready.stored, strRan⟩

/-- Fallback arm of `storeIdx_runs` computing the address via `addrIdx` and `addressFor`. -/
private theorem storeIdx_addr_runs {site : target.PatSite} {inputs : target.BinInputs}
    {s : StoreIdxSpec} (ready : StoreIdxReady site inputs s) :
    let at_ := addressFor s.access.width .x16 s.access.offset
    ∃ next,
      StoreOut
        (((addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) s.scale ++ at_.code) ++
            (A64.toReg scratch1 (site.ctx.src s.src)).code) ++
          [.str s.access.width (A64.toReg scratch1 (site.ctx.src s.src)).reg at_.base at_.offset])
        site.state s.mem next := by
  obtain ⟨s4, b', out⟩ := addrIdxAt ready.body ready.operands s.scale s.access
  have srcKept :=
    (srcValue_kept out.ran.2 out.ran.1.sp (operand_apart ready.srcOk (by simp))).trans ready.srcHeld
  obtain ⟨s5, run5, srcIn⟩ :=
    Runs.toReg (b := ⟨site.base, site.ctx.frame.stackBytes, s4⟩)
      (ready.body.of_writes ⟨_, _, out.ran.2, out.ran.1.sp⟩) (mv :=
      ⟨scratch1, site.ctx.src s.src, s.val⟩) (show scratch1 ≠ .sp by decide) srcKept
  dsimp only at run5 srcIn
  have memEq5 : s5.mem = site.state.mem := (out.ran.append run5).2.mem_eq
  have stored5 :
    storeWord s5.mem s.access.width.bytes
        (inputs.lhsVal + inputs.rhsVal * BitVec.ofNat 64 (2 ^ s.scale) +
            BitVec.ofNat 64 s.access.offset).toNat
        s.val =
      some s.mem := by
    rw [memEq5]
    simpa [Lin.indexedAddr, effectiveAddr] using ready.stored
  simp at stored5
  let at_ := addressFor s.access.width .x16 s.access.offset
  have baseKept : s5.regs at_.base = some b' :=
    (run5.2.regs _ (by simpa [scratch1] using out.baseNotX17)).trans out.baseHeld
  have strRan :
    execBasic s5 s5.pc
        (.str s.access.width (A64.toReg scratch1 (site.ctx.src s.src)).reg at_.base at_.offset) =
      some { s5 with mem := s.mem } := by
    simp [execBasic, MachState.store, at_, MachState.addr_reg out.baseNotSp baseKept, out.addrEq,
      srcIn, stored5]
  exact
    Runs.finishStore (state := site.state) (s :=
      ⟨(addrIdx (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) s.scale ++ at_.code) ++
          (A64.toReg scratch1 (site.ctx.src s.src)).code,
        .str s.access.width (A64.toReg scratch1 (site.ctx.src s.src)).reg at_.base at_.offset,
        [.x16, .x17] ++ [scratch1], s5,
        Lin.indexedAddr inputs.lhsVal inputs.rhsVal s.scale s.access.offset, s.access.width, s.val,
        s.mem⟩)
      ⟨out.ran.append run5, by simp [kit, moves, regConv, scratch1], rfl, ready.stored, strRan⟩

/-- An indexed store writes memory as Lin's store does and changes only scratch registers. -/
public theorem storeIdx_runs {site : target.PatSite} {inputs : target.BinInputs} {s : StoreIdxSpec}
    (ready : StoreIdxReady site inputs s) : ∃ next, StoreOut s.code site.state s.mem next := by
  have hcode :
    s.code =
      selectStoreIdx s.access.width (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) s.scale
        s.access.offset (site.ctx.src s.src) := by
    have h := ready.selected
    simp only [kit, Except.ok.injEq] at h
    exact h.symm
  rw [hcode]
  unfold selectStoreIdx
  split
  · rename_i scaled r shift srcIs
    simpa [List.append_assoc] using storeIdx_regOff_runs (ro := ⟨scaled, r⟩) ready ⟨shift, srcIs⟩
  · simpa [scratch0, List.append_assoc] using storeIdx_addr_runs ready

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
