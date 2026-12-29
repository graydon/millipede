module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's indexed loads and stores

`loadIdx_runs` and `storeIdx_runs` are the pieces of `SelTarget.Patterns` for Lin's `loadIdx` and
`storeIdx`. Both bring the base into `r11` and the index into `r10` when they are not in
registers. A load then reads `[base + index * 2^scale + offset]` in one instruction, and so does a
store of a word in a register. A store of any other word puts that address in `r11` with `lea`,
so that `r10` is free for the word, and stores through it.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-- The machine's address of an indexed operand is Lin's. -/
private theorem idx_addr {state : MachState} {b i : Reg} {x y : BitVec 64} {scale offset : Nat}
    (hb : state.regs b = some x) (hi : state.regs i = some y) :
    state.addr { base := b, disp := (offset : Int), index := some (i, scale) } =
      some (Lin.indexedAddr x y scale offset) := by
  have h := MachState.addr_index (state := state) ⟨b, i, scale, (offset : Int)⟩ hb hi
  simpa [MachState.IndexAccess.toMem, Lin.indexedAddr, effectiveAddr] using h

/-- Preconditions for loading base and index operands into `r11` and `r10`. This is proof-only
evidence. -/
private structure BaseIndexReady (ctx : SelCtx) (state : MachState) (b i : Lin.Operand (Loc Reg))
    (x y : BitVec 64) : Prop where
  /-- every byte in `state` is defined -/
  defined : ∀ a, state.undef a = false
  /-- the base operand is accepted -/
  bOk : target.OperandOk ctx.frame b
  /-- the index operand is accepted -/
  iOk : target.OperandOk ctx.frame i
  /-- the base operand holds `x` -/
  bHeld : target.srcValue state (ctx.src b) = some x
  /-- the index operand holds `y` -/
  iHeld : target.srcValue state (ctx.src i) = some y

/-- Evidence that bringing base into `r11` and index into `r10` ran to `mid` and left both values
in their registers. This is proof-only evidence. -/
private structure BaseIndexOut (ctx : SelCtx) (state mid : MachState) (b i : Lin.Operand (Loc Reg))
    (x y : BitVec 64) : Prop where
  /-- the preparation code runs straight writing only `r11` and `r10` -/
  krun :
    KRun ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) [.r11, .r10] [] state mid
  /-- the base register holds `x` in `mid` -/
  bReg : mid.regs (toReg .r11 (ctx.src b)).reg = some x
  /-- the index register holds `y` in `mid` -/
  iReg : mid.regs (toReg .r10 (ctx.src i)).reg = some y

/-- The base and then the index brought into registers hold their words and write only `r11` and
`r10`. -/
private theorem run_baseIndex {ctx : SelCtx} {state : MachState} {b i : Lin.Operand (Loc Reg)}
    {x y : BitVec 64} (ready : BaseIndexReady ctx state b i x y) :
    ∃ mid, BaseIndexOut ctx state mid b i x y := by
  obtain ⟨m1, o1⟩ := run_toReg .r11 (ctx.src b) ready.bHeld
  have iKept :=
    (srcValue_kept o1.writes
          { defined := ready.defined
            notSrc := fun r e => by simpa using (src_reg_ok ready.iOk r e).2.2
            notRsp := by decide }).trans
      ready.iHeld
  obtain ⟨m2, o2⟩ := run_toReg .r10 (ctx.src i) iKept
  have krun :
    KRun ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) [.r11, .r10] [] state
      m2 :=
    ⟨by simp [toReg_keepsRsp], by rw [run_append, o1.ran, Option.bind_some, o2.ran],
      (writes_trans o1.writes o2.writes).mono (by simp) (by simp)⟩
  exact
    ⟨m2,
      ⟨krun, (writes_kept o2.writes (by simpa using (toReg_ne ready.bOk).2)).trans o1.held,
        o2.held⟩⟩

/-- Parameters of an indexed load pattern. This is data. -/
public structure LoadIdxSpec where
  /-- destination Lin location -/
  dst : Loc Reg
  /-- memory load width -/
  width : Width
  /-- base address operand -/
  baseOp : Lin.Operand (Loc Reg)
  /-- index operand -/
  indexOp : Lin.Operand (Loc Reg)
  /-- log2 scaling factor -/
  scale : Nat
  /-- byte offset -/
  offset : Nat
  /-- selected instruction sequence -/
  code : List Instr
  /-- base word at entry -/
  x : BitVec 64
  /-- index word at entry -/
  y : BitVec 64
  /-- word read from memory -/
  value : BitVec 64

/-- Preconditions for `loadIdx_runs`. This is proof-only evidence. -/
public structure LoadIdxReady (site : PatSite) (spec : LoadIdxSpec) : Prop where
  /-- `site.dst` is the spot of `spec.dst` -/
  dstEq : site.dst = site.ctx.spot spec.dst
  /-- `selectLoadIdx` produced `spec.code` -/
  selected :
    selectLoadIdx site.ctx (site.ctx.spot spec.dst) spec.width (site.ctx.src spec.baseOp)
        (site.ctx.src spec.indexOp) spec.scale spec.offset =
      .ok spec.code
  /-- `site.state` lies in the body of the frame -/
  body : target.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `spec.dst` is an accepted location -/
  locOk : target.LocOk site.ctx.frame spec.dst
  /-- `spec.baseOp` is an accepted operand -/
  baseOk : target.OperandOk site.ctx.frame spec.baseOp
  /-- `spec.indexOp` is an accepted operand -/
  indexOk : target.OperandOk site.ctx.frame spec.indexOp
  /-- `spec.baseOp` holds `spec.x` -/
  baseHeld : target.srcValue site.state (site.ctx.src spec.baseOp) = some spec.x
  /-- `spec.indexOp` holds `spec.y` -/
  indexHeld : target.srcValue site.state (site.ctx.src spec.indexOp) = some spec.y
  /-- reading `spec.width` bytes at the indexed address yields `spec.value` -/
  loaded :
    loadWord 64 site.state.mem spec.width.bytes
        (Lin.indexedAddr spec.x spec.y spec.scale spec.offset) =
      some spec.value

/-- Appending the indexed load instruction onto `bi.krun` satisfies `Computes`. -/
private theorem loadIdx_computes {site : PatSite} {spec : LoadIdxSpec}
    (ready : LoadIdxReady site spec) (dstOk : target.DstOk site.ctx.frame.stackBytes site.dst) :
    Computes site
      (((toReg .r11 (site.ctx.src spec.baseOp)).code ++
          (toReg .r10 (site.ctx.src spec.indexOp)).code) ++
        [loadInstr spec.width (resultReg site.dst)
            (idxMem (site.ctx.src spec.baseOp) (site.ctx.src spec.indexOp) spec.scale spec.offset)])
      (resultReg site.dst) spec.value := by
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  obtain ⟨mid, bi⟩ :=
    run_baseIndex
      { defined := ready.body.defined
        bOk := ready.baseOk
        iOk := ready.indexOk
        bHeld := ready.baseHeld
        iHeld := ready.indexHeld }
  have defined : ∀ a, mid.undef a = false := bi.krun.writes.defined ready.body.defined
  have mem1 : mid.mem = site.state.mem := bi.krun.writes.mem_eq
  have haddr := idx_addr (scale := spec.scale) (offset := spec.offset) bi.bReg bi.iReg
  have machLoad :
    mid.load spec.width.bytes
        (idxMem (site.ctx.src spec.baseOp) (site.ctx.src spec.indexOp) spec.scale spec.offset) =
      some spec.value := by
    simp only [MachState.load, idxMem]
    erw [haddr]
    simp [MachState.loadAt, mem1, ready.loaded, MachState.anyUndef, defined]
  have k2 :=
    KRun.setReg (state := mid)
      { instr :=
          loadInstr spec.width (resultReg site.dst)
            (idxMem (site.ctx.src spec.baseOp) (site.ctx.src spec.indexOp) spec.scale spec.offset)
        reg := resultReg site.dst
        val := spec.value
        flags := mid.flags } (by cases spec.width <;> simp [loadInstr, keepsRsp, resNotRsp])
      (by
        cases h : spec.width <;>
          · simp only [h, Width.bytes] at machLoad
            simp [loadInstr, execPlain, machLoad]
            rfl)
  have k := bi.krun.append k2
  exact
    ⟨k.keeps,
      ⟨_,
        ⟨k.ran,
          patDone_of site k.writes
            (fun r hr => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with (rfl | rfl) | rfl <;>
                first
                | exact .inr (.inl rfl)
                | exact .inl rfl
                | exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr))
            (fun e => dstOk_ne_rsp dstOk _ e rfl),
          by simp [MachState.setReg]⟩⟩,
      resOk⟩

/-- An indexed load puts the word it reads in the destination. -/
public theorem loadIdx_runs {site : PatSite} {spec : LoadIdxSpec} (ready : LoadIdxReady site spec) :
    ∃ next, StraightPatOut site spec.code spec.value next := by
  have selected := ready.selected
  simp only [selectLoadIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  have hcode :
    spec.code =
      (((toReg .r11 (site.ctx.src spec.baseOp)).code ++
            (toReg .r10 (site.ctx.src spec.indexOp)).code) ++
          [loadInstr spec.width (resultReg site.dst)
              (idxMem (site.ctx.src spec.baseOp) (site.ctx.src spec.indexOp) spec.scale
                spec.offset)]) ++
        moveTo site.dst (.loc (.reg (resultReg site.dst))) := by
    rw [← selected, ready.dstEq]
  have dstOk : target.DstOk site.ctx.frame.stackBytes site.dst := by
    rw [ready.dstEq]
    exact dstOk_spot ready.locOk
  rw [hcode]
  exact finish_runs ⟨ready.body, dstOk, loadIdx_computes ready dstOk⟩

/-- Parameters of an indexed store pattern. This is data. -/
public structure StoreIdxSpec where
  /-- selection context -/
  ctx : SelCtx
  /-- stack pointer in the body of the frame -/
  base : BitVec 64
  /-- entry machine state -/
  state : MachState
  /-- memory store width -/
  width : Width
  /-- base address operand -/
  baseOp : Lin.Operand (Loc Reg)
  /-- index operand -/
  indexOp : Lin.Operand (Loc Reg)
  /-- log2 scaling factor -/
  scale : Nat
  /-- byte offset -/
  offset : Nat
  /-- stored value operand -/
  src : Lin.Operand (Loc Reg)
  /-- selected instruction sequence -/
  code : List Instr
  /-- base word at entry -/
  x : BitVec 64
  /-- index word at entry -/
  y : BitVec 64
  /-- stored word at entry -/
  value : BitVec 64
  /-- resulting memory after the store -/
  mem : Memory

/-- Preconditions for `storeIdx_runs`. This is proof-only evidence. -/
public structure StoreIdxReady (spec : StoreIdxSpec) : Prop where
  /-- `selectStoreIdx` produced `spec.code` -/
  selected :
    selectStoreIdx spec.ctx spec.width (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp)
        spec.scale spec.offset (spec.ctx.src spec.src) =
      .ok spec.code
  /-- `spec.state` lies in the body of the frame -/
  body : target.InBody spec.base spec.ctx.frame.stackBytes spec.state
  /-- `spec.baseOp` is an accepted operand -/
  baseOk : target.OperandOk spec.ctx.frame spec.baseOp
  /-- `spec.indexOp` is an accepted operand -/
  indexOk : target.OperandOk spec.ctx.frame spec.indexOp
  /-- `spec.src` is an accepted operand -/
  srcOk : target.OperandOk spec.ctx.frame spec.src
  /-- `spec.baseOp` holds `spec.x` -/
  baseHeld : target.srcValue spec.state (spec.ctx.src spec.baseOp) = some spec.x
  /-- `spec.indexOp` holds `spec.y` -/
  indexHeld : target.srcValue spec.state (spec.ctx.src spec.indexOp) = some spec.y
  /-- `spec.src` holds `spec.value` -/
  srcHeld : target.srcValue spec.state (spec.ctx.src spec.src) = some spec.value
  /-- storing `spec.value` at the indexed address yields `spec.mem` -/
  stored :
    storeWord spec.state.mem spec.width.bytes (Lin.indexedAddr spec.x spec.y spec.scale spec.offset)
        spec.value =
      some spec.mem

/-- Data describing the prepared prefix and final store operand for `finish_storeIdx`. This is
data. -/
private structure FinishStoreIdxStep where
  /-- prepared prefix instructions -/
  pre : List Instr
  /-- scratch registers modified by `pre` -/
  regs : List Reg
  /-- machine state reached by `pre` -/
  midState : MachState
  /-- memory operand stored through -/
  addrMem : Mem
  /-- register holding the stored word -/
  r : Reg

/-- Preconditions for emitting the final store instruction at the end of an indexed store pattern.
This is proof-only evidence. -/
private structure FinishStoreIdxReady (spec : StoreIdxSpec) (step : FinishStoreIdxStep) : Prop where
  /-- `spec.state` has all bytes defined -/
  defined : ∀ a, spec.state.undef a = false
  /-- target bytes are writable in `spec.state.mem` -/
  writable :
    spec.state.mem.writable (Lin.indexedAddr spec.x spec.y spec.scale spec.offset)
        spec.width.bytes =
      true
  /-- `spec.mem` is the updated memory -/
  memEq :
    spec.mem =
      spec.state.mem.writeNat (Lin.indexedAddr spec.x spec.y spec.scale spec.offset)
        spec.width.bytes spec.value.toNat
  /-- the prefix runs straight writing only `step.regs` -/
  krun : KRun step.pre step.regs [] spec.state step.midState
  /-- every written register is a scratch register -/
  regSub : ∀ r' ∈ step.regs, r' ∈ scratchRegs
  /-- `step.r` holds `spec.value` in `step.midState` -/
  rHeld : step.midState.regs step.r = some spec.value
  /-- `step.addrMem` evaluates to the indexed address in `step.midState` -/
  mAddr :
    step.midState.addr step.addrMem = some (Lin.indexedAddr spec.x spec.y spec.scale spec.offset)

/-- Appending the final `storeInstr` to a prepared prefix discharges `StorePatOut`. -/
private theorem finish_storeIdx {spec : StoreIdxSpec} {step : FinishStoreIdxStep}
    (ready : FinishStoreIdxReady spec step) :
    ∃ next,
      StorePatOut (step.pre ++ [storeInstr spec.width step.addrMem step.r]) spec.state spec.mem
        next := by
  have memM : step.midState.mem = spec.state.mem := ready.krun.writes.mem_eq
  have wrM :
    step.midState.mem.writable (Lin.indexedAddr spec.x spec.y spec.scale spec.offset)
        spec.width.bytes =
      true := by
    rw [memM]
    exact ready.writable
  have stores :
    step.midState.store spec.width.bytes step.addrMem spec.value =
      some
        (stored step.midState spec.width.bytes
          (Lin.indexedAddr spec.x spec.y spec.scale spec.offset) spec.value) := by
    simp only [MachState.store, ready.mAddr, Option.bind_eq_bind, Option.bind_some]
    exact storeAt_some spec.value wrM
  have kstep :=
    KRun.store (state := step.midState)
      { instr := storeInstr spec.width step.addrMem step.r
        count := spec.width.bytes
        addr := Lin.indexedAddr spec.x spec.y spec.scale spec.offset
        val := spec.value } (show spec.width.bytes ≤ 8 by cases spec.width <;> decide)
      (by cases spec.width <;> simp [storeInstr, keepsRsp])
      (by
        cases h : spec.width <;>
          · simp only [h, Width.bytes] at stores
            simp [storeInstr, execPlain, ready.rHeld, stores, Width.bytes])
  have all := ready.krun.append kstep
  exact
    ⟨_,
      ⟨all.straight, by simp [memM, ready.memEq], all.writes.defined ready.defined,
        ⟨step.regs,
          ⟨ready.krun.writes.regs, ready.krun.writes.defRegs, ready.krun.writes.world,
            ready.krun.writes.exitStatus⟩,
          ready.regSub⟩⟩⟩

/-- When the value operand is not already in a register, the indexed store computes the base-plus-index
address into `r11` with `lea`, move the value into `r10`, and store through `[r11 + offset]`. -/
private theorem storeIdx_nonReg {spec : StoreIdxSpec} {m1 : MachState} (ready : StoreIdxReady spec)
    (bi : BaseIndexOut spec.ctx spec.state m1 spec.baseOp spec.indexOp spec.x spec.y)
    (hcode :
      spec.code =
        (toReg .r11 (spec.ctx.src spec.baseOp)).code ++
          (toReg .r10 (spec.ctx.src spec.indexOp)).code ++
          [.lea .r11
              (idxMem (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp) spec.scale 0)] ++
          (toReg .r10 (spec.ctx.src spec.src)).code ++
          [storeInstr spec.width { base := .r11, disp := (spec.offset : Int) }
              (toReg .r10 (spec.ctx.src spec.src)).reg]) :
    ∃ next, StorePatOut spec.code spec.state spec.mem next := by
  obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
  let addr : Nat := Lin.indexedAddr spec.x spec.y spec.scale 0
  have k2 :=
    KRun.setReg (state := m1)
      ⟨.lea .r11 (idxMem (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp) spec.scale 0), .r11,
        BitVec.ofNat 64 addr, m1.flags⟩
      (by simp [keepsRsp])
      (by
        simp [execPlain,
          show
              m1.addr (idxMem (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp) spec.scale 0) =
                some addr
              from by simpa [idxMem] using idx_addr (offset := 0) bi.bReg bi.iReg]
        rfl)
  have k12 := bi.krun.append k2
  have srcKept :=
    (srcValue_kept k12.writes
          { defined := ready.body.defined
            notSrc := fun r e => by
              have hne := src_reg_ok ready.srcOk r e
              simp [hne.2.1, hne.2.2]
            notRsp := by simp }).trans
      ready.srcHeld
  obtain ⟨m3, k3, held3⟩ := KRun.ofToReg .r10 (by decide) (spec.ctx.src spec.src) srcKept
  have r11Held : m3.regs .r11 = some (BitVec.ofNat 64 addr) := by
    rw [writes_kept k3.writes (by simp)]
    simp [MachState.setReg]
  rw [hcode]
  simpa [List.append_assoc] using
    finish_storeIdx (spec := spec) (step :=
      ⟨_, _, m3, { base := .r11, disp := (spec.offset : Int) },
        (toReg .r10 (spec.ctx.src spec.src)).reg⟩)
      { defined := ready.body.defined
        writable
        memEq := hmemEq
        krun := k12.append k3
        regSub := by simp [scratchRegs]
        rHeld := held3
        mAddr := by
          simp [MachState.addr, r11Held, addr, Lin.indexedAddr, effectiveAddr, BitVec.toNat_add,
            Nat.add_mod_mod] }

/-- An indexed store writes the memory as Lin's does, and changes only scratch registers. -/
public theorem storeIdx_runs {spec : StoreIdxSpec} (ready : StoreIdxReady spec) :
    ∃ next, StorePatOut spec.code spec.state spec.mem next := by
  have selected := ready.selected
  simp only [selectStoreIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected
  · simp only [reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m1, bi⟩ :=
    run_baseIndex
      { defined := ready.body.defined
        bOk := ready.baseOk
        iOk := ready.indexOk
        bHeld := ready.baseHeld
        iHeld := ready.indexHeld }
  obtain ⟨writable, hmemEq⟩ := SelTarget.storeWord_some.mp ready.stored
  split at selected
  · rename_i r srcIs
    simp only [Except.ok.injEq] at selected
    have ne := src_reg_ok ready.srcOk r srcIs
    have rHeld : m1.regs r = some spec.value := by
      have hkept :=
        (srcValue_kept bi.krun.writes
              { defined := ready.body.defined
                notSrc := fun r' e => by
                  rw [srcIs] at e
                  cases e
                  simp [ne.2.1, ne.2.2]
                notRsp := by decide }).trans
          ready.srcHeld
      simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue, target] using hkept
    rw [← selected]
    simpa [List.append_assoc] using
      finish_storeIdx (spec := spec) (step :=
        ⟨_, _, m1,
          idxMem (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp) spec.scale spec.offset, r⟩)
        { defined := ready.body.defined
          writable
          memEq := hmemEq
          krun := bi.krun
          regSub := by simp [scratchRegs]
          rHeld
          mAddr := by simpa [idxMem] using idx_addr bi.bReg bi.iReg }
  · simp only [Except.ok.injEq] at selected
    have hcode :
      spec.code =
        (toReg .r11 (spec.ctx.src spec.baseOp)).code ++
          (toReg .r10 (spec.ctx.src spec.indexOp)).code ++
          [.lea .r11
              (idxMem (spec.ctx.src spec.baseOp) (spec.ctx.src spec.indexOp) spec.scale 0)] ++
          (toReg .r10 (spec.ctx.src spec.src)).code ++
          [storeInstr spec.width { base := .r11, disp := (spec.offset : Int) }
              (toReg .r10 (spec.ctx.src spec.src)).reg] := by
      rw [← selected]
    exact storeIdx_nonReg ready bi hcode

end Millipede.X64.Sel
