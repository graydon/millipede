module

public import Millipede.Target.A64.SelPatternsFrame

/-!
# AArch64's indexed loads and stores

`loadIdx_runs`, `storeIdx_runs` and `idx_noLabels` are the pieces of `SelTarget.Patterns` for
Lin's `loadIdx` and `storeIdx`. Where a register offset reaches the address, the base goes to
`x16` and the index to `x17` when they are not in registers, and one `ldr` or `str` reads or
writes `[base, index, lsl #k]`; `idxShift_some` says the shift it takes is Lin's scale. Elsewhere
`addrIdx` computes the address into `x16`, `Runs.addrIdx`, and the access is a plain load or store
through it, as `load_runs` and `store_runs` do.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)
variable {ctx : SelCtx} {base : BitVec 64} {size : Nat} {state : MachState}

/-- A register offset that reaches the address has no offset beside it, and the index's factor
is `2^scale`. -/
private theorem idxShift_some {width : Width} {scale offset : Nat} {scaled : Bool}
    (h : idxShift width scale offset = some scaled) :
    offset = 0 ∧ (if scaled then width.bytes else 1) = 2 ^ scale := by
  simp only [idxShift] at h; split at h; · cases h
  split at h <;>
    first
    | (cases h; simp_all)
    | (split at h <;> cases h; simp_all)

/-- The register that holds a Lin operand after `toReg` into `x17` is not `sp` or `x16`. -/
private theorem toReg1_ne {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (A64.toReg scratch1 (ctx.src op)).reg ≠ .sp ∧ (A64.toReg scratch1 (ctx.src op)).reg ≠ .x16 :=
  ⟨toReg_ne_of ok (by decide) (by decide), toReg_ne_of ok (by decide) (by decide)⟩

/-- An address in a register other than `sp` and `x17` brought into a base register other than
`sp` and `x17` that holds it less the offset of the access, writing only `x16` and `x17`. -/
private theorem Runs.addressAt {r : Reg} {a : BitVec 64} (held : state.regs r = some a)
    (ne : r ≠ .sp ∧ r ≠ .x17) (width : Width) (offset : Nat) :
    let at_ := addressFor width r offset
    ∃ next b,
      Runs at_.code [.x16, .x17] [] state next ∧
        next.regs at_.base = some b ∧
        b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧
        at_.base ≠ .sp ∧ at_.base ≠ .x17 :=
  addressAt_runs held ne width offset

/-- **`addrIdx` puts `base + index * 2^scale` in `x16`**, writing only `x16` and `x17`. -/
private theorem Runs.addrIdx (body : InBody target base size state) {b i : Lin.Operand (Loc Reg)}
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i) {x y : BitVec 64}
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) (scale : Nat) :
    ∃ next,
      Runs (addrIdx (ctx.src b) (ctx.src i) scale) [.x16, .x17] [] state next ∧
        next.regs .x16 = some (x + y * BitVec.ofNat 64 (2 ^ scale)) := by
  obtain ⟨s1, run1, iIn⟩ := Runs.toReg body (scratch := scratch1) (by decide) iHeld
  have run123 :=
    Runs.then_setReg (run1.append (Runs.movImm (dst := scratch0) (by decide) s1 (2 ^ scale)))
      (instr := .reg .mul scratch0 (A64.toReg scratch1 (ctx.src i)).reg scratch0) (r := scratch0)
      (value := y * BitVec.ofNat 64 (2 ^ scale)) rfl
      (by
        simp [execBasic, iIn, (toReg1_ne iOk).2, scratch0, RegOp.eval]; try rfl)
      (by decide)
  obtain ⟨s4, run4, bIn⟩ :=
    Runs.toReg (body.of_writes run123.2 run123.1.sp) (scratch := scratch1) (by decide)
      ((srcValue_kept run123.2 run123.1.sp (operand_apart bOk (by simp [scratch0, scratch1]))).trans
        bHeld)
  exact
    ⟨_, by
      simpa [A64.addrIdx, scratch0, scratch1] using
        (Runs.then_setReg (run123.append run4) (instr :=
              .reg .add scratch0 (A64.toReg scratch1 (ctx.src b)).reg scratch0) (r := scratch0)
              (value := x + y * BitVec.ofNat 64 (2 ^ scale)) rfl
              (by
                simp [execBasic, bIn,
                  (show s4.regs scratch0 = some (y * BitVec.ofNat 64 (2 ^ scale)) from
                      (run4.2.regs _ (by simp [scratch0, scratch1])).trans (by simp)),
                  RegOp.eval];
                try rfl)
              (by decide)).mono
          (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp [scratch0, scratch1]) (by simp),
      by simp⟩

/-- The base brought into `x16` and the index into `x17`, writing only `x16` and `x17`. -/
private theorem Runs.baseIndex (body : InBody target base size state) {b i : Lin.Operand (Loc Reg)}
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i) {x y : BitVec 64}
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) :
    ∃ next,
      Runs ((A64.toReg scratch0 (ctx.src b)).code ++ (A64.toReg scratch1 (ctx.src i)).code)
          [.x16, .x17] [] state next ∧
        next.regs (A64.toReg scratch0 (ctx.src b)).reg = some x ∧
        next.regs (A64.toReg scratch1 (ctx.src i)).reg = some y := by
  obtain ⟨_, run1, bIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) bHeld
  obtain ⟨_, run2, iIn⟩ :=
    Runs.toReg (body.of_writes run1.2 run1.1.sp) (scratch := scratch1) (by decide)
      ((srcValue_kept run1.2 run1.1.sp (operand_apart iOk (by simp [scratch0]))).trans iHeld)
  exact
    ⟨_, (run1.append run2).mono (by simp [scratch0, scratch1]) (by simp),
      (run2.2.regs _ (by simpa [scratch1] using (toReg_ne bOk).2)).trans bIn, iIn⟩

/-- The address of a register-offset access is Lin's indexed address. -/
private theorem idx_addr {state : MachState} {r ri : Reg} {x y : BitVec 64} {width : Width}
    {scale offset : Nat} {scaled : Bool} (shift : idxShift width scale offset = some scaled)
    (notSp : r ≠ .sp) (hb : state.regs r = some x) (hi : state.regs ri = some y) :
    (state.idxOffset width ri scaled).bind (state.addr r) =
      some (Lin.indexedAddr x y scale offset) := by
  obtain ⟨rfl, factor⟩ := idxShift_some shift
  simp [MachState.idxOffset, hi, MachState.addr_reg notSp hb, factor, Lin.indexedAddr,
    effectiveAddr]

private theorem addrIdxAt (body : InBody target base size state) {b i : Lin.Operand (Loc Reg)}
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i) {x y : BitVec 64}
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) (scale : Nat) (width : Width)
    (offset : Nat) :
    let at_ := addressFor width .x16 offset
    ∃ next b',
      Runs (addrIdx (ctx.src b) (ctx.src i) scale ++ at_.code) [.x16, .x17] [] state next ∧
        next.regs at_.base = some b' ∧
        b' + BitVec.ofNat 64 at_.offset =
          x + y * BitVec.ofNat 64 (2 ^ scale) + BitVec.ofNat 64 offset ∧
        at_.base ≠ .sp ∧ at_.base ≠ .x17 := by
  obtain ⟨_, run1, sum⟩ := Runs.addrIdx body bOk iOk bHeld iHeld scale
  obtain ⟨_, b', run2, bHeld', eq, ne'⟩ := Runs.addressAt sum (by decide) width offset
  exact
    ⟨_, b',
      (run1.append run2).mono (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp) (by simp),
      bHeld', eq, ne'⟩

/-- **An indexed load puts the word it reads in the destination.** -/
public theorem loadIdx_runs :
    ∀ (ctx : SelCtx) pc base state dst width b i scale offset code x y value,
      target.kit.loadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.LocOk ctx.frame dst →
        target.OperandOk ctx.frame b →
        target.OperandOk ctx.frame i →
        target.srcValue state (ctx.src b) = some x →
        target.srcValue state (ctx.src i) = some y →
        loadWord 64 (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) = some value →
        ∃ next,
          target.Straight code state next ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst width b i scale offset code x y value selected body ok bOk iOk bHeld
    iHeld loaded
  cases selected; unfold selectLoadIdx; split
  · rename_i scaled shift; obtain ⟨s2, run2, bIn, iIn⟩ := Runs.baseIndex body bOk iOk bHeld iHeld
    obtain ⟨off, hoff, haddr⟩ :=
      Option.bind_eq_some_iff.mp (idx_addr shift (toReg_ne bOk).1 bIn iIn)
    simp only [← show s2.mem = state.mem from run2.2.mem_eq] at loaded
    simpa using
      Runs.result (pc := pc) body ok ⟨run2, by simp⟩
        ⟨rfl, by
          simp [execBasic, MachState.load, hoff, haddr, loaded]; rfl⟩
  · obtain ⟨s4, b', run34, bHeld', eq, notSp, -⟩ :=
      addrIdxAt body bOk iOk bHeld iHeld scale width offset
    simp [← show s4.mem = state.mem from run34.2.mem_eq, Lin.indexedAddr, effectiveAddr] at loaded
    simpa [scratch0] using
      Runs.result (pc := pc) body ok ⟨run34, by simp⟩
        ⟨rfl, by
          simp [execBasic, MachState.load, MachState.addr_reg notSp bHeld', eq, loaded]; rfl⟩

/-- **An indexed store writes the memory as Lin's does**, and changes only scratch registers. -/
public theorem storeIdx_runs :
    ∀ (ctx : SelCtx) base state width b i scale offset src code x y value mem,
      target.kit.storeIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) = .ok code →
        target.InBody base ctx.frame.stackBytes state →
        target.OperandOk ctx.frame b →
        target.OperandOk ctx.frame i →
        target.OperandOk ctx.frame src →
        target.srcValue state (ctx.src b) = some x →
        target.srcValue state (ctx.src i) = some y →
        target.srcValue state (ctx.src src) = some value →
        storeWord (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) value =
          some mem →
        ∃ next,
          target.Straight code state next ∧
            target.mem next = mem ∧
            (∀ a, target.undef next a = false) ∧
            ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state width b i scale offset src code x y value mem selected body bOk iOk srcOk
    bHeld iHeld srcHeld stored
  cases selected; unfold selectStoreIdx; split
  · rename_i scaled r shift srcIs;
    obtain ⟨s2, run2, bIn, iIn⟩ := Runs.baseIndex body bOk iOk bHeld iHeld
    obtain ⟨off, hoff, haddr⟩ :=
      Option.bind_eq_some_iff.mp (idx_addr shift (toReg_ne bOk).1 bIn iIn)
    simpa using
      Runs.finishStore run2 (by simp [kit, moves, regConv]) rfl stored
        (by
          simp [execBasic, MachState.store, hoff, haddr,
            (show s2.regs r = some value from
                (run2.2.regs r (operand_apart srcOk (by simp) r srcIs)).trans
                  (by simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue] using srcHeld)),
            run2.2.mem_eq ▸ stored])
  · obtain ⟨s4, b', run34, bHeld', eq, notSp, notX17⟩ :=
      addrIdxAt body bOk iOk bHeld iHeld scale width offset
    obtain ⟨s5, run5, srcIn⟩ :=
      Runs.toReg (body.of_writes run34.2 run34.1.sp) (scratch := scratch1) (by decide)
        ((srcValue_kept run34.2 run34.1.sp (operand_apart srcOk (by simp))).trans srcHeld)
    have stored' :
      storeWord s5.mem width.bytes (Lin.indexedAddr x y scale offset) value = some mem :=
      (show s5.mem = target.mem state from (run34.append run5).2.mem_eq) ▸ stored
    simp [Lin.indexedAddr, effectiveAddr] at stored'
    simpa [scratch0] using
      Runs.finishStore (run34.append run5) (by simp [kit, moves, regConv, scratch1]) rfl stored
        (by
          simp [execBasic, MachState.store,
            MachState.addr_reg notSp
                ((run5.2.regs _ (by simpa [scratch1] using notX17)).trans bHeld'),
            eq, srcIn, stored'])

/-- **The indexed accesses define no label.** -/
public theorem idx_noLabels (ctx : SelCtx) :
    (∀ dst width b i scale offset code,
        target.kit.loadIdx ctx dst width b i scale offset = .ok code → target.NoLabels code) ∧
      (∀ width b i scale offset src code,
        target.kit.storeIdx ctx width b i scale offset src = .ok code → target.NoLabels code) :=
  ⟨fun _ _ _ _ _ _ _ s =>
    noLabels_of fun _ => by
      cases s; simp only [selectLoadIdx]; split <;> simp [addrIdx],
    fun _ _ _ _ _ _ _ s =>
    noLabels_of fun _ => by
      cases s; simp only [selectStoreIdx]; split <;> simp [addrIdx]⟩

end Millipede.A64
