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

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (InBody)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

variable {ctx : SelCtx} {base : BitVec 64} {size : Nat} {state : MachState}

/-- A register offset that reaches the address has no offset beside it, and the index's factor
is `2^scale`. -/
theorem idxShift_some {width : Width} {scale offset : Nat} {scaled : Bool}
    (h : idxShift width scale offset = some scaled) :
    offset = 0 ∧ (if scaled then width.bytes else 1) = 2 ^ scale := by
  simp only [idxShift] at h
  split at h; · cases h
  split at h
  · cases h; simp_all
  · split at h <;> cases h; simp_all

/-- The register that holds a Lin operand after `toReg` into `x17` is not `sp` or `x16`. -/
theorem toReg1_ne {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (A64.toReg scratch1 (ctx.src op)).reg ≠ .sp ∧ (A64.toReg scratch1 (ctx.src op)).reg ≠ .x16 := by
  rcases h : ctx.src op with (r | o) | imm
  · have := operand_reg ok r h
    simp only [A64.toReg]; constructor <;> (rintro rfl; simp [regConv] at this)
  all_goals simp [A64.toReg, scratch1]

/-- An address in a register other than `sp` and `x17` brought into a base register other than
`sp` and `x17` that holds it less the offset of the access, writing only `x16` and `x17`. -/
theorem Runs.addressAt {r : Reg} {a : BitVec 64} (held : state.regs r = some a)
    (ne : r ≠ .sp ∧ r ≠ .x17) (width : Width) (offset : Nat) :
    let at_ := addressFor width r offset
    ∃ next b, Runs at_.code [.x16, .x17] [] state next ∧ next.regs at_.base = some b ∧
      b + BitVec.ofNat 64 at_.offset = a + BitVec.ofNat 64 offset ∧
      at_.base ≠ .sp ∧ at_.base ≠ .x17 := by
  simp only [addressFor]
  split
  · exact ⟨state, a, SelTarget.Runs.nil (t := target) (regs := [Reg.x16, Reg.x17]) (words := [])
      state, held, rfl, ne⟩
  split
  · exact ⟨_, a + BitVec.ofNat 64 offset, (Runs.setReg (instr := .addImm scratch0 r offset)
      (value := a + BitVec.ofNat 64 offset) rfl (by simp [execBasic, held]; rfl) (by decide)).mono
      (by simp [scratch0]) (by simp), by simp [scratch0]⟩
  · exact ⟨_, a + BitVec.ofNat 64 offset, ((Runs.movImm (dst := scratch1) (by decide) state offset).append
      (Runs.setReg (instr := .reg .add scratch0 r scratch1) (value := a + BitVec.ofNat 64 offset) rfl
        (by simp [execBasic, held, ne.2, scratch1, RegOp.eval]; rfl) (by decide))).mono
      (by simp [scratch0, scratch1]) (by simp), by simp [scratch0]⟩

/-- **`addrIdx` puts `base + index * 2^scale` in `x16`**, writing only `x16` and `x17`. -/
theorem Runs.addrIdx (body : InBody target base size state) {b i : Lin.Operand (Loc Reg)}
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i) {x y : BitVec 64}
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) (scale : Nat) :
    ∃ next, Runs (addrIdx (ctx.src b) (ctx.src i) scale) [.x16, .x17] [] state next ∧
      next.regs .x16 = some (x + y * BitVec.ofNat 64 (2 ^ scale)) := by
  -- the index, the factor and their product
  obtain ⟨s1, run1, iIn⟩ := Runs.toReg body (scratch := scratch1) (by decide) iHeld
  have run2 := Runs.movImm (dst := scratch0) (by decide) s1 (2 ^ scale)
  have iNe := toReg1_ne iOk
  have run3 := Runs.setReg (instr := .reg .mul scratch0 (A64.toReg scratch1 (ctx.src i)).reg scratch0)
    (state := s1.setReg scratch0 (BitVec.ofNat 64 (2 ^ scale))) (r := scratch0)
    (value := y * BitVec.ofNat 64 (2 ^ scale)) rfl
    (by simp [execBasic, iIn, iNe.2, scratch0, RegOp.eval]; try rfl) (by decide)
  have run123 := (run1.append run2).append run3
  -- the base, kept so far, and the sum
  obtain ⟨s4, run4, bIn⟩ := Runs.toReg (body.of_writes run123.2 run123.1.sp) (scratch := scratch1)
    (by decide) ((srcValue_kept run123.2 run123.1.sp (operand_apart bOk (by simp [scratch0,
      scratch1]))).trans bHeld)
  have bNe := toReg1_ne bOk
  have product : s4.regs scratch0 = some (y * BitVec.ofNat 64 (2 ^ scale)) :=
    (run4.2.regs _ (by simp [scratch0, scratch1])).trans (by simp)
  have run5 := Runs.setReg (instr := .reg .add scratch0 (A64.toReg scratch1 (ctx.src b)).reg scratch0)
    (state := s4) (r := scratch0) (value := x + y * BitVec.ofNat 64 (2 ^ scale)) rfl
    (by simp [execBasic, bIn, product, RegOp.eval]; try rfl) (by decide)
  have all := ((run123.append run4).append run5).mono (regs' := [Reg.x16, Reg.x17]) (words' := [])
    (by simp [scratch0, scratch1]) (by simp)
  exact ⟨_, by simpa [A64.addrIdx, scratch0, scratch1] using all, by simp⟩

/-- The base brought into `x16` and the index into `x17`: their registers hold their words, and
only `x16` and `x17` change. -/
theorem Runs.baseIndex (body : InBody target base size state) {b i : Lin.Operand (Loc Reg)}
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i) {x y : BitVec 64}
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) :
    ∃ next, Runs ((A64.toReg scratch0 (ctx.src b)).code ++ (A64.toReg scratch1 (ctx.src i)).code)
        [.x16, .x17] [] state next ∧
      next.regs (A64.toReg scratch0 (ctx.src b)).reg = some x ∧
      next.regs (A64.toReg scratch1 (ctx.src i)).reg = some y := by
  obtain ⟨s1, run1, bIn⟩ := Runs.toReg body (scratch := scratch0) (by decide) bHeld
  obtain ⟨s2, run2, iIn⟩ := Runs.toReg (body.of_writes run1.2 run1.1.sp) (scratch := scratch1)
    (by decide) ((srcValue_kept run1.2 run1.1.sp (operand_apart iOk (by simp [scratch0]))).trans
      iHeld)
  exact ⟨s2, (run1.append run2).mono (by simp [scratch0, scratch1]) (by simp),
    (run2.2.regs _ (by simpa [scratch1] using (toReg_ne bOk).2)).trans bIn, iIn⟩

/-- The address of a register-offset access is Lin's indexed address. -/
theorem idx_addr {state : MachState} {r ri : Reg} {x y : BitVec 64} {width : Width}
    {scale offset : Nat} {scaled : Bool} (shift : idxShift width scale offset = some scaled)
    (notSp : r ≠ .sp) (hb : state.regs r = some x) (hi : state.regs ri = some y) :
    (state.idxOffset width ri scaled).bind (state.addr r) =
      some (Lin.indexedAddr x y scale offset) := by
  obtain ⟨rfl, factor⟩ := idxShift_some shift
  simp [MachState.idxOffset, hi, MachState.addr_reg notSp hb, factor, Lin.indexedAddr,
    effectiveAddr]

/-- **An indexed load puts the word it reads in the destination.** -/
theorem loadIdx_runs : ∀ (ctx : SelCtx) pc base state dst width b i scale offset code x y value,
    target.kit.loadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset = .ok code →
    target.InBody base ctx.frame.stackBytes state → target.LocOk ctx.frame dst →
    target.OperandOk ctx.frame b → target.OperandOk ctx.frame i →
    target.srcValue state (ctx.src b) = some x → target.srcValue state (ctx.src i) = some y →
    loadWord 64 (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) = some value →
    ∃ next, target.Straight code state next ∧ target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  intro ctx pc base state dst width b i scale offset code x y value selected body ok bOk iOk
    bHeld iHeld loaded
  cases selected
  unfold selectLoadIdx
  split
  · rename_i scaled shift
    obtain ⟨s2, run2, bIn, iIn⟩ := Runs.baseIndex body bOk iOk bHeld iHeld
    have addr := idx_addr shift (toReg_ne bOk).1 bIn iIn
    simp only [← show s2.mem = state.mem from run2.2.mem_eq] at loaded
    simpa using Runs.result (pc := pc) (value := value) (instr := .ldrIdx width
      (resultReg (ctx.spot dst)) (A64.toReg scratch0 (ctx.src b)).reg (A64.toReg scratch1 (ctx.src i)).reg
      scaled) body ok ⟨run2, by simp⟩ ⟨rfl, by
        simp only [Option.bind_eq_some_iff] at addr
        obtain ⟨off, hoff, haddr⟩ := addr
        simp [execBasic, MachState.load, hoff, haddr, loaded]; rfl⟩
  · obtain ⟨s3, run3, sum⟩ := Runs.addrIdx body bOk iOk bHeld iHeld scale
    obtain ⟨s4, b', run4, bHeld', eq, notSp, -⟩ := Runs.addressAt sum (by decide) width offset
    have run34 := run3.append run4
    simp only [← show s4.mem = state.mem from run34.2.mem_eq, Lin.indexedAddr, effectiveAddr]
      at loaded
    simp at loaded
    simpa [scratch0] using Runs.result (pc := pc) (value := value) (instr := .ldr width
      (resultReg (ctx.spot dst)) (addressFor width scratch0 offset).base
      (addressFor width scratch0 offset).offset) body ok ⟨run34.mono (regs' := [Reg.x16, Reg.x17])
        (by simp) (by simp), by simp⟩
      ⟨rfl, by simp [execBasic, MachState.load, scratch0, MachState.addr_reg notSp bHeld', eq,
        loaded]; rfl⟩

/-- **An indexed store writes the memory as Lin's does**, and changes only scratch registers. -/
theorem storeIdx_runs : ∀ (ctx : SelCtx) base state width b i scale offset src code x y value mem,
    target.kit.storeIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) = .ok code →
    target.InBody base ctx.frame.stackBytes state →
    target.OperandOk ctx.frame b → target.OperandOk ctx.frame i → target.OperandOk ctx.frame src →
    target.srcValue state (ctx.src b) = some x → target.srcValue state (ctx.src i) = some y →
    target.srcValue state (ctx.src src) = some value →
    storeWord (target.mem state) width.bytes (Lin.indexedAddr x y scale offset) value = some mem →
    ∃ next, target.Straight code state next ∧ target.mem next = mem ∧
      (∀ a, target.undef next a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ target.kit.conv.scratch := by
  intro ctx base state width b i scale offset src code x y value mem selected body bOk iOk srcOk
    bHeld iHeld srcHeld stored
  cases selected
  unfold selectStoreIdx
  split
  · -- one `str` with a register offset, from the word's register
    rename_i scaled r shift srcIs
    obtain ⟨s2, run2, bIn, iIn⟩ := Runs.baseIndex body bOk iOk bHeld iHeld
    have addr := idx_addr shift (toReg_ne bOk).1 bIn iIn
    simp only [Option.bind_eq_some_iff] at addr
    obtain ⟨off, hoff, haddr⟩ := addr
    have rHeld : s2.regs r = some value :=
      (run2.2.regs r (operand_apart srcOk (by simp) r srcIs)).trans
        (by simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue] using srcHeld)
    have mem2 : s2.mem = state.mem := run2.2.mem_eq
    refine ⟨{ s2 with mem }, ?_, rfl, fun _ => rfl, _, ⟨run2.2.regs, run2.2.defRegs, run2.2.world,
      run2.2.exitStatus⟩, by simp [kit, moves, regConv]⟩
    simpa using run2.1.append (.cons _ _ _ { s2 with mem } _ rfl
      (by simp [execBasic, MachState.store, hoff, haddr, rHeld, mem2, stored]) rfl (.nil _))
  · -- the address into `x16`, then the word into `x17` and a plain store
    obtain ⟨s3, run3, sum⟩ := Runs.addrIdx body bOk iOk bHeld iHeld scale
    obtain ⟨s4, b', run4, bHeld', eq, notSp, notX17⟩ := Runs.addressAt sum (by decide) width offset
    have run34 := (run3.append run4).mono (regs' := [Reg.x16, Reg.x17]) (words' := []) (by simp)
      (by simp)
    obtain ⟨s5, run5, srcIn⟩ := Runs.toReg (body.of_writes run34.2 run34.1.sp) (scratch := scratch1)
      (by decide) ((srcValue_kept run34.2 run34.1.sp (operand_apart srcOk (by simp))).trans srcHeld)
    have run345 := run34.append run5
    have b5 : s5.regs _ = some b' := (run5.2.regs _ (by simpa [scratch1] using notX17)).trans bHeld'
    have mem5 : s5.mem = state.mem := run345.2.mem_eq
    refine ⟨{ s5 with mem }, ?_, rfl, fun _ => rfl, _, ⟨run345.2.regs, run345.2.defRegs,
      run345.2.world, run345.2.exitStatus⟩, by simp [kit, moves, regConv, scratch1]⟩
    simp [Lin.indexedAddr, effectiveAddr] at stored
    simpa [scratch0] using run345.1.append (.cons _ _ _ { s5 with mem } _ rfl
      (by simp [execBasic, MachState.store, MachState.addr_reg notSp b5, eq, mem5, srcIn, stored])
      rfl (.nil _))

/-- **The indexed accesses define no label.** -/
theorem idx_noLabels (ctx : SelCtx) :
    (∀ dst width b i scale offset code, target.kit.loadIdx ctx dst width b i scale offset = .ok code →
      target.NoLabels code) ∧
    (∀ width b i scale offset src code, target.kit.storeIdx ctx width b i scale offset src = .ok code →
      target.NoLabels code) := by
  have notToReg := label_not_mem_toReg
  have notMove := label_not_mem_moveTo
  have notAddress : ∀ width base offset l, Instr.label l ∉ (addressFor width base offset).code := by
    intro width base offset l; simp only [addressFor]; split <;> (try split) <;> simp [A64.movImm]
  refine ⟨fun dst width b i scale offset code sel => ?_, fun width b i scale offset src code sel => ?_⟩
  all_goals cases sel; refine noLabels_of fun l => ?_
  · simp only [selectLoadIdx]; split <;>
      simp [addrIdx, finish, notToReg, notMove, notAddress, A64.movImm]
  · simp only [selectStoreIdx]; split <;> simp [addrIdx, notToReg, notAddress, A64.movImm]

end Millipede.A64
