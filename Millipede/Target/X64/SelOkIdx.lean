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
  rw [MachState.addr_index state hb hi]
  simp [Lin.indexedAddr, effectiveAddr]

/-- The base and then the index brought into registers: the base's register holds its word and the
index's register its word, and only `r11` and `r10` change. -/
private theorem run_baseIndex {ctx : SelCtx} {state : MachState} {b i : Lin.Operand (Loc Reg)}
    {x y : BitVec 64} (body : ∀ a, state.undef a = false) (bOk : target.OperandOk ctx.frame b)
    (iOk : target.OperandOk ctx.frame i) (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) :
    ∃ mid,
      run ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) state = some mid ∧
        mid.regs (toReg .r11 (ctx.src b)).reg = some x ∧
        mid.regs (toReg .r10 (ctx.src i)).reg = some y ∧
        target.Writes ([.r11, .r10] : List Reg) [] state mid := by
  obtain ⟨m1, run1, held1, writes1⟩ := run_toReg .r11 (ctx.src b) bHeld
  obtain ⟨m2, run2, held2, writes2⟩ :=
    run_toReg .r10 (ctx.src i)
      ((srcValue_kept writes1 body (fun r e => by simpa using (src_reg_ok iOk r e).2.2)
            (by decide)).trans
        iHeld)
  refine
    ⟨m2, by rw [run_append, run1, Option.bind_some, run2], ?_, held2,
      (writes_trans writes1 writes2).mono (by simp) (by simp)⟩
  exact (writes_kept writes2 (by simpa using (toReg_ne bOk).2)).trans held1

/-- **An indexed load puts the word it reads in the destination.** -/
public theorem loadIdx_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState)
    (dst : Loc Reg) (width : Width) (b i : Lin.Operand (Loc Reg)) (scale offset : Nat)
    (code : List Instr) (x y value : BitVec 64)
    (selected :
      selectLoadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i)
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y)
    (load : loadWord 64 state.mem width.bytes (Lin.indexedAddr x y scale offset) = some value) :
    ∃ next,
      target.Straight code state next ∧
        target.spotValue next (ctx.spot dst) = some value ∧
        target.PatDone ctx pc base (ctx.spot dst) state next := by
  simp only [selectLoadIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›; subst selected
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok (dstOk_spot ok)
  obtain ⟨mid, ran, held1, held2, writes⟩ := run_baseIndex body.defined bOk iOk bHeld iHeld
  have k1 :
    KRun ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) [.r11, .r10] [] state
      mid :=
    ⟨by simp [toReg_keepsRsp], ran, writes⟩
  have defined : ∀ a, mid.undef a = false := k1.writes.defined body.defined
  have mem1 : mid.mem = state.mem := k1.writes.mem_eq
  have machLoad :
    mid.load width.bytes (idxMem (ctx.src b) (ctx.src i) scale offset) = some value := by
    simp [MachState.load, MachState.loadAt, idxMem, idx_addr held1 held2, mem1, load,
      MachState.anyUndef, defined]
  have k :=
    k1.append
      (KRun.setReg
        (loadInstr width (resultReg (ctx.spot dst)) (idxMem (ctx.src b) (ctx.src i) scale offset))
        mid (resultReg (ctx.spot dst)) value mid.flags
        (by cases width <;> simp [loadInstr, keepsRsp, resNotRsp])
        (by
          cases width <;>
            (simp [Width.bytes] at machLoad; simp [loadInstr, execPlain, machLoad]; rfl)))
  simpa [List.append_assoc] using
    finish_runs body (dstOk_spot ok)
      ⟨k.keeps,
        ⟨_, k.ran,
          patDone_of k.writes
            (fun r hr => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with (rfl | rfl) | rfl <;>
                first
                | exact .inr (.inl rfl)
                | exact .inl rfl
                | exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr))
            (fun e => dstOk_ne_rsp (dstOk_spot ok) _ e rfl),
          by simp [MachState.setReg]⟩,
        resOk⟩

/-- **An indexed store writes the memory as Lin's does**, and changes only scratch registers. -/
public theorem storeIdx_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState) (width : Width)
    (b i : Lin.Operand (Loc Reg)) (scale offset : Nat) (src : Lin.Operand (Loc Reg))
    (code : List Instr) (x y value : BitVec 64) (mem : Memory)
    (selected :
      selectStoreIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state) (bOk : target.OperandOk ctx.frame b)
    (iOk : target.OperandOk ctx.frame i) (srcOk : target.OperandOk ctx.frame src)
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y)
    (srcHeld : target.srcValue state (ctx.src src) = some value)
    (store : storeWord state.mem width.bytes (Lin.indexedAddr x y scale offset) value = some mem) :
    ∃ next,
      target.Straight code state next ∧
        next.mem = mem ∧
        (∀ a, next.undef a = false) ∧
        ∃ regs : List Reg, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ scratchRegs := by
  simp only [selectStoreIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected; · simp only [reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m1, ran1, held1, held2, writes1⟩ := run_baseIndex body.defined bOk iOk bHeld iHeld
  have k1 :
    KRun ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) [.r11, .r10] [] state
      m1 :=
    ⟨by simp [toReg_keepsRsp], ran1, writes1⟩
  obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp store
  have finishStore :
    ∀ {pre : List Instr} {regs : List Reg} {m : MachState} {addrMem : Mem} {r : Reg},
      KRun pre regs [] state m →
        (∀ r' ∈ regs, r' ∈ scratchRegs) →
        m.regs r = some value →
        m.addr addrMem = some (Lin.indexedAddr x y scale offset) →
        ∃ next,
          target.Straight (pre ++ [storeInstr width addrMem r]) state next ∧
            next.mem =
              state.mem.writeNat (Lin.indexedAddr x y scale offset) width.bytes value.toNat ∧
            (∀ a, next.undef a = false) ∧
            ∃ regs : List Reg,
              target.RegWrites regs state next ∧ ∀ r' ∈ regs, r' ∈ scratchRegs := by
    intro pre regs m addrMem r kp regSub rHeld mAddr
    have memM : m.mem = state.mem := kp.writes.mem_eq
    have stores :
      m.store width.bytes addrMem value =
        some (stored m width.bytes (Lin.indexedAddr x y scale offset) value) := by
      simp only [MachState.store, mAddr, Option.bind_eq_bind, Option.bind_some]
      exact storeAt_some value (memM ▸ writable)
    have all :=
      kp.append
        (KRun.store (count := width.bytes) (storeInstr width addrMem r) m
          (by cases width <;> decide) (Lin.indexedAddr x y scale offset) value
          (by cases width <;> simp [storeInstr, keepsRsp])
          (by
            cases width <;>
              ( simp [Width.bytes] at stores
                simp [storeInstr, execPlain, rHeld, stores, Width.bytes])))
    exact
      ⟨_, all.straight, by simp [memM], all.writes.defined body.defined, regs,
        ⟨kp.writes.regs, kp.writes.defRegs, kp.writes.world, kp.writes.exitStatus⟩, regSub⟩
  split at selected
  · rename_i r srcIs
    simp only [Except.ok.injEq] at selected; subst selected
    have ne := src_reg_ok srcOk r srcIs
    have rHeld : m1.regs r = some value := by
      have :=
        (srcValue_kept k1.writes body.defined
              (fun r' e => by
                rw [srcIs] at e; cases e; simp [ne.2.1, ne.2.2])
              (by decide)).trans
          srcHeld
      simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue, target] using this
    simpa [List.append_assoc] using
      finishStore k1 (by simp [scratchRegs]) rHeld (by simpa [idxMem] using idx_addr held1 held2)
  simp only [Except.ok.injEq] at selected; subst selected
  let addr : Nat := Lin.indexedAddr x y scale 0
  have k2 :=
    KRun.setReg (.lea .r11 (idxMem (ctx.src b) (ctx.src i) scale 0)) m1 .r11 (BitVec.ofNat 64 addr)
      m1.flags (by simp [keepsRsp])
      (by
        simp [execPlain,
          show m1.addr (idxMem (ctx.src b) (ctx.src i) scale 0) = some addr from by
              simpa [idxMem] using idx_addr (offset := 0) held1 held2];
        rfl)
  have k12 := k1.append k2
  obtain ⟨m3, k3, held3⟩ :=
    KRun.ofToReg .r10 (by decide) (ctx.src src)
      ((srcValue_kept k12.writes body.defined
            (fun r e => by
              have := src_reg_ok srcOk r e; simp [this.2.1, this.2.2])
            (by decide)).trans
        srcHeld)
  have r11Held : m3.regs .r11 = some (BitVec.ofNat 64 addr) := by
    rw [writes_kept k3.writes (by simp)]; simp [MachState.setReg]
  simpa [List.append_assoc] using
    finishStore (k12.append k3) (by simp [scratchRegs]) held3
      (by
        simp [MachState.addr, r11Held, addr, Lin.indexedAddr, effectiveAddr, BitVec.toNat_add,
          Nat.add_mod_mod])

end Millipede.X64.Sel
