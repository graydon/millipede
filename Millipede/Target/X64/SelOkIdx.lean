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

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-- The register `toReg .r10` brings an accepted operand into is neither `rsp` nor `r11`. -/
theorem toReg10_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)}
    (ok : target.OperandOk ctx.frame op) :
    (toReg .r10 (ctx.src op)).reg ≠ .rsp ∧ (toReg .r10 (ctx.src op)).reg ≠ .r11 := by
  rcases h : ctx.src op with (r | n) | imm
  · exact ⟨(src_reg_ok ok r h).1, (src_reg_ok ok r h).2.2⟩
  all_goals simp [toReg]

/-- The machine's address of an indexed operand is Lin's. -/
theorem idx_addr {state : MachState} {b i : Reg} {x y : BitVec 64} {scale offset : Nat}
    (hb : state.regs b = some x) (hi : state.regs i = some y) :
    state.addr { base := b, disp := (offset : Int), index := some (i, scale) } =
      some (Lin.indexedAddr x y scale offset) := by
  rw [MachState.addr_index state hb hi]
  simp [Lin.indexedAddr, effectiveAddr]

/-- The base and then the index brought into registers: the base's register holds its word and the
index's register its word, and only `r11` and `r10` change. -/
theorem run_baseIndex {ctx : SelCtx} {state : MachState} {b i : Lin.Operand (Loc Reg)}
    {x y : BitVec 64} (body : ∀ a, state.undef a = false)
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i)
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y) :
    ∃ mid, run ((toReg .r11 (ctx.src b)).code ++ (toReg .r10 (ctx.src i)).code) state = some mid ∧
      mid.regs (toReg .r11 (ctx.src b)).reg = some x ∧
      mid.regs (toReg .r10 (ctx.src i)).reg = some y ∧
      target.Writes ([.r11, .r10] : List Reg) [] state mid := by
  obtain ⟨m1, run1, held1, writes1⟩ := run_toReg .r11 (ctx.src b) bHeld
  obtain ⟨m2, run2, held2, writes2⟩ := run_toReg .r10 (ctx.src i) ((srcValue_kept writes1
    body (fun r e => by simpa using (src_reg_ok iOk r e).2.2) (by decide)).trans iHeld)
  refine ⟨m2, by rw [run_append, run1, Option.bind_some, run2], ?_, held2,
    (writes_trans writes1 writes2).mono (by simp) (by simp)⟩
  exact (writes_kept writes2 (by simpa using (toReg_ne bOk).2)).trans held1

/-- **An indexed load puts the word it reads in the destination.** -/
theorem loadIdx_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState)
    (dst : Loc Reg) (width : Width) (b i : Lin.Operand (Loc Reg)) (scale offset : Nat)
    (code : List Instr) (x y value : BitVec 64)
    (selected : selectLoadIdx ctx (ctx.spot dst) width (ctx.src b) (ctx.src i) scale offset =
      .ok code)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i)
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y)
    (load : loadWord 64 state.mem width.bytes (Lin.indexedAddr x y scale offset) = some value) :
    ∃ next, target.Straight code state next ∧ target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  simp only [selectLoadIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›; subst selected
  have dstOk := dstOk_spot ok
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  obtain ⟨mid, ran, held1, held2, writes⟩ := run_baseIndex body.defined bOk iOk bHeld iHeld
  have machLoad : mid.load width.bytes (idxMem (ctx.src b) (ctx.src i) scale offset) =
      some value := by
    have defined : ∀ a, mid.undef a = false := writes.defined body.defined
    simp [MachState.load, MachState.loadAt, idxMem, idx_addr held1 held2, writes_mem writes,
      load, MachState.anyUndef, defined]
  refine finish_runs body dstOk ⟨?_, ⟨{ mid.setReg (resultReg (ctx.spot dst)) value with
    rip := mid.rip }, ?_, patDone_of (writes_trans writes
    (writes_rip (writes_setReg mid (resultReg (ctx.spot dst)) value) _)) (fun r hr => ?_)
      (dstOk_ne_rsp dstOk _ · rfl), by simp [MachState.setReg]⟩, resOk⟩
  · have := toReg_keepsRsp (ctx.src b) (by decide : Reg.r11 ≠ .rsp)
    have := toReg_keepsRsp (ctx.src i) (by decide : Reg.r10 ≠ .rsp)
    cases width <;> simp_all [loadInstr, keepsRsp]
  · rw [run_append, ran, Option.bind_some]
    cases width <;> simp_all [loadInstr, execPlain, Width.bytes]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr)

/-- **An indexed store writes the memory as Lin's does**, and changes only scratch registers. -/
theorem storeIdx_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState) (width : Width)
    (b i : Lin.Operand (Loc Reg)) (scale offset : Nat) (src : Lin.Operand (Loc Reg))
    (code : List Instr) (x y value : BitVec 64) (mem : Memory)
    (selected : selectStoreIdx ctx width (ctx.src b) (ctx.src i) scale offset (ctx.src src) =
      .ok code)
    (body : target.InBody base ctx.frame.stackBytes state)
    (bOk : target.OperandOk ctx.frame b) (iOk : target.OperandOk ctx.frame i)
    (srcOk : target.OperandOk ctx.frame src)
    (bHeld : target.srcValue state (ctx.src b) = some x)
    (iHeld : target.srcValue state (ctx.src i) = some y)
    (srcHeld : target.srcValue state (ctx.src src) = some value)
    (store : storeWord state.mem width.bytes (Lin.indexedAddr x y scale offset) value = some mem) :
    ∃ next, target.Straight code state next ∧ next.mem = mem ∧ (∀ a, next.undef a = false) ∧
      ∃ regs : List Reg, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ scratchRegs := by
  simp only [selectStoreIdx, bind, Except.bind, pure, Except.pure] at selected
  split at selected; · simp only [reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›
  obtain ⟨m1, ran1, held1, held2, writes1⟩ := run_baseIndex body.defined bOk iOk bHeld iHeld
  obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp store
  split at selected
  · -- the word in a register: one store through `[base + index * 2^scale + disp]`
    rename_i r srcIs
    simp only [Except.ok.injEq] at selected; subst selected
    have ne := src_reg_ok srcOk r srcIs
    have rHeld : m1.regs r = some value := by
      have := (srcValue_kept writes1 body.defined (fun r' e => by
        rw [srcIs] at e; cases e; simp [ne.2.1, ne.2.2]) (by decide)).trans srcHeld
      simpa [srcIs, SelTarget.srcValue, SelTarget.spotValue, target] using this
    have stores : m1.store width.bytes (idxMem (ctx.src b) (ctx.src i) scale offset) value =
        some (m1.stored width.bytes (Lin.indexedAddr x y scale offset) value) := by
      simp only [MachState.store, idxMem, idx_addr held1 held2, Option.bind_eq_bind,
        Option.bind_some]
      exact storeAt_some value (by rw [writes_mem writes1]; exact writable)
    refine ⟨{ stored m1 width.bytes (Lin.indexedAddr x y scale offset) value with rip := m1.rip },
      straight_of_run ?_ ?_, by simp [stored, writes_mem writes1], fun a' => ?_, [.r11, .r10],
      ⟨writes1.regs, writes1.defRegs, writes1.world, writes1.exitStatus⟩, by simp [scratchRegs]⟩
    · have := toReg_keepsRsp (ctx.src b) (by decide : Reg.r11 ≠ .rsp)
      have := toReg_keepsRsp (ctx.src i) (by decide : Reg.r10 ≠ .rsp)
      cases width <;> simp_all [storeInstr, keepsRsp]
    · rw [run_append, ran1, Option.bind_some]
      cases width <;> simp only [Width.bytes] at stores <;>
        simp [storeInstr, execPlain, Width.bytes, rHeld, stores]
    · simp only [stored, MachState.markBytes]
      split
      · rfl
      · exact writes1.defined body.defined a'
  simp only [Except.ok.injEq] at selected; subst selected
  -- `lea` puts the address in `r11`
  let addr : Nat := Lin.indexedAddr x y scale 0
  have leaAddr : m1.addr (idxMem (ctx.src b) (ctx.src i) scale 0) = some addr := by
    simpa [idxMem] using idx_addr (offset := 0) held1 held2
  let m2 : MachState := { m1.setReg .r11 (BitVec.ofNat 64 addr) with rip := m1.rip }
  have writes2 : target.Writes ([.r11] : List Reg) [] m1 m2 :=
    writes_rip (writes_setReg m1 .r11 _) _
  -- the word into `r10` or its register
  have srcKept : target.srcValue m2 (ctx.src src) = some value := by
    refine (srcValue_kept (writes_trans writes1 writes2) body.defined (fun r e => ?_)
      (by decide)).trans srcHeld
    have := src_reg_ok srcOk r e
    simp [this.2.1, this.2.2]
  obtain ⟨m3, ran3, held3, writes3⟩ := run_toReg .r10 (ctx.src src) srcKept
  have writes := writes_trans (writes_trans writes1 writes2) writes3
  have r11Held : m3.regs .r11 = some (BitVec.ofNat 64 addr) := by
    rw [writes_kept writes3 (by simp)]; simp [m2, MachState.setReg]
  have address : (BitVec.ofNat 64 addr + BitVec.ofInt 64 (offset : Int)).toNat =
      Lin.indexedAddr x y scale offset := by
    simp [addr, Lin.indexedAddr, effectiveAddr, BitVec.toNat_add, Nat.add_mod_mod]
  refine ⟨{ stored m3 width.bytes (Lin.indexedAddr x y scale offset) value with rip := m3.rip },
    straight_of_run ?_ ?_, by simp [stored, writes_mem writes], fun a' => ?_, [.r11, .r10, .r11, .r10],
    ⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, by simp [scratchRegs]⟩
  · have := toReg_keepsRsp (ctx.src b) (by decide : Reg.r11 ≠ .rsp)
    have := toReg_keepsRsp (ctx.src i) (by decide : Reg.r10 ≠ .rsp)
    have := toReg_keepsRsp (ctx.src src) (by decide : Reg.r10 ≠ .rsp)
    cases width <;> simp_all [storeInstr, keepsRsp]
  · rw [List.append_assoc, List.append_assoc, run_append, ran1, Option.bind_some,
      List.singleton_append, run_cons]
    simp only [execPlain, leaAddr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rw [show { m1.setReg .r11 (BitVec.ofNat 64 addr) with rip := m1.rip } = m2 from rfl, run_append,
      ran3, Option.bind_some]
    have wr : m3.mem.writable (BitVec.ofNat 64 addr + BitVec.ofInt 64 (offset : Int)).toNat
        width.bytes = true := by rw [writes_mem writes, address]; exact writable
    have stores : m3.store width.bytes { base := .r11, disp := (offset : Int) } value =
        some (m3.stored width.bytes (Lin.indexedAddr x y scale offset) value) := by
      simp only [MachState.store, MachState.addr, r11Held, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, address]
      exact storeAt_some value (address ▸ wr)
    cases width <;> simp only [Width.bytes] at stores <;>
      simp [storeInstr, execPlain, Width.bytes, held3, stores]
  · simp only [stored, MachState.markBytes]
    split
    · rfl
    · exact writes.defined body.defined a'

end Millipede.X64.Sel
