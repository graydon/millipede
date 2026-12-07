module

public import Millipede.Target.X64.SelOkRun
public import Millipede.Backend.SelMoves

/-!
# x86-64's moves, frame addresses, loads, stores and conditional jumps

The pieces of x86-64's selector that run straight through, each proved as `SelTarget.Patterns`
states it: `moveTo_runs`, `frameAddr_runs`, `load_runs`, `store_runs`, `jnz_runs` and `jcmp_runs`.
A pattern loads its operands into registers with `run_toReg` and `run_toAluSrc`, computes into
the destination's register or `r11`, and `run_finish` moves the result to the destination, with
`PatDone` saying what the pattern wrote; `finish_runs` puts the two together from `Computes`.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open MachState (stored storeAt_some)
open Millipede.Backend.SelTarget (Writes)
open Millipede.Lin (Loc)
open Millipede.Flat (Width)

/-! ## Registers and operands -/

/-- An allocatable register is neither `rsp` nor a scratch register. -/
theorem allocatable_ne {r : Reg} (h : r ∈ regConv.allocatable) :
    r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  revert h; cases r <;> decide

/-- `r10` is a scratch register. -/
theorem r10_scratch : Reg.r10 ∈ regConv.scratch := by decide

/-- `r11` is a scratch register. -/
theorem r11_scratch : Reg.r11 ∈ regConv.scratch := by decide

/-- A `mapM` into `Option` gives a list exactly when it gives each element's image at its
index. -/
theorem mapM_some_iff {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = some ys ↔
      xs.length = ys.length ∧ ∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]
  | [], ys => by cases ys <;> simp [eq_comm]
  | x :: xs, ys => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, mapM_some_iff]
    constructor
    · rintro ⟨y, hy, ys, ⟨len, each⟩, rfl⟩
      refine ⟨by simp [len], fun i h h' => ?_⟩
      cases i <;> first | exact hy | exact each _ (by simp at h; omega) (by simp at h'; omega)
    · rintro ⟨len, each⟩
      cases ys with
      | nil => simp at len
      | cons y ys => exact ⟨y, each 0 (by simp) (by simp), ys, ⟨by simpa using len,
          fun i h h' => each (i + 1) (by simp; omega) (by simp; omega)⟩, rfl⟩

/-- A move whose destination register is not `rsp` keeps `rsp`. -/
theorem moveTo_keepsRsp (dst : Spot) (src : Src) (h : ∀ d, dst = .reg d → d ≠ .rsp) :
    (moveTo dst src).all keepsRsp = true := by
  cases dst <;> rcases src with (s | offset) | imm <;> simp only [moveTo] <;> (try split) <;>
    simp_all [keepsRsp]

/-- A spot a move may write is not `rsp`. -/
theorem dstOk_ne_rsp {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    ∀ d, dst = .reg d → d ≠ .rsp := by
  rintro d rfl
  rcases (ok : d ∈ regConv.allocatable ∨ d = .r10) with h | rfl
  · exact (allocatable_ne h).1
  · exact (by decide : Reg.r10 ≠ .rsp)

/-- The spot of a location selection accepts is one a move may write. -/
theorem dstOk_spot {ctx : SelCtx} {dst : Loc Reg} (ok : target.LocOk ctx.frame dst) :
    target.DstOk ctx.frame.stackBytes (ctx.spot dst) := by
  cases dst with
  | reg r => exact .inl ok
  | stack n =>
    have below := ctx.frame.spill_below_data n ok
    have := ctx.frame.data_below_saved
    show ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes
    simp only [Frame.stackBytes, Frame.rbpOffset]; omega

/-- The source of an operand selection accepts that is a register is an allocatable one. -/
theorem src_reg_ok {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op)
    (r : Reg) (e : ctx.src op = .loc (.reg r)) : r ≠ .rsp ∧ r ≠ .r10 ∧ r ≠ .r11 := by
  rcases op with (r' | n) | imm <;> simp [Backend.SelCtx.src, Backend.SelCtx.spot] at e
  subst e; exact allocatable_ne ok

/-- The register `toReg .r11` brings an operand selection accepts into is neither `rsp` nor
`r10`. -/
theorem toReg_ne {ctx : SelCtx} {op : Lin.Operand (Loc Reg)} (ok : target.OperandOk ctx.frame op) :
    (toReg .r11 (ctx.src op)).reg ≠ .rsp ∧ (toReg .r11 (ctx.src op)).reg ≠ .r10 := by
  rcases h : ctx.src op with (r | n) | imm
  · exact ⟨(src_reg_ok ok r h).1, (src_reg_ok ok r h).2.1⟩
  all_goals simp [toReg]

/-- The word of a source is kept by code that writes neither its register, nor `rsp`, nor
memory. -/
theorem srcValue_kept {regs : List Reg} {state mid : MachState} {src : Src}
    (writes : target.Writes regs [] state mid) (defined : ∀ a, state.undef a = false)
    (notSrc : ∀ r, src = .loc (.reg r) → r ∉ regs) (notRsp : Reg.rsp ∉ regs) :
    target.srcValue mid src = target.srcValue state src := by
  rcases src with (r | offset) | imm
  · exact writes.regs r (notSrc r rfl)
  · have spMid : mid.regs .rsp = state.regs .rsp := writes.regs .rsp notRsp
    cases sp : state.regs .rsp with
    | none =>
      show (mid.regs .rsp).bind _ = (state.regs .rsp).bind _
      rw [spMid, sp]; rfl
    | some base => exact Writes.slot_apart writes (spMid.trans sp) sp defined (by simp)
  · rfl

/-- Bringing a source into a register leaves its word in the register `toReg` names and writes
nothing but the scratch register. -/
theorem run_toReg (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next, run (toReg scratch src).code state = some next ∧
      next.regs (toReg scratch src).reg = some value ∧
      target.Writes ([scratch] : List Reg) [] state next := by
  rcases src with (r | offset) | imm
  · exact ⟨state, rfl, held, (Writes.refl _).mono (by simp) (by simp)⟩
  all_goals exact run_moveTo_reg scratch _ held

/-- Bringing a source into a register other than `rsp` keeps `rsp`. -/
theorem toReg_keepsRsp {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    (toReg scratch src).code.all keepsRsp = true := by
  rcases src with (r | n) | imm <;> simp [toReg, moveTo, keepsRsp, hs]

/-- Preparing an ALU operand in a register other than `rsp` keeps `rsp`. -/
theorem toAluSrc_keepsRsp {scratch : Reg} (src : Src) (hs : scratch ≠ .rsp) :
    (toAluSrc scratch src).code.all keepsRsp = true := by
  rcases src with (r | n) | imm <;> simp only [toAluSrc, toReg] <;> (try split) <;>
    simp [moveTo, keepsRsp, hs]

/-- The word an ALU operand holds. -/
def AluSrc.value (state : MachState) : AluSrc → Option (BitVec 64)
  | .reg r => state.regs r
  | .imm value => some (BitVec.ofInt 64 value)

/-- Preparing an ALU operand leaves its word in the operand and writes nothing but the scratch
register. A 32-bit immediate that `imm32Of` chooses sign-extends to the word of the Lin
immediate. -/
theorem run_toAluSrc (scratch : Reg) (src : Src) {state : MachState} {value : BitVec 64}
    (held : target.srcValue state src = some value) :
    ∃ next, run (toAluSrc scratch src).code state = some next ∧
      (toAluSrc scratch src).operand.value next = some value ∧
      target.Writes ([scratch] : List Reg) [] state next := by
  rcases src with (r | offset) | imm
  · exact ⟨state, rfl, held, (Writes.refl _).mono (by simp) (by simp)⟩
  · simpa [toAluSrc, AluSrc.value] using run_toReg scratch (.loc (.slot offset)) held
  · simp only [SelTarget.srcValue, Option.some.injEq] at held; subst held
    cases h : imm32Of imm with
    | some i =>
      refine ⟨state, by simp [toAluSrc, h], ?_, (Writes.refl _).mono (by simp) (by simp)⟩
      simp only [toAluSrc, h, AluSrc.value, Option.some.injEq]
      simp only [imm32Of, Backend.wordOf] at h
      apply BitVec.eq_of_toNat_eq
      by_cases small : imm % 2 ^ 64 < 2 ^ 31 <;> by_cases large : 2 ^ 64 - 2 ^ 31 ≤ imm % 2 ^ 64 <;>
        simp only [small, large, ite_true, ite_false, Option.some.injEq, reduceCtorEq] at h <;>
        subst h <;> simp [BitVec.toNat_ofInt] <;> omega
    | none =>
      exact ⟨{ state.setReg scratch (BitVec.ofNat 64 (Backend.wordOf imm)) with rip := state.rip },
        by simp [toAluSrc, h, execPlain], by
        simp [toAluSrc, h, AluSrc.value, MachState.setReg, ofNat_wordOf],
        writes_rip (writes_setReg state scratch _) state.rip⟩

/-- `op dst, operand` computes the operation on the destination's word and the operand's. -/
theorem exec_aluInstr (op : AluOp) (dst : Reg) (operand : AluSrc) {state : MachState}
    {lhs rhs : BitVec 64} (rip : BitVec 64) (hl : state.regs dst = some lhs)
    (hr : operand.value state = some rhs) :
    execPlain state rip (aluInstr op dst operand) =
      some { (match (op.eval lhs rhs).value with
              | some value => state.setReg dst value
              | none => state) with flags := (op.eval lhs rhs).flags, rip } := by
  cases operand <;> simp only [AluSrc.value, Option.some.injEq] at hr <;> (try subst hr) <;>
    simp only [aluInstr, execPlain, Option.bind_eq_bind, Option.bind_some, Option.pure_def, *] <;>
    rfl

/-- Two operands brought into registers for a comparison, `toReg` into `r11` and `toAluSrc`
into `r10`, hold their words, writing nothing but the scratch registers. -/
theorem run_operands {state : MachState} {lhs rhs : Src} {x y : BitVec 64}
    (defined : ∀ a, state.undef a = false)
    (lhsHeld : target.srcValue state lhs = some x) (rhsHeld : target.srcValue state rhs = some y)
    (notScratch : ∀ r, lhs = .loc (.reg r) ∨ rhs = .loc (.reg r) → r ≠ .r10 ∧ r ≠ .r11) :
    ∃ mid, run ((toReg .r11 lhs).code ++ (toAluSrc .r10 rhs).code) state = some mid ∧
      mid.regs (toReg .r11 lhs).reg = some x ∧ (toAluSrc .r10 rhs).operand.value mid = some y ∧
      target.Writes ([.r11, .r10] : List Reg) [] state mid := by
  obtain ⟨m1, run1, held1, writes1⟩ := run_toReg .r11 lhs lhsHeld
  obtain ⟨m2, run2, held2, writes2⟩ := run_toAluSrc .r10 rhs ((srcValue_kept writes1 defined
    (fun r e => by simpa using (notScratch r (.inr e)).2) (by decide)).trans rhsHeld)
  refine ⟨m2, by rw [run_append, run1, Option.bind_some, run2], ?_, held2,
    writes_trans writes1 writes2⟩
  refine (writes_kept writes2 ?_).trans held1
  rcases lhs with (r | n) | imm
  · simpa [toReg] using (notScratch r (.inl rfl)).1
  all_goals simp [toReg]

/-! ## What a pattern writes -/

/-- Code that writes scratch registers and its destination's register, and no memory, writes as
a pattern of the instruction at `pc` that writes `dst` may. -/
theorem patDone_of {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {state mid : MachState}
    {regs : List Reg} (writes : target.Writes regs [] state mid)
    (which : ∀ r ∈ regs, r = .r10 ∨ r = .r11 ∨ dst = .reg r) (notRsp : dst ≠ .reg .rsp) :
    target.PatDone ctx pc base dst state mid := by
  refine ⟨regs, [], writes, fun h => ?_, fun r hr => ?_, by simp⟩
  · rcases which _ h with e | e | e <;> first | exact notRsp e | cases e
  · rcases which r hr with rfl | rfl | rfl
    · exact .inr (.inl r10_scratch)
    · exact .inr (.inl r11_scratch)
    · exact .inl (List.mem_singleton_self _)

/-- **The last move of a pattern runs.** From a state that a pattern wrote as `PatDone` allows,
with the result in a register that is not `rsp`, moving it to the destination leaves it there,
and the whole pattern still writes as `PatDone` allows. -/
theorem run_finish {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {state mid : MachState}
    (body : target.InBody base ctx.frame.stackBytes state)
    (ok : target.DstOk ctx.frame.stackBytes dst) (done : target.PatDone ctx pc base dst state mid)
    {res : Reg} {value : BitVec 64} (held : mid.regs res = some value ∧ (res = .r11 ∨ dst = .reg res)) :
    ∃ next, run (moveTo dst (.loc (.reg res))) mid = some next ∧
      target.spotValue next dst = some value ∧ target.PatDone ctx pc base dst state next := by
  obtain ⟨regs, words, writes, noSp, regOk, wordOk⟩ := done
  have body' := SelTarget.InBody.of_writes body writes (writes.regs _ noSp)
  have size : ∀ offset, dst = .slot offset → offset + 8 ≤ ctx.frame.stackBytes := by
    rintro offset rfl; exact ok
  obtain ⟨next, ran, value', regs', writes', which⟩ := run_moveTo body'.sp dst (.loc (.reg res))
    held.1 (fun offset e => ⟨by have := body.noWrap; have := size offset e; omega,
      SelTarget.writable_sub body'.writable (by omega) (by have := size offset e; omega)⟩)
  refine ⟨next, ran, value', List.append regs regs', words ++ target.spotWords base dst,
    writes.trans writes', fun h => ?_, fun r hr => ?_, fun w hw => ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact noSp h
    · rcases which _ h with h | ⟨h, -⟩
      · cases dst with
        | reg d => cases List.mem_singleton.mp h; exact dstOk_ne_rsp ok _ rfl rfl
        | slot => cases h
      · cases h
  · -- a register the move writes is the destination's or `r11`, and one it does not write is as
    -- the pattern left it
    by_cases e : r ∈ regs'
    · exact (which r e).elim .inl fun ⟨h, _⟩ => .inr (.inl (h ▸ r11_scratch))
    · exact (regOk r ((List.mem_append.mp hr).resolve_right e)).imp_right
        (·.imp_right (·.imp_right (·.imp_right ((writes'.regs r e).trans ·))))
  · exact (List.mem_append.mp hw).elim (wordOk w) .inl

/-- What the code before the last move of a pattern does: it keeps `rsp`, runs, writes as
`PatDone` allows, and leaves the value in `res`, which is `r11` or the destination's register.
This is proof-only evidence. -/
structure Computes (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (pre : List Instr)
    (res : Reg) (value : BitVec 64) (state : MachState) : Prop where
  /-- every instruction keeps `rsp` -/
  keeps : pre.all keepsRsp = true
  /-- the code runs, writes as a pattern may, and leaves the value in `res` -/
  ran : ∃ mid, run pre state = some mid ∧ target.PatDone ctx pc base dst state mid ∧
    mid.regs res = some value
  /-- `res` is `r11` or the destination's register -/
  res : res = .r11 ∨ dst = .reg res

/-- **A pattern whose code before its last move computes the value puts it in the destination**,
running straight. -/
theorem finish_runs {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot} {pre : List Instr}
    {res : Reg} {value : BitVec 64} {state : MachState}
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.DstOk ctx.frame.stackBytes dst)
    (computes : Computes ctx pc base dst pre res value state) :
    ∃ next, target.Straight (pre ++ moveTo dst (.loc (.reg res))) state next ∧
      target.spotValue next dst = some value ∧ target.PatDone ctx pc base dst state next := by
  obtain ⟨mid, ran, done, held⟩ := computes.ran
  obtain ⟨next, ran', value', done'⟩ := run_finish body ok done ⟨held, computes.res⟩
  exact ⟨next, straight_of_run (by simp [computes.keeps, moveTo_keepsRsp _ _ (dstOk_ne_rsp ok)])
    (by rw [run_append, ran, Option.bind_some]; exact ran'), value', done'⟩

/-! ## Moves -/

/-- **A move runs**, writing its destination and, for a frame word, `r11`. -/
theorem moveTo_runs (base : BitVec 64) (size : Nat) (state : MachState) (dst : Spot) (src : Src)
    (value : BitVec 64) (body : target.InBody base size state) (ok : target.DstOk size dst)
    (held : target.srcValue state src = some value) :
    ∃ next, target.Straight (moveTo dst src) state next ∧ target.spotValue next dst = some value ∧
      ∃ regs : List Reg, target.Writes regs (target.spotWords base dst) state next ∧
        ∀ r ∈ regs, r ∈ target.spotRegs dst ∨ (r = .r11 ∧ ∃ offset, dst = .slot offset) ∨
          (r ∈ scratchRegs ∧ r ≠ .r10 ∧ r ≠ .r11) := by
  obtain ⟨next, ran, value', regs, writes, which⟩ := run_moveTo body.sp dst src held
    (fun offset e => by
      subst e
      have : offset + 8 ≤ size := ok
      exact ⟨by have := body.noWrap; omega,
        SelTarget.writable_sub body.writable (by omega) (by omega)⟩)
  exact ⟨next, straight_of_run (moveTo_keepsRsp dst src (dstOk_ne_rsp ok)) ran, value', regs,
    writes, fun r hr => (which r hr).imp_right .inl⟩

/-! ## Frame addresses, loads and stores -/

/-- A displacement selection accepts is the offset. -/
theorem disp_ok {ctx : SelCtx} {offset : Nat} {d : Int} (h : disp ctx offset = .ok d) :
    d = (offset : Int) := by
  simp only [disp] at h
  split at h <;> simp_all [Backend.SelCtx.refuse]

/-- The register `resultReg` names for a spot a move may write is not `rsp`, and is `r11` or the
spot's; writing it alone writes as a pattern may. -/
theorem resultReg_ok {size : Nat} {dst : Spot} (ok : target.DstOk size dst) :
    resultReg dst ≠ .rsp ∧ (resultReg dst = .r11 ∨ dst = .reg (resultReg dst)) := by
  cases dst with
  | reg d => exact ⟨dstOk_ne_rsp ok d rfl, .inr rfl⟩
  | slot => exact ⟨(by decide : Reg.r11 ≠ .rsp), .inl rfl⟩

/-- **The address of a frame word goes to the destination.** -/
theorem frameAddr_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState)
    (dst : Loc Reg) (total : Nat) (code : List Instr)
    (selected : selectFrameAddr ctx (ctx.spot dst) total = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst) :
    ∃ next, target.Straight code state next ∧
      target.spotValue next (ctx.spot dst) = some (BitVec.ofNat 64 (base.toNat + total)) ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  simp only [selectFrameAddr, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›; subst selected
  have dstOk := dstOk_spot ok
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  have address : BitVec.ofNat 64 (base + BitVec.ofInt 64 (total : Int)).toNat =
      BitVec.ofNat 64 (base.toNat + total) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have sp : state.regs .rsp = some base := body.sp
  refine finish_runs body dstOk ⟨by simp [keepsRsp, resNotRsp], ⟨{ state.setReg
    (resultReg (ctx.spot dst)) (BitVec.ofNat 64 (base.toNat + total)) with rip := state.rip }, ?_,
    patDone_of (writes_rip (writes_setReg state _ _) _)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr))
      (dstOk_ne_rsp dstOk _ · rfl), by simp [MachState.setReg]⟩, resOk⟩
  simp only [run_cons, run_nil, execPlain, MachState.addr, sp, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, address]

/-- **A load puts the word it reads in the destination.** -/
theorem load_runs (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (state : MachState) (dst : Loc Reg)
    (width : Width) (addr : Lin.Operand (Loc Reg)) (offset : Nat) (code : List Instr)
    (a value : BitVec 64) (selected : selectLoad ctx (ctx.spot dst) width (ctx.src addr) offset = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (_addrOk : target.OperandOk ctx.frame addr) (addrHeld : target.srcValue state (ctx.src addr) = some a)
    (load : loadWord 64 state.mem width.bytes (effectiveAddr a offset) = some value) :
    ∃ next, target.Straight code state next ∧ target.spotValue next (ctx.spot dst) = some value ∧
      target.PatDone ctx pc base (ctx.spot dst) state next := by
  simp only [selectLoad, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›; subst selected
  have dstOk := dstOk_spot ok
  obtain ⟨resNotRsp, resOk⟩ := resultReg_ok dstOk
  -- the address into a register, then the load into the result register
  obtain ⟨loaded, runAddr, held, writesAddr⟩ := run_toReg .r11 (ctx.src addr) addrHeld
  have machLoad : loaded.load width.bytes ⟨(toReg .r11 (ctx.src addr)).reg, offset⟩ = some value := by
    have defined : ∀ a, loaded.undef a = false := writesAddr.defined body.defined
    simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod] at load
    simp [MachState.load, MachState.loadAt, MachState.addr, held, writes_mem writesAddr, load,
      MachState.anyUndef, defined]
  refine finish_runs body dstOk ⟨?_, ⟨{ loaded.setReg (resultReg (ctx.spot dst)) value with
    rip := loaded.rip }, ?_, patDone_of (writes_trans writesAddr
    (writes_rip (writes_setReg loaded (resultReg (ctx.spot dst)) value) _)) (fun r hr => ?_)
      (dstOk_ne_rsp dstOk _ · rfl), by simp [MachState.setReg]⟩, resOk⟩
  · have := toReg_keepsRsp (ctx.src addr) (by decide : Reg.r11 ≠ .rsp)
    cases width <;> simp_all [loadInstr, keepsRsp]
  · rw [run_append, runAddr, Option.bind_some]
    cases width <;> simp_all [loadInstr, execPlain, Width.bytes]
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inl (List.mem_singleton.mp hr))
    · rw [List.mem_singleton.mp hr]; exact resOk.elim (.inr ∘ .inl) (.inr ∘ .inr)

/-- **A store writes the memory as Lin's store does**, and changes only scratch registers. -/
theorem store_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState) (width : Width)
    (addr : Lin.Operand (Loc Reg)) (offset : Nat) (src : Lin.Operand (Loc Reg)) (code : List Instr)
    (a value : BitVec 64) (mem : Memory)
    (selected : selectStore ctx width (ctx.src addr) offset (ctx.src src) = .ok code)
    (body : target.InBody base ctx.frame.stackBytes state)
    (addrOk : target.OperandOk ctx.frame addr) (srcOk : target.OperandOk ctx.frame src)
    (addrHeld : target.srcValue state (ctx.src addr) = some a)
    (srcHeld : target.srcValue state (ctx.src src) = some value)
    (store : storeWord state.mem width.bytes (effectiveAddr a offset) value = some mem) :
    ∃ next, target.Straight code state next ∧ next.mem = mem ∧ (∀ a, next.undef a = false) ∧
      ∃ regs : List Reg, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ scratchRegs := by
  simp only [selectStore, bind, Except.bind, pure, Except.pure] at selected
  split at selected <;> simp only [Except.ok.injEq, reduceCtorEq] at selected
  obtain rfl := disp_ok ‹_›; subst selected
  -- the address into `r11` or its register, the word into `r10` or its register
  obtain ⟨m1, run1, held1, writes1⟩ := run_toReg .r11 (ctx.src addr) addrHeld
  obtain ⟨m2, run2, held2, writes2⟩ := run_toReg .r10 (ctx.src src) ((srcValue_kept writes1
    body.defined (fun r e => by simpa using (src_reg_ok srcOk r e).2.2) (by decide)).trans srcHeld)
  have writes := writes_trans writes1 writes2
  obtain ⟨writable, rfl⟩ := SelTarget.storeWord_some.mp store
  refine ⟨{ stored m2 width.bytes (effectiveAddr a offset) value with rip := m2.rip },
    straight_of_run ?_ ?_, by simp [stored, writes_mem writes], fun a' => ?_, [.r11, .r10],
    ⟨writes.regs, writes.defRegs, writes.world, writes.exitStatus⟩, by simp [scratchRegs]⟩
  · have := toReg_keepsRsp (ctx.src addr) (by decide : Reg.r11 ≠ .rsp)
    have := toReg_keepsRsp (ctx.src src) (by decide : Reg.r10 ≠ .rsp)
    cases width <;> simp_all [storeInstr, keepsRsp]
  · have held1' : m2.regs (toReg .r11 (ctx.src addr)).reg = some a :=
      (writes_kept writes2 (by simpa using (toReg_ne addrOk).2)).trans held1
    rw [run_append, run_append, run1, Option.bind_some, run2, Option.bind_some, ← writes_mem writes]
      at *
    cases width <;> simp_all [storeInstr, execPlain, Width.bytes, MachState.store, MachState.addr,
      effectiveAddr, storeAt_some]
  · show (if _ then false else m2.undef a') = false
    split
    · rfl
    · exact writes.defined body.defined a'

/-! ## Conditional jumps -/

/-- The condition code of a Lin comparison, read from the flags `cmp lhs, rhs` sets, holds
exactly when Lin's comparison does. -/
theorem cmp_flags (cmp : Lin.Cmp) (lhs rhs : BitVec 64) :
    (condOfCmp cmp).eval (AluOp.eval .cmp lhs rhs).flags = some (cmp.eval lhs rhs) := by
  have zero : (lhs - rhs == 0#64) = decide (lhs.toNat = rhs.toNat) := by
    have key : lhs - rhs = 0#64 ↔ lhs.toNat = rhs.toNat := by
      rw [BitVec.toNat_eq, BitVec.toNat_sub]; simp; omega
    by_cases h : lhs.toNat = rhs.toNat <;> simp_all
  cases cmp <;> simp [condOfCmp, Cond.eval, AluOp.eval, resultFlags, Lin.Cmp.eval, zero,
    BitVec.toNat_inj] <;> (apply Bool.eq_iff_iff.mpr; simp [BitVec.toNat_eq]; try omega)

/-- **A conditional jump on a register or frame word ends in a branch taken when it is
nonzero.** -/
theorem jnz_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState) (loc : Loc Reg) (l : Nat)
    (value : BitVec 64) (_body : target.InBody base ctx.frame.stackBytes state)
    (_ok : target.LocOk ctx.frame loc) (held : target.spotValue state (ctx.spot loc) = some value) :
    ∃ (pre : List Instr) (branch : Instr) (holds : MachState → Option Bool) (next : MachState),
      kit.jnz (.loc (ctx.spot loc)) l = pre ++ [branch] ∧ ctlOf branch = .branch holds l ∧
      target.Straight pre state next ∧ holds next = some (value != 0) ∧
      ∃ regs : List Reg, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ scratchRegs := by
  obtain ⟨m, ran, regHeld, writes⟩ := run_toReg .r11 (.loc (ctx.spot loc)) held
  refine ⟨(toReg .r11 (.loc (ctx.spot loc))).code ++
      [.testRR (toReg .r11 (.loc (ctx.spot loc))).reg (toReg .r11 (.loc (ctx.spot loc))).reg],
    .jcc .ne l, _, { m with flags := resultFlags (value &&& value) false false, rip := m.rip },
    by simp [kit], rfl, straight_of_run ?_ ?_, ?_, [.r11], writes_ripFlags writes _ _,
    by simp [scratchRegs]⟩
  · have := toReg_keepsRsp (.loc (ctx.spot loc)) (by decide : Reg.r11 ≠ .rsp)
    simp_all [keepsRsp]
  · rw [run_append, ran, Option.bind_some]
    simp [execPlain, regHeld]
  · simp [Cond.eval, resultFlags, bne]

/-- **A comparison and jump ends in a branch taken when the comparison holds.** -/
theorem jcmp_runs (ctx : SelCtx) (base : BitVec 64) (state : MachState) (cmp : Lin.Cmp)
    (lhs rhs : Lin.Operand (Loc Reg)) (l : Nat) (x y : BitVec 64)
    (body : target.InBody base ctx.frame.stackBytes state)
    (lhsOk : target.OperandOk ctx.frame lhs) (rhsOk : target.OperandOk ctx.frame rhs)
    (lhsHeld : target.srcValue state (ctx.src lhs) = some x)
    (rhsHeld : target.srcValue state (ctx.src rhs) = some y) :
    ∃ (pre : List Instr) (branch : Instr) (holds : MachState → Option Bool) (next : MachState),
      kit.jcmp cmp (ctx.src lhs) (ctx.src rhs) l = pre ++ [branch] ∧
      ctlOf branch = .branch holds l ∧ target.Straight pre state next ∧
      holds next = some (cmp.eval x y) ∧
      ∃ regs : List Reg, target.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ scratchRegs := by
  obtain ⟨mid, ran, lhsReg, rhsOp, writes⟩ := run_operands body.defined lhsHeld rhsHeld
    (fun r e => e.elim (fun e => (src_reg_ok lhsOk r e).2) (fun e => (src_reg_ok rhsOk r e).2))
  let lhsIn := toReg .r11 (ctx.src lhs)
  let rhsIn := toAluSrc .r10 (ctx.src rhs)
  refine ⟨lhsIn.code ++ rhsIn.code ++ [aluInstr .cmp lhsIn.reg rhsIn.operand], .jcc (condOfCmp cmp) l,
    _, { mid with flags := (AluOp.eval .cmp x y).flags, rip := mid.rip },
    by simp [kit, lhsIn, rhsIn], rfl, straight_of_run ?_ ?_, cmp_flags cmp x y, [.r11, .r10],
    writes_ripFlags writes _ _, by simp [scratchRegs]⟩
  · have lhsNotRsp : lhsIn.reg ≠ .rsp := (toReg_ne lhsOk).1
    have : rhsIn.code.all keepsRsp = true ∧ lhsIn.code.all keepsRsp = true :=
      ⟨toAluSrc_keepsRsp _ (by decide), toReg_keepsRsp _ (by decide)⟩
    cases h : rhsIn.operand <;> simp_all [aluInstr, keepsRsp]
  · rw [run_append, ran, Option.bind_some]
    simp only [run_cons, lhsIn, rhsIn, exec_aluInstr .cmp _ _ mid.rip lhsReg rhsOp,
      Option.bind_some, run_nil]
    rfl

end Millipede.X64.Sel
