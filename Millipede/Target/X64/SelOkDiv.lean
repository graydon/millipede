module

public import Millipede.Target.X64.SelOkBin

/-!
# x86-64's division

`bin_div` proves that the pattern of an unsigned division or remainder puts Lin's value in its
destination. The pattern loads the divisor into `r11`, keeps each of `rax` and `rdx` that is live
after it in its save slot, `run_saves`, loads the dividend into `rax`, tests the divisor and jumps
over the division when it is zero, which leaves Lin's value, zero, in `r11`. After the label it
loads the kept registers back, `run_restores`, and moves `r11` to the destination.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes PieceAt)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- The save slots of `rax` and `rdx` are the first and third, inside the frame when it has
them. -/
theorem saveOffset_ok (ctx : SelCtx) (slots : ctx.frame.saveSlots = saveOrder.length) :
    saveOffset ctx .rax = 8 * ctx.frame.outArgWords ∧
      saveOffset ctx .rdx = 8 * ctx.frame.outArgWords + 16 ∧
      8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.stackBytes := by
  have := ctx.frame.data_below_saved
  refine ⟨by simp [saveOffset, Frame.saveOffset, saveOrder], by
    simp only [saveOffset, Frame.saveOffset, show List.idxOf Reg.rdx saveOrder = 2 by decide], ?_⟩
  simp only [Frame.stackBytes, Frame.rbpOffset, Frame.dataOffset, roundUp16, slots, saveOrder,
    List.length_cons, List.length_nil] at *
  omega

/-- What `run_saves` starts from: registers among `rax` and `rdx`, each holding a value, in the
body of a frame with save slots. This is proof-only evidence. -/
structure SavesReady (ctx : SelCtx) (base : BitVec 64) (kept : List Reg) (state : MachState) :
    Prop where
  /-- the state is in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- the frame has its save slots -/
  slots : ctx.frame.saveSlots = saveOrder.length
  /-- every register is `rax` or `rdx` and holds a value -/
  regs : ∀ r ∈ kept, (r = .rax ∨ r = .rdx) ∧ (state.regs r).isSome
  /-- no register is listed twice -/
  nodup : kept.Nodup

/-- **Storing registers to their save slots** leaves each register's word in its slot and writes
nothing but the slots. -/
theorem run_saves (ctx : SelCtx) (base : BitVec 64) :
    ∀ (kept : List Reg) (state : MachState), SavesReady ctx base kept state →
      ∃ next, run (kept.map fun r => .store64 (slotMem (saveOffset ctx r)) r) state = some next ∧
        target.Writes ([] : List Reg) (kept.map fun r => base.toNat + saveOffset ctx r) state next ∧
        ∀ r ∈ kept, target.spotValue next (.slot (saveOffset ctx r)) = state.regs r
  | [], state, _ => ⟨state, rfl, (Writes.refl _).mono (by simp) (by simp), by simp⟩
  | r :: rest, state, ready => by
    obtain ⟨rax, rdx, fits⟩ := saveOffset_ok ctx ready.slots
    have noWrap := ready.body.noWrap
    have offset : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by
      rcases (ready.regs r (by simp)).1 with rfl | rfl <;> omega
    obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (ready.regs r (by simp)).2
    obtain ⟨m1, ran1, value1, writes1⟩ := run_store (offset := saveOffset ctx r)
      (addr_rsp ready.body.sp (by omega))
      (SelTarget.writable_sub ready.body.writable (by omega) (by omega)) held
    have sp1 : m1.regs .rsp = some base := (writes_kept writes1 List.not_mem_nil).trans ready.body.sp
    obtain ⟨next, ran, writes, values⟩ := run_saves ctx base rest m1
      ⟨SelTarget.InBody.of_writes ready.body writes1 (writes_kept writes1 List.not_mem_nil),
        ready.slots, fun r' h => ⟨(ready.regs r' (by simp [h])).1, by
          rw [writes_kept writes1 (by simp)]; exact (ready.regs r' (by simp [h])).2⟩,
        (List.nodup_cons.mp ready.nodup).2⟩
    refine ⟨next, by rw [List.map_cons, ← List.singleton_append, run_append, ran1, Option.bind_some,
      ran], writes_mono (writes_trans writes1 writes) (by simp) (by simp), fun r' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · -- the later stores miss this slot
      rw [Writes.slot_apart writes ((writes_kept writes List.not_mem_nil).trans sp1) sp1
        (writes1.defined ready.body.defined) (fun w hw => ?_), value1, held]
      obtain ⟨r'', h'', rfl⟩ := List.mem_map.mp hw
      have ne : r'' ≠ r' := fun e => (List.nodup_cons.mp ready.nodup).1 (e ▸ h'')
      rw [SelTarget.wordAt_addr base (by omega)]
      rcases (ready.regs r' (by simp)).1 with rfl | rfl <;>
        rcases (ready.regs r'' (by simp [h''])).1 with rfl | rfl <;> first | exact absurd rfl ne | omega
    · rw [values r' h, writes_kept writes1 (by simp)]

/-- Setting a register other than `rsp` keeps every frame word. -/
theorem spotValue_setReg_slot (state : MachState) {r : Reg} (h : r ≠ .rsp) (value rip : BitVec 64)
    (offset : Nat) : target.spotValue { state.setReg r value with rip } (.slot offset) =
      target.spotValue state (.slot offset) := by
  simp only [spotValue_slot]
  simp [MachState.load, MachState.addr, slotMem, MachState.setReg, Ne.symm h, MachState.loadAt,
    MachState.anyUndef]

/-- **Loading registers back from their save slots** gives each its slot's word and writes
nothing but those registers. -/
theorem run_restores (ctx : SelCtx) (value : Reg → BitVec 64) :
    ∀ (kept : List Reg) (state : MachState), (∀ r ∈ kept, r ≠ .rsp) → kept.Nodup →
      (∀ r ∈ kept, target.spotValue state (.slot (saveOffset ctx r)) = some (value r)) →
      ∃ next, run (kept.map fun r => .load64 r (slotMem (saveOffset ctx r))) state = some next ∧
        target.Writes kept [] state next ∧ ∀ r ∈ kept, next.regs r = some (value r)
  | [], state, _, _, _ => ⟨state, rfl, Writes.refl _, by simp⟩
  | r :: rest, state, notRsp, nodup, loads => by
    have rsp : r ≠ .rsp := notRsp r (by simp)
    obtain ⟨next, ran, writes, held⟩ := run_restores ctx value rest
      { state.setReg r (value r) with rip := state.rip } (fun r' h => notRsp r' (by simp [h]))
      (List.nodup_cons.mp nodup).2 (fun r' h => by
        rw [spotValue_setReg_slot state rsp]; exact loads r' (by simp [h]))
    have load : state.load 8 (slotMem (saveOffset ctx r)) = some (value r) := by
      rw [← spotValue_slot]; exact loads r (by simp)
    refine ⟨next, by simp [execPlain, load, ran],
      writes_mono (writes_trans (writes_rip (writes_setReg state r (value r)) _) writes)
        (by simp) (by simp), fun r' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [writes_kept writes (List.nodup_cons.mp nodup).1]; simp [MachState.setReg]
    · exact held r' h

/-- The word `r11` holds after a division by `y`, or after the jump over it when `y` is zero. -/
theorem div_value (remainder : Bool) (x y : BitVec 64) :
    (if y = 0 then y else if remainder then x % y else x / y) =
      (if remainder then BinOp.urem else BinOp.udiv).eval x y := by
  cases remainder <;> simp only [BinOp.eval, Bool.false_eq_true, ite_false, ite_true] <;>
    split <;> simp_all

/-- A state whose `rsp` is `base` has it in `[base, base]`. -/
theorem spIn_base {base : BitVec 64} {state : MachState} (sp : state.regs .rsp = some base) :
    target.SpIn base.toNat base.toNat state :=
  ⟨base, sp, Nat.le_refl _, Nat.le_refl _⟩

/-- An instruction that `keepsRsp` accepts is not a label. -/
theorem keepsRsp_not_label {instr : Instr} (h : keepsRsp instr = true) (l : Nat) :
    ctlOf instr ≠ .label l := by
  rw [ctl_of_keepsRsp h]; exact nofun

/-- A label steps to the next index. -/
theorem stepCode_label {code : List Instr} {pc l : Nat} (h : code[pc]? = some (.label l))
    (state : MachState) : target.stepCode code pc state = some ⟨pc + 1, state⟩ := by
  have h' : @getElem? (List target.Instr) Nat target.Instr _ _ code pc = some (Instr.label l) := h
  unfold SelTarget.stepCode; rw [h']; rfl

/-- A conditional jump steps to its label's index when its condition holds, and on otherwise. -/
theorem stepCode_jcc {code : List Instr} {pc l : Nat} {cond : Cond}
    (h : code[pc]? = some (.jcc cond l)) (state : MachState) :
    target.stepCode code pc state = (cond.eval state.flags).bind fun taken =>
      if taken then (target.labelIndex code l).map fun k => ⟨k, state⟩ else some ⟨pc + 1, state⟩ := by
  have h' : @getElem? (List target.Instr) Nat target.Instr _ _ code pc = some (Instr.jcc cond l) := h
  unfold SelTarget.stepCode; rw [h']; rfl

/-- The index of a label in a list of instructions is where it first is. -/
theorem labelIndex_eq (code : List Instr) (l : Nat) :
    target.labelIndex code l =
      code.findIdx? fun i => match ctlOf i with | .label l' => l' == l | _ => false := by
  unfold SelTarget.labelIndex; congr 1; funext i; cases i <;> rfl

/-- **The division pattern** puts Lin's quotient or remainder in the destination, giving `rax`
and `rdx` back when they are live after it. -/
theorem bin_div {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64} (remainder : Bool)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state ∧ ctx.frame.saveSlots = saveOrder.length) :
    BinDone ctx pc base (ctx.spot dst)
      (selectDiv ctx pc remainder (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      ((if remainder then BinOp.urem else BinOp.udiv).eval x y) state := by
  obtain ⟨raxOff, rdxOff, fits⟩ := saveOffset_ok ctx kept.2
  have noWrap := body.noWrap
  obtain ⟨keptL, hkeptL⟩ : ∃ l, l = [Reg.rax, .rdx].filter (ctx.keeps pc (ctx.spot dst)) := ⟨_, rfl⟩
  have keptIn : ∀ r ∈ keptL, (r = .rax ∨ r = .rdx) ∧ ctx.keeps pc (ctx.spot dst) r = true :=
    fun r h => by subst hkeptL; simpa using List.mem_filter.mp h
  have nodup : keptL.Nodup := by rw [hkeptL]; exact List.filter_sublist.nodup (by decide)
  have notR11 : ∀ r ∈ keptL, r ≠ .r11 ∧ r ≠ .rsp := fun r h => by
    rcases (keptIn r h).1 with rfl | rfl <;> decide
  let words := keptL.map fun r => base.toNat + saveOffset ctx r
  let saves : List Instr := keptL.map fun r => .store64 (slotMem (saveOffset ctx r)) r
  let restores : List Instr := keptL.map fun r => .load64 r (slotMem (saveOffset ctx r))
  let res : Reg := if remainder then .rdx else .rax
  let label := ctx.freshBase + pc
  let pre := moveTo (.reg .r11) (ctx.src rhs) ++ saves ++ moveTo (.reg .rax) (ctx.src lhs)
  let tail := restores ++ moveTo (ctx.spot dst) (.loc (.reg .r11))
  have shape : selectDiv ctx pc remainder (ctx.spot dst) (ctx.src lhs) (ctx.src rhs) =
      (pre ++ [.testRR .r11 .r11]) ++ ([.jcc .e label] ++ ([.div .r11, .movRR .r11 res] ++
        ([.label label] ++ tail))) := by
    simp [selectDiv, finish, pre, tail, saves, restores, res, label, hkeptL]
  rw [shape]
  -- the divisor into `r11`, the kept registers to their slots, the dividend into `rax`
  obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg .r11 (ctx.src rhs) operands.rhsHeld
  obtain ⟨m2, run2, writes2, saved2⟩ := run_saves ctx base keptL m1
    ⟨SelTarget.InBody.of_writes body writes1 (writes_kept writes1 (r := .rsp) (by decide)), kept.2,
      fun r h => ⟨(keptIn r h).1, by
        rw [writes_kept writes1 (by simpa using (notR11 r h).1)]; exact kept.1 r (keptIn r h).2⟩,
      nodup⟩
  have sp2 : m2.regs .rsp = some base :=
    (writes_kept (writes_trans writes1 writes2) (by simp)).trans body.sp
  have lhs2 : target.srcValue m2 (ctx.src lhs) = some x := by
    rcases hl : lhs with (r | n) | imm
    · have okL := operands.lhsOk; rw [hl] at okL
      have := allocatable_ne (okL : r ∈ regConv.allocatable)
      rw [← operands.lhsHeld, hl]
      exact (writes_kept (writes_trans writes1 writes2) (by simpa using this.2.2)).trans rfl
    · have okL := operands.lhsOk; rw [hl] at okL
      have spill : ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes :=
        dstOk_spot (dst := .stack n) okL
      have below : 8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.spillOffset n := by
        have h7 : saveOrder.length = 7 := rfl
        have := kept.2
        simp only [Frame.spillOffset]; omega
      rw [← operands.lhsHeld, hl]
      refine Writes.slot_apart (writes_trans writes1 writes2) sp2 body.sp body.defined fun w hw => ?_
      simp only [List.nil_append, List.mem_map] at hw
      obtain ⟨r, hr, rfl⟩ := hw
      rw [SelTarget.wordAt_addr base (by omega)]
      rcases (keptIn r hr).1 with rfl | rfl <;> omega
    · rw [← operands.lhsHeld, hl]; rfl
  obtain ⟨m3, run3, held3, writes3⟩ := run_moveTo_reg .rax (ctx.src lhs) lhs2
  have r11y : m3.regs .r11 = some y :=
    (writes_kept writes3 (by decide)).trans ((writes_kept writes2 List.not_mem_nil).trans held1)
  let m4 : MachState := { m3 with flags := resultFlags (y &&& y) false false, rip := m3.rip }
  have writes4 : target.Writes ([.r11, .rax] : List Reg) words state m4 :=
    writes_mono (writes_ripFlags (writes_trans (writes_trans writes1 writes2) writes3) _ _)
      (by simp) (by simp [words])
  have sp4 : m4.regs .rsp = some base := (writes_kept writes4 (r := .rsp) (by simp)).trans body.sp
  have saved4 : ∀ r ∈ keptL, target.spotValue m4 (.slot (saveOffset ctx r)) = state.regs r :=
    fun r h => by
      rw [show target.spotValue m4 (.slot (saveOffset ctx r)) = target.spotValue m2
          (.slot (saveOffset ctx r)) from Writes.slot_apart (writes_ripFlags writes3 _ _)
            ((writes_kept writes3 (r := .rsp) (by decide)).trans sp2) sp2 (writes2.defined
              (writes1.defined body.defined)) (by simp), saved2 r h,
        writes_kept writes1 (by simpa using (notR11 r h).1)]
  -- the rest of the pattern, from the label on, in either branch
  have rest : ∀ (t : MachState) (regs : List Reg), target.Writes regs words state t →
      (∀ r ∈ regs, r = .r11 ∨ r = .rax ∨ r = .rdx) →
      t.regs .r11 = some ((if remainder then BinOp.urem else BinOp.udiv).eval x y) →
      (∀ r ∈ keptL, target.spotValue t (.slot (saveOffset ctx r)) = state.regs r) →
      ∃ next, target.Straight tail t next ∧ next.regs .rsp = some base ∧
        target.spotValue next (ctx.spot dst) =
          some ((if remainder then BinOp.urem else BinOp.udiv).eval x y) ∧
        target.PatDone ctx pc base (ctx.spot dst) state next := by
    intro t regs writesT inRegs resultT savedT
    have noRsp : Reg.rsp ∉ regs := fun h => by rcases inRegs _ h with e | e | e <;> cases e
    obtain ⟨t2, run4, writes5, restored⟩ := run_restores ctx (fun r => (state.regs r).getD 0)
      keptL t (fun r h => (notR11 r h).2) nodup (fun r h => by
        rw [savedT r h]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (kept.1 r (keptIn r h).2)
        rw [show state.regs r = some v from hv]; rfl)
    have restoredOk : ∀ r ∈ keptL, t2.regs r = state.regs r := fun r hk => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (kept.1 r (keptIn r hk).2)
      rw [restored r hk, show state.regs r = some v from hv]; rfl
    have regDone : ∀ r ∈ [Reg.rax, .rdx], (ctx.keeps pc (ctx.spot dst) r = false ∧
        r ∉ calleeSaved) ∨ t2.regs r = state.regs r := fun r h => by
      by_cases keep : ctx.keeps pc (ctx.spot dst) r = true
      · exact .inr (restoredOk r (by rw [hkeptL]; exact List.mem_filter.mpr ⟨h, keep⟩))
      · refine .inl ⟨by simpa using keep, ?_⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl <;> decide
    have done := patDone_mk (ctx := ctx) (pc := pc) (base := base) (dst := ctx.spot dst)
      (writes_trans writesT writes5) (by
        simp only [List.mem_append, not_or]; exact ⟨noRsp, fun h => (notR11 _ h).2 rfl⟩)
      (fun r hr => by
        rcases List.mem_append.mp hr with hr' | hk
        · rcases inRegs r hr' with rfl | rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inr (regDone .rax (by simp))))
          · exact .inr (.inr (.inr (regDone .rdx (by simp))))
        · exact .inr (.inr (.inr (.inr (restoredOk r hk)))))
      (fun w hw => by
        simp only [List.append_nil, words, List.mem_map] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        refine .inr ⟨saveOrder.idxOf r, ?_, rfl⟩
        rw [kept.2]; rcases (keptIn r hr).1 with rfl | rfl <;> decide)
    obtain ⟨next, ran, value, done'⟩ := run_finish body (dstOk_spot ok) done
      ⟨(writes_kept writes5 (fun h => (notR11 _ h).1 rfl)).trans resultT, .inl rfl⟩
    have straight := straight_of_run (code := tail) (by
      simp [tail, restores, keepsRsp, moveTo_keepsRsp _ _ (dstOk_ne_rsp (dstOk_spot ok))]
      exact fun r h => (notR11 r h).2) (by rw [run_append, run4, Option.bind_some]; exact ran)
    exact ⟨next, straight, straight.sp.trans ((writes_kept writesT noRsp).trans body.sp), value, done'⟩
  -- the pieces of the code and where they sit
  let code : List Instr := (pre ++ [.testRR .r11 .r11]) ++ ([.jcc .e label] ++
    ([.div .r11, .movRR .r11 res] ++ ([.label label] ++ tail)))
  have h0 : PieceAt code code 0 := fun i h => by rw [Nat.zero_add]; exact List.getElem?_eq_getElem h
  obtain ⟨atA, rest1⟩ := SelTarget.PieceAt.append (I := Instr) (first := pre ++ [.testRR .r11 .r11])
    (second := [.jcc .e label] ++ ([.div .r11, .movRR .r11 res] ++ ([.label label] ++ tail))) h0
  obtain ⟨atJ, rest2⟩ := SelTarget.PieceAt.append (I := Instr) (first := [.jcc .e label])
    (second := [.div .r11, .movRR .r11 res] ++ ([.label label] ++ tail)) rest1
  obtain ⟨atD, rest3⟩ := SelTarget.PieceAt.append (I := Instr) (first := [.div .r11, .movRR .r11 res])
    (second := [.label label] ++ tail) rest2
  obtain ⟨atL, atT⟩ := SelTarget.PieceAt.append (I := Instr) (first := [.label label])
    (second := tail) rest3
  simp only [Nat.zero_add, List.length_append, List.length_cons, List.length_nil] at atJ atD atL atT
  have keepsPre : pre.all keepsRsp = true := by
    simp [pre, saves, keepsRsp, moveTo_keepsRsp]
  have straightA := straight_of_run (code := pre ++ [Instr.testRR .r11 .r11]) (state := state)
    (final := m4) (by simp [keepsPre, keepsRsp]) (by
      simp only [pre, saves, run_append, run1, run2, run3, Option.bind_some]
      simp [execPlain, r11y, m4])
  have steps1 : target.CodeStepsIn code base.toNat base.toNat 0 state (pre.length + 1) m4 :=
    Eq.subst (motive := fun n => target.CodeStepsIn code base.toNat base.toNat 0 state n m4)
      (show 0 + (pre ++ [Instr.testRR .r11 .r11]).length = pre.length + 1 by simp)
      (straightA.codeSteps (code := code) atA (spIn_base body.sp))
  have getJ := atJ 0 (by simp)
  have getL := atL 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at getJ getL
  have labelAt : target.labelIndex code label = some (pre.length + 1 + 1 + 2) := by
    refine (labelIndex_eq code label).trans ?_
    rw [show code = (pre ++ [.testRR .r11 .r11, .jcc .e label, .div .r11, .movRR .r11 res]) ++
      ([.label label] ++ tail) by simp [code], List.findIdx?_append,
      List.findIdx?_eq_none_iff.mpr fun i hi => ?_]
    · simp [List.findIdx?_cons, ctlOf]
    · rcases List.mem_append.mp hi with hi | hi
      · simp [ctl_of_keepsRsp (List.all_eq_true.mp keepsPre i hi)]
      · simp at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [ctlOf]
  have stepL : ∀ t : MachState, target.stepCode code (pre.length + 1 + 1 + 2) t =
      some ⟨pre.length + 1 + 1 + 2 + 1, t⟩ := fun t => stepCode_label getL t
  have finalAt : pre.length + 1 + 1 + 2 + 1 + tail.length = code.length := by simp [code]; omega
  have x4 : m4.regs .rax = some x := held3
  by_cases zero : y = 0
  · -- the jump over the division leaves the divisor, zero, which is Lin's value
    obtain ⟨next, straightT, sp, value, done⟩ := rest m4 [.r11, .rax] writes4 (by simp)
      (by rw [← div_value]; simp only [zero, ite_true]; rw [← zero]; exact r11y) saved4
    have stepsT := straightT.codeSteps atT (spIn_base sp4)
    refine ⟨next, Eq.subst (motive := fun n => target.CodeStepsIn code base.toNat base.toNat 0 state n
      next) finalAt (steps1.trans (.step _ _ ⟨pre.length + 1 + 1 + 2, m4⟩ _ _ (spIn_base sp4) ?_
      (.step _ _ _ _ _ (spIn_base sp4) (stepL m4) stepsT))), sp, value, done⟩
    rw [stepCode_jcc getJ]
    simp [Cond.eval, m4, resultFlags, zero, labelAt]
  · -- the division computes Lin's quotient or remainder
    let m5 : MachState := { (m4.setReg .rax (x / y)).setReg .rdx (x % y) with
      flags := Flags.undefined, rip := m4.rip }
    let m6 : MachState := { m5.setReg .r11 (if remainder then x % y else x / y) with rip := m5.rip }
    have writes56 : target.Writes ([.rax, .rdx, .r11] : List Reg) [] m4 m6 :=
      writes_mono (writes_trans (writes_ripFlags (writes_trans (writes_setReg m4 .rax _)
        (writes_setReg _ .rdx _)) _ _) (writes_rip (writes_setReg m5 .r11 _) _)) (by simp) (by simp)
    have sp6 : m6.regs .rsp = some base := (writes_kept writes56 (r := .rsp) (by simp)).trans sp4
    have straightD := straight_of_run (code := [Instr.div .r11, .movRR .r11 res]) (state := m4)
      (final := m6)
      (by simp [keepsRsp, res]) (by
        have r11' : m4.regs .r11 = some y := r11y
        have zero' : ¬ (y = 0#64) := zero
        cases remainder <;> simp [execPlain, r11', x4, zero', m5, m6, res, MachState.setReg])
    have stepsD := straightD.codeSteps atD (spIn_base sp4)
    obtain ⟨next, straightT, sp, value, done⟩ := rest m6 _
      (writes_mono (writes_trans writes4 writes56) (fun r h => h) (by simp))
      (by simp) (by
        rw [← div_value]; simp only [zero, ite_false]
        cases remainder <;> simp [m6, MachState.setReg])
      (fun r h => (Writes.slot_apart writes56 sp6 sp4 (writes4.defined body.defined)
        (by simp)).trans (saved4 r h))
    have stepsT := straightT.codeSteps atT (spIn_base sp6)
    refine ⟨next, Eq.subst (motive := fun n => target.CodeStepsIn code base.toNat base.toNat 0 state n
      next) finalAt (steps1.trans (.step _ _ ⟨pre.length + 1 + 1, m4⟩ _ _ (spIn_base sp4) ?_
      (stepsD.trans (.step _ _ _ _ _ (spIn_base sp6) (stepL m6) stepsT)))), sp, value, done⟩
    rw [stepCode_jcc getJ]
    have zero' : ¬ (y = 0#64) := zero
    simp [Cond.eval, m4, resultFlags, zero']

end Millipede.X64.Sel
