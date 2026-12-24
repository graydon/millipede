module

public import Millipede.Target.X64.SelOkBin

/-!
# x86-64's division and the high word of a product

`bin_div` proves the pattern of a division or remainder, unsigned or signed, and `bin_mulhu` that
of the high word of a product. Both keep the live ones of `rax` and `rdx` in their save slots, by
`wide_start` and `wide_restore`, which `run_saves` and `run_restores` feed, and the division jumps
over a divisor of zero. A signed division first multiplies both operands by `signFactor`, -1 when
the divisor is -1 and 1 otherwise, so that `idiv` never divides by -1 and never faults: Lin's
quotient by -1 is the negation, which wraps for the smallest integer as Lin's does.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (Writes PieceAt)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-- The save slots of `rax` and `rdx` are the first and third, inside the frame when it has them. -/
private theorem saveOffset_ok (ctx : SelCtx) (hwb : ctx.frame.wordBytes = 8)
    (slots : ctx.frame.saveSlots = saveOrder.length) :
    saveOffset ctx .rax = 8 * ctx.frame.outArgWords ∧
      saveOffset ctx .rdx = 8 * ctx.frame.outArgWords + 16 ∧
      8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.stackBytes := by
  have := ctx.frame.data_below_saved
  refine
    ⟨by simp [saveOffset, Frame.saveOffset, hwb, saveOrder], by
      simp [saveOffset, Frame.saveOffset, hwb, show List.idxOf Reg.rdx saveOrder = 2 by decide], ?_⟩
  simp only [Frame.stackBytes, Frame.rbpOffset, Frame.dataOffset, roundUp16, hwb, slots, saveOrder,
    List.length_cons, List.length_nil] at *;
  omega

/-- What `run_saves` starts from. This is proof-only evidence. -/
private structure SavesReady (ctx : SelCtx) (base : BitVec 64) (kept : List Reg) (state : MachState) :
    Prop where
  /-- the state is in the body of the frame -/
  body : target.InBody base ctx.frame.stackBytes state
  /-- the frame has its save slots -/
  slots : ctx.frame.saveSlots = saveOrder.length
  /-- every register is `rax` or `rdx` and holds a value -/
  regs : ∀ r ∈ kept, (r = .rax ∨ r = .rdx) ∧ (state.regs r).isSome
  /-- no register is listed twice -/
  nodup : kept.Nodup
  /-- the frame uses 8-byte words -/
  wordBytes : ctx.frame.wordBytes = 8

private theorem writes_raxRdx_r11 (m : MachState) (a d v : BitVec 64) (fl : Flags) :
    target.Writes ([.rax, .rdx, .r11] : List Reg) [] m
      { ((m.setReg .rax a).setReg .rdx d).setReg .r11 v with
        flags := fl, rip := m.rip } :=
  writes_mono
    (writes_trans (writes_trans (writes_setReg m .rax a) (writes_setReg _ .rdx d))
      (writes_ripFlags (writes_setReg _ .r11 v) _ fl))
    (by simp) (by simp)

/-- **Storing registers to their save slots** leaves their words there, writing only the slots. -/
private theorem run_saves (ctx : SelCtx) (base : BitVec 64) :
    ∀ (kept : List Reg) (state : MachState),
      SavesReady ctx base kept state →
        ∃ next,
          run (kept.map fun r => .store64 (slotMem (saveOffset ctx r)) r) state = some next ∧
            target.Writes ([] : List Reg) (kept.map fun r => base.toNat + saveOffset ctx r) state
              next ∧
            ∀ r ∈ kept, target.spotValue next (.slot (saveOffset ctx r)) = state.regs r
  | [], state, _ => ⟨state, rfl, (Writes.refl _).mono (by simp) (by simp), by simp⟩
  | r :: rest, state, ready => by
    obtain ⟨rax, rdx, fits⟩ := saveOffset_ok ctx ready.wordBytes ready.slots
    have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := ready.body.noWrap
    have offset : saveOffset ctx r + 8 ≤ ctx.frame.stackBytes := by
      rcases (ready.regs r (by simp)).1 with rfl | rfl <;> omega
    obtain ⟨value, held⟩ := Option.isSome_iff_exists.mp (ready.regs r (by simp)).2
    obtain ⟨m1, ran1, value1, writes1⟩ :=
      run_store (offset := saveOffset ctx r) (addr_rsp ready.body.sp (by omega))
        (SelTarget.writable_sub ready.body.writable
          (by
            change base.toNat ≤ base.toNat + saveOffset ctx r; omega)
          (by
            change base.toNat + saveOffset ctx r + 8 ≤ base.toNat + ctx.frame.stackBytes; omega))
        held
    have sp1 : m1.regs .rsp = some base :=
      (writes_kept writes1 List.not_mem_nil).trans ready.body.sp
    obtain ⟨next, ran, writes, values⟩ :=
      run_saves ctx base rest m1
        ⟨SelTarget.InBody.of_writes ready.body writes1 (writes_kept writes1 List.not_mem_nil),
          ready.slots, fun r' h =>
          ⟨(ready.regs r' (by simp [h])).1, by
            rw [writes_kept writes1 (by simp)]; exact (ready.regs r' (by simp [h])).2⟩,
          (List.nodup_cons.mp ready.nodup).2, ready.wordBytes⟩
    refine
      ⟨next, by
        rw [List.map_cons, ← List.singleton_append, run_append, ran1, Option.bind_some, ran],
        writes_mono (writes_trans writes1 writes) (by simp) (by simp), fun r' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [Writes.slot_apart writes ((writes_kept writes List.not_mem_nil).trans sp1) sp1
          (writes1.defined ready.body.defined) fun w hw => ?_,
        value1, held]
      obtain ⟨r'', h'', rfl⟩ := List.mem_map.mp hw
      have ne : r'' ≠ r' := fun e => (List.nodup_cons.mp ready.nodup).1 (e ▸ h'')
      erw [SelTarget.wordAt_addr base (by omega)]
      change
        base.toNat + saveOffset ctx r' + 8 ≤ base.toNat + saveOffset ctx r'' ∨
          base.toNat + saveOffset ctx r'' + 8 ≤ base.toNat + saveOffset ctx r'
      rcases (ready.regs r' (by simp)).1 with rfl | rfl <;>
        rcases (ready.regs r'' (by simp [h''])).1 with rfl | rfl <;>
        first
        | exact absurd rfl ne
        | omega
    · rw [values r' h, writes_kept writes1 (by simp)]

/-- **Loading registers back from their save slots** gives each its word, writing only them. -/
private theorem run_restores (ctx : SelCtx) (value : Reg → BitVec 64) :
    ∀ (kept : List Reg) (state : MachState),
      (∀ r ∈ kept, r ≠ .rsp) →
        kept.Nodup →
        (∀ r ∈ kept, target.spotValue state (.slot (saveOffset ctx r)) = some (value r)) →
        ∃ next,
          run (kept.map fun r => .load64 r (slotMem (saveOffset ctx r))) state = some next ∧
            target.Writes kept [] state next ∧ ∀ r ∈ kept, next.regs r = some (value r)
  | [], state, _, _, _ => ⟨state, rfl, Writes.refl _, by simp⟩
  | r :: rest, state, notRsp, nodup, loads => by
    have rsp : r ≠ .rsp := notRsp r (by simp)
    obtain ⟨next, ran, writes, held⟩ :=
      run_restores ctx value rest { state.setReg r (value r) with rip := state.rip }
        (fun r' h => notRsp r' (by simp [h])) (List.nodup_cons.mp nodup).2 fun r' h => by
        simp only [spotValue_slot] at loads ⊢
        simpa [MachState.load, MachState.addr, slotMem, MachState.setReg, Ne.symm rsp,
          MachState.loadAt, MachState.anyUndef] using loads r' (by simp [h])
    have load : state.load 8 (slotMem (saveOffset ctx r)) = some (value r) :=
      (spotValue_slot state _).symm.trans (loads r (by simp))
    refine
      ⟨next, by simp [execPlain, load, ran],
        writes_mono (writes_trans (writes_rip (writes_setReg state r (value r)) _) writes) (by simp)
          (by simp),
        fun r' h => ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · rw [writes_kept writes (List.nodup_cons.mp nodup).1]; simp [MachState.setReg]
    · exact held r' h

/-- How `stepCode` steps at a label and at a conditional jump. -/
private theorem stepCode_label_jcc {code : List Instr} {pc l : Nat} (state : MachState) :
    (code[pc]? = some (.label l) → target.stepCode code pc state = some ⟨pc + 1, state⟩) ∧
      ∀ {cond : Cond},
        code[pc]? = some (.jcc cond l) →
          target.stepCode code pc state =
            (cond.eval state.flags).bind fun taken =>
              if taken then (target.labelIndex code l).map fun k => ⟨k, state⟩
              else some ⟨pc + 1, state⟩ := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    · have h' : @getElem? (List target.Instr) Nat target.Instr _ _ code pc = some _ := h
      unfold SelTarget.stepCode; rw [h']; rfl

/-- A kept register of a pattern on `rax` and `rdx` is one of them, and is live after it. -/
private theorem mem_wideKept {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg}
    (h : r ∈ wideKept ctx pc dst) : (r = .rax ∨ r = .rdx) ∧ ctx.keeps pc dst r = true := by
  simpa [wideKept] using List.mem_filter.mp h

/-- A kept register of a pattern on `rax` and `rdx` is neither `r11` nor `rsp`. -/
private theorem wideKept_ne {ctx : SelCtx} {pc : Nat} {dst : Spot} {r : Reg} (h : r ∈ wideKept ctx pc dst) :
    r ≠ .r11 ∧ r ≠ .rsp := by rcases (mem_wideKept h).1 with rfl | rfl <;> decide

/-- No register is kept twice. -/
private theorem wideKept_nodup (ctx : SelCtx) (pc : Nat) (dst : Spot) : (wideKept ctx pc dst).Nodup :=
  List.filter_sublist.nodup (by decide)

/-- The words of the save slots of the kept registers of a pattern on `rax` and `rdx`. -/
private def wideWords (ctx : SelCtx) (base : BitVec 64) (pc : Nat) (dst : Spot) : List Nat :=
  (wideKept ctx pc dst).map fun r => base.toNat + saveOffset ctx r

/-- What the start of a pattern on `rax` and `rdx` leaves: the right operand's word in `r11`, the
left's in `rax`, and each kept register's word in its save slot, with only those and `rdx`
written. This is proof-only evidence. -/
private structure WideStarted (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Spot) (x y : BitVec 64)
    (state m : MachState) : Prop where
  /-- only `r11`, `rax`, `rdx` and the save slots of the kept registers are written -/
  writes : target.Writes ([.r11, .rax, .rdx] : List Reg) (wideWords ctx base pc dst) state m
  /-- the right operand's word is in `r11` -/
  r11 : m.regs .r11 = some y
  /-- the left operand's word is in `rax` -/
  rax : m.regs .rax = some x
  /-- each kept register's word is in its save slot -/
  saved : ∀ r ∈ wideKept ctx pc dst, target.spotValue m (.slot (saveOffset ctx r)) = state.regs r

/-- **The start of a pattern on `rax` and `rdx` runs**, as `WideStarted` says. -/
private theorem wide_start {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64} (hwb : ctx.frame.wordBytes = 8)
    (body : target.InBody base ctx.frame.stackBytes state)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state ∧ ctx.frame.saveSlots = saveOrder.length) :
    ∃ m,
      run (wideStart ctx pc (ctx.spot dst) (ctx.src lhs) (ctx.src rhs)) state = some m ∧
        WideStarted ctx pc base (ctx.spot dst) x y state m := by
  obtain ⟨rax, rdx, _⟩ := saveOffset_ok ctx hwb kept.2
  have hnoWrap : base.toNat + ctx.frame.stackBytes < 2 ^ 64 := body.noWrap
  obtain ⟨m1, run1, held1, writes1⟩ := run_moveTo_reg .r11 (ctx.src rhs) operands.rhsHeld
  obtain ⟨m2, run2, writes2, saved2⟩ :=
    run_saves ctx base (wideKept ctx pc (ctx.spot dst)) m1
      ⟨SelTarget.InBody.of_writes body writes1 (writes_kept writes1 (r := .rsp) (by decide)),
        kept.2, fun r h =>
        ⟨(mem_wideKept h).1, by
          rw [writes_kept writes1 (by simpa using (wideKept_ne h).1)];
          exact kept.1 r (mem_wideKept h).2⟩,
        wideKept_nodup ctx pc _, hwb⟩
  have writes12 := writes_trans writes1 writes2
  have sp2 : m2.regs .rsp = some base := (writes_kept writes12 (by simp)).trans body.sp
  have lhs2 : target.srcValue m2 (ctx.src lhs) = some x := by
    rw [← operands.lhsHeld]
    rcases hl : lhs with (r | n) | imm
    · exact
        writes_kept writes12
          (by
            simpa using
              (src_reg_ok operands.lhsOk r
                  (by
                    rw [hl]; rfl)).2.2)
    · have : ctx.frame.spillOffset n + 8 ≤ ctx.frame.stackBytes :=
        dstOk_spot (dst := .stack n)
          (by
            have := operands.lhsOk; rw [hl] at this; exact this)
      have : 8 * ctx.frame.outArgWords + 24 ≤ ctx.frame.spillOffset n := by
        have := kept.2; simp only [Frame.spillOffset, hwb, show saveOrder.length = 7 from rfl] at *;
        omega
      refine Writes.slot_apart writes12 sp2 body.sp body.defined fun w hw => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa using hw)
      erw [SelTarget.wordAt_addr base (by omega)]
      change
        base.toNat + ctx.frame.spillOffset n + 8 ≤ base.toNat + saveOffset ctx r ∨
          base.toNat + saveOffset ctx r + 8 ≤ base.toNat + ctx.frame.spillOffset n
      rcases (mem_wideKept hr).1 with rfl | rfl <;> omega
    · rfl
  obtain ⟨m3, run3, held3, writes3⟩ := run_moveTo_reg .rax (ctx.src lhs) lhs2
  refine
    ⟨m3, by simp only [wideStart, run_append, run1, run2, run3, Option.bind_some],
      writes_mono (writes_trans writes12 writes3) (by simp) (by simp [wideWords]),
      (writes_kept writes3 (by decide)).trans ((writes_kept writes2 List.not_mem_nil).trans held1),
      held3, fun r h => ?_⟩
  rw [Writes.slot_apart writes3 ((writes_kept writes3 (r := .rsp) (by decide)).trans sp2) sp2
      (writes2.defined (writes1.defined body.defined)) (by simp),
    saved2 r h, writes_kept writes1 (by simpa using (wideKept_ne h).1)]

/-- **The end of a pattern on `rax` and `rdx` runs**: from a state that wrote only `r11`, `rax`,
`rdx` and the save slots, with the result in `r11` and each kept register's word in its slot,
loading the kept registers back writes as a pattern may and keeps the result. -/
private theorem wide_restore {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state t : MachState} {dst : Spot}
    {regs : List Reg} {value : BitVec 64}
    (kept : target.KeptHeld ctx pc dst state ∧ ctx.frame.saveSlots = saveOrder.length)
    (writesT : target.Writes regs (wideWords ctx base pc dst) state t)
    (inRegs : ∀ r ∈ regs, r = .r11 ∨ r = .rax ∨ r = .rdx) (resultT : t.regs .r11 = some value)
    (savedT :
      ∀ r ∈ wideKept ctx pc dst, target.spotValue t (.slot (saveOffset ctx r)) = state.regs r) :
    ∃ next,
      run (wideRestore ctx pc dst) t = some next ∧
        target.PatDone ctx pc base dst state next ∧ next.regs .r11 = some value := by
  have noRsp : Reg.rsp ∉ regs := fun h => by rcases inRegs _ h with e | e | e <;> cases e
  have held : ∀ r ∈ wideKept ctx pc dst, state.regs r = some ((state.regs r).getD 0) := fun r h =>
    by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (kept.1 r (mem_wideKept h).2)
    rw [show state.regs r = some v from hv]; rfl
  obtain ⟨next, ran, writes, restored⟩ :=
    run_restores ctx (fun r => (state.regs r).getD 0) _ t (fun r h => (wideKept_ne h).2)
      (wideKept_nodup ctx pc dst) fun r h => (savedT r h).trans (held r h)
  have restoredOk : ∀ r ∈ wideKept ctx pc dst, next.regs r = state.regs r := fun r hk =>
    (restored r hk).trans (held r hk).symm
  refine
    ⟨next, ran,
      patDone_mk (writes_trans writesT writes)
        (by
          simp only [List.mem_append, not_or]; exact ⟨noRsp, fun h => (wideKept_ne h).2 rfl⟩)
        (fun r hr =>
          (List.mem_append.mp hr).elim
            (fun hr =>
              (inRegs r hr).elim (.inr ∘ .inl) fun h =>
                .inr
                  (.inr
                    (.inr
                      (by
                        by_cases keep : ctx.keeps pc dst r = true
                        · exact .inr (restoredOk r (List.mem_filter.mpr ⟨by simpa using h, keep⟩))
                        · exact
                            .inl ⟨by simpa using keep, by rcases h with rfl | rfl <;> decide⟩))))
            fun hk => .inr (.inr (.inr (.inr (restoredOk r hk)))))
        (fun w hw => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa [wideWords] using hw)
          refine .inr ⟨saveOrder.idxOf r, ?_, rfl⟩
          rw [kept.2]; rcases (mem_wideKept hr).1 with rfl | rfl <;> decide),
      (writes_kept writes (fun h => (wideKept_ne h).1 rfl)).trans resultT⟩

private theorem wide_saved_kept {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {dst : Spot}
    {state m1 m2 : MachState} {regs : List Reg} (noRsp : Reg.rsp ∉ regs)
    (writes : target.Writes regs [] m1 m2) (sp1 : m1.regs .rsp = some base)
    (def1 : ∀ a, m1.undef a = false)
    (saved :
      ∀ r ∈ wideKept ctx pc dst, target.spotValue m1 (.slot (saveOffset ctx r)) = state.regs r) :
    ∀ r ∈ wideKept ctx pc dst, target.spotValue m2 (.slot (saveOffset ctx r)) = state.regs r :=
  fun r h =>
  (Writes.slot_apart writes ((writes_kept writes noRsp).trans sp1) sp1 def1 (by simp)).trans
    (saved r h)

/-- A division instruction `divI` that leaves the quotient `q` and remainder `r` of the words `x`
and `y` in `rax` and `rdx` when `y` is not zero, writing nothing else. This is proof-only
evidence. -/
private structure Divides (divI : Instr) (x y q r : BitVec 64) : Prop where
  /-- the instruction leaves `rsp` alone -/
  keeps : keepsRsp divI = true
  /-- the instruction divides -/
  runs :
    ∀ m : MachState,
      m.regs .rax = some x →
        m.regs .r11 = some y →
        y ≠ 0 →
        execPlain m m.rip divI =
          some
            { (m.setReg .rax q).setReg .rdx r with
              flags := Flags.undefined, rip := m.rip }

/-- **A division pattern** puts its value in the destination, giving back `rax` and `rdx`: the code
`pre` puts the dividend `x` in `rax` and the divisor `y` in `r11`, a divisor of zero jumps over the
division `divI` with `r11` as the result, and otherwise `divI` divides. -/
private theorem div_runs {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state m3 : MachState} {dst : Loc Reg}
    {x y q r : BitVec 64} {pre : List Instr} {divI : Instr} (remainder : Bool)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state ∧ ctx.frame.saveSlots = saveOrder.length)
    (preRsp : pre.all keepsRsp = true) (run3 : run pre state = some m3)
    (start : WideStarted ctx pc base (ctx.spot dst) x y state m3) (divides : Divides divI x y q r) :
    BinDone ctx pc base (ctx.spot dst)
      (pre ++
        [.testRR .r11 .r11, .jcc .e (ctx.freshBase + pc), divI,
          .movRR .r11 (if remainder then .rdx else .rax), .label (ctx.freshBase + pc)] ++
        wideRestore ctx pc (ctx.spot dst) ++
        finish (ctx.spot dst))
      (if y = 0 then 0 else if remainder then r else q) state := by
  let value := if y = 0 then 0 else if remainder then r else q
  let res : Reg := if remainder then .rdx else .rax
  let label := ctx.freshBase + pc
  let tail := wideRestore ctx pc (ctx.spot dst) ++ moveTo (ctx.spot dst) (.loc (.reg .r11))
  let code :=
    (pre ++ [.testRR .r11 .r11]) ++
      ([.jcc .e label] ++ ([divI, .movRR .r11 res] ++ ([.label label] ++ tail)))
  rw [show
      pre ++
          [.testRR .r11 .r11, .jcc .e (ctx.freshBase + pc), divI,
            .movRR .r11 (if remainder then .rdx else .rax), .label (ctx.freshBase + pc)] ++
          wideRestore ctx pc (ctx.spot dst) ++
          finish (ctx.spot dst) =
        code
      by simp [finish, code, tail, res, label]]
  obtain ⟨atA, rest1⟩ := PieceAt.append (I := Instr) (pieceAt_self code)
  obtain ⟨atJ, rest2⟩ := PieceAt.append (I := Instr) rest1
  obtain ⟨atD, rest3⟩ := PieceAt.append (I := Instr) rest2
  obtain ⟨atL, atT⟩ := PieceAt.append (I := Instr) rest3
  simp only [Nat.zero_add, List.length_append, List.length_cons, List.length_nil,
    Nat.reduceAdd] at atJ atD atL atT
  have getJ := atJ 0 (by simp); have getL := atL 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at getJ getL
  let m4 : MachState :=
    { m3 with
      flags := resultFlags (y &&& y) false false, rip := m3.rip }
  have writes4 :
    target.Writes ([.r11, .rax, .rdx] : List Reg) (wideWords ctx base pc (ctx.spot dst)) state m4 :=
    writes_ripFlags start.writes _ _
  have sp4 : m4.regs .rsp = some base := (writes_kept writes4 (r := .rsp) (by simp)).trans body.sp
  have len : pre.length + 1 + 1 + 2 + 1 + tail.length = code.length := by
    simp [code]; omega
  have preSteps : (pre ++ [Instr.testRR .r11 .r11]).length = pre.length + 1 := by simp
  have steps1 :
    target.CodeStepsIn code base.toNat base.toNat (pre ++ [Instr.testRR .r11 .r11]).length 0 state
      (pre.length + 1) m4 := by
    have :=
      (straight_of_run (code := pre ++ [.testRR .r11 .r11]) (final := m4)
            (by simp [preRsp, keepsRsp])
            (by simp [run_append, run3, execPlain, start.r11, m4])).codeSteps
        atA (spIn_base body.sp)
    exact (show 0 + (pre ++ [Instr.testRR .r11 .r11]).length = pre.length + 1 by simp) ▸ this
  have rest :
    ∀ (t : MachState) (regs : List Reg),
      target.Writes regs (wideWords ctx base pc (ctx.spot dst)) state t →
        (∀ r ∈ regs, r = .r11 ∨ r = .rax ∨ r = .rdx) →
        t.regs .r11 = some value →
        (∀ r ∈ wideKept ctx pc (ctx.spot dst),
          target.spotValue t (.slot (saveOffset ctx r)) = state.regs r) →
        ∃ steps next,
          steps ≤ tail.length + 1 ∧
            target.CodeStepsIn code base.toNat base.toNat steps (pre.length + 1 + 1 + 2) t
              code.length next ∧
            next.regs .rsp = some base ∧
            target.spotValue next (ctx.spot dst) = some value ∧
            target.PatDone ctx pc base (ctx.spot dst) state next := by
    intro t regs writesT inRegs resultT savedT
    have noRsp : Reg.rsp ∉ regs := fun h => by rcases inRegs _ h with e | e | e <;> cases e
    obtain ⟨t2, run4, done, held⟩ := wide_restore kept writesT inRegs resultT savedT
    obtain ⟨next, ran, val, done'⟩ := run_finish body (dstOk_spot ok) done ⟨held, .inl rfl⟩
    have straight :=
      straight_of_run (code := tail)
        (by
          simp [tail, wideRestore, keepsRsp, moveTo_keepsRsp _ _ (dstOk_ne_rsp (dstOk_spot ok))]
          exact fun r h => (wideKept_ne h).2)
        (by
          rw [run_append, run4, Option.bind_some]; exact ran)
    have spT : t.regs .rsp = some base := (writes_kept writesT noRsp).trans body.sp
    exact
      ⟨_, next, Nat.le_refl _,
        .step _ _ _ _ _ _ (spIn_base spT) ((stepCode_label_jcc t).1 getL)
          (len ▸ straight.codeSteps atT (spIn_base spT)),
        straight.sp.trans spT, val, done'⟩
  by_cases zero : y = 0
  · have plainD : ctlOf divI = .plain := ctl_of_keepsRsp divides.keeps
    have labelAt : target.labelIndex code label = some (pre.length + 1 + 1 + 2) := by
      rw [labelIndex_eq,
        show
          code =
            (pre ++ [.testRR .r11 .r11, .jcc .e label, divI, .movRR .r11 res]) ++
              (.label label :: tail)
          by simp [code],
        List.findIdx?_append, List.findIdx?_eq_none_iff.mpr fun i hi => ?_]
      · simp [List.findIdx?_cons, ctlOf]
      · rcases List.mem_append.mp hi with hi | hi
        · simp [ctl_of_keepsRsp (List.all_eq_true.mp preRsp i hi)]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | e | rfl <;>
            first
            | rfl
            | ( show
                  (match ctlOf i with
                    | .label l' => l' == label
                    | _ => false) =
                    false
                rw [e, plainD])
    obtain ⟨_, next, _, steps, sp, val, done⟩ :=
      rest m4 [.r11, .rax, .rdx] writes4 (by simp) (by simpa [value, zero] using start.r11)
        start.saved
    refine
      ⟨_, next, by omega,
        steps1.trans (.step _ _ _ ⟨pre.length + 1 + 1 + 2, m4⟩ _ _ (spIn_base sp4) ?_ steps), sp,
        val, done⟩
    rw [(stepCode_label_jcc m4).2 getJ]; simp [Cond.eval, m4, resultFlags, zero, labelAt]
  · have zero' : ¬(y = 0#64) := zero
    let m6 : MachState :=
      { ((m4.setReg .rax q).setReg .rdx r).setReg .r11 (if remainder then r else q) with
        flags := Flags.undefined, rip := m4.rip }
    have writes56 := writes_raxRdx_r11 m4 q r (if remainder then r else q) Flags.undefined
    have stepsD :=
      (straight_of_run (code := [divI, .movRR .r11 res]) (state := m4) (final := m6)
            (by
              simp only [List.all_cons, List.all_nil, divides.keeps]; simp [keepsRsp])
            (by
              have divided := divides.runs m4 start.rax start.r11 zero
              simp only [run_cons, divided, Option.bind_some]
              cases remainder <;> simp [execPlain, m6, res, MachState.setReg])).codeSteps
        atD (spIn_base sp4)
    obtain ⟨_, next, _, steps, sp, val, done⟩ :=
      rest m6 _ (writes_mono (writes_trans writes4 writes56) (fun r h => h) (by simp)) (by simp)
        (by cases remainder <;> simp [value, m6, MachState.setReg, zero'])
        (wide_saved_kept (by simp) writes56 sp4 (writes4.defined body.defined) start.saved)
    refine
      ⟨_, next, by
        have : [divI, .movRR .r11 res].length = 2 := rfl; omega,
        steps1.trans
          (.step _ _ _ ⟨pre.length + 1 + 1, m4⟩ _ _ (spIn_base sp4) ?_ (stepsD.trans steps)),
        sp, val, done⟩
    rw [(stepCode_label_jcc m4).2 getJ]; simp [Cond.eval, m4, resultFlags, zero']

/-! ## Signed division -/

/-- 1 when a divisor is -1 and 0 otherwise, which `setcc e` leaves after `cmp r11, -1`. -/
private def minusOne (y : BitVec 64) : BitVec 64 :=
  if y = BitVec.allOnes 64 then 1 else 0

/-- The factor `signFix` multiplies both operands by: -1 for a divisor of -1 and 1 otherwise. -/
private def signFactor (y : BitVec 64) : BitVec 64 :=
  ~~~(minusOne y + minusOne y) + BitVec.ofInt 64 2

/-- -1 negated is 1. -/
private theorem neg_allOnes : -BitVec.allOnes 64 = 1#64 := by decide

/-- A signed division by -1 negates. -/
private theorem sdiv_allOnes (x : BitVec 64) : x.sdiv (BitVec.allOnes 64) = -x := by
  rw [BitVec.sdiv_eq, BitVec.msb_allOnes (by decide), neg_allOnes];
  cases x.msb <;> simp [BitVec.udiv_one]

/-- A signed remainder by -1 is zero. -/
private theorem srem_allOnes (x : BitVec 64) : x.srem (BitVec.allOnes 64) = 0 := by
  rw [BitVec.srem_eq, BitVec.msb_allOnes (by decide), neg_allOnes];
  cases x.msb <;> simp [BitVec.umod_one]

/-- **After `signFix`, the zero test and `idiv` give Lin's signed quotient or remainder.** -/
private theorem signFix_value (x y : BitVec 64) (remainder : Bool) :
    (if y * signFactor y = 0 then 0
      else
        if remainder then (x * signFactor y).srem (y * signFactor y)
        else (x * signFactor y).sdiv (y * signFactor y)) =
      (if remainder then BinOp.srem else BinOp.sdiv).eval x y := by
  by_cases minus : y = BitVec.allOnes 64
  · have factor : signFactor y = BitVec.allOnes 64 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]; decide
    have neg : ∀ z : BitVec 64, z * BitVec.allOnes 64 = -z := fun z => by
      rw [← BitVec.neg_one_eq_allOnes, BitVec.mul_neg, BitVec.mul_one]
    have nz : BitVec.allOnes 64 ≠ 0 := by decide
    have one : (1#64 : BitVec 64) ≠ 0 := by decide
    subst minus; rw [factor, neg, neg, neg_allOnes]
    cases remainder <;>
      simp only [BinOp.eval, nz, one, ↓reduceIte, BitVec.sdiv_one, BitVec.srem_one, sdiv_allOnes,
        srem_allOnes, Bool.false_eq_true] <;>
      rfl
  · have factor : signFactor y = 1 := by
      simp only [signFactor, minusOne, minus, ↓reduceIte]; decide
    cases remainder <;> simp [factor, BinOp.eval]

/-- `cmp r11, -1` sets the zero flag exactly when the divisor is -1, in `simp`'s normal form. -/
private theorem cmp_allOnes_zf (y : BitVec 64) :
    y - 18446744073709551615#64 = 0#64 ↔ y = BitVec.allOnes 64 := by
  simp [BitVec.toNat_eq, BitVec.toNat_sub]; omega

/-- **`signFix` runs**: from a started pattern on `x` and `y`, it leaves one on both multiplied by
`signFactor y`, writing only `rdx`, `rax` and `r11`. -/
private theorem sign_fix {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state m : MachState} {dst : Spot}
    {x y : BitVec 64} (body : target.InBody base ctx.frame.stackBytes state)
    (start : WideStarted ctx pc base dst x y state m) :
    ∃ m',
      run signFix m = some m' ∧
        WideStarted ctx pc base dst (x * signFactor y) (y * signFactor y) state m' := by
  let fix := minusOne y
  let factor := signFactor y
  let overflow : BitVec 64 → Bool := fun v => (v * factor).toInt != v.toInt * factor.toInt
  let m' : MachState :=
    {
      (((((m.setReg .rdx fix).setReg .rdx (fix + fix)).setReg .rdx (~~~(fix + fix))).setReg .rdx
                factor).setReg
            .rax (x * factor)).setReg
        .r11 (y * factor) with
      flags := { zf := none, sf := none, cf := some (overflow y), of := some (overflow y) },
      rip := m.rip }
  have writes : target.Writes ([.rdx, .rdx, .rdx, .rdx, .rax, .r11] : List Reg) [] m m' :=
    writes_ripFlags
      ((writes_setReg m .rdx _).trans
        ((writes_setReg _ .rdx _).trans
          ((writes_setReg _ .rdx _).trans
            ((writes_setReg _ .rdx _).trans
              ((writes_setReg _ .rax _).trans (writes_setReg _ .r11 _))))))
      _ _
  have sp : m.regs .rsp = some base :=
    (writes_kept start.writes (r := .rsp) (by simp)).trans body.sp
  refine
    ⟨m', ?_, writes_mono (writes_trans start.writes writes) (by simp) (by simp), by
      simp [m', MachState.setReg, factor], by simp [m', MachState.setReg, factor],
      wide_saved_kept (by simp) writes sp (start.writes.defined body.defined) start.saved⟩
  simp [signFix, run, execPlain, start.r11, start.rax, AluOp.eval, Cond.eval, resultFlags,
    MachState.setReg, m', fix, factor, signFactor, minusOne, overflow, cmp_allOnes_zf]

/-- `div` divides, unsigned. -/
private theorem div_divides (x y : BitVec 64) : Divides (.div .r11) x y (x / y) (x % y) :=
  ⟨rfl, fun m hx hy nz => by
    have nz : ¬y = 0#64 := nz; simp [execPlain, hx, hy, nz]⟩

/-- `cqo; idiv` divides, signed, when the divisor is not -1. -/
private theorem idiv_divides {x y : BitVec 64} (notMinus : y ≠ BitVec.allOnes 64) :
    Divides (.idiv .r11) x y (x.sdiv y) (x.srem y) :=
  ⟨rfl, fun m hx hy nz => by
    have nz : ¬y = 0#64 := nz
    have notMinus : ¬y = 18446744073709551615#64 := by simpa using notMinus
    simp [execPlain, MachState.idiv, hx, hy, nz, notMinus]⟩

/-- **The division pattern** puts Lin's value in the destination, giving back `rax` and `rdx`. -/
public theorem bin_div {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64} (signed remainder : Bool)
    (hwb : ctx.frame.wordBytes = 8) (body : target.InBody base ctx.frame.stackBytes state)
    (ok : target.LocOk ctx.frame dst) (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state ∧ ctx.frame.saveSlots = saveOrder.length) :
    BinDone ctx pc base (ctx.spot dst)
      (selectDiv ctx pc signed remainder (ctx.spot dst) (ctx.src lhs) (ctx.src rhs))
      ((if signed then (if remainder then BinOp.srem else BinOp.sdiv)
          else (if remainder then BinOp.urem else BinOp.udiv)).eval
        x y)
      state := by
  obtain ⟨m3, run3, start⟩ := wide_start hwb body operands kept
  have startRsp :
    (wideStart ctx pc (ctx.spot dst) (ctx.src lhs) (ctx.src rhs)).all keepsRsp = true := by
    simp [wideStart, keepsRsp, moveTo_keepsRsp]
  cases signed
  · have := div_runs remainder body ok kept startRsp run3 start (div_divides x y)
    cases remainder <;> simpa [selectDiv, BinOp.eval] using this
  · obtain ⟨m4, run4, fixed⟩ := sign_fix body start
    have notMinus : y * signFactor y ≠ BitVec.allOnes 64 := by
      by_cases minus : y = BitVec.allOnes 64
      · subst minus; decide
      · have factor : signFactor y = 1 := by
          simp only [signFactor, minusOne, minus, ↓reduceIte]; decide
        rw [factor]; simpa using minus
    have :=
      div_runs (pre := wideStart ctx pc (ctx.spot dst) (ctx.src lhs) (ctx.src rhs) ++ signFix)
        remainder body ok kept (by simp [startRsp, signFix, keepsRsp])
        (by rw [run_append, run3, Option.bind_some, run4]) fixed (idiv_divides notMinus)
    rw [signFix_value] at this; simpa [selectDiv] using this

/-- **The pattern of the high word of a product** puts Lin's value in the destination, giving back
`rax` and `rdx`. -/
public theorem bin_mulhu {ctx : SelCtx} {pc : Nat} {base : BitVec 64} {state : MachState} {dst : Loc Reg}
    {lhs rhs : Lin.Operand (Loc Reg)} {x y : BitVec 64} (hwb : ctx.frame.wordBytes = 8)
    (body : target.InBody base ctx.frame.stackBytes state) (ok : target.LocOk ctx.frame dst)
    (operands : Operands ctx lhs rhs x y state)
    (kept : target.KeptHeld ctx pc (ctx.spot dst) state ∧ ctx.frame.saveSlots = saveOrder.length) :
    BinDone ctx pc base (ctx.spot dst)
      (selectMulHi ctx pc (ctx.spot dst) (ctx.src lhs) (ctx.src rhs)) (BinOp.mulhu.eval x y)
      state := by
  obtain ⟨m3, run3, start⟩ := wide_start hwb body operands kept
  let high := x.toNat * y.toNat / 2 ^ 64
  let fl : Flags := { zf := none, sf := none, cf := some (high != 0), of := some (high != 0) }
  let m5 : MachState :=
    {
      ((m3.setReg .rax (BitVec.ofNat 64 (x.toNat * y.toNat))).setReg .rdx
            (BitVec.ofNat 64 high)).setReg
        .r11 (BitVec.ofNat 64 high) with
      flags := fl, rip := m3.rip }
  have writes45 :=
    writes_raxRdx_r11 m3 (BitVec.ofNat 64 (x.toNat * y.toNat)) (BitVec.ofNat 64 high)
      (BitVec.ofNat 64 high) fl
  have sp3 : m3.regs .rsp = some base :=
    (writes_kept start.writes (r := .rsp) (by simp)).trans body.sp
  obtain ⟨next, ran, done, held⟩ :=
    wide_restore (base := base) (value := BitVec.ofNat 64 high) kept
      (writes_mono (writes_trans start.writes writes45) (fun r h => h) (by simp)) (by simp)
      (by simp [MachState.setReg])
      (wide_saved_kept (by simp) writes45 sp3 (start.writes.defined body.defined) start.saved)
  refine
    binDone_of body (dstOk_spot ok)
      ⟨by
        simp [wideStart, wideRestore, keepsRsp, moveTo_keepsRsp]
        exact fun r h => (wideKept_ne h).2,
        ⟨next, ?_, done, held.trans (by simp [high, BinOp.eval])⟩, .inl rfl⟩
  simp only [run_append, run3, Option.bind_some]
  rw [show run [.mulR .r11, .movRR .r11 .rdx] m3 = some m5 by
      simp [execPlain, start.r11, start.rax, m5, high, fl, MachState.setReg]]
  exact ran

end Millipede.X64.Sel
