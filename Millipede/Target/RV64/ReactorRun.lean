module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Target.RV64.LinkFacts
public import Millipede.Target.RV64.SelPatternsEnter

/-!
# The RISC-V reactor's run

`RV64.reactorRun` proves `ReactorRun RV64.link`: the run of the instructions of
`RV64.reactorInstrs` on the RISC-V machine model. The prologue sets every register to zero, pushes
a frame record with a null link, reserves the root and sets it to zero, and is a run of plain
instructions, whose steps `RunsIn.machine_le` counts. The call of `init` or `step` puts the
root's address in `a0`, which is one step, and then calls, which is `ReactorCode.call_enters` of
`Link/ReactorCall.lean` for the target's `call_step`. The jump back to the loop is `j_step`.
`Compose.rv64_headline` is the headline theorem of RISC-V 64 Linux, `Compose.link_headline` for
`RV64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

namespace Millipede.RV64

open Millipede.Backend (Placement AsmOut inRange roundUp16)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt stepN)

@[simp]
private theorem link_regs : link.regs = MachState.get :=
  rfl

@[simp]
private theorem link_mem (state : MachState) : link.mem state = state.mem :=
  rfl

@[simp]
private theorem link_world (state : MachState) : link.world state = state.world :=
  rfl

@[simp]
private theorem link_exitStatus (state : MachState) : link.exitStatus state = state.exitStatus :=
  rfl

@[simp]
private theorem link_pc (state : MachState) : link.pc state = state.pc :=
  rfl

@[simp]
private theorem link_sp : link.sp = .sp :=
  rfl

@[simp]
private theorem link_retBytes : link.retBytes = 0 :=
  rfl

@[simp]
private theorem link_undef (state : MachState) (addr : Nat) : link.undef state addr = false :=
  rfl

@[simp]
private theorem link_reactorInstrs : link.reactorInstrs = reactorInstrs :=
  rfl

@[simp]
private theorem link_stubStack : link.stubStack = reactorStack :=
  rfl

@[simp]
private theorem link_stubSteps : link.stubSteps = reactorSteps :=
  rfl

/-- Each plain instruction of RISC-V is one machine step. -/
private theorem oneStep : target.OneStep := fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
  Backend.SelTarget.runs_one_le (plain_step placed hrun hpc hget plain ran)

private theorem ite_split {α : Type} (v : α) (f : Nat → α) (lo mid hi a : Nat) (h : lo ≤ mid)
    (h' : mid ≤ hi) :
    (if mid ≤ a ∧ a < hi then v else if lo ≤ a ∧ a < mid then v else f a) =
      if lo ≤ a ∧ a < hi then v else f a := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (h : ∀ a, base ≤ a → a < base + len → mem.bytes a = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun i lt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact
    h _ (by omega)
      (by
        simp only [Memory.readBytes, List.length_map, List.length_range] at lt; omega)

private theorem writable_of_regions {m m' : Memory} (h : m'.regions = m.regions) {a n : Nat}
    (w : m.writable a n = true) : m'.writable a n = true := by simpa [Memory.writable, h] using w

/-! ## The prologue's pieces -/

/-- **Setting registers to zero** with `addi r, zero, 0` writes those registers and no other. -/
private theorem zeroRegs_runs (regs : List Reg) (notSp : Reg.sp ∉ regs) :
    ∀ state : MachState,
      ∃ next,
        Runs (regs.map fun r => .imm .addi r .zero 0) regs [] state next ∧
          ∀ r, next.get r = if r ∈ regs ∧ r ≠ .zero then some 0 else state.get r := by
  induction regs with
  | nil => exact fun state => ⟨state, .nil state, by simp⟩
  | cons r rest ih =>
    intro state
    have notSpRest : Reg.sp ∉ rest := fun h => notSp (List.mem_cons_of_mem _ h)
    have head : Runs [.imm .addi r .zero 0] [r] [] state (state.setReg r (ImmOp.eval .addi 0 0)) :=
      Runs.imm (by simp) (fun h => notSp (h ▸ List.mem_cons_self))
    obtain ⟨next, run, regsOf⟩ := ih notSpRest (state.setReg r (ImmOp.eval .addi 0 0))
    refine ⟨next, (head.append run).mono (by simp) (by simp), fun r' => ?_⟩
    rw [regsOf r']
    by_cases hz : r' = .zero
    · simp [hz, MachState.get]
    · by_cases same : r' = r <;>
        first
        | (subst same; simp [hz, MachState.get, MachState.setReg, ImmOp.eval])
        | (by_cases hr : r = .zero <;> simp [hz, same, hr, MachState.get, MachState.setReg])

/-- **Stores of zero** of `width` bytes at `sp + start + width * i` for `i < count` write the
bytes they cover and nothing else but `t4`, where they may be written. -/
private theorem zeroStores_runs {rsp : BitVec 64} (width : Flat.Width) (start : Nat) :
    ∀ (count : Nat) (state : MachState),
      state.get .sp = some rsp →
        rsp.toNat + start + width.bytes * count < 2 ^ 64 →
        state.mem.writable (rsp.toNat + start) (width.bytes * count) = true →
        ∃ next words,
          Runs (zeroStores width start count) [.t4] words state next ∧
            ∀ a,
              next.mem.bytes a =
                if rsp.toNat + start ≤ a ∧ a < rsp.toNat + start + width.bytes * count then 0
                else state.mem.bytes a
  | 0, state, _, _, _ =>
    ⟨state, [], .nil state, fun a => by
      rw [Nat.mul_zero, Nat.add_zero];
      split <;>
        first
        | omega
        | rfl⟩
  | count + 1, state, held, fits, writable => by
    have fitsC : rsp.toNat + start + width.bytes * count < 2 ^ 64 := by
      rw [Nat.mul_succ] at fits; omega
    obtain ⟨middle, words, run, bytes⟩ :=
      zeroStores_runs width start count state held fitsC
        (Backend.SelTarget.writable_sub writable (by omega)
          (by
            rw [Nat.mul_succ]; omega))
    have heldM : middle.get .sp = some rsp := by
      rw [run.get (by simp)]; exact held
    have addr :
      (rsp + BitVec.ofNat 64 (start + width.bytes * count)).toNat =
        rsp.toNat + (start + width.bytes * count) :=
      Backend.SelTarget.wordAt_addr rsp (by omega)
    obtain ⟨stored, store, mem⟩ :=
      storeAt_runs (width := width) (base := .sp) (src := .zero) (value := 0) (by decide)
        (by decide) heldM (by simp) (start + width.bytes * count)
        (by
          rw [addr]
          exact
            writable_of_regions run.writes.regions
              (Backend.SelTarget.writable_sub writable (by omega)
                (by
                  rw [Nat.mul_succ]; omega)))
    refine
      ⟨stored, words ++ [(rsp + BitVec.ofNat 64 (start + width.bytes * count)).toNat], ?_, fun a =>
        ?_⟩
    · rw [zeroStores, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (run.append store).mono (by simp) (by simp)
    · rw [mem, addr, Backend.SelTarget.writeNat_bytes, bytes a,
        show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl,
        Nat.mul_succ, Nat.add_assoc rsp.toNat start (width.bytes * count),
        show
          rsp.toNat + start + (width.bytes * count + width.bytes) =
            rsp.toNat + (start + width.bytes * count) + width.bytes
          by omega]
      exact
        ite_split _ _ (rsp.toNat + start) (rsp.toNat + (start + width.bytes * count))
          (rsp.toNat + (start + width.bytes * count) + width.bytes) a (by omega) (by omega)

/-- An address and a small offset add up, without wrapping. -/
private theorem addr_add {a k : Nat} (fits : a + k < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofInt 64 (k : Int)).toNat = a + k := by
  simp only [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The frame record is pushed**: `sp` moves down by 16 bytes, and `s0` and `ra` are stored at
the bottom of the record, `s0` pointed at its top. -/
private theorem pushRecord_runs {state : MachState} {T low high : Nat}
    (sp : state.get .sp = some (BitVec.ofNat 64 T)) (fits : 16 ≤ T ∧ T < 2 ^ 63)
    (bounds : low ≤ T - 16 ∧ T ≤ high) (s0 : (state.get .s0).isSome) (ra : (state.get .ra).isSome)
    (writable : state.mem.writable (T - 16) 16 = true) :
    ∃ next words,
      target.RunsIn low high pushRecord state next ∧
        target.Writes [.sp, .t4, .s0] words state next ∧
        next.get .sp = some (BitVec.ofNat 64 (T - 16)) := by
  obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp s0
  obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp ra
  obtain ⟨down, runDown, writesDown, spDown⟩ :=
    moveSp_runs (down := true) (low := T - 16) (bytes := 16) (by omega)
      (by simpa [show T - 16 + 16 = T by omega] using sp)
  simp only [ite_true] at spDown
  have regsDown : ∀ r, r ≠ .sp → r ≠ .t4 → down.get r = state.get r := fun r h h' =>
    writesDown.regs r (show r ∉ ([Reg.sp, Reg.t4] : List Reg) by simp [h, h'])
  have boundDown : target.SpIn low high down := spIn_of spDown (by omega) ⟨by omega, by omega⟩
  have w8 : Flat.Width.w8.bytes = 8 := rfl
  have a0 : (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat = T - 16 := by
    simpa using addr_add (a := T - 16) (k := 0) (by omega)
  have a8 : (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat = T - 8 := by
    have := addr_add (a := T - 16) (k := 8) (by omega);
    rwa [show T - 16 + 8 = T - 8 by omega] at this
  obtain ⟨n0, store0⟩ :
    ∃ n0 : MachState,
      Runs [.store .w8 .s0 .sp 0] [] [(BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat] down
        n0 :=
    ⟨_,
      Runs.store (width := .w8) (src := .s0) (base := .sp) (offset := 0) (value := v0)
        (by
          rw [regsDown _ (by decide) (by decide)]; exact h0)
        spDown
        (by
          rw [a0, w8];
          exact
            writable_of_regions (congrArg Memory.regions writesDown.mem_eq)
              (Backend.SelTarget.writable_sub writable (by omega) (by omega)))⟩
  have regs0 : ∀ r, n0.get r = down.get r := fun r => store0.writes.regs r (fun h => nomatch h)
  obtain ⟨n1, store1⟩ :
    ∃ n1 : MachState,
      Runs [.store .w8 .ra .sp 8] [] [(BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat] n0 n1 :=
    ⟨_,
      Runs.store (width := .w8) (src := .ra) (base := .sp) (offset := 8) (value := v1)
        (by
          rw [regs0, regsDown _ (by decide) (by decide)]; exact h1)
        (by
          rw [regs0]; exact spDown)
        (by
          rw [a8, w8];
          exact
            writable_of_regions
              (store0.writes.regions.trans (congrArg Memory.regions writesDown.mem_eq))
              (Backend.SelTarget.writable_sub writable (by omega) (by omega)))⟩
  have regs1 : ∀ r, n1.get r = down.get r := fun r =>
    (store1.writes.regs r (fun h => nomatch h)).trans (regs0 r)
  have store2 :=
    Runs.imm (op := .addi) (dst := .s0) (src := .sp) (imm := 16)
      (by
        rw [regs1]; exact spDown)
      (by decide)
  exact
    ⟨_,
      [(BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat,
        (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat],
      (runDown.widen bounds.1 (by omega)).append
        ((store0.straight.runsIn boundDown).append
          ((store1.straight.runsIn (boundDown.of_sp (regs0 .sp))).append
            (store2.straight.runsIn (boundDown.of_sp (regs1 .sp))))),
      (((writesDown.trans store0.writes).trans store1.writes).trans store2.writes).mono (by decide)
        (by simp),
      (store2.writes.regs .sp (show Reg.sp ∉ ([Reg.s0] : List Reg) by decide)).trans
        ((regs1 .sp).trans spDown)⟩

/-- **The reactor's prologue runs** from a state whose registers but `sp` are undefined: it sets
every register to zero, pushes the frame record, moves `sp` to the root and zeroes the root's
bytes. The run keeps `sp` between the root and the top of the stack, and the registers a call
keeps hold values at its end. -/
public theorem prologue_state {start : MachState} {T stackLow rb : Nat}
    (sp : start.get .sp = some (BitVec.ofNat 64 T)) (frame : stackLow + reactorStack rb ≤ T)
    (below : T ≤ 2 ^ 47) (writable : start.mem.writable stackLow (T - stackLow) = true) :
    ∃ final regs words,
      target.RunsIn (T - reactorStack rb) T (reactorPrefix rb) start final ∧
        target.Writes regs words start final ∧
        final.get .sp = some (BitVec.ofNat 64 (T - reactorStack rb)) ∧
        (∀ r ∈ target.keptRegs, (final.get r).isSome) ∧
        final.mem.readBytes (T - reactorStack rb) rb = List.replicate rb 0 := by
  have stack : reactorStack rb = 16 + roundUp16 rb := rfl
  have roundUp : rb ≤ roundUp16 rb ∧ roundUp16 rb < rb + 16 := by
    simp only [roundUp16]; omega
  let low := T - reactorStack rb
  have lowNat : (BitVec.ofNat 64 low).toNat = low := Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  obtain ⟨zeroed, runZ, getZ⟩ := zeroRegs_runs zeroedRegs (by decide) start
  have zeros : ∀ r, r ∈ zeroedRegs → zeroed.get r = some 0 := fun r h => by
    have hz : r ≠ .zero := by
      rintro rfl; exact absurd h (by decide)
    simp [getZ r, h, hz]
  obtain ⟨pushed, wordsPush, runPush, writesPush, spPush⟩ :=
    pushRecord_runs (state := zeroed) (T := T) (low := low) (high := T)
      (by simpa [getZ, (by decide : Reg.sp ∉ zeroedRegs)] using sp) ⟨by omega, by omega⟩
      ⟨by omega, Nat.le_refl _⟩
      (by
        rw [zeros _ (by decide)]; rfl)
      (by
        rw [zeros _ (by decide)]; rfl)
      (writable_of_regions (congrArg Memory.regions runZ.writes.mem_eq)
        (Backend.SelTarget.writable_sub writable (by omega) (by omega)))
  obtain ⟨moved, runMove, writesMove, spMove⟩ :=
    moveSp_runs (down := true) (low := low) (bytes := roundUp16 rb) (by omega)
      (by simpa [show low + roundUp16 rb = T - 16 by omega] using spPush)
  simp only [ite_true] at spMove
  have writableMoved :=
    writable_of_regions ((runZ.writes.trans writesPush).trans writesMove).regions writable
  have w8 : Flat.Width.w8.bytes = 8 := rfl
  have w1 : Flat.Width.w1.bytes = 1 := rfl
  obtain ⟨wordsEnd, ws1, wordsRun, wordsBytes⟩ :=
    zeroStores_runs (rsp := BitVec.ofNat 64 low) .w8 0 (rb / 8) moved spMove
      (by
        rw [lowNat, w8]; omega)
      (by
        rw [lowNat, w8]; exact Backend.SelTarget.writable_sub writableMoved (by omega) (by omega))
  have spWords : wordsEnd.get .sp = some (BitVec.ofNat 64 low) := by
    rw [wordsRun.get (by decide)]; exact spMove
  obtain ⟨bytesEnd, ws2, bytesRun, bytesBytes⟩ :=
    zeroStores_runs (rsp := BitVec.ofNat 64 low) .w1 (8 * (rb / 8)) (rb % 8) wordsEnd spWords
      (by
        rw [lowNat, w1]; omega)
      (by
        rw [lowNat, w1]
        exact
          writable_of_regions wordsRun.writes.regions
            (Backend.SelTarget.writable_sub writableMoved (by omega) (by omega)))
  have boundStart : target.SpIn low T start := spIn_of sp (by omega) ⟨by omega, Nat.le_refl _⟩
  have boundMoved : target.SpIn low T moved := spIn_of spMove (by omega) ⟨Nat.le_refl _, by omega⟩
  refine
    ⟨bytesEnd, _, _, ?_,
      ((((runZ.writes.trans writesPush).trans writesMove).trans wordsRun.writes).trans
        bytesRun.writes),
      by
      rw [bytesRun.get (by decide)]; exact spWords, fun (r : Reg) member =>
      ((((writesPush.trans writesMove).trans wordsRun.writes).trans bytesRun.writes).defRegs r
        (show (target.regs zeroed r).isSome = true from by
          change (zeroed.get r).isSome = true
          rw [zeros r
              ((by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ∈ zeroedRegs) r member)];
          rfl)),
      readBytes_zero_of fun a lo hi => ?_⟩
  · show
      target.RunsIn low T
        (((zeroedRegs.map fun r => Instr.imm .addi r .zero 0) ++ pushRecord ++
            moveSp true (roundUp16 rb)) ++
          (zeroStores .w8 0 (rb / 8) ++ zeroStores .w1 (8 * (rb / 8)) (rb % 8)))
        start bytesEnd
    exact
      (((runZ.straight.runsIn boundStart).append runPush).append
            (runMove.widen (Nat.le_refl _) (by omega))).append
        ((wordsRun.straight.runsIn boundMoved).append
          (bytesRun.straight.runsIn (boundMoved.of_sp (by exact wordsRun.straight.sp))))
  · rw [bytesBytes, wordsBytes, lowNat, w8, w1, Nat.add_zero,
      show low + 8 * (rb / 8) + 1 * (rb % 8) = low + rb by omega,
      ite_split _ _ low (low + 8 * (rb / 8)) (low + rb) a (Nat.le_add_right _ _) (by omega)]
    have hmem : low ≤ a ∧ a < low + rb := ⟨lo, hi⟩
    simp [hmem]

/-! ## The reactor's code on the machine -/

/-- The index of the `addi` that puts the root's address in `a0` before the call of `init`. -/
private abbrev initIndex (rootBytes : Nat) : Nat :=
  (reactorPrefix rootBytes).length

/-- The index of the loop's label. -/
private abbrev loopIndex (rootBytes : Nat) : Nat :=
  initIndex rootBytes + 2

/-- The reactor's instructions from the `addi` before the call of `init` on. -/
private theorem reactorInstrs_tail (stub : ReactorStub) (k : Nat) :
    (reactorInstrs stub)[initIndex stub.rootBytes + k]? =
      ([.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step,
            .j 0] :
          List Instr)[k]? := by
  simp only [reactorInstrs, initIndex]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The reactor's prefix is where the instructions say. -/
private theorem reactorInstrs_pieceAt (stub : ReactorStub) :
    PieceAt (reactorInstrs stub) (reactorPrefix stub.rootBytes) 0 := fun i lt => by
  simp only [reactorInstrs, Nat.zero_add]
  rw [List.getElem?_append_left lt]
  simp

/-- The reactor's prefix defines no label. -/
private theorem reactorPrefix_noLabel (rootBytes : Nat) : NoLabel (reactorPrefix rootBytes) := by
  have zero : NoLabel (zeroedRegs.map fun r => Instr.imm .addi r .zero 0) := by
    intro instr member l
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp member
    simp
  unfold reactorPrefix zeroRoot zeroStores pushRecord
  simp [zero]

/-- A label's index is that of the first label it names. -/
private theorem labelIndex_eq {instrs : List target.Instr} {l k : Nat} (get : instrs[k]? = some (.label l))
    (before :
      ∀ (j : Nat) (h : j < instrs.length),
        j < k → ∀ instr, instrs[j] = instr → ∀ l', target.ctl instr ≠ .label l') :
    target.labelIndex instrs l = some k := by
  unfold Backend.SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  obtain ⟨length, isLabel⟩ := List.getElem?_eq_some_iff.mp get
  refine
    ⟨length, by
      rw [isLabel]; simp [target], fun j lt => ?_⟩
  have := before j (by omega) lt _ rfl
  cases hctl : target.ctl instrs[j] with
  | label l' => exact absurd hctl (this l')
  | _ => simp

/-- The loop's label is the first label of the reactor. -/
private theorem reactorInstrs_labelIndex (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some (loopIndex stub.rootBytes) := by
  refine labelIndex_eq (reactorInstrs_tail stub 2) fun j length lt (instr : Instr) is l' => ?_
  have found : (reactorInstrs stub)[j]? = some instr := by
    rw [← is]; exact List.getElem?_eq_getElem length
  by_cases inPrefix : j < (reactorPrefix stub.rootBytes).length
  · simp only [reactorInstrs, List.getElem?_append_left inPrefix] at found
    exact fun hctl => (reactorPrefix_noLabel _).noLabels _ (List.mem_of_getElem? found) l' hctl
  · have get := reactorInstrs_tail stub (j - (reactorPrefix stub.rootBytes).length)
    rw [show initIndex stub.rootBytes + (j - (reactorPrefix stub.rootBytes).length) = j by
        simp only [initIndex]; omega,
      found] at get
    simp only [loopIndex, initIndex] at lt
    rcases
        (by omega :
          j - (reactorPrefix stub.rootBytes).length = 0 ∨
            j - (reactorPrefix stub.rootBytes).length = 1) with
        same | same <;>
      rw [same] at get <;>
      simp at get <;>
      subst get <;>
      exact fun h => by cases h

/-! ## The reactor's code placed -/

open Millipede.Link

section Placed

variable {run : HeadlineRun}

/-- The reactor's code is placed in any memory that holds the program's code. -/
private theorem reactor_placed (code : ReactorCode link run) {mem : Memory}
    (codeIn : link.CodeIn (run.env link) mem code.placement.code) :
    target.Placed (run.env link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The stack the loader gives and the reactor's frame lie as `StackFits` says. -/
private theorem reactor_stackFits (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : StackFits link run :=
  code.stackFits
    (fun _ => by
      simp only [reactorStack, roundUp16]; omega)
    assumptions

/-- The root's address is a multiple of 16, since the top of the stack and the reactor's frame
are. -/
private theorem reactor_aligned (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    run.rootAddr link % 16 = 0 := by
  obtain ⟨aligned, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
  have fits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, reactorStack, roundUp16] at *
  omega

/-- The loop's label takes no bytes, so it sits where the `addi` after it does. -/
private theorem reactor_addr_loop (code : ReactorCode link run) :
    codeAddr code.placement code.asm (loopIndex run.rootBytes) =
      codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) := by
  have assembled : assemble (reactorInstrs run.stub) = .ok code.asm := by
    simpa only [show link.assemble = target.assemble from rfl,
      show target.assemble = assemble from rfl, link_reactorInstrs,
      show link.width = .w64 from rfl] using code.assembled
  rw [show ∀ l, assemble l = (fixedAsm (asmLong l)).assemble l from fun _ => rfl] at assembled
  rw [Backend.FixedAsm.codeAddr_succ assembled (reactorInstrs_tail run.stub 2) code.placement]
  simp [fixedAsm]

end Placed

section Calls

variable {run : HeadlineRun}

/-- A state with `a0` set holds the value in `a0`. -/
private theorem get_setA0_self (state : MachState) (value pc : BitVec 64) :
    ({ state.setReg .a0 value with pc } : MachState).get .a0 = some value := by
  simp [MachState.get, MachState.setReg]

/-- A state with `a0` set keeps the other registers. -/
private theorem get_setA0_of_ne (state : MachState) (value pc : BitVec 64) {r : Reg} (h : r ≠ .a0) :
    ({ state.setReg .a0 value with pc } : MachState).get r = state.get r := by
  simp [MachState.get, MachState.setReg, h]

/-- Putting the root's address in `a0` keeps the reactor's frame. -/
private theorem inFrame_setA0 {code : ReactorCode link run} {state : MachState} (frame : code.InFrame state)
    (value : BitVec 64) (pc : BitVec 64) : code.InFrame { state.setReg .a0 value with pc } :=
  ⟨frame.running, by
    simpa using
      (get_setA0_of_ne state value pc (by decide)).trans (show state.get .sp = _ from frame.sp),
    fun (r : Reg) member => by
    have hne : r ≠ .a0 := (by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ≠ .a0) r member
    show (({ state.setReg .a0 value with pc } : MachState).get r).isSome = true
    rw [get_setA0_of_ne state value pc hne]; exact frame.kept r member, frame.stack, fun _ => rfl,
    frame.code⟩

/-- **The reactor's `addi` and call enter the callee.** From a state in the reactor's frame at the
`addi` that puts the root's address in `a0`, the `addi` and the call after it, two steps, enter the
callee under the C convention with the root's address as the one argument word. -/
private theorem reactor_enter (assumptions : run.Assumptions link.target) (code : ReactorCode link run)
    {callee : Callee} (reaches : code.CallReaches callee) {state : MachState}
    (frame : code.InFrame state) {pc : Nat} (atA : state.pc = codeAddr code.placement code.asm pc)
    (getA : (reactorInstrs run.stub)[pc]? = some (.imm .addi .a0 .sp 0))
    (getCall : (reactorInstrs run.stub)[pc + 1]? = some (.call callee.sym)) :
    ∃ entry,
      link.stepN (run.env link) 2 state = some entry ∧
        code.Entered callee (codeAddr code.placement code.asm (pc + 2)) entry ∧
        entry.world = state.world ∧
        (∀ a, run.rootAddr link ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
        link.SpWithin (run.env link) state 2 (run.rootAddr link) (run.rootAddr link) := by
  have fits := reactor_stackFits assumptions code
  have value :
    ImmOp.eval .addi (BitVec.ofNat 64 (run.rootAddr link)) 0 =
      BitVec.ofNat 64 (run.rootAddr link) := by
    simp [ImmOp.eval]
  have stepA : target.step (run.env link) state = some _ :=
    plain_step (reactor_placed code frame.code) frame.running atA getA rfl
      (Runs.execBasic_imm (show state.get .sp = _ from frame.sp))
  let mid : MachState :=
    { state.setReg .a0 (ImmOp.eval .addi (BitVec.ofNat 64 (run.rootAddr link)) 0) with
      pc := codeAddr code.placement code.asm (pc + 1) }
  have frameMid : code.InFrame mid := inFrame_setA0 frame _ _
  obtain ⟨entry, stepped, entered, world, bytes, within⟩ :=
    ReactorCode.call_enters (L := link) laws patterns code fits reaches
      (reactor_aligned assumptions code) (by decide) (by decide) frameMid rfl getCall
      ⟨.a0, rfl, by
        show mid.get .a0 = _; rw [get_setA0_self, value]⟩
  obtain ⟨-, -, below, -, root⟩ := fits
  have ran1 : link.stepN (run.env link) 1 state = some mid := by
    show (target.step (run.env link) state).bind some = _; rw [stepA]; rfl
  refine
    ⟨entry, ?_, entered, world, bytes,
      Backend.SelTarget.SpWithin.append
        (Backend.SelTarget.SpWithin.one (spIn_of frame.sp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩)
          stepA (spIn_of frameMid.sp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩))
        ran1 within⟩
  show (target.step (run.env link) state).bind (link.stepN (run.env link) 1) = _
  rw [stepA]; show (target.step (run.env link) mid).bind some = _; rw [stepped]; rfl

end Calls

section Prologue

variable {run : HeadlineRun}

/-- **The reactor's prologue runs on the machine.** From the state Linux starts the program in, at
most as many steps as the prologue has instructions reach a state in the reactor's frame at the
`addi` before the call of `init`, with no event and the root's bytes zero, keeping the stack
pointer between the root and the top of the stack. -/
private theorem reactor_prologue (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    ∃ (steps : Nat) (state : MachState),
      steps ≤ (reactorPrefix run.rootBytes).length ∧
        link.stepN (run.env link) steps (link.start run.loaded) = some state ∧
        code.InFrame state ∧
        state.pc = codeAddr code.placement code.asm (initIndex run.rootBytes) ∧
        state.world = [] ∧
        state.mem.readBytes (run.rootAddr link) run.rootBytes = List.replicate run.rootBytes 0 ∧
        link.SpWithin (run.env link) (link.start run.loaded) steps (run.rootAddr link)
          run.config.stackTop := by
  obtain ⟨-, sized, ⟨low, below⟩, pointer, writable⟩ := load_stack (L := link) assumptions.loads
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  let start : MachState := startState run.loaded
  have writableStart :
    start.mem.writable (run.config.stackTop - run.config.stackSize)
        (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
      true := by
    show run.loaded.memory.writable _ _ = true
    rwa [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
  obtain ⟨final, regs, words, runPrefix, writes, spFinal, kept, root⟩ :=
    prologue_state (start := start) (T := run.config.stackTop) (stackLow :=
      run.config.stackTop - run.config.stackSize) (rb := run.rootBytes)
      (by simp [start, MachState.get, startState, pointer]) (by omega) below writableStart
  obtain ⟨steps, fewer, ran, within⟩ :=
    Backend.SelTarget.RunsIn.machine_le laws oneStep (env := run.env link) (placement :=
      code.placement) (instrs := reactorInstrs run.stub) (asm := code.asm) runPrefix (start := 0)
      (reactorInstrs_pieceAt run.stub) (reactor_placed code (mem := start.mem) code.codeIn) rfl
  have atStart : target.withPc start (codeAddr code.placement code.asm 0) = start := by
    rw [code.start]; exact laws.withPc_pc start
  rw [atStart] at ran within
  rw [Nat.zero_add] at ran
  refine
    ⟨steps,
      target.withPc final (codeAddr code.placement code.asm (reactorPrefix run.rootBytes).length),
      fewer, ran,
      ⟨writes.exitStatus, spFinal, kept,
        (by
          show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
          exact writable_of_regions writes.regions writableStart),
        fun _ => rfl, code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN laws _ ran)⟩,
      laws.pc_withPc final _, writes.world, root, within⟩

end Prologue

/-! ## The reactor's runs -/

/-- **RISC-V runs its own reactor.** The prologue is `reactor_prologue`, the `addi` of the root's
address and the call of `init` or `step` are `reactor_enter`, and the jump back to the loop's label
is one step, `j_step`. -/
public def reactorRun : ReactorRun link where
  loopAddr {run} code := codeAddr code.placement code.asm (loopIndex run.rootBytes)
  stepRet {run} code := codeAddr code.placement code.asm (loopIndex run.rootBytes + 3)
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by
    simp only [reactorStack, roundUp16]; omega
  start {run} assumptions := by
    obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
    exact
      ⟨rfl, rfl, by
        show (startState run.loaded).get .sp = _; simp [MachState.get, startState, pointer]⟩
  initEnters {run} assumptions code reaches := by
    have fits := reactor_stackFits assumptions code
    obtain ⟨steps, state, fewer, ran, frame, pc, world, root, within⟩ :=
      reactor_prologue assumptions code
    obtain ⟨entry, ran', entered, world', bytes', within'⟩ :=
      reactor_enter assumptions code reaches frame pc (reactorInstrs_tail run.stub 0)
        (by
          rw [code.initSym]; exact reactorInstrs_tail run.stub 1)
    refine
      ⟨steps + 2, entry, by omega, by
        show steps + 2 ≤ (reactorPrefix run.rootBytes).length + 2; omega, ?_, entered,
        world'.trans world,
        (Memory.readBytes_congr (mem := state.mem) fun i _ => bytes' _ (Nat.le_add_right _ _)).trans
          root,
        ?_⟩
    · rw [Backend.SelTarget.stepN_add, ran]; exact ran'
    · have := fits.root
      exact
        Backend.SelTarget.SpWithin.append (within.widen (Nat.le_refl _) (Nat.le_refl _)) ran
          (within'.widen (Nat.le_refl _) (by omega))
  stepEnters {run} assumptions code reaches state frame atLoop := by
    obtain ⟨entry, ran, entered, world, bytes, within⟩ :=
      reactor_enter assumptions code reaches frame (atLoop.trans (reactor_addr_loop code))
        (reactorInstrs_tail run.stub 3)
        (by
          rw [code.stepSym]; exact reactorInstrs_tail run.stub 4)
    exact
      ⟨2, entry, by omega, by
        show 2 + 1 ≤ 3; omega, ran, entered, world, bytes, within⟩
  stepReturns {run} assumptions code state frame atRet := by
    obtain ⟨-, -, below, -, root⟩ := reactor_stackFits assumptions code
    have stepped :=
      j_step (reactor_placed code frame.code) frame.running atRet (reactorInstrs_tail run.stub 5)
        (reactorInstrs_labelIndex run.stub)
    have spAt := spIn_of frame.sp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩
    let next : MachState :=
      { state with pc := codeAddr code.placement code.asm (loopIndex run.rootBytes) }
    have step' : target.step (run.env link) state = some next := stepped
    have ran : link.stepN (run.env link) 1 state = some next := by
      show (target.step (run.env link) state).bind some = _; rw [step']; rfl
    exact
      ⟨1, next, Nat.le_refl _, ran,
        ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl,
        rfl, Backend.SelTarget.SpWithin.one spAt stepped spAt⟩

end Millipede.RV64

namespace Millipede.Link

/-- **The headline theorem of RISC-V 64 Linux**: it is
`Compose.link_headline` for `RV64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
public theorem Compose.rv64_headline : Headline.Statement RV64.linux :=
  Compose.link_headline RV64.link_facts (fun h => reactorSim RV64.link_facts RV64.reactorRun h rfl)
    rfl

/-- **The machine's call of C on RISC-V 64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem Compose.rv64_ccall : Pending.CCall.Statement RV64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) (fun _ _ => rfl) rfl

end Millipede.Link
