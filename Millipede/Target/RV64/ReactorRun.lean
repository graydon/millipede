module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
public import Millipede.Target.RV64.LinkFacts
public import Millipede.Target.RV64.SelPatternsEnter

/-!
# The RISC-V reactor's run

`RV64.reactorRun` proves `ReactorRun RV64.link`: the run of the instructions of
`RV64.reactorInstrs` on the RISC-V machine model. The prologue sets every register to zero, pushes
a frame record with a null link, reserves the root and sets it to zero, and is a run of plain
instructions, whose steps `RunsIn.machine_exact` counts. The call of `init` or `step` puts the
root's address in `a0`, which is one step, and then calls, which is `ReactorCode.call_enters` of
`Link/ReactorCall.lean` for the target's `call_step`. The jump back to the loop is `j_step`.
`Compose.rv64_headline` is the headline theorem of RISC-V 64 Linux, `Compose.link_headline` for
`RV64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (Placement AsmOut inRange roundUp16)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt stepN)

@[simp] theorem link_regs : link.regs = MachState.get := rfl
@[simp] theorem link_mem (state : MachState) : link.mem state = state.mem := rfl
@[simp] theorem link_world (state : MachState) : link.world state = state.world := rfl
@[simp] theorem link_exitStatus (state : MachState) : link.exitStatus state = state.exitStatus := rfl
@[simp] theorem link_pc (state : MachState) : link.pc state = state.pc := rfl
@[simp] theorem link_sp : link.sp = .sp := rfl
@[simp] theorem link_retBytes : link.retBytes = 0 := rfl
@[simp] theorem link_undef (state : MachState) (addr : Nat) : link.undef state addr = false := rfl
@[simp] theorem link_reactorInstrs : link.reactorInstrs = reactorInstrs := rfl
@[simp] theorem link_stubStack : link.stubStack = reactorStack := rfl
@[simp] theorem link_stubSteps : link.stubSteps = reactorSteps := rfl

/-! ## Counted runs of plain code -/

/-- **A run of plain instructions that the placed bytes hold is a run of the machine of as many
steps as the piece has instructions**, between the addresses of its first instruction and of the
one after its last, keeping the stack pointer in bounds. -/
theorem RunsIn.machine_exact {env : target.Env} {placement : Placement}
    {instrs : List target.Instr} {asm : AsmOut} {low high : Nat} {piece : List target.Instr} {state final : target.State}
    (run : target.RunsIn low high piece state final) :
    ∀ {start : Nat}, PieceAt instrs piece start →
    target.Placed env placement instrs asm state.mem → state.exitStatus = none →
    target.stepN env piece.length (target.withPc state (codeAddr placement asm start)) =
        some (target.withPc final (codeAddr placement asm (start + piece.length))) ∧
      target.SpWithin env (target.withPc state (codeAddr placement asm start)) piece.length low
        high := by
  induction run with
  | nil state bound =>
    intro start _ _ _
    exact ⟨rfl, SpWithin.zero (bound.of_sp (by rw [laws.regs_withPc]))⟩
  | cons instr rest state middle final bound plain ran _ ih =>
    intro start at_ placed running
    have split := PieceAt.append (first := [instr]) at_
    have get : instrs[start]? = some instr := by simpa using split.1 0 (by simp)
    have stepped : target.step env (target.withPc state (codeAddr placement asm start)) =
        some (target.withPc middle (codeAddr placement asm (start + 1))) := by
      have := plain_step (env := env) (placement := placement) (asm := asm) (instrs := instrs)
        (state := target.withPc state (codeAddr placement asm start)) (pc := start)
        (after := target.withPc middle (codeAddr placement asm start)) (instr := instr)
        (by
          show target.Placed env placement instrs asm
            (target.mem (target.withPc state (codeAddr placement asm start)))
          rw [laws.mem_withPc]; exact placed)
        ((laws.exitStatus_withPc state (codeAddr placement asm start)).trans running)
        (laws.pc_withPc state (codeAddr placement asm start)) get plain (by rw [laws.exec_withPc _ _ _ plain, ran]; rfl)
      simpa [target] using this
    have placed' : target.Placed env placement instrs asm middle.mem :=
      placed.of_kept (laws.exec_kept _ _ _ ran)
    obtain ⟨hrest, hwithin⟩ := ih (start := start + 1) (by simpa using split.2) placed'
      ((laws.exec_exitStatus _ _ _ ran).trans running)
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, stepN, stepped, Option.bind_some]
      rw [show start + (rest.length + 1) = start + 1 + rest.length by omega]
      exact hrest
    · intro k reached hk hreach
      cases k with
      | zero =>
        simp only [stepN, Option.some.injEq] at hreach
        subst hreach
        exact bound.of_sp (by rw [laws.regs_withPc])
      | succ j =>
        simp only [stepN, stepped, Option.bind_some] at hreach
        exact hwithin j reached (by simp at hk; omega) hreach

/-! ## The prologue's pieces -/

/-- **Setting registers to zero** with `addi r, zero, 0` writes those registers and no other. -/
theorem zeroRegs_runs (regs : List Reg) (notSp : Reg.sp ∉ regs) :
    ∀ state : MachState, ∃ next, Runs (regs.map fun r => .imm .addi r .zero 0) regs [] state next ∧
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
    by_cases member : r' ∈ rest <;> by_cases hz : r' = .zero <;> by_cases same : r' = r <;>
      simp_all [ImmOp.eval]

/-- **Stores of zero** of `width` bytes at `sp + start + width * i` for `i < count` write the
bytes they cover and nothing else but `t4`, where they may be written. -/
theorem zeroStores_runs {rsp : BitVec 64} (width : Flat.Width) (start : Nat) :
    ∀ (count : Nat) (state : MachState), state.get .sp = some rsp →
      rsp.toNat + start + width.bytes * count < 2 ^ 64 →
      state.mem.writable (rsp.toNat + start) (width.bytes * count) = true →
      ∃ next words, Runs (zeroStores width start count) [.t4] words state next ∧
        ∀ a, next.mem.bytes a = if rsp.toNat + start ≤ a ∧ a < rsp.toNat + start + width.bytes * count
          then 0 else state.mem.bytes a
  | 0, state, _, _, _ => ⟨state, [], .nil state, fun a => by
    rw [ite_eq_right_iff.mpr (by omega)]⟩
  | count + 1, state, held, fits, writable => by
    obtain ⟨middle, words, run, bytes⟩ := zeroStores_runs width start count state held
      (by rw [Nat.mul_succ] at fits; omega)
      (Backend.SelTarget.writable_sub writable (by omega) (by rw [Nat.mul_succ]; omega))
    have heldMiddle : middle.get .sp = some rsp := by rw [run.get (by simp)]; exact held
    have byteFits : rsp.toNat + (start + width.bytes * count) < 2 ^ 64 := by
      rw [Nat.mul_succ] at fits; omega
    have addr : (rsp + BitVec.ofNat 64 (start + width.bytes * count)).toNat =
        rsp.toNat + (start + width.bytes * count) := Backend.SelTarget.wordAt_addr rsp byteFits
    have writableMiddle : middle.mem.writable (rsp.toNat + (start + width.bytes * count))
        width.bytes = true := by
      have := Backend.SelTarget.writable_sub writable (at_ := rsp.toNat + (start + width.bytes * count))
        (size := width.bytes) (by omega) (by rw [Nat.mul_succ]; omega)
      rwa [(Backend.SelTarget.access_of_regions (mem := state.mem) (mem' := middle.mem)
        run.writes.regions _ _).2]
    obtain ⟨stored, store, mem⟩ := storeAt_runs (width := width) (base := .sp) (src := .zero)
      (value := 0) (by decide) (by decide) heldMiddle (by simp) (start + width.bytes * count)
      (by rw [addr]; exact writableMiddle)
    refine ⟨stored, words ++ [(rsp + BitVec.ofNat 64 (start + width.bytes * count)).toNat], ?_,
      fun a => ?_⟩
    · rw [zeroStores, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (run.append store).mono (by simp) (by simp)
    rw [mem, addr, Backend.SelTarget.writeNat_bytes, bytes a]
    have zero : (0 : BitVec 64).toNat = 0 := rfl
    have byteZero : UInt8.ofNat 0 = 0 := rfl
    simp only [zero, Nat.zero_div, byteZero, Nat.mul_succ]
    repeat' split
    all_goals first | rfl | omega

/-- An address and a small offset add up, without wrapping. -/
theorem addr_add {a k : Nat} (fits : a + k < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofInt 64 (k : Int)).toNat = a + k := by
  simp only [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The frame record is pushed**: `sp` moves down by 16 bytes, and `s0` and `ra` are stored at
the bottom of the record, `s0` pointed at its top. -/
theorem pushRecord_runs {state : MachState} {T low high : Nat}
    (sp : state.get .sp = some (BitVec.ofNat 64 T)) (fits : 16 ≤ T ∧ T < 2 ^ 63)
    (bounds : low ≤ T - 16 ∧ T ≤ high) (s0 : (state.get .s0).isSome) (ra : (state.get .ra).isSome)
    (writable : state.mem.writable (T - 16) 16 = true) :
    ∃ next words, target.RunsIn low high pushRecord state next ∧
      target.Writes [.sp, .t4, .s0] words state next ∧
      next.get .sp = some (BitVec.ofNat 64 (T - 16)) := by
  obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp s0
  obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp ra
  have sp' : state.get .sp = some (BitVec.ofNat 64 (if true = true then (T - 16) + 16 else T - 16)) := by
    simpa [show T - 16 + 16 = T by omega] using sp
  obtain ⟨down, runDown, writesDown, spDown⟩ := moveSp_runs (down := true) (low := T - 16)
    (bytes := 16) (by omega) sp'
  simp only [ite_true] at spDown
  have regsDown : ∀ r, r ≠ .sp → r ≠ .t4 → down.get r = state.get r :=
    fun r h h' => writesDown.regs r (show r ∉ ([Reg.sp, Reg.t4] : List Reg) by simp [h, h'])
  have memDown : down.mem = state.mem := writesDown.mem_eq
  have boundDown : target.SpIn low high down :=
    spIn_of spDown (by omega) ⟨by omega, by omega⟩
  have addr0 : (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat = T - 16 := by
    have := addr_add (a := T - 16) (k := 0) (by omega); simpa using this
  have addr8 : (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat = T - 8 := by
    have := addr_add (a := T - 16) (k := 8) (by omega); rw [show T - 16 + 8 = T - 8 by omega] at this
    simpa using this
  have writable0 : down.mem.writable (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat 8 = true := by
    rw [addr0, memDown]
    exact Backend.SelTarget.writable_sub writable (by omega) (by omega)
  obtain ⟨n0, store0⟩ : ∃ n0, Runs [.store .w8 .s0 .sp 0] [] [(BitVec.ofNat 64 (T - 16) +
      BitVec.ofInt 64 0).toNat] down n0 :=
    ⟨_, Runs.store (width := .w8) (src := .s0) (base := .sp) (offset := 0) (value := v0)
      (by rw [regsDown _ (by decide) (by decide)]; exact h0) spDown writable0⟩
  have regs0 : ∀ r, n0.get r = down.get r := fun r => store0.writes.regs r (fun h => nomatch h)
  have writable8 : n0.mem.writable (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat 8 = true := by
    rw [(Backend.SelTarget.access_of_regions (mem := down.mem) (mem' := n0.mem) store0.writes.regions
      _ _).2, addr8, memDown]
    exact Backend.SelTarget.writable_sub writable (by omega) (by omega)
  obtain ⟨n1, store1⟩ : ∃ n1, Runs [.store .w8 .ra .sp 8] [] [(BitVec.ofNat 64 (T - 16) +
      BitVec.ofInt 64 8).toNat] n0 n1 :=
    ⟨_, Runs.store (width := .w8) (src := .ra) (base := .sp) (offset := 8) (value := v1)
      (by rw [regs0, regsDown _ (by decide) (by decide)]; exact h1) (by rw [regs0]; exact spDown)
      writable8⟩
  have regs1 : ∀ r, n1.get r = down.get r := fun r => (store1.writes.regs r (fun h => nomatch h)).trans (regs0 r)
  obtain ⟨n2, store2⟩ : ∃ n2, Runs [.imm .addi .s0 .sp 16] [.s0] [] n1 n2 :=
    ⟨_, Runs.imm (op := .addi) (dst := .s0) (src := .sp) (imm := 16) (by rw [regs1]; exact spDown)
      (by decide)⟩
  have bound0 : target.SpIn low high n0 := boundDown.of_sp (by exact regs0 .sp)
  have bound1 : target.SpIn low high n1 := boundDown.of_sp (by exact regs1 .sp)
  have regs2 : n2.get .sp = down.get .sp :=
    (store2.writes.regs .sp (show Reg.sp ∉ ([Reg.s0] : List Reg) by decide)).trans (regs1 .sp)
  have push : pushRecord = moveSp true 16 ++ ([.store .w8 .s0 .sp 0] ++ [.store .w8 .ra .sp 8] ++
      [.imm .addi .s0 .sp 16]) := rfl
  refine ⟨n2, [(BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 0).toNat,
      (BitVec.ofNat 64 (T - 16) + BitVec.ofInt 64 8).toNat], ?_,
    (((writesDown.trans store0.writes).trans store1.writes).trans store2.writes).mono
      (by decide) (by simp),
    by rw [regs2]; exact spDown⟩
  rw [push]
  exact (runDown.widen bounds.1 (by omega)).append ((store0.straight.runsIn boundDown).append
    ((store1.straight.runsIn bound0).append (store2.straight.runsIn bound1)))

/-- **The reactor's prologue runs** from a state whose registers but `sp` are undefined: it sets
every register to zero, pushes the frame record, moves `sp` to the root and zeroes the root's
bytes. The run keeps `sp` between the root and the top of the stack, and the registers a call
keeps hold values at its end. -/
theorem prologue_state {start : MachState} {T stackLow rb : Nat}
    (sp : start.get .sp = some (BitVec.ofNat 64 T)) (frame : stackLow + reactorStack rb ≤ T)
    (below : T ≤ 2 ^ 47) (writable : start.mem.writable stackLow (T - stackLow) = true) :
    ∃ final regs words, target.RunsIn (T - reactorStack rb) T (reactorPrefix rb) start final ∧
      target.Writes regs words start final ∧
      final.get .sp = some (BitVec.ofNat 64 (T - reactorStack rb)) ∧
      (∀ r ∈ target.keptRegs, (final.get r).isSome) ∧
      final.mem.readBytes (T - reactorStack rb) rb = List.replicate rb 0 := by
  have stack : reactorStack rb = 16 + roundUp16 rb := rfl
  have roundUp : rb ≤ roundUp16 rb ∧ roundUp16 rb < rb + 16 := by simp only [roundUp16]; omega
  let low := T - reactorStack rb
  have lowNat : (BitVec.ofNat 64 low).toNat = low := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  -- every register but `sp` is set to zero
  obtain ⟨zeroed, runZ, getZ⟩ := zeroRegs_runs zeroedRegs (by decide) start
  have zeros : ∀ r, r ∈ zeroedRegs → zeroed.get r = some 0 := fun r h => by
    have notZero : r ≠ .zero := by rintro rfl; revert h; decide
    simp [getZ r, h, notZero]
  have spZ : zeroed.get .sp = some (BitVec.ofNat 64 T) := by
    have : Reg.sp ∉ zeroedRegs := by decide
    simpa [getZ, this] using sp
  have memZ : zeroed.mem = start.mem := runZ.writes.mem_eq
  -- the frame record is pushed
  obtain ⟨pushed, wordsPush, runPush, writesPush, spPush⟩ := pushRecord_runs (state := zeroed)
    (T := T) (low := low) (high := T) spZ ⟨by omega, by omega⟩ ⟨by omega, Nat.le_refl _⟩
    (by rw [zeros _ (by decide)]; rfl) (by rw [zeros _ (by decide)]; rfl)
    (by rw [memZ]; exact Backend.SelTarget.writable_sub writable (by omega) (by omega))
  -- the stack pointer moves to the root
  have spPush' : pushed.get .sp = some (BitVec.ofNat 64
      (if true = true then low + roundUp16 rb else low)) := by
    simpa [show low + roundUp16 rb = T - 16 by omega] using spPush
  obtain ⟨moved, runMove, writesMove, spMove⟩ := moveSp_runs (down := true) (low := low)
    (bytes := roundUp16 rb) (by omega) spPush'
  simp only [ite_true] at spMove
  -- the root is set to zero, words and then bytes
  have regionsMoved : moved.mem.regions = start.mem.regions := by
    have := ((runZ.writes.trans writesPush).trans writesMove).regions
    exact this
  have writableMoved : moved.mem.writable stackLow (T - stackLow) = true := by
    rwa [(Backend.SelTarget.access_of_regions (mem := start.mem) (mem' := moved.mem) regionsMoved
      _ _).2]
  have w8 : Flat.Width.w8.bytes = 8 := rfl
  have w1 : Flat.Width.w1.bytes = 1 := rfl
  obtain ⟨wordsEnd, ws1, wordsRun, wordsBytes⟩ := zeroStores_runs (rsp := BitVec.ofNat 64 low) .w8 0
    (rb / 8) moved spMove (by rw [lowNat, w8]; omega)
    (by rw [lowNat, w8]; exact Backend.SelTarget.writable_sub writableMoved (by omega) (by omega))
  have spWords : wordsEnd.get .sp = some (BitVec.ofNat 64 low) := by
    rw [wordsRun.get (show Reg.sp ∉ ([Reg.t4] : List Reg) by decide)]; exact spMove
  have writableWords : wordsEnd.mem.writable stackLow (T - stackLow) = true := by
    rwa [(Backend.SelTarget.access_of_regions (mem := moved.mem) (mem' := wordsEnd.mem)
      wordsRun.writes.regions _ _).2]
  obtain ⟨bytesEnd, ws2, bytesRun, bytesBytes⟩ := zeroStores_runs (rsp := BitVec.ofNat 64 low) .w1
    (8 * (rb / 8)) (rb % 8) wordsEnd spWords (by rw [lowNat, w1]; omega)
    (by rw [lowNat, w1]; exact Backend.SelTarget.writable_sub writableWords (by omega) (by omega))
  have spBytes : bytesEnd.get .sp = some (BitVec.ofNat 64 low) := by
    rw [bytesRun.get (show Reg.sp ∉ ([Reg.t4] : List Reg) by decide)]; exact spWords
  -- the whole run
  have boundStart : target.SpIn low T start := spIn_of sp (by omega) ⟨by omega, Nat.le_refl _⟩
  have boundMoved : target.SpIn low T moved := spIn_of spMove (by omega) ⟨Nat.le_refl _, by omega⟩
  have boundWords : target.SpIn low T wordsEnd :=
    boundMoved.of_sp (by exact wordsRun.straight.sp)
  refine ⟨bytesEnd, _, _, ?_, ((((runZ.writes.trans writesPush).trans writesMove).trans
    wordsRun.writes).trans bytesRun.writes), spBytes, ?_, ?_⟩
  · show target.RunsIn low T (((zeroedRegs.map fun r => Instr.imm .addi r .zero 0) ++ pushRecord ++
      moveSp true (roundUp16 rb)) ++ (zeroStores .w8 0 (rb / 8) ++
        zeroStores .w1 (8 * (rb / 8)) (rb % 8))) start bytesEnd
    exact (((runZ.straight.runsIn boundStart).append runPush).append
      (runMove.widen (Nat.le_refl _) (by omega))).append
      ((wordsRun.straight.runsIn boundMoved).append (bytesRun.straight.runsIn boundWords))
  · intro r member
    have inZeroed : r ∈ zeroedRegs := by
      have : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ∈ zeroedRegs := by decide
      exact this r member
    have defZeroed : (zeroed.get r).isSome := by rw [zeros r inZeroed]; rfl
    exact ((((writesPush.trans writesMove).trans wordsRun.writes).trans bytesRun.writes).defRegs r
      defZeroed)
  · apply List.ext_getElem (by simp [Memory.readBytes])
    intro i lt _
    have within : i < rb := by simpa [Memory.readBytes] using lt
    have split8 := Nat.div_add_mod rb 8
    simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [bytesBytes, wordsBytes, lowNat, w8, w1]
    repeat' split
    all_goals first | rfl | omega

/-! ## The reactor's code on the machine -/

/-- The index of the `addi` that puts the root's address in `a0` before the call of `init`. -/
abbrev initIndex (rootBytes : Nat) : Nat := (reactorPrefix rootBytes).length

/-- The index of the loop's label. -/
abbrev loopIndex (rootBytes : Nat) : Nat := initIndex rootBytes + 2

/-- The reactor's instructions from the `addi` before the call of `init` on. -/
theorem reactorInstrs_tail (stub : ReactorStub) (k : Nat) :
    (reactorInstrs stub)[initIndex stub.rootBytes + k]? =
      ([.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step,
        .j 0] : List Instr)[k]? := by
  simp only [reactorInstrs, initIndex]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The reactor's prefix is where the instructions say. -/
theorem reactorInstrs_pieceAt (stub : ReactorStub) :
    PieceAt (reactorInstrs stub) (reactorPrefix stub.rootBytes) 0 := fun i lt => by
  simp only [reactorInstrs, Nat.zero_add]
  rw [List.getElem?_append_left lt]
  simp

/-- The reactor's prefix defines no label. -/
theorem reactorPrefix_noLabel (rootBytes : Nat) : NoLabel (reactorPrefix rootBytes) := by
  have zero : NoLabel (zeroedRegs.map fun r => Instr.imm .addi r .zero 0) := by
    intro instr member l
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp member
    simp
  unfold reactorPrefix zeroRoot zeroStores pushRecord
  simp [zero]

/-- A label's index is that of the first label it names. -/
theorem labelIndex_eq {instrs : List target.Instr} {l k : Nat} (get : instrs[k]? = some (.label l))
    (before : ∀ (j : Nat) (h : j < instrs.length), j < k → ∀ instr, instrs[j] = instr →
      ∀ l', target.ctl instr ≠ .label l') :
    target.labelIndex instrs l = some k := by
  unfold Backend.SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  obtain ⟨length, isLabel⟩ := List.getElem?_eq_some_iff.mp get
  refine ⟨length, by rw [isLabel]; simp [target], fun j lt => ?_⟩
  have := before j (by omega) lt _ rfl
  cases hctl : target.ctl instrs[j] with
  | label l' => exact absurd hctl (this l')
  | _ => simp

/-- The loop's label is the first label of the reactor. -/
theorem reactorInstrs_labelIndex (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some (loopIndex stub.rootBytes) := by
  refine labelIndex_eq (reactorInstrs_tail stub 2) fun j length lt (instr : Instr) is l' => ?_
  have found : (reactorInstrs stub)[j]? = some instr := by rw [← is]; exact List.getElem?_eq_getElem length
  by_cases inPrefix : j < (reactorPrefix stub.rootBytes).length
  · have get : (reactorInstrs stub)[j]? = (reactorPrefix stub.rootBytes)[j]? := by
      simp only [reactorInstrs]; exact List.getElem?_append_left inPrefix
    rw [get] at found
    exact fun hctl => (reactorPrefix_noLabel _).noLabels _ (List.mem_of_getElem? found) l' hctl
  · have get := reactorInstrs_tail stub (j - (reactorPrefix stub.rootBytes).length)
    rw [show initIndex stub.rootBytes + (j - (reactorPrefix stub.rootBytes).length) = j by
      simp only [initIndex]; omega, found] at get
    simp only [loopIndex, initIndex] at lt
    have : j - (reactorPrefix stub.rootBytes).length = 0 ∨
        j - (reactorPrefix stub.rootBytes).length = 1 := by omega
    rcases this with same | same <;> rw [same] at get <;> simp at get <;> subst get <;>
      simp [target]

/-! ## The reactor's code placed -/

open Millipede.Link

section Placed

variable {run : HeadlineRun}

/-- The reactor's code is placed in any memory that holds the program's code. -/
theorem reactor_placed (code : ReactorCode link run) {mem : Memory}
    (codeIn : link.CodeIn (run.env link) mem code.placement.code) :
    target.Placed (run.env link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The stack the loader gives and the reactor's frame lie as `StackFits` says. -/
theorem reactor_stackFits (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    StackFits link run := by
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
  have fits := code.initCode.fits
  refine ⟨sized, ?_, below, ?_, ?_⟩ <;>
    simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow, reactorStack,
      roundUp16] at * <;> omega

/-- The root's address is a multiple of 16, since the top of the stack and the reactor's frame
are. -/
theorem reactor_aligned (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    run.rootAddr link % 16 = 0 := by
  obtain ⟨aligned, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
  have fits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, reactorStack, roundUp16] at *
  omega

/-- The loop's label takes no bytes, so it sits where the `addi` after it does. -/
theorem reactor_addr_loop (code : ReactorCode link run) :
    codeAddr code.placement code.asm (loopIndex run.rootBytes) =
      codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) := by
  have label : (reactorInstrs run.stub)[loopIndex run.rootBytes]? = some (.label 0) :=
    reactorInstrs_tail run.stub 2
  have := Backend.FixedAsm.codeAddr_succ (asm := fixedAsm (asmLong (reactorInstrs run.stub)))
    code.assembled label code.placement
  rw [this]
  simp [fixedAsm]

end Placed

section Calls

variable {run : HeadlineRun}

/-- A state with `a0` set holds the value in `a0`. -/
theorem get_setA0_self (state : MachState) (value pc : BitVec 64) :
    ({ state.setReg .a0 value with pc } : MachState).get .a0 = some value := by
  simp [MachState.get, MachState.setReg]

/-- A state with `a0` set keeps the other registers. -/
theorem get_setA0_of_ne (state : MachState) (value pc : BitVec 64) {r : Reg} (h : r ≠ .a0) :
    ({ state.setReg .a0 value with pc } : MachState).get r = state.get r := by
  simp [MachState.get, MachState.setReg, h]

/-- Putting the root's address in `a0` keeps the reactor's frame. -/
theorem inFrame_setA0 {code : ReactorCode link run} {state : MachState}
    (frame : code.InFrame state) (value : BitVec 64) (pc : BitVec 64) :
    code.InFrame { state.setReg .a0 value with pc } := by
  have notKept : ∀ r ∈ link.keptRegs, r ≠ Reg.a0 := by
    have : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ≠ Reg.a0 := by decide
    exact this
  refine ⟨?_, ?_, fun r member => ?_, ?_, fun _ => rfl, ?_⟩
  · simpa using frame.running
  · exact (get_setA0_of_ne state value pc (r := .sp) (by decide)).trans
      (show state.get .sp = _ from frame.sp)
  · have := frame.kept r member
    have same := get_setA0_of_ne state value pc (notKept r member)
    show (({ state.setReg .a0 value with pc } : MachState).get r).isSome = true
    rw [same]; exact this
  · simpa using frame.stack
  · simpa using frame.code

/-- **The reactor's `addi` and call enter the callee.** From a state in the reactor's frame at the
`addi` that puts the root's address in `a0`, the `addi` and the call after it, two steps, enter the
callee under the C convention with the root's address as the one argument word. -/
theorem reactor_enter (assumptions : run.Assumptions link.target) (code : ReactorCode link run)
    {callee : Callee} (reaches : code.CallReaches callee) {state : MachState}
    (frame : code.InFrame state) {pc : Nat}
    (atA : state.pc = codeAddr code.placement code.asm pc)
    (getA : (reactorInstrs run.stub)[pc]? = some (.imm .addi .a0 .sp 0))
    (getCall : (reactorInstrs run.stub)[pc + 1]? = some (.call callee.sym)) :
    ∃ entry, link.stepN (run.env link) 2 state = some entry ∧
      code.Entered callee (codeAddr code.placement code.asm (pc + 2)) entry ∧
      entry.world = state.world ∧
      (∀ a, run.rootAddr link ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
      link.SpWithin (run.env link) state 2 (run.rootAddr link) (run.rootAddr link) := by
  have fits := reactor_stackFits assumptions code
  have placed := reactor_placed code frame.code
  have sp : state.get .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  have value : ImmOp.eval .addi (BitVec.ofNat 64 (run.rootAddr link)) 0 =
      BitVec.ofNat 64 (run.rootAddr link) := by simp [ImmOp.eval]
  have exec : target.exec state (.imm .addi .a0 .sp 0) = some (state.setReg .a0
      (ImmOp.eval .addi (BitVec.ofNat 64 (run.rootAddr link)) 0)) := by
    exact Runs.execBasic_imm sp
  have stepA := plain_step placed frame.running atA getA rfl exec
  let mid : MachState :=
    { state.setReg .a0 (ImmOp.eval .addi (BitVec.ofNat 64 (run.rootAddr link)) 0) with
      pc := codeAddr code.placement code.asm (pc + 1) }
  have frameMid : code.InFrame mid := inFrame_setA0 frame _ _
  obtain ⟨entry, stepped, entered, world, bytes, within⟩ := ReactorCode.call_enters (L := link) laws
    patterns code fits reaches (reactor_aligned assumptions code) (by decide) frameMid rfl
    getCall ⟨.a0, rfl, by
      show mid.get .a0 = _
      rw [get_setA0_self, value]⟩
  have stepA' : target.step (run.env link) state = some mid := stepA
  have stepped' : target.step (run.env link) mid = some entry := stepped
  have ran1 : link.stepN (run.env link) 1 state = some mid := by
    show (target.step (run.env link) state).bind (fun s => some s) = _
    rw [stepA']; rfl
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
    obtain ⟨-, -, below, -, root⟩ := fits
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have spState : link.SpIn (run.rootAddr link) (run.rootAddr link) state :=
    ⟨_, frame.sp, by rw [rootNat]; exact Nat.le_refl _, by rw [rootNat]; exact Nat.le_refl _⟩
  have spMid : link.SpIn (run.rootAddr link) (run.rootAddr link) mid :=
    ⟨_, frameMid.sp, by rw [rootNat]; exact Nat.le_refl _, by rw [rootNat]; exact Nat.le_refl _⟩
  refine ⟨entry, ?_, entered, world, bytes, ?_⟩
  · show (target.step (run.env link) state).bind (link.stepN (run.env link) 1) = _
    rw [stepA']
    show (target.step (run.env link) mid).bind (fun s => some s) = _
    rw [stepped']; rfl
  · refine Backend.SelTarget.SpWithin.append (first := 1) (second := 1) (middle := mid)
      (fun k reached hk ran => ?_) ran1 within
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp only [Backend.SelTarget.stepN] at ran
      exact (Option.some.inj ran) ▸ spState
    · exact (Option.some.inj (ran1.symm.trans ran)) ▸ spMid

end Calls

section Prologue

variable {run : HeadlineRun}

/-- **The reactor's prologue runs on the machine.** From the state Linux starts the program in, at
most as many steps as the prologue has instructions reach a state in the reactor's frame at the
`addi` before the call of `init`, with no event and the root's bytes zero, keeping the stack
pointer between the root and the top of the stack. -/
theorem reactor_prologue (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    ∃ (steps : Nat) (state : MachState), steps ≤ (reactorPrefix run.rootBytes).length ∧
      link.stepN (run.env link) steps (link.start run.loaded) = some state ∧ code.InFrame state ∧
      state.pc = codeAddr code.placement code.asm (initIndex run.rootBytes) ∧ state.world = [] ∧
      state.mem.readBytes (run.rootAddr link) run.rootBytes = List.replicate run.rootBytes 0 ∧
      link.SpWithin (run.env link) (link.start run.loaded) steps (run.rootAddr link)
        run.config.stackTop := by
  obtain ⟨aligned, sized, ⟨low, below⟩, pointer, writable⟩ :=
    load_stack (L := link) assumptions.loads
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  let start : MachState := startState run.loaded
  have sp : start.get .sp = some (BitVec.ofNat 64 run.config.stackTop) := by
    simp [start, MachState.get, startState, pointer]
  have writableStart : start.mem.writable (run.config.stackTop - run.config.stackSize)
      (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true := by
    show run.loaded.memory.writable _ _ = true
    rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
      run.config.stackSize by omega]
    exact writable
  obtain ⟨final, regs, words, runPrefix, writes, spFinal, kept, root⟩ :=
    prologue_state (start := start) (T := run.config.stackTop)
      (stackLow := run.config.stackTop - run.config.stackSize) (rb := run.rootBytes) sp
      (by omega) below writableStart
  have placed := reactor_placed code (mem := start.mem) code.codeIn
  obtain ⟨ran, within⟩ := RunsIn.machine_exact (env := run.env link) (placement := code.placement)
    (instrs := reactorInstrs run.stub) (asm := code.asm) runPrefix (start := 0)
    (reactorInstrs_pieceAt run.stub) placed rfl
  have atStart : target.withPc start (codeAddr code.placement code.asm 0) = start := by
    rw [code.start]; exact laws.withPc_pc start
  rw [atStart] at ran within
  rw [Nat.zero_add] at ran
  refine ⟨_, target.withPc final (codeAddr code.placement code.asm (reactorPrefix run.rootBytes).length),
    Nat.le_refl _, ran, ?_, laws.pc_withPc final _, ?_, ?_, within⟩
  · refine ⟨?_, ?_, fun r member => ?_, ?_, fun _ => rfl, ?_⟩
    · exact writes.exitStatus
    · exact spFinal
    · exact kept r member
    · have regions : final.mem.regions = start.mem.regions := writes.regions
      show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
      rw [(Backend.SelTarget.access_of_regions (mem := start.mem) (mem' := final.mem) regions
        _ _).2]
      exact writableStart
    · exact code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN laws _ ran)
  · exact writes.world
  · exact root

end Prologue

/-! ## The reactor's runs -/

/-- **RISC-V runs its own reactor.** The prologue is `reactor_prologue`, the `addi` of the root's
address and the call of `init` or `step` are `reactor_enter`, and the jump back to the loop's label
is one step, `j_step`. -/
def reactorRun : ReactorRun link where
  loopAddr {run} code := codeAddr code.placement code.asm (loopIndex run.rootBytes)
  stepRet {run} code := codeAddr code.placement code.asm (loopIndex run.rootBytes + 3)
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by simp only [reactorStack, roundUp16]; omega
  start {run} assumptions := by
    obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
    exact ⟨rfl, rfl, by show (startState run.loaded).get .sp = _; simp [MachState.get, startState, pointer]⟩
  initEnters {run} assumptions code reaches := by
    have fits := reactor_stackFits assumptions code
    obtain ⟨steps, state, fewer, ran, frame, pc, world, root, within⟩ :=
      reactor_prologue assumptions code
    have getA : (reactorInstrs run.stub)[initIndex run.rootBytes]? = some (.imm .addi .a0 .sp 0) :=
      reactorInstrs_tail run.stub 0
    have getCall : (reactorInstrs run.stub)[initIndex run.rootBytes + 1]? =
        some (.call code.init.sym) := by
      rw [code.initSym]; exact reactorInstrs_tail run.stub 1
    obtain ⟨entry, ran', entered, world', bytes', within'⟩ :=
      reactor_enter assumptions code reaches frame pc getA getCall
    refine ⟨steps + 2, entry, by omega, ?_, ?_, entered, world'.trans world, ?_, ?_⟩
    · show steps + 2 ≤ (reactorPrefix run.rootBytes).length + 2
      omega
    · rw [Backend.SelTarget.stepN_add, ran]; exact ran'
    · exact (Memory.readBytes_congr (mem := state.mem) fun i _ => bytes' _ (Nat.le_add_right _ _)).trans
        root
    · have root := fits.root
      exact Backend.SelTarget.SpWithin.append (within.widen (Nat.le_refl _) (Nat.le_refl _)) ran
        (within'.widen (Nat.le_refl _) (by omega))
  stepEnters {run} assumptions code reaches := by
    intro state frame atLoop
    have getA : (reactorInstrs run.stub)[loopIndex run.rootBytes + 1]? =
        some (.imm .addi .a0 .sp 0) := reactorInstrs_tail run.stub 3
    have getCall : (reactorInstrs run.stub)[loopIndex run.rootBytes + 1 + 1]? =
        some (.call code.step.sym) := by
      rw [code.stepSym]; exact reactorInstrs_tail run.stub 4
    obtain ⟨entry, ran, entered, world, bytes, within⟩ := reactor_enter assumptions code reaches
      frame (atLoop.trans (reactor_addr_loop code)) getA getCall
    exact ⟨2, entry, by omega, by show 2 + 1 ≤ 3; omega, ran, entered, world, bytes, within⟩
  stepReturns {run} assumptions code := by
    intro state frame atRet
    have fits := reactor_stackFits assumptions code
    have getJump : (reactorInstrs run.stub)[loopIndex run.rootBytes + 3]? = some (.j 0) :=
      reactorInstrs_tail run.stub 5
    have placed := reactor_placed code frame.code
    have stepped := j_step placed frame.running atRet getJump (reactorInstrs_labelIndex run.stub)
    have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
      obtain ⟨-, -, below, -, root⟩ := fits
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have spAt : link.SpIn (run.rootAddr link) (run.rootAddr link) state :=
      ⟨_, frame.sp, by rw [rootNat]; exact Nat.le_refl _, by rw [rootNat]; exact Nat.le_refl _⟩
    let next : MachState := { state with pc := codeAddr code.placement code.asm (loopIndex run.rootBytes) }
    have step' : target.step (run.env link) state = some next := stepped
    have ran : link.stepN (run.env link) 1 state = some next := by
      show (target.step (run.env link) state).bind (fun s => some s) = _
      rw [step']; rfl
    refine ⟨1, next, Nat.le_refl _, ran, ⟨frame.running, frame.sp, frame.kept, frame.stack,
      frame.defined, frame.code⟩, rfl, rfl, rfl, ?_⟩
    intro k reached hk hrun
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp only [Backend.SelTarget.stepN] at hrun
      exact (Option.some.inj hrun) ▸ spAt
    · exact (Option.some.inj (ran.symm.trans hrun)) ▸ (show link.SpIn _ _ next from spAt)

end Millipede.RV64

namespace Millipede.Link

/-- **The headline theorem of RISC-V 64 Linux**, from the claims of the passes: it is
`Compose.link_headline` for `RV64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
theorem Compose.rv64_headline (claims : PassClaims RV64.link) : Headline.Statement RV64.linux :=
  Compose.link_headline RV64.link_facts claims (reactorSim RV64.link_facts RV64.reactorRun)

/-- **The machine's call of C on RISC-V 64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
theorem Compose.rv64_ccall : Pending.CCall.Statement RV64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) fun _ _ => rfl

end Millipede.Link
