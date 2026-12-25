module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Backend.SelCount
public import Millipede.Target.RV.LinkFacts
public import Millipede.Target.RV.SelPatternsEnter

/-!
# Shared RISC-V reactor run

`prologue_state_of` and `reactorRun_of` prove `ReactorRun` once for any RISC-V `LawsSpec`.
-/

namespace Millipede.RV

open Millipede.Backend (Placement AsmOut inRange roundUp16)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt stepN)
open Millipede.Link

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
private theorem zeroRegs_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (regs : List Reg) (notSp : Reg.sp ∉ regs) :
    ∀ state : MachState xlen,
      ∃ next,
        Runs spec (regs.map fun r => .imm .addi r .zero 0) regs [] state next ∧
          ∀ r, next.get r = if r ∈ regs ∧ r ≠ .zero then some 0 else state.get r := by
  induction regs with
  | nil => exact fun state => ⟨state, .nil state, by simp⟩
  | cons r rest ih =>
    intro state
    have notSpRest : Reg.sp ∉ rest := fun h => notSp (List.mem_cons_of_mem _ h)
    have head :
        Runs spec [.imm .addi r .zero 0] [r] [] state
          (state.setReg r (ImmOp.eval xlen .addi 0 0)) :=
      Runs.imm (spec := spec) (by simp) (fun h => notSp (h ▸ List.mem_cons_self))
    obtain ⟨next, run, regsOf⟩ := ih notSpRest (state.setReg r (ImmOp.eval xlen .addi 0 0))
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
private theorem zeroStores_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {rsp : BitVec xlen} (width : W) (start : Nat) :
    ∀ (count : Nat) (state : MachState xlen),
      state.get .sp = some rsp →
        rsp.toNat + start + spec.wBytes width * count < 2 ^ xlen →
        state.mem.writable (rsp.toNat + start) (spec.wBytes width * count) = true →
        ∃ next words,
          Runs spec (zeroStoresWith xlen spec.nDigits spec.wBytes width start count) [.t4] words
              state next ∧
            ∀ a,
              next.mem.bytes a =
                if rsp.toNat + start ≤ a ∧ a < rsp.toNat + start + spec.wBytes width * count then 0
                else state.mem.bytes a
  | 0, state, _, _, _ =>
    ⟨state, [], .nil state, fun a => by
      rw [Nat.mul_zero, Nat.add_zero]
      split <;>
        first
        | omega
        | rfl⟩
  | count + 1, state, held, fits, writable => by
    have fitsC : rsp.toNat + start + spec.wBytes width * count < 2 ^ xlen := by
      rw [Nat.mul_succ] at fits; omega
    obtain ⟨middle, words, run, bytes⟩ :=
      zeroStores_runs spec width start count state held fitsC
        (Backend.SelTarget.writable_sub writable (by omega)
          (by rw [Nat.mul_succ]; omega))
    have heldM : middle.get .sp = some rsp := by
      rw [run.get (by simp)]; exact held
    have addr :
      (rsp + BitVec.ofNat xlen (start + spec.wBytes width * count)).toNat =
        rsp.toNat + (start + spec.wBytes width * count) :=
      Backend.SelTarget.wordAt_addr rsp (by omega)
    obtain ⟨stored, store, mem⟩ :=
      storeAt_runs (spec := spec) (width := width) (base := .sp) (src := .zero) (value := 0)
        (by decide) (by decide) heldM (by simp) (start + spec.wBytes width * count)
        (by
          rw [addr]
          exact
            writable_of_regions run.writes.regions
              (Backend.SelTarget.writable_sub writable (by omega)
                (by rw [Nat.mul_succ]; omega)))
    refine
      ⟨stored,
        words ++ [(rsp + BitVec.ofNat xlen (start + spec.wBytes width * count)).toNat], ?_,
        fun a => ?_⟩
    · rw [zeroStoresWith, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (run.append store).mono (by simp) (by simp)
    · rw [mem, addr, Backend.SelTarget.writeNat_bytes, bytes a,
        show (0 : BitVec xlen).toNat = 0 from rfl, Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl,
        Nat.mul_succ, Nat.add_assoc rsp.toNat start (spec.wBytes width * count),
        show
          rsp.toNat + start + (spec.wBytes width * count + spec.wBytes width) =
            rsp.toNat + (start + spec.wBytes width * count) + spec.wBytes width
          by omega]
      exact
        ite_split _ _ (rsp.toNat + start)
          (rsp.toNat + (start + spec.wBytes width * count))
          (rsp.toNat + (start + spec.wBytes width * count) + spec.wBytes width) a
          (by omega) (by omega)

/-- An address and a small offset add up, without wrapping. -/
private theorem addr_add {xlen : Nat} {a k : Nat} (fits : a + k < 2 ^ xlen) :
    (BitVec.ofNat xlen a + BitVec.ofInt xlen (k : Int)).toNat = a + k := by
  simp only [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits),
    Nat.mod_eq_of_lt fits]

/-- **The frame record is pushed**: `sp` moves down by 16 bytes, and `s0` and `ra` are stored at
the bottom of the record, `s0` pointed at its top. -/
private theorem pushRecord_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {state : MachState xlen} {T low high : Nat}
    (sp : state.get .sp = some (BitVec.ofNat xlen T)) (fits : 16 ≤ T ∧ T < 2 ^ xlen)
    (bounds : low ≤ T - 16 ∧ T ≤ high) (s0 : (state.get .s0).isSome) (ra : (state.get .ra).isSome)
    (writable : state.mem.writable (T - 16) 16 = true) :
    ∃ next words,
      spec.target.RunsIn low high (pushRecordWith spec.wordWidth spec.wordBytes)
          state next ∧
        spec.target.Writes [.sp, .t4, .s0] words state next ∧
        next.get .sp = some (BitVec.ofNat xlen (T - 16)) := by
  obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp s0
  obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp ra
  obtain ⟨down, runDown, writesDown, spDown⟩ :=
    moveSp_runs spec (down := true) (low := T - 16) (bytes := 16) (by omega)
      (by simpa [show T - 16 + 16 = T by omega] using sp)
  simp only [ite_true] at spDown
  have regsDown : ∀ r, r ≠ .sp → r ≠ .t4 → down.get r = state.get r := fun r h h' =>
    writesDown.regs r (show r ∉ ([Reg.sp, Reg.t4] : List Reg) by simp [h, h'])
  have boundDown : spec.target.SpIn low high down :=
    spIn_of spDown (by omega) ⟨by omega, by omega⟩
  have wWord : spec.wBytes spec.wordWidth = spec.wordBytes := spec.wBytes_word
  have hwbLe : spec.wordBytes ≤ 8 := by
    rcases spec.xlen_eq with rfl | rfl <;> rw [spec.wordBytes_eq] <;> decide
  have a0 : (BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen 0).toNat = T - 16 := by
    simpa using addr_add (xlen := xlen) (a := T - 16) (k := 0) (by omega)
  have aW :
      (BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen (spec.wordBytes : Int)).toNat =
        T - 16 + spec.wordBytes :=
    addr_add (xlen := xlen) (a := T - 16) (k := spec.wordBytes) (by omega)
  obtain ⟨n0, store0⟩ :
    ∃ n0 : MachState xlen,
      Runs spec [.store spec.wordWidth .s0 .sp 0] []
        [(BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen 0).toNat] down n0 :=
    ⟨_,
      Runs.store (spec := spec) (width := spec.wordWidth) (src := .s0) (base := .sp) (offset := 0)
        (value := v0) (by rw [regsDown _ (by decide) (by decide)]; exact h0) spDown
        (by
          rw [a0, wWord]
          exact
            writable_of_regions (congrArg Memory.regions writesDown.mem_eq)
              (Backend.SelTarget.writable_sub writable (by omega) (by omega)))⟩
  have regs0 : ∀ r, n0.get r = down.get r := fun r => store0.writes.regs r (fun h => nomatch h)
  obtain ⟨n1, store1⟩ :
    ∃ n1 : MachState xlen,
      Runs spec [.store spec.wordWidth .ra .sp (spec.wordBytes : Int)] []
        [(BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen (spec.wordBytes : Int)).toNat] n0 n1 :=
    ⟨_,
      Runs.store (spec := spec) (width := spec.wordWidth) (src := .ra) (base := .sp)
        (offset := (spec.wordBytes : Int)) (value := v1)
        (by rw [regs0, regsDown _ (by decide) (by decide)]; exact h1)
        (by rw [regs0]; exact spDown)
        (by
          rw [aW, wWord]
          exact
            writable_of_regions
              (store0.writes.regions.trans (congrArg Memory.regions writesDown.mem_eq))
              (Backend.SelTarget.writable_sub writable (by omega) (by omega)))⟩
  have regs1 : ∀ r, n1.get r = down.get r := fun r =>
    (store1.writes.regs r (fun h => nomatch h)).trans (regs0 r)
  have store2 :=
    Runs.imm (spec := spec) (op := .addi) (dst := .s0) (src := .sp) (imm := 16)
      (by rw [regs1]; exact spDown) (by decide)
  exact
    ⟨_,
      [(BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen 0).toNat,
        (BitVec.ofNat xlen (T - 16) + BitVec.ofInt xlen (spec.wordBytes : Int)).toNat],
      (runDown.widen bounds.1 (by omega)).append
        ((store0.straight.runsIn boundDown).append
          ((store1.straight.runsIn (boundDown.of_sp (regs0 .sp))).append
            (store2.straight.runsIn (boundDown.of_sp (regs1 .sp))))),
      (((writesDown.trans store0.writes).trans store1.writes).trans store2.writes).mono
        (by simp [TargetSpec.target])
        (by simp),
      (store2.writes.regs .sp (show Reg.sp ∉ ([Reg.s0] : List Reg) by decide)).trans
        ((regs1 .sp).trans spDown)⟩

/-- **The reactor's prologue runs** from a state whose registers but `sp` are undefined. -/
public theorem prologue_state_of {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {t : Backend.SelTarget} (ht : t = spec.target) {pfx : Nat → List (Instr W)}
    (hpfx :
      pfx =
        reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes)
    {start : MachState xlen} {T stackLow rb : Nat}
    (sp : start.get .sp = some (BitVec.ofNat xlen T)) (frame : stackLow + reactorStack rb ≤ T)
    (below : T < 2 ^ xlen) (writable : start.mem.writable stackLow (T - stackLow) = true) :
    ∃ (final : MachState xlen) (regs : _) (words : _),
      t.RunsIn (T - reactorStack rb) T (ht ▸ pfx rb) (ht ▸ start) (ht ▸ final) ∧
        t.Writes regs words (ht ▸ start) (ht ▸ final) ∧
        final.get .sp = some (BitVec.ofNat xlen (T - reactorStack rb)) ∧
        (∀ r ∈ t.keptRegs, (t.regs (ht ▸ final) r).isSome) ∧
        final.mem.readBytes (T - reactorStack rb) rb = List.replicate rb 0 := by
  subst ht
  subst hpfx
  have stack : reactorStack rb = 16 + roundUp16 rb := rfl
  have roundUp : rb ≤ roundUp16 rb ∧ roundUp16 rb < rb + 16 := by
    simp only [roundUp16]; omega
  let low := T - reactorStack rb
  have lowNat : (BitVec.ofNat xlen low).toNat = low :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  obtain ⟨zeroed, runZ, getZ⟩ := zeroRegs_runs spec zeroedRegs (by decide) start
  have zeros : ∀ r, r ∈ zeroedRegs → zeroed.get r = some 0 := fun r h => by
    have hz : r ≠ .zero := by rintro rfl; exact absurd h (by decide)
    simp [getZ r, h, hz]
  obtain ⟨pushed, wordsPush, runPush, writesPush, spPush⟩ :=
    pushRecord_runs spec (state := zeroed) (T := T) (low := low) (high := T)
      (by simpa [getZ, (by decide : Reg.sp ∉ zeroedRegs)] using sp) ⟨by omega, by omega⟩
      ⟨by omega, Nat.le_refl _⟩
      (by rw [zeros _ (by decide)]; rfl) (by rw [zeros _ (by decide)]; rfl)
      (writable_of_regions (congrArg Memory.regions runZ.writes.mem_eq)
        (Backend.SelTarget.writable_sub writable (by omega) (by omega)))
  obtain ⟨moved, runMove, writesMove, spMove⟩ :=
    moveSp_runs spec (down := true) (low := low) (bytes := roundUp16 rb) (by omega)
      (by simpa [show low + roundUp16 rb = T - 16 by omega] using spPush)
  simp only [ite_true] at spMove
  have writableMoved :=
    writable_of_regions ((runZ.writes.trans writesPush).trans writesMove).regions writable
  have wWord : spec.wBytes spec.wordWidth = spec.wordBytes := spec.wBytes_word
  have wByte : spec.wBytes spec.byteWidth = 1 := spec.wBytes_byte
  have wbPos : 0 < spec.wordBytes := by
    rcases spec.xlen_eq with rfl | rfl <;> rw [spec.wordBytes_eq] <;> decide
  have hdiv : spec.wordBytes * (rb / spec.wordBytes) + rb % spec.wordBytes = rb :=
    Nat.div_add_mod rb spec.wordBytes
  obtain ⟨wordsEnd, ws1, wordsRun, wordsBytes⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat xlen low) spec.wordWidth 0 (rb / spec.wordBytes) moved
      spMove (by rw [lowNat, wWord]; omega)
      (by
        rw [lowNat, wWord]
        exact Backend.SelTarget.writable_sub writableMoved (by omega) (by omega))
  have spWords : wordsEnd.get .sp = some (BitVec.ofNat xlen low) := by
    rw [wordsRun.get (by decide)]; exact spMove
  obtain ⟨bytesEnd, ws2, bytesRun, bytesBytes⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat xlen low) spec.byteWidth
      (spec.wordBytes * (rb / spec.wordBytes)) (rb % spec.wordBytes) wordsEnd spWords
      (by rw [lowNat, wByte]; omega)
      (by
        rw [lowNat, wByte]
        exact
          writable_of_regions wordsRun.writes.regions
            (Backend.SelTarget.writable_sub writableMoved (by omega) (by omega)))
  have boundStart : spec.target.SpIn low T start :=
    spIn_of sp (by omega) ⟨by omega, Nat.le_refl _⟩
  have boundMoved : spec.target.SpIn low T moved :=
    spIn_of spMove (by omega) ⟨Nat.le_refl _, by omega⟩
  refine
    ⟨bytesEnd, _, _, ?_,
      ((((runZ.writes.trans writesPush).trans writesMove).trans wordsRun.writes).trans
        bytesRun.writes),
      by rw [bytesRun.get (by decide)]; exact spWords, fun (r : Reg) member =>
      ((((writesPush.trans writesMove).trans wordsRun.writes).trans bytesRun.writes).defRegs r
        (show (spec.target.regs zeroed r).isSome = true from by
          change (zeroed.get r).isSome = true
          rw [zeros r
              ((by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ∈ zeroedRegs) r member)]
          rfl)),
      readBytes_zero_of fun a lo hi => ?_⟩
  · show
      spec.target.RunsIn low T
        (((zeroedRegs.map fun r => Instr.imm .addi r .zero 0) ++
            pushRecordWith spec.wordWidth spec.wordBytes ++
            moveSpWith xlen spec.nDigits true (roundUp16 rb)) ++
          (zeroStoresWith xlen spec.nDigits spec.wBytes spec.wordWidth 0 (rb / spec.wordBytes) ++
            zeroStoresWith xlen spec.nDigits spec.wBytes spec.byteWidth
              (spec.wordBytes * (rb / spec.wordBytes)) (rb % spec.wordBytes)))
        start bytesEnd
    exact
      (((runZ.straight.runsIn boundStart).append runPush).append
            (runMove.widen (Nat.le_refl _) (by omega))).append
        ((wordsRun.straight.runsIn boundMoved).append
          (bytesRun.straight.runsIn (boundMoved.of_sp (by exact wordsRun.straight.sp))))
  · rw [bytesBytes, wordsBytes, lowNat, wWord, wByte, Nat.add_zero,
      show low + spec.wordBytes * (rb / spec.wordBytes) + 1 * (rb % spec.wordBytes) = low + rb by
        omega,
      ite_split _ _ low (low + spec.wordBytes * (rb / spec.wordBytes)) (low + rb) a
        (Nat.le_add_right _ _) (by omega)]
    have hmem : low ≤ a ∧ a < low + rb := ⟨lo, hi⟩
    simp [hmem]

/-! ## The reactor's code on the machine -/

private abbrev initIndex {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) (rootBytes : Nat) :
    Nat :=
  (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
    spec.wordBytes rootBytes).length

private abbrev loopIndex {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) (rootBytes : Nat) :
    Nat :=
  initIndex spec rootBytes + 2

private theorem reactorInstrs_tail {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (stub : ReactorStub) (k : Nat) :
    (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes stub)[initIndex spec stub.rootBytes + k]? =
      ([.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step,
            .j 0] :
          List (Instr W))[k]? := by
  simp only [reactorInstrsWith, initIndex]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

private theorem reactorInstrs_pieceAt {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (stub : ReactorStub) :
    PieceAt
      (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes stub)
      (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes stub.rootBytes)
      0 := fun i lt => by
  simp only [reactorInstrsWith, Nat.zero_add]
  rw [List.getElem?_append_left lt]
  simp

private theorem reactorPrefix_noLabel {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (rootBytes : Nat) :
    NoLabel
      (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes rootBytes) := by
  have zero : NoLabel (W := W) (zeroedRegs.map fun r => Instr.imm .addi r .zero 0) := by
    intro instr member l
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp member
    simp
  unfold reactorPrefixWith zeroRootWith zeroStoresWith pushRecordWith
  simp [zero]

private theorem labelIndex_eq {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    {instrs : List (Instr W)} {l k : Nat} (get : instrs[k]? = some (.label l))
    (before :
      ∀ (j : Nat) (h : j < instrs.length),
        j < k → ∀ instr, instrs[j] = instr → ∀ l', spec.target.ctl instr ≠ .label l') :
    spec.target.labelIndex instrs l = some k := by
  unfold Backend.SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  obtain ⟨length, isLabel⟩ := List.getElem?_eq_some_iff.mp get
  refine ⟨length, by rw [isLabel]; simp [TargetSpec.target], fun j lt => ?_⟩
  have := before j (by omega) lt _ rfl
  cases hctl : spec.target.ctl instrs[j] with
  | label l' => exact absurd hctl (this l')
  | _ => simp

private theorem reactorInstrs_labelIndex {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (stub : ReactorStub) :
    spec.target.labelIndex
        (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes stub)
        0 =
      some (loopIndex spec stub.rootBytes) := by
  refine labelIndex_eq spec (reactorInstrs_tail spec stub 2) fun j length lt (instr : Instr W) is l' => ?_
  have found :
      (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes stub)[j]? = some instr := by
    rw [← is]; exact List.getElem?_eq_getElem length
  by_cases inPrefix :
      j <
        (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes stub.rootBytes).length
  · simp only [reactorInstrsWith, List.getElem?_append_left inPrefix] at found
    exact fun hctl => by
      have h := reactorPrefix_noLabel spec _ instr (List.mem_of_getElem? found) l'
      cases instr <;> simp [TargetSpec.target] at hctl
      subst hctl
      exact h rfl
  · have get :=
      reactorInstrs_tail spec stub
        (j -
          (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
            spec.wordBytes stub.rootBytes).length)
    rw [show
        initIndex spec stub.rootBytes +
            (j -
              (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                spec.wordBytes stub.rootBytes).length) =
          j by simp only [initIndex]; omega,
      found] at get
    simp only [loopIndex, initIndex] at lt
    rcases
        (by omega :
          j -
              (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                spec.wordBytes stub.rootBytes).length =
            0 ∨
            j -
                (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                  spec.wordBytes stub.rootBytes).length =
              1) with
        same | same <;>
      rw [same] at get <;>
      simp at get <;>
      subst get <;>
      exact fun h => by cases h

/-! ## The reactor's code placed -/

private theorem get_setA0_self {xlen : Nat} (state : MachState xlen) (value pc : BitVec xlen) :
    ({ state.setReg .a0 value with pc } : MachState xlen).get .a0 = some value := by
  simp [MachState.get, MachState.setReg]

private theorem get_setA0_of_ne {xlen : Nat} (state : MachState xlen) (value pc : BitVec xlen)
    {r : Reg} (h : r ≠ .a0) :
    ({ state.setReg .a0 value with pc } : MachState xlen).get r = state.get r := by
  simp [MachState.get, MachState.setReg, h]

private theorem oneStep {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) : spec.target.OneStep :=
  fun _ _ _ _ _ _ _ _ placed hrun hpc hget plain ran =>
    Backend.SelTarget.runs_one_le (plain_step ls placed hrun hpc hget plain ran)

/-- **RISC-V runs its own reactor.** -/
public def reactorRun_of {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {t : Backend.SelTarget} (ht : t = spec.target) (pat : t.Patterns)
    (name : String) (textLayout : Backend.TextLayout)
    (reactorInstrs : ReactorStub → List (Instr W))
    (hri :
      reactorInstrs =
        reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes)
    (rootFits : ReactorStub → Bool) (stubStack : Nat → Nat)
    (hst : stubStack = reactorStack)
    (stubSteps : Nat → Nat × Nat)
    (hss :
      stubSteps =
        reactorStepsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes)
    (codeLength : Lin.Fn (Lin.Loc Reg) → Except String Nat) (entryCode : String)
    (start : Loader.Loaded → MachState xlen)
    (hstart : start = startState xlen)
    (facts :
      LinkTarget.Facts
        { toSelTarget := t
          inhabited := ht ▸ (inferInstance : Inhabited Reg)
          name := name
          textLayout := textLayout
          reactorInstrs := ht ▸ reactorInstrs
          rootFits := rootFits
          stubStack := stubStack
          stubSteps := stubSteps
          codeLength := ht ▸ codeLength
          entryCode := entryCode
          loadEnv := ht ▸ machEnv
          withC := ht ▸ Backend.MachEnv.withC
          start := ht ▸ start
          cMade := ht ▸ fun env addr sym sig =>
            ∃ entry, env.cEntryAt addr (wordBits := xlen) = some entry ∧
              CEntry.ofSig addr sym sig (if xlen = 32 then .w32 else .w64) = .ok entry }) :
    ReactorRun
      { toSelTarget := t
        inhabited := ht ▸ (inferInstance : Inhabited Reg)
        name := name
        textLayout := textLayout
        reactorInstrs := ht ▸ reactorInstrs
        rootFits := rootFits
        stubStack := stubStack
        stubSteps := stubSteps
        codeLength := ht ▸ codeLength
        entryCode := entryCode
        loadEnv := ht ▸ machEnv
        withC := ht ▸ Backend.MachEnv.withC
        start := ht ▸ start
        cMade := ht ▸ fun env addr sym sig =>
          ∃ entry, env.cEntryAt addr (wordBits := xlen) = some entry ∧
            CEntry.ofSig addr sym sig (if xlen = 32 then .w32 else .w64) = .ok entry } := by
  subst ht
  subst hri
  subst hst
  subst hss
  subst hstart
  let link : LinkTarget :=
    { toSelTarget := spec.target
      inhabited := (inferInstance : Inhabited Reg)
      name := name
      textLayout := textLayout
      reactorInstrs :=
        reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes
      rootFits := rootFits
      stubStack := reactorStack
      stubSteps :=
        reactorStepsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
          spec.wordBytes
      codeLength := codeLength
      entryCode := entryCode
      loadEnv := machEnv
      withC := Backend.MachEnv.withC
      start := startState xlen
      cMade := fun env addr sym sig =>
        ∃ entry, env.cEntryAt addr (wordBits := xlen) = some entry ∧
          CEntry.ofSig addr sym sig (if xlen = 32 then .w32 else .w64) = .ok entry }
  have hlaws := laws ls
  have stackFits_of :
      ∀ {run : HeadlineRun}, run.Assumptions link.target → ReactorCode link run → StackFits link run :=
    fun assumptions code =>
      code.stackFits facts (fun _ => by simp only [link, reactorStack, roundUp16]; omega)
        assumptions
  have aligned_of :
      ∀ {run : HeadlineRun},
        run.Assumptions link.target → ReactorCode link run → run.rootAddr link % 16 = 0 :=
    fun assumptions code => by
      obtain ⟨aligned, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
      have fits := code.initCode.fits
      simp only [HeadlineRun.rootAddr, link, reactorStack, roundUp16] at *
      omega
  have enter_of :
      ∀ {run : HeadlineRun} (assumptions : run.Assumptions link.target) (code : ReactorCode link run)
        {callee : Callee} (_ : code.CallReaches callee) {state : MachState xlen}
        (_ : code.InFrame state) {pc : Nat}
        (_ : state.pc = codeAddr code.placement code.asm pc xlen)
        (_ :
          (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
              spec.wordBytes (run.stub link.width))[pc]? =
            some (.imm .addi .a0 .sp 0))
        (_ :
          (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
              spec.wordBytes (run.stub link.width))[pc + 1]? =
            some (.call callee.sym)),
        ∃ entry,
          link.stepN (run.env link) 2 state = some entry ∧
            code.Entered callee (codeAddr code.placement code.asm (pc + 2) xlen) entry ∧
            entry.world = state.world ∧
            (∀ a, run.rootAddr link ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
            link.SpWithin (run.env link) state 2 (run.rootAddr link) (run.rootAddr link) :=
    fun {run} assumptions code {callee} reaches {state} frame {pc} atA getA getCall => by
      have fits := stackFits_of assumptions code
      have value :
        ImmOp.eval xlen .addi (BitVec.ofNat xlen (run.rootAddr link)) 0 =
          BitVec.ofNat xlen (run.rootAddr link) := by
        simp [ImmOp.eval]
      have hsp : state.get .sp = some (BitVec.ofNat xlen (run.rootAddr link)) := by
        simpa [link, TargetSpec.target_wordBits] using frame.sp
      have stepA : spec.target.step (run.env link) state = some _ :=
        plain_step ls
          ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, frame.code⟩
          frame.running atA getA rfl
          (by simp [TargetSpec.target, execBasic, hsp]; rfl)
      let mid : MachState xlen :=
        { state.setReg .a0 (ImmOp.eval xlen .addi (BitVec.ofNat xlen (run.rootAddr link)) 0) with
          pc := codeAddr code.placement code.asm (pc + 1) xlen }
      have hmidSp : mid.get .sp = some (BitVec.ofNat xlen (run.rootAddr link)) :=
        (get_setA0_of_ne state _ _ (by decide)).trans hsp
      have frameMid : code.InFrame mid :=
        ⟨frame.running, by
          show link.regs mid link.sp = some (BitVec.ofNat link.wordBits (run.rootAddr link))
          simpa [link, TargetSpec.target_wordBits] using hmidSp,
          fun (r : Reg) member => by
            have hne : r ≠ .a0 :=
              (by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ≠ .a0) r member
            show (mid.get r).isSome = true
            rw [get_setA0_of_ne state _ _ hne]
            exact frame.kept r member,
          frame.stack, fun _ => rfl, frame.code⟩
      obtain ⟨entry, stepped, entered, world, bytes, within⟩ :=
        ReactorCode.call_enters (L := link) hlaws pat code fits reaches
          (aligned_of assumptions code) (by simp [link]) frameMid rfl getCall
          ⟨.a0, rfl, by show mid.get .a0 = _; rw [get_setA0_self, value]⟩
      obtain ⟨-, -, below, belowBits, -, root⟩ := fits
      have hbelow : run.rootAddr link < 2 ^ xlen := by
        have : run.config.stackTop < 2 ^ xlen := by
          simpa [link, TargetSpec.target_wordBits] using belowBits
        omega
      have ran1 : link.stepN (run.env link) 1 state = some mid := by
        show (spec.target.step (run.env link) state).bind some = _; rw [stepA]; rfl
      refine
        ⟨entry, ?_, entered, world, bytes,
          Backend.SelTarget.SpWithin.append
            (Backend.SelTarget.SpWithin.one
              (spIn_of hsp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩) stepA
              (spIn_of hmidSp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩))
            ran1 within⟩
      show (spec.target.step (run.env link) state).bind (link.stepN (run.env link) 1) = _
      rw [stepA]; show (spec.target.step (run.env link) mid).bind some = _; rw [stepped]; rfl
  exact
    { loopAddr := fun {run} code =>
        codeAddr code.placement code.asm (loopIndex spec (run.rootBytes link.width)) xlen
      stepRet := fun {run} code =>
        codeAddr code.placement code.asm (loopIndex spec (run.rootBytes link.width) + 3) xlen
      tailSteps := fun _ => 1
      frameHoldsRoot := fun rootBytes => by simp only [reactorStack, roundUp16]; omega
      start := fun {run} assumptions => by
        obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
        exact
          ⟨rfl, rfl, by
            show (startState xlen run.loaded).get .sp = _
            simp [MachState.get, startState, pointer]⟩
      initEnters := fun {run} assumptions code reaches => by
        have fits := stackFits_of assumptions code
        obtain ⟨-, sized, ⟨low, below⟩, pointer, writable⟩ :=
          load_stack (L := link) assumptions.loads
        have hbelow : run.config.stackTop < 2 ^ xlen := by
          have := fits.belowBits
          simpa [link, TargetSpec.target_wordBits] using this
        have hinitFits : reactorStack (run.rootBytes link.width) + code.init.need ≤ run.config.stackSize :=
          code.initCode.fits
        let start : MachState xlen := startState xlen run.loaded
        have writableStart :
          start.mem.writable (run.config.stackTop - run.config.stackSize)
              (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
            true := by
          show run.loaded.memory.writable _ _ = true
          rwa [show
              run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
                run.config.stackSize by omega]
        obtain ⟨final, regs, words, runPrefix, writes, spFinal, kept, root⟩ :=
          prologue_state_of spec rfl rfl (start := start) (T := run.config.stackTop)
            (stackLow := run.config.stackTop - run.config.stackSize)
            (rb := run.rootBytes link.width)
            (by simp [start, MachState.get, startState, pointer]) (by omega) hbelow writableStart
        obtain ⟨steps, fewer, ran, within⟩ :=
          Backend.SelTarget.RunsIn.machine_le hlaws (oneStep ls) (env := run.env link)
            (placement := code.placement)
            (instrs :=
              reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                spec.wordBytes (run.stub link.width))
            (asm := code.asm) runPrefix (start := 0)
            (reactorInstrs_pieceAt spec (run.stub link.width))
            ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, code.codeIn⟩ rfl
        have atStart : spec.target.withPc start (codeAddr code.placement code.asm 0 xlen) = start := by
          rw [code.start]; exact hlaws.withPc_pc start
        rw [atStart] at ran within
        rw [Nat.zero_add] at ran
        let state :=
          spec.target.withPc final
            (codeAddr code.placement code.asm
              (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                spec.wordBytes (run.rootBytes link.width)).length
              xlen)
        have frame : code.InFrame state :=
          ⟨writes.exitStatus, spFinal, kept,
            (by
              show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
              exact writable_of_regions writes.regions writableStart),
            fun _ => rfl, code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN hlaws _ ran)⟩
        obtain ⟨entry, ran', entered, world', bytes', within'⟩ :=
          enter_of assumptions code reaches frame (hlaws.pc_withPc final _)
            (reactorInstrs_tail spec (run.stub link.width) 0)
            (by rw [code.initSym]; exact reactorInstrs_tail spec (run.stub link.width) 1)
        refine
          ⟨steps + 2, entry, by omega, by
            dsimp only at fewer
            show
              steps + 2 ≤
                (reactorPrefixWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                    spec.wordBytes (run.rootBytes link.width)).length + 2
            omega,
            ?_, entered, world'.trans writes.world,
            (Memory.readBytes_congr (mem := state.mem) fun i _ => bytes' _ (Nat.le_add_right _ _)).trans
              root,
            ?_⟩
        · rw [Backend.SelTarget.stepN_add, ran]; exact ran'
        · have := fits.root
          exact
            Backend.SelTarget.SpWithin.append (within.widen (Nat.le_refl _) (Nat.le_refl _)) ran
              (within'.widen (Nat.le_refl _) (by omega))
      stepEnters := fun {run} assumptions code reaches state frame atLoop => by
        have hloop :
            codeAddr code.placement code.asm (loopIndex spec (run.rootBytes link.width)) xlen =
              codeAddr code.placement code.asm
                (loopIndex spec (run.rootBytes link.width) + 1) xlen := by
          have hasm :
              (ls.fixedAsm
                    (asmLong ls
                      (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth
                        spec.byteWidth spec.wordBytes (run.stub link.width)))).assemble
                  (reactorInstrsWith xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
                    spec.wordBytes (run.stub link.width)) =
                .ok code.asm := by
            simpa [link, TargetSpec.target, ls.asm_eq, assembleWith, LawsSpec.fixedAsm,
              asmLong] using code.assembled
          simp only [Backend.SelTarget.codeAddr, loopIndex,
            Backend.FixedAsm.offset_succ hasm (reactorInstrs_tail spec (run.stub link.width) 2),
            LawsSpec.fixedAsm, fixedAsmWith]
          rfl
        obtain ⟨entry, ran, entered, world, bytes, within⟩ :=
          enter_of assumptions code reaches frame (atLoop.trans hloop)
            (reactorInstrs_tail spec (run.stub link.width) 3)
            (by rw [code.stepSym]; exact reactorInstrs_tail spec (run.stub link.width) 4)
        exact ⟨2, entry, by omega, by show 2 + 1 ≤ 3; omega, ran, entered, world, bytes, within⟩
      stepReturns := fun {run} assumptions code state frame atRet => by
        obtain ⟨-, -, below, belowBits, -, root⟩ := stackFits_of assumptions code
        have hbelow : run.rootAddr link < 2 ^ xlen := by
          have : run.config.stackTop < 2 ^ xlen := by
            simpa [link, TargetSpec.target_wordBits] using belowBits
          omega
        have stepped :=
          j_step ls
            ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, frame.code⟩
            frame.running atRet
            (by simpa [loopIndex, initIndex, Nat.add_assoc] using
              reactorInstrs_tail spec (run.stub link.width) 5)
            (reactorInstrs_labelIndex spec (run.stub link.width))
        have hw : link.wordBits = xlen := by simp [link]
        have hsp' : state.get .sp = some (BitVec.ofNat xlen (run.rootAddr link)) := by
          simpa [hw] using (show link.regs state link.sp = _ from frame.sp)
        have spAt := spIn_of (spec := spec) hsp' (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩
        let next : MachState xlen :=
          { state with
            pc := codeAddr code.placement code.asm (loopIndex spec (run.rootBytes link.width)) xlen }
        have step' : spec.target.step (run.env link) state = some next := stepped
        have ran : link.stepN (run.env link) 1 state = some next := by
          show (spec.target.step (run.env link) state).bind some = _; rw [step']; rfl
        exact
          ⟨1, next, Nat.le_refl _, ran,
            ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl,
            rfl, rfl, Backend.SelTarget.SpWithin.one spAt stepped spAt⟩ }

end Millipede.RV

