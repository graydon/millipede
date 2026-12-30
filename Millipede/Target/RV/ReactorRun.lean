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

/-- Two adjacent constant-valued intervals merge into one interval. -/
private theorem ite_split {α : Type} {v : α} {f : Nat → α} {lo mid hi a : Nat} (h : lo ≤ mid)
    (h' : mid ≤ hi) :
    (if mid ≤ a ∧ a < hi then v else if lo ≤ a ∧ a < mid then v else f a) =
      if lo ≤ a ∧ a < hi then v else f a := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

/-- Reading bytes from a zero-filled range yields `List.replicate len 0`. -/
private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (h : ∀ a, base ≤ a → a < base + len → mem.bytes a = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun i lt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  refine h _ (by omega) ?_
  simp only [Memory.readBytes, List.length_map, List.length_range] at lt
  omega

/-- Memory writability depends only on the region table. -/
private theorem writable_of_regions {m m' : Memory} (h : m'.regions = m.regions) {a n : Nat}
    (w : m.writable a n = true) : m'.writable a n = true := by simpa [Memory.writable, h] using w

/-! ## The prologue's pieces -/

/-- Setting registers to zero with `addi r, zero, 0` writes those registers and no other. -/
private theorem zeroRegs_runs (spec : TargetSpec) (regs : List Reg) (notSp : Reg.sp ∉ regs) :
    ∀ state : MachState spec.xlen,
      ∃ next,
        Runs spec (regs.map fun r => .imm .addi r .zero 0) regs [] state next ∧
          ∀ r, next.get r = if r ∈ regs ∧ r ≠ .zero then some 0 else state.get r := by
  induction regs with
  | nil => exact fun state => ⟨state, .nil state, by simp⟩
  | cons r rest ih =>
    intro state
    have notSpRest : Reg.sp ∉ rest := fun h => notSp (List.mem_cons_of_mem _ h)
    have hnotSp : r ≠ .sp := fun h => by
      subst h
      exact notSp List.mem_cons_self
    have head :=
      Runs.imm (spec := spec) (state := state) (step := ⟨.addi, r, .zero, 0, 0⟩) ⟨by simp, hnotSp⟩
    dsimp only at head
    obtain ⟨next, run, regsOf⟩ := ih notSpRest (state.setReg r (ImmOp.eval spec.xlen .addi 0 0))
    refine ⟨next, (head.append run).mono (by simp) (by simp), fun r' => ?_⟩
    rw [regsOf r']
    by_cases hz : r' = .zero
    · simp [hz, MachState.get]
    · by_cases same : r' = r
      · subst same
        simp [hz, MachState.get, MachState.setReg, ImmOp.eval]
      · by_cases hr : r = .zero <;> simp [hz, same, hr, MachState.get, MachState.setReg]

/-- Zero stores of `width` bytes at `sp + start + width * i` for `i < count` clear the bytes they
cover and modify only register `t4`. -/
private theorem zeroStores_runs (spec : TargetSpec) {rsp : BitVec spec.xlen} (width : spec.W)
    (start : Nat) :
    ∀ (count : Nat) (state : MachState spec.xlen),
      state.get .sp = some rsp →
        rsp.toNat + start + spec.wBytes width * count < 2 ^ spec.xlen →
        state.mem.writable (rsp.toNat + start) (spec.wBytes width * count) = true →
        ∃ next words,
          Runs spec (zeroStoresWith spec.xlen spec.nDigits spec.wBytes width start count) [.t4]
              words state next ∧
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
    have fitsC : rsp.toNat + start + spec.wBytes width * count < 2 ^ spec.xlen := by
      rw [Nat.mul_succ] at fits
      omega
    obtain ⟨middle, words, prev⟩ :=
      zeroStores_runs spec width start count state held fitsC
        (Backend.SelTarget.writable_sub writable (by omega)
          (by
            rw [Nat.mul_succ]
            omega))
    have heldM : middle.get .sp = some rsp :=
      (prev.1.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans held
    have addr :
      (rsp + BitVec.ofNat spec.xlen (start + spec.wBytes width * count)).toNat =
        rsp.toNat + (start + spec.wBytes width * count) :=
      Backend.SelTarget.wordAt_addr rsp (by omega)
    obtain ⟨stored, store, mem⟩ :=
      storeAt_runs (spec := spec) (state := middle)
        ⟨width, .sp, .zero, rsp, 0, start + spec.wBytes width * count⟩
        ⟨show Reg.sp ∉ [Reg.t4] by decide, show Reg.zero ∉ [Reg.t4] by decide, heldM, by simp, by
          dsimp only
          rw [addr]
          exact
            writable_of_regions prev.1.writes.regions
              (Backend.SelTarget.writable_sub writable (by omega)
                (by
                  rw [Nat.mul_succ]
                  omega))⟩
    refine
      ⟨stored, words ++ [(rsp + BitVec.ofNat spec.xlen (start + spec.wBytes width * count)).toNat],
        ?_, fun a => ?_⟩
    · rw [zeroStoresWith, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact (prev.1.append store).mono (by simp) (by simp)
    · rw [mem, addr, Backend.SelTarget.writeNat_bytes, prev.2 a,
        show (0 : BitVec spec.xlen).toNat = 0 from rfl, Nat.zero_div,
        show UInt8.ofNat 0 = 0 from rfl, Nat.mul_succ,
        Nat.add_assoc rsp.toNat start (spec.wBytes width * count),
        show
          rsp.toNat + start + (spec.wBytes width * count + spec.wBytes width) =
            rsp.toNat + (start + spec.wBytes width * count) + spec.wBytes width
          by omega]
      exact ite_split (by omega) (by omega)

/-- An address and a small offset add without wrapping. -/
private theorem addr_add {xlen : Nat} {a k : Nat} (fits : a + k < 2 ^ xlen) :
    (BitVec.ofNat xlen a + BitVec.ofInt xlen (k : Int)).toNat = a + k := by
  simp only [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits), Nat.mod_eq_of_lt fits]

/-- Preconditions for `pushRecord_runs`. This is proof-only evidence. -/
private structure PushRecordReq {spec : TargetSpec} (state : MachState spec.xlen)
    (top low high : Nat) : Prop where
  /-- `sp` points to `top` -/
  sp : state.get .sp = some (BitVec.ofNat spec.xlen top)
  /-- `top` holds a 16-byte record and fits in `spec.xlen` bits -/
  fits : 16 ≤ top ∧ top < 2 ^ spec.xlen
  /-- the 16-byte record lies inside `[low, high]` -/
  bounds : low ≤ top - 16 ∧ top ≤ high
  /-- `s0` is defined -/
  s0 : (state.get .s0).isSome
  /-- `ra` is defined -/
  ra : (state.get .ra).isSome
  /-- the 16-byte frame record is writable -/
  writable : state.mem.writable (top - 16) 16 = true

/-- Postcondition of `pushRecord_runs`. This is proof-only evidence. -/
private structure PushRecordOut {spec : TargetSpec} (state next : MachState spec.xlen)
    (top low high : Nat) (words : List Nat) : Prop where
  /-- the push sequence runs within `[low, high]` -/
  runsIn : spec.target.RunsIn low high (pushRecordWith spec.wordWidth spec.wordBytes) state next
  /-- only `sp`, `t4`, `s0`, and `words` are written -/
  writes : spec.target.Writes [.sp, .t4, .s0] words state next
  /-- `sp` ends at `top - 16` -/
  sp : next.get .sp = some (BitVec.ofNat spec.xlen (top - 16))

/-- Preconditions for storing the saved `s0` and `ra` words into the 16-byte frame record at
`top - 16` after moving `sp` down. This is proof-only evidence. -/
private structure PushRecordStoresReq {spec : TargetSpec} (down : MachState spec.xlen)
    (top low high : Nat) (v0 v1 : BitVec spec.xlen) : Prop where
  /-- `sp` points to `top - 16` -/
  sp : down.get .sp = some (BitVec.ofNat spec.xlen (top - 16))
  /-- `top` holds a 16-byte record and fits in `spec.xlen` bits -/
  fits : 16 ≤ top ∧ top < 2 ^ spec.xlen
  /-- the 16-byte record lies inside `[low, high]` -/
  bounds : low ≤ top - 16 ∧ top ≤ high
  /-- `s0` holds `v0` -/
  s0 : down.get .s0 = some v0
  /-- `ra` holds `v1` -/
  ra : down.get .ra = some v1
  /-- the 16-byte frame record is writable -/
  writable : down.mem.writable (top - 16) 16 = true

/-- Outcome of storing `s0` and `ra` into the frame record and pointing `s0` at its top. This is
proof-only evidence. -/
private structure PushRecordStoresOut {spec : TargetSpec} (down next : MachState spec.xlen)
    (top low high : Nat) (words : List Nat) : Prop where
  /-- the three tail instructions run within `[low, high]` -/
  runsIn :
    spec.target.RunsIn low high
      [.store spec.wordWidth .s0 .sp 0, .store spec.wordWidth .ra .sp (spec.wordBytes : Int),
        .imm .addi .s0 .sp 16]
      down next
  /-- only `s0` and `words` are written -/
  writes : spec.target.Writes [.s0] words down next
  /-- `sp` stays at `top - 16` -/
  sp : next.get .sp = some (BitVec.ofNat spec.xlen (top - 16))

/-- Preconditions for storing a single word register into the 16-byte frame record at `top - 16`.
This is proof-only evidence. -/
private structure RecordWordReq {spec : TargetSpec} (state : MachState spec.xlen) (src : Reg)
    (v : BitVec spec.xlen) (top off : Nat) : Prop where
  /-- `sp` points to `top - 16` -/
  sp : state.get .sp = some (BitVec.ofNat spec.xlen (top - 16))
  /-- `src` holds `v` -/
  srcHeld : state.get src = some v
  /-- `top` holds a 16-byte record below `2^xlen` and `off + wordBytes ≤ 16` -/
  fits : 16 ≤ top ∧ top < 2 ^ spec.xlen ∧ off + spec.wordBytes ≤ 16
  /-- the 16-byte frame record is writable -/
  writable : state.mem.writable (top - 16) 16 = true

/-- Storing one word register `src` at `sp + off` into the 16-byte frame record at `top - 16`
writes only that word and leaves all registers unchanged. -/
private theorem pushRecord_wordStore {spec : TargetSpec} {state : MachState spec.xlen} {src : Reg}
    {v : BitVec spec.xlen} {top off : Nat} (req : RecordWordReq state src v top off) :
    Runs spec [.store spec.wordWidth src .sp (off : Int)] []
      [(BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (off : Int)).toNat] state
      { state with
        mem :=
          state.mem.writeNat
            (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (off : Int)).toNat
            (spec.wBytes spec.wordWidth) v.toNat } := by
  have hfits := req.fits
  have aOff :
    (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (off : Int)).toNat =
      top - 16 + off :=
    addr_add (xlen := spec.xlen) (a := top - 16) (k := off) (by omega)
  exact
    Runs.store (spec := spec) (state := state) (step :=
      ⟨spec.wordWidth, src, .sp, (off : Int), v, BitVec.ofNat spec.xlen (top - 16)⟩)
      ⟨req.srcHeld, req.sp, by
        rw [aOff, spec.wBytes_word]
        exact Backend.SelTarget.writable_sub req.writable (by omega) (by omega)⟩

/-- Storing `s0` and `ra` at `sp` and `sp + wordBytes` and setting `s0 := sp + 16` completes the
frame record push. -/
private theorem pushRecord_stores {spec : TargetSpec} {down : MachState spec.xlen}
    {top low high : Nat} {v0 v1 : BitVec spec.xlen}
    (req : PushRecordStoresReq down top low high v0 v1) :
    ∃ next words, PushRecordStoresOut down next top low high words := by
  have ⟨h16, htop⟩ := req.fits
  have ⟨hlo, hhi⟩ := req.bounds
  have boundDown : spec.target.SpIn low high down := spIn_of req.sp (by omega) ⟨by omega, by omega⟩
  have hwbLe : spec.wordBytes ≤ 8 := by
    have hwb := spec.wordBytes_eq
    rcases spec.xlen_eq with hx | hx <;> rw [hx] at hwb <;> omega
  have store0 :=
    pushRecord_wordStore (off := 0) ⟨req.sp, req.s0, ⟨h16, htop, by omega⟩, req.writable⟩
  let n0 :=
    { down with
      mem :=
        down.mem.writeNat (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen 0).toNat
          (spec.wBytes spec.wordWidth) v0.toNat }
  have regs0 : ∀ r, n0.get r = down.get r := fun r => store0.writes.regs r (fun h => nomatch h)
  have store1 :=
    pushRecord_wordStore (state := n0) (off := spec.wordBytes)
      ⟨(regs0 .sp).trans req.sp, (regs0 .ra).trans req.ra, ⟨h16, htop, by omega⟩,
        writable_of_regions store0.writes.regions req.writable⟩
  let n1 :=
    { n0 with
      mem :=
        n0.mem.writeNat
          (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (spec.wordBytes : Int)).toNat
          (spec.wBytes spec.wordWidth) v1.toNat }
  have regs1 : ∀ r, n1.get r = down.get r := fun r =>
    (store1.writes.regs r (fun h => nomatch h)).trans (regs0 r)
  have store2 :=
    Runs.imm (spec := spec) (state := n1) (step :=
      ⟨.addi, .s0, .sp, 16, BitVec.ofNat spec.xlen (top - 16)⟩)
      ⟨(regs1 .sp).trans req.sp, show Reg.s0 ≠ Reg.sp by decide⟩
  dsimp only at store2
  exact
    ⟨_,
      [(BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen 0).toNat,
        (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (spec.wordBytes : Int)).toNat],
      { runsIn :=
          (store0.straight.runsIn boundDown).append
            ((store1.straight.runsIn (boundDown.of_sp (regs0 .sp))).append
              (store2.straight.runsIn (boundDown.of_sp (regs1 .sp))))
        writes :=
          ((store0.writes.trans store1.writes).trans store2.writes).mono
            (by simp [TargetSpec.target]) (by simp)
        sp :=
          (store2.writes.regs .sp (show Reg.sp ∉ ([Reg.s0] : List Reg) by decide)).trans
            ((regs1 .sp).trans req.sp) }⟩

/-- Pushing the frame record moves `sp` down by 16 bytes, stores `s0` and `ra`, and points `s0` at
the top of the record. -/
private theorem pushRecord_runs (spec : TargetSpec) {state : MachState spec.xlen}
    {top low high : Nat} (req : PushRecordReq state top low high) :
    ∃ next words, PushRecordOut state next top low high words := by
  have ⟨h16, htop⟩ := req.fits
  have ⟨hlo, hhi⟩ := req.bounds
  obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp req.s0
  obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp req.ra
  obtain ⟨down, mOut⟩ :=
    moveSp_runs spec (down := true) (low := top - 16) (bytes := 16) (by omega)
      (by simpa [show top - 16 + 16 = top by omega] using req.sp)
  have spDown : down.get .sp = some (BitVec.ofNat spec.xlen (top - 16)) := by
    simpa using mOut.spHeld
  have regsDown : ∀ r, r ≠ .sp → r ≠ .t4 → down.get r = state.get r := fun r h h' =>
    mOut.writes.regs r (show r ∉ ([Reg.sp, Reg.t4] : List Reg) by simp [h, h'])
  obtain ⟨next, words, sOut⟩ :=
    pushRecord_stores (spec := spec) (down := down) (top := top) (low := low) (high := high) (v0 :=
      v0) (v1 := v1)
      ⟨spDown, req.fits, req.bounds, (regsDown .s0 (by decide) (by decide)).trans h0,
        (regsDown .ra (by decide) (by decide)).trans h1,
        writable_of_regions (congrArg Memory.regions mOut.writes.mem_eq) req.writable⟩
  have hcode :
    pushRecordWith spec.wordWidth spec.wordBytes =
      moveSpWith spec.xlen spec.nDigits true 16 ++
        [.store spec.wordWidth .s0 .sp 0, .store spec.wordWidth .ra .sp (spec.wordBytes : Int),
          .imm .addi .s0 .sp 16] := by
    simp [pushRecordWith, moveSpWith]
  exact
    ⟨next, words,
      { runsIn := by
          rw [hcode]
          exact (mOut.runsIn.widen hlo (by omega)).append sOut.runsIn
        writes := (mOut.writes.trans sOut.writes).mono (by simp [TargetSpec.target]) (by simp)
        sp := sOut.sp }⟩

/-- Outcome of `zeroRoot_runs` after zeroing the reactor's root region. This is proof-only
evidence. -/
private structure ZeroRootOut {spec : TargetSpec} (state final : MachState spec.xlen)
    (low top rb : Nat) : Prop where
  /-- `zeroRootWith` runs within `[low, top]` -/
  runsIn :
    spec.target.RunsIn low top
      (zeroRootWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth spec.wordBytes
        rb)
      state final
  /-- only `t4` and stack words are written -/
  writes : ∃ words, spec.target.Writes [.t4] words state final
  /-- `sp` stays at `low` -/
  sp : final.get .sp = some (BitVec.ofNat spec.xlen low)
  /-- the `rb` bytes at `low` are all zero -/
  rootZero : final.mem.readBytes low rb = List.replicate rb 0

/-- Preconditions for `zeroRoot_runs`. This is proof-only evidence. -/
private structure ZeroRootReq {spec : TargetSpec} (state : MachState spec.xlen) (low top rb : Nat) :
    Prop where
  /-- `sp` points to `low` -/
  sp : state.get .sp = some (BitVec.ofNat spec.xlen low)
  /-- `low + rb ≤ top` -/
  within : low + rb ≤ top
  /-- `top` fits in `spec.xlen` bits -/
  below : top < 2 ^ spec.xlen
  /-- the `rb` bytes at `low` are writable -/
  writable : state.mem.writable low rb = true

/-- Zeroing the reactor's root buffer in word-sized chunks followed by trailing bytes fills all
`rb` bytes at `low` with zeros. -/
private theorem zeroRoot_runs (spec : TargetSpec) {state : MachState spec.xlen} {low top rb : Nat}
    (req : ZeroRootReq state low top rb) : ∃ final, ZeroRootOut state final low top rb := by
  have hwithin := req.within
  have hbelow := req.below
  have lowNat : (BitVec.ofNat spec.xlen low).toNat = low :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  have wWord : spec.wBytes spec.wordWidth = spec.wordBytes := spec.wBytes_word
  have wByte : spec.wBytes spec.byteWidth = 1 := spec.wBytes_byte
  have wbPos : 0 < spec.wordBytes := by
    have hwb := spec.wordBytes_eq
    rcases spec.xlen_eq with hx | hx <;> rw [hx] at hwb <;> omega
  have hdiv : spec.wordBytes * (rb / spec.wordBytes) + rb % spec.wordBytes = rb :=
    Nat.div_add_mod rb spec.wordBytes
  obtain ⟨wordsEnd, ws1, wordsRes⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat spec.xlen low) spec.wordWidth 0 (rb / spec.wordBytes)
      state req.sp
      (by
        rw [lowNat, wWord]
        omega)
      (by
        rw [lowNat, wWord]
        exact Backend.SelTarget.writable_sub req.writable (by omega) (by omega))
  have spWords : wordsEnd.get .sp = some (BitVec.ofNat spec.xlen low) :=
    (wordsRes.1.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans req.sp
  obtain ⟨bytesEnd, ws2, bytesRes⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat spec.xlen low) spec.byteWidth
      (spec.wordBytes * (rb / spec.wordBytes)) (rb % spec.wordBytes) wordsEnd spWords
      (by
        rw [lowNat, wByte]
        omega)
      (by
        rw [lowNat, wByte]
        exact
          writable_of_regions wordsRes.1.writes.regions
            (Backend.SelTarget.writable_sub req.writable (by omega) (by omega)))
  have boundStart : spec.target.SpIn low top state :=
    spIn_of req.sp (by omega) ⟨Nat.le_refl _, by omega⟩
  refine
    ⟨bytesEnd,
      { runsIn :=
          (wordsRes.1.straight.runsIn boundStart).append
            (bytesRes.1.straight.runsIn (boundStart.of_sp wordsRes.1.straight.sp))
        writes := ⟨ws1 ++ ws2, (wordsRes.1.writes.trans bytesRes.1.writes).mono (by simp) (by simp)⟩
        sp := (bytesRes.1.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans spWords
        rootZero := readBytes_zero_of fun a lo hi => ?_ }⟩
  rw [bytesRes.2, wordsRes.2, lowNat, wWord, wByte, Nat.add_zero,
    show low + spec.wordBytes * (rb / spec.wordBytes) + 1 * (rb % spec.wordBytes) = low + rb by
      omega,
    ite_split (Nat.le_add_right _ _) (by omega)]
  have hmem : low ≤ a ∧ a < low + rb := ⟨lo, hi⟩
  simp [hmem]

/-- Preconditions for running the reactor's prologue from `start`. This is proof-only evidence. -/
public structure PrologueReq {spec : TargetSpec} (start : MachState spec.xlen)
    (top stackLow rb : Nat) : Prop where
  /-- `sp` starts at `top` -/
  sp : start.get .sp = some (BitVec.ofNat spec.xlen top)
  /-- the stack holds the reactor frame -/
  frame : stackLow + reactorStack rb ≤ top
  /-- `top` fits in `spec.xlen` bits -/
  below : top < 2 ^ spec.xlen
  /-- the stack region `[stackLow, top)` is writable -/
  writable : start.mem.writable stackLow (top - stackLow) = true

/-- Postcondition of running the reactor's prologue from `start` to `final`. This is proof-only
evidence. -/
public structure PrologueOut {spec : TargetSpec} (start final : MachState spec.xlen)
    (top rb : Nat) : Prop where
  /-- the prologue runs straight with `sp` inside `[top - reactorStack rb, top]` -/
  runsIn :
    spec.target.RunsIn (top - reactorStack rb) top
      (reactorPrefixWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes rb)
      start final
  /-- the prologue records its register and memory writes -/
  writes : ∃ regs words, spec.target.Writes regs words start final
  /-- `sp` ends at `top - reactorStack rb` -/
  sp : final.get .sp = some (BitVec.ofNat spec.xlen (top - reactorStack rb))
  /-- every callee-saved register is defined -/
  kept : ∀ r ∈ spec.target.keptRegs, (final.get r).isSome
  /-- the `rb` bytes of the root region are zeroed -/
  rootZero : final.mem.readBytes (top - reactorStack rb) rb = List.replicate rb 0

/-- The reactor's prologue runs from a state whose registers other than `sp` are undefined and
leaves the root buffer zeroed and all callee-saved registers defined. -/
public theorem prologue_state_of (spec : TargetSpec) {start : MachState spec.xlen}
    {top stackLow rb : Nat} (req : PrologueReq start top stackLow rb) :
    ∃ final, PrologueOut start final top rb := by
  have hframe := req.frame
  have hbelow := req.below
  have stack : reactorStack rb = 16 + roundUp16 rb := rfl
  have roundUp : rb ≤ roundUp16 rb ∧ roundUp16 rb < rb + 16 := by
    simp only [roundUp16]
    omega
  let low := top - reactorStack rb
  obtain ⟨zeroed, runZ, getZ⟩ := zeroRegs_runs spec zeroedRegs (by decide) start
  have zeros : ∀ r, r ∈ zeroedRegs → zeroed.get r = some 0 := fun r h => by
    have hz : r ≠ .zero := by
      rintro rfl
      exact absurd h (by decide)
    simp [getZ r, h, hz]
  obtain ⟨pushed, wordsPush, pushOut⟩ :=
    pushRecord_runs spec (state := zeroed) (top := top) (low := low) (high := top)
      ⟨by simpa [getZ, (by decide : Reg.sp ∉ zeroedRegs)] using req.sp, ⟨by omega, req.below⟩,
        ⟨by omega, Nat.le_refl _⟩, by
        rw [zeros _ (by decide)]
        rfl, by
        rw [zeros _ (by decide)]
        rfl,
        writable_of_regions (congrArg Memory.regions runZ.writes.mem_eq)
          (Backend.SelTarget.writable_sub req.writable (by omega) (by omega))⟩
  obtain ⟨moved, moveOut⟩ :=
    moveSp_runs spec (down := true) (low := low) (bytes := roundUp16 rb) (by omega)
      (by simpa [show low + roundUp16 rb = top - 16 by omega] using pushOut.sp)
  have spMove : moved.get .sp = some (BitVec.ofNat spec.xlen low) := by simpa using moveOut.spHeld
  have writableMoved :=
    writable_of_regions ((runZ.writes.trans pushOut.writes).trans moveOut.writes).regions
      req.writable
  obtain ⟨final, rootOut⟩ :=
    zeroRoot_runs spec (state := moved) (low := low) (top := top) (rb := rb)
      ⟨spMove, by omega, req.below,
        Backend.SelTarget.writable_sub writableMoved (by omega) (by omega)⟩
  obtain ⟨rootWords, rootWrites⟩ := rootOut.writes
  have boundStart : spec.target.SpIn low top start :=
    spIn_of req.sp (by omega) ⟨by omega, Nat.le_refl _⟩
  refine
    ⟨final,
      { runsIn :=
          (((runZ.straight.runsIn boundStart).append pushOut.runsIn).append
                (moveOut.runsIn.widen (Nat.le_refl _) (by omega))).append
            rootOut.runsIn
        writes := ⟨_, _, ((runZ.writes.trans pushOut.writes).trans moveOut.writes).trans rootWrites⟩
        sp := rootOut.sp
        kept := fun (r : Reg) member =>
          ((pushOut.writes.trans moveOut.writes).trans rootWrites).defRegs r
            (show (spec.target.regs zeroed r).isSome = true from by
              change (zeroed.get r).isSome = true
              rw [zeros r
                  ((by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ∈ zeroedRegs) r member)]
              rfl)
        rootZero := rootOut.rootZero }⟩

/-! ## The reactor's code on the machine -/

private abbrev pfx (spec : TargetSpec) : Nat → List (Instr spec.W) :=
  reactorPrefixWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth spec.wordBytes

private abbrev rinstrs (spec : TargetSpec) : ReactorStub → List (Instr spec.W) :=
  reactorInstrsWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth spec.wordBytes

private abbrev initIndex (spec : TargetSpec) (rootBytes : Nat) : Nat :=
  (pfx spec rootBytes).length

private abbrev loopIndex (spec : TargetSpec) (rootBytes : Nat) : Nat :=
  initIndex spec rootBytes + 2

/-- Indexing past the reactor prefix reaches the six-instruction call loop tail. -/
private theorem reactorInstrs_tail (spec : TargetSpec) (stub : ReactorStub) (k : Nat) :
    (rinstrs spec stub)[initIndex spec stub.rootBytes + k]? =
      ([.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step,
            .j 0] :
          List (Instr spec.W))[k]? := by
  simp only [rinstrs, reactorInstrsWith, initIndex, pfx]
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The reactor prefix occupies the front of `reactorInstrsWith`. -/
private theorem reactorInstrs_pieceAt (spec : TargetSpec) (stub : ReactorStub) :
    PieceAt (rinstrs spec stub) (pfx spec stub.rootBytes) 0 := fun i lt => by
  simp only [rinstrs, reactorInstrsWith, pfx, Nat.zero_add]
  rw [List.getElem?_append_left lt]
  simp

/-- The reactor prefix contains no labels. -/
private theorem reactorPrefix_noLabel (spec : TargetSpec) (rootBytes : Nat) :
    NoLabel (pfx spec rootBytes) := by
  have zero : NoLabel (W := spec.W) (zeroedRegs.map fun r => Instr.imm .addi r .zero 0) := by
    intro instr member l
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp member
    simp
  unfold pfx reactorPrefixWith zeroRootWith zeroStoresWith pushRecordWith
  simp [zero]

/-- The first occurrence of `.label l` in `instrs` is returned by `labelIndex`. -/
private theorem labelIndex_eq (spec : TargetSpec) {instrs : List (Instr spec.W)} {l k : Nat}
    (get : instrs[k]? = some (.label l))
    (before :
      ∀ (j : Nat) (h : j < instrs.length),
        j < k → ∀ instr, instrs[j] = instr → ∀ l', spec.target.ctl instr ≠ .label l') :
    spec.target.labelIndex instrs l = some k := by
  unfold Backend.SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  obtain ⟨length, isLabel⟩ := List.getElem?_eq_some_iff.mp get
  refine
    ⟨length, by
      rw [isLabel]
      simp, fun j lt => ?_⟩
  have := before j (by omega) lt _ rfl
  cases hctl : spec.target.ctl instrs[j] with
  | label l' => exact absurd hctl (this l')
  | _ => simp

/-- Label `0` in `reactorInstrsWith` lies at `loopIndex`. -/
private theorem reactorInstrs_labelIndex (spec : TargetSpec) (stub : ReactorStub) :
    spec.target.labelIndex (rinstrs spec stub) 0 = some (loopIndex spec stub.rootBytes) := by
  refine labelIndex_eq spec (reactorInstrs_tail spec stub 2) fun j length lt instr is l' => ?_
  have found : (rinstrs spec stub)[j]? = some instr := by rw [List.getElem?_eq_getElem length, is]
  by_cases inPrefix : j < (pfx spec stub.rootBytes).length
  · simp only [rinstrs, reactorInstrsWith, pfx, List.getElem?_append_left inPrefix] at found
    exact fun hctl => by
      have h := reactorPrefix_noLabel spec _ instr (List.mem_of_getElem? found) l'
      cases instr <;> simp at hctl
      subst hctl
      exact h rfl
  · have get := reactorInstrs_tail spec stub (j - (pfx spec stub.rootBytes).length)
    rw [show initIndex spec stub.rootBytes + (j - (pfx spec stub.rootBytes).length) = j
        by
        simp only [initIndex]
        omega,
      found] at get
    simp only [loopIndex, initIndex] at lt
    rcases
        (by omega :
          j - (pfx spec stub.rootBytes).length = 0 ∨ j - (pfx spec stub.rootBytes).length = 1) with
        same | same <;>
      · rw [same] at get
        simp at get
        subst get
        exact fun h => by cases h

/-! ## The reactor's code placed -/

/-- Setting `a0` sets `get .a0` to the written value. -/
private theorem get_setA0_self {xlen : Nat} (state : MachState xlen) (value pc : BitVec xlen) :
    ({ state.setReg .a0 value with pc } : MachState xlen).get .a0 = some value := by
  simp [MachState.get, MachState.setReg]

/-- Setting `a0` leaves every other register unchanged. -/
private theorem get_setA0_of_ne {xlen : Nat} (state : MachState xlen) (value pc : BitVec xlen)
    {r : Reg} (h : r ≠ .a0) :
    ({ state.setReg .a0 value with pc } : MachState xlen).get r = state.get r := by
  simp [MachState.get, MachState.setReg, h]

/-- Each plain selector instruction executes in a single machine step. -/
private theorem oneStep {spec : TargetSpec} (ls : LawsSpec spec) : spec.target.OneStep :=
  fun env placement instrs asm state pc instr _ placed hrun hpc hget plain ran =>
  Backend.SelTarget.runs_one_le
    (plain_step ls (site := ⟨⟨env, placement, instrs, asm⟩, state, pc, 0, instr⟩)
      ⟨placed, hrun, hpc, hget, plain, ran⟩)

/-- `ReactorLinkReady` holds when `cfg` uses the standard RISC-V reactor stub, step bounds, and
initial state, and satisfies `LinkTarget.Facts`. This is proof-only evidence. -/
public structure ReactorLinkReady {spec : TargetSpec} (cfg : LinkTargetSpec spec) : Prop where
  /-- the stub instructions equal `reactorInstrsWith` -/
  instrsEq :
    cfg.reactorInstrs =
      reactorInstrsWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes
  /-- the step bounds equal `reactorStepsWith` -/
  stepsEq :
    cfg.stubSteps =
      reactorStepsWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth
        spec.wordBytes
  /-- the initial state function equals `startState spec.xlen` -/
  startEq : cfg.start = startState spec.xlen
  /-- composition facts for `cfg.linkTarget` -/
  facts : LinkTarget.Facts cfg.linkTarget

/-- Stack bounds derived from `HeadlineRun.Assumptions` and `ReactorCode`. -/
private theorem reactor_stackFits {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (facts : LinkTarget.Facts cfg.linkTarget) {run : HeadlineRun}
    (assumptions : run.Assumptions cfg.linkTarget.target) (code : ReactorCode cfg.linkTarget run) :
    StackFits cfg.linkTarget run :=
  code.stackFits facts
    (fun _ => by
      simp only [LinkTargetSpec.linkTarget, reactorStack, roundUp16]
      omega)
    assumptions

/-- Unpacked fields of `Loader.StackPlaced` with named projections. This is proof-only evidence. -/
private structure StackInfo (config : Loader.LoadConfig) (loaded : Loader.Loaded) : Prop where
  /-- `stackTop` is 16-byte aligned -/
  aligned : config.stackTop % 16 = 0
  /-- `stackSize` does not exceed `stackTop` -/
  sized : config.stackSize ≤ config.stackTop
  /-- stack bottom lies at or above 4096 -/
  low : 4096 ≤ config.stackTop - config.stackSize
  /-- `loaded.stackPointer` equals `config.stackTop` -/
  spEq : loaded.stackPointer = config.stackTop
  /-- the stack region is writable -/
  writable : loaded.memory.writable (config.stackTop - config.stackSize) config.stackSize = true

/-- `load_stack` gives `StackInfo` for `run`. -/
private theorem stackInfo_of {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (assumptions : run.Assumptions cfg.linkTarget.target) : StackInfo run.config run.loaded := by
  have placed := load_stack (L := cfg.linkTarget) assumptions.loads
  simp only [Loader.StackPlaced] at placed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- The reactor's root address is 16-byte aligned. -/
private theorem reactor_rootAligned {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    {run : HeadlineRun} (assumptions : run.Assumptions cfg.linkTarget.target)
    (code : ReactorCode cfg.linkTarget run) : run.rootAddr cfg.linkTarget % 16 = 0 := by
  have info := stackInfo_of assumptions
  have aligned := info.aligned
  have sized := info.sized
  have fits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, LinkTargetSpec.linkTarget, reactorStack, roundUp16] at *
  omega

/-- Site data for entering `init` or `step` from the reactor stub. This is data. -/
private structure ReactorCallSite {spec : TargetSpec} (cfg : LinkTargetSpec spec)
    (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode cfg.linkTarget run
  /-- target callee `init` or `step` -/
  callee : Callee
  /-- machine state at `addi a0, sp, 0` -/
  state : MachState spec.xlen
  /-- instruction index of `addi a0, sp, 0` in the stub -/
  pc : Nat

/-- Preconditions for `reactor_enter_of`. This is proof-only evidence. -/
private structure ReactorCallReady {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    {run : HeadlineRun} (s : ReactorCallSite cfg run) : Prop where
  /-- headline assumptions hold -/
  assumptions : run.Assumptions cfg.linkTarget.target
  /-- the call reaches `s.callee` -/
  reaches : s.code.CallReaches s.callee
  /-- `s.state` is in the reactor frame -/
  frame : s.code.InFrame s.state
  /-- `pc` points to instruction `s.pc` -/
  atA : s.state.pc = codeAddr s.code.placement s.code.asm s.pc spec.xlen
  /-- instruction `s.pc` is `addi a0, sp, 0` -/
  getA : (rinstrs spec (run.stub cfg.linkTarget.width))[s.pc]? = some (.imm .addi .a0 .sp 0)
  /-- instruction `s.pc + 1` calls `s.callee.sym` -/
  getCall : (rinstrs spec (run.stub cfg.linkTarget.width))[s.pc + 1]? = some (.call s.callee.sym)

/-- Outcome of the two-instruction call sequence `addi a0, sp, 0` followed by `call callee`. This
is proof-only evidence. -/
private structure ReactorEnterOut {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    {run : HeadlineRun} (s : ReactorCallSite cfg run) (entry : MachState spec.xlen) : Prop where
  /-- the machine takes two steps from `s.state` to `entry` -/
  ran : cfg.linkTarget.stepN (run.env cfg.linkTarget) 2 s.state = some entry
  /-- `entry` has entered `s.callee` with return address at `s.pc + 2` -/
  entered :
    s.code.Entered s.callee (codeAddr s.code.placement s.code.asm (s.pc + 2) spec.xlen) entry
  /-- world events are unchanged -/
  world : entry.world = s.state.world
  /-- bytes at and above `rootAddr` are unchanged -/
  bytes : ∀ a, run.rootAddr cfg.linkTarget ≤ a → entry.mem.bytes a = s.state.mem.bytes a
  /-- `sp` stays at `rootAddr` throughout both steps -/
  within :
    cfg.linkTarget.SpWithin (run.env cfg.linkTarget) s.state 2 (run.rootAddr cfg.linkTarget)
      (run.rootAddr cfg.linkTarget)

/-- Bundled laws, selector patterns, and link readiness for the reactor proofs. This is a mix of
data and proof. -/
private structure ReactorCtx {spec : TargetSpec} (cfg : LinkTargetSpec spec) where
  /-- assembly laws for `spec` -/
  ls : LawsSpec spec
  /-- selector pattern proofs for `spec` -/
  pat : spec.target.Patterns
  /-- link configuration readiness and `LinkTarget.Facts` -/
  ready : ReactorLinkReady cfg

/-- Outcome of the single `addi a0, sp, 0` instruction before a reactor call. This is proof-only
evidence. -/
private structure LoadRootOut {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (s : ReactorCallSite cfg run) (mid : MachState spec.xlen) : Prop where
  /-- the instruction steps from `s.state` to `mid` -/
  stepped : spec.target.step (run.env cfg.linkTarget) s.state = some mid
  /-- `mid` remains inside the reactor frame -/
  frame : s.code.InFrame mid
  /-- `pc` advances to `s.pc + 1` -/
  pc : mid.pc = codeAddr s.code.placement s.code.asm (s.pc + 1) spec.xlen
  /-- `a0` holds `rootAddr` -/
  arg : mid.get .a0 = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget))
  /-- `sp` stays at `rootAddr` -/
  sp : mid.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget))
  /-- world events are unchanged -/
  world : mid.world = s.state.world
  /-- memory is unchanged -/
  mem : mid.mem = s.state.mem

/-- Executing `addi a0, sp, 0` loads `rootAddr` into `a0` and keeps the reactor frame intact. -/
private theorem reactor_loadRoot_step {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} {s : ReactorCallSite cfg run}
    (cready : ReactorCallReady s) : ∃ mid, LoadRootOut s mid := by
  have hsp : s.state.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) := by
    simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using cready.frame.sp
  have stepA : spec.target.step (run.env cfg.linkTarget) s.state = some _ :=
    plain_step ctx.ls (site :=
      ⟨⟨run.env cfg.linkTarget, s.code.placement, rinstrs spec (run.stub cfg.linkTarget.width),
          s.code.asm⟩,
        s.state, s.pc, 0, .imm .addi .a0 .sp 0⟩)
      ⟨⟨by
          simpa [LinkTargetSpec.linkTarget, linkTargetOf, ctx.ready.instrsEq] using
            s.code.assembled,
          s.code.aligned, ⟨s.code.bytes, s.code.patched, s.code.piece⟩, cready.frame.code⟩,
        cready.frame.running, cready.atA, cready.getA, rfl, by
        simp [TargetSpec.target, execBasic, hsp]
        rfl⟩
  let mid : MachState spec.xlen :=
    {
      s.state.setReg .a0
        (ImmOp.eval spec.xlen .addi (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) 0) with
      pc := codeAddr s.code.placement s.code.asm (s.pc + 1) spec.xlen }
  have hmidSp : mid.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) :=
    (get_setA0_of_ne s.state _ _ (by decide)).trans hsp
  refine
    ⟨mid,
      { stepped := stepA
        frame :=
          ⟨cready.frame.running, by
            show
              cfg.linkTarget.regs mid cfg.linkTarget.sp =
                some (BitVec.ofNat cfg.linkTarget.wordBits (run.rootAddr cfg.linkTarget))
            simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using hmidSp,
            fun (r : Reg) member => by
            have hne : r ≠ .a0 :=
              (by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ≠ .a0) r member
            show (mid.get r).isSome = true
            rw [get_setA0_of_ne s.state _ _ hne]
            exact cready.frame.kept r member, cready.frame.stack, fun _ => rfl, cready.frame.code⟩
        pc := rfl
        arg := by
          rw [get_setA0_self]
          simp [ImmOp.eval]
        sp := hmidSp
        world := rfl
        mem := rfl }⟩

/-- Executing `addi a0, sp, 0` followed by `call callee` enters `callee` in two steps with `a0`
holding `rootAddr`. -/
private theorem reactor_enter_of {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} {s : ReactorCallSite cfg run}
    (cready : ReactorCallReady s) : ∃ entry, ReactorEnterOut s entry := by
  have hlaws := laws ctx.ls
  have fits := reactor_stackFits ctx.ready.facts cready.assumptions s.code
  have hsp : s.state.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) := by
    simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using cready.frame.sp
  obtain ⟨mid, loadOut⟩ := reactor_loadRoot_step ctx cready
  have hcallAt :
    (cfg.linkTarget.reactorInstrs (run.stub cfg.linkTarget.width))[s.pc + 1]? =
      some (cfg.linkTarget.kit.call s.callee.sym) := by
    dsimp only [LinkTargetSpec.linkTarget, linkTargetOf, TargetSpec.kit, kitWith]
    rw [ctx.ready.instrsEq]
    exact cready.getCall
  obtain ⟨entry, callOut⟩ :=
    ReactorCode.call_enters (L := cfg.linkTarget)
      ⟨hlaws, ctx.pat, fits, reactor_rootAligned cready.assumptions s.code, by
        simp [LinkTargetSpec.linkTarget]⟩
      s.code ⟨cready.reaches, loadOut.frame, loadOut.pc, hcallAt, ⟨.a0, rfl, loadOut.arg⟩⟩
  have hbelow : run.rootAddr cfg.linkTarget < 2 ^ spec.xlen := by
    have hb : run.config.stackTop < 2 ^ spec.xlen := by
      simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using fits.belowBits
    have hroot := fits.root
    omega
  have stepA : cfg.linkTarget.step (run.env cfg.linkTarget) s.state = some mid := loadOut.stepped
  have ran1 : cfg.linkTarget.stepN (run.env cfg.linkTarget) 1 s.state = some mid := by
    show (cfg.linkTarget.step (run.env cfg.linkTarget) s.state).bind some = _
    rw [stepA]
    rfl
  refine
    ⟨entry,
      { ran := by
          show
            (cfg.linkTarget.step (run.env cfg.linkTarget) s.state).bind
                (cfg.linkTarget.stepN (run.env cfg.linkTarget) 1) =
              _
          rw [stepA]
          show (cfg.linkTarget.step (run.env cfg.linkTarget) mid).bind some = _
          rw [callOut.stepped]
          rfl
        entered := callOut.entered
        world := callOut.world.trans loadOut.world
        bytes := fun a ha =>
          (callOut.memKept a ha).trans (congrArg (fun m => m.bytes a) loadOut.mem)
        within :=
          Backend.SelTarget.SpWithin.append
            (Backend.SelTarget.SpWithin.one
              ⟨_, spIn_of hsp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩, loadOut.stepped,
                spIn_of loadOut.sp (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩⟩)
            ⟨_, ran1, callOut.spWithin⟩ }⟩

/-- Outcome of running the reactor prologue on the machine up to `initIndex`. This is proof-only
evidence. -/
private structure ReactorPrologueOut {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    {run : HeadlineRun} (code : ReactorCode cfg.linkTarget run) (steps : Nat)
    (state : MachState spec.xlen) : Prop where
  /-- step count is at most the prefix length -/
  fewer : steps ≤ (pfx spec (run.rootBytes cfg.linkTarget.width)).length
  /-- the machine runs from `start` to `state` in `steps` steps -/
  ran :
    cfg.linkTarget.stepN (run.env cfg.linkTarget) steps (cfg.linkTarget.start run.loaded) =
      some state
  /-- `state` is in the reactor frame -/
  frame : code.InFrame state
  /-- `pc` points to `initIndex` -/
  atInit :
    state.pc =
      codeAddr code.placement code.asm (initIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen
  /-- world events match the starting state -/
  world : state.world = (cfg.linkTarget.start run.loaded).world
  /-- the root buffer is zeroed -/
  rootZero :
    state.mem.readBytes (run.rootAddr cfg.linkTarget) (run.rootBytes cfg.linkTarget.width) =
      List.replicate (run.rootBytes cfg.linkTarget.width) 0
  /-- `sp` stayed inside `[rootAddr, stackTop]` throughout the prologue -/
  within :
    cfg.linkTarget.SpWithin (run.env cfg.linkTarget) (cfg.linkTarget.start run.loaded) steps
      (run.rootAddr cfg.linkTarget) run.config.stackTop

/-- The initial loaded stack region is writable over `[stackTop - stackSize, stackTop)`. -/
private theorem startStack_writable {spec : TargetSpec} {run : HeadlineRun}
    (info : StackInfo run.config run.loaded) :
    (startState spec.xlen run.loaded).mem.writable (run.config.stackTop - run.config.stackSize)
        (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
      true := by
  have hlow := info.low
  rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
      by omega]
  exact info.writable

/-- Running the reactor prologue on the machine reaches `initIndex` with the root buffer zeroed and
all callee-saved registers defined. -/
private theorem reactor_prologue_runs {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} (assumptions : run.Assumptions cfg.linkTarget.target)
    (code : ReactorCode cfg.linkTarget run) :
    ∃ steps state, ReactorPrologueOut code steps state := by
  have hlaws := laws ctx.ls
  have fits := reactor_stackFits ctx.ready.facts assumptions code
  have info := stackInfo_of assumptions
  have hlow := info.low
  have hbelow : run.config.stackTop < 2 ^ spec.xlen := by
    simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using fits.belowBits
  have hinitFits :
    reactorStack (run.rootBytes cfg.linkTarget.width) + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  let start : MachState spec.xlen := startState spec.xlen run.loaded
  have hstart : cfg.linkTarget.start run.loaded = start := congrFun ctx.ready.startEq run.loaded
  have writableStart := startStack_writable (spec := spec) info
  obtain ⟨final, proOut⟩ :=
    prologue_state_of spec (start := start) (top := run.config.stackTop) (stackLow :=
      run.config.stackTop - run.config.stackSize) (rb := run.rootBytes cfg.linkTarget.width)
      ⟨by simp [start, MachState.get, startState, info.spEq], by omega, hbelow, writableStart⟩
  obtain ⟨_, _, writes⟩ := proOut.writes
  obtain ⟨steps, fewer, hrun⟩ :=
    Backend.SelTarget.RunsIn.machine_le hlaws (oneStep ctx.ls) (site :=
      ⟨run.env cfg.linkTarget, code.placement, rinstrs spec (run.stub cfg.linkTarget.width),
        code.asm, run.config.stackTop - reactorStack (run.rootBytes cfg.linkTarget.width),
        run.config.stackTop⟩)
      (slice := ⟨_, 0, start, final⟩)
      ⟨proOut.runsIn, reactorInstrs_pieceAt spec (run.stub cfg.linkTarget.width),
        ⟨by
          simpa [LinkTargetSpec.linkTarget, linkTargetOf, ctx.ready.instrsEq] using code.assembled,
          code.aligned, ⟨code.bytes, code.patched, code.piece⟩, code.codeIn⟩,
        rfl⟩
  have atStart :
    spec.target.withPc start (codeAddr code.placement code.asm 0 spec.xlen) = start := by
    rw [show codeAddr code.placement code.asm 0 spec.xlen = start.pc from code.start]
  obtain ⟨ran, within⟩ := hrun
  rw [atStart, Nat.zero_add] at ran
  rw [atStart] at within
  exact
    ⟨steps,
      spec.target.withPc final
        (codeAddr code.placement code.asm (initIndex spec (run.rootBytes cfg.linkTarget.width))
          spec.xlen),
      { fewer := fewer
        ran := by
          rw [hstart]
          exact ran
        frame :=
          ⟨writes.exitStatus, proOut.sp, proOut.kept,
            writable_of_regions writes.regions writableStart, fun _ => rfl,
            code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN hlaws _ ran)⟩
        atInit := hlaws.pc_withPc final _
        world := by
          rw [hstart]
          exact writes.world
        rootZero := proOut.rootZero
        within := by
          rw [hstart]
          exact within }⟩

/-- Preconditions for `reactor_initEnters`. This is proof-only evidence. -/
private structure InitEntersReq {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (code : ReactorCode cfg.linkTarget run) : Prop where
  /-- headline assumptions hold -/
  assumptions : run.Assumptions cfg.linkTarget.target
  /-- the call reaches `init` -/
  reaches : code.CallReaches code.init

/-- Outcome of `reactor_initEnters` matching the `initEnters` field of `ReactorRun`. This is
proof-only evidence. -/
private structure InitEntersOut {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (code : ReactorCode cfg.linkTarget run) (steps : Nat) (entry : MachState spec.xlen) : Prop where
  /-- at least one step is taken -/
  pos : 0 < steps
  /-- step count fits the stub's init bound -/
  leBound : steps ≤ (cfg.linkTarget.stubSteps (run.rootBytes cfg.linkTarget.width)).1
  /-- the machine reaches `entry` in `steps` steps -/
  ran :
    cfg.linkTarget.stepN (run.env cfg.linkTarget) steps (cfg.linkTarget.start run.loaded) =
      some entry
  /-- `entry` has entered `init` with return address at `loopIndex` -/
  entered :
    code.Entered code.init
      (codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen)
      entry
  /-- world events match the starting state -/
  world : cfg.linkTarget.world entry = cfg.linkTarget.world (cfg.linkTarget.start run.loaded)
  /-- the root buffer is zeroed -/
  rootZero :
    (cfg.linkTarget.mem entry).readBytes (run.rootAddr cfg.linkTarget)
        (run.rootBytes cfg.linkTarget.width) =
      List.replicate (run.rootBytes cfg.linkTarget.width) 0
  /-- `sp` stayed inside `[rootAddr, stackTop]` -/
  within :
    cfg.linkTarget.SpWithin (run.env cfg.linkTarget) (cfg.linkTarget.start run.loaded) steps
      (run.rootAddr cfg.linkTarget) run.config.stackTop

/-- Running the prologue followed by `addi a0, sp, 0; call init` enters `init` within the stub's
init step bound. -/
private theorem reactor_initEnters {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} {code : ReactorCode cfg.linkTarget run}
    (req : InitEntersReq code) : ∃ steps entry, InitEntersOut code steps entry := by
  have fits := reactor_stackFits ctx.ready.facts req.assumptions code
  obtain ⟨steps, state, pro⟩ := reactor_prologue_runs ctx req.assumptions code
  obtain ⟨entry, entOut⟩ :=
    reactor_enter_of ctx (s :=
      ⟨code, code.init, state, initIndex spec (run.rootBytes cfg.linkTarget.width)⟩)
      ⟨req.assumptions, req.reaches, pro.frame, pro.atInit,
        reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 0, by
        rw [code.initSym]
        exact reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 1⟩
  have hsteps :
    (cfg.linkTarget.stubSteps (run.rootBytes cfg.linkTarget.width)).1 =
      (pfx spec (run.rootBytes cfg.linkTarget.width)).length + 2 := by
    simp [LinkTargetSpec.linkTarget, ctx.ready.stepsEq, reactorStepsWith, pfx]
  have hroot := fits.root
  exact
    ⟨steps + 2, entry,
      { pos := by omega
        leBound := by
          rw [hsteps]
          exact Nat.add_le_add_right pro.fewer 2
        ran := by
          rw [Backend.SelTarget.stepN_add, pro.ran]
          exact entOut.ran
        entered := entOut.entered
        world := entOut.world.trans pro.world
        rootZero :=
          (Memory.readBytes_congr (mem := state.mem) fun i _ =>
                entOut.bytes _ (Nat.le_add_right _ _)).trans
            pro.rootZero
        within :=
          Backend.SelTarget.SpWithin.append (pro.within.widen (Nat.le_refl _) (Nat.le_refl _))
            ⟨_, pro.ran, entOut.within.widen (Nat.le_refl _) (by omega)⟩ }⟩

/-- Site data for stepping from the loop label or return point of `step`. This is data. -/
private structure ReactorLoopSite {spec : TargetSpec} (cfg : LinkTargetSpec spec)
    (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode cfg.linkTarget run
  /-- current machine state -/
  state : MachState spec.xlen

/-- Preconditions for `reactor_stepEnters`. This is proof-only evidence. -/
private structure StepEntersReq {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (s : ReactorLoopSite cfg run) : Prop where
  /-- headline assumptions hold -/
  assumptions : run.Assumptions cfg.linkTarget.target
  /-- the call reaches `step` -/
  reaches : s.code.CallReaches s.code.step
  /-- `s.state` is in the reactor frame -/
  frame : s.code.InFrame s.state
  /-- `pc` points to `loopIndex` -/
  atLoop :
    s.state.pc =
      codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen

/-- Outcome of `reactor_stepEnters` matching the `stepEnters` field of `ReactorRun`. This is
proof-only evidence. -/
private structure StepEntersOut {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (s : ReactorLoopSite cfg run) (steps : Nat) (entry : MachState spec.xlen) : Prop where
  /-- at least one step is taken -/
  pos : 0 < steps
  /-- step count plus tail jump fits the stub's step bound -/
  leBound : steps + 1 ≤ (cfg.linkTarget.stubSteps (run.rootBytes cfg.linkTarget.width)).2
  /-- the machine reaches `entry` in `steps` steps -/
  ran : cfg.linkTarget.stepN (run.env cfg.linkTarget) steps s.state = some entry
  /-- `entry` has entered `step` with return address at `loopIndex + 3` -/
  entered :
    s.code.Entered s.code.step
      (codeAddr s.code.placement s.code.asm
        (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3) spec.xlen)
      entry
  /-- world events are unchanged -/
  world : entry.world = s.state.world
  /-- bytes at and above `rootAddr` are unchanged -/
  bytes : ∀ a, run.rootAddr cfg.linkTarget ≤ a → entry.mem.bytes a = s.state.mem.bytes a
  /-- `sp` stays at `rootAddr` -/
  within :
    cfg.linkTarget.SpWithin (run.env cfg.linkTarget) s.state steps (run.rootAddr cfg.linkTarget)
      (run.rootAddr cfg.linkTarget)

/-- From `loopIndex`, the stub enters `step` in two steps with return address `loopIndex + 3`. -/
private theorem reactor_stepEnters {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} {s : ReactorLoopSite cfg run}
    (req : StepEntersReq s) : ∃ steps entry, StepEntersOut s steps entry := by
  have hloop :
    codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen =
      codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 1)
        spec.xlen := by
    have hcodeAsm :
      spec.assemble (rinstrs spec (run.stub cfg.linkTarget.width)) = .ok s.code.asm := by
      simpa [LinkTargetSpec.linkTarget, linkTargetOf, ctx.ready.instrsEq] using s.code.assembled
    have hasm :
      (ctx.ls.fixedAsm (asmLong ctx.ls (rinstrs spec (run.stub cfg.linkTarget.width)))).assemble
          (rinstrs spec (run.stub cfg.linkTarget.width)) =
        .ok s.code.asm := by
      simpa [ctx.ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong] using hcodeAsm
    simp only [Backend.SelTarget.codeAddr, loopIndex,
      Backend.FixedAsm.offset_succ ⟨_, _, hasm⟩
          ⟨_, _, reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 2⟩,
      LawsSpec.fixedAsm, fixedAsmWith]
    rfl
  obtain ⟨entry, entOut⟩ :=
    reactor_enter_of ctx (s :=
      ⟨s.code, s.code.step, s.state, loopIndex spec (run.rootBytes cfg.linkTarget.width) + 1⟩)
      ⟨req.assumptions, req.reaches, req.frame, req.atLoop.trans hloop,
        reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 3, by
        rw [s.code.stepSym]
        exact reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 4⟩
  have hsteps : (cfg.linkTarget.stubSteps (run.rootBytes cfg.linkTarget.width)).2 = 3 := by
    simp [LinkTargetSpec.linkTarget, ctx.ready.stepsEq, reactorStepsWith]
  exact
    ⟨2, entry,
      { pos := by omega
        leBound := by
          rw [hsteps]
          omega
        ran := entOut.ran
        entered := entOut.entered
        world := entOut.world
        bytes := entOut.bytes
        within := entOut.within }⟩

/-- Preconditions for `reactor_stepReturns`. This is proof-only evidence. -/
private structure StepReturnsReq {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (s : ReactorLoopSite cfg run) : Prop where
  /-- headline assumptions hold -/
  assumptions : run.Assumptions cfg.linkTarget.target
  /-- `s.state` is in the reactor frame -/
  frame : s.code.InFrame s.state
  /-- `pc` points to `loopIndex + 3` -/
  atRet :
    s.state.pc =
      codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3)
        spec.xlen

/-- Outcome of `reactor_stepReturns` matching the `stepReturns` field of `ReactorRun`. This is
proof-only evidence. -/
private structure StepReturnsOut {spec : TargetSpec} {cfg : LinkTargetSpec spec} {run : HeadlineRun}
    (s : ReactorLoopSite cfg run) (steps : Nat) (next : MachState spec.xlen) : Prop where
  /-- at most one step is taken -/
  leOne : steps ≤ 1
  /-- the machine reaches `next` in `steps` steps -/
  ran : cfg.linkTarget.stepN (run.env cfg.linkTarget) steps s.state = some next
  /-- `next` remains in the reactor frame -/
  frame : s.code.InFrame next
  /-- `pc` returns to `loopIndex` -/
  pc :
    next.pc =
      codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen
  /-- world events are unchanged -/
  world : next.world = s.state.world
  /-- memory is unchanged -/
  mem : next.mem = s.state.mem
  /-- `sp` stays at `rootAddr` -/
  within :
    cfg.linkTarget.SpWithin (run.env cfg.linkTarget) s.state steps (run.rootAddr cfg.linkTarget)
      (run.rootAddr cfg.linkTarget)

/-- After `step` returns to `loopIndex + 3`, the trailing `j 0` jumps back to `loopIndex` in one
step. -/
private theorem reactor_stepReturns {spec : TargetSpec} {cfg : LinkTargetSpec spec}
    (ctx : ReactorCtx cfg) {run : HeadlineRun} {s : ReactorLoopSite cfg run}
    (req : StepReturnsReq s) : ∃ steps next, StepReturnsOut s steps next := by
  have fits := reactor_stackFits ctx.ready.facts req.assumptions s.code
  have hbelow : run.rootAddr cfg.linkTarget < 2 ^ spec.xlen := by
    have hb : run.config.stackTop < 2 ^ spec.xlen := by
      simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using fits.belowBits
    have hroot := fits.root
    omega
  have stepped :=
    j_step ctx.ls (site :=
      ⟨⟨run.env cfg.linkTarget, s.code.placement, rinstrs spec (run.stub cfg.linkTarget.width),
          s.code.asm⟩,
        s.state, loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3, 0, .j 0⟩)
      ⟨⟨by
          simpa [LinkTargetSpec.linkTarget, linkTargetOf, ctx.ready.instrsEq] using
            s.code.assembled,
          s.code.aligned, ⟨s.code.bytes, s.code.patched, s.code.piece⟩, req.frame.code⟩,
        req.frame.running, req.atRet, by
        simpa [loopIndex, initIndex, Nat.add_assoc] using
          reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 5,
        reactorInstrs_labelIndex spec (run.stub cfg.linkTarget.width)⟩
  have hsp' : s.state.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) := by
    simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using
      (show cfg.linkTarget.regs s.state cfg.linkTarget.sp = _ from req.frame.sp)
  have spAt := spIn_of (spec := spec) hsp' (by omega) ⟨Nat.le_refl _, Nat.le_refl _⟩
  let next : MachState spec.xlen :=
    { s.state with
      pc :=
        codeAddr s.code.placement s.code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
          spec.xlen }
  have step' : spec.target.step (run.env cfg.linkTarget) s.state = some next := stepped
  have ran : cfg.linkTarget.stepN (run.env cfg.linkTarget) 1 s.state = some next := by
    show (spec.target.step (run.env cfg.linkTarget) s.state).bind some = _
    rw [step']
    rfl
  exact
    ⟨1, next,
      { leOne := Nat.le_refl _
        ran := ran
        frame :=
          ⟨req.frame.running, req.frame.sp, req.frame.kept, req.frame.stack, req.frame.defined,
            req.frame.code⟩
        pc := rfl
        world := rfl
        mem := rfl
        within := Backend.SelTarget.SpWithin.one ⟨_, spAt, stepped, spAt⟩ }⟩

/-- RISC-V executes its own reactor loop, entering `init`, looping through `step`, and jumping back
to the loop label after each return. -/
public def reactorRun_of {spec : TargetSpec} (ls : LawsSpec spec) (pat : spec.target.Patterns)
    {cfg : LinkTargetSpec spec} (ready : ReactorLinkReady cfg) : ReactorRun cfg.linkTarget
    where
  loopAddr := fun {run} code =>
    codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width)) spec.xlen
  stepRet := fun {run} code =>
    codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3)
      spec.xlen
  tailSteps := fun _ => 1
  frameHoldsRoot := fun rootBytes => by
    dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
    simp only [reactorStack, roundUp16]
    omega
  start := fun {run} assumptions => by
    have info := stackInfo_of assumptions
    have hstart := congrFun ready.startEq run.loaded
    exact
      ⟨by
        show (cfg.start run.loaded).exitStatus = none
        rw [hstart]
        rfl, by
        show (cfg.start run.loaded).world = []
        rw [hstart]
        rfl, by
        show (cfg.start run.loaded).get .sp = _
        rw [hstart]
        simp [LinkTargetSpec.linkTarget, linkTargetOf, MachState.get, startState, info.spEq]⟩
  initEnters := fun {run} assumptions code reaches => by
    obtain ⟨steps, entry, out⟩ := reactor_initEnters ⟨ls, pat, ready⟩ ⟨assumptions, reaches⟩
    exact
      ⟨steps, entry, out.pos, out.leBound, out.ran, out.entered, out.world, out.rootZero,
        out.within⟩
  stepEnters := fun {run} assumptions code reaches state frame atLoop => by
    obtain ⟨steps, entry, out⟩ :=
      reactor_stepEnters ⟨ls, pat, ready⟩ (s := ⟨code, state⟩) ⟨assumptions, reaches, frame, atLoop⟩
    exact
      ⟨steps, entry, out.pos, out.leBound, out.ran, out.entered, out.world, out.bytes, out.within⟩
  stepReturns := fun {run} assumptions code state frame atRet => by
    obtain ⟨steps, next, out⟩ :=
      reactor_stepReturns ⟨ls, pat, ready⟩ (s := ⟨code, state⟩) ⟨assumptions, frame, atRet⟩
    exact ⟨steps, next, out.leOne, out.ran, out.frame, out.pc, out.world, out.mem, out.within⟩

end Millipede.RV
