module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Backend.SelCount
import Millipede.Backend.ReactorMem
public import Millipede.Target.RV.LinkFacts
public import Millipede.Target.RV.SelPatternsEnter

/-!
# Shared RISC-V reactor run

`prologue_state_of` and `reactorRun_of` prove `ReactorRun` once for any RISC-V `LawsSpec`, using
`Backend.ReactorMem` for zero-store loops, zeroed memory ranges, and stack placement.
-/

namespace Millipede.RV

open Millipede.Backend (Placement AsmOut inRange roundUp16)
open Millipede.Backend.ReactorMem
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt stepN)
open Millipede.Link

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

/-- Preconditions for zeroing `count` values of width `width` at `sp + start`. This is proof-only
evidence. -/
private structure ZeroStoresReady {spec : TargetSpec} (rsp : BitVec spec.xlen) (width : spec.W)
    (start count : Nat) (state : MachState spec.xlen) : Prop where
  /-- `sp` holds `rsp` -/
  held : state.get .sp = some rsp
  /-- the zeroed range fits below `2 ^ spec.xlen` -/
  fits : rsp.toNat + start + spec.wBytes width * count < 2 ^ spec.xlen
  /-- the zeroed range is writable -/
  writable : state.mem.writable (rsp.toNat + start) (spec.wBytes width * count) = true

/-- Zero stores of `width` bytes at `sp + start + width * i` for `i < count` clear the bytes they
cover and modify only register `t4`. -/
private theorem zeroStores_runs (spec : TargetSpec) {rsp : BitVec spec.xlen} {width : spec.W}
    {start count : Nat} {state : MachState spec.xlen}
    (ready : ZeroStoresReady rsp width start count state) :
    ∃ next,
      (∃ words,
          Runs spec (zeroStoresWith spec.xlen spec.nDigits spec.wBytes width start count) [.t4]
            words state next) ∧
        ZeroMem state.mem next.mem (rsp.toNat + start) (spec.wBytes width * count) := by
  let loop : ZeroLoop (MachState spec.xlen) :=
    { memOf := MachState.mem
      start := state
      base := rsp.toNat + start
      stride := spec.wBytes width
      limit := 2 ^ spec.xlen
      Rel := fun iter cur =>
        ∃ words,
          Runs spec (zeroStoresWith spec.xlen spec.nDigits spec.wBytes width start iter) [.t4] words
            state cur
      rel_zero := ⟨[], .nil state⟩
      step := fun iter mid hRel _ hFits hWr => by
        obtain ⟨words, hRun⟩ := hRel
        have heldM : mid.get .sp = some rsp :=
          (hRun.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans ready.held
        have addr :
          (rsp + BitVec.ofNat spec.xlen (start + spec.wBytes width * iter)).toNat =
            rsp.toNat + (start + spec.wBytes width * iter) :=
          Backend.SelTarget.wordAt_addr rsp (by omega)
        have hWr' :
          mid.mem.writable (rsp.toNat + (start + spec.wBytes width * iter)) (spec.wBytes width) =
            true := by
          simpa [Nat.add_assoc] using hWr
        obtain ⟨stored, store, memEq⟩ :=
          storeAt_runs (spec := spec) (state := mid)
            ⟨width, .sp, .zero, rsp, 0, start + spec.wBytes width * iter⟩
            ⟨show Reg.sp ∉ [Reg.t4] by decide, show Reg.zero ∉ [Reg.t4] by decide, heldM, by simp,
              by
              dsimp only
              rwa [addr]⟩
        refine
          ⟨stored,
            ⟨words ++ [(rsp + BitVec.ofNat spec.xlen (start + spec.wBytes width * iter)).toNat], by
              rw [zeroStoresWith, List.range_succ, List.flatMap_append, List.flatMap_singleton]
              exact (hRun.append store).mono (by simp) (by simp)⟩,
            by
            rw [memEq, addr, ← Nat.add_assoc]
            exact
              ZeroMem.of_writeNat mid.mem (rsp.toNat + start + spec.wBytes width * iter)
                (spec.wBytes width)⟩ }
  exact loop.run count ready.fits ready.writable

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

/-- Storing `src` into the 16-byte frame record at `top - 16 + off` writes one word. -/
private theorem record_word_store {spec : TargetSpec} {state : MachState spec.xlen} {src : Reg}
    {v : BitVec spec.xlen} {top off : Nat} :
    state.get .sp = some (BitVec.ofNat spec.xlen (top - 16)) →
      state.get src = some v →
      16 ≤ top ∧ top < 2 ^ spec.xlen ∧ off + spec.wordBytes ≤ 16 →
      state.mem.writable (top - 16) 16 = true →
      Runs spec [.store spec.wordWidth src .sp (off : Int)] []
        [(BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (off : Int)).toNat] state
        { state with
          mem :=
            state.mem.writeNat
              (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (off : Int)).toNat
              (spec.wBytes spec.wordWidth) v.toNat } := by
  intro hsp hsrc hfits hwr
  have aOff := addr_add (xlen := spec.xlen) (a := top - 16) (k := off) (by omega)
  exact
    Runs.store (spec := spec) (state := state) (step :=
      ⟨spec.wordWidth, src, .sp, (off : Int), v, BitVec.ofNat spec.xlen (top - 16)⟩)
      ⟨hsrc, hsp, by
        rw [aOff, spec.wBytes_word]
        exact Backend.SelTarget.writable_sub hwr (by omega) (by omega)⟩

/-- Pushing the frame record moves `sp` down by 16 bytes, stores `s0` and `ra`, and points `s0` at
the top of the record. -/
private theorem pushRecord_runs (spec : TargetSpec) {state : MachState spec.xlen}
    {top low high : Nat} (req : PushRecordReq state top low high) :
    ∃ next words, PushRecordOut state next top low high words := by
  have ⟨h16, htop⟩ := req.fits
  have ⟨hlo, hhi⟩ := req.bounds
  have hwbLe : spec.wordBytes ≤ 8 := by
    have hwb := spec.wordBytes_eq
    rcases spec.xlen_eq with hx | hx <;> rw [hx] at hwb <;> omega
  obtain ⟨v0, h0⟩ := Option.isSome_iff_exists.mp req.s0
  obtain ⟨v1, h1⟩ := Option.isSome_iff_exists.mp req.ra
  obtain ⟨down, mOut⟩ :=
    moveSp_runs spec (down := true) (low := top - 16) (bytes := 16) (by omega)
      (by simpa [show top - 16 + 16 = top by omega] using req.sp)
  have spDown : down.get .sp = some (BitVec.ofNat spec.xlen (top - 16)) := by
    simpa using mOut.spHeld
  have regsDown : ∀ r, r ≠ .sp → r ≠ .t4 → down.get r = state.get r := fun r h h' =>
    mOut.writes.regs r (show r ∉ ([Reg.sp, Reg.t4] : List Reg) by simp [h, h'])
  have wrDown :=
    writable_of_regions (congrArg Memory.regions mOut.writes.mem_eq) req.writable (Nat.le_refl _)
      (Nat.le_refl _)
  have boundDown : spec.target.SpIn low high down := spIn_of spDown (by omega) ⟨by omega, by omega⟩
  have st0 :=
    record_word_store (off := 0) spDown ((regsDown .s0 (by decide) (by decide)).trans h0)
      ⟨h16, htop, by omega⟩ wrDown
  let n0 : MachState spec.xlen :=
    { down with
      mem :=
        down.mem.writeNat (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen 0).toNat
          (spec.wBytes spec.wordWidth) v0.toNat }
  have st1 :=
    record_word_store (state := n0) (off := spec.wordBytes) spDown
      ((regsDown .ra (by decide) (by decide)).trans h1) ⟨h16, htop, by omega⟩
      (writable_of_regions st0.writes.regions wrDown (Nat.le_refl _) (Nat.le_refl _))
  let n1 : MachState spec.xlen :=
    { n0 with
      mem :=
        n0.mem.writeNat
          (BitVec.ofNat spec.xlen (top - 16) + BitVec.ofInt spec.xlen (spec.wordBytes : Int)).toNat
          (spec.wBytes spec.wordWidth) v1.toNat }
  have st2 :=
    Runs.imm (spec := spec) (state := n1) (step :=
      ⟨.addi, .s0, .sp, 16, BitVec.ofNat spec.xlen (top - 16)⟩)
      ⟨spDown, show Reg.s0 ≠ Reg.sp by decide⟩
  dsimp only at st2
  have hcode :
    pushRecordWith spec.wordWidth spec.wordBytes =
      moveSpWith spec.xlen spec.nDigits true 16 ++
        [.store spec.wordWidth .s0 .sp 0, .store spec.wordWidth .ra .sp (spec.wordBytes : Int),
          .imm .addi .s0 .sp 16] := by
    simp [pushRecordWith, moveSpWith]
  exact
    ⟨_, _,
      { runsIn := by
          rw [hcode]
          exact
            (mOut.runsIn.widen hlo (by omega)).append
              ((st0.straight.runsIn boundDown).append
                ((st1.straight.runsIn (boundDown.of_sp rfl)).append
                  (st2.straight.runsIn (boundDown.of_sp rfl))))
        writes :=
          (mOut.writes.trans ((st0.writes.trans st1.writes).trans st2.writes)).mono
            (by simp [TargetSpec.target]) (fun _ h => h)
        sp := (st2.writes.regs .sp (show Reg.sp ∉ ([Reg.s0] : List Reg) by decide)).trans spDown }⟩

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
  have hdiv : spec.wordBytes * (rb / spec.wordBytes) + rb % spec.wordBytes = rb :=
    Nat.div_add_mod rb spec.wordBytes
  obtain ⟨wordsEnd, wordsPair, wordsZm⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat spec.xlen low) (width := spec.wordWidth) (start := 0)
      (count := rb / spec.wordBytes) (state := state)
      ⟨req.sp, by
        rw [lowNat, wWord]
        omega, by
        rw [lowNat, wWord]
        exact Backend.SelTarget.writable_sub req.writable (by omega) (by omega)⟩
  obtain ⟨ws1, wordsRun⟩ := wordsPair
  have spWords : wordsEnd.get .sp = some (BitVec.ofNat spec.xlen low) :=
    (wordsRun.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans req.sp
  obtain ⟨bytesEnd, bytesPair, bytesZm⟩ :=
    zeroStores_runs spec (rsp := BitVec.ofNat spec.xlen low) (width := spec.byteWidth) (start :=
      spec.wordBytes * (rb / spec.wordBytes)) (count := rb % spec.wordBytes) (state := wordsEnd)
      ⟨spWords, by
        rw [lowNat, wByte]
        omega, by
        rw [lowNat, wByte]
        exact wordsZm.writable req.writable (by omega) (by omega)⟩
  obtain ⟨ws2, bytesRun⟩ := bytesPair
  have zmAll : ZeroMem state.mem bytesEnd.mem low rb := by
    rw [← hdiv]
    rw [lowNat, Nat.add_zero, wWord] at wordsZm
    rw [lowNat, wByte, Nat.one_mul] at bytesZm
    exact wordsZm.append bytesZm
  have boundStart : spec.target.SpIn low top state :=
    spIn_of req.sp (by omega) ⟨Nat.le_refl _, by omega⟩
  refine
    ⟨bytesEnd,
      { runsIn :=
          (wordsRun.straight.runsIn boundStart).append
            (bytesRun.straight.runsIn (boundStart.of_sp wordsRun.straight.sp))
        writes := ⟨ws1 ++ ws2, (wordsRun.writes.trans bytesRun.writes).mono (by simp) (by simp)⟩
        sp := (bytesRun.writes.regs .sp (show Reg.sp ∉ [Reg.t4] by decide)).trans spWords
        rootZero := zmAll.readBytes }⟩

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
        writable_of_regions (congrArg Memory.regions runZ.writes.mem_eq) req.writable (by omega)
          (by omega)⟩
  obtain ⟨moved, moveOut⟩ :=
    moveSp_runs spec (down := true) (low := low) (bytes := roundUp16 rb) (by omega)
      (by simpa [show low + roundUp16 rb = top - 16 by omega] using pushOut.sp)
  have spMove : moved.get .sp = some (BitVec.ofNat spec.xlen low) := by simpa using moveOut.spHeld
  obtain ⟨final, rootOut⟩ :=
    zeroRoot_runs spec (state := moved) (low := low) (top := top) (rb := rb)
      ⟨spMove, by omega, req.below,
        writable_of_regions ((runZ.writes.trans pushOut.writes).trans moveOut.writes).regions
          req.writable (by omega) (by omega)⟩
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

/-- Reactor prologue prefix instructions instantiated for `spec`. -/
private abbrev pfx (spec : TargetSpec) : Nat → List (Instr spec.W) :=
  reactorPrefixWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth spec.wordBytes

/-- Full reactor stub instructions instantiated for `spec`. -/
private abbrev rinstrs (spec : TargetSpec) : ReactorStub → List (Instr spec.W) :=
  reactorInstrsWith spec.xlen spec.nDigits spec.wBytes spec.wordWidth spec.byteWidth spec.wordBytes

/-- Instruction index of the move-and-call sequence entering `init`. -/
private abbrev initIndex (spec : TargetSpec) (rootBytes : Nat) : Nat :=
  (pfx spec rootBytes).length

/-- Instruction index of the loop label `.label 0` following the `init` call. -/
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

/-- Label `0` in `reactorInstrsWith` lies at `loopIndex`. -/
private theorem reactorInstrs_labelIndex (spec : TargetSpec) (stub : ReactorStub) :
    spec.target.labelIndex (rinstrs spec stub) 0 = some (loopIndex spec stub.rootBytes) := by
  have noLbl : ∀ instr ∈ pfx spec stub.rootBytes, spec.target.ctl instr ≠ .label 0 :=
    fun instr hi hctl => by
    have h := reactorPrefix_noLabel spec stub.rootBytes instr hi 0
    cases instr <;> simp [TargetSpec.target] at hctl
    exact h (congrArg Instr.label hctl)
  have htail :
    spec.target.labelIndex
        ([.imm .addi .a0 .sp 0, .call stub.init, .label 0, .imm .addi .a0 .sp 0, .call stub.step,
            .j 0] :
          List (Instr spec.W))
        0 =
      some 2 := by
    rw [labelIndex_cons_ne (by simp [TargetSpec.target]),
      labelIndex_cons_ne (by simp [TargetSpec.target]), labelIndex_cons_eq rfl]
    rfl
  simpa only [rinstrs, reactorInstrsWith, pfx, loopIndex, initIndex, List.append_nil] using
    Backend.SelTarget.labelIndex_append (t := spec.target) (after := []) noLbl htail

/-! ## The reactor's code placed -/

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

/-- Shared `StubCore` instance for a RISC-V `LinkTargetSpec`. -/
private abbrev stubCore {spec : TargetSpec} (ls : LawsSpec spec) (pat : spec.target.Patterns)
    {cfg : LinkTargetSpec spec} (ready : ReactorLinkReady cfg) : StubCore cfg.linkTarget
    where
  laws := laws ls
  patterns := pat
  oneStep := oneStep ls
  facts := ready.facts
  isElfLinux := ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  frameHoldsRoot rootBytes := by
    dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
    simp only [reactorStack, roundUp16]
    omega
  stubStack_mod16 rootBytes := by
    dsimp only [LinkTargetSpec.linkTarget, linkTargetOf]
    simp only [reactorStack, roundUp16]
    omega
  retBytes_le := by simp [LinkTargetSpec.linkTarget]
  argReg := .a0
  argReg_at0 := rfl
  startMem loaded := by
    show (cfg.start loaded).mem = loaded.memory
    rw [congrFun ready.startEq loaded]
    rfl

/-- Executing `addi a0, sp, 0` satisfies `MoveStep` for a RISC-V `StubCore`. -/
private def rv_moveStep {spec : TargetSpec} {ls : LawsSpec spec} {pat : spec.target.Patterns}
    {cfg : LinkTargetSpec spec} (ready : ReactorLinkReady cfg) {run : HeadlineRun}
    {s : MoveCallSite cfg.linkTarget run} (frame : s.code.InFrame s.state)
    (getA : (rinstrs spec (run.stub cfg.linkTarget.width))[s.pc]? = some (.imm .addi .a0 .sp 0)) :
    MoveStep (stubCore ls pat ready) s :=
  let hsp : s.state.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) := by
    simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using frame.sp
  let mid : MachState spec.xlen :=
    s.state.setReg .a0 (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget))
  { instr := .imm .addi .a0 .sp 0
    mid := mid
    getMove := by
      show (cfg.reactorInstrs (run.stub cfg.linkTarget.width))[s.pc]? = _
      rw [ready.instrsEq]
      exact getA
    plain := rfl
    exec := by simp [LinkTargetSpec.linkTarget, execBasic, hsp, mid, ImmOp.eval]
    frame :=
      ⟨frame.running, by
        have hmidSp :
          mid.get .sp = some (BitVec.ofNat spec.xlen (run.rootAddr cfg.linkTarget)) := by
          simpa [mid, MachState.get, MachState.setReg] using hsp
        simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using hmidSp,
        fun (r : Reg) member => by
        have hne : r ≠ .a0 := (by decide : ∀ r ∈ (Reg.s0 :: regConv.calleeSaved), r ≠ .a0) r member
        have hk : (s.state.get r).isSome = true := frame.kept r member
        show (mid.get r).isSome = true
        simpa [mid, MachState.get, MachState.setReg, hne] using hk, frame.stack, fun _ => rfl,
        frame.code⟩
    arg := by
      show mid.get .a0 = _
      simp [mid, MachState.get, MachState.setReg, LinkTargetSpec.linkTarget,
        TargetSpec.target_wordBits]
    world := rfl
    mem := rfl }

/-- RISC-V executes its own reactor loop, entering `init`, looping through `step`, and jumping back
to the loop label after each return. -/
public def reactorRun_of {spec : TargetSpec} (ls : LawsSpec spec) (pat : spec.target.Patterns)
    {cfg : LinkTargetSpec spec} (ready : ReactorLinkReady cfg) : ReactorRun cfg.linkTarget :=
  let core := stubCore ls pat ready
  { loopAddr := fun {run} code =>
      codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
        spec.xlen
    stepRet := fun {run} code =>
      codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3)
        spec.xlen
    tailSteps := fun _ => 1
    frameHoldsRoot := core.frameHoldsRoot
    start := fun {run} assumptions => by
      have info :=
        StackInfo.ofPlaced (load_stack (L := cfg.linkTarget) assumptions.loads core.isElfLinux)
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
          simp [LinkTargetSpec.linkTarget, linkTargetOf, MachState.get, startState, info.pointer]⟩
    initEnters := fun {run} assumptions code reaches => by
      have fits :=
        code.stackFits_of
          (ReactorCode.StackBoundsReady.linux ready.facts core.frameHoldsRoot core.isElfLinux)
          assumptions
      have info :=
        StackInfo.ofPlaced (load_stack (L := cfg.linkTarget) assumptions.loads core.isElfLinux)
      have hbelow : run.config.stackTop < 2 ^ spec.xlen := by
        simpa [LinkTargetSpec.linkTarget, TargetSpec.target_wordBits] using fits.belowBits
      have hinitFits :
        reactorStack (run.rootBytes cfg.linkTarget.width) + code.init.need ≤ run.config.stackSize :=
        code.initCode.fits
      have hlow := info.low
      have hstart := congrFun ready.startEq run.loaded
      have hstack := startStack_writable info.sized info.writable
      obtain ⟨final, proOut⟩ :=
        prologue_state_of spec (start := startState spec.xlen run.loaded) (top :=
          run.config.stackTop) (stackLow := run.config.stackTop - run.config.stackSize) (rb :=
          run.rootBytes cfg.linkTarget.width)
          ⟨by simp [MachState.get, startState, info.pointer], by omega, hbelow, hstack⟩
      obtain ⟨_, _, writes⟩ := proOut.writes
      obtain ⟨steps1, proM⟩ :=
        core.prologueMachine (code := code) (pref := pfx spec (run.rootBytes cfg.linkTarget.width))
          (final := final)
          { runsIn := by
              show spec.target.RunsIn _ _ _ (cfg.start run.loaded) final
              rw [hstart]
              exact proOut.runsIn
            pieceAt := by
              show
                ∀ i (h : i < (pfx spec (run.rootBytes cfg.linkTarget.width)).length),
                  (cfg.reactorInstrs (run.stub cfg.linkTarget.width))[0 + i]? = _
              rw [ready.instrsEq]
              exact reactorInstrs_pieceAt spec (run.stub cfg.linkTarget.width)
            startRunning := by
              show (cfg.start run.loaded).exitStatus = none
              rw [hstart]
              rfl
            startPc := by
              show (cfg.start run.loaded).pc = _
              rw [hstart]
              exact code.start.symm
            finalRunning := writes.exitStatus
            finalSp := by
              show
                final.get .sp =
                  some
                    (BitVec.ofNat spec.xlen
                      (run.config.stackTop - reactorStack (run.rootBytes cfg.linkTarget.width)))
              exact proOut.sp
            finalKept := proOut.kept
            finalStack := writable_of_regions writes.regions hstack (Nat.le_refl _) (Nat.le_refl _)
            finalDefined := fun _ => rfl
            finalWorld := by
              show final.world = (cfg.start run.loaded).world
              rw [hstart]
              exact writes.world
            finalRootZero := proOut.rootZero }
      exact
        core.initEnters_move assumptions proM
          { assumptions := assumptions
            reaches := reaches
            frame := proM.frame
            atMove := proM.pcAt
            moveStep :=
              rv_moveStep ready proM.frame
                (reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 0)
            getCall := by
              show
                (cfg.reactorInstrs (run.stub cfg.linkTarget.width))[_]? =
                  some (Instr.call code.init.sym)
              rw [ready.instrsEq, code.initSym]
              exact reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 1 }
          (by simp [LinkTargetSpec.linkTarget, ready.stepsEq, reactorStepsWith])
    stepEnters := fun {run} assumptions code reaches => by
      have hloop :
        codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width))
            spec.xlen =
          codeAddr code.placement code.asm (loopIndex spec (run.rootBytes cfg.linkTarget.width) + 1)
            spec.xlen := by
        have hcodeAsm :
          spec.assemble (rinstrs spec (run.stub cfg.linkTarget.width)) = .ok code.asm := by
          simpa [LinkTargetSpec.linkTarget, linkTargetOf, ready.instrsEq] using code.assembled
        have hasm :
          (ls.fixedAsm (asmLong ls (rinstrs spec (run.stub cfg.linkTarget.width)))).assemble
              (rinstrs spec (run.stub cfg.linkTarget.width)) =
            .ok code.asm := by
          simpa [ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong] using hcodeAsm
        simp only [Backend.SelTarget.codeAddr, loopIndex,
          Backend.FixedAsm.offset_succ ⟨_, _, hasm⟩
              ⟨_, _, reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 2⟩,
          LawsSpec.fixedAsm, fixedAsmWith]
        rfl
      exact
        core.stepEnters_move (pc := loopIndex spec (run.rootBytes cfg.linkTarget.width) + 1)
          (by simp [LinkTargetSpec.linkTarget, ready.stepsEq, reactorStepsWith])
          fun state frame atLoop =>
          { assumptions := assumptions
            reaches := reaches
            frame := frame
            atMove := atLoop.trans hloop
            moveStep :=
              rv_moveStep ready frame (reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 3)
            getCall := by
              show
                (cfg.reactorInstrs (run.stub cfg.linkTarget.width))[_]? =
                  some (Instr.call code.step.sym)
              rw [ready.instrsEq, code.stepSym]
              exact reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 4 }
    stepReturns := fun {run} assumptions code =>
      core.stepReturns_of assumptions fun state frame atRet =>
        Backend.SelTarget.runs_one_le
          (j_step ls (site :=
            ⟨⟨run.env cfg.linkTarget, code.placement, rinstrs spec (run.stub cfg.linkTarget.width),
                code.asm⟩,
              state, loopIndex spec (run.rootBytes cfg.linkTarget.width) + 3, 0, .j 0⟩)
            ⟨⟨by
                simpa [LinkTargetSpec.linkTarget, linkTargetOf, ready.instrsEq] using
                  code.assembled,
                code.aligned, ⟨code.bytes, code.patched, code.piece⟩, frame.code⟩,
              frame.running, atRet, by
              simpa [loopIndex, initIndex, Nat.add_assoc] using
                reactorInstrs_tail spec (run.stub cfg.linkTarget.width) 5,
              reactorInstrs_labelIndex spec (run.stub cfg.linkTarget.width)⟩) }

end Millipede.RV
