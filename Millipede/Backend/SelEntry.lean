module

public import Millipede.Backend.SelStep

/-!
# The prologue

`selectEntry` proves that from an entry under the C convention the prologue runs in `stepCode` to
the first pattern and leaves a state that agrees with Lin's entry state: the head runs as
`Patterns.enter_runs` says, and `params_run` moves the parameter words to their locations.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's entry -/

/-- Setting distinct destinations sets each to its own word. -/
public theorem setVals_getElem {L : Type} [DecidableEq L] {wordBits : Nat}
    {vals vals' : L → Word wordBits} :
    ∀ {dsts : List L} {values : List (Word wordBits)},
      Lin.setVals vals dsts values = some vals' →
        dsts.Nodup →
        dsts.length = values.length ∧
          ∀ i (h : i < dsts.length) (h' : i < values.length), vals' dsts[i] = values[i]
  | [], [], _, _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp [Lin.setVals] at h
  | dst :: dsts, value :: values, h, distinct => by
    simp only [Lin.setVals] at h
    obtain ⟨len, rest⟩ := setVals_getElem h (List.nodup_cons.mp distinct).2
    refine ⟨by simp [len], fun i hi hi' => ?_⟩
    cases i with
    | zero => simp [setVals_other h (List.nodup_cons.mp distinct).1, Lin.setVal]
    | succ i => simpa using rest i (by simpa using hi) (by simpa using hi')

/-- Lin's entry state: the parameters set to the argument words, and the caller's memory with the
data block's region added. -/
public theorem fn_entry_some {L : Type} [DecidableEq L] {wordBits : Nat} {setting : Lin.Setting L wordBits}
    {fn : Lin.Fn L} {args : List (Word wordBits)} {mem : Memory} {world : World}
    {lin : Lin.State L wordBits} (h : fn.entry setting args mem world = some lin) :
    Lin.setVals (setting.junk 0) fn.params args = some lin.vals ∧
      lin.pc = 0 ∧
      lin.world = world ∧
      lin.mem.bytes = mem.bytes ∧
      lin.mem.regions = frameRegion setting.dataAddr fn.dataBytes :: mem.regions := by
  simp only [Lin.Fn.entry, enterFrame, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, hmem, vals, hvals, rfl⟩ := h
  split at hmem <;> cases hmem; exact ⟨hvals, rfl, rfl, rfl, rfl⟩

/-- The Lin setting of a run's entry: calls destroy the caller-saved registers, and the data
block is where the selected frame puts it. -/
@[expose] public def EntryRun.setting {t : SelTarget} (run : t.EntryRun) (image : t.SelImage) :
    Lin.Setting (Loc t.Reg) t.wordBits :=
  { oracle := t.oracle image.env, syscalls := t.syscalls image.env, calls := image.calls,
    dataAddr := t.dataAddrAt (t.frameOf image.fn) run.sp, junk := run.junk,
    clobbered := t.kit.conv.callClobbers }

/-- What a run's entry state gives: an entry under the convention at `addr` using `need` bytes
of stack, a memory Lin views as `linMem` with the call's stack and the caller's addresses
hidden, and no byte undefined. This is proof-only evidence. -/
public structure EntryReady (t : SelTarget) (run : t.EntryRun) (need addr : Nat) (hiddenResult : Bool)
    (linMem : Memory) : Prop where
  /-- the entry is under the convention -/
  ok : t.EntryOk addr hiddenResult run.args run.retAddr need run.entry run.sp
  /-- Lin's memory is a view of the machine's -/
  view :
    MemView linMem (t.mem run.entry)
      (fun a => run.callerHidden a || inRange (run.sp.toNat + t.retBytes - need) need a)
  /-- no byte is undefined -/
  defined : ∀ a, t.undef run.entry a = false

/-! ## The prologue's pieces -/

/-- What the prologue is: the head, then the parallel move of the parameters to their distinct
locations. -/
private theorem prologue_ok {t : SelTarget} {ctx : SelCtx t.Reg} {params : List (Spot t.Reg)}
    {pro : List t.Instr} (h : t.kit.prologue ctx params = .ok pro) :
    allDistinct params = true ∧
      ∃ paramCode,
        t.kit.parallelMove t.kit.temp
              (SelKit.paramMoves (t.kit.conv.argRegs ctx.hiddenResult) ctx.frame params) =
            .ok paramCode ∧
          pro = t.kit.enter ctx.frame ++ paramCode := by
  unfold SelKit.prologue at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h; · cases h
  rename_i notFalse
  split at h; · cases h
  rename_i paramCode hparam
  cases h
  exact ⟨by simpa using notFalse, paramCode, hparam, rfl⟩

/-- The spot a parameter word arrives in under the convention of a function whose result goes
through a hidden pointer or not. -/
private def srcSpot (t : SelTarget) (hiddenResult : Bool) (frame : Frame t.Reg) (i : Nat) : Spot t.Reg :=
  if h : i < (t.kit.conv.argRegs hiddenResult).length then .reg (t.kit.conv.argRegs hiddenResult)[i]
  else .slot (frame.incomingOffset (i - (t.kit.conv.argRegs hiddenResult).length))

/-- The parameter moves move each parameter's word from where it arrives. -/
private theorem paramMoves_eq {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params =
      (params.zip
            ((List.range params.length).map fun i => .loc (t.srcSpot hiddenResult frame i))).map
        fun (dst, src) => { dst, src } := by
  simp only [SelKit.paramMoves, SelKit.paramSources, srcSpot]
  congr 2; congr 1; funext i; split <;> rfl

/-- The parameter moves write the parameters' spots. -/
private theorem paramMoves_dsts {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    (SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params).map (·.dst) = params := by
  simp [paramMoves_eq, Function.comp_def, List.map_fst_zip]

/-- The offset of an incoming stack word is past the frame. -/
private theorem incomingOffset_eq {R : Type} (frame : Frame R) (j : Nat) :
    frame.incomingOffset j = frame.stackBytes + frame.wordBytes * j :=
  rfl

/-- A frame word a parameter names is a spill slot, at a multiple of `t.wordBytes` below the data
block, and one a parameter arrives in is past the frame, at a multiple of `t.wordBytes` below
`2 ^ (t.wordBits - 1)`. -/
private theorem param_slots {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {o : Nat} :
    (Spot.slot o ∈ fn.params.map (t.kit.ctxOf fn).spot →
        o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ (t.frameOf fn).dataOffset) ∧
      (Spot.slot o ∈ (List.range fn.params.length).map (t.srcSpot fn.hiddenResult (t.frameOf fn)) →
        o % t.wordBytes = 0 ∧ (t.frameOf fn).stackBytes ≤ o ∧ o < 2 ^ (t.wordBits - 1)) := by
  have hfit := ok.paramsFit; have haligned := (t.frameOf fn).stackBytes_aligned
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have hbits : t.kit.wordBits = t.wordBits := laws.wordBits_kit
  rw [hbits] at hfit
  have hwbEq : t.wordBytes = 4 ∨ t.wordBytes = 8 := by
    rcases laws.wordBits_eq with h | h <;> simp [wordBytes, h]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨loc, hloc, e⟩ := List.mem_map.mp h
    have locOk := ok.locs loc (List.mem_append_left _ hloc)
    cases loc with
    | reg _ => cases e
    | stack
      n =>
      simp only [SelCtx.spot, Spot.slot.injEq, SelKit.locOk, decide_eq_true_eq] at e locOk; subst e
      have := hwb ▸ (t.frameOf fn).spill_below_data n locOk
      refine ⟨?_, this⟩
      simp only [ctxOf_frame, Frame.spillOffset, hwb]
      rcases hwbEq with hwb' | hwb' <;> rw [hwb'] <;> omega
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    simp only [List.mem_range, srcSpot] at hi e
    split at e
    · cases e
    · simp only [Spot.slot.injEq, incomingOffset_eq, hwb] at e; subst e
      have hmul :
        t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) ≤
          t.kit.frameConv.wordBytes * fn.params.length := by
        rw [laws.frameConv_wordBytes]
        exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨?_, by omega, by omega⟩
      rcases hwbEq with hwb' | hwb' <;> rw [hwb'] <;> omega

/-- **The parameter moves run.** From a state in the body of the frame where each parameter word
is in the spot it arrives in, the parallel move of the prologue leaves each in its parameter's
spot, writing nothing but the parameters' spots and scratch registers. -/
private theorem params_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) {paramCode : List t.Instr}
    (hparams :
      t.kit.parallelMove t.kit.temp
          (SelKit.paramMoves (t.kit.conv.argRegs fn.hiddenResult) (t.frameOf fn)
            (fn.params.map (t.kit.ctxOf fn).spot)) =
        .ok paramCode)
    (distinct : allDistinct (fn.params.map (t.kit.ctxOf fn).spot) = true) {base : BitVec t.wordBits}
    {headed : t.State} (body : t.InBody base (t.frameOf fn).stackBytes headed)
    {word : Nat → BitVec t.wordBits}
    (values :
      ∀ i,
        i < fn.params.length →
          t.spotValue headed (t.srcSpot fn.hiddenResult (t.frameOf fn) i) = some (word i)) :
    ∃ mach,
      t.Straight paramCode headed mach ∧
        (∀ i (h : i < fn.params.length),
          t.spotValue mach ((t.kit.ctxOf fn).spot fn.params[i]) = some (word i)) ∧
        t.MovesWrite base (fn.params.map (t.kit.ctxOf fn).spot) headed mach := by
  let moves :=
    SelKit.paramMoves (t.kit.conv.argRegs fn.hiddenResult) (t.frameOf fn)
      (fn.params.map (t.kit.ctxOf fn).spot)
  let store : Spot t.Reg → BitVec t.wordBits := fun s => (t.spotValue headed s).getD 0
  obtain ⟨mach, run, dsts, writes⟩ :=
    spotMoves_run laws patterns body (fun loc hl => ok.locs loc (List.mem_append_left _ hl))
      (allDistinct_nodup distinct)
      ((List.range fn.params.length).map (t.srcSpot fn.hiddenResult (t.frameOf fn)))
      (fun r hr => by
        obtain ⟨i, -, e⟩ := List.mem_map.mp hr; simp only [srcSpot] at e
        split at e
        · cases e; exact (laws.argRegs_ok _ _ (List.getElem_mem _)).1
        · cases e)
      (fun o ho => ⟨((param_slots laws ok).2 ho).1, .inr ((param_slots laws ok).2 ho).2⟩) moves
      (paramMoves_dsts _ _ _)
      (fun m hm s hs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        simp only [moves, paramMoves_eq, List.getElem_map, List.getElem_zip, List.getElem_range,
          Lin.Operand.loc.injEq] at hs
        subst hs;
        exact List.mem_map_of_mem (List.mem_range.mpr (by simpa [moves, paramMoves_eq] using hi)))
      (store := store)
      (fun s hs =>
        let ⟨i, hi, e⟩ := List.mem_map.mp hs;
        by simp [← e, store, values i (List.mem_range.mp hi)])
      hparams
  refine ⟨mach, run, fun i hi => ?_, writes⟩
  have := dsts _ (List.getElem_mem (l := moves) (n := i) (by simpa [moves, paramMoves_eq] using hi))
  simpa [moves, paramMoves_eq, Src.eval, store, values i hi] using this

/-! ## Agreement at entry -/

/-- **Lin's entry memory is a view of the machine's after the prologue.** Lin's memory is the
caller's with the data block's region added and the machine's bytes in it; the machine's memory
after the prologue has the entry's bytes outside the call's stack and in the data block, and the
data block lies in the stack and may be written. Without the data block's region, Lin reaches
nothing of the stack. -/
private theorem entry_view {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg}
    {linMem entryMem machMem linEntry : Memory}
    (view : MemView linMem entryMem (fun a => frameAt.callerHidden a || frameAt.inStack a))
    (linBytes :
      linEntry.bytes =
        (withMachineBlock linMem entryMem (frameAt.sp.toNat + frame.dataOffset)
            frame.dataBytes).bytes)
    (linRegions :
      linEntry.regions =
        frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes :: linMem.regions)
    (regions : machMem.regions = entryMem.regions)
    (bytes :
      ∀ a,
        frameAt.inStack a = false ∨ frameAt.inData frame a = true →
          machMem.bytes a = entryMem.bytes a)
    (dataIn :
      ∀ a, frameAt.inData frame a = true → frameAt.inStack a = true ∧ machMem.writable a 1 = true) :
    MemView linEntry machMem (frameAt.hidden frame) ∧
      ∀ a,
        (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).readable a 1 =
            true →
          frameAt.inStack a = false := by
  have access := access_of_regions regions
  have inBlock :
    ∀ a,
      (frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).contains a = true →
        frameAt.inData frame a = true :=
    fun a h => by
    simp [frameRegion, Region.contains, FrameAt.inData, inRange] at h ⊢
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  refine ⟨⟨fun a notHidden => ?_, fun a h => ?_, fun a h => ?_⟩, fun a h => ?_⟩
  · rw [linBytes]
    by_cases data : frameAt.inData frame a
    · simp only [FrameAt.inData, inRange, Bool.and_eq_true, decide_eq_true_eq] at data
      rw [bytes a (.inr (by simp [FrameAt.inData, inRange, data]))]; simp [withMachineBlock, data]
    · obtain ⟨outside, caller⟩ : frameAt.inStack a = false ∧ frameAt.callerHidden a = false := by
        simpa [FrameAt.hidden, data] using notHidden
      rw [bytes a (.inl outside), view.agree a (by simp [outside, caller])]
      have notIn :
        ¬(frameAt.sp.toNat + frame.dataOffset ≤ a ∧
            a < frameAt.sp.toNat + frame.dataOffset + frame.dataBytes) := by
        simpa [FrameAt.inData, inRange] using data
      simp [withMachineBlock, notIn]
  · obtain ⟨r, hr, contains⟩ : ∃ r ∈ linEntry.regions, r.contains a = true := by
      simpa [Memory.readable] using h
    rw [linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have data := inBlock a contains
      exact
        ⟨Memory.readable_of_writable (dataIn a data).2, by
          simp [FrameAt.hidden, (dataIn a data).1, data]⟩
    · obtain ⟨machReadable, notHidden⟩ :=
        view.readable a (by simpa [Memory.readable] using ⟨r, hr, contains⟩)
      simp only [Bool.or_eq_false_iff] at notHidden
      exact
        ⟨by
          rw [(access _ _).1]; exact machReadable, by simp [FrameAt.hidden, notHidden]⟩
  · obtain ⟨r, hr, w, contains⟩ : ∃ r ∈ linEntry.regions, r.writable = true ∧ r.contains a = true :=
      by simpa [Memory.writable] using h
    rw [linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (dataIn a (inBlock a contains)).2
    · rw [(access _ _).2];
      exact view.writable a (by simpa [Memory.writable] using ⟨r, hr, w, contains⟩)
  · have regs :
      (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).regions =
        linMem.regions := by
      simp only [leaveFrame, linRegions]; exact List.erase_cons_head _ _
    have := (view.readable a (by simpa [Memory.readable, regs] using h)).2
    simp only [Bool.or_eq_false_iff] at this; exact this.2

/-- What the head of the prologue leaves that the parameter words need, as `Patterns.enter_runs`
says. This is proof-only evidence. -/
private structure HeadRan (t : SelTarget) (frame : Frame t.Reg) (top : Nat) (entry headed : t.State) :
    Prop where
  /-- the stack pointer is the body's -/
  sp : t.regs headed t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes))
  /-- no register but the stack and frame pointers and scratch registers is written -/
  regs : ∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs headed r = t.regs entry r
  /-- no byte outside the saved area is written -/
  bytes :
    ∀ a,
      inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes) a =
          false →
        (t.mem headed).bytes a = (t.mem entry).bytes a
  /-- the regions are kept -/
  regions : (t.mem headed).regions = (t.mem entry).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef headed a = false

/-- The saved registers are callee-saved. -/
public theorem savedRegs_callee {t : SelTarget} (laws : t.Laws) (fn : Lin.Fn (Loc t.Reg)) :
    ∀ r ∈ (t.frameOf fn).savedRegs, r ∈ t.kit.conv.calleeSaved := fun r hr => by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter] at hr
  exact laws.frameConv_calleeSaved ▸ hr.1

/-- An incoming stack word above the frame lies outside the frame's saved area. -/
private theorem incoming_apart_saved {wordBits wordBytes top stackBytes bodyBytes idx j : Nat}
    (hbody : bodyBytes ≤ stackBytes) (hfit : stackBytes + wordBytes * idx < 2 ^ (wordBits - 1))
    (hle : stackBytes ≤ top) (htop : top < 2 ^ wordBits) (hj : j < wordBytes)
    (hbits : wordBits = 32 ∨ wordBits = 64) (hwb : wordBytes = wordBits / 8) :
    inRange (top - stackBytes + bodyBytes) (stackBytes - bodyBytes)
        ((BitVec.ofNat wordBits top + BitVec.ofNat wordBits (wordBytes * idx)).toNat + j) =
      false := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases hbits with rfl | rfl <;>
    simp only [hwb, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow] at hfit htop hj ⊢ <;>
    omega

/-- **After the head of the prologue, each parameter word is where it arrives**: in its argument
register, which the head keeps, or in the caller's stack word above the frame, which it does not
write. -/
private theorem head_args {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {run : t.EntryRun} {need addr : Nat} {linMem : Memory}
    (ready : t.EntryReady run need addr fn.hiddenResult linMem) {headed : t.State}
    (head : t.HeadRan (t.frameOf fn) (run.sp.toNat + t.retBytes) run.entry headed)
    (needLe : (t.frameOf fn).stackBytes ≤ need) (len : run.args.length = fn.params.length) :
    ∀ i,
      i < fn.params.length →
        t.spotValue headed (t.srcSpot fn.hiddenResult (t.frameOf fn) i) =
          some (run.args.getD i 0) := by
  intro i hi
  have fits := ok.paramsFit
  have noWrap := ready.ok.noWrap
  have room := ready.ok.stackRoom
  have := dataOffset_le (t.frameOf fn)
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < run.args.length by omega), Option.getD_some, srcSpot]
  split
  · -- an argument register, which is allocatable and so neither pointer nor scratch
    rename_i inRegs
    have alloc := laws.allocatable_ne (laws.argRegs_ok _ _ (List.getElem_mem inRegs)).1
    rw [spotValue, head.regs _ alloc.1 alloc.2.1 alloc.2.2.1,
      ready.ok.args.regArgs i inRegs (by omega)]
  · -- a stack word past the frame, which the head does not write even when its address wraps
    rw [← ready.ok.args.stackArgs i (by omega) (by omega)]
    simp only [spotValue, head.sp, Option.bind_some, wordAt, incomingOffset_eq]
    have topEq :
      run.sp + BitVec.ofNat t.wordBits t.retBytes =
        BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes) :=
      BitVec.eq_of_toNat_eq
        (by
          rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), ofNat_toNat_of_lt noWrap,
            Nat.mod_eq_of_lt noWrap])
    have addr :
      BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - (t.frameOf fn).stackBytes) +
          BitVec.ofNat t.wordBits
            ((t.frameOf fn).stackBytes +
              (t.frameOf fn).wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length)) =
        run.sp + BitVec.ofNat t.wordBits t.retBytes +
          BitVec.ofNat t.wordBits
            (t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length)) := by
      rw [show (t.frameOf fn).wordBytes = t.wordBytes from laws.frameConv_wordBytes, ←
        BitVec.ofNat_add, ← Nat.add_assoc, Nat.sub_add_cancel (by omega), topEq, ← BitVec.ofNat_add]
    rw [addr, topEq]
    have hmul :
      t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) ≤
        t.kit.frameConv.wordBytes * fn.params.length := by
      rw [laws.frameConv_wordBytes]; exact Nat.mul_le_mul_left _ (by omega)
    have hfit' :
      (t.frameOf fn).stackBytes + t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) <
        2 ^ (t.wordBits - 1) := by
      rw [← laws.wordBits_kit]; omega
    exact
      load8_congr head.regions
        (fun j lt =>
          head.bytes _
            (incoming_apart_saved this.2 hfit' (by omega) noWrap lt laws.wordBits_eq rfl))
        (fun j _ => by rw [head.defined, ready.defined])

/-! ## The prologue simulates Lin's entry -/

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. The
frame records the state the head of the prologue leaves, which the epilogue reads. The run takes
at most as many steps of `stepCode` as the selected code has instructions. -/
public theorem selectEntry {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (run : t.EntryRun) (need : Nat) {addr : Nat} {linMem : Memory}
    {lin : Lin.State (Loc t.Reg) t.wordBits} (sel : t.kit.select image.fn = .ok image.instrs)
    (needLe : (t.frameOf image.fn).stackBytes ≤ need)
    (ready : t.EntryReady run need addr image.fn.hiddenResult linMem)
    (hlin :
      image.fn.entry (run.setting image) run.args
          (withMachineBlock linMem (t.mem run.entry) (t.dataAddrAt (t.frameOf image.fn) run.sp)
            (t.frameOf image.fn).dataBytes)
          (t.world run.entry) =
        some lin) :
    ∃ headed mach steps,
      steps ≤ image.instrs.length ∧
        t.CodeStepsIn image.instrs (run.sp.toNat + t.retBytes - need) (run.sp.toNat + t.retBytes)
          steps 0 run.entry (t.patternStart image.fn 0) mach ∧
        t.Agrees (t.kit.ctxOf image.fn) (run.frameAt (t.frameOf image.fn) need headed) lin
          mach := by
  have ok := select_ok sel
  obtain ⟨pro, body, hpro, hbody, hinstrs⟩ := ok.code
  obtain ⟨distinct, paramCode, hparams, rfl⟩ := prologue_ok hpro
  have room := ready.ok.stackRoom
  have noWrap := ready.ok.noWrap
  have aligned := ready.ok.aligned
  have stackAligned := (t.frameOf image.fn).stackBytes_aligned
  have dataBelow := (t.frameOf image.fn).data_below_saved
  have dl := dataOffset_le (t.frameOf image.fn)
  -- the head of the prologue
  obtain ⟨headed, hRan, hSp, hFp, hRegs, hDef, hBytes, hRegions, hUndef, hWorld, hExit⟩ :=
    patterns.enter_runs (t.frameOf image.fn) run.entry (run.sp.toNat + t.retBytes) run.retAddr
      laws.frameConv_wordBytes (by simp [ready.ok.spAt]) ready.ok.retAt noWrap (by omega) aligned
      (writable_sub room.2 (by omega) (by omega)) ready.defined ready.ok.keptDefined
      (savedRegs_callee laws image.fn)
  -- the parameter moves
  obtain ⟨linVals, linPc, linWorld, linBytes, linRegions⟩ := fn_entry_some hlin
  have nodup : image.fn.params.Nodup :=
    List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup distinct)
  have len := (setVals_getElem linVals nodup).1
  have spNat :
    (BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes)).toNat =
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes :=
    ofNat_toNat_of_lt (by omega)
  have body :
    t.InBody (BitVec.ofNat t.wordBits (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes))
      (t.frameOf image.fn).stackBytes headed :=
    ⟨hSp, by
      rw [spNat]; omega, by
      rw [spNat, (access_of_regions hRegions _ _).2];
      exact writable_sub room.2 (by omega) (by omega), by
      rw [spNat]; omega, hUndef⟩
  obtain ⟨mach, runMoves, values, ⟨regs, writes, whichRegs⟩⟩ :=
    params_run laws patterns ok hparams distinct body
      (head_args laws ok ready ⟨hSp, hRegs, hBytes, hRegions, hUndef⟩ needLe len.symm)
  have start :
    t.patternStart image.fn 0 = (t.kit.enter (t.frameOf image.fn) ++ paramCode).length := by
    simp [patternStart, hpro, SelKit.selectCode, Except.toOption]; rfl
  refine
    ⟨headed, mach, (t.kit.enter (t.frameOf image.fn) ++ paramCode).length, by
      rw [hinstrs]; simp [ctxOf_frame], ?_, ?_⟩
  · -- the run of the whole prologue in `stepCode`
    have whole :=
      (hRan.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)).append
        (runMoves.runsIn
          ⟨_, hSp, by
            rw [spNat]; omega, by
            rw [spNat]; omega⟩)
    rw [start]
    simpa using
      whole.codeSteps (code := image.instrs) (start := 0) fun i h => by
        rw [hinstrs, Nat.zero_add];
        exact (List.getElem?_append_left h).trans (List.getElem?_eq_getElem h)
  -- what the moves write: the parameters' spill slots, below the data block
  have wordsIn :
    ∀
      w ∈
        (image.fn.params.map (t.kit.ctxOf image.fn).spot).flatMap
          (t.spotWords
            (BitVec.ofNat t.wordBits
              (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes))),
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes ≤ w ∧
        w + t.wordBytes ≤
          run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes +
            (t.frameOf image.fn).dataOffset :=
    fun w hw => by
    obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
    cases s with
    | reg _ => simp [spotWords] at hw
    | slot o =>
      simp only [spotWords, List.mem_singleton] at hw; subst hw
      have := (param_slots laws ok).1 hs; rw [spNat]; omega
  have machEntry :
    ∀ a,
      a < run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes ∨
          (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes +
                (t.frameOf image.fn).dataOffset ≤
              a ∧
            a <
              run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes +
                (t.frameOf image.fn).bodyBytes) ∨
          run.sp.toNat + t.retBytes ≤ a →
        (t.mem mach).bytes a = (t.mem run.entry).bytes a :=
    fun a ha => by
    rw [writes.bytes a fun w hw => by
        have := wordsIn w hw; omega,
      hBytes a
        (by
          simp [inRange]; omega)]
  have machRegions : (t.mem mach).regions = (t.mem run.entry).regions :=
    writes.regions.trans hRegions
  have stackEq :
    ∀ a,
      (run.frameAt (t.frameOf image.fn) need headed).inStack a =
        inRange (run.sp.toNat + t.retBytes - need) need a :=
    fun a => by
    simp only [FrameAt.inStack, EntryRun.frameAt]; congr 1; omega
  have frameSp :
    (run.frameAt (t.frameOf image.fn) need headed).sp.toNat =
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes :=
    spNat
  obtain ⟨memView, leaveView⟩ :=
    entry_view (frameAt := run.frameAt (t.frameOf image.fn) need headed) (frame :=
      t.frameOf image.fn) (machMem := t.mem mach) (linEntry := lin.mem)
      (by
        have view := ready.view; simp only [← stackEq] at view; exact view)
      (by
        rw [frameSp]; exact linBytes)
      (by
        rw [frameSp]; exact linRegions)
      machRegions
      (fun a h =>
        machEntry a
          (by
            simp only [stackEq, FrameAt.inData, frameSp, inRange, Bool.and_eq_false_iff,
              decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at h;
            omega))
      (fun a h => by
        simp only [FrameAt.inData, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
        exact
          ⟨by
            rw [stackEq]; simp [inRange]; omega, by
            rw [(access_of_regions machRegions _ _).2];
            exact writable_sub room.2 (by omega) (by omega)⟩)
  exact
    { live := fun loc live => by
        have check := ok.live; simp only [LiveInfo.check] at check
        split at check; · cases check
        rename_i noOther; rw [linPc] at live
        have inParams : loc ∈ image.fn.params :=
          (contains_map_locIndex laws).mp
            (Classical.byContradiction fun notIn =>
              noOther
                (List.any_eq_true.mpr
                  ⟨t.kit.locIndex loc, List.contains_iff_mem.mp live, by simpa using notIn⟩))
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inParams
        rw [(setVals_getElem linVals nodup).2 i hi (len ▸ hi), values i hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hi)]
      sp := runMoves.sp.trans hSp, mem := memView
      callerKept := fun a _ outside => by
        rw [stackEq] at outside; simp [inRange] at outside; exact machEntry a (by omega)
      savedKept := fun a inSaved => by
        simp only [FrameAt.savedArea, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq,
          ctxOf_frame] at inSaved
        exact
          writes.bytes a fun w hw => by
            have := wordsIn w hw; omega
      world := by rw [writes.world, hWorld, linWorld]
      running := by rw [writes.exitStatus, hExit, ready.ok.running]
      frameTop := by
        rw [ctxOf_frame, frameSp]; simp only [EntryRun.frameAt]; omega
      stackWritable :=
        ⟨by
          rw [frameSp]; simp only [EntryRun.frameAt]; omega, by
          rw [(access_of_regions machRegions _ _).2]
          simpa [EntryRun.frameAt,
            show run.sp.toNat + t.retBytes - (run.sp.toNat + t.retBytes - need) = need by
                omega] using
            room.2⟩
      noWrap := noWrap, defined := writes.defined hUndef, regions := machRegions, aligned := aligned
      keptDefined := fun r hr =>
        (List.mem_cons.mp hr).elim (· ▸ writes.defRegs _ hFp) fun hr =>
          writes.defRegs _ (hDef _ (ready.ok.keptDefined r (List.mem_cons_of_mem _ hr)))
      unsavedKept := fun r callee notSaved => by
        have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
        show t.regs mach r = t.regs run.entry r
        rw [← hRegs r alloc.1 alloc.2.1 alloc.2.2.1]
        refine writes.regs r fun hr => ?_
        rcases whichRegs r hr with h | h
        · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp h; obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp hs
          cases mem_spotRegs_spot hr
          exact
            notSaved
              (by
                simp only [ctxOf_frame, frameOf, Frame.layout, savedRegsOf, List.mem_filter,
                  List.contains_iff_mem, List.mem_append, List.mem_flatMap]
                exact ⟨laws.frameConv_calleeSaved ▸ callee, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩)
        · exact alloc.2.2.1 h
      leaveView := leaveView
      entered :=
        { sp := by simp [EntryRun.frameAt, ready.ok.spAt], retAt := ready.ok.retAt
          writable := by
            rw [ctxOf_frame];
            exact
              writable_sub room.2
                (by
                  simp only [EntryRun.frameAt]; omega)
                (by
                  simp only [EntryRun.frameAt]; omega)
          defined := ready.defined, keptDefined := ready.ok.keptDefined
          savedCallee := savedRegs_callee laws image.fn, ran := hRan } }

end SelTarget

end Millipede.Backend
