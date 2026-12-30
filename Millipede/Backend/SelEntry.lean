module

public import Millipede.Backend.SelStep

/-!
# The prologue

`selectEntry` proves that from an entry under the C convention the prologue runs in `stepCode` to
the first pattern and leaves a state that agrees with Lin's entry state: the head runs as
`Patterns.enter_runs` says, and `params_run` lifts the parameter parallel move directly onto
`SpotTransfer.run`.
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
    obtain ⟨len, elem⟩ := setVals_getElem h (List.nodup_cons.mp distinct).2
    refine ⟨by simp [len], fun i hi hi' => ?_⟩
    cases i with
    | zero => simp [setVals_other h (List.nodup_cons.mp distinct).1, Lin.setVal]
    | succ i => simpa using elem i (by simpa using hi) (by simpa using hi')

/-- Parameters of a Lin function entry call. This is data. -/
public structure FnEntryCtx (L : Type) (wordBits : Nat) where
  /-- Lin execution setting -/
  setting : Lin.Setting L wordBits
  /-- Lin function being entered -/
  fn : Lin.Fn L
  /-- argument words passed to `fn` -/
  args : List (Word wordBits)
  /-- caller memory before entering the frame -/
  mem : Memory
  /-- event log at entry -/
  world : World
  /-- resulting Lin state -/
  lin : Lin.State L wordBits

/-- Evidence describing the Lin entry state returned by `Lin.Fn.entry`. This is proof-only
evidence. -/
public structure FnEntryOut {L : Type} [DecidableEq L] {wordBits : Nat}
    (c : FnEntryCtx L wordBits) : Prop where
  /-- parameters are initialized from `c.args` -/
  vals : Lin.setVals (c.setting.junk 0) c.fn.params c.args = some c.lin.vals
  /-- execution starts at PC `0` -/
  pc : c.lin.pc = 0
  /-- the event log is unchanged -/
  world : c.lin.world = c.world
  /-- memory bytes match `c.mem` -/
  bytes : c.lin.mem.bytes = c.mem.bytes
  /-- the frame data block region is prepended to `c.mem.regions` -/
  regions : c.lin.mem.regions = frameRegion c.setting.dataAddr c.fn.dataBytes :: c.mem.regions

/-- Lin's entry state: the parameters set to the argument words, and the caller's memory with the
data block's region added. -/
public theorem fn_entry_some {L : Type} [DecidableEq L] {wordBits : Nat} {c : FnEntryCtx L wordBits}
    (h : c.fn.entry c.setting c.args c.mem c.world = some c.lin) : FnEntryOut c := by
  simp only [Lin.Fn.entry, enterFrame, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, hmem, hvals⟩ := h
  obtain ⟨vals, hset, hlin⟩ := hvals
  split at hmem <;> cases hmem
  exact
    ⟨by simpa [← hlin] using hset, congrArg Lin.State.pc hlin.symm,
      congrArg Lin.State.world hlin.symm, congrArg (fun s => s.mem.bytes) hlin.symm,
      congrArg (fun s => s.mem.regions) hlin.symm⟩

/-- The Lin setting of a run's entry: calls destroy the caller-saved registers, and the data
block is where the selected frame puts it. -/
@[expose]
public def EntryRun.setting {t : SelTarget} (run : t.EntryRun) (image : t.SelImage) :
    Lin.Setting (Loc t.Reg) t.wordBits :=
  { oracle := t.oracle image.env, syscalls := t.syscalls image.env, calls := image.calls,
    dataAddr := t.dataAddrAt (t.frameOf image.fn) run.sp, junk := run.junk,
    clobbered := t.kit.conv.callClobbers }

/-- What a run's entry state gives: an entry under the convention at `addr` using `need` bytes
of stack, a memory Lin views as `linMem` with the call's stack and the caller's addresses
hidden, and no byte undefined. This is proof-only evidence. -/
public structure EntryReady (t : SelTarget) (run : t.EntryRun) (need addr : Nat)
    (hiddenResult : Bool) (linMem : Memory) : Prop where
  /-- the entry is under the convention -/
  ok : t.EntryOk addr hiddenResult run.args run.retAddr need run.entry run.sp
  /-- Lin's memory is a view of the machine's -/
  view :
    MemView linMem (t.mem run.entry)
      (fun a => run.callerHidden a || inRange (run.sp.toNat + t.retBytes - need) need a)
  /-- no byte is undefined -/
  defined : ∀ a, t.undef run.entry a = false

/-- The saved registers are callee-saved. -/
public theorem savedRegs_callee {t : SelTarget} (laws : t.Laws) (fn : Lin.Fn (Loc t.Reg)) :
    ∀ r ∈ (t.frameOf fn).savedRegs, r ∈ t.kit.conv.calleeSaved := fun r hr => by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter] at hr
  rw [← laws.frameConv_calleeSaved]
  exact hr.1

/-- Parameters for `selectEntry`. This is data. -/
public structure EntryCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- entry run context -/
  run : t.EntryRun
  /-- stack budget reserved for the call -/
  need : Nat
  /-- entry address of the function -/
  addr : Nat
  /-- caller Lin memory -/
  linMem : Memory
  /-- Lin state after entering the function -/
  lin : Lin.State (Loc t.Reg) t.wordBits

/-- Preconditions for `selectEntry`. This is proof-only evidence. -/
public structure EntrySpec (t : SelTarget) (c : t.EntryCtx) : Prop where
  /-- selection accepted the function -/
  sel : t.kit.select c.image.fn = .ok c.image.instrs
  /-- the function's frame fits within `c.need` -/
  needLe : (t.frameOf c.image.fn).stackBytes ≤ c.need
  /-- the entry machine state satisfies the calling convention -/
  ready : t.EntryReady c.run c.need c.addr c.image.fn.hiddenResult c.linMem
  /-- Lin's entry transitions to `c.lin` -/
  hlin :
    c.image.fn.entry (c.run.setting c.image) c.run.args
        (withMachineBlock c.linMem (t.mem c.run.entry)
          (t.dataAddrAt (t.frameOf c.image.fn) c.run.sp) (t.frameOf c.image.fn).dataBytes)
        (t.world c.run.entry) =
      some c.lin

/-- Outcome of running the prologue in `stepCode`. This is proof-only evidence. -/
public structure EntryOut (t : SelTarget) (image : t.SelImage) (run : t.EntryRun) (need : Nat)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (headed mach : t.State) (steps : Nat) : Prop where
  /-- the prologue executes in at most `image.instrs.length` steps -/
  stepsLe : steps ≤ image.instrs.length
  /-- `stepCode` runs from index `0` to the start of pattern `0` within the call's stack -/
  codeSteps :
    t.CodeStepsIn image.instrs (run.sp.toNat + t.retBytes - need) (run.sp.toNat + t.retBytes) steps
      0 run.entry (t.patternStart image.fn 0) mach
  /-- the post-prologue state agrees with Lin's entry state -/
  agrees : t.Agrees (t.kit.ctxOf image.fn) (run.frameAt (t.frameOf image.fn) need headed) lin mach

/-! ## The prologue's pieces and parameter `SpotTransfer` -/

/-- Active frame placement produced after the prologue head reaches `headed`. -/
private abbrev EntryCtx.frameAt {t : SelTarget} (c : t.EntryCtx) (headed : t.State) : t.FrameAt :=
  c.run.frameAt (t.frameOf c.image.fn) c.need headed

/-- Decomposition of a prologue produced by `SelKit.prologue`. This is proof-only evidence. -/
private structure PrologueSpec (t : SelTarget) (ctx : SelCtx t.Reg) (params : List (Spot t.Reg))
    (pro paramCode : List t.Instr) : Prop where
  /-- all parameter spots are distinct -/
  distinct : allDistinct params = true
  /-- `parallelMove` emits `paramCode` for the parameter moves -/
  hparams :
    t.kit.parallelMove t.kit.temp
        (SelKit.paramMoves (t.kit.conv.argRegs ctx.hiddenResult) ctx.frame params) =
      .ok paramCode
  /-- the prologue consists of the frame entry head followed by `paramCode` -/
  proEq : pro = t.kit.enter ctx.frame ++ paramCode

/-- What the prologue is: the head, then the parallel move of the parameters to their distinct
locations. -/
private theorem prologue_ok {t : SelTarget} {ctx : SelCtx t.Reg} {params : List (Spot t.Reg)}
    {pro : List t.Instr} (h : t.kit.prologue ctx params = .ok pro) :
    ∃ paramCode, PrologueSpec t ctx params pro paramCode := by
  unfold SelKit.prologue at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i notFalse
  split at h
  · cases h
  rename_i paramCode hparam
  cases h
  exact ⟨paramCode, by simpa using notFalse, hparam, rfl⟩

/-- The spot a parameter word arrives in under the convention of a function whose result goes
through a hidden pointer or not. -/
private def srcSpot (t : SelTarget) (hiddenResult : Bool) (frame : Frame t.Reg) (i : Nat) :
    Spot t.Reg :=
  if h : i < (t.kit.conv.argRegs hiddenResult).length then .reg (t.kit.conv.argRegs hiddenResult)[i]
  else .slot (frame.incomingOffset (i - (t.kit.conv.argRegs hiddenResult).length))

/-- The parameter moves are `zipMoves` from each incoming parameter spot to its destination spot. -/
private theorem paramMoves_eq {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params =
      zipMoves params
        ((List.range params.length).map fun i => .loc (t.srcSpot hiddenResult frame i)) := by
  simp only [SelKit.paramMoves, SelKit.paramSources, zipMoves, srcSpot]
  congr 2
  congr 1
  funext i
  split <;> rfl

/-- The `SpotTransfer` moving incoming parameter words into `c.image.fn.params`. -/
private abbrev paramTransfer {t : SelTarget} (c : t.EntryCtx) (paramCode : List t.Instr)
    (headed : t.State) : t.SpotTransfer :=
  ⟨BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes),
    (t.frameOf c.image.fn).stackBytes, headed, c.image.fn.params.map (t.kit.ctxOf c.image.fn).spot,
    (List.range c.image.fn.params.length).map fun i =>
      .loc (t.srcSpot c.image.fn.hiddenResult (t.frameOf c.image.fn) i),
    fun i => c.run.args.getD i 0, paramCode⟩

/-- Every incoming parameter spot satisfies `SrcSpotOk`. -/
private theorem srcSpot_ok {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {instrs : List t.Instr} (ok : t.SelectOk fn instrs) :
    ∀ i,
      i < fn.params.length →
        t.SrcSpotOk (t.frameOf fn).stackBytes (t.srcSpot fn.hiddenResult (t.frameOf fn) i) := by
  intro i hi
  have hfit := ok.paramsFit
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  rw [laws.wordBits_kit] at hfit
  unfold srcSpot
  split
  · exact (laws.allocatable_ok _ (laws.argRegs_ok _ _ (List.getElem_mem _)).1).2
  · have hmul :
      t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) ≤
        t.kit.frameConv.wordBytes * fn.params.length := by
      rw [laws.frameConv_wordBytes]
      exact Nat.mul_le_mul_left _ (by omega)
    have hoff :
      (t.frameOf fn).incomingOffset (i - (t.kit.conv.argRegs fn.hiddenResult).length) =
        (t.frameOf fn).stackBytes +
          t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) := by
      change (t.frameOf fn).stackBytes + (t.frameOf fn).wordBytes * _ = _
      rw [hwb]
    exact ⟨incomingOffset_mod laws.wordBits_eq (t.frameOf fn) hwb _, .inr ⟨by omega, by omega⟩⟩

/-! ## Agreement at entry -/

/-- Hypotheses relating Lin's entry memory and the post-prologue machine memory. This is
proof-only evidence. -/
private structure EntryViewReq (t : SelTarget) (frameAt : t.FrameAt) (frame : Frame t.Reg)
    (linMem entryMem machMem linEntry : Memory) : Prop where
  /-- Lin's caller memory is a view of the machine entry memory -/
  view : MemView linMem entryMem (fun a => frameAt.callerHidden a || frameAt.inStack a)
  /-- Lin's entry bytes include the machine's bytes in the data block -/
  linBytes :
    linEntry.bytes =
      (withMachineBlock linMem entryMem (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).bytes
  /-- Lin's entry regions prepend the data block region -/
  linRegions :
    linEntry.regions =
      frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes :: linMem.regions
  /-- the prologue keeps memory regions unchanged -/
  regions : machMem.regions = entryMem.regions
  /-- bytes outside the stack and inside the data block are unchanged from entry -/
  bytes :
    ∀ a,
      frameAt.inStack a = false ∨ frameAt.inData frame a = true → machMem.bytes a = entryMem.bytes a
  /-- every byte of the data block lies in the stack and is writable -/
  dataIn :
    ∀ a, frameAt.inData frame a = true → frameAt.inStack a = true ∧ machMem.writable a 1 = true

/-- **Lin's entry memory is a view of the machine's after the prologue.** Without the data
block's region, Lin reaches nothing of the stack. -/
private theorem entry_view {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg}
    {linMem entryMem machMem linEntry : Memory}
    (req : EntryViewReq t frameAt frame linMem entryMem machMem linEntry) :
    MemView linEntry machMem (frameAt.hidden frame) ∧
      ∀ a,
        (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).readable a 1 =
            true →
          frameAt.inStack a = false := by
  have access := access_of_regions req.regions
  have inBlock :
    ∀ a,
      (frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).contains a = true →
        frameAt.inData frame a = true :=
    fun a h => by
    simp [frameRegion, Region.contains, FrameAt.inData, inRange] at h ⊢
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  refine ⟨⟨fun a notHidden => ?_, fun a h => ?_, fun a h => ?_⟩, fun a h => ?_⟩
  · rw [req.linBytes]
    by_cases data : frameAt.inData frame a
    · simp only [FrameAt.inData, inRange, Bool.and_eq_true, decide_eq_true_eq] at data
      rw [req.bytes a (.inr (by simp [FrameAt.inData, inRange, data]))]
      simp [withMachineBlock, data]
    · obtain ⟨outside, caller⟩ : frameAt.inStack a = false ∧ frameAt.callerHidden a = false := by
        simpa [FrameAt.hidden, data] using notHidden
      rw [req.bytes a (.inl outside), req.view.agree a (by simp [outside, caller])]
      have notIn :
        ¬(frameAt.sp.toNat + frame.dataOffset ≤ a ∧
            a < frameAt.sp.toNat + frame.dataOffset + frame.dataBytes) := by
        simpa [FrameAt.inData, inRange] using data
      simp [withMachineBlock, notIn]
  · obtain ⟨r, hr, contains⟩ : ∃ r ∈ linEntry.regions, r.contains a = true := by
      simpa [Memory.readable] using h
    rw [req.linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have data := inBlock a contains
      exact
        ⟨Memory.readable_of_writable (req.dataIn a data).2, by
          simp [FrameAt.hidden, (req.dataIn a data).1, data]⟩
    · obtain ⟨machReadable, notHidden⟩ :=
        req.view.readable a (by simpa [Memory.readable] using ⟨r, hr, contains⟩)
      simp only [Bool.or_eq_false_iff] at notHidden
      refine ⟨?_, by simp [FrameAt.hidden, notHidden]⟩
      rw [(access _ _).1]
      exact machReadable
  · obtain ⟨r, hr, hrc⟩ : ∃ r ∈ linEntry.regions, r.writable = true ∧ r.contains a = true := by
      simpa [Memory.writable] using h
    rw [req.linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (req.dataIn a (inBlock a hrc.2)).2
    · rw [(access _ _).2]
      exact req.view.writable a (by simpa [Memory.writable] using ⟨r, hr, hrc.1, hrc.2⟩)
  · have regs :
      (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).regions =
        linMem.regions := by
      simp only [leaveFrame, req.linRegions]
      exact List.erase_cons_head _ _
    have := (req.view.readable a (by simpa [Memory.readable, regs] using h)).2
    simp only [Bool.or_eq_false_iff] at this
    exact this.2

/-- What the head of the prologue leaves that the parameter words need, as `Patterns.enter_runs`
says. This is proof-only evidence. -/
private structure HeadRan (t : SelTarget) (frame : Frame t.Reg) (top : Nat)
    (entry headed : t.State) : Prop where
  /-- the stack pointer is the body's -/
  sp : t.regs headed t.sp = some (BitVec.ofNat t.wordBits (top - frame.stackBytes))
  /-- the frame pointer holds a value -/
  fp : (t.regs headed t.fp).isSome
  /-- no register but the stack and frame pointers and scratch registers is written -/
  regs : ∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs headed r = t.regs entry r
  /-- defined registers remain defined -/
  defRegs : ∀ r, (t.regs entry r).isSome → (t.regs headed r).isSome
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
  /-- events are unchanged -/
  world : t.world headed = t.world entry
  /-- exit status is unchanged -/
  exitStatus : t.exitStatus headed = t.exitStatus entry
  /-- the head runs within the frame -/
  ran : t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed

/-- **After the head of the prologue, each parameter word is where it arrives**: in its argument
register, which the head keeps, or in the caller's stack word above the frame, which it does not
write. -/
private theorem head_args {t : SelTarget} (laws : t.Laws) :
    ∀ {c : t.EntryCtx} {headed : t.State},
      t.EntrySpec c →
        (t.HeadRan (t.frameOf c.image.fn) (c.run.sp.toNat + t.retBytes) c.run.entry headed ∧
          c.run.args.length = c.image.fn.params.length) →
        ∀ i,
          i < c.image.fn.params.length →
            t.spotValue headed (t.srcSpot c.image.fn.hiddenResult (t.frameOf c.image.fn) i) =
              some (c.run.args.getD i 0) := by
  intro c headed spec ⟨head, hlen⟩ i hi
  have fits := (select_ok spec.sel).paramsFit
  have noWrap := spec.ready.ok.noWrap
  have room := spec.ready.ok.stackRoom
  have hneed := spec.needLe
  have dl := dataOffset_le (t.frameOf c.image.fn)
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < c.run.args.length by omega), Option.getD_some, srcSpot]
  split
  · rename_i inRegs
    have alloc := laws.allocatable_ne (laws.argRegs_ok _ _ (List.getElem_mem inRegs)).1
    rw [spotValue, head.regs _ alloc.1 alloc.2.1 alloc.2.2.1,
      spec.ready.ok.args.regArgs i inRegs (by omega)]
  · rw [← spec.ready.ok.args.stackArgs i (by omega) (by omega)]
    simp only [spotValue, head.sp, Option.bind_some, wordAt]
    have hwb : (t.frameOf c.image.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
    have topEq :
      c.run.sp + BitVec.ofNat t.wordBits t.retBytes =
        BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes) :=
      BitVec.eq_of_toNat_eq
        (by
          rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), ofNat_toNat_of_lt noWrap,
            Nat.mod_eq_of_lt noWrap])
    have addrEq :
      BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes) +
          BitVec.ofNat t.wordBits
            ((t.frameOf c.image.fn).incomingOffset
              (i - (t.kit.conv.argRegs c.image.fn.hiddenResult).length)) =
        c.run.sp + BitVec.ofNat t.wordBits t.retBytes +
          BitVec.ofNat t.wordBits
            (t.wordBytes * (i - (t.kit.conv.argRegs c.image.fn.hiddenResult).length)) := by
      change
        BitVec.ofNat t.wordBits _ +
            BitVec.ofNat t.wordBits
              ((t.frameOf c.image.fn).stackBytes + (t.frameOf c.image.fn).wordBytes * _) =
          _
      rw [hwb, ← BitVec.ofNat_add, ← Nat.add_assoc, Nat.sub_add_cancel (by omega), topEq, ←
        BitVec.ofNat_add]
    rw [addrEq, topEq]
    have hmul :
      t.wordBytes * (i - (t.kit.conv.argRegs c.image.fn.hiddenResult).length) ≤
        t.kit.frameConv.wordBytes * c.image.fn.params.length := by
      rw [laws.frameConv_wordBytes]
      exact Nat.mul_le_mul_left _ (by omega)
    have hfit' :
      (t.frameOf c.image.fn).stackBytes +
          t.wordBytes * (i - (t.kit.conv.argRegs c.image.fn.hiddenResult).length) <
        2 ^ (t.wordBits - 1) := by
      rw [← laws.wordBits_kit]
      omega
    refine
      load8_congr head.regions (fun j lt => head.bytes _ ?_) fun _ _ => by
        rw [head.defined, spec.ready.defined]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases laws.wordBits_eq with hb | hb <;>
      simp only [hb, wordBytes, Nat.reduceDiv, Nat.reduceSub,
        Nat.reducePow] at hfit' noWrap lt ⊢ <;>
      omega

/-- Parameters for constructing `Agrees` after the prologue completes. This is data. -/
private structure EntryAgreesCtx (t : SelTarget) where
  /-- entry call context -/
  entry : t.EntryCtx
  /-- parallel-move instructions emitted for parameters -/
  paramCode : List t.Instr
  /-- machine state after the prologue head -/
  headed : t.State
  /-- machine state after the parameter moves -/
  mach : t.State

/-- Post-prologue evidence needed to construct `Agrees` at entry. This is proof-only evidence. -/
private structure EntryAgreesReq (t : SelTarget) (c : EntryAgreesCtx t) : Prop where
  /-- the entry specification holds -/
  spec : t.EntrySpec c.entry
  /-- selection checks passed -/
  ok : t.SelectOk c.entry.image.fn c.entry.image.instrs
  /-- parameter spots are distinct -/
  distinct : allDistinct (c.entry.image.fn.params.map (t.kit.ctxOf c.entry.image.fn).spot) = true
  /-- prologue head ran to `c.headed` -/
  head :
    t.HeadRan (t.frameOf c.entry.image.fn) (c.entry.run.sp.toNat + t.retBytes) c.entry.run.entry
      c.headed
  /-- parameter moves ran via `SpotTransfer.run` from `c.headed` to `c.mach` -/
  params : (paramTransfer c.entry c.paramCode c.headed).Out c.mach

/-- Every memory word written by the prologue parameter moves lies in the frame's private area
below the data block. -/
private theorem entry_param_words_in {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) {w : Nat}
    (hw :
      w ∈
        (c.entry.image.fn.params.map (t.kit.ctxOf c.entry.image.fn).spot).flatMap
          (t.spotWords
            (BitVec.ofNat t.wordBits
              (c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes)))) :
    let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
    spVal ≤ w ∧ w + t.wordBytes ≤ spVal + (t.frameOf c.entry.image.fn).dataOffset := by
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
  have noWrap := req.spec.ready.ok.noWrap
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
  obtain ⟨n, hn, rfl⟩ := mem_spotWords hw
  have hbelow := ((locOk_spot laws (req.ok.locs _ (List.mem_append_left _ hn))).2.2 n rfl).2
  rw [spNat]
  omega

/-- Bytes outside the frame's private and saved areas match entry memory after the prologue. -/
private theorem entry_mach_bytes {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
    ∀ a,
      a < spVal ∨
          (spVal + (t.frameOf c.entry.image.fn).dataOffset ≤ a ∧
            a < spVal + (t.frameOf c.entry.image.fn).bodyBytes) ∨
          c.entry.run.sp.toNat + t.retBytes ≤ a →
        (t.mem c.mach).bytes a = (t.mem c.entry.run.entry).bytes a := by
  intro spVal a ha
  have room := req.spec.ready.ok.stackRoom
  have hneed := req.spec.needLe
  have dataBelow := (t.frameOf c.entry.image.fn).data_below_saved
  have dl := dataOffset_le (t.frameOf c.entry.image.fn)
  obtain ⟨_, writes, -⟩ := req.params.writes
  rw [writes.bytes a fun w hw => by
      have := entry_param_words_in laws req hw
      omega,
    req.head.bytes a
      (by
        simp [inRange]
        omega)]

/-- Lin's entry memory forms a view of `t.mem c.mach` after the prologue, and leaving the frame
exposes nothing inside the call's stack. -/
private theorem entry_mem_view {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    MemView c.entry.lin.mem (t.mem c.mach)
        ((c.entry.frameAt c.headed).hidden (t.frameOf c.entry.image.fn)) ∧
      ∀ a,
        (leaveFrame c.entry.lin.mem
                  ((c.entry.frameAt c.headed).sp.toNat + (t.frameOf c.entry.image.fn).dataOffset)
                  (t.frameOf c.entry.image.fn).dataBytes).readable
              a 1 =
            true →
          (c.entry.frameAt c.headed).inStack a = false := by
  let frameAt := c.entry.frameAt c.headed
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.entry.lin⟩) req.spec.hlin
  have room := req.spec.ready.ok.stackRoom
  have noWrap := req.spec.ready.ok.noWrap
  have hneed := req.spec.needLe
  have dataBelow := (t.frameOf c.entry.image.fn).data_below_saved
  have dl := dataOffset_le (t.frameOf c.entry.image.fn)
  have frameSp : frameAt.sp.toNat = spVal := ofNat_toNat_of_lt (by omega)
  obtain ⟨_, writes, -⟩ := req.params.writes
  have machRegions : (t.mem c.mach).regions = (t.mem c.entry.run.entry).regions :=
    writes.regions.trans req.head.regions
  have stackEq :
    ∀ a,
      frameAt.inStack a =
        inRange (c.entry.run.sp.toNat + t.retBytes - c.entry.need) c.entry.need a :=
    fun a => by
    simp only [FrameAt.inStack, frameAt, EntryRun.frameAt]
    congr 1
    omega
  exact
    entry_view (frameAt := frameAt) (frame := t.frameOf c.entry.image.fn) (machMem := t.mem c.mach)
      (linEntry := c.entry.lin.mem)
      { view := by
          have view := req.spec.ready.view
          simp only [← stackEq] at view
          exact view
        linBytes := by
          rw [frameSp]
          exact linOut.bytes
        linRegions := by
          rw [frameSp]
          exact linOut.regions
        regions := machRegions
        bytes := fun a h =>
          entry_mach_bytes laws req a
            (by
              simp only [stackEq, FrameAt.inData, frameSp, inRange, Bool.and_eq_false_iff,
                decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at h
              omega)
        dataIn := fun a h => by
          simp only [FrameAt.inData, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
          refine ⟨?_, ?_⟩
          · rw [stackEq]
            simp [inRange]
            omega
          · rw [(access_of_regions machRegions _ _).2]
            exact writable_sub room.2 (by omega) (by omega) }

/-- Unsaved callee-saved registers retain their entry values after the prologue. -/
private theorem entry_unsaved_kept {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    ∀ r ∈ t.kit.conv.calleeSaved,
      r ∉ (t.kit.ctxOf c.entry.image.fn).frame.savedRegs →
        t.regs c.mach r = t.regs c.entry.run.entry r := by
  intro r callee notSaved
  obtain ⟨regs, writes, which⟩ := req.params.writes.calleeIn laws
  have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
  rw [← req.head.regs r alloc.1 alloc.2.1 alloc.2.2.1]
  refine writes.regs r fun hr => ?_
  obtain ⟨loc, hloc, he⟩ := List.mem_map.mp (which r hr callee)
  have hreg : Loc.reg r = loc :=
    mem_spotRegs_spot
      (by
        rw [he]
        exact List.mem_singleton_self _)
  subst hreg
  refine notSaved ?_
  simp only [ctxOf_frame, frameOf, Frame.layout, savedRegsOf, List.mem_filter,
    List.contains_iff_mem, List.mem_append, List.mem_flatMap]
  refine ⟨?_, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩
  rw [laws.frameConv_calleeSaved]
  exact callee

/-- Every location live at entry holds its parameter word after the prologue. -/
private theorem entry_live_params {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    ∀ loc,
      ((t.kit.ctxOf c.entry.image.fn).live.liveBefore c.entry.lin.pc).contains
            (t.kit.locIndex loc) =
          true →
        t.spotValue c.mach ((t.kit.ctxOf c.entry.image.fn).spot loc) =
          some (c.entry.lin.vals loc) := by
  intro loc live
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.entry.lin⟩) req.spec.hlin
  have nodup : c.entry.image.fn.params.Nodup :=
    List.Pairwise.of_map _ (fun _ _ h e => h (by rw [e])) (allDistinct_nodup req.distinct)
  have len : c.entry.image.fn.params.length = c.entry.run.args.length :=
    (setVals_getElem linOut.vals nodup).1
  have check := req.ok.live
  simp only [LiveInfo.check] at check
  split at check
  · cases check
  rename_i noOther
  rw [linOut.pc] at live
  have inParams : loc ∈ c.entry.image.fn.params :=
    (contains_map_locIndex laws).mp
      (Classical.byContradiction fun notIn =>
        noOther
          (List.any_eq_true.mpr
            ⟨t.kit.locIndex loc, List.contains_iff_mem.mp live, by simpa using notIn⟩))
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inParams
  have hiArgs : i < c.entry.run.args.length := by omega
  have hheld := req.params.held i (by simpa using hi) (by simpa using hi)
  simp only [List.getElem_map] at hheld
  rw [(setVals_getElem linOut.vals nodup).2 i hi hiArgs, hheld]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiArgs]

/-- The post-prologue state agrees with Lin's entry state after the prologue head and parameter
moves complete. -/
private theorem entry_agrees {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    t.Agrees (t.kit.ctxOf c.entry.image.fn) (c.entry.frameAt c.headed) c.entry.lin c.mach := by
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.entry.lin⟩) req.spec.hlin
  have room := req.spec.ready.ok.stackRoom
  have noWrap := req.spec.ready.ok.noWrap
  have hneed := req.spec.needLe
  have dl := dataOffset_le (t.frameOf c.entry.image.fn)
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
  obtain ⟨_, writes, -⟩ := req.params.writes
  have machRegions : (t.mem c.mach).regions = (t.mem c.entry.run.entry).regions :=
    writes.regions.trans req.head.regions
  obtain ⟨memView, leaveView⟩ := entry_mem_view laws req
  exact
    { live := entry_live_params laws req
      sp := req.params.straight.sp.trans req.head.sp
      mem := memView
      callerKept := fun a _ outside => by
        simp [FrameAt.inStack, EntryRun.frameAt, inRange] at outside
        exact entry_mach_bytes laws req a (by omega)
      savedKept := fun a inSaved => by
        simp only [FrameAt.savedArea, EntryRun.frameAt, inRange, Bool.and_eq_true,
          decide_eq_true_eq, ctxOf_frame] at inSaved
        rw [spNat] at inSaved
        exact
          writes.bytes a fun w hw => by
            have := entry_param_words_in laws req hw
            omega
      world := by rw [writes.world, req.head.world, linOut.world]
      running := by rw [writes.exitStatus, req.head.exitStatus, req.spec.ready.ok.running]
      frameTop := by
        simp only [ctxOf_frame, EntryRun.frameAt]
        rw [spNat]
        omega
      stackWritable :=
        ⟨by
          simp only [EntryRun.frameAt]
          rw [spNat]
          omega, by
          rw [(access_of_regions machRegions _ _).2]
          simpa [EntryRun.frameAt,
            show
                c.entry.run.sp.toNat + t.retBytes -
                    (c.entry.run.sp.toNat + t.retBytes - c.entry.need) =
                  c.entry.need
                by omega] using
            room.2⟩
      noWrap, defined := writes.defined req.head.defined, regions := machRegions
      aligned := req.spec.ready.ok.aligned
      keptDefined := fun r hr =>
        writes.defRegs _ <|
          (List.mem_cons.mp hr).elim (fun h => by simpa [h] using req.head.fp) fun h =>
            req.head.defRegs _ (req.spec.ready.ok.keptDefined r (List.mem_cons_of_mem _ h))
      unsavedKept := entry_unsaved_kept laws req, leaveView
      entered :=
        { sp := by simp [EntryRun.frameAt, req.spec.ready.ok.spAt]
          retAt := req.spec.ready.ok.retAt
          writable := by
            simp only [ctxOf_frame, EntryRun.frameAt]
            exact writable_sub room.2 (Nat.sub_le_sub_left hneed _) (by omega)
          defined := req.spec.ready.defined, keptDefined := req.spec.ready.ok.keptDefined
          savedCallee := savedRegs_callee laws c.entry.image.fn, ran := req.head.ran } }

/-- The prologue head enters the function's frame, reaching a state in the frame body that
satisfies `HeadRan`. -/
private theorem entry_head_ran {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.EntryCtx} (spec : t.EntrySpec c) :
    ∃ headed,
      t.HeadRan (t.frameOf c.image.fn) (c.run.sp.toNat + t.retBytes) c.run.entry headed ∧
        t.InBody
          (BitVec.ofNat t.wordBits
            (c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes))
          (t.frameOf c.image.fn).stackBytes headed := by
  have room := spec.ready.ok.stackRoom
  have noWrap := spec.ready.ok.noWrap
  have hneed := spec.needLe
  have aligned := spec.ready.ok.aligned
  have stackAligned := (t.frameOf c.image.fn).stackBytes_aligned
  let spVal := c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
  match
    patterns.enter_runs (t.frameOf c.image.fn) c.run.entry (c.run.sp.toNat + t.retBytes)
      c.run.retAddr laws.frameConv_wordBytes (by simp [spec.ready.ok.spAt]) spec.ready.ok.retAt
      noWrap (by omega) aligned (writable_sub room.2 (by omega) (by omega)) spec.ready.defined
      spec.ready.ok.keptDefined (savedRegs_callee laws c.image.fn) with
  |
  ⟨headed, runs, sp, fp, regs, defRegs, bytes, regions, defined, world,
      exitStatus⟩ =>
    have head : t.HeadRan (t.frameOf c.image.fn) (c.run.sp.toNat + t.retBytes) c.run.entry headed :=
      { sp, fp, regs, defRegs, bytes, regions, defined, world, exitStatus, ran := runs }
    refine
      ⟨headed, head, head.sp, by
        rw [spNat]
        omega, ?_, by
        rw [spNat]
        omega, head.defined⟩
    rw [spNat, (access_of_regions head.regions _ _).2]
    exact writable_sub room.2 (by omega) (by omega)

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue head and parameter `SpotTransfer` to the start of the first
pattern, in a state that agrees with Lin's entry state. -/
public theorem selectEntry {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.EntryCtx}
    (spec : t.EntrySpec c) :
    ∃ headed mach steps, t.EntryOut c.image c.run c.need c.lin headed mach steps := by
  have ok := select_ok spec.sel
  obtain ⟨pro, bodyCode, hcode⟩ := ok.code
  obtain ⟨paramCode, hp⟩ := prologue_ok hcode.1
  have room := spec.ready.ok.stackRoom
  have noWrap := spec.ready.ok.noWrap
  have hneed := spec.needLe
  obtain ⟨headed, head, body⟩ := entry_head_ran laws patterns spec
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.lin⟩) spec.hlin
  have nodup : c.image.fn.params.Nodup :=
    List.Pairwise.of_map _ (fun _ _ h e => h (by rw [e])) (allDistinct_nodup hp.distinct)
  have len : c.image.fn.params.length = c.run.args.length := (setVals_getElem linOut.vals nodup).1
  let spVal := c.run.sp.toNat + t.retBytes - (t.frameOf c.image.fn).stackBytes
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
  have hArgs := head_args laws spec ⟨head, len.symm⟩
  obtain ⟨mach, paramsOut⟩ :=
    SpotTransfer.run (laws.moveLaws patterns) (tr := paramTransfer c paramCode headed)
      { body
        nodup := allDistinct_nodup hp.distinct
        dstOk := DstSpotOk.of_locs laws fun loc hloc => ok.locs loc (List.mem_append_left _ hloc)
        srcOk := fun i _ hs s he => by
          simp only [List.length_map, List.length_range] at hs
          simp only [List.getElem_map, List.getElem_range, Lin.Operand.loc.injEq] at he
          subst he
          exact srcSpot_ok laws ok i hs
        held := fun i _ hs => by
          simp only [List.length_map, List.length_range] at hs
          simp only [List.getElem_map, List.getElem_range, srcValue]
          exact hArgs i hs
        hcode := by
          have hpm := hp.hparams
          rw [ctxOf_frame, paramMoves_eq] at hpm
          simpa only [List.length_map, SelKit.ctxOf] using hpm }
  have start :
    t.patternStart c.image.fn 0 = (t.kit.enter (t.frameOf c.image.fn) ++ paramCode).length := by
    simp [patternStart, hcode.1, hp.proEq, SelKit.selectCode, Except.toOption]
    rfl
  refine ⟨headed, mach, (t.kit.enter (t.frameOf c.image.fn) ++ paramCode).length, ?_, ?_, ?_⟩
  · rw [hcode.2.2, hp.proEq]
    simp [ctxOf_frame]
  · have whole :=
      (head.ran.widen (low' := c.run.sp.toNat + t.retBytes - c.need) (by omega)
            (Nat.le_refl _)).append
        (paramsOut.straight.runsIn
          ⟨_, head.sp, by
            rw [spNat]
            omega, by
            rw [spNat]
            omega⟩)
    rw [start]
    simpa using
      whole.codeSteps (code := c.image.instrs) (start := 0) fun i h => by
        rw [hcode.2.2, hp.proEq, Nat.zero_add]
        exact (List.getElem?_append_left h).trans (List.getElem?_eq_getElem h)
  · exact
      entry_agrees laws (c := ⟨c, paramCode, headed, mach⟩) ⟨spec, ok, hp.distinct, head, paramsOut⟩

end SelTarget

end Millipede.Backend
