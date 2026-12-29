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

/-! ## The prologue's pieces -/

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

/-- The parameter moves move each parameter's word from where it arrives. -/
private theorem paramMoves_eq {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params =
      (params.zip
            ((List.range params.length).map fun i => .loc (t.srcSpot hiddenResult frame i))).map
        fun (dst, src) => { dst, src } := by
  simp only [SelKit.paramMoves, SelKit.paramSources, srcSpot]
  congr 2
  congr 1
  funext i
  split <;> rfl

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
  have hfit := ok.paramsFit
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  rw [laws.wordBits_kit] at hfit
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨loc, hloc, e⟩ := List.mem_map.mp h
    have locOk := ok.locs loc (List.mem_append_left _ hloc)
    cases loc with
    | reg _ => cases e
    | stack
      n =>
      simp only [SelCtx.spot, Spot.slot.injEq, SelKit.locOk, decide_eq_true_eq] at e locOk
      subst e
      have hmod := spillOffset_mod t (t.frameOf fn) hwb n
      have hbelow : (t.frameOf fn).spillOffset n + t.wordBytes ≤ (t.frameOf fn).dataOffset := by
        rw [← hwb]
        exact (t.frameOf fn).spill_below_data n locOk
      exact ⟨by simpa only [ctxOf_frame] using hmod, hbelow⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    simp only [List.mem_range, srcSpot] at hi e
    split at e
    · cases e
    · simp only [Spot.slot.injEq] at e
      subst e
      have hmul :
        t.wordBytes * (i - (t.kit.conv.argRegs fn.hiddenResult).length) ≤
          t.kit.frameConv.wordBytes * fn.params.length := by
        rw [laws.frameConv_wordBytes]
        exact Nat.mul_le_mul_left _ (by omega)
      have := incomingOffset_eq (t.frameOf fn) (i - (t.kit.conv.argRegs fn.hiddenResult).length)
      rw [hwb] at this
      exact ⟨incomingOffset_mod laws.wordBits_eq (t.frameOf fn) hwb _, by omega, by omega⟩

/-- Inputs for moving incoming parameters into their Lin spots. This is data. -/
private structure ParamsCtx (t : SelTarget) where
  /-- function being entered -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected instructions for `fn` -/
  instrs : List t.Instr
  /-- parallel-move instructions emitted for parameters -/
  paramCode : List t.Instr
  /-- body stack pointer after the prologue head -/
  base : BitVec t.wordBits
  /-- machine state after the prologue head -/
  headed : t.State
  /-- incoming argument word at each parameter index -/
  word : Nat → BitVec t.wordBits

/-- Preconditions for moving incoming parameters into their Lin spots. This is proof-only
evidence. -/
private structure ParamsReq (t : SelTarget) (c : ParamsCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.fn c.instrs
  /-- `parallelMove` emitted `c.paramCode` for the parameter moves -/
  hparams :
    t.kit.parallelMove t.kit.temp
        (SelKit.paramMoves (t.kit.conv.argRegs c.fn.hiddenResult) (t.frameOf c.fn)
          (c.fn.params.map (t.kit.ctxOf c.fn).spot)) =
      .ok c.paramCode
  /-- the parameter spots are distinct -/
  distinct : allDistinct (c.fn.params.map (t.kit.ctxOf c.fn).spot) = true
  /-- `c.headed` is in the body of the frame -/
  body : t.InBody c.base (t.frameOf c.fn).stackBytes c.headed
  /-- each incoming parameter spot holds its argument word -/
  values :
    ∀ i,
      i < c.fn.params.length →
        t.spotValue c.headed (t.srcSpot c.fn.hiddenResult (t.frameOf c.fn) i) = some (c.word i)

/-- Outcome of moving incoming parameters into their Lin spots. This is proof-only evidence. -/
private structure ParamsOut (t : SelTarget) (c : ParamsCtx t) (mach : t.State) : Prop where
  /-- the parameter move code runs straight to `mach` -/
  straight : t.Straight c.paramCode c.headed mach
  /-- every parameter spot holds its argument word in `mach` -/
  values :
    ∀ i (h : i < c.fn.params.length),
      t.spotValue mach ((t.kit.ctxOf c.fn).spot c.fn.params[i]) = some (c.word i)
  /-- only the parameter spots and scratch registers were written -/
  writes : t.MovesWrite c.base (c.fn.params.map (t.kit.ctxOf c.fn).spot) c.headed mach

/-- **The parameter moves run.** From a state in the body of the frame where each parameter word
is in the spot it arrives in, the parallel move of the prologue leaves each in its parameter's
spot, writing nothing but the parameters' spots and scratch registers. -/
private theorem params_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : ParamsCtx t}
    (req : ParamsReq t c) : ∃ mach, ParamsOut t c mach := by
  let moves :=
    SelKit.paramMoves (t.kit.conv.argRegs c.fn.hiddenResult) (t.frameOf c.fn)
      (c.fn.params.map (t.kit.ctxOf c.fn).spot)
  let store : Spot t.Reg → BitVec t.wordBits := fun s => (t.spotValue c.headed s).getD 0
  let sm : t.SpotMovesCtx :=
    { fn := c.fn
      base := c.base
      state := c.headed
      dsts := c.fn.params
      known := (List.range c.fn.params.length).map (t.srcSpot c.fn.hiddenResult (t.frameOf c.fn))
      moves
      store
      code := c.paramCode }
  have spotReq : t.SpotMovesReq sm :=
    { body := req.body
      dstsOk := fun loc hl => req.ok.locs loc (List.mem_append_left _ hl)
      distinct := allDistinct_nodup req.distinct
      knownRegs := fun r hr => by
        obtain ⟨i, -, e⟩ := List.mem_map.mp hr
        simp only [srcSpot] at e
        split at e
        · cases e
          exact (laws.argRegs_ok _ _ (List.getElem_mem _)).1
        · cases e
      knownSlots := fun o ho =>
        ⟨((param_slots laws req.ok).2 ho).1, .inr ((param_slots laws req.ok).2 ho).2⟩
      dstsEq := paramMoves_dsts _ _ _
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        simp only [sm, moves, paramMoves_eq, List.getElem_map, List.getElem_zip, List.getElem_range,
          Lin.Operand.loc.injEq] at hs
        subst hs
        exact
          List.mem_map_of_mem (List.mem_range.mpr (by simpa [sm, moves, paramMoves_eq] using hi))
      holds := fun s hs => by
        obtain ⟨i, hi, e⟩ := List.mem_map.mp hs
        simp [← e, sm, store, req.values i (List.mem_range.mp hi)]
      hcode := req.hparams }
  obtain ⟨mach, out⟩ := spotMoves_run laws patterns spotReq
  refine ⟨mach, out.straight, fun i hi => ?_, out.writes⟩
  have hdst :=
    out.dstsHeld _
      (List.getElem_mem (l := moves) (n := i) (by simpa [moves, paramMoves_eq] using hi))
  simpa [sm, moves, paramMoves_eq, Src.eval, store, req.values i hi] using hdst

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

/-- **Lin's entry memory is a view of the machine's after the prologue.** Lin's memory is the
caller's with the data block's region added and the machine's bytes in it; the machine's memory
after the prologue has the entry's bytes outside the call's stack and in the data block, and the
data block lies in the stack and may be written. Without the data block's region, Lin reaches
nothing of the stack. -/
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
        frameAt.inData frame a = true := by
    intro a h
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

/-- The saved registers are callee-saved. -/
public theorem savedRegs_callee {t : SelTarget} (laws : t.Laws) (fn : Lin.Fn (Loc t.Reg)) :
    ∀ r ∈ (t.frameOf fn).savedRegs, r ∈ t.kit.conv.calleeSaved := fun r hr => by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter] at hr
  rw [← laws.frameConv_calleeSaved]
  exact hr.1

/-- Arithmetic bounds ensuring an incoming stack word lies outside the frame's saved area. This
is proof-only evidence. -/
private structure IncomingBounds (wordBits wordBytes top stackBytes bodyBytes idx j : Nat) :
    Prop where
  /-- body size fits inside frame size -/
  hbody : bodyBytes ≤ stackBytes
  /-- frame and incoming offset fit below `2 ^ (wordBits - 1)` -/
  hfit : stackBytes + wordBytes * idx < 2 ^ (wordBits - 1)
  /-- frame fits below `top` -/
  hle : stackBytes ≤ top
  /-- `top` fits in `wordBits` bits -/
  htop : top < 2 ^ wordBits
  /-- byte index `j` lies within one word -/
  hj : j < wordBytes
  /-- word width is 32 or 64 bits -/
  hbits : wordBits = 32 ∨ wordBits = 64
  /-- word byte size is `wordBits / 8` -/
  hwb : wordBytes = wordBits / 8

/-- An incoming stack word above the frame lies outside the frame's saved area. -/
private theorem incoming_apart_saved {wordBits wordBytes top stackBytes bodyBytes idx j : Nat}
    (b : IncomingBounds wordBits wordBytes top stackBytes bodyBytes idx j) :
    inRange (top - stackBytes + bodyBytes) (stackBytes - bodyBytes)
        ((BitVec.ofNat wordBits top + BitVec.ofNat wordBits (wordBytes * idx)).toNat + j) =
      false := by
  have hbody := b.hbody
  have hfit := b.hfit
  have hle := b.hle
  have htop := b.htop
  have hj := b.hj
  have hwb := b.hwb
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  rcases b.hbits with rfl | rfl <;>
    simp only [hwb, Nat.reduceDiv, Nat.reduceSub, Nat.reducePow] at hfit htop hj ⊢ <;>
    omega

/-- Inputs for proving that parameter words remain available after the prologue head. This is
data. -/
private structure HeadArgsCtx (t : SelTarget) where
  /-- function being entered -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected instructions for `fn` -/
  instrs : List t.Instr
  /-- entry run context -/
  run : t.EntryRun
  /-- stack budget reserved for the call -/
  need : Nat
  /-- entry address of the function -/
  addr : Nat
  /-- caller Lin memory -/
  linMem : Memory
  /-- machine state after the prologue head -/
  headed : t.State

/-- Preconditions for proving that parameter words remain available after the prologue head. This
is proof-only evidence. -/
private structure HeadArgsReq (t : SelTarget) (c : HeadArgsCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.fn c.instrs
  /-- entry state satisfies the calling convention -/
  ready : t.EntryReady c.run c.need c.addr c.fn.hiddenResult c.linMem
  /-- prologue head ran to `c.headed` -/
  head : t.HeadRan (t.frameOf c.fn) (c.run.sp.toNat + t.retBytes) c.run.entry c.headed
  /-- the function's frame fits within `c.need` -/
  needLe : (t.frameOf c.fn).stackBytes ≤ c.need
  /-- argument count matches parameter count -/
  len : c.run.args.length = c.fn.params.length

/-- **After the head of the prologue, each parameter word is where it arrives**: in its argument
register, which the head keeps, or in the caller's stack word above the frame, which it does not
write. -/
private theorem head_args {t : SelTarget} (laws : t.Laws) {c : HeadArgsCtx t}
    (req : HeadArgsReq t c) {i : Nat} (hi : i < c.fn.params.length) :
    t.spotValue c.headed (t.srcSpot c.fn.hiddenResult (t.frameOf c.fn) i) =
      some (c.run.args.getD i 0) := by
  have fits := req.ok.paramsFit
  have noWrap := req.ready.ok.noWrap
  have room := req.ready.ok.stackRoom
  have hneed := req.needLe
  have hlen := req.len
  have := dataOffset_le (t.frameOf c.fn)
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < c.run.args.length by omega), Option.getD_some, srcSpot]
  split
  · -- an argument register, which is allocatable and so neither pointer nor scratch
    rename_i inRegs
    have alloc := laws.allocatable_ne (laws.argRegs_ok _ _ (List.getElem_mem inRegs)).1
    rw [spotValue, req.head.regs _ alloc.1 alloc.2.1 alloc.2.2.1,
      req.ready.ok.args.regArgs i inRegs (by omega)]
  · -- a stack word past the frame, which the head does not write even when its address wraps
    rw [← req.ready.ok.args.stackArgs i (by omega) (by omega)]
    simp only [spotValue, req.head.sp, Option.bind_some, wordAt, incomingOffset_eq]
    have topEq :
      c.run.sp + BitVec.ofNat t.wordBits t.retBytes =
        BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes) :=
      BitVec.eq_of_toNat_eq
        (by
          rw [BitVec.toNat_add, ofNat_toNat_of_lt (by omega), ofNat_toNat_of_lt noWrap,
            Nat.mod_eq_of_lt noWrap])
    have addrEq :
      BitVec.ofNat t.wordBits (c.run.sp.toNat + t.retBytes - (t.frameOf c.fn).stackBytes) +
          BitVec.ofNat t.wordBits
            ((t.frameOf c.fn).stackBytes +
              (t.frameOf c.fn).wordBytes * (i - (t.kit.conv.argRegs c.fn.hiddenResult).length)) =
        c.run.sp + BitVec.ofNat t.wordBits t.retBytes +
          BitVec.ofNat t.wordBits
            (t.wordBytes * (i - (t.kit.conv.argRegs c.fn.hiddenResult).length)) := by
      rw [show (t.frameOf c.fn).wordBytes = t.wordBytes from laws.frameConv_wordBytes, ←
        BitVec.ofNat_add, ← Nat.add_assoc, Nat.sub_add_cancel (by omega), topEq, ← BitVec.ofNat_add]
    rw [addrEq, topEq]
    have hmul :
      t.wordBytes * (i - (t.kit.conv.argRegs c.fn.hiddenResult).length) ≤
        t.kit.frameConv.wordBytes * c.fn.params.length := by
      rw [laws.frameConv_wordBytes]
      exact Nat.mul_le_mul_left _ (by omega)
    have hfit' :
      (t.frameOf c.fn).stackBytes +
          t.wordBytes * (i - (t.kit.conv.argRegs c.fn.hiddenResult).length) <
        2 ^ (t.wordBits - 1) := by
      rw [← laws.wordBits_kit]
      omega
    exact
      load8_congr req.head.regions
        (fun j lt =>
          req.head.bytes _
            (incoming_apart_saved
              { hbody := this.2
                hfit := hfit'
                hle := by omega
                htop := noWrap
                hj := lt
                hbits := laws.wordBits_eq
                hwb := rfl }))
        (fun j _ => by rw [req.head.defined, req.ready.defined])

/-! ## The prologue simulates Lin's entry -/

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
  /-- parameter moves ran from `c.headed` to `c.mach` -/
  params :
    ParamsOut t
      ⟨c.entry.image.fn, c.entry.image.instrs, c.paramCode,
        BitVec.ofNat t.wordBits
          (c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes),
        c.headed, fun i => c.entry.run.args.getD i 0⟩
      c.mach

/-- Memory preservation and view facts after the prologue completes. This is proof-only
evidence. -/
private structure EntryMemOut (t : SelTarget) (c : EntryAgreesCtx t) : Prop where
  /-- bytes outside the private and saved areas match the entry memory -/
  machEntry :
    let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
    ∀ a,
      a < spVal ∨
          (spVal + (t.frameOf c.entry.image.fn).dataOffset ≤ a ∧
            a < spVal + (t.frameOf c.entry.image.fn).bodyBytes) ∨
          c.entry.run.sp.toNat + t.retBytes ≤ a →
        (t.mem c.mach).bytes a = (t.mem c.entry.run.entry).bytes a
  /-- saved-area bytes match the post-head memory -/
  savedKept :
    let frameAt := c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed
    ∀ a,
      frameAt.savedArea (t.kit.ctxOf c.entry.image.fn).frame a = true →
        (t.mem c.mach).bytes a = (t.mem c.headed).bytes a
  /-- Lin's entry memory is a view of `t.mem c.mach` -/
  memView :
    let frameAt := c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed
    MemView c.entry.lin.mem (t.mem c.mach) (frameAt.hidden (t.frameOf c.entry.image.fn))
  /-- bytes readable after leaving the frame lie outside the call's stack -/
  leaveView :
    let frameAt := c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed
    ∀ a,
      (leaveFrame c.entry.lin.mem (frameAt.sp.toNat + (t.frameOf c.entry.image.fn).dataOffset)
                (t.frameOf c.entry.image.fn).dataBytes).readable
            a 1 =
          true →
        frameAt.inStack a = false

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
  obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
  cases s with
  | reg _ => simp [spotWords] at hw
  | slot o =>
    simp only [spotWords, List.mem_singleton] at hw
    subst hw
    have := (param_slots laws req.ok).1 hs
    rw [spNat]
    omega

/-- Bytes outside the frame's private and saved areas match the entry memory after the prologue. -/
private theorem entry_mach_bytes {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) {a : Nat}
    (ha :
      let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
      a < spVal ∨
        (spVal + (t.frameOf c.entry.image.fn).dataOffset ≤ a ∧
          a < spVal + (t.frameOf c.entry.image.fn).bodyBytes) ∨
        c.entry.run.sp.toNat + t.retBytes ≤ a) :
    (t.mem c.mach).bytes a = (t.mem c.entry.run.entry).bytes a := by
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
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

/-- Memory bytes outside the frame's private area and saved area equal the entry memory bytes
after the prologue, and the resulting memory forms a view for Lin's entry state. -/
private theorem entry_mem_view {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) : EntryMemOut t c := by
  let frameAt := c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.entry.lin⟩) req.spec.hlin
  have room := req.spec.ready.ok.stackRoom
  have noWrap := req.spec.ready.ok.noWrap
  have hneed := req.spec.needLe
  have dataBelow := (t.frameOf c.entry.image.fn).data_below_saved
  have dl := dataOffset_le (t.frameOf c.entry.image.fn)
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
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
  have frameSp : frameAt.sp.toNat = spVal := spNat
  obtain ⟨memView, leaveView⟩ :=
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
          entry_mach_bytes laws req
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
  refine ⟨fun _ ha => entry_mach_bytes laws req ha, fun a inSaved => ?_, memView, leaveView⟩
  simp only [FrameAt.savedArea, frameAt, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq,
    ctxOf_frame] at inSaved
  exact
    writes.bytes a fun w hw => by
      have := entry_param_words_in laws req hw
      omega

/-- Evidence that register `r` is callee-saved and not saved in `fn`'s frame. This is proof-only
evidence. -/
private structure UnsavedCallee {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) (r : t.Reg) : Prop where
  /-- `r` is callee-saved by the target convention -/
  callee : r ∈ t.kit.conv.calleeSaved
  /-- `r` is not saved in `fn`'s frame -/
  notSaved : r ∉ (t.kit.ctxOf fn).frame.savedRegs

/-- Unsaved callee-saved registers retain their entry values after the prologue. -/
private theorem entry_unsaved_kept {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) {r : t.Reg} (u : UnsavedCallee c.entry.image.fn r) :
    t.regs c.mach r = t.regs c.entry.run.entry r := by
  have callee := u.callee
  have notSaved := u.notSaved
  obtain ⟨regs, writes, whichRegs⟩ := req.params.writes
  have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
  rw [← req.head.regs r alloc.1 alloc.2.1 alloc.2.2.1]
  refine writes.regs r fun hr => ?_
  rcases whichRegs r hr with h | h
  · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp h
    obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp hs
    cases mem_spotRegs_spot hr
    refine notSaved ?_
    simp only [ctxOf_frame, frameOf, Frame.layout, savedRegsOf, List.mem_filter,
      List.contains_iff_mem, List.mem_append, List.mem_flatMap]
    refine ⟨?_, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩
    rw [laws.frameConv_calleeSaved]
    exact callee
  · exact alloc.2.2.1 h

/-- Every location live at entry holds its parameter word after the prologue. -/
private theorem entry_live_params {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) {loc : Loc t.Reg}
    (live :
      ((t.kit.ctxOf c.entry.image.fn).live.liveBefore c.entry.lin.pc).contains
          (t.kit.locIndex loc) =
        true) :
    t.spotValue c.mach ((t.kit.ctxOf c.entry.image.fn).spot loc) = some (c.entry.lin.vals loc) := by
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
  rw [(setVals_getElem linOut.vals nodup).2 i hi hiArgs, req.params.values i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiArgs]

/-- The post-prologue state satisfies `FrameAt.Entered` for the function entry. -/
private theorem entry_entered {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    (c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed).Entered
      (t.kit.ctxOf c.entry.image.fn).frame := by
  have room := req.spec.ready.ok.stackRoom
  have hneed := req.spec.needLe
  exact
    { sp := by simp [EntryRun.frameAt, req.spec.ready.ok.spAt]
      retAt := req.spec.ready.ok.retAt
      writable := by
        rw [ctxOf_frame]
        refine writable_sub room.2 ?_ ?_
        · simp only [EntryRun.frameAt]
          omega
        · simp only [EntryRun.frameAt]
          omega
      defined := req.spec.ready.defined
      keptDefined := req.spec.ready.ok.keptDefined
      savedCallee := savedRegs_callee laws c.entry.image.fn
      ran := req.head.ran }

/-- The post-prologue state agrees with Lin's entry state after the prologue head and parameter
moves complete. -/
private theorem entry_agrees {t : SelTarget} (laws : t.Laws) {c : EntryAgreesCtx t}
    (req : EntryAgreesReq t c) :
    t.Agrees (t.kit.ctxOf c.entry.image.fn)
      (c.entry.run.frameAt (t.frameOf c.entry.image.fn) c.entry.need c.headed) c.entry.lin
      c.mach := by
  have linOut := fn_entry_some (c := ⟨_, _, _, _, _, c.entry.lin⟩) req.spec.hlin
  have room := req.spec.ready.ok.stackRoom
  have noWrap := req.spec.ready.ok.noWrap
  have hneed := req.spec.needLe
  let spVal := c.entry.run.sp.toNat + t.retBytes - (t.frameOf c.entry.image.fn).stackBytes
  have spNat : (BitVec.ofNat t.wordBits spVal).toNat = spVal := ofNat_toNat_of_lt (by omega)
  obtain ⟨regs, writes, -⟩ := req.params.writes
  have machRegions : (t.mem c.mach).regions = (t.mem c.entry.run.entry).regions :=
    writes.regions.trans req.head.regions
  have memOut := entry_mem_view laws req
  exact
    { live := fun _ live => entry_live_params laws req live
      sp := req.params.straight.sp.trans req.head.sp
      mem := memOut.memView
      callerKept := fun a _ outside => by
        simp [FrameAt.inStack, EntryRun.frameAt, inRange] at outside
        exact memOut.machEntry a (by omega)
      savedKept := memOut.savedKept
      world := by rw [writes.world, req.head.world, linOut.world]
      running := by rw [writes.exitStatus, req.head.exitStatus, req.spec.ready.ok.running]
      frameTop := by
        rw [ctxOf_frame]
        simp only [EntryRun.frameAt]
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
      noWrap
      defined := writes.defined req.head.defined
      regions := machRegions
      aligned := req.spec.ready.ok.aligned
      keptDefined := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact writes.defRegs _ req.head.fp
        · exact
            writes.defRegs _
              (req.head.defRegs _ (req.spec.ready.ok.keptDefined r (List.mem_cons_of_mem _ hr)))
      unsavedKept := fun _ callee notSaved => entry_unsaved_kept laws req ⟨callee, notSaved⟩
      leaveView := memOut.leaveView
      entered := entry_entered laws req }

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
  have henter :=
    patterns.enter_runs (t.frameOf c.image.fn) c.run.entry (c.run.sp.toNat + t.retBytes)
      c.run.retAddr laws.frameConv_wordBytes (by simp [spec.ready.ok.spAt]) spec.ready.ok.retAt
      noWrap (by omega) aligned (writable_sub room.2 (by omega) (by omega)) spec.ready.defined
      spec.ready.ok.keptDefined (savedRegs_callee laws c.image.fn)
  match henter with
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
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. The
frame records the state the head of the prologue leaves, which the epilogue reads. The run takes
at most as many steps of `stepCode` as the selected code has instructions. -/
public theorem selectEntry {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {c : t.EntryCtx}
    (spec : t.EntrySpec c) :
    ∃ headed mach steps, t.EntryOut c.image c.run c.need c.lin headed mach steps := by
  have ok := select_ok spec.sel
  obtain ⟨pro, bodyCode, hcode⟩ := ok.code
  have hpro := hcode.1
  have hinstrs := hcode.2.2
  obtain ⟨paramCode, hp⟩ := prologue_ok hpro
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
  have hArgs :
    ∀ i,
      i < c.image.fn.params.length →
        t.spotValue headed (t.srcSpot c.image.fn.hiddenResult (t.frameOf c.image.fn) i) =
          some (c.run.args.getD i 0) :=
    fun i hi =>
    head_args laws (c := ⟨c.image.fn, c.image.instrs, c.run, c.need, c.addr, c.linMem, headed⟩)
      ⟨ok, spec.ready, head, hneed, len.symm⟩ hi
  obtain ⟨mach, paramsOut⟩ :=
    params_run laws patterns (c :=
      ⟨c.image.fn, c.image.instrs, paramCode, BitVec.ofNat t.wordBits spVal, headed, fun i =>
        c.run.args.getD i 0⟩)
      ⟨ok, hp.hparams, hp.distinct, body, hArgs⟩
  have start :
    t.patternStart c.image.fn 0 = (t.kit.enter (t.frameOf c.image.fn) ++ paramCode).length := by
    simp [patternStart, hpro, hp.proEq, SelKit.selectCode, Except.toOption]
    rfl
  refine ⟨headed, mach, (t.kit.enter (t.frameOf c.image.fn) ++ paramCode).length, ?_, ?_, ?_⟩
  · rw [hinstrs, hp.proEq]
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
        rw [hinstrs, hp.proEq, Nat.zero_add]
        exact (List.getElem?_append_left h).trans (List.getElem?_eq_getElem h)
  · exact
      entry_agrees laws (c := ⟨c, paramCode, headed, mach⟩) ⟨spec, ok, hp.distinct, head, paramsOut⟩

end SelTarget

end Millipede.Backend
