module

public import Millipede.Backend.SelStep
public import Millipede.Backend.LinStep

/-!
# The prologue

`selectEntry` proves that from an entry under the C convention the prologue runs in `stepCode` to
the first pattern and leaves a state that agrees with Lin's entry state: the head runs as
`Patterns.enter_runs` says, and `params_run` moves the parameter words to their locations.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Lin's entry -/

/-- Setting distinct destinations sets each to its own word. -/
theorem setVals_getElem {L : Type} [DecidableEq L] {vals vals' : L → Word 64} :
    ∀ {dsts : List L} {values : List (Word 64)},
      Lin.setVals vals dsts values = some vals' → dsts.Nodup →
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
theorem fn_entry_some {L : Type} [DecidableEq L] {setting : Lin.Setting L 64} {fn : Lin.Fn L}
    {args : List (Word 64)} {mem : Memory} {world : World} {lin : Lin.State L 64}
    (h : fn.entry setting args mem world = some lin) :
    Lin.setVals (setting.junk 0) fn.params args = some lin.vals ∧ lin.pc = 0 ∧
      lin.world = world ∧ lin.mem.bytes = mem.bytes ∧
      lin.mem.regions = frameRegion setting.dataAddr fn.dataBytes :: mem.regions := by
  simp only [Lin.Fn.entry, enterFrame, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, hmem, vals, hvals, rfl⟩ := h
  split at hmem <;> cases hmem; exact ⟨hvals, rfl, rfl, rfl, rfl⟩

/-- The Lin setting of a run's entry: calls destroy the caller-saved registers, and the data
block is where the selected frame puts it. -/
def EntryRun.setting {t : SelTarget} (run : t.EntryRun) (image : t.SelImage) :
    Lin.Setting (Loc t.Reg) 64 :=
  { oracle := t.oracle image.env, syscalls := t.syscalls image.env, calls := image.calls,
    dataAddr := t.dataAddrAt (t.frameOf image.fn) run.sp, junk := run.junk,
    clobbered := t.kit.conv.callClobbers }

/-- What a run's entry state gives: an entry under the convention at `addr` using `need` bytes
of stack, a memory Lin views as `linMem` with the call's stack and the caller's addresses
hidden, and no byte undefined. This is proof-only evidence. -/
structure EntryReady (t : SelTarget) (run : t.EntryRun) (need addr : Nat) (hiddenResult : Bool)
    (linMem : Memory) : Prop where
  /-- the entry is under the convention -/
  ok : t.EntryOk addr hiddenResult run.args run.retAddr need run.entry run.sp
  /-- Lin's memory is a view of the machine's -/
  view : MemView linMem (t.mem run.entry)
    (fun a => run.callerHidden a || inRange (run.sp.toNat + t.retBytes - need) need a)
  /-- no byte is undefined -/
  defined : ∀ a, t.undef run.entry a = false

/-! ## The prologue's pieces -/

/-- What the prologue is: the head, then the parallel move of the parameters to their distinct
locations. -/
theorem prologue_ok {t : SelTarget} {ctx : SelCtx t.Reg} {params : List (Spot t.Reg)}
    {pro : List t.Instr} (h : t.kit.prologue ctx params = .ok pro) :
    allDistinct params = true ∧ ∃ paramCode,
      t.kit.parallelMove t.kit.temp
        (SelKit.paramMoves (t.kit.conv.argRegs ctx.hiddenResult) ctx.frame params) = .ok paramCode ∧
      pro = t.kit.enter ctx.frame ++ paramCode := by
  simp only [SelKit.prologue, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h <;> (try split at h) <;> simp_all

/-- The spot a parameter word arrives in under the convention of a function whose result goes
through a hidden pointer or not. -/
def srcSpot (t : SelTarget) (hiddenResult : Bool) (frame : Frame t.Reg) (i : Nat) : Spot t.Reg :=
  if h : i < (t.kit.conv.argRegs hiddenResult).length then .reg (t.kit.conv.argRegs hiddenResult)[i]
  else .slot (frame.incomingOffset (i - (t.kit.conv.argRegs hiddenResult).length))

/-- The parameter moves move each parameter's word from where it arrives. -/
theorem paramMoves_eq {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params =
      (params.zip ((List.range params.length).map fun i => .loc (t.srcSpot hiddenResult frame i))).map
        fun (dst, src) => { dst, src } := by
  simp only [SelKit.paramMoves, SelKit.paramSources, srcSpot]
  congr 2; congr 1; funext i; split <;> rfl

/-- The parameter moves write the parameters' spots. -/
theorem paramMoves_dsts {t : SelTarget} (hiddenResult : Bool) (frame : Frame t.Reg)
    (params : List (Spot t.Reg)) :
    (SelKit.paramMoves (t.kit.conv.argRegs hiddenResult) frame params).map (·.dst) = params := by
  simp [paramMoves_eq, Function.comp_def, List.map_fst_zip]

/-- The offset of an incoming stack word is past the frame. -/
theorem incomingOffset_eq {R : Type} (frame : Frame R) (j : Nat) :
    frame.incomingOffset j = frame.stackBytes + 8 * j := rfl

/-- A frame word a parameter names is a spill slot, at a multiple of eight below the data block,
and one a parameter arrives in is past the frame, at a multiple of eight below `2 ^ 63`. -/
theorem param_slots {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {o : Nat} :
    (Spot.slot o ∈ fn.params.map (t.kit.ctxOf fn).spot →
      o % 8 = 0 ∧ o + 8 ≤ (t.frameOf fn).dataOffset) ∧
    (Spot.slot o ∈ (List.range fn.params.length).map (t.srcSpot fn.hiddenResult (t.frameOf fn)) →
      o % 8 = 0 ∧ (t.frameOf fn).stackBytes ≤ o ∧ o < 2 ^ 63) := by
  have := ok.paramsFit; have := (t.frameOf fn).stackBytes_aligned
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨loc, hloc, e⟩ := List.mem_map.mp h
    have locOk := ok.locs loc (List.mem_append_left _ hloc)
    cases loc with
    | reg _ => cases e
    | stack n =>
      simp only [SelCtx.spot, Spot.slot.injEq, SelKit.locOk, decide_eq_true_eq] at e locOk; subst e
      have := (t.frameOf fn).spill_below_data n locOk
      exact ⟨by simp only [ctxOf_frame, Frame.spillOffset]; omega, this⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    simp only [List.mem_range, srcSpot] at hi e
    split at e
    · cases e
    · simp only [Spot.slot.injEq, incomingOffset_eq] at e; subst e; omega

/-- **The parameter moves run.** From a state in the body of the frame where each parameter word
is in the spot it arrives in, the parallel move of the prologue leaves each in its parameter's
spot, writing nothing but the parameters' spots and scratch registers. -/
theorem params_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {paramCode : List t.Instr}
    (hparams : t.kit.parallelMove t.kit.temp
      (SelKit.paramMoves (t.kit.conv.argRegs fn.hiddenResult) (t.frameOf fn)
        (fn.params.map (t.kit.ctxOf fn).spot)) = .ok paramCode)
    (distinct : allDistinct (fn.params.map (t.kit.ctxOf fn).spot) = true)
    {base : BitVec 64} {headed : t.State} (body : t.InBody base (t.frameOf fn).stackBytes headed)
    {word : Nat → BitVec 64} (values : ∀ i, i < fn.params.length →
      t.spotValue headed (t.srcSpot fn.hiddenResult (t.frameOf fn) i) = some (word i)) :
    ∃ mach, t.Straight paramCode headed mach ∧
      (∀ i (h : i < fn.params.length),
        t.spotValue mach ((t.kit.ctxOf fn).spot fn.params[i]) = some (word i)) ∧
      t.MovesWrite base (fn.params.map (t.kit.ctxOf fn).spot) headed mach := by
  let dsts := fn.params.map (t.kit.ctxOf fn).spot
  let known := (List.range fn.params.length).map (t.srcSpot fn.hiddenResult (t.frameOf fn))
  let moves := SelKit.paramMoves (t.kit.conv.argRegs fn.hiddenResult) (t.frameOf fn) dsts
  have hdsts : moves.map (·.dst) = dsts := paramMoves_dsts fn.hiddenResult (t.frameOf fn) dsts
  have dstIn : ∀ m ∈ moves, m.dst ∈ dsts := fun m hm => hdsts ▸ List.mem_map_of_mem hm
  have dstOk : ∀ d ∈ dsts, ∃ loc, t.kit.locOk fn loc = true ∧ d = (t.kit.ctxOf fn).spot loc :=
    fun d hd => let ⟨loc, hloc, e⟩ := List.mem_map.mp hd
      ⟨loc, ok.locs loc (List.mem_append_left _ hloc), e.symm⟩
  -- a parameter's register is allocatable, and so is an argument register
  have regOk : ∀ r, Spot.reg r ∈ dsts ++ known → r ∉ t.kit.conv.scratch := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨loc, locOk, e⟩ := dstOk _ hr
      exact ((locOk_spot laws locOk).2.1 r (by cases loc <;> simp_all [SelCtx.spot])).1
    · obtain ⟨i, -, e⟩ := List.mem_map.mp hr
      simp only [srcSpot] at e
      split at e
      · cases e; exact (laws.allocatable_ok _ (laws.argRegs_ok _ _ (List.getElem_mem _)).1).2
      · cases e
  -- the store of words the moves start from
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue headed s).getD 0
  have storeAt : ∀ i, i < fn.params.length → store (t.srcSpot fn.hiddenResult (t.frameOf fn) i) = word i :=
    fun i hi => by simp [store, values i hi]
  have := dataOffset_le (t.frameOf fn)
  obtain ⟨mach, run, done⟩ := parallelMove_runs (laws.moveLaws patterns)
    ⟨base, (t.frameOf fn).stackBytes, .reg t.kit.temp :: (dsts ++ known), known⟩ moves
    { tempIn := List.mem_cons_self ..
      distinct := hdsts ▸ allDistinct_nodup distinct
      noTemp := fun m hm e => regOk _ (List.mem_append_left _ (e ▸ dstIn m hm)) laws.temp_scratch
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        simp only [moves, paramMoves_eq, List.getElem_map, List.getElem_zip, List.getElem_range,
          Lin.Operand.loc.injEq] at hs
        subst hs
        exact List.mem_map_of_mem (List.mem_range.mpr (by simpa [moves, paramMoves_eq, dsts] using hi)) }
    (store := store)
    { apart := SpotsApart.of_words body.noWrap
        (fun r hr => (List.mem_cons.mp hr).elim (fun e => .inr (by cases e; rfl))
          fun hr => .inl (regOk r hr))
        (fun o ho => by
          rcases List.mem_cons.mp ho with e | ho
          · cases e
          rcases List.mem_append.mp ho with ho | ho
          · have := (param_slots ok).1 ho; exact ⟨this.1, .inl (by dsimp only; omega)⟩
          · have := (param_slots ok).2 ho; exact ⟨this.1, .inr this.2⟩)
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_left _ (dstIn m hm))
      dstOk := fun m hm => by
        obtain ⟨loc, locOk, e⟩ := dstOk _ (dstIn m hm)
        rw [e]; exact (locOk_spot laws locOk).1
      holds := fun s hs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        rw [values i (List.mem_range.mp hi), storeAt i (List.mem_range.mp hi)]
      body := body }
    hparams
  refine ⟨mach, run, fun i hi => ?_, by have := done.writes; rwa [hdsts] at this⟩
  have := done.dsts _ (List.getElem_mem (l := moves) (n := i) (by simpa [moves, paramMoves_eq, dsts] using hi))
  simpa [moves, paramMoves_eq, dsts, Src.eval, storeAt i hi] using this

/-! ## Agreement at entry -/

/-- **Lin's entry memory is a view of the machine's after the prologue.** Lin's memory is the
caller's with the data block's region added and the machine's bytes in it; the machine's memory
after the prologue has the entry's bytes outside the call's stack and in the data block, and the
data block lies in the stack and may be written. Without the data block's region, Lin reaches
nothing of the stack. -/
theorem entry_view {t : SelTarget} {frameAt : t.FrameAt} {frame : Frame t.Reg}
    {linMem entryMem machMem linEntry : Memory}
    (view : MemView linMem entryMem (fun a => frameAt.callerHidden a || frameAt.inStack a))
    (linBytes : linEntry.bytes = (withMachineBlock linMem entryMem
      (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).bytes)
    (linRegions : linEntry.regions =
      frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes :: linMem.regions)
    (regions : machMem.regions = entryMem.regions)
    (bytes : ∀ a, frameAt.inStack a = false ∨ frameAt.inData frame a = true →
      machMem.bytes a = entryMem.bytes a)
    (dataIn : ∀ a, frameAt.inData frame a = true →
      frameAt.inStack a = true ∧ machMem.writable a 1 = true) :
    MemView linEntry machMem (frameAt.hidden frame) ∧
      ∀ a, (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).readable a 1 =
        true → frameAt.inStack a = false := by
  have access := access_of_regions regions
  -- a byte of the block's region is in the data block
  have inBlock : ∀ a, (frameRegion (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).contains a =
      true → frameAt.inData frame a = true := fun a h => by
    simp [frameRegion, Region.contains, FrameAt.inData, inRange] at h ⊢
    exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  refine ⟨⟨fun a notHidden => ?_, fun a h => ?_, fun a h => ?_⟩, fun a h => ?_⟩
  · -- a byte of the data block is the machine's, and any other Lin sees the caller's
    rw [linBytes]
    by_cases data : frameAt.inData frame a
    · rw [bytes a (.inr data)]; simp_all [withMachineBlock, FrameAt.inData, inRange]
    · obtain ⟨outside, caller⟩ : frameAt.inStack a = false ∧ frameAt.callerHidden a = false := by
        simpa [FrameAt.hidden, data] using notHidden
      have notIn : ¬ (frameAt.sp.toNat + frame.dataOffset ≤ a ∧
          a < frameAt.sp.toNat + frame.dataOffset + frame.dataBytes) := by
        simpa [FrameAt.inData, inRange] using data
      rw [bytes a (.inl outside), view.agree a (by simp [outside, caller])]
      simp [withMachineBlock, notIn]
  · obtain ⟨r, hr, contains⟩ : ∃ r ∈ linEntry.regions, r.contains a = true := by
      simpa [Memory.readable] using h
    rw [linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have data := inBlock a contains
      exact ⟨Memory.readable_of_writable (dataIn a data).2, by simp [FrameAt.hidden, (dataIn a data).1, data]⟩
    · obtain ⟨machReadable, notHidden⟩ := view.readable a (by simpa [Memory.readable] using ⟨r, hr, contains⟩)
      simp only [Bool.or_eq_false_iff] at notHidden
      exact ⟨by rw [(access _ _).1]; exact machReadable, by simp [FrameAt.hidden, notHidden]⟩
  · obtain ⟨r, hr, w, contains⟩ : ∃ r ∈ linEntry.regions, r.writable = true ∧ r.contains a = true := by
      simpa [Memory.writable] using h
    rw [linRegions] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (dataIn a (inBlock a contains)).2
    · rw [(access _ _).2]; exact view.writable a (by simpa [Memory.writable] using ⟨r, hr, w, contains⟩)
  · have regs : (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).regions =
        linMem.regions := by
      simp only [leaveFrame, linRegions]; exact List.erase_cons_head _ _
    have := (view.readable a (by simpa [Memory.readable, regs] using h)).2
    simp only [Bool.or_eq_false_iff] at this
    exact this.2

/-- What the head of the prologue leaves that the parameter words need, as `Patterns.enter_runs`
says. This is proof-only evidence. -/
structure HeadRan (t : SelTarget) (frame : Frame t.Reg) (top : Nat) (entry headed : t.State) :
    Prop where
  /-- the stack pointer is the body's -/
  sp : t.regs headed t.sp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- no register but the stack and frame pointers and scratch registers is written -/
  regs : ∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs headed r = t.regs entry r
  /-- no byte outside the saved area is written -/
  bytes : ∀ a, inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
    a = false → (t.mem headed).bytes a = (t.mem entry).bytes a
  /-- the regions are kept -/
  regions : (t.mem headed).regions = (t.mem entry).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef headed a = false

/-- The saved registers are callee-saved. -/
theorem savedRegs_callee {t : SelTarget} (laws : t.Laws) (fn : Lin.Fn (Loc t.Reg)) :
    ∀ r ∈ (t.frameOf fn).savedRegs, r ∈ t.kit.conv.calleeSaved := fun r hr => by
  simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter] at hr
  exact laws.frameConv_calleeSaved ▸ hr.1

/-- **After the head of the prologue, each parameter word is where it arrives**: in its argument
register, which the head keeps, or in the caller's stack word above the frame, which it does not
write. -/
theorem head_args {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {run : t.EntryRun} {need addr : Nat} {linMem : Memory}
    (ready : t.EntryReady run need addr fn.hiddenResult linMem) {headed : t.State}
    (head : t.HeadRan (t.frameOf fn) (run.sp.toNat + t.retBytes) run.entry headed)
    (needLe : (t.frameOf fn).stackBytes ≤ need) (len : run.args.length = fn.params.length) :
    ∀ i, i < fn.params.length →
      t.spotValue headed (t.srcSpot fn.hiddenResult (t.frameOf fn) i) = some (run.args.getD i 0) := by
  intro i hi
  have fits := ok.paramsFit
  have noWrap := ready.ok.noWrap
  have room := ready.ok.stackRoom
  have := (t.frameOf fn).data_below_saved
  have := dataOffset_le (t.frameOf fn)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < run.args.length by omega),
    Option.getD_some, srcSpot]
  split
  · -- an argument register, which is allocatable and so neither pointer nor scratch
    rename_i inRegs
    have alloc := laws.allocatable_ne (laws.argRegs_ok _ _ (List.getElem_mem inRegs)).1
    rw [spotValue, head.regs _ alloc.1 alloc.2.1 alloc.2.2.1, ready.ok.args.regArgs i inRegs (by omega)]
  · -- a stack word past the frame, which the head does not write even when its address wraps
    rw [← ready.ok.args.stackArgs i (by omega) (by omega)]
    simp only [spotValue, head.sp, Option.bind_some, wordAt, incomingOffset_eq]
    have addr : (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf fn).stackBytes) +
        BitVec.ofNat 64 ((t.frameOf fn).stackBytes +
          8 * (i - (t.kit.conv.argRegs fn.hiddenResult).length))).toNat =
        (run.sp + BitVec.ofNat 64 t.retBytes +
          BitVec.ofNat 64 (8 * (i - (t.kit.conv.argRegs fn.hiddenResult).length))).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [addr]
    exact load8_congr head.regions (fun j lt => head.bytes _ (by
        simp only [inRange, BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega))
      (fun j _ => by rw [head.defined, ready.defined])

/-! ## The prologue simulates Lin's entry -/

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. The
frame records the state the head of the prologue leaves, which the epilogue reads. The run takes
at most as many steps of `stepCode` as the selected code has instructions. -/
theorem selectEntry {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (run : t.EntryRun) (need : Nat) {addr : Nat} {linMem : Memory} {lin : Lin.State (Loc t.Reg) 64}
    (sel : t.kit.select image.fn = .ok image.instrs)
    (needLe : (t.frameOf image.fn).stackBytes ≤ need)
    (ready : t.EntryReady run need addr image.fn.hiddenResult linMem)
    (hlin : image.fn.entry (run.setting image) run.args
      (withMachineBlock linMem (t.mem run.entry) (t.dataAddrAt (t.frameOf image.fn) run.sp)
        (t.frameOf image.fn).dataBytes) (t.world run.entry) = some lin) :
    ∃ headed mach steps, steps ≤ image.instrs.length ∧
      t.CodeStepsIn image.instrs (run.sp.toNat + t.retBytes - need)
        (run.sp.toNat + t.retBytes) steps 0 run.entry (t.patternStart image.fn 0) mach ∧
      t.Agrees (t.kit.ctxOf image.fn) (run.frameAt (t.frameOf image.fn) need headed) lin mach := by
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
      (by simp [ready.ok.spAt]) ready.ok.retAt noWrap (by omega) aligned
      (writable_sub room.2 (by omega) (by omega)) ready.defined ready.ok.keptDefined
      (savedRegs_callee laws image.fn)
  -- the parameter moves
  obtain ⟨linVals, linPc, linWorld, linBytes, linRegions⟩ := fn_entry_some hlin
  have nodup : image.fn.params.Nodup :=
    List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup distinct)
  have len := (setVals_getElem linVals nodup).1
  have spNat : (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes)).toNat =
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes := by simp; omega
  have body : t.InBody (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes))
      (t.frameOf image.fn).stackBytes headed :=
    ⟨hSp, by rw [spNat]; omega, by
      rw [spNat, (access_of_regions hRegions _ _).2]; exact writable_sub room.2 (by omega) (by omega),
      by rw [spNat]; omega, hUndef⟩
  obtain ⟨mach, runMoves, values, ⟨regs, writes, whichRegs⟩⟩ := params_run laws patterns ok hparams
    distinct body (head_args laws ok ready ⟨hSp, hRegs, hBytes, hRegions, hUndef⟩ needLe len.symm)
  have start : t.patternStart image.fn 0 = (t.kit.enter (t.frameOf image.fn) ++ paramCode).length := by
    simp [patternStart, hpro, SelKit.selectCode, Except.toOption]; rfl
  refine ⟨headed, mach, (t.kit.enter (t.frameOf image.fn) ++ paramCode).length, by rw [hinstrs]; simp [ctxOf_frame], ?_, ?_⟩
  · -- the run of the whole prologue in `stepCode`
    have whole := (hRan.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)).append
      (runMoves.runsIn ⟨_, hSp, by rw [spNat]; omega, by rw [spNat]; omega⟩)
    rw [start]
    simpa using whole.codeSteps (code := image.instrs) (start := 0) fun i h => by
      rw [hinstrs, Nat.zero_add]
      exact (List.getElem?_append_left h).trans (List.getElem?_eq_getElem h)
  -- what the moves write: the parameters' spill slots, below the data block
  have wordsIn : ∀ w ∈ (image.fn.params.map (t.kit.ctxOf image.fn).spot).flatMap
      (t.spotWords (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes))),
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes ≤ w ∧
        w + 8 ≤ run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes +
          (t.frameOf image.fn).dataOffset := by
    intro w hw
    obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
    cases s with
    | reg _ => simp [spotWords] at hw
    | slot o =>
      simp only [spotWords, List.mem_singleton] at hw; subst hw
      have := (param_slots ok).1 hs
      rw [spNat]; omega
  have machEntry : ∀ a, a < run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes ∨
      (run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes + (t.frameOf image.fn).dataOffset ≤ a ∧
        a < run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes + (t.frameOf image.fn).bodyBytes) ∨
      run.sp.toNat + t.retBytes ≤ a → (t.mem mach).bytes a = (t.mem run.entry).bytes a := by
    intro a ha
    rw [writes.bytes a fun w hw => by have := wordsIn w hw; omega, hBytes a (by simp [inRange]; omega)]
  have machRegions : (t.mem mach).regions = (t.mem run.entry).regions :=
    writes.regions.trans hRegions
  have stackEq : ∀ a, (run.frameAt (t.frameOf image.fn) need headed).inStack a =
      inRange (run.sp.toNat + t.retBytes - need) need a := fun a => by
    simp only [FrameAt.inStack, EntryRun.frameAt]; congr 1; omega
  have frameSp : (run.frameAt (t.frameOf image.fn) need headed).sp.toNat =
      run.sp.toNat + t.retBytes - (t.frameOf image.fn).stackBytes := spNat
  obtain ⟨memView, leaveView⟩ := entry_view (frameAt := run.frameAt (t.frameOf image.fn) need headed)
    (frame := t.frameOf image.fn) (machMem := t.mem mach) (linEntry := lin.mem)
    (by have view := ready.view; simp only [← stackEq] at view; exact view)
    (by rw [frameSp]; exact linBytes) (by rw [frameSp]; exact linRegions) machRegions
    (fun a h => machEntry a (by
      simp only [stackEq, FrameAt.inData, frameSp, inRange, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at h
      omega))
    (fun a h => by
      simp only [FrameAt.inData, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨by rw [stackEq]; simp [inRange]; omega, ?_⟩
      rw [(access_of_regions machRegions _ _).2]
      exact writable_sub room.2 (by omega) (by omega))
  exact
    { live := fun loc live => by
        -- a live location at entry is a parameter, whose word the moves placed
        have check := ok.live
        simp only [LiveInfo.check] at check
        split at check
        · cases check
        rename_i noOther
        rw [linPc] at live
        have inParams : loc ∈ image.fn.params := by
          refine (contains_map_locIndex laws).mp (Classical.byContradiction fun notIn => noOther ?_)
          simp only [List.any_eq_true]
          exact ⟨t.kit.locIndex loc, List.contains_iff_mem.mp live, by simpa using notIn⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inParams
        rw [(setVals_getElem linVals nodup).2 i hi (len ▸ hi), values i hi]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len ▸ hi)]
      sp := runMoves.sp.trans hSp
      mem := memView
      callerKept := fun a _ outside => by
        rw [stackEq] at outside; simp [inRange] at outside
        exact machEntry a (by omega)
      savedKept := fun a inSaved => by
        simp only [FrameAt.savedArea, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq,
          ctxOf_frame] at inSaved
        exact writes.bytes a fun w hw => by have := wordsIn w hw; omega
      world := by rw [writes.world, hWorld, linWorld]
      running := by rw [writes.exitStatus, hExit, ready.ok.running]
      frameTop := by rw [ctxOf_frame, frameSp]; simp only [EntryRun.frameAt]; omega
      stackWritable := ⟨by rw [frameSp]; simp only [EntryRun.frameAt]; omega, by
        rw [(access_of_regions machRegions _ _).2]
        simpa [EntryRun.frameAt, show run.sp.toNat + t.retBytes - (run.sp.toNat + t.retBytes - need) =
          need by omega] using room.2⟩
      noWrap := noWrap
      defined := writes.defined hUndef
      regions := machRegions
      aligned := aligned
      keptDefined := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact writes.defRegs _ hFp
        · exact writes.defRegs _ (hDef _ (ready.ok.keptDefined r (List.mem_cons_of_mem _ hr)))
      unsavedKept := fun r callee notSaved => by
        -- a register the moves write is a parameter's, which the prologue saves, or scratch
        have alloc := laws.allocatable_ne (laws.calleeSaved_ok r callee)
        show t.regs mach r = t.regs run.entry r
        rw [← hRegs r alloc.1 alloc.2.1 alloc.2.2.1]
        refine writes.regs r fun hr => ?_
        rcases whichRegs r hr with h | h
        · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp h
          obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp hs
          cases loc with
          | stack _ => simp [SelCtx.spot, spotRegs] at hr
          | reg r' =>
          simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr; subst hr
          refine notSaved ?_
          simp only [ctxOf_frame, frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
            List.mem_append, List.mem_flatMap]
          exact ⟨laws.frameConv_calleeSaved ▸ callee, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩
        · exact alloc.2.2.1 h
      leaveView := leaveView
      entered :=
        { sp := by simp [EntryRun.frameAt, ready.ok.spAt]
          retAt := ready.ok.retAt
          writable := by
            rw [ctxOf_frame]
            exact writable_sub room.2 (by simp only [EntryRun.frameAt]; omega)
              (by simp only [EntryRun.frameAt]; omega)
          defined := ready.defined
          keptDefined := ready.ok.keptDefined
          savedCallee := savedRegs_callee laws image.fn
          ran := hRan } }

end SelTarget

end Millipede.Backend
