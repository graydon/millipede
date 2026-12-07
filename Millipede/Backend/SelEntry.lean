module

public import Millipede.Backend.SelStep
public import Millipede.Backend.LinStep

/-!
# The prologue

`selectEntry` proves that from an entry under the C convention, the prologue of a selected
function runs in `stepCode` to the first pattern, with the stack pointer within the call's stack
before each instruction, and leaves a state that agrees with Lin's entry state. The head of the
prologue runs as the target's `Patterns.enter_runs` says, and the parameter words move to their
Lin locations with `parallelMove_runs`, from the argument registers and the caller's stack words
above the frame. `entry_agrees` checks each part of `Agrees` against what the two runs leave.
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
  | [], _ :: _, h, _ => by simp [Lin.setVals] at h
  | _ :: _, [], h, _ => by simp [Lin.setVals] at h
  | dst :: dsts, value :: values, h, distinct => by
    simp only [Lin.setVals] at h
    obtain ⟨len, rest⟩ := setVals_getElem h (List.nodup_cons.mp distinct).2
    refine ⟨by simp [len], fun i hi hi' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [setVals_other h (List.nodup_cons.mp distinct).1]
      simp [Lin.setVal]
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
  split at hmem
  · cases hmem; exact ⟨hvals, rfl, rfl, rfl, rfl⟩
  · cases hmem

/-- The Lin setting of a run's entry: calls destroy the caller-saved registers, and the data
block is where the selected frame puts it. -/
def EntryRun.setting {t : SelTarget} (run : t.EntryRun) (image : t.SelImage) :
    Lin.Setting (Loc t.Reg) 64 :=
  { oracle := t.oracle image.env, syscalls := t.syscalls image.env, calls := image.calls,
    dataAddr := t.dataAddrAt (t.frameOf image.fn) run.sp, junk := run.junk,
    clobbered := t.kit.conv.callClobbers }

/-- The setting of the frame a run's entry places is the run's. -/
theorem frameSetting_frameAt {t : SelTarget} (run : t.EntryRun) (image : t.SelImage) (need : Nat)
    (headed : t.State) :
    t.frameSetting image.env image.calls image.fn (run.frameAt (t.frameOf image.fn) need headed)
      run.junk = run.setting image := rfl

/-- What a run's entry state gives: an entry under the convention at `addr` using `need` bytes
of stack, a memory Lin views as `linMem` with the call's stack and the caller's addresses
hidden, and no byte undefined. This is proof-only evidence. -/
structure EntryReady (t : SelTarget) (run : t.EntryRun) (need addr : Nat) (linMem : Memory) :
    Prop where
  /-- the entry is under the convention -/
  ok : t.EntryOk addr run.args run.retAddr need run.entry run.sp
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
      t.kit.parallelMove t.kit.temp (t.kit.paramMoves ctx.frame params) = .ok paramCode ∧
      pro = t.kit.enter ctx.frame ++ paramCode := by
  simp only [SelKit.prologue, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i distinct
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨by simpa using distinct, code, hcode, rfl⟩

/-- The spot a parameter word arrives in under the convention. -/
def srcSpot (t : SelTarget) (frame : Frame t.Reg) (i : Nat) : Spot t.Reg :=
  if h : i < t.kit.conv.args.length then .reg t.kit.conv.args[i]
  else .slot (frame.incomingOffset (i - t.kit.conv.args.length))

theorem paramMoves_eq {t : SelTarget} (frame : Frame t.Reg) (params : List (Spot t.Reg)) :
    t.kit.paramMoves frame params =
      (params.zip ((List.range params.length).map fun i => .loc (t.srcSpot frame i))).map
        fun (dst, src) => { dst, src } := by
  simp only [SelKit.paramMoves, SelKit.paramSources, srcSpot]
  congr 2; congr 1; funext i; split <;> rfl

theorem paramMoves_getElem {t : SelTarget} (frame : Frame t.Reg) (params : List (Spot t.Reg))
    (i : Nat) (h : i < (t.kit.paramMoves frame params).length) (hi : i < params.length) :
    (t.kit.paramMoves frame params)[i] = { dst := params[i], src := .loc (t.srcSpot frame i) } := by
  simp [paramMoves_eq]

theorem paramMoves_dsts {t : SelTarget} (frame : Frame t.Reg) (params : List (Spot t.Reg)) :
    (t.kit.paramMoves frame params).map (·.dst) = params := by
  apply List.ext_getElem (by simp [paramMoves_eq])
  intro i h h'
  simp only [List.getElem_map]
  rw [paramMoves_getElem frame params i (by simpa using h) h']

/-- A word addressed at least `size` bytes past `base`, where `[base, base + size)` does not
wrap, lies outside `[base, base + size)` even when its address wraps. -/
theorem wrap_apart {base : BitVec 64} {size o : Nat} (fits : base.toNat + size < 2 ^ 64)
    (far : size ≤ o) (small : o + 8 ≤ 2 ^ 64) :
    (base + BitVec.ofNat 64 o).toNat + 8 ≤ base.toNat ∨
      base.toNat + size ≤ (base + BitVec.ofNat 64 o).toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The offset of an incoming stack word is past the frame. -/
theorem incomingOffset_eq {R : Type} (frame : Frame R) (j : Nat) :
    frame.incomingOffset j = frame.stackBytes + 8 * j := rfl

/-- A frame word a parameter names is a spill slot, and one a parameter arrives in is past the
frame. -/
theorem param_slots {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr}
    (ok : t.SelectOk fn instrs) {o : Nat} :
    (Spot.slot o ∈ fn.params.map (t.kit.ctxOf fn).spot → ∃ n, n < (t.frameOf fn).spillSlots ∧
      o = (t.frameOf fn).spillOffset n) ∧
    (Spot.slot o ∈ (List.range fn.params.length).map (t.srcSpot (t.frameOf fn)) →
      (t.frameOf fn).stackBytes ≤ o ∧ o + 8 < 2 ^ 63) := by
  have fits := ok.paramsFit
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨loc, hloc, e⟩ := List.mem_map.mp h
    have locOk := ok.locs loc (List.mem_append_left _ hloc)
    cases loc with
    | reg _ => cases e
    | stack n =>
      simp only [SelCtx.spot, Spot.slot.injEq] at e
      simp only [SelKit.locOk, decide_eq_true_eq] at locOk
      exact ⟨n, locOk, e.symm⟩
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
    simp only [List.mem_range] at hi
    simp only [srcSpot] at e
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
      (t.kit.paramMoves (t.frameOf fn) (fn.params.map (t.kit.ctxOf fn).spot)) = .ok paramCode)
    (distinct : allDistinct (fn.params.map (t.kit.ctxOf fn).spot) = true)
    {base : BitVec 64} {headed : t.State} (body : t.InBody base (t.frameOf fn).stackBytes headed)
    {word : Nat → BitVec 64} (values : ∀ i, i < fn.params.length →
      t.spotValue headed (t.srcSpot (t.frameOf fn) i) = some (word i)) :
    ∃ mach, t.Straight paramCode headed mach ∧
      (∀ i (h : i < fn.params.length),
        t.spotValue mach ((t.kit.ctxOf fn).spot fn.params[i]) = some (word i)) ∧
      t.MovesWrite base (fn.params.map (t.kit.ctxOf fn).spot) headed mach := by
  let dsts := fn.params.map (t.kit.ctxOf fn).spot
  let known := (List.range fn.params.length).map (t.srcSpot (t.frameOf fn))
  let moves := t.kit.paramMoves (t.frameOf fn) dsts
  let place : t.MoveSpots := { base, size := (t.frameOf fn).stackBytes, spots := .reg t.kit.temp :: (dsts ++ known), known }
  have fw := frame_words (t.frameOf fn)
  have hdsts : moves.map (·.dst) = dsts := paramMoves_dsts (t.frameOf fn) dsts
  have dstIn : ∀ m ∈ moves, m.dst ∈ dsts := fun m hm => hdsts ▸ List.mem_map_of_mem hm
  have dstLoc : ∀ d ∈ dsts, ∃ loc ∈ fn.params, t.kit.locOk fn loc = true ∧ d = (t.kit.ctxOf fn).spot loc :=
    fun d hd => let ⟨loc, hloc, e⟩ := List.mem_map.mp hd
      ⟨loc, hloc, ok.locs loc (List.mem_append_left _ hloc), e.symm⟩
  have moveAt : ∀ m ∈ moves, ∃ i, i < fn.params.length ∧
      m.src = .loc (t.srcSpot (t.frameOf fn) i) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < fn.params.length := by simpa [moves, paramMoves_eq, dsts] using hi
    refine ⟨i, hi', ?_⟩
    rw [paramMoves_getElem (t.frameOf fn) dsts i hi (by simpa [dsts] using hi')]
  -- the store of words the moves start from
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue headed s).getD 0
  have storeAt : ∀ i, i < fn.params.length → store (t.srcSpot (t.frameOf fn) i) = word i := fun i hi => by
    simp [store, values i hi]
  have regOk : ∀ r, Spot.reg r ∈ dsts ++ known → r ∉ t.kit.conv.scratch := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨loc, -, locOk, e⟩ := dstLoc _ hr
      exact ((locOk_spot laws locOk).2.1 r (by cases loc <;> simp_all [SelCtx.spot])).1
    · obtain ⟨i, -, e⟩ := List.mem_map.mp hr
      simp only [srcSpot] at e
      split at e
      · cases e; exact (laws.allocatable_ok _ (laws.args_ok _ (List.getElem_mem _)).1).2
      · cases e
  obtain ⟨mach, run, done⟩ := parallelMove_runs (laws.moveLaws patterns) place moves
    { tempIn := List.mem_cons_self ..
      distinct := hdsts ▸ allDistinct_nodup distinct
      noTemp := fun m hm e => by
        have := regOk t.kit.temp (List.mem_append_left _ (e ▸ dstIn m hm))
        exact this laws.temp_scratch
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, hi, src⟩ := moveAt m hm
        rw [src] at hs; cases hs
        exact List.mem_map_of_mem (f := t.srcSpot (t.frameOf fn)) (List.mem_range.mpr hi) }
    (store := store)
    { apart :=
        { regs := fun r hr => by
            rcases List.mem_cons.mp hr with e | hr
            · cases e; exact .inr rfl
            · exact .inl (regOk r hr)
          apart := fun o o' ho ho' ne small => by
            show (base + BitVec.ofNat 64 o).toNat + 8 ≤ base.toNat + o' ∨
              base.toNat + o' + 8 ≤ (base + BitVec.ofNat 64 o).toNat
            replace small : o' + 8 ≤ (t.frameOf fn).stackBytes := small
            have spillOf : ∀ o, Spot.slot o ∈ place.spots → o + 8 ≤ (t.frameOf fn).stackBytes →
                ∃ n, n < (t.frameOf fn).spillSlots ∧ o = (t.frameOf fn).spillOffset n := fun o h small => by
              rcases List.mem_cons.mp h with e | h
              · cases e
              rcases List.mem_append.mp h with h | h
              · exact (param_slots ok).1 h
              · have := ((param_slots (o := o) ok).2 h).1; omega
            obtain ⟨n', hn', rfl⟩ := spillOf o' ho' small
            have := body.noWrap
            by_cases inFrame : o + 8 ≤ (t.frameOf fn).stackBytes
            · obtain ⟨n, hn, rfl⟩ := spillOf o ho inFrame
              rw [wordAt_addr base (by omega)]
              have := fw.2.1 n n' (fun e => ne (by rw [e])); omega
            · rcases List.mem_cons.mp ho with e | ho
              · cases e
              rcases List.mem_append.mp ho with ho | ho
              · obtain ⟨n, hn, rfl⟩ := (param_slots ok).1 ho
                have := (t.frameOf fn).spill_below_data n hn; omega
              · have far := (param_slots (o := o) ok).2 ho
                have := wrap_apart (o := o) (by simpa using body.noWrap) far.1 (by omega)
                omega }
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_left _ (dstIn m hm))
      dstOk := fun m hm => by
        obtain ⟨loc, -, locOk, e⟩ := dstLoc _ (dstIn m hm)
        rw [e]; exact (locOk_spot laws locOk).1
      holds := fun s hs => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
        rw [values i (List.mem_range.mp hi), storeAt i (List.mem_range.mp hi)]
      body := body }
    hparams
  refine ⟨mach, run, fun i hi => ?_, by have := done.writes; rwa [hdsts] at this⟩
  have hm : moves[i]'(by simpa [moves, paramMoves_eq, dsts] using hi) ∈ moves := List.getElem_mem _
  have := done.dsts _ hm
  rw [paramMoves_getElem (t.frameOf fn) dsts i _ (by simpa [dsts] using hi)] at this
  simpa [dsts, Src.eval, storeAt i hi] using this

/-! ## Agreement at entry -/

theorem readable_one {mem : Memory} {a : Nat} :
    mem.readable a 1 = true ↔ ∃ r ∈ mem.regions, r.contains a = true := by
  simp [Memory.readable]

theorem writable_one {mem : Memory} {a : Nat} :
    mem.writable a 1 = true ↔ ∃ r ∈ mem.regions, r.writable = true ∧ r.contains a = true := by
  simp [Memory.writable]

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
  · rw [linBytes]
    simp only [FrameAt.hidden] at notHidden
    split at notHidden
    · simp only [Bool.not_eq_false'] at notHidden
      rw [bytes a (.inr notHidden)]
      simp only [FrameAt.inData, inRange, Bool.and_eq_true, decide_eq_true_eq] at notHidden
      simp [withMachineBlock, notHidden]
    · rename_i outside
      simp only [Bool.not_eq_true] at outside
      have notData : frameAt.inData frame a = false :=
        Bool.eq_false_iff.mpr fun h => by simp [(dataIn a h).1] at outside
      have notIn : ¬ (frameAt.sp.toNat + frame.dataOffset ≤ a ∧
          a < frameAt.sp.toNat + frame.dataOffset + frame.dataBytes) := by
        simpa [FrameAt.inData, inRange] using notData
      rw [bytes a (.inl outside), view.agree a (by simp [notHidden, outside])]
      simp [withMachineBlock, notIn]
  · rw [readable_one, linRegions] at h
    obtain ⟨r, hr, contains⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · have data := inBlock a contains
      exact ⟨Memory.readable_of_writable (dataIn a data).2, by simp [FrameAt.hidden, (dataIn a data).1, data]⟩
    · obtain ⟨machReadable, notHidden⟩ := view.readable a (readable_one.mpr ⟨r, hr, contains⟩)
      simp only [Bool.or_eq_false_iff] at notHidden
      exact ⟨by rw [(access _ _).1]; exact machReadable, by simp [FrameAt.hidden, notHidden]⟩
  · rw [writable_one, linRegions] at h
    obtain ⟨r, hr, w, contains⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (dataIn a (inBlock a contains)).2
    · rw [(access _ _).2]; exact view.writable a (writable_one.mpr ⟨r, hr, w, contains⟩)
  · have regs : (leaveFrame linEntry (frameAt.sp.toNat + frame.dataOffset) frame.dataBytes).regions =
        linMem.regions := by
      simp only [leaveFrame, linRegions]; exact List.erase_cons_head _ _
    have := (view.readable a (by simpa [Memory.readable, regs] using h)).2
    simp only [Bool.or_eq_false_iff] at this
    exact this.2

/-- What the head of the prologue leaves, as `Patterns.enter_runs` says. This is proof-only
evidence. -/
structure HeadRan (t : SelTarget) (frame : Frame t.Reg) (top : Nat) (entry headed : t.State) :
    Prop where
  /-- the head runs within the frame -/
  ran : t.RunsIn (top - frame.stackBytes) top (t.kit.enter frame) entry headed
  /-- the stack pointer is the body's -/
  sp : t.regs headed t.sp = some (BitVec.ofNat 64 (top - frame.stackBytes))
  /-- the frame pointer holds a value -/
  fp : (t.regs headed t.fp).isSome
  /-- no register but the stack and frame pointers and scratch registers is written -/
  regs : ∀ r, r ≠ t.sp → r ≠ t.fp → r ∉ t.kit.conv.scratch → t.regs headed r = t.regs entry r
  /-- a register that holds a value still holds one -/
  defRegs : ∀ r, (t.regs entry r).isSome → (t.regs headed r).isSome
  /-- no byte outside the saved area is written -/
  bytes : ∀ a, inRange (top - frame.stackBytes + frame.bodyBytes) (frame.stackBytes - frame.bodyBytes)
    a = false → (t.mem headed).bytes a = (t.mem entry).bytes a
  /-- the regions are kept -/
  regions : (t.mem headed).regions = (t.mem entry).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef headed a = false
  /-- the events are kept -/
  world : t.world headed = t.world entry
  /-- the exit status is kept -/
  exitStatus : t.exitStatus headed = t.exitStatus entry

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
    (ready : t.EntryReady run need addr linMem) {headed : t.State}
    (head : t.HeadRan (t.frameOf fn) (run.sp.toNat + t.retBytes) run.entry headed)
    (needLe : (t.frameOf fn).stackBytes ≤ need) (len : run.args.length = fn.params.length) :
    ∀ i, i < fn.params.length →
      t.spotValue headed (t.srcSpot (t.frameOf fn) i) = some (run.args.getD i 0) := by
  intro i hi
  have fits := ok.paramsFit
  have noWrap := ready.ok.noWrap
  have room := ready.ok.stackRoom
  have := (t.frameOf fn).data_below_saved
  have := dataOffset_le (t.frameOf fn)
  unfold srcSpot
  split
  · -- an argument register, which is allocatable and so neither pointer nor scratch
    rename_i inRegs
    have alloc := laws.allocatable_ok _ (laws.args_ok _ (List.getElem_mem inRegs)).1
    rw [spotValue, head.regs _ (fun e => alloc.1 (by rw [e]; exact laws.sp_reserved))
      (fun e => alloc.1 (by rw [e]; exact laws.fp_reserved)) alloc.2,
      ready.ok.args.regArgs i inRegs (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < run.args.length by omega)]
  · -- a stack word past the frame, which the head does not write even when its address wraps
    rename_i notRegs
    have stack := ready.ok.args.stackArgs i (by omega) (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < run.args.length by omega),
      Option.getD_some]
    rw [← stack]
    simp only [spotValue, head.sp, Option.bind_some, wordAt, incomingOffset_eq]
    have addr : (BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf fn).stackBytes) +
        BitVec.ofNat 64 ((t.frameOf fn).stackBytes + 8 * (i - t.kit.conv.args.length))).toNat =
        (run.sp + BitVec.ofNat 64 t.retBytes +
          BitVec.ofNat 64 (8 * (i - t.kit.conv.args.length))).toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have apart := wrap_apart (base := BitVec.ofNat 64 (run.sp.toNat + t.retBytes - (t.frameOf fn).stackBytes))
      (size := (t.frameOf fn).stackBytes)
      (o := (t.frameOf fn).stackBytes + 8 * (i - t.kit.conv.args.length))
      (by simp only [BitVec.toNat_ofNat]; omega) (by omega) (by omega)
    rw [addr] at apart ⊢
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show run.sp.toNat + t.retBytes -
      (t.frameOf fn).stackBytes < 2 ^ 64 by omega)] at apart
    exact load8_congr head.regions (fun j lt => head.bytes _ (by simp [inRange]; omega))
      (fun j _ => by rw [head.defined, ready.defined])

/-! ## The prologue simulates Lin's entry -/

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. The
frame records the state the head of the prologue leaves, which the epilogue reads. -/
theorem selectEntry {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) (image : t.SelImage)
    (run : t.EntryRun) (need : Nat) {addr : Nat} {linMem : Memory} {lin : Lin.State (Loc t.Reg) 64}
    (sel : t.kit.select image.fn = .ok image.instrs)
    (needLe : (t.frameOf image.fn).stackBytes ≤ need) (ready : t.EntryReady run need addr linMem)
    (hlin : image.fn.entry (run.setting image) run.args
      (withMachineBlock linMem (t.mem run.entry) (t.dataAddrAt (t.frameOf image.fn) run.sp)
        (t.frameOf image.fn).dataBytes) (t.world run.entry) = some lin) :
    ∃ headed mach, t.CodeStepsIn image.instrs (run.sp.toNat + t.retBytes - need)
        (run.sp.toNat + t.retBytes) 0 run.entry (t.patternStart image.fn 0) mach ∧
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
  have head : t.HeadRan (t.frameOf image.fn) (run.sp.toNat + t.retBytes) run.entry headed :=
    ⟨hRan, hSp, hFp, hRegs, hDef, hBytes, hRegions, hUndef, hWorld, hExit⟩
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
    distinct body (head_args laws ok ready head needLe len.symm)
  refine ⟨headed, mach, ?_, ?_⟩
  · -- the run of the whole prologue in `stepCode`
    have whole := (hRan.widen (low' := run.sp.toNat + t.retBytes - need) (by omega) (Nat.le_refl _)).append
      (runMoves.runsIn ⟨_, hSp, by rw [spNat]; omega, by rw [spNat]; omega⟩)
    have start : t.patternStart image.fn 0 = (t.kit.enter (t.frameOf image.fn) ++ paramCode).length := by
      simp [patternStart, hpro, SelKit.selectCode, Except.toOption]; rfl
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
      obtain ⟨n, hn, rfl⟩ := (param_slots ok).1 hs
      have := (t.frameOf image.fn).spill_below_data n hn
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
  -- a register the moves write is a parameter's or scratch, and a callee-saved parameter's is saved
  have regsKept : ∀ r ∈ t.kit.conv.calleeSaved, r ∉ (t.frameOf image.fn).savedRegs →
      t.regs mach r = t.regs headed r := by
    intro r callee notSaved
    refine writes.regs r fun hr => ?_
    have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
    rcases whichRegs r hr with h | h
    · obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp h
      obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp hs
      cases loc with
      | stack _ => simp [SelCtx.spot, spotRegs] at hr
      | reg r' =>
        simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr; subst hr
        refine notSaved ?_
        simp only [frameOf, Frame.layout, savedRegsOf, List.mem_filter, List.contains_iff_mem,
          List.mem_append, List.mem_flatMap]
        exact ⟨laws.frameConv_calleeSaved ▸ callee, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩
    · exact alloc.2 h
  have callee_ne : ∀ r ∈ t.kit.conv.calleeSaved, r ≠ t.sp ∧ r ≠ t.fp ∧ r ∉ t.kit.conv.scratch :=
    fun r callee =>
      have alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
      ⟨fun e => alloc.1 (by rw [e]; exact laws.sp_reserved),
        fun e => alloc.1 (by rw [e]; exact laws.fp_reserved), alloc.2⟩
  obtain ⟨memView, leaveView⟩ := entry_view (frameAt := run.frameAt (t.frameOf image.fn) need headed)
    (frame := t.frameOf image.fn) (machMem := t.mem mach) (linEntry := lin.mem)
    (by
      have view := ready.view
      simp only [← stackEq] at view
      exact view)
    (by rw [frameSp]; exact linBytes) (by rw [frameSp]; exact linRegions) machRegions
    (fun a h => machEntry a (by
      simp only [stackEq, FrameAt.inData, frameSp, inRange, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at h
      omega))
    (fun a h => by
      simp only [FrameAt.inData, frameSp, inRange, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨by rw [stackEq]; simp [inRange]; omega, ?_⟩
      rw [(access_of_regions machRegions _ _).2]
      have := writable_iff.mp room.2 (a - (run.sp.toNat + t.retBytes - need)) (by omega)
      rwa [show run.sp.toNat + t.retBytes - need + (a - (run.sp.toNat + t.retBytes - need)) = a by
        omega] at this)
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
        have := callee_ne r callee
        rw [regsKept r callee notSaved, hRegs r this.1 this.2.1 this.2.2]; rfl
      leaveView := fun a h => leaveView a h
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
