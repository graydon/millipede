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
  obtain ⟨mach, run, done⟩ := parallelMove_runs laws patterns place moves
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

end SelTarget

end Millipede.Backend
