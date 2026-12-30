module

public import Millipede.Backend.SelPattern

/-!
# Parallel moves and unified `SpotTransfer` on the machine

`SpotTransfer.run` proves a single Hoare triple for zipped parallel moves between registers and
frame words: when the destination spots are distinct and writable (`DstSpotOk`), the source spots
are scratch-free and word-aligned (`SrcSpotOk`), and every paired source holds its logical word,
`MoveKit.parallelMove` runs straight, leaves every paired destination holding its source word, and
writes only the destination spots and scratch registers (`MovesWrite`).

`SpotTransfer.run` layers `parallelMoveGo_correct` and `movesCode_runs` over
`Patterns.moveTo_runs`. `SelEntry`, `SelReturn`, `SelCall`, and `SelFixed` all instantiate
`SpotTransfer.run` directly.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## Move laws, write footprints, and frame layout lemmas -/

/-- What a run of moves writes: the destinations' words, and registers that are destinations or
scratch registers. -/
@[expose]
public def MovesWrite (t : SelTarget) (base : BitVec t.wordBits) (dsts : List (Spot t.Reg))
    (state final : t.State) : Prop :=
  ∃ regs,
    t.Writes regs (dsts.flatMap (t.spotWords base)) state final ∧
      ∀ r ∈ regs, r ∈ dsts.flatMap t.spotRegs ∨ r ∈ t.kit.conv.scratch

/-- What the moves need of a target's laws and patterns. This is proof-only evidence. -/
public structure MoveLaws (t : SelTarget) : Prop where
  /-- a move runs -/
  moveTo_runs : t.MoveToRuns
  /-- the temporary is a scratch register -/
  temp_scratch : t.kit.temp ∈ t.kit.conv.scratch
  /-- the memory-move scratch register is a scratch register -/
  moveScratch_scratch : t.kit.moveScratch ∈ t.kit.conv.scratch
  /-- the temporary differs from the memory-move scratch register -/
  temp_ne_moveScratch : t.kit.temp ≠ t.kit.moveScratch
  /-- the word width is 32 or 64 bits -/
  wordBits_eq : t.wordBits = 32 ∨ t.wordBits = 64

/-- A target's laws and patterns give what the moves need. -/
public theorem Laws.moveLaws {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) : t.MoveLaws :=
  ⟨patterns.moveTo_runs, laws.temp_scratch, laws.moveScratch_scratch, laws.temp_ne_moveScratch,
    laws.wordBits_eq⟩

/-- A write transition from `state` to `next` that preserves the stack pointer. This is a mix:
`regs` and `words` are data, and `writes` and `sp` are proof-only evidence. -/
public structure WritesKeepSp (t : SelTarget) (state next : t.State) where
  /-- registers permitted to be written -/
  regs : List t.Reg
  /-- word addresses permitted to be written -/
  words : List Nat
  /-- proof that only `regs` and `words` are written -/
  writes : t.Writes regs words state next
  /-- the stack pointer is unchanged -/
  sp : t.regs next t.sp = t.regs state t.sp

/-- A state in the body of a frame stays so across code that keeps the stack pointer. -/
public theorem InBody.of_writes {t : SelTarget} {base : BitVec t.wordBits} {size : Nat}
    {state next : t.State} (body : t.InBody base size state) (kept : t.WritesKeepSp state next) :
    t.InBody base size next :=
  ⟨kept.sp.trans body.sp, body.aligned, by
    rw [(access_of_regions kept.writes.regions _ _).2]
    exact body.writable, body.noWrap, kept.writes.defined body.defined⟩

/-- Two runs of moves one after the other write what each writes. -/
public theorem MovesWrite.trans {t : SelTarget} {base : BitVec t.wordBits}
    {first second : List (Spot t.Reg)} {state middle final : t.State}
    (one : t.MovesWrite base first state middle) (two : t.MovesWrite base second middle final) :
    t.MovesWrite base (first ++ second) state final := by
  obtain ⟨regs, writes, which⟩ := one
  obtain ⟨regs', writes', which'⟩ := two
  refine ⟨regs ++ regs', (writes.trans writes').mono (fun _ h => h) (by simp), fun r hr => ?_⟩
  simp only [List.flatMap_append, List.mem_append] at hr ⊢
  exact hr.elim (fun h => (which r h).imp_left .inl) (fun h => (which' r h).imp_left .inr)

/-- A `MovesWrite` footprint widens to `dsts'` when every original destination lies in `dsts'` or
equals the scratch temporary `t.kit.temp`. -/
private theorem MovesWrite.of_seq {t : SelTarget} {base : BitVec t.wordBits}
    {dsts dsts' : List (Spot t.Reg)} {state final : t.State}
    (hTemp : t.kit.temp ∈ t.kit.conv.scratch) (mw : t.MovesWrite base dsts state final) :
    (∀ d ∈ dsts, d ∈ dsts' ∨ d = .reg t.kit.temp) → t.MovesWrite base dsts' state final := by
  intro sub
  obtain ⟨regs, writes, which⟩ := mw
  refine
    ⟨regs,
      writes.mono (fun _ h => h) fun w hw => by
        obtain ⟨d, hd, hdw⟩ := List.mem_flatMap.mp hw
        rcases sub d hd with hd' | rfl
        · exact List.mem_flatMap.mpr ⟨d, hd', hdw⟩
        · simp [spotWords] at hdw,
      fun r hr =>
      (which r hr).elim
        (fun h => by
          obtain ⟨d, hd, hdr⟩ := List.mem_flatMap.mp h
          rcases sub d hd with hd' | rfl
          · exact .inl (List.mem_flatMap.mpr ⟨d, hd', hdr⟩)
          · simp only [spotRegs, List.mem_singleton] at hdr
            exact .inr (by simpa [hdr] using hTemp))
        .inr⟩

/-- A `MovesWrite` targeting only register spots writes no memory and only those registers or
scratch registers. -/
public theorem MovesWrite.of_regs {t : SelTarget} {base : BitVec t.wordBits} {dstRegs : List t.Reg}
    {state final : t.State} (mw : t.MovesWrite base (dstRegs.map Spot.reg) state final) :
    ∃ regs, t.Writes regs [] state final ∧ ∀ r ∈ regs, r ∈ dstRegs ∨ r ∈ t.kit.conv.scratch := by
  obtain ⟨regs, writes, which⟩ := mw
  refine ⟨regs, writes.mono (fun _ h => h) fun w hw => ?_, fun r hr => (which r hr).imp_left ?_⟩
  · obtain ⟨_, hs, hsw⟩ := List.mem_flatMap.mp hw
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    simp [spotWords] at hsw
  · intro h
    obtain ⟨_, hs, hsr⟩ := List.mem_flatMap.mp h
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hs
    simp only [spotRegs, List.mem_singleton] at hsr
    rw [hsr]
    exact hr'

/-- A register in the spots of a location's spot is that location itself. -/
public theorem mem_spotRegs_spot {t : SelTarget} {ctx : SelCtx t.Reg} {dst : Lin.Loc t.Reg}
    {r : t.Reg} (hr : r ∈ t.spotRegs (ctx.spot dst)) : Lin.Loc.reg r = dst := by
  cases dst with
  | reg _ =>
    simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr
    exact congrArg _ hr
  | stack _ => simp [SelCtx.spot, spotRegs] at hr

/-- A caller-saved or scratch register is not callee-saved. -/
public theorem not_callee {t : SelTarget} (laws : t.Laws) {r : t.Reg}
    (h : r ∈ t.kit.conv.callerSaved ∨ r ∈ t.kit.conv.scratch) : r ∉ t.kit.conv.calleeSaved :=
  fun callee =>
  let alloc := laws.allocatable_ok r (laws.calleeSaved_ok r callee)
  h.elim (fun h => (laws.saved_ok r alloc.1 alloc.2).2 ⟨h, callee⟩) (alloc.2 ·)

/-- A `MovesWrite` targeting `dsts` writes only `dsts`' frame words and registers that are either
not callee-saved or appear as register spots in `dsts`. -/
public theorem MovesWrite.calleeIn {t : SelTarget} (laws : t.Laws) {base : BitVec t.wordBits}
    {dsts : List (Spot t.Reg)} {state final : t.State} (mw : t.MovesWrite base dsts state final) :
    ∃ regs,
      t.Writes regs (dsts.flatMap (t.spotWords base)) state final ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Spot.reg r ∈ dsts := by
  obtain ⟨regs, writes, which⟩ := mw
  refine ⟨regs, writes, fun r hr callee => ?_⟩
  rcases which r hr with h | h
  · obtain ⟨s, hs, hsr⟩ := List.mem_flatMap.mp h
    cases s with
    | reg r' =>
      simp only [spotRegs, List.mem_singleton] at hsr
      rw [hsr]
      exact hs
    | slot _ => simp [spotRegs] at hsr
  · exact absurd callee (not_callee laws (.inr h))

/-- The save slots lie below the spill slots, the spill slots apart and below the data block. -/
public theorem frame_words {R : Type} (frame : Frame R) :
    (∀ i n, frame.saveOffset i + frame.wordBytes ≤ frame.spillOffset n ∨ i ≥ frame.saveSlots) ∧
      (∀ n n',
        n ≠ n' →
          frame.spillOffset n + frame.wordBytes ≤ frame.spillOffset n' ∨
            frame.spillOffset n' + frame.wordBytes ≤ frame.spillOffset n) ∧
      (∀ i, i < frame.saveSlots → frame.saveOffset i + frame.wordBytes ≤ frame.dataOffset) ∧
      frame.dataOffset ≤ frame.stackBytes := by
  have := dataOffset_le frame
  have hstep : ∀ {a b}, a < b → frame.wordBytes * a + frame.wordBytes ≤ frame.wordBytes * b :=
    fun h => by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left frame.wordBytes h
  refine ⟨fun i n => ?_, fun n n' ne => ?_, fun i lt => ?_, by omega⟩
  · by_cases h : i < frame.saveSlots
    · have := hstep h
      simp only [Frame.saveOffset, Frame.spillOffset]
      exact .inl (by omega)
    · exact .inr (by omega)
  · rcases Nat.lt_or_gt_of_ne ne with h | h <;> have := hstep h <;> simp only [Frame.spillOffset]
    · exact .inl (by omega)
    · exact .inr (by omega)
  · have := hstep lt
    simp only [Frame.saveOffset, Frame.dataOffset, roundUp16]
    omega

/-- The frame of a function's selection context is its layout. -/
public theorem ctxOf_frame {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).frame = t.frameOf fn :=
  rfl

/-- A word the spot of a location of `dsts` names is the spill slot of one of them. -/
public theorem mem_spotWords {t : SelTarget} {fn : Lin.Fn (Loc t.Reg)} {base : BitVec t.wordBits}
    {dsts : List (Loc t.Reg)} {w : Nat}
    (hw : w ∈ (dsts.map (t.kit.ctxOf fn).spot).flatMap (t.spotWords base)) :
    ∃ n, Loc.stack n ∈ dsts ∧ w = base.toNat + (t.frameOf fn).spillOffset n := by
  obtain ⟨s, hs, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  cases l <;> simp [SelCtx.spot, spotWords] at hw
  exact ⟨_, hl, hw⟩

/-- A location selection accepts: an allocatable register, which is neither scratch nor
reserved, or a spill slot inside the frame below the data block. -/
public theorem locOk_spot {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {loc : Loc t.Reg} (ok : t.kit.locOk fn loc = true) :
    t.DstOk (t.frameOf fn).stackBytes ((t.kit.ctxOf fn).spot loc) ∧
      (∀ r, loc = .reg r → r ∉ t.kit.conv.scratch ∧ r ∉ t.kit.conv.reserved) ∧
      (∀ n,
        loc = .stack n →
          n < (t.frameOf fn).spillSlots ∧
            (t.frameOf fn).spillOffset n + t.wordBytes ≤ (t.frameOf fn).dataOffset) := by
  have := (frame_words (t.frameOf fn)).2.2.2
  have hwb : (t.frameOf fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  cases loc with
  | reg r =>
    simp only [SelKit.locOk, List.contains_iff_mem] at ok
    have h := laws.allocatable_ok r ok
    exact
      ⟨.inl ok, fun _ hr => by
        cases hr
        exact ⟨h.2, h.1⟩, fun _ hr => by cases hr⟩
  | stack n =>
    simp only [SelKit.locOk, decide_eq_true_eq] at ok
    have hbelow : (t.frameOf fn).spillOffset n + t.wordBytes ≤ (t.frameOf fn).dataOffset := by
      rw [← hwb]
      exact (t.frameOf fn).spill_below_data n ok
    exact
      ⟨show (t.frameOf fn).spillOffset n + t.wordBytes ≤ _ by omega, by simp, fun n' e => by
        cases e
        exact ⟨ok, hbelow⟩⟩

/-! ## Operational parallel-move execution -/

/-- Where a set of moves happens: the frame and the spots the moves may name. This is data. -/
private structure MoveSpots (t : SelTarget) where
  /-- the stack pointer, from which the words of the frame are addressed -/
  base : BitVec t.wordBits
  /-- the bytes of the frame from the stack pointer -/
  size : Nat
  /-- the spots the moves may name -/
  spots : List (Spot t.Reg)
  /-- the spots whose words are known before the moves -/
  known : List (Spot t.Reg)

/-- Distinct frame-word slots named in `place` do not overlap in memory. -/
private def SlotsApart (t : SelTarget) (place : MoveSpots t) : Prop :=
  ∀ o o',
    Spot.slot o ∈ place.spots →
      Spot.slot o' ∈ place.spots →
      o ≠ o' →
      o' + t.wordBytes ≤ place.size →
      (place.base + BitVec.ofNat t.wordBits o).toNat + t.wordBytes ≤ place.base.toNat + o' ∨
        place.base.toNat + o' + t.wordBytes ≤ (place.base + BitVec.ofNat t.wordBits o).toNat

/-- The state moves between spots of `place` start from. This is proof-only evidence. -/
private structure MovesStart (t : SelTarget) (place : MoveSpots t)
    (moves : List (Move (Spot t.Reg))) (state : t.State) (store : Spot t.Reg → BitVec t.wordBits) :
    Prop where
  /-- no register spot is a scratch register except the temporary -/
  regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp
  /-- a frame word does not overlap a different word of the frame -/
  apart : SlotsApart t place
  /-- the known spots are among them -/
  knownIn : ∀ s ∈ place.known, s ∈ place.spots
  /-- so are the destinations -/
  dstsIn : ∀ m ∈ moves, m.dst ∈ place.spots
  /-- every destination may be written -/
  dstOk : ∀ m ∈ moves, t.DstOk place.size m.dst
  /-- every known spot holds its word -/
  holds : ∀ s ∈ place.known, t.spotValue state s = some (store s)
  /-- the state is in the body of a frame -/
  body : t.InBody place.base place.size state

/-- Frame words at distinct multiples of `t.wordBytes` inside the frame or above it below
`2 ^ (t.wordBits - 1)` do not overlap. -/
private theorem slots_apart {t : SelTarget} {place : MoveSpots t}
    (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    (noWrap : place.base.toNat + place.size < 2 ^ t.wordBits)
    (slots :
      ∀ o,
        Spot.slot o ∈ place.spots →
          o % t.wordBytes = 0 ∧
            (o + t.wordBytes ≤ place.size ∨ place.size ≤ o ∧ o < 2 ^ (t.wordBits - 1))) :
    SlotsApart t place := by
  intro o o' ho ho' ne fit
  have h1 := slots o ho
  have h2 := slots o' ho'
  have baseLt := place.base.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rcases hbits with hbits | hbits <;>
    · simp only [hbits, wordBytes, Nat.reduceDiv, Nat.reduceSub,
        Nat.reducePow] at baseLt noWrap h1 h2 fit ⊢
      by_cases hwrap : place.base.toNat + o % 2 ^ t.wordBits < 2 ^ t.wordBits <;>
        simp only [hbits, Nat.reducePow] at hwrap
      · rw [Nat.mod_eq_of_lt hwrap]
        rcases h1.2 with _ | _ <;> omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega

/-- Context for executing a single move inside `place`. This is data. -/
private structure MoveStepCtx (t : SelTarget) where
  /-- frame and spot set for the enclosing sequence -/
  place : MoveSpots t
  /-- enclosing list of moves -/
  moves : List (Move (Spot t.Reg))
  /-- machine state before the move -/
  state : t.State
  /-- logical word store before the move -/
  store : Spot t.Reg → BitVec t.wordBits
  /-- single move to execute -/
  move : Move (Spot t.Reg)

/-- Preconditions for executing a single move in `c`. This is proof-only evidence. -/
private structure MoveStepReq {t : SelTarget} (c : MoveStepCtx t) : Prop where
  /-- the enclosing state satisfies `MovesStart` -/
  start : MovesStart t c.place c.moves c.state c.store
  /-- the move belongs to the enclosing list -/
  mem : c.move ∈ c.moves
  /-- if the move reads a spot, that spot is known -/
  srcKnown : ∀ s, c.move.src = .loc s → s ∈ c.place.known

/-- Outcome of executing one move in `c`. This is proof-only evidence. -/
private structure MoveStepOut {t : SelTarget} (c : MoveStepCtx t) (next : t.State) : Prop where
  /-- the move code runs straight from `c.state` to `next` -/
  straight : t.Straight (t.kit.moveTo c.move.dst c.move.src) c.state next
  /-- the destination holds the evaluated source word -/
  dstVal : t.spotValue next c.move.dst = some (c.move.src.eval c.store)
  /-- every other spot in `c.place` keeps its previous value -/
  kept : ∀ s ∈ c.place.spots, s ≠ c.move.dst → t.spotValue next s = t.spotValue c.state s
  /-- only the destination and scratch registers were written -/
  writes : t.MovesWrite c.place.base [c.move.dst] c.state next

/-- One move runs as `Move.exec` says, and every other spot of the set keeps its word. -/
private theorem moveTo_kept {t : SelTarget} (moveLaws : t.MoveLaws) {c : MoveStepCtx t}
    (req : MoveStepReq c) : ∃ next, MoveStepOut c next := by
  have start := req.start
  have srcValue : t.srcValue c.state c.move.src = some (c.move.src.eval c.store) := by
    cases h : c.move.src with
    | loc s => exact start.holds s (req.srcKnown s h)
    | imm _ => rfl
  obtain ⟨next, hnext⟩ :=
    moveLaws.moveTo_runs c.place.base c.place.size c.state c.move.dst c.move.src _ start.body
      (start.dstOk c.move req.mem)
      (fun r e hs => .inl ((start.regs r (start.knownIn _ (req.srcKnown _ e))).resolve_left (· hs)))
      srcValue
  obtain ⟨regs, writes, which⟩ := hnext.2.2
  refine ⟨next, hnext.1, hnext.2.1, fun s hs ne => ?_, regs, by simpa using writes, fun r hr => ?_⟩
  · cases s with
    | reg r =>
      refine writes.regs r fun hr => ?_
      rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, notTemp, -⟩
      · cases hd : c.move.dst <;>
          simp only [hd, spotRegs, List.mem_singleton, List.not_mem_nil] at h
        subst h
        exact ne hd.symm
      · exact
          (start.regs _ hs).elim (· moveLaws.moveScratch_scratch)
            (fun e => moveLaws.temp_ne_moveScratch e.symm)
      · exact (start.regs _ hs).elim (· scratch) notTemp
    | slot
      o =>
      refine
        writes.slot_apart
          ⟨_, hnext.1.sp.trans start.body.sp, start.body.sp, start.body.defined, fun w hw => ?_⟩
      cases hd : c.move.dst with
      | reg _ => simp [hd, spotWords] at hw
      | slot o' =>
        simp only [hd, spotWords, List.mem_singleton] at hw
        subst hw
        have dstIn' : Spot.slot o' ∈ c.place.spots := by
          rw [← hd]
          exact start.dstsIn c.move req.mem
        exact
          start.apart o o' hs dstIn' (fun e => ne (by rw [hd, e]))
            (by simpa [hd, DstOk] using start.dstOk c.move req.mem)
  · rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, -⟩
    · exact .inl (by simpa using h)
    · exact .inr moveLaws.moveScratch_scratch
    · exact .inr scratch

/-- Outcome of executing a sequential list of moves inside `place`. This is proof-only evidence. -/
private structure MovesCodeOut (t : SelTarget) (place : MoveSpots t)
    (seq : List (Move (Spot t.Reg))) (store : Spot t.Reg → BitVec t.wordBits)
    (state final : t.State) : Prop where
  /-- the move sequence runs straight from `state` to `final` -/
  straight : t.Straight (t.kit.movesCode seq) state final
  /-- every known or written spot holds the word given by `execMoves` -/
  holds : ∀ s ∈ place.known ++ seq.map (·.dst), t.spotValue final s = some (execMoves store seq s)
  /-- only the destinations and scratch registers were written -/
  writes : t.MovesWrite place.base (seq.map (·.dst)) state final

/-- A sequence of moves runs as `execMoves` says, each reading a spot that holds its word or
that an earlier move wrote, and writes nothing but the destinations and scratch registers. -/
private theorem movesCode_runs {t : SelTarget} (moveLaws : t.MoveLaws) :
    ∀ (place : MoveSpots t) (seq : List (Move (Spot t.Reg))) (state : t.State)
      (store : Spot t.Reg → BitVec t.wordBits),
      MovesStart t place seq state store →
        SpotsKnown place.known seq → ∃ final, MovesCodeOut t place seq store state final
  | place, [], state, store, start, _ =>
    ⟨state, .nil _, by simpa [execMoves] using start.holds, [], by simpa using Writes.refl state, by
      simp⟩
  | place, move :: rest, state, store, start, known => by
    obtain ⟨srcKnown, restKnown⟩ := known
    obtain ⟨first, firstOut⟩ :=
      moveTo_kept moveLaws (c := ⟨place, move :: rest, state, store, move⟩)
        ⟨start, List.mem_cons_self .., srcKnown⟩
    have dstIn := start.dstsIn move (List.mem_cons_self ..)
    obtain ⟨regs, writes, -⟩ := firstOut.writes
    have nextStart :
      MovesStart t { place with known := move.dst :: place.known } rest first (move.exec store) :=
      { regs := start.regs
        apart := start.apart
        knownIn := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact dstIn
          · exact start.knownIn s hs'
        dstsIn := fun m hm => start.dstsIn m (List.mem_cons_of_mem _ hm)
        dstOk := fun m hm => start.dstOk m (List.mem_cons_of_mem _ hm)
        holds := fun s hs => by
          by_cases same : s = move.dst
          · subst same
            simpa [Move.exec] using firstOut.dstVal
          · have hs' : s ∈ place.known := by simpa [same] using hs
            rw [firstOut.kept s (start.knownIn s hs') same, start.holds s hs']
            simp [Move.exec, same]
        body := start.body.of_writes ⟨_, _, writes, firstOut.straight.sp⟩ }
    obtain ⟨final, restOut⟩ :=
      movesCode_runs moveLaws { place with known := move.dst :: place.known } rest first
        (move.exec store) nextStart restKnown
    refine
      ⟨final, by
        simpa [MoveKit.movesCode, List.flatMap_cons] using
          firstOut.straight.append restOut.straight,
        fun s hs => restOut.holds s ?_, by simpa using firstOut.writes.trans restOut.writes⟩
    simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢
    rcases hs with hs | rfl | hs
    · exact .inl (.inr hs)
    · exact .inl (.inl rfl)
    · exact .inr hs

/-- The code `parallelMove` gives is that of the moves `parallelMoveGo` orders from the moves
not of a spot to itself. -/
public theorem parallelMove_seq {t : SelTarget} {moves : List (Move (Spot t.Reg))}
    {code : List t.Instr} (ran : t.kit.parallelMove t.kit.temp moves = .ok code) :
    ∃ seq,
      parallelMoveGo (.reg t.kit.temp)
            (2 * (moves.filter fun move => !move.src.reads move.dst).length + 1)
            (moves.filter fun move => !move.src.reads move.dst) =
          .ok seq ∧
        code = t.kit.movesCode seq := by
  unfold MoveKit.parallelMove at ran
  dsimp only at ran
  iterate 3 
    split at ran
    · cases ran
  simp only [Functor.map, Except.map] at ran
  cases h : parallelMoveGo (.reg t.kit.temp : Spot t.Reg) _ _ <;> rw [h] at ran
  · cases ran
  · cases ran
    exact ⟨_, rfl, rfl⟩

/-! ## Unified `SpotTransfer` Hoare triple -/

/-- Zipped parallel moves pairing each destination spot with the source at the same index. -/
@[expose]
public def zipMoves {R : Type} (dsts : List (Spot R)) (srcs : List (Src (Spot R))) :
    List (Move (Spot R)) :=
  (dsts.zip srcs).map fun (dst, src) => { dst, src }

/-- `regMoves` is `zipMoves` targeting register spots. -/
public theorem regMoves_eq_zipMoves {R : Type} (regs : List R) (srcs : List (Src (Spot R))) :
    regMoves regs srcs = zipMoves (regs.map Spot.reg) srcs := by
  induction regs generalizing srcs with
  | nil => rfl
  | cons r rs ih =>
    cases srcs with
    | nil => rfl
    | cons s ss =>
      simp only [regMoves, zipMoves, List.map_cons, List.zip_cons_cons] at ih ⊢
      rw [ih ss]

/-- Whether a destination spot may be written by a parallel move inside a frame of `size` bytes
without touching scratch registers. -/
@[expose]
public def DstSpotOk (t : SelTarget) (size : Nat) : Spot t.Reg → Prop
  | .reg r => r ∈ t.kit.conv.allocatable ∧ r ∉ t.kit.conv.scratch
  | .slot o => o % t.wordBytes = 0 ∧ o + t.wordBytes ≤ size

/-- Whether a source spot is scratch-free and word-aligned, either inside the frame of `size`
bytes or in the incoming argument area above it. -/
@[expose]
public def SrcSpotOk (t : SelTarget) (size : Nat) : Spot t.Reg → Prop
  | .reg r => r ∉ t.kit.conv.scratch
  | .slot o => o % t.wordBytes = 0 ∧ (o + t.wordBytes ≤ size ∨ size ≤ o ∧ o < 2 ^ (t.wordBits - 1))

/-- A destination spot satisfying `DstSpotOk` satisfies `DstOk`. -/
private theorem DstSpotOk.dstOk {t : SelTarget} {size : Nat} {d : Spot t.Reg}
    (h : t.DstSpotOk size d) : t.DstOk size d := by
  cases d with
  | reg _ => exact .inl h.1
  | slot _ => exact h.2

/-- Distinct registers map to distinct register spots. -/
public theorem nodup_regSpots {R : Type} {regs : List R} (h : regs.Nodup) :
    (regs.map Spot.reg).Nodup :=
  List.Pairwise.map Spot.reg (fun _ _ ne e => ne (Spot.reg.inj e)) h

/-- Every spot in `regs.map Spot.reg` satisfies `DstSpotOk` when each register is allocatable. -/
public theorem DstSpotOk.of_allocs {t : SelTarget} {size : Nat} {regs : List t.Reg}
    (noScratch : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch)
    (alloc : ∀ r ∈ regs, r ∈ t.kit.conv.allocatable) :
    ∀ d ∈ regs.map Spot.reg, t.DstSpotOk size d := fun _ hd => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
  exact ⟨alloc r hr, noScratch r (alloc r hr)⟩

/-- Every location accepted by selection maps to a spot satisfying `DstSpotOk`. -/
public theorem DstSpotOk.of_locs {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {locs : List (Loc t.Reg)} (ok : ∀ l ∈ locs, t.kit.locOk fn l = true) :
    ∀ d ∈ locs.map (t.kit.ctxOf fn).spot, t.DstSpotOk (t.frameOf fn).stackBytes d := fun _ hd => by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp hd
  have dl := (frame_words (t.frameOf fn)).2.2.2
  cases loc with
  | reg r =>
    have hok := ok _ hloc
    simp only [SelKit.locOk, List.contains_iff_mem] at hok
    exact ⟨hok, (laws.allocatable_ok r hok).2⟩
  | stack n =>
    have hbelow := ((locOk_spot laws (ok _ hloc)).2.2 n rfl).2
    have hmod := spillOffset_mod t (t.frameOf fn) laws.frameConv_wordBytes n
    exact
      ⟨by simpa [ctxOf_frame] using hmod, by
        simp only [ctxOf_frame]
        omega⟩

/-- Every lowered source spot from accepted Lin operands satisfies `SrcSpotOk`. -/
public theorem SrcSpotOk.of_operands {t : SelTarget} {ctx : SelCtx t.Reg}
    (hwb : ctx.frame.wordBytes = t.wordBytes)
    (noScratch : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch)
    {args : List (Lin.Operand (Loc t.Reg))} (ok : ∀ a ∈ args, t.OperandOk ctx.frame a) :
    ∀ i (hs : i < (args.map ctx.src).length),
      ∀ s, (args.map ctx.src)[i] = .loc s → t.SrcSpotOk ctx.frame.stackBytes s := by
  intro i hs s he
  simp only [List.length_map, List.getElem_map] at hs he
  have hok := ok _ (List.getElem_mem hs)
  have dl := dataOffset_le ctx.frame
  cases ha : args[i] with
  | imm _ => simp [ha, SelCtx.src] at he
  | loc l =>
    rw [ha] at hok he
    cases l with
    | reg r =>
      cases he
      exact noScratch r hok
    | stack n =>
      cases he
      have hbelow : ctx.frame.spillOffset n + t.wordBytes ≤ ctx.frame.dataOffset := by
        rw [← hwb]
        exact ctx.frame.spill_below_data n hok
      exact ⟨spillOffset_mod t ctx.frame hwb n, .inl (by omega)⟩

/-- Specification of a zipped parallel transfer from `srcs` to `dsts` inside a frame. This is
data. -/
public structure SpotTransfer (t : SelTarget) where
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- frame byte size -/
  size : Nat
  /-- machine state before the transfer -/
  state : t.State
  /-- destination spots -/
  dsts : List (Spot t.Reg)
  /-- source operands paired with `dsts` -/
  srcs : List (Src (Spot t.Reg))
  /-- logical word value at each paired index -/
  val : Nat → BitVec t.wordBits
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

namespace SpotTransfer

/-- Preconditions for running a `SpotTransfer` inside a frame. This is proof-only evidence. -/
public structure Req {t : SelTarget} (tr : t.SpotTransfer) : Prop where
  /-- machine state is in the body of the frame -/
  body : t.InBody tr.base tr.size tr.state
  /-- destination spots are distinct -/
  nodup : tr.dsts.Nodup
  /-- every destination spot is writable and non-scratch -/
  dstOk : ∀ d ∈ tr.dsts, t.DstSpotOk tr.size d
  /-- every paired source spot is scratch-free and word-aligned -/
  srcOk :
    ∀ i (_ : i < tr.dsts.length) (hs : i < tr.srcs.length),
      ∀ s, tr.srcs[i] = .loc s → t.SrcSpotOk tr.size s
  /-- every paired source operand holds `tr.val i` in `tr.state` -/
  held :
    ∀ i (_ : i < tr.dsts.length) (hs : i < tr.srcs.length),
      t.srcValue tr.state tr.srcs[i] = some (tr.val i)
  /-- `parallelMove` emits `tr.code` for `zipMoves tr.dsts tr.srcs` -/
  hcode : t.kit.parallelMove t.kit.temp (zipMoves tr.dsts tr.srcs) = .ok tr.code

/-- Outcome of running a `SpotTransfer` to `final`. This is proof-only evidence. -/
public structure Out {t : SelTarget} (tr : t.SpotTransfer) (final : t.State) : Prop where
  /-- the emitted code runs straight from `tr.state` to `final` -/
  straight : t.Straight tr.code tr.state final
  /-- every paired destination spot holds its source's logical word -/
  held :
    ∀ i (hd : i < tr.dsts.length) (_ : i < tr.srcs.length),
      t.spotValue final tr.dsts[i] = some (tr.val i)
  /-- only the destination spots and scratch registers were written -/
  writes : t.MovesWrite tr.base tr.dsts tr.state final

/-- Destinations of `zipMoves dsts srcs` are `dsts.take srcs.length`. -/
private theorem zipMoves_map_dst {R : Type} (dsts : List (Spot R)) (srcs : List (Src (Spot R))) :
    (zipMoves dsts srcs).map (·.dst) = dsts.take srcs.length := by
  induction dsts generalizing srcs with
  | nil => simp [zipMoves]
  | cons d ds ih =>
    cases srcs with
    | nil => simp [zipMoves]
    | cons s
      ss =>
      simp only [zipMoves, List.zip_cons_cons, List.map_cons, List.length_cons, List.take_succ_cons]
      exact congrArg (d :: ·) (ih ss)

/-- Source spots referenced by the active prefix of `tr.srcs`. -/
private def knownSpots {t : SelTarget} (tr : t.SpotTransfer) : List (Spot t.Reg) :=
  (tr.srcs.take tr.dsts.length).flatMap fun
    | .loc s => [s]
    | .imm _ => []

/-- Every spot in `tr.knownSpots` comes from some paired source `tr.srcs[i]`. -/
private theorem mem_knownSpots {t : SelTarget} {tr : t.SpotTransfer} {s : Spot t.Reg}
    (hs : s ∈ tr.knownSpots) :
    ∃ i, ∃ h : i < tr.dsts.length ∧ i < tr.srcs.length, tr.srcs[i]'(h.2) = .loc s := by
  obtain ⟨src, hsrc, hs'⟩ := List.mem_flatMap.mp hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsrc
  simp only [List.length_take, Nat.lt_min] at hi
  cases h : tr.srcs[i]'(hi.2) with
  | imm _ => simp [List.getElem_take, h] at hs'
  | loc s' =>
    simp only [List.getElem_take, h, List.mem_singleton] at hs'
    subst hs'
    exact ⟨i, ⟨hi.1, hi.2⟩, h⟩

/-- Every source spot of a move in `zipMoves tr.dsts tr.srcs` belongs to `tr.knownSpots`. -/
private theorem srcsKnown_zipMoves {t : SelTarget} {tr : t.SpotTransfer} :
    ∀ m ∈ zipMoves tr.dsts tr.srcs, ∀ s, m.src = .loc s → s ∈ tr.knownSpots := fun m hm s hs => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  simp only [zipMoves, List.length_map, List.length_zip, Nat.lt_min] at hi
  simp only [zipMoves, List.getElem_map, List.getElem_zip] at hs
  exact
    List.mem_flatMap.mpr
      ⟨tr.srcs[i], List.mem_iff_getElem.mpr ⟨i, by simp [Nat.lt_min, hi.1, hi.2], by simp⟩, by
        simp [hs]⟩

/-- Constructs `MovesStart` for an ordered `parallelMoveGo` sequence `seq` whose destinations lie
in `zipMoves tr.dsts tr.srcs` or equal `t.kit.temp`. -/
private theorem mkSeqStart {t : SelTarget} (moveLaws : t.MoveLaws) {tr : t.SpotTransfer}
    (req : tr.Req) {seq : List (Move (Spot t.Reg))}
    (seqDst : ∀ m ∈ seq, m.dst ∈ (zipMoves tr.dsts tr.srcs).map (·.dst) ∨ m.dst = .reg t.kit.temp) :
    MovesStart t
      ⟨tr.base, tr.size,
        .reg t.kit.temp :: ((zipMoves tr.dsts tr.srcs).map (·.dst) ++ tr.knownSpots), tr.knownSpots⟩
      seq tr.state (fun s => (t.spotValue tr.state s).getD 0) := by
  have hdstSub : (zipMoves tr.dsts tr.srcs).map (·.dst) ⊆ tr.dsts := by
    rw [zipMoves_map_dst]
    exact List.take_subset _ _
  refine
    { regs := fun r hr =>
        (List.mem_cons.mp hr).elim (fun e => .inr (Spot.reg.inj e)) fun h =>
          .inl <|
            (List.mem_append.mp h).elim (fun hd => (req.dstOk _ (hdstSub hd)).2) fun hk =>
              let ⟨i, hi, he⟩ := mem_knownSpots hk
              req.srcOk i hi.1 hi.2 (.reg r) he
      apart :=
        slots_apart moveLaws.wordBits_eq req.body.noWrap fun o ho =>
          (List.mem_cons.mp ho).elim (fun e => by cases e) fun h =>
            (List.mem_append.mp h).elim
              (fun hd => ⟨(req.dstOk _ (hdstSub hd)).1, .inl (req.dstOk _ (hdstSub hd)).2⟩)
              fun hk =>
              let ⟨i, hi, he⟩ := mem_knownSpots hk
              req.srcOk i hi.1 hi.2 (.slot o) he
      knownIn := fun _ hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm =>
        (seqDst m hm).elim (fun hd => List.mem_cons_of_mem _ (List.mem_append_left _ hd)) fun e =>
          by
          rw [e]
          exact List.mem_cons_self ..
      dstOk := fun m hm =>
        (seqDst m hm).elim (fun hd => (req.dstOk _ (hdstSub hd)).dstOk) fun e => by
          rw [e]
          exact .inr rfl
      holds := fun s hs => by
        obtain ⟨i, hi, he⟩ := mem_knownSpots hs
        have hv := req.held i hi.1 hi.2
        rw [he] at hv
        simp only [srcValue] at hv
        simp [hv]
      body := req.body }

/-- Running `parallelMove` on any valid zipped spot transfer executes straight, places every paired
source word in its destination spot, and writes only destination spots and scratch registers. -/
public theorem run {t : SelTarget} (moveLaws : t.MoveLaws) {tr : t.SpotTransfer} (req : tr.Req) :
    ∃ final, tr.Out final := by
  let moves := zipMoves tr.dsts tr.srcs
  let store : Spot t.Reg → BitVec t.wordBits := fun s => (t.spotValue tr.state s).getD 0
  let place : MoveSpots t :=
    ⟨tr.base, tr.size, .reg t.kit.temp :: (moves.map (·.dst) ++ tr.knownSpots), tr.knownSpots⟩
  have hdstSub : moves.map (·.dst) ⊆ tr.dsts := by
    rw [zipMoves_map_dst]
    exact List.take_subset _ _
  have hnodup : (moves.map (·.dst)).Nodup := by
    rw [zipMoves_map_dst]
    exact req.nodup.sublist (List.take_sublist _ _)
  have noTemp : ∀ m ∈ moves, m.dst ≠ .reg t.kit.temp := fun m hm e => by
    have hok := req.dstOk m.dst (hdstSub (List.mem_map_of_mem hm))
    rw [e] at hok
    exact hok.2 moveLaws.temp_scratch
  obtain ⟨seq, hgo, hcode⟩ := parallelMove_seq req.hcode
  let kept := moves.filter fun move => !move.src.reads move.dst
  have keptIn : ∀ m ∈ kept, m ∈ moves := fun _ hm => (List.mem_filter.mp hm).1
  have done :=
    parallelMoveGo_correct (.reg t.kit.temp) _ kept seq store
      (hnodup.sublist (List.filter_sublist.map _)) (fun m hm => noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ :=
    parallelMoveGo_reads (.reg t.kit.temp) _ kept seq tr.knownSpots hgo
      (fun m hm => srcsKnown_zipMoves m (keptIn m hm))
  have seqDst : ∀ m ∈ seq, m.dst ∈ moves.map (·.dst) ∨ m.dst = .reg t.kit.temp := fun m hm =>
    (dstsSeq m hm).imp_left fun h => (List.filter_sublist.map _).subset h
  obtain ⟨final, out⟩ :=
    movesCode_runs moveLaws place seq tr.state store (mkSeqStart moveLaws req seqDst) knownSeq
  refine
    ⟨final, by
      rw [hcode]
      exact out.straight, fun i hd hs => ?_,
      out.writes.of_seq moveLaws.temp_scratch fun d hd => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
        exact (seqDst m hm).imp_left (hdstSub ·)⟩
  let m : Move (Spot t.Reg) := { dst := tr.dsts[i], src := tr.srcs[i] }
  have hm : m ∈ moves :=
    List.mem_map.mpr
      ⟨(tr.dsts[i], tr.srcs[i]),
        List.mem_iff_getElem.mpr ⟨i, by simp [Nat.lt_min, hd, hs], by simp⟩, rfl⟩
  have heval : m.src.eval store = tr.val i := by
    have hv := req.held i hd hs
    cases hsrc : tr.srcs[i] <;> simp only [hsrc, srcValue] at hv
    · simpa [m, store, hsrc, Src.eval] using congrArg (Option.getD · 0) hv
    · simpa [m, hsrc, Src.eval] using Option.some.inj hv
  rw [← heval]
  by_cases selfMove : m.src.reads m.dst = true
  · have srcIs := (Src.reads_iff _ _).mp selfMove
    have notKept : m.dst ∉ kept.map (·.dst) := fun h => by
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      cases nodup_map_inj hnodup (keptIn m' hm') hm e
      simp [kept, selfMove] at hm'
    have hself : m.src.eval store = store m.dst := by
      rw [srcIs]
      rfl
    rw [hself, ← done.others m.dst notKept (noTemp m hm)]
    exact out.holds m.dst (List.mem_append_left _ (srcsKnown_zipMoves m hm _ srcIs))
  · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using selfMove⟩
    rw [← done.dsts m hk]
    exact out.holds m.dst (by simp [writtenSeq m hk])

end SpotTransfer

end SelTarget

end Millipede.Backend
