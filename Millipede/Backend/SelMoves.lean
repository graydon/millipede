module

public import Millipede.Backend.SelPattern

/-!
# Parallel moves on the machine

`parallelMove_runs` proves that the code `MoveKit.parallelMove` gives, for moves between
registers and words of the frame, leaves every destination holding its source's word from before
the first move, and writes nothing but the destinations and scratch registers. It rests on
`parallelMoveGo_correct`, on `parallelMoveGo_reads`, which says that the ordered moves read only
words already known, and on `movesCode_runs`, which runs the code of a sequence of moves one move
at a time with the target's `Patterns.moveTo_runs`. The calls, the returns and the prologue use it.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

/-- Where a set of moves happens: the stack pointer and the size of the frame the moves run in,
the spots the moves may name and the spots whose words are known before the moves. This is
data. -/
structure MoveSpots (t : SelTarget) where
  /-- the stack pointer, from which the words of the frame are addressed -/
  base : BitVec 64
  /-- the bytes of the frame from the stack pointer -/
  size : Nat
  /-- the spots the moves may name -/
  spots : List (Spot t.Reg)
  /-- the spots whose words are known before the moves -/
  known : List (Spot t.Reg)

/-- The spots a set of moves may name, laid out so a move writes no other: registers that are not
scratch registers but for the temporary, and frame words whose addresses, wrapping at 64 bits, do
not overlap a different word that a move may write. This is proof-only evidence. -/
structure SpotsApart (t : SelTarget) (place : t.MoveSpots) : Prop where
  /-- no register is a scratch register but the temporary -/
  regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp
  /-- a frame word does not overlap a different word of the frame -/
  apart : ∀ o o', Spot.slot o ∈ place.spots → Spot.slot o' ∈ place.spots → o ≠ o' →
    o' + 8 ≤ place.size → (place.base + BitVec.ofNat 64 o).toNat + 8 ≤ place.base.toNat + o' ∨
      place.base.toNat + o' + 8 ≤ (place.base + BitVec.ofNat 64 o).toNat

/-- The state moves between spots of `place` start from: the spots are apart and contain the
known ones and the destinations, every destination may be written, every known spot holds its
word in `store`, and the state is in the body of a frame. This is proof-only evidence. -/
structure MovesStart (t : SelTarget) (place : t.MoveSpots) (moves : List (Move (Spot t.Reg)))
    (state : t.State) (store : Spot t.Reg → BitVec 64) : Prop where
  /-- the spots are apart -/
  apart : t.SpotsApart place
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

/-- What a run of moves writes: the destinations' words, and registers that are destinations or
scratch registers. -/
def MovesWrite (t : SelTarget) (base : BitVec 64) (dsts : List (Spot t.Reg)) (state final : t.State) :
    Prop :=
  ∃ regs, t.Writes regs (dsts.flatMap (t.spotWords base)) state final ∧
    ∀ r ∈ regs, r ∈ dsts.flatMap t.spotRegs ∨ r ∈ t.kit.conv.scratch

/-- What a parallel move needs of a target: a move runs as `Patterns.moveTo_runs` says, and the
temporary and the register a move into memory goes through are distinct scratch registers. This
is proof-only evidence, which `Patterns.moveLaws` gives, and which a target may give before it
has all of its patterns. -/
structure MoveLaws (t : SelTarget) : Prop where
  /-- a move puts its source's word in its destination, as `Patterns.moveTo_runs` says -/
  moveTo_runs : ∀ base size state dst src value, t.InBody base size state → t.DstOk size dst →
    t.srcValue state src = some value →
    ∃ next, t.Straight (t.kit.moveTo dst src) state next ∧ t.spotValue next dst = some value ∧
      ∃ regs, t.Writes regs (t.spotWords base dst) state next ∧
        ∀ r ∈ regs, r ∈ t.spotRegs dst ∨ (r = t.kit.moveScratch ∧ ∃ offset, dst = .slot offset) ∨
          (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch)
  /-- the temporary is a scratch register -/
  temp_scratch : t.kit.temp ∈ t.kit.conv.scratch
  /-- so is the register a move into memory goes through -/
  moveScratch_scratch : t.kit.moveScratch ∈ t.kit.conv.scratch
  /-- and the two are distinct -/
  temp_ne_moveScratch : t.kit.temp ≠ t.kit.moveScratch

/-- A target's laws and patterns give what a parallel move needs. -/
theorem Patterns.moveLaws {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) : t.MoveLaws :=
  ⟨patterns.moveTo_runs, laws.temp_scratch, laws.moveScratch_scratch, laws.temp_ne_moveScratch⟩

/-- A state in the body of a frame stays so across code that keeps the stack pointer. -/
theorem InBody.of_writes {t : SelTarget} {base : BitVec 64} {size : Nat} {state next : t.State}
    {regs : List t.Reg} {words : List Nat} (body : t.InBody base size state)
    (writes : t.Writes regs words state next) (sp : t.regs next t.sp = t.regs state t.sp) :
    t.InBody base size next :=
  ⟨sp.trans body.sp, body.aligned, by rw [(access_of_regions writes.regions _ _).2]; exact body.writable,
    body.noWrap, writes.defined body.defined⟩

/-- **One move runs as `Move.exec` says**, and every other spot of the set keeps its word. -/
theorem moveTo_kept {t : SelTarget} (laws : t.MoveLaws) {place : t.MoveSpots}
    {moves : List (Move (Spot t.Reg))} {state : t.State} {store : Spot t.Reg → BitVec 64}
    (start : t.MovesStart place moves state store) {move : Move (Spot t.Reg)} (hmove : move ∈ moves)
    (srcKnown : ∀ s, move.src = .loc s → s ∈ place.known) :
    ∃ next, t.Straight (t.kit.moveTo move.dst move.src) state next ∧
      t.spotValue next move.dst = some (move.src.eval store) ∧
      (∀ s ∈ place.spots, s ≠ move.dst → t.spotValue next s = t.spotValue state s) ∧
      t.MovesWrite place.base [move.dst] state next := by
  have srcValue : t.srcValue state move.src = some (move.src.eval store) := by
    rcases h : move.src with s | value
    · exact start.holds s (srcKnown s h)
    · rfl
  obtain ⟨next, straight, value, regs, writes, which⟩ := laws.moveTo_runs place.base place.size
    state move.dst move.src _ start.body (start.dstOk move hmove) srcValue
  have sp := straight.sp
  refine ⟨next, straight, value, fun s hs ne => ?_, regs, by simpa using writes, fun r hr => ?_⟩
  · cases s with
    | reg r =>
      refine writes.regs r fun hr => ?_
      rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, notTemp, -⟩
      · cases hd : move.dst with
        | reg d => simp only [hd, spotRegs, List.mem_singleton] at h; exact ne (by rw [hd, h])
        | slot _ => simp [hd, spotRegs] at h
      · rcases start.apart.regs _ hs with h | h
        · exact h laws.moveScratch_scratch
        · exact laws.temp_ne_moveScratch h.symm
      · exact (start.apart.regs _ hs).elim (· scratch) notTemp
    | slot o =>
      refine writes.slot_apart (sp.trans start.body.sp) start.body.sp start.body.defined
        fun w hw => ?_
      cases hd : move.dst with
      | reg _ => simp [hd, spotWords] at hw
      | slot o' =>
        simp only [hd, spotWords, List.mem_singleton] at hw; subst hw
        exact start.apart.apart o o' hs (hd ▸ start.dstsIn move hmove) (fun e => ne (by rw [hd, e]))
          (by simpa [hd, DstOk] using start.dstOk move hmove)
  · rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, -⟩
    · exact .inl (by simpa using h)
    · exact .inr laws.moveScratch_scratch
    · exact .inr scratch

/-- Two runs of moves one after the other write what each writes. -/
theorem MovesWrite.trans {t : SelTarget} {base : BitVec 64} {first second : List (Spot t.Reg)}
    {state middle final : t.State} (one : t.MovesWrite base first state middle)
    (two : t.MovesWrite base second middle final) :
    t.MovesWrite base (first ++ second) state final := by
  obtain ⟨regs, writes, which⟩ := one
  obtain ⟨regs', writes', which'⟩ := two
  refine ⟨regs ++ regs', (writes.trans writes').mono (fun r h => h) (by simp), fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact (which r hr).imp_left fun h => by simp only [List.flatMap_append, List.mem_append]; exact .inl h
  · exact (which' r hr).imp_left fun h => by simp only [List.flatMap_append, List.mem_append]; exact .inr h

/-- **A sequence of moves runs as `execMoves` says.** The code of moves between spots that are
apart, each reading a spot that holds its word or that an earlier move wrote, leaves every such
spot holding the word `execMoves` gives, and writes nothing but the destinations and scratch
registers. -/
theorem movesCode_runs {t : SelTarget} (laws : t.MoveLaws) :
    ∀ (place : t.MoveSpots) (seq : List (Move (Spot t.Reg))) (state : t.State)
      (store : Spot t.Reg → BitVec 64), t.MovesStart place seq state store →
      SpotsKnown place.known seq →
      ∃ final, t.Straight (t.kit.movesCode seq) state final ∧
        (∀ s ∈ place.known ++ seq.map (·.dst), t.spotValue final s = some (execMoves store seq s)) ∧
        t.MovesWrite place.base (seq.map (·.dst)) state final
  | place, [], state, store, start, _ =>
    ⟨state, .nil _, by simpa [execMoves] using start.holds, [], by simpa using Writes.refl state,
      by simp⟩
  | place, move :: rest, state, store, start, known => by
    obtain ⟨srcKnown, restKnown⟩ := known
    -- the first move
    obtain ⟨first, runFirst, valueFirst, keptFirst, writesFirst⟩ :=
      moveTo_kept laws start (List.mem_cons_self ..) srcKnown
    have dstIn := start.dstsIn move (List.mem_cons_self ..)
    obtain ⟨regs, writes, -⟩ := id writesFirst
    -- the rest, with the first destination known
    obtain ⟨final, runRest, holdsRest, writesRest⟩ :=
      movesCode_runs laws { place with known := move.dst :: place.known } rest first
        (move.exec store)
        { apart := ⟨start.apart.regs, start.apart.apart⟩
          knownIn := fun s hs => (List.mem_cons.mp hs).elim (· ▸ dstIn) (start.knownIn s)
          dstsIn := fun m hm => start.dstsIn m (List.mem_cons_of_mem _ hm)
          dstOk := fun m hm => start.dstOk m (List.mem_cons_of_mem _ hm)
          holds := fun s hs => by
            by_cases same : s = move.dst
            · subst same; simpa [Move.exec] using valueFirst
            · have hs' : s ∈ place.known := by simpa [same] using hs
              rw [keptFirst s (start.knownIn s hs') same, start.holds s hs']
              simp [Move.exec, same]
          body := start.body.of_writes writes runFirst.sp }
        restKnown
    refine ⟨final, ?_, fun s hs => holdsRest s ?_, ?_⟩
    · simpa [MoveKit.movesCode, List.flatMap_cons] using runFirst.append runRest
    · simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢; grind
    · simpa using writesFirst.trans writesRest

/-- The code `parallelMove` gives is that of the moves `parallelMoveGo` orders from the moves
that are not of a spot to itself. -/
theorem parallelMove_seq {t : SelTarget} {moves : List (Move (Spot t.Reg))} {code : List t.Instr}
    (ran : t.kit.parallelMove t.kit.temp moves = .ok code) :
    ∃ seq, parallelMoveGo (.reg t.kit.temp)
        (2 * (moves.filter fun move => !move.src.reads move.dst).length + 1)
        (moves.filter fun move => !move.src.reads move.dst) = .ok seq ∧
      code = t.kit.movesCode seq := by
  simp only [MoveKit.parallelMove] at ran
  repeat (split at ran <;> try (simp at ran; done))
  cases hgo : parallelMoveGo (.reg t.kit.temp) _ (moves.filter fun move => !move.src.reads move.dst) with
  | error _ => simp [hgo, Functor.map, Except.map] at ran
  | ok seq =>
    simp only [hgo, Functor.map, Except.map, Except.ok.injEq] at ran
    exact ⟨seq, rfl, ran.symm⟩

/-- A set of moves that `parallelMove` makes at once: the temporary is one of the spots, the
destinations are distinct and none is the temporary, and every source is known. This is
proof-only evidence. -/
structure ParallelOk (t : SelTarget) (place : t.MoveSpots) (moves : List (Move (Spot t.Reg))) :
    Prop where
  /-- the temporary is one of the spots -/
  tempIn : Spot.reg t.kit.temp ∈ place.spots
  /-- the destinations are distinct -/
  distinct : (moves.map (·.dst)).Nodup
  /-- no destination is the temporary -/
  noTemp : ∀ m ∈ moves, m.dst ≠ .reg t.kit.temp
  /-- every source is known -/
  srcsKnown : ∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ place.known

/-- What a parallel move leaves: every destination holds its source's word from before, every
other known spot but the temporary holds its word, and only the destinations and scratch
registers are written. This is proof-only evidence. -/
structure ParallelDone (t : SelTarget) (place : t.MoveSpots) (moves : List (Move (Spot t.Reg)))
    (store : Spot t.Reg → BitVec 64) (state final : t.State) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ m ∈ moves, t.spotValue final m.dst = some (m.src.eval store)
  /-- every other known spot but the temporary holds its word -/
  others : ∀ s ∈ place.known, s ∉ moves.map (·.dst) → s ≠ .reg t.kit.temp →
    t.spotValue final s = some (store s)
  /-- only the destinations and scratch registers are written -/
  writes : t.MovesWrite place.base (moves.map (·.dst)) state final

/-- **The parallel move runs on the machine.** When `parallelMove` gives code for a set of moves
it can make at once, between spots that are apart, the code runs straight and leaves the state
`ParallelDone` describes. -/
theorem parallelMove_runs {t : SelTarget} (laws : t.MoveLaws)
    (place : t.MoveSpots) (moves : List (Move (Spot t.Reg))) (ok : t.ParallelOk place moves)
    {state : t.State} {store : Spot t.Reg → BitVec 64} (start : t.MovesStart place moves state store)
    {code : List t.Instr} (ran : t.kit.parallelMove t.kit.temp moves = .ok code) :
    ∃ final, t.Straight code state final ∧ t.ParallelDone place moves store state final := by
  obtain ⟨seq, hgo, rfl⟩ := parallelMove_seq ran
  let kept := moves.filter fun move => !move.src.reads move.dst
  have keptIn : ∀ m ∈ kept, m ∈ moves := fun m hm => (List.mem_filter.mp hm).1
  have keptDistinct : (kept.map (·.dst)).Nodup := ok.distinct.sublist (List.filter_sublist.map _)
  have done := parallelMoveGo_correct (.reg t.kit.temp) _ kept seq store keptDistinct
    (fun m hm => ok.noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ := parallelMoveGo_reads (.reg t.kit.temp) _ kept seq
    place.known hgo (fun m hm => ok.srcsKnown m (keptIn m hm))
  have seqDst : ∀ m ∈ seq, (∃ m' ∈ moves, m'.dst = m.dst) ∨ m.dst = .reg t.kit.temp :=
    fun m hm => (dstsSeq m hm).imp_left fun h =>
      let ⟨m', hm', e⟩ := List.mem_map.mp h; ⟨m', keptIn m' hm', e⟩
  obtain ⟨final, run, holdsFinal, writes⟩ := movesCode_runs laws place seq state store
    { start with
      dstsIn := fun m hm => (seqDst m hm).elim (fun ⟨m', hm', e⟩ => e ▸ start.dstsIn m' hm')
        (· ▸ ok.tempIn)
      dstOk := fun m hm => (seqDst m hm).elim (fun ⟨m', hm', e⟩ => e ▸ start.dstOk m' hm')
        fun e => by rw [e]; exact .inr rfl }
    knownSeq
  -- a known spot that no kept move writes keeps its word
  have keepsOthers : ∀ s ∈ place.known, s ∉ kept.map (·.dst) → s ≠ .reg t.kit.temp →
      t.spotValue final s = some (store s) := by
    intro s hs notDst notTemp
    rw [holdsFinal s (by simp [hs]), done.others s notDst notTemp]
  refine ⟨final, run, ⟨fun m hm => ?_, fun s hs notDst notTemp =>
    keepsOthers s hs (fun h => notDst ((List.filter_sublist.map _).subset h)) notTemp, ?_⟩⟩
  · by_cases selfMove : m.src.reads m.dst = true
    · -- a move of a spot to itself was dropped, and no other move writes the spot
      have srcIs := (Src.reads_iff _ _).mp selfMove
      rw [srcIs, keepsOthers m.dst (ok.srcsKnown m hm _ srcIs) ?_ (ok.noTemp m hm)]
      · rfl
      · intro h
        obtain ⟨m', hm', e⟩ := List.mem_map.mp h
        cases nodup_map_inj ok.distinct (keptIn m' hm') hm e
        simp [kept, selfMove] at hm'
    · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using selfMove⟩
      rw [holdsFinal m.dst (by simp [writtenSeq m hk]), done.dsts m hk]
  · obtain ⟨regs, writes, which⟩ := writes
    refine ⟨regs, writes.mono (fun r h => h) (fun w hw => ?_), fun r hr => ?_⟩
    · simp only [List.mem_flatMap, List.mem_map] at hw ⊢
      obtain ⟨d, ⟨m, hm, rfl⟩, hw⟩ := hw
      rcases seqDst m hm with ⟨m', hm', e⟩ | e
      · exact ⟨_, ⟨m', hm', e⟩, hw⟩
      · rw [e] at hw; simp [spotWords] at hw
    · rcases which r hr with h | h
      · simp only [List.mem_flatMap, List.mem_map] at h ⊢
        obtain ⟨d, ⟨m, hm, rfl⟩, h⟩ := h
        rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · exact .inl ⟨_, ⟨m', hm', e⟩, h⟩
        · rw [e] at h; simp only [spotRegs, List.mem_singleton] at h
          exact .inr (h ▸ laws.temp_scratch)
      · exact .inr h

end SelTarget

end Millipede.Backend
