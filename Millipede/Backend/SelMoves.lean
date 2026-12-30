module

public import Millipede.Backend.SelPattern

/-!
# Parallel moves on the machine

`parallelMove_runs` proves that the code `MoveKit.parallelMove` gives for moves between registers
and frame words leaves every destination holding its source's word from before the moves, and
writes nothing but the destinations and scratch registers. It rests on `parallelMoveGo_correct`
and on `movesCode_runs`, which runs the moves one at a time with `Patterns.moveTo_runs`.
-/

namespace Millipede.Backend

namespace SelTarget

/-- Where a set of moves happens: the frame and the spots the moves may name. This is data. -/
public structure MoveSpots (t : SelTarget) where
  /-- the stack pointer, from which the words of the frame are addressed -/
  base : BitVec t.wordBits
  /-- the bytes of the frame from the stack pointer -/
  size : Nat
  /-- the spots the moves may name -/
  spots : List (Spot t.Reg)
  /-- the spots whose words are known before the moves -/
  known : List (Spot t.Reg)

/-- The spots a set of moves may name, laid out so a move writes no other. This is proof-only
evidence. -/
public structure SpotsApart (t : SelTarget) (place : t.MoveSpots) : Prop where
  /-- no register is a scratch register but the temporary -/
  regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp
  /-- a frame word does not overlap a different word of the frame -/
  apart :
    ∀ o o',
      Spot.slot o ∈ place.spots →
        Spot.slot o' ∈ place.spots →
        o ≠ o' →
        o' + t.wordBytes ≤ place.size →
        (place.base + BitVec.ofNat t.wordBits o).toNat + t.wordBytes ≤ place.base.toNat + o' ∨
          place.base.toNat + o' + t.wordBytes ≤ (place.base + BitVec.ofNat t.wordBits o).toNat

/-- The state moves between spots of `place` start from. This is proof-only evidence. -/
public structure MovesStart (t : SelTarget) (place : t.MoveSpots) (moves : List (Move (Spot t.Reg)))
    (state : t.State) (store : Spot t.Reg → BitVec t.wordBits) : Prop where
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

open Millipede.Lin (Loc)

/-- Spots are apart when their registers are not scratch registers but the temporary and their
frame words lie at multiples of `t.wordBytes`, in the frame or past it below `2 ^ (t.wordBits - 1)`. -/
public theorem SpotsApart.of_words {t : SelTarget} {place : t.MoveSpots}
    (hbits : t.wordBits = 32 ∨ t.wordBits = 64)
    (noWrap : place.base.toNat + place.size < 2 ^ t.wordBits)
    (regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp)
    (slots :
      ∀ o,
        Spot.slot o ∈ place.spots →
          o % t.wordBytes = 0 ∧
            (o + t.wordBytes ≤ place.size ∨ place.size ≤ o ∧ o < 2 ^ (t.wordBits - 1))) :
    t.SpotsApart place :=
  ⟨regs, fun o o' ho ho' ne fit => by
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
          omega⟩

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

/-- Inputs for executing one move inside a frame. This is data. -/
private structure MoveStepCtx (t : SelTarget) where
  /-- frame and spots for the move sequence -/
  place : t.MoveSpots
  /-- the enclosing list of moves -/
  moves : List (Move (Spot t.Reg))
  /-- the state before the move -/
  state : t.State
  /-- the logical word store before the move -/
  store : Spot t.Reg → BitVec t.wordBits
  /-- the move to execute -/
  move : Move (Spot t.Reg)

/-- Outcome of executing one move inside `c.place`. This is proof-only evidence. -/
private structure MoveStepOut (t : SelTarget) (c : MoveStepCtx t) (next : t.State) : Prop where
  /-- the move code runs straight from `c.state` to `next` -/
  straight : t.Straight (t.kit.moveTo c.move.dst c.move.src) c.state next
  /-- the destination holds the evaluated source word -/
  dstVal : t.spotValue next c.move.dst = some (c.move.src.eval c.store)
  /-- every other spot in `c.place` keeps its previous value -/
  kept : ∀ s ∈ c.place.spots, s ≠ c.move.dst → t.spotValue next s = t.spotValue c.state s
  /-- only the destination and scratch registers were written -/
  writes : t.MovesWrite c.place.base [c.move.dst] c.state next

/-- **One move runs as `Move.exec` says**, and every other spot of the set keeps its word. -/
private theorem moveTo_kept {t : SelTarget} (moveLaws : t.MoveLaws) {c : MoveStepCtx t}
    (start : t.MovesStart c.place c.moves c.state c.store) (hmove : c.move ∈ c.moves)
    (srcKnown : ∀ s, c.move.src = .loc s → s ∈ c.place.known) : ∃ next, MoveStepOut t c next := by
  have srcValue : t.srcValue c.state c.move.src = some (c.move.src.eval c.store) := by
    cases h : c.move.src with
    | loc s => exact start.holds s (srcKnown s h)
    | imm _ => rfl
  have hrun :=
    moveLaws.moveTo_runs c.place.base c.place.size c.state c.move.dst c.move.src _ start.body
      (start.dstOk c.move hmove)
      (fun r e hs =>
        .inl ((start.apart.regs r (start.knownIn _ (srcKnown _ e))).resolve_left (· hs)))
      srcValue
  obtain ⟨next, hnext⟩ := hrun
  have straight := hnext.1
  have value := hnext.2.1
  obtain ⟨regs, writes, which⟩ := hnext.2.2
  have sp := straight.sp
  refine ⟨next, straight, value, fun s hs ne => ?_, regs, by simpa using writes, fun r hr => ?_⟩
  · cases s with
    | reg r =>
      refine writes.regs r fun hr => ?_
      rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, notTemp, -⟩
      · cases hd : c.move.dst <;>
          simp only [hd, spotRegs, List.mem_singleton, List.not_mem_nil] at h
        subst h
        exact ne hd.symm
      · exact
          (start.apart.regs _ hs).elim (· moveLaws.moveScratch_scratch)
            (fun e => moveLaws.temp_ne_moveScratch e.symm)
      · exact (start.apart.regs _ hs).elim (· scratch) notTemp
    | slot
      o =>
      refine
        writes.slot_apart
          ⟨_, sp.trans start.body.sp, start.body.sp, start.body.defined, fun w hw => ?_⟩
      cases hd : c.move.dst with
      | reg _ => simp [hd, spotWords] at hw
      | slot o' =>
        simp only [hd, spotWords, List.mem_singleton] at hw
        subst hw
        have dstIn' : Spot.slot o' ∈ c.place.spots := by
          rw [← hd]
          exact start.dstsIn c.move hmove
        exact
          start.apart.apart o o' hs dstIn' (fun e => ne (by rw [hd, e]))
            (by simpa [hd, DstOk] using start.dstOk c.move hmove)
  · rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, -⟩
    · exact .inl (by simpa using h)
    · exact .inr moveLaws.moveScratch_scratch
    · exact .inr scratch

/-- Two runs of moves one after the other write what each writes. -/
public theorem MovesWrite.trans {t : SelTarget} {base : BitVec t.wordBits}
    {first second : List (Spot t.Reg)} {state middle final : t.State}
    (one : t.MovesWrite base first state middle) (two : t.MovesWrite base second middle final) :
    t.MovesWrite base (first ++ second) state final := by
  obtain ⟨regs, writes, which⟩ := one
  obtain ⟨regs', writes', which'⟩ := two
  refine ⟨regs ++ regs', (writes.trans writes').mono (fun r h => h) (by simp), fun r hr => ?_⟩
  simp only [List.flatMap_append, List.mem_append] at hr ⊢
  exact hr.elim (fun h => (which r h).imp_left .inl) (fun h => (which' r h).imp_left .inr)

/-- Outcome of executing a sequential list of moves inside `place`. This is proof-only evidence. -/
private structure MovesCodeOut (t : SelTarget) (place : t.MoveSpots)
    (seq : List (Move (Spot t.Reg))) (store : Spot t.Reg → BitVec t.wordBits)
    (state final : t.State) : Prop where
  /-- the move sequence runs straight from `state` to `final` -/
  straight : t.Straight (t.kit.movesCode seq) state final
  /-- every known or written spot holds the word given by `execMoves` -/
  holds : ∀ s ∈ place.known ++ seq.map (·.dst), t.spotValue final s = some (execMoves store seq s)
  /-- only the destinations and scratch registers were written -/
  writes : t.MovesWrite place.base (seq.map (·.dst)) state final

/-- **A sequence of moves runs as `execMoves` says**, each reading a spot that holds its word or
that an earlier move wrote, and writes nothing but the destinations and scratch registers. -/
private theorem movesCode_runs {t : SelTarget} (moveLaws : t.MoveLaws) :
    ∀ (place : t.MoveSpots) (seq : List (Move (Spot t.Reg))) (state : t.State)
      (store : Spot t.Reg → BitVec t.wordBits),
      t.MovesStart place seq state store →
        SpotsKnown place.known seq → ∃ final, MovesCodeOut t place seq store state final
  | place, [], state, store, start, _ =>
    ⟨state, .nil _, by simpa [execMoves] using start.holds, [], by simpa using Writes.refl state, by
      simp⟩
  | place, move :: rest, state, store, start, known => by
    obtain ⟨srcKnown, restKnown⟩ := known
    -- the first move
    obtain ⟨first, firstOut⟩ :=
      moveTo_kept moveLaws (c := ⟨place, move :: rest, state, store, move⟩) start
        (List.mem_cons_self ..) srcKnown
    have dstIn := start.dstsIn move (List.mem_cons_self ..)
    obtain ⟨regs, writes, -⟩ := firstOut.writes
    have nextStart :
      t.MovesStart { place with known := move.dst :: place.known } rest first (move.exec store) :=
      { apart := ⟨start.apart.regs, start.apart.apart⟩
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
  split at ran
  · cases ran
  split at ran
  · cases ran
  split at ran
  · cases ran
  simp only [Functor.map, Except.map] at ran
  cases h : parallelMoveGo (.reg t.kit.temp : Spot t.Reg) _ _ <;> rw [h] at ran
  · cases ran
  · cases ran
    exact ⟨_, rfl, rfl⟩

/-- A set of moves that `parallelMove` makes at once. This is proof-only evidence. -/
public structure ParallelOk (t : SelTarget) (place : t.MoveSpots)
    (moves : List (Move (Spot t.Reg))) : Prop where
  /-- the temporary is one of the spots -/
  tempIn : Spot.reg t.kit.temp ∈ place.spots
  /-- the destinations are distinct -/
  distinct : (moves.map (·.dst)).Nodup
  /-- no destination is the temporary -/
  noTemp : ∀ m ∈ moves, m.dst ≠ .reg t.kit.temp
  /-- every source is known -/
  srcsKnown : ∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ place.known

/-- What a parallel move leaves. This is proof-only evidence. -/
public structure ParallelDone (t : SelTarget) (place : t.MoveSpots)
    (moves : List (Move (Spot t.Reg))) (store : Spot t.Reg → BitVec t.wordBits)
    (state final : t.State) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ m ∈ moves, t.spotValue final m.dst = some (m.src.eval store)
  /-- every other known spot but the temporary holds its word -/
  others :
    ∀ s ∈ place.known,
      s ∉ moves.map (·.dst) → s ≠ .reg t.kit.temp → t.spotValue final s = some (store s)
  /-- only the destinations and scratch registers are written -/
  writes : t.MovesWrite place.base (moves.map (·.dst)) state final

/-- Inputs for translating writes of an ordered `parallelMoveGo` sequence back to the original
moves. This is data. -/
private structure MovesSeqCtx (t : SelTarget) where
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- original parallel moves -/
  moves : List (Move (Spot t.Reg))
  /-- ordered sequential moves emitted by `parallelMoveGo` -/
  seq : List (Move (Spot t.Reg))
  /-- machine state before the moves -/
  state : t.State
  /-- machine state after the moves -/
  final : t.State

/-- Writes of an ordered `parallelMoveGo` sequence are contained in the writes of the original
moves. -/
private theorem movesWrite_of_seq {t : SelTarget} (moveLaws : t.MoveLaws) {c : MovesSeqCtx t}
    (seqDst : ∀ m ∈ c.seq, (∃ m' ∈ c.moves, m'.dst = m.dst) ∨ m.dst = .reg t.kit.temp)
    (writes : t.MovesWrite c.base (c.seq.map (·.dst)) c.state c.final) :
    t.MovesWrite c.base (c.moves.map (·.dst)) c.state c.final := by
  obtain ⟨regs, hwrites, which⟩ := writes
  refine ⟨regs, hwrites.mono (fun r h => h) (fun w hw => ?_), fun r hr => ?_⟩
  · simp only [List.mem_flatMap, List.mem_map] at hw ⊢
    obtain ⟨d, hd, hw⟩ := hw
    obtain ⟨m, hm, rfl⟩ := hd
    rcases seqDst m hm with ⟨m', hm', e⟩ | e
    · exact ⟨_, ⟨m', hm', e⟩, hw⟩
    · rw [e] at hw
      simp [spotWords] at hw
  · rcases which r hr with h | h
    · simp only [List.mem_flatMap, List.mem_map] at h ⊢
      obtain ⟨d, hd, h⟩ := h
      obtain ⟨m, hm, rfl⟩ := hd
      rcases seqDst m hm with ⟨m', hm', e⟩ | e
      · exact .inl ⟨_, ⟨m', hm', e⟩, h⟩
      · rw [e] at h
        simp only [spotRegs, List.mem_singleton] at h
        rw [h]
        exact .inr moveLaws.temp_scratch
    · exact .inr h

/-- Inputs for executing a parallel move on the machine. This is data. -/
public structure ParallelCtx (t : SelTarget) where
  /-- frame and spots for the parallel move -/
  place : t.MoveSpots
  /-- parallel moves to execute -/
  moves : List (Move (Spot t.Reg))
  /-- machine state before the moves -/
  state : t.State
  /-- logical word store before the moves -/
  store : Spot t.Reg → BitVec t.wordBits
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

/-- **The parallel move runs on the machine**, straight, and leaves the state `ParallelDone`
describes. -/
public theorem parallelMove_runs {t : SelTarget} (moveLaws : t.MoveLaws) {c : t.ParallelCtx}
    (ok : t.ParallelOk c.place c.moves) (start : t.MovesStart c.place c.moves c.state c.store)
    (ran : t.kit.parallelMove t.kit.temp c.moves = .ok c.code) :
    ∃ final,
      t.Straight c.code c.state final ∧ t.ParallelDone c.place c.moves c.store c.state final := by
  obtain ⟨seq, hgo, hcode⟩ := parallelMove_seq ran
  let kept := c.moves.filter fun move => !move.src.reads move.dst
  have keptIn : ∀ m ∈ kept, m ∈ c.moves := fun m hm => (List.mem_filter.mp hm).1
  have keptDistinct : (kept.map (·.dst)).Nodup := ok.distinct.sublist (List.filter_sublist.map _)
  have done :=
    parallelMoveGo_correct (.reg t.kit.temp) _ kept seq c.store keptDistinct
      (fun m hm => ok.noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ :=
    parallelMoveGo_reads (.reg t.kit.temp) _ kept seq c.place.known hgo
      (fun m hm => ok.srcsKnown m (keptIn m hm))
  have seqDst : ∀ m ∈ seq, (∃ m' ∈ c.moves, m'.dst = m.dst) ∨ m.dst = .reg t.kit.temp := fun m hm =>
    (dstsSeq m hm).imp_left fun h => by
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      exact ⟨m', keptIn m' hm', e⟩
  have seqStart : t.MovesStart c.place seq c.state c.store :=
    { start with
      dstsIn := fun m hm => by
        rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · rw [← e]
          exact start.dstsIn m' hm'
        · rw [e]
          exact ok.tempIn
      dstOk := fun m hm => by
        rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · rw [← e]
          exact start.dstOk m' hm'
        · rw [e]
          exact .inr rfl }
  obtain ⟨final, out⟩ := movesCode_runs moveLaws c.place seq c.state c.store seqStart knownSeq
  -- a known spot that no kept move writes keeps its word
  have keepsOthers :
    ∀ s ∈ c.place.known,
      s ∉ kept.map (·.dst) → s ≠ .reg t.kit.temp → t.spotValue final s = some (c.store s) := by
    intro s hs notDst notTemp
    rw [out.holds s (by simp [hs]), done.others s notDst notTemp]
  refine
    ⟨final, by
      rw [hcode]
      exact out.straight,
      ⟨fun m hm => ?_, fun s hs notDst notTemp =>
        keepsOthers s hs (fun h => notDst ((List.filter_sublist.map _).subset h)) notTemp,
        movesWrite_of_seq moveLaws (c := ⟨c.place.base, c.moves, seq, c.state, final⟩) seqDst
          out.writes⟩⟩
  by_cases selfMove : m.src.reads m.dst = true
  · -- a move of a spot to itself was dropped, and no other move writes the spot
    have srcIs := (Src.reads_iff _ _).mp selfMove
    rw [srcIs, keepsOthers m.dst (ok.srcsKnown m hm _ srcIs) ?_ (ok.noTemp m hm)]
    · rfl
    · intro h
      obtain ⟨m', hm', e⟩ := List.mem_map.mp h
      cases nodup_map_inj ok.distinct (keptIn m' hm') hm e
      simp [kept, selfMove] at hm'
  · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using selfMove⟩
    rw [out.holds m.dst (by simp [writtenSeq m hk]), done.dsts m hk]

/-- The first components of a zip with a list without repeats have no repeats. -/
private theorem nodup_zip_fst {α β : Type} :
    ∀ {l₁ : List α}, l₁.Nodup → ∀ (l₂ : List β), ((l₁.zip l₂).map Prod.fst).Nodup
  | [], _, _ | _ :: _, _, [] => by simp
  | _ :: _, h, _ :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => (List.nodup_cons.mp h).1 ?_, nodup_zip_fst (List.nodup_cons.mp h).2 l₂⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (List.of_mem_zip hp).1

/-- A move of sources to registers moves the source of an index to the register of that index. -/
private theorem mem_regMoves {R : Type} {regs : List R} {srcs : List (Src (Spot R))}
    {m : Move (Spot R)} :
    m ∈ regMoves regs srcs ↔
      ∃ (i : Fin regs.length) (h' : i.1 < srcs.length),
        m = { dst := .reg regs[i.1], src := srcs[i.1] } := by
  refine ⟨fun hm => ?_, fun h => ?_⟩
  · obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip] at e
    simp only [List.length_zip, Nat.lt_min] at hi
    exact ⟨⟨i, hi.1⟩, hi.2, by rw [← e]⟩
  · obtain ⟨i, h', rfl⟩ := h
    have hi := i.isLt
    exact
      List.mem_map.mpr
        ⟨(regs[i.1], srcs[i.1]),
          List.mem_iff_getElem.mpr
            ⟨i.1, by
              simp
              omega, by simp⟩,
          rfl⟩

/-- The destinations of moves to distinct registers are distinct. -/
private theorem regMoves_nodup {R : Type} {regs : List R} (nodup : regs.Nodup)
    (srcs : List (Src (Spot R))) : ((regMoves regs srcs).map (·.dst)).Nodup := by
  rw [show (regMoves regs srcs).map (·.dst) = ((regs.zip srcs).map Prod.fst).map Spot.reg by
      simp [regMoves]]
  exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e)) (nodup_zip_fst nodup srcs)

/-- The move of the source of an index to the register of that index is among the moves. -/
private theorem regMoves_mem {R : Type} {regs : List R} {srcs : List (Src (Spot R))} {i : Nat}
    (h : i < regs.length) (h' : i < srcs.length) :
    { dst := .reg regs[i], src := srcs[i] } ∈ regMoves regs srcs :=
  mem_regMoves.mpr ⟨⟨i, h⟩, h', rfl⟩

/-- A register written by moves to `regs` is one of `regs`. -/
private theorem mem_regMoves_spotRegs {t : SelTarget} {regs : List t.Reg}
    {srcs : List (Src (Spot t.Reg))} {r : t.Reg}
    (hr : r ∈ ((regMoves regs srcs).map (·.dst)).flatMap t.spotRegs) : r ∈ regs := by
  obtain ⟨_, hd, hrm⟩ := List.mem_flatMap.mp hr
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, _, rfl⟩ := mem_regMoves.mp hm
  simp only [spotRegs, List.mem_singleton] at hrm
  rw [hrm]
  exact List.getElem_mem i.isLt

/-- A source that holds a word evaluates to it in the store of the state's words. -/
private theorem eval_store {t : SelTarget} {state : t.State} {src : Src (Spot t.Reg)}
    {value : BitVec t.wordBits} (h : t.srcValue state src = some value) :
    src.eval (fun s => (t.spotValue state s).getD 0) = value := by
  cases src <;>
    first
    | exact congrArg (·.getD 0) h
    | exact Option.some.inj h

/-- A register in the spots of a location's spot is that location itself. -/
public theorem mem_spotRegs_spot {t : SelTarget} {ctx : SelCtx t.Reg} {dst : Lin.Loc t.Reg}
    {r : t.Reg} (hr : r ∈ t.spotRegs (ctx.spot dst)) : Lin.Loc.reg r = dst := by
  cases dst with
  | reg _ =>
    simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr
    exact congrArg _ hr
  | stack _ => simp [SelCtx.spot, spotRegs] at hr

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
  refine ⟨fun i n => ?_, fun n n' ne => ?_, fun i lt => ?_, by omega⟩
  · by_cases h : i < frame.saveSlots
    · have := Nat.mul_le_mul_left frame.wordBytes h
      rw [Nat.mul_add_one] at this
      simp only [Frame.saveOffset, Frame.spillOffset]
      exact .inl (by omega)
    · exact .inr (by omega)
  · rcases Nat.lt_or_gt_of_ne ne with h | h
    · have := Nat.mul_le_mul_left frame.wordBytes h
      rw [Nat.mul_add_one] at this
      simp only [Frame.spillOffset]
      exact .inl (by omega)
    · have := Nat.mul_le_mul_left frame.wordBytes h
      rw [Nat.mul_add_one] at this
      simp only [Frame.spillOffset]
      exact .inr (by omega)
  · have := Nat.mul_le_mul_left frame.wordBytes lt
    rw [Nat.mul_add_one] at this
    simp only [Frame.saveOffset, Frame.dataOffset, roundUp16]
    omega

/-- The frame of a function's selection context is its layout. -/
public theorem ctxOf_frame {t : SelTarget} (fn : Lin.Fn (Loc t.Reg)) :
    (t.kit.ctxOf fn).frame = t.frameOf fn :=
  rfl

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

/-- Inputs for running a scratch-free, word-apart parallel move. This is data. -/
private structure SpotsMovesCtx (t : SelTarget) where
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- frame byte size -/
  size : Nat
  /-- machine state before the moves -/
  state : t.State
  /-- spots whose values are known before the moves -/
  known : List (Spot t.Reg)
  /-- parallel moves to execute -/
  moves : List (Move (Spot t.Reg))
  /-- logical word store before the moves -/
  store : Spot t.Reg → BitVec t.wordBits
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

/-- Preconditions for running a scratch-free, word-apart parallel move. This is proof-only
evidence. -/
private structure SpotsMovesReq (t : SelTarget) (c : SpotsMovesCtx t) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody c.base c.size c.state
  /-- destinations are distinct -/
  distinct : (c.moves.map (·.dst)).Nodup
  /-- no destination is the cycle-breaking temporary -/
  noTemp : ∀ m ∈ c.moves, m.dst ≠ .reg t.kit.temp
  /-- every source spot is known -/
  srcsKnown : ∀ m ∈ c.moves, ∀ s, m.src = .loc s → s ∈ c.known
  /-- every destination may be written -/
  dstOk : ∀ m ∈ c.moves, t.DstOk c.size m.dst
  /-- no named register is a scratch register -/
  regs : ∀ r, Spot.reg r ∈ c.moves.map (·.dst) ++ c.known → r ∉ t.kit.conv.scratch
  /-- every named slot is word-aligned and either in the frame or past it without wrapping -/
  slots :
    ∀ o,
      Spot.slot o ∈ c.moves.map (·.dst) ++ c.known →
        o % t.wordBytes = 0 ∧ (o + t.wordBytes ≤ c.size ∨ c.size ≤ o ∧ o < 2 ^ (t.wordBits - 1))
  /-- every known spot holds its word in `c.store` -/
  holds : ∀ s ∈ c.known, t.spotValue c.state s = some (c.store s)
  /-- `parallelMove` emits `c.code` -/
  hcode : t.kit.parallelMove t.kit.temp c.moves = .ok c.code

/-- Outcome of running a scratch-free, word-apart parallel move. This is proof-only evidence. -/
private structure SpotsMovesOut (t : SelTarget) (c : SpotsMovesCtx t) (final : t.State) : Prop where
  /-- the emitted code runs straight to `final` -/
  straight : t.Straight c.code c.state final
  /-- every destination holds its source word -/
  dsts : ∀ m ∈ c.moves, t.spotValue final m.dst = some (m.src.eval c.store)
  /-- only destinations and scratch registers were written -/
  writes : t.MovesWrite c.base (c.moves.map (·.dst)) c.state final

/-- Shared `parallelMove_runs` wrapper when destination and known spots are scratch-free and
word-apart. -/
private theorem spotsMoves_run {t : SelTarget} (moveLaws : t.MoveLaws) {c : SpotsMovesCtx t}
    (req : SpotsMovesReq t c) : ∃ final, SpotsMovesOut t c final := by
  let place : t.MoveSpots :=
    { base := c.base
      size := c.size
      known := c.known
      spots := .reg t.kit.temp :: (c.moves.map (·.dst) ++ c.known) }
  have ok : t.ParallelOk place c.moves :=
    { tempIn := List.mem_cons_self ..
      distinct := req.distinct
      noTemp := req.noTemp
      srcsKnown := req.srcsKnown }
  have start : t.MovesStart place c.moves c.state c.store :=
    { apart :=
        SpotsApart.of_words moveLaws.wordBits_eq req.body.noWrap
          (fun r hr =>
            (List.mem_cons.mp hr).elim (fun e => .inr (Spot.reg.inj e))
              (fun h => .inl (req.regs r h)))
          (fun o ho => (List.mem_cons.mp ho).elim (fun e => by cases e) (req.slots o))
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hm))
      dstOk := req.dstOk
      holds := req.holds
      body := req.body }
  obtain ⟨final, run, done⟩ :=
    parallelMove_runs moveLaws (c := ⟨place, c.moves, c.state, c.store, c.code⟩) ok start req.hcode
  exact ⟨final, run, done.dsts, done.writes⟩

/-- Inputs for a parallel move of operands into distinct allocatable registers. This is data. -/
public structure RegMovesCtx (t : SelTarget) where
  /-- selection context for the enclosing function -/
  ctx : SelCtx t.Reg
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- machine state before the moves -/
  state : t.State
  /-- destination registers -/
  dstRegs : List t.Reg
  /-- source operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- source values corresponding to `args` -/
  vals : List (BitVec t.wordBits)
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

/-- Preconditions for a parallel move of operands into distinct allocatable registers. This is
proof-only evidence. -/
public structure RegMovesReq (t : SelTarget) (c : t.RegMovesCtx) : Prop where
  /-- no allocatable register is a scratch register -/
  alloc : ∀ r ∈ t.kit.conv.allocatable, r ∉ t.kit.conv.scratch
  /-- the frame word size matches the target's -/
  hwb : c.ctx.frame.wordBytes = t.wordBytes
  /-- the state is in the body of the frame -/
  body : t.InBody c.base c.ctx.frame.stackBytes c.state
  /-- the destination registers are distinct -/
  nodup : c.dstRegs.Nodup
  /-- every destination register is allocatable -/
  dstAlloc : ∀ r ∈ c.dstRegs, r ∈ t.kit.conv.allocatable
  /-- every source operand is accepted by selection -/
  argsOk : ∀ arg ∈ c.args, t.OperandOk c.ctx.frame arg
  /-- there is one value per source operand -/
  len : c.args.length = c.vals.length
  /-- each source operand holds its corresponding value in `c.state` -/
  held :
    ∀ i (h : i < c.args.length) (h' : i < c.vals.length),
      t.srcValue c.state (c.ctx.src c.args[i]) = some c.vals[i]
  /-- `parallelMove` emits `c.code` -/
  hcode : t.kit.parallelMove t.kit.temp (regMoves c.dstRegs (c.args.map c.ctx.src)) = .ok c.code

/-- Outcome of a parallel move of operands into distinct allocatable registers. This is proof-only
evidence. -/
public structure RegMovesOut (t : SelTarget) (c : t.RegMovesCtx) (next : t.State) : Prop where
  /-- the code runs straight from `c.state` to `next` -/
  straight : t.Straight c.code c.state next
  /-- each destination register holds its source operand's word -/
  regsHeld :
    ∀ i (h : i < c.dstRegs.length) (h' : i < c.vals.length),
      t.regs next c.dstRegs[i] = some c.vals[i]
  /-- only destination and scratch registers were written, and no memory -/
  writes :
    ∃ regs, t.Writes regs [] c.state next ∧ ∀ r ∈ regs, r ∈ c.dstRegs ∨ r ∈ t.kit.conv.scratch

/-- Every register or slot spot named by `regMoves` or its source operands is scratch-free and
word-aligned inside the frame. -/
private theorem regMoves_spots_ok {t : SelTarget} {c : t.RegMovesCtx} (req : t.RegMovesReq c) :
    let known : List (Spot t.Reg) :=
      c.args.flatMap fun
        | .loc l => [c.ctx.spot l]
        | .imm _ => []
    (∀ r,
        Spot.reg r ∈ (regMoves c.dstRegs (c.args.map c.ctx.src)).map (·.dst) ++ known →
          r ∉ t.kit.conv.scratch) ∧
      (∀ o,
        Spot.slot o ∈ (regMoves c.dstRegs (c.args.map c.ctx.src)).map (·.dst) ++ known →
          o % t.wordBytes = 0 ∧
            (o + t.wordBytes ≤ c.ctx.frame.stackBytes ∨
              c.ctx.frame.stackBytes ≤ o ∧ o < 2 ^ (t.wordBits - 1))) := by
  intro known
  have knownLoc : ∀ s ∈ known, ∃ l, Lin.Operand.loc l ∈ c.args ∧ s = c.ctx.spot l := by
    intro s hs
    obtain ⟨arg, harg, hs⟩ := List.mem_flatMap.mp hs
    rcases arg with l | _ <;> simp at hs
    exact ⟨l, harg, hs⟩
  have dataLe := dataOffset_le c.ctx.frame
  refine ⟨fun r hr => ?_, fun o ho => ?_⟩
  · rcases List.mem_append.mp hr with h | h
    · obtain ⟨_, hm, e⟩ := List.mem_map.mp h
      obtain ⟨i, _, rfl⟩ := mem_regMoves.mp hm
      cases e
      exact req.alloc _ (req.dstAlloc _ (List.getElem_mem i.isLt))
    · obtain ⟨l, hl, e⟩ := knownLoc _ h
      cases l with
      | reg _ =>
        cases e
        exact req.alloc _ (req.argsOk _ hl)
      | stack _ => cases e
  · rcases List.mem_append.mp ho with h | h
    · obtain ⟨_, hm, e⟩ := List.mem_map.mp h
      obtain ⟨_, _, rfl⟩ := mem_regMoves.mp hm
      cases e
    · obtain ⟨l, hl, e⟩ := knownLoc _ h
      cases l with
      | reg _ => cases e
      | stack n =>
        cases e
        have hbelow : c.ctx.frame.spillOffset n + t.wordBytes ≤ c.ctx.frame.dataOffset := by
          rw [← req.hwb]
          exact c.ctx.frame.spill_below_data n (req.argsOk _ hl)
        exact ⟨spillOffset_mod t c.ctx.frame req.hwb n, .inl (by omega)⟩

/-- A register-move request yields the `SpotsMovesReq` needed by `spotsMoves_run`. -/
private theorem regMoves_spotsReq {t : SelTarget} (moveLaws : t.MoveLaws) {c : t.RegMovesCtx}
    (req : t.RegMovesReq c) :
    SpotsMovesReq t
      { base := c.base
        size := c.ctx.frame.stackBytes
        state := c.state
        known :=
          c.args.flatMap fun
            | .loc l => [c.ctx.spot l]
            | .imm _ => []
        moves := regMoves c.dstRegs (c.args.map c.ctx.src)
        store := fun s => (t.spotValue c.state s).getD 0
        code := c.code } := by
  let known : List (Spot t.Reg) :=
    c.args.flatMap fun
      | .loc l => [c.ctx.spot l]
      | .imm _ => []
  have knownLoc : ∀ s ∈ known, ∃ l, Lin.Operand.loc l ∈ c.args ∧ s = c.ctx.spot l := by
    intro s hs
    obtain ⟨arg, harg, hs⟩ := List.mem_flatMap.mp hs
    rcases arg with l | _ <;> simp at hs
    exact ⟨l, harg, hs⟩
  obtain ⟨regsOk, slotsOk⟩ := regMoves_spots_ok req
  refine
    { body := req.body
      distinct := regMoves_nodup req.nodup _
      noTemp := fun m hm e => by
        obtain ⟨i, _, e'⟩ := mem_regMoves.mp hm
        rw [e'] at e
        have hreg := Spot.reg.inj e
        have hmem : c.dstRegs[i.1] ∈ c.dstRegs := List.getElem_mem i.isLt
        rw [hreg] at hmem
        exact req.alloc _ (req.dstAlloc _ hmem) moveLaws.temp_scratch
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, h', rfl⟩ := mem_regMoves.mp hm
        simp only [List.getElem_map] at hs
        have hi : i.1 < c.args.length := by simpa using h'
        cases hv : c.args[i.1] with
        | loc l =>
          simp only [hv, SelCtx.src, Lin.Operand.loc.injEq] at hs
          subst hs
          have hmem : Lin.Operand.loc l ∈ c.args := by
            rw [← hv]
            exact List.getElem_mem hi
          exact List.mem_flatMap.mpr ⟨_, hmem, List.mem_singleton_self _⟩
        | imm _ => simp [hv, SelCtx.src] at hs
      dstOk := fun m hm => by
        obtain ⟨i, _, rfl⟩ := mem_regMoves.mp hm
        exact .inl (req.dstAlloc _ (List.getElem_mem i.isLt))
      regs := regsOk
      slots := slotsOk
      holds := fun s hs => by
        obtain ⟨l, hl, e⟩ := knownLoc s hs
        obtain ⟨i, hi, e'⟩ := List.getElem_of_mem hl
        have hlen := req.len
        have hval := req.held i hi (by omega)
        simp only [e', SelCtx.src, srcValue] at hval
        simp [e, hval]
      hcode := req.hcode }

/-- A parallel move of operands into distinct allocatable registers runs straight, leaving each
register holding its operand's word and writing no memory and only those registers or scratch
registers. -/
public theorem regMoves_run {t : SelTarget} (moveLaws : t.MoveLaws) {c : t.RegMovesCtx}
    (req : t.RegMovesReq c) : ∃ next, t.RegMovesOut c next := by
  obtain ⟨next, out⟩ := spotsMoves_run moveLaws (regMoves_spotsReq moveLaws req)
  obtain ⟨regs, writes, which⟩ := out.writes
  refine
    ⟨next, out.straight, fun i h h' => ?_, regs, ?_, fun r hr =>
      (which r hr).imp_left mem_regMoves_spotRegs⟩
  · have hi : i < c.args.length := by
      rw [req.len]
      exact h'
    have hdst := out.dsts _ (regMoves_mem h (by simpa [req.len] using h'))
    simp only [List.getElem_map] at hdst
    rwa [eval_store (req.held i hi h')] at hdst
  · refine writes.mono (fun _ h => h) fun w hw => ?_
    simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨_, hmEntry, hw⟩ := hw
    obtain ⟨m, hm, rfl⟩ := hmEntry
    obtain ⟨_, _, rfl⟩ := mem_regMoves.mp hm
    simp [spotWords] at hw

/-- Inputs for a parallel move into distinct accepted spots of a function. This is data. -/
public structure SpotMovesCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- frame base stack pointer -/
  base : BitVec t.wordBits
  /-- machine state before the moves -/
  state : t.State
  /-- destination locations in `fn` -/
  dsts : List (Loc t.Reg)
  /-- spots whose values are known before the moves -/
  known : List (Spot t.Reg)
  /-- parallel moves to execute -/
  moves : List (Move (Spot t.Reg))
  /-- logical word store before the moves -/
  store : Spot t.Reg → BitVec t.wordBits
  /-- instructions emitted by `parallelMove` -/
  code : List t.Instr

/-- Preconditions for a parallel move into distinct accepted spots of a function. This is
proof-only evidence. -/
public structure SpotMovesReq (t : SelTarget) (c : t.SpotMovesCtx) : Prop where
  /-- the state is in the body of the frame -/
  body : t.InBody c.base (t.frameOf c.fn).stackBytes c.state
  /-- every destination location is accepted by selection -/
  dstsOk : ∀ l ∈ c.dsts, t.kit.locOk c.fn l = true
  /-- the destination spots are distinct -/
  distinct : (c.dsts.map (t.kit.ctxOf c.fn).spot).Nodup
  /-- every known register spot is allocatable -/
  knownRegs : ∀ r, Spot.reg r ∈ c.known → r ∈ t.kit.conv.allocatable
  /-- every known slot spot is word-aligned and in the private area or past the frame -/
  knownSlots :
    ∀ o,
      Spot.slot o ∈ c.known →
        o % t.wordBytes = 0 ∧
          (o + t.wordBytes ≤ (t.frameOf c.fn).dataOffset ∨
            (t.frameOf c.fn).stackBytes ≤ o ∧ o < 2 ^ (t.wordBits - 1))
  /-- the moves write the destination spots -/
  dstsEq : c.moves.map (·.dst) = c.dsts.map (t.kit.ctxOf c.fn).spot
  /-- every source spot is known -/
  srcsKnown : ∀ m ∈ c.moves, ∀ s, m.src = .loc s → s ∈ c.known
  /-- every known spot holds its word in `c.store` -/
  holds : ∀ s ∈ c.known, t.spotValue c.state s = some (c.store s)
  /-- `parallelMove` emits `c.code` -/
  hcode : t.kit.parallelMove t.kit.temp c.moves = .ok c.code

/-- Outcome of a parallel move into distinct accepted spots. This is proof-only evidence. -/
public structure SpotMovesOut (t : SelTarget) (c : t.SpotMovesCtx) (final : t.State) : Prop where
  /-- the emitted code runs straight to `final` -/
  straight : t.Straight c.code c.state final
  /-- every move destination holds its evaluated source word -/
  dstsHeld : ∀ m ∈ c.moves, t.spotValue final m.dst = some (m.src.eval c.store)
  /-- only the destination spots and scratch registers were written -/
  writes : t.MovesWrite c.base (c.dsts.map (t.kit.ctxOf c.fn).spot) c.state final

/-- A spot-move request yields the `SpotsMovesReq` needed by `spotsMoves_run`. -/
private theorem spotMoves_spotsReq {t : SelTarget} (laws : t.Laws) {c : t.SpotMovesCtx}
    (req : t.SpotMovesReq c) :
    SpotsMovesReq t
      ⟨c.base, (t.frameOf c.fn).stackBytes, c.state, c.known, c.moves, c.store, c.code⟩ := by
  have dstLoc :
    ∀ d ∈ c.moves.map (·.dst),
      ∃ loc ∈ c.dsts, t.kit.locOk c.fn loc = true ∧ d = (t.kit.ctxOf c.fn).spot loc := by
    intro d hd
    rw [req.dstsEq] at hd
    obtain ⟨loc, hl, e⟩ := List.mem_map.mp hd
    exact ⟨loc, hl, req.dstsOk loc hl, e.symm⟩
  have dataLe := dataOffset_le (t.frameOf c.fn)
  exact
    { body := req.body
      distinct := by
        rw [req.dstsEq]
        exact req.distinct
      noTemp := fun m hm e => by
        obtain ⟨loc, hl, hloc⟩ := dstLoc _ (List.mem_map_of_mem hm)
        rw [hloc.2] at e
        cases loc with
        | reg _ =>
          cases e
          exact ((locOk_spot laws hloc.1).2.1 _ rfl).1 laws.temp_scratch
        | stack _ => cases e
      srcsKnown := req.srcsKnown
      dstOk := fun m hm => by
        obtain ⟨loc, _, hloc⟩ := dstLoc _ (List.mem_map_of_mem hm)
        rw [hloc.2]
        exact (locOk_spot laws hloc.1).1
      regs := fun r hr => by
        rcases List.mem_append.mp hr with h | h
        · obtain ⟨loc, _, hloc⟩ := dstLoc _ h
          cases loc with
          | reg _ =>
            cases hloc.2
            exact ((locOk_spot laws hloc.1).2.1 _ rfl).1
          | stack _ => cases hloc.2
        · exact (laws.allocatable_ok _ (req.knownRegs _ h)).2
      slots := fun o ho => by
        rcases List.mem_append.mp ho with h | h
        · obtain ⟨loc, _, hloc⟩ := dstLoc _ h
          cases loc with
          | reg _ => cases hloc.2
          | stack n =>
            cases hloc.2
            have hbelow := ((locOk_spot laws hloc.1).2.2 n rfl).2
            have hmod := spillOffset_mod t (t.frameOf c.fn) laws.frameConv_wordBytes n
            refine ⟨?_, .inl ?_⟩
            · simpa only [ctxOf_frame] using hmod
            · simp only [ctxOf_frame]
              omega
        · obtain ⟨h8, h'⟩ := req.knownSlots o h
          exact
            ⟨h8,
              h'.imp_left fun h'' => by
                dsimp only
                omega⟩
      holds := req.holds
      hcode := req.hcode }

/-- A parallel move into distinct accepted spots runs straight, leaving each destination holding
its source's word and writing only the destinations' spots and scratch registers. -/
public theorem spotMoves_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.SpotMovesCtx} (req : t.SpotMovesReq c) : ∃ final, t.SpotMovesOut c final := by
  obtain ⟨final, out⟩ := spotsMoves_run (laws.moveLaws patterns) (spotMoves_spotsReq laws req)
  refine ⟨final, out.straight, out.dsts, ?_⟩
  rw [← req.dstsEq]
  exact out.writes

end SelTarget

end Millipede.Backend
