module

public import Millipede.Backend.SelPattern

/-!
# Parallel moves on the machine

`parallelMove_runs` proves that the code `MoveKit.parallelMove` gives for moves between registers
and frame words leaves every destination holding its source's word from before the moves, and
writes nothing but the destinations and scratch registers. It rests on `parallelMoveGo_correct`
and on `movesCode_runs`, which runs the moves one at a time with `Patterns.moveTo_runs`.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

/-- Where a set of moves happens: the frame and the spots the moves may name. This is data. -/
structure MoveSpots (t : SelTarget) where
  /-- the stack pointer, from which the words of the frame are addressed -/
  base : BitVec 64
  /-- the bytes of the frame from the stack pointer -/
  size : Nat
  /-- the spots the moves may name -/
  spots : List (Spot t.Reg)
  /-- the spots whose words are known before the moves -/
  known : List (Spot t.Reg)

/-- The spots a set of moves may name, laid out so a move writes no other. This is proof-only
evidence. -/
structure SpotsApart (t : SelTarget) (place : t.MoveSpots) : Prop where
  /-- no register is a scratch register but the temporary -/
  regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp
  /-- a frame word does not overlap a different word of the frame -/
  apart : ∀ o o', Spot.slot o ∈ place.spots → Spot.slot o' ∈ place.spots → o ≠ o' →
    o' + 8 ≤ place.size → (place.base + BitVec.ofNat 64 o).toNat + 8 ≤ place.base.toNat + o' ∨
      place.base.toNat + o' + 8 ≤ (place.base + BitVec.ofNat 64 o).toNat

/-- The state moves between spots of `place` start from. This is proof-only evidence. -/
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

/-- Spots are apart when their registers are not scratch registers but the temporary and their
frame words lie at multiples of eight, in the frame or past it below `2 ^ 63`. -/
theorem SpotsApart.of_words {t : SelTarget} {place : t.MoveSpots}
    (noWrap : place.base.toNat + place.size < 2 ^ 64)
    (regs : ∀ r, Spot.reg r ∈ place.spots → r ∉ t.kit.conv.scratch ∨ r = t.kit.temp)
    (slots : ∀ o, Spot.slot o ∈ place.spots →
      o % 8 = 0 ∧ (o + 8 ≤ place.size ∨ place.size ≤ o ∧ o < 2 ^ 63)) :
    t.SpotsApart place :=
  ⟨regs, fun o o' ho ho' ne _ => by
    have := slots o ho; have := slots o' ho'
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩

/-- What a run of moves writes: the destinations' words, and registers that are destinations or
scratch registers. -/
def MovesWrite (t : SelTarget) (base : BitVec 64) (dsts : List (Spot t.Reg)) (state final : t.State) :
    Prop :=
  ∃ regs, t.Writes regs (dsts.flatMap (t.spotWords base)) state final ∧
    ∀ r ∈ regs, r ∈ dsts.flatMap t.spotRegs ∨ r ∈ t.kit.conv.scratch

/-- What the moves need of a target's laws and patterns. This is proof-only evidence. -/
structure MoveLaws (t : SelTarget) : Prop where
  /-- a move runs -/
  moveTo_runs : t.MoveToRuns
  /-- the temporary and the register of moves into memory are distinct scratch registers -/
  temp_scratch : t.kit.temp ∈ t.kit.conv.scratch
  moveScratch_scratch : t.kit.moveScratch ∈ t.kit.conv.scratch
  temp_ne_moveScratch : t.kit.temp ≠ t.kit.moveScratch

/-- A target's laws and patterns give what the moves need. -/
theorem Laws.moveLaws {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) : t.MoveLaws :=
  ⟨patterns.moveTo_runs, laws.temp_scratch, laws.moveScratch_scratch, laws.temp_ne_moveScratch⟩

/-- A state in the body of a frame stays so across code that keeps the stack pointer. -/
theorem InBody.of_writes {t : SelTarget} {base : BitVec 64} {size : Nat} {state next : t.State}
    {regs : List t.Reg} {words : List Nat} (body : t.InBody base size state)
    (writes : t.Writes regs words state next) (sp : t.regs next t.sp = t.regs state t.sp) :
    t.InBody base size next :=
  ⟨sp.trans body.sp, body.aligned, by rw [(access_of_regions writes.regions _ _).2]; exact body.writable,
    body.noWrap, writes.defined body.defined⟩

/-- **One move runs as `Move.exec` says**, and every other spot of the set keeps its word. -/
theorem moveTo_kept {t : SelTarget} (moveLaws : t.MoveLaws) {place : t.MoveSpots}
    {moves : List (Move (Spot t.Reg))} {state : t.State} {store : Spot t.Reg → BitVec 64}
    (start : t.MovesStart place moves state store) {move : Move (Spot t.Reg)} (hmove : move ∈ moves)
    (srcKnown : ∀ s, move.src = .loc s → s ∈ place.known) :
    ∃ next, t.Straight (t.kit.moveTo move.dst move.src) state next ∧
      t.spotValue next move.dst = some (move.src.eval store) ∧
      (∀ s ∈ place.spots, s ≠ move.dst → t.spotValue next s = t.spotValue state s) ∧
      t.MovesWrite place.base [move.dst] state next := by
  have srcValue : t.srcValue state move.src = some (move.src.eval store) := by
    cases h : move.src with | loc s => exact start.holds s (srcKnown s h) | imm _ => rfl
  obtain ⟨next, straight, value, regs, writes, which⟩ := moveLaws.moveTo_runs place.base place.size
    state move.dst move.src _ start.body (start.dstOk move hmove)
    (fun r e hs => .inl ((start.apart.regs r (start.knownIn _ (srcKnown _ e))).resolve_left (· hs)))
    srcValue
  have sp := straight.sp
  refine ⟨next, straight, value, fun s hs ne => ?_, regs, by simpa using writes, fun r hr => ?_⟩
  · cases s with
    | reg r =>
      refine writes.regs r fun hr => ?_
      rcases which r hr with h | ⟨rfl, -⟩ | ⟨scratch, notTemp, -⟩
      · cases hd : move.dst <;> simp only [hd, spotRegs, List.mem_singleton, List.not_mem_nil] at h
        exact ne (hd ▸ h ▸ rfl)
      · exact (start.apart.regs _ hs).elim (· moveLaws.moveScratch_scratch)
          (fun e => moveLaws.temp_ne_moveScratch e.symm)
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
    · exact .inr moveLaws.moveScratch_scratch
    · exact .inr scratch

/-- Two runs of moves one after the other write what each writes. -/
theorem MovesWrite.trans {t : SelTarget} {base : BitVec 64} {first second : List (Spot t.Reg)}
    {state middle final : t.State} (one : t.MovesWrite base first state middle)
    (two : t.MovesWrite base second middle final) :
    t.MovesWrite base (first ++ second) state final := by
  obtain ⟨regs, writes, which⟩ := one
  obtain ⟨regs', writes', which'⟩ := two
  refine ⟨regs ++ regs', (writes.trans writes').mono (fun r h => h) (by simp), fun r hr => ?_⟩
  simp only [List.flatMap_append, List.mem_append] at hr ⊢
  exact hr.elim (fun h => (which r h).imp_left .inl) (fun h => (which' r h).imp_left .inr)

/-- **A sequence of moves runs as `execMoves` says**, each reading a spot that holds its word or
that an earlier move wrote, and writes nothing but the destinations and scratch registers. -/
theorem movesCode_runs {t : SelTarget} (moveLaws : t.MoveLaws) :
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
      moveTo_kept moveLaws start (List.mem_cons_self ..) srcKnown
    have dstIn := start.dstsIn move (List.mem_cons_self ..)
    obtain ⟨regs, writes, -⟩ := id writesFirst
    -- the rest, with the first destination known
    obtain ⟨final, runRest, holdsRest, writesRest⟩ :=
      movesCode_runs moveLaws { place with known := move.dst :: place.known } rest first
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
    · simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢
      rcases hs with hs | rfl | hs
      · exact .inl (.inr hs)
      · exact .inl (.inl rfl)
      · exact .inr hs
    · simpa using writesFirst.trans writesRest

/-- The code `parallelMove` gives is that of the moves `parallelMoveGo` orders from the moves
not of a spot to itself. -/
theorem parallelMove_seq {t : SelTarget} {moves : List (Move (Spot t.Reg))} {code : List t.Instr}
    (ran : t.kit.parallelMove t.kit.temp moves = .ok code) :
    ∃ seq, parallelMoveGo (.reg t.kit.temp)
        (2 * (moves.filter fun move => !move.src.reads move.dst).length + 1)
        (moves.filter fun move => !move.src.reads move.dst) = .ok seq ∧
      code = t.kit.movesCode seq := by
  unfold MoveKit.parallelMove at ran; dsimp only at ran
  split at ran; · cases ran
  split at ran; · cases ran
  split at ran; · cases ran
  simp only [Functor.map, Except.map] at ran
  cases h : parallelMoveGo (.reg t.kit.temp : Spot t.Reg) _ _ <;> rw [h] at ran
  · cases ran
  · cases ran; exact ⟨_, rfl, rfl⟩

/-- A set of moves that `parallelMove` makes at once. This is proof-only evidence. -/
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

/-- What a parallel move leaves. This is proof-only evidence. -/
structure ParallelDone (t : SelTarget) (place : t.MoveSpots) (moves : List (Move (Spot t.Reg)))
    (store : Spot t.Reg → BitVec 64) (state final : t.State) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ m ∈ moves, t.spotValue final m.dst = some (m.src.eval store)
  /-- every other known spot but the temporary holds its word -/
  others : ∀ s ∈ place.known, s ∉ moves.map (·.dst) → s ≠ .reg t.kit.temp →
    t.spotValue final s = some (store s)
  /-- only the destinations and scratch registers are written -/
  writes : t.MovesWrite place.base (moves.map (·.dst)) state final

/-- **The parallel move runs on the machine**, straight, and leaves the state `ParallelDone`
describes. -/
theorem parallelMove_runs {t : SelTarget} (moveLaws : t.MoveLaws)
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
  obtain ⟨final, run, holdsFinal, writes⟩ := movesCode_runs moveLaws place seq state store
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
          exact .inr (h ▸ moveLaws.temp_scratch)
      · exact .inr h

/-- The first components of a zip with a list without repeats have no repeats. -/
theorem nodup_zip_fst {α β : Type} : ∀ {l₁ : List α}, l₁.Nodup → ∀ (l₂ : List β),
    ((l₁.zip l₂).map Prod.fst).Nodup
  | [], _, _ | _ :: _, _, [] => by simp
  | _ :: _, h, _ :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => (List.nodup_cons.mp h).1 (by
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm; exact e ▸ (List.of_mem_zip hp).1),
      nodup_zip_fst (List.nodup_cons.mp h).2 l₂⟩

/-- A move of sources to registers moves the source of an index to the register of that index. -/
theorem mem_regMoves {R : Type} {regs : List R} {srcs : List (Src (Spot R))}
    {m : Move (Spot R)} : m ∈ regMoves regs srcs ↔
      ∃ i, ∃ (h : i < regs.length) (h' : i < srcs.length),
        m = { dst := .reg regs[i], src := srcs[i] } := by
  refine ⟨fun hm => ?_, fun ⟨i, h, h', e⟩ => e ▸ List.mem_map.mpr
    ⟨(regs[i], srcs[i]), List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩, rfl⟩⟩
  obtain ⟨_, hp, rfl⟩ := List.mem_map.mp hm
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
  simp only [List.getElem_zip] at e; simp only [List.length_zip, Nat.lt_min] at hi
  exact ⟨i, hi.1, hi.2, by rw [← e]⟩

/-- The destinations of moves to distinct registers are distinct. -/
theorem regMoves_nodup {R : Type} {regs : List R} (nodup : regs.Nodup)
    (srcs : List (Src (Spot R))) : ((regMoves regs srcs).map (·.dst)).Nodup := by
  rw [show (regMoves regs srcs).map (·.dst) = ((regs.zip srcs).map Prod.fst).map Spot.reg by
    simp [regMoves]]
  exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e)) (nodup_zip_fst nodup srcs)

/-- The move of the source of an index to the register of that index is among the moves. -/
theorem regMoves_mem {R : Type} (regs : List R) (srcs : List (Src (Spot R))) (i : Nat)
    (h : i < regs.length) (h' : i < srcs.length) :
    { dst := .reg regs[i], src := srcs[i] } ∈ regMoves regs srcs :=
  mem_regMoves.mpr ⟨i, h, h', rfl⟩

/-- A register written by moves to `regs` is one of `regs`. -/
theorem mem_regMoves_spotRegs {t : SelTarget} {regs : List t.Reg} {srcs : List (Src (Spot t.Reg))}
    {r : t.Reg} (hr : r ∈ ((regMoves regs srcs).map (·.dst)).flatMap t.spotRegs) :
    r ∈ regs := by
  obtain ⟨_, hd, hrm⟩ := List.mem_flatMap.mp hr; obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, hi, _, rfl⟩ := mem_regMoves.mp hm
  simp only [spotRegs, List.mem_singleton] at hrm; exact hrm ▸ List.getElem_mem hi

/-- A source that holds a word evaluates to it in the store of the state's words. -/
theorem eval_store {t : SelTarget} {state : t.State} {src : Src (Spot t.Reg)} {value : BitVec 64}
    (h : t.srcValue state src = some value) :
    src.eval (fun s => (t.spotValue state s).getD 0) = value := by
  cases src <;> first | exact congrArg (·.getD 0) h | exact Option.some.inj h

/-- A register in the spots of a location's spot is that location itself. -/
theorem mem_spotRegs_spot {t : SelTarget} {ctx : SelCtx t.Reg} {dst : Lin.Loc t.Reg} {r : t.Reg}
    (hr : r ∈ t.spotRegs (ctx.spot dst)) : Lin.Loc.reg r = dst := by
  cases dst with
  | reg _ => simp only [SelCtx.spot, spotRegs, List.mem_singleton] at hr; exact congrArg _ hr
  | stack _ => simp [SelCtx.spot, spotRegs] at hr

end SelTarget

end Millipede.Backend
