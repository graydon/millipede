module

public import Millipede.Backend.Asm
public import Millipede.Compile.LinSyntax

/-!
# Parallel moves

Calls, returns and a function's entry move several words at once. `parallelMoveGo` orders such a
set of moves into a sequence that reads every source before it is overwritten, and
`parallelMoveGo_correct` proves that the sequence leaves every destination holding its source's
earlier word and every other spot but the temporary as it was, by induction on the rounds.
-/

namespace Millipede.Backend

/-- A source of a word: a spot of type `S`, or an immediate taken modulo `2^64`. -/
public abbrev Src (S : Type) :=
  Lin.Operand S

/-- One move of a word from a source to a spot. This is data. -/
public structure Move (S : Type) where
  /-- the spot written -/
  dst : S
  /-- the word read -/
  src : Src S
  deriving DecidableEq, Repr, Inhabited

variable {S : Type} [DecidableEq S]

/-- Whether a source reads a spot. -/
@[expose]
public def Src.reads (spot : S) : Src S → Bool
  | .loc s => s == spot
  | .imm _ => false

/-- Replace each read of `old` by a read of `new`. -/
public def Move.redirect (old new : S) (move : Move S) : Move S :=
  if move.src.reads old then { move with src := .loc new } else move

/-- A move none of whose other moves reads its destination, and the other moves. This is data. -/
public structure Picked (S : Type) where
  /-- the move that can be made now -/
  move : Move S
  /-- the moves still to make -/
  rest : List (Move S)

/-- Find a move whose destination no move reads, which can therefore be made first. -/
public def pickFree (moves : List (Move S)) : Option (Picked S) :=
  (moves.find? fun move => moves.all fun other => !other.src.reads move.dst).map fun move =>
    { move, rest := moves.filter (·.dst != move.dst) }

/-- Order a set of moves whose destinations are distinct into a sequence that reads every source
before it is overwritten. A move whose destination no move reads goes next; when there is none,
the moves form cycles, and one destination is copied to `temp` and read from there, which is
refused if a pending move reads `temp`. `fuel` bounds the rounds; two per move suffice. -/
public def parallelMoveGo (temp : S) : Nat → List (Move S) → Except String (List (Move S))
  | _, [] => .ok []
  | 0, _ => .error "select: a parallel move did not finish"
  | fuel + 1, moves =>
    match pickFree moves with
    | some picked => (picked.move :: ·) <$> parallelMoveGo temp fuel picked.rest
    | none =>
      match moves with
      | [] => .ok []
      | move :: _ =>
        if moves.any (·.src.reads temp) then .error "select: a parallel move reads its temporary"
        else
          ({ dst := temp, src := .loc move.dst } :: ·) <$>
            parallelMoveGo temp fuel (moves.map (Move.redirect move.dst temp))

/-! ## Correctness -/

/-- The word a source denotes in a store of words at spots. -/
@[expose]
public def Src.eval {wordBits : Nat} (store : S → BitVec wordBits) : Src S → BitVec wordBits
  | .loc spot => store spot
  | .imm value => BitVec.ofNat wordBits value

/-- The store after one move. -/
@[expose]
public def Move.exec {wordBits : Nat} (store : S → BitVec wordBits) (move : Move S) :
    S → BitVec wordBits := fun spot => if spot = move.dst then move.src.eval store else store spot

/-- The store after a sequence of moves, made in order. -/
@[expose]
public def execMoves {wordBits : Nat} (store : S → BitVec wordBits) (moves : List (Move S)) :
    S → BitVec wordBits :=
  moves.foldl Move.exec store

/-- `Src.reads spot` holds if and only if the source reads location `spot`. -/
public theorem Src.reads_iff (spot : S) (src : Src S) :
    src.reads spot = true ↔ src = .loc spot := by cases src <;> simp [Src.reads]

/-- A source that does not read a spot denotes the same word after the spot is written. -/
private theorem Src.eval_set {wordBits : Nat} {store : S → BitVec wordBits} {spot : S}
    (value : BitVec wordBits) {src : Src S} (h : src.reads spot = false) :
    src.eval (fun s => if s = spot then value else store s) = src.eval store := by
  cases src with
  | loc s =>
    simp only [Src.eval]
    refine ite_eq_right_iff.mpr fun he => ?_
    subst he
    simp [Src.reads] at h
  | imm _ => rfl

/-- What a sequence of moves achieves for a set of moves: every destination holds its source's word
in the store before, and every other spot but `temp` keeps its word. This is proof-only evidence. -/
public structure MovesDone {wordBits : Nat} (temp : S) (store : S → BitVec wordBits)
    (moves : List (Move S)) (final : S → BitVec wordBits) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ move ∈ moves, final move.dst = move.src.eval store
  /-- every other spot but the temporary keeps its word -/
  others : ∀ spot, spot ∉ moves.map (·.dst) → spot ≠ temp → final spot = store spot

/-- Two members of a list with the same image under a map whose images are distinct are equal. -/
public theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: rest, distinct, a, b, ha, hb, same => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons] at distinct ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact False.elim (distinct.1 ⟨b, hb, same.symm⟩)
    · exact False.elim (distinct.1 ⟨a, ha, same⟩)
    · exact nodup_map_inj distinct.2 ha hb same

/-- `allDistinct` decides that a list has no repeated element. -/
public theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, allDistinct_nodup h.2⟩

/-- Redirecting a move's source preserves its destination. -/
@[simp]
private theorem Move.redirect_dst (old new : S) (move : Move S) :
    (move.redirect old new).dst = move.dst := by
  unfold Move.redirect
  split <;> rfl

/-- Evidence that one round of `parallelMoveGo` picked a free move whose destination no pending
move reads. This is proof-only evidence. -/
public structure FreeMoveStep (temp : S) (fuel : Nat) (moves seq : List (Move S))
    (picked : Picked S) (tail : List (Move S)) : Prop where
  /-- `pickFree` chose `picked` from the pending moves -/
  picked_eq : pickFree moves = some picked
  /-- the remaining moves ordered into `tail` -/
  tail_ok : parallelMoveGo temp fuel picked.rest = .ok tail
  /-- the output sequence begins with `picked.move` followed by `tail` -/
  seq_eq : seq = picked.move :: tail

/-- Evidence that one round of `parallelMoveGo` broke a cycle by copying the first move's
destination to `temp` and redirecting pending reads to `temp`. This is proof-only evidence. -/
public structure CycleMoveStep (temp : S) (fuel : Nat) (first : Move S)
    (others seq tail : List (Move S)) : Prop where
  /-- no pending move is free -/
  noFree : pickFree (first :: others) = none
  /-- no pending move already reads `temp` -/
  noReadTemp : ∀ m ∈ first :: others, m.src.reads temp = false
  /-- the redirected moves ordered into `tail` -/
  tail_ok :
    parallelMoveGo temp fuel ((first :: others).map (Move.redirect first.dst temp)) = .ok tail
  /-- the output sequence copies `first.dst` to `temp` and continues with `tail` -/
  seq_eq : seq = { dst := temp, src := .loc first.dst } :: tail

/-- One round of `parallelMoveGo` on a nonempty set of moves either emits a free move or breaks a
cycle by saving the first destination in `temp`. -/
public theorem parallelMoveGo_succ {temp : S} {fuel : Nat} {first : Move S}
    {others seq : List (Move S)}
    (ran : parallelMoveGo temp (fuel + 1) (first :: others) = .ok seq) :
    (∃ picked tail, FreeMoveStep temp fuel (first :: others) seq picked tail) ∨
      (∃ tail, CycleMoveStep temp fuel first others seq tail) := by
  simp only [parallelMoveGo] at ran
  split at ran
  · rename_i picked hpick
    cases hgo : parallelMoveGo temp fuel picked.rest with
    | error _ => simp [Functor.map, Except.map, hgo] at ran
    | ok tail =>
      simp only [Functor.map, Except.map, hgo, Except.ok.injEq] at ran
      exact .inl ⟨picked, tail, { picked_eq := hpick, tail_ok := hgo, seq_eq := ran.symm }⟩
  · split at ran
    · cases ran
    · rename_i noTemp
      simp only [Functor.map, Except.map] at ran
      cases hgo :
        parallelMoveGo temp fuel ((first :: others).map (Move.redirect first.dst temp)) with
      | error _ =>
        rw [hgo] at ran
        cases ran
      | ok tail =>
        rw [hgo] at ran
        cases ran
        simp only [Bool.not_eq_true, List.any_eq_false] at noTemp
        exact .inr ⟨tail, { noFree := ‹_›, noReadTemp := noTemp, tail_ok := hgo, seq_eq := rfl }⟩

/-- A move chosen by `pickFree` belongs to `moves`, has a destination unread by any pending move,
and leaves the remaining moves as `picked.rest`. -/
public theorem pickFree_spec {moves : List (Move S)} {picked : Picked S}
    (h : pickFree moves = some picked) :
    picked.move ∈ moves ∧
      (∀ other ∈ moves, other.src.reads picked.move.dst = false) ∧
      picked.rest = moves.filter (·.dst != picked.move.dst) := by
  simp only [pickFree, Option.map_eq_some_iff] at h
  obtain ⟨move, found, rfl⟩ := h
  have free := List.find?_some found
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at free
  exact ⟨List.mem_of_find?_eq_some found, free, rfl⟩

/-- Fixed parameters of a parallel move step: the temporary spot, pending moves, ordered tail, and
starting store. This is data. -/
private structure MoveStepCtx (S : Type) (wordBits : Nat) where
  /-- the temporary spot available for breaking cycles -/
  temp : S
  /-- the pending moves to realize -/
  moves : List (Move S)
  /-- the ordered tail produced for the remaining moves -/
  tail : List (Move S)
  /-- the store before the step -/
  store : S → BitVec wordBits

/-- Invariants on the pending moves of a parallel move step. This is proof-only evidence. -/
private structure MoveStepOk {wordBits : Nat} (ctx : MoveStepCtx S wordBits) : Prop where
  /-- the destinations of `ctx.moves` are pairwise distinct -/
  distinct : (ctx.moves.map (·.dst)).Nodup
  /-- no pending move writes to `ctx.temp` -/
  noTemp : ∀ move ∈ ctx.moves, move.dst ≠ ctx.temp

/-- Applying one free move before a valid tail achieves all moves at once. -/
private theorem movesDone_freeStep {wordBits : Nat} (ctx : MoveStepCtx S wordBits)
    (ok : MoveStepOk ctx) {picked : Picked S} (hpick : pickFree ctx.moves = some picked)
    (done :
      MovesDone ctx.temp (picked.move.exec ctx.store) picked.rest
        (execMoves (picked.move.exec ctx.store) ctx.tail)) :
    MovesDone ctx.temp ctx.store ctx.moves (execMoves ctx.store (picked.move :: ctx.tail)) := by
  obtain ⟨mem, free, rest⟩ := pickFree_spec hpick
  have restSub : (picked.rest.map (·.dst)).Sublist (ctx.moves.map (·.dst)) := by
    rw [rest]
    exact List.filter_sublist.map _
  have notInRest : picked.move.dst ∉ picked.rest.map (·.dst) := by
    rw [rest]
    simp
  simp only [execMoves, List.foldl_cons] at done ⊢
  refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
  · by_cases same : m.dst = picked.move.dst
    · obtain rfl : m = picked.move := nodup_map_inj ok.distinct hm mem same
      rw [done.others _ notInRest (ok.noTemp _ mem)]
      simp [Move.exec]
    · have inRest : m ∈ picked.rest := by
        rw [rest]
        simp [hm, same]
      rw [done.dsts m inRest]
      exact Src.eval_set _ (free m hm)
  · rw [done.others spot (fun h => notDst (restSub.subset h)) notTemp]
    have nePicked : spot ≠ picked.move.dst := by
      intro hEq
      rw [hEq] at notDst
      exact notDst (List.mem_map_of_mem mem)
    simp [Move.exec, nePicked]

/-- Saving `first.dst` into `ctx.temp` and running the redirected tail achieves all moves at
once. -/
private theorem movesDone_cycleStep {wordBits : Nat} (ctx : MoveStepCtx S wordBits) {first : Move S}
    (noReadTemp : ∀ m ∈ ctx.moves, m.src.reads ctx.temp = false)
    (done :
      MovesDone ctx.temp (Move.exec ctx.store { dst := ctx.temp, src := .loc first.dst })
        (ctx.moves.map (Move.redirect first.dst ctx.temp))
        (execMoves (Move.exec ctx.store { dst := ctx.temp, src := .loc first.dst }) ctx.tail)) :
    MovesDone ctx.temp ctx.store ctx.moves
      (execMoves ctx.store ({ dst := ctx.temp, src := .loc first.dst } :: ctx.tail)) := by
  simp only [execMoves, List.foldl_cons] at done ⊢
  refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
  · have hDst := done.dsts _ (List.mem_map_of_mem (f := Move.redirect first.dst ctx.temp) hm)
    simp only [Move.redirect] at hDst
    split at hDst
    · rename_i reads
      rw [hDst, (Src.reads_iff _ _).mp reads]
      simp [Src.eval, Move.exec]
    · rw [hDst]
      exact Src.eval_set _ (noReadTemp m hm)
  · rw [done.others spot (by simpa [Function.comp_def] using notDst) notTemp]
    simp [Move.exec, notTemp]

/-- When `parallelMoveGo` orders moves with distinct destinations, none of which is `temp`, into a
sequence, running the sequence achieves all moves at once. -/
public theorem parallelMoveGo_correct {wordBits : Nat} (temp : S) :
    ∀ (fuel : Nat) (moves seq : List (Move S)) (store : S → BitVec wordBits),
      (moves.map (·.dst)).Nodup →
        (∀ move ∈ moves, move.dst ≠ temp) →
        parallelMoveGo temp fuel moves = .ok seq → MovesDone temp store moves (execMoves store seq)
  | 0, [], _, _, _, _, ran | _ + 1, [], _, _, _, _, ran => by
    simp only [parallelMoveGo, Except.ok.injEq] at ran
    subst ran
    exact ⟨by simp, fun _ _ _ => rfl⟩
  | 0, _ :: _, _, _, _, _, ran => by cases ran
  | fuel + 1, first :: others, seq, store, distinct, noTemp, ran => by
    rcases parallelMoveGo_succ ran with ⟨picked, tail, step⟩ | ⟨tail, step⟩
    · -- A free move goes first and the remaining moves run from the updated store.
      rw [step.seq_eq]
      obtain ⟨-, -, rest⟩ := pickFree_spec step.picked_eq
      have restSub : (picked.rest.map (·.dst)).Sublist ((first :: others).map (·.dst)) := by
        rw [rest]
        exact List.filter_sublist.map _
      have restNoTemp : ∀ m ∈ picked.rest, m.dst ≠ temp := fun m hm => by
        rw [rest] at hm
        exact noTemp m (List.mem_filter.mp hm).1
      have done :=
        parallelMoveGo_correct temp fuel picked.rest tail (picked.move.exec store)
          (distinct.sublist restSub) restNoTemp step.tail_ok
      exact
        movesDone_freeStep ⟨temp, first :: others, tail, store⟩ ⟨distinct, noTemp⟩ step.picked_eq
          done
    · -- Every destination is read, so save `first.dst` into `temp` and redirect reads.
      rw [step.seq_eq]
      have redNoTemp :
        ∀ m ∈ (first :: others).map (Move.redirect first.dst temp), m.dst ≠ temp := by
        intro m hm
        simp only [List.mem_map] at hm
        obtain ⟨o, ho, rfl⟩ := hm
        simpa using noTemp o ho
      have done :=
        parallelMoveGo_correct temp fuel _ tail
          (Move.exec store { dst := temp, src := .loc first.dst })
          (by simpa [Function.comp_def] using distinct) redNoTemp step.tail_ok
      exact movesDone_cycleStep ⟨temp, first :: others, tail, store⟩ step.noReadTemp done

/-- Every spot a move of the sequence reads is in `known` or written by an earlier move. -/
@[expose]
public def SpotsKnown (known : List S) : List (Move S) → Prop
  | [] => True
  | move :: rest => (∀ s, move.src = .loc s → s ∈ known) ∧ SpotsKnown (move.dst :: known) rest

/-- When no pending move is free, the first move's destination is read by some pending move and
therefore belongs to `known`. -/
private theorem firstDst_known_of_noFree {first : Move S} {others : List (Move S)} {known : List S}
    (hnone : pickFree (first :: others) = none)
    (srcsKnown : ∀ m ∈ first :: others, ∀ s, m.src = .loc s → s ∈ known) : first.dst ∈ known := by
  simp only [pickFree, Option.map_eq_none_iff, List.find?_eq_none, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, Classical.not_forall] at hnone
  obtain ⟨other, hother, reads⟩ := hnone first (by simp)
  exact srcsKnown other hother _ ((Src.reads_iff _ _).mp (by simpa using reads))

/-- What the ordered moves read and write: every spot a move reads is known or written by an
earlier move, every destination is one of the moves' or the temporary, and every move's
destination is written. -/
public theorem parallelMoveGo_reads (temp : S) :
    ∀ (fuel : Nat) (moves seq : List (Move S)) (known : List S),
      parallelMoveGo temp fuel moves = .ok seq →
        (∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ known) →
        SpotsKnown known seq ∧
          (∀ m ∈ seq, m.dst ∈ moves.map (·.dst) ∨ m.dst = temp) ∧
          (∀ m ∈ moves, m.dst ∈ seq.map (·.dst))
  | 0, [], _, _, ran, _ | _ + 1, [], _, _, ran, _ => by
    simp only [parallelMoveGo, Except.ok.injEq] at ran
    subst ran
    simp [SpotsKnown]
  | 0, _ :: _, _, _, ran, _ => by cases ran
  | fuel + 1, first :: others, seq, known, ran, srcsKnown => by
    rcases parallelMoveGo_succ ran with ⟨picked, tail, step⟩ | ⟨tail, step⟩
    · -- A free move goes first; its destination becomes known for the tail.
      rw [step.seq_eq]
      obtain ⟨mem, -, rest⟩ := pickFree_spec step.picked_eq
      have restIn : ∀ m ∈ picked.rest, m ∈ first :: others := fun m hm => by
        rw [rest] at hm
        exact (List.mem_filter.mp hm).1
      obtain ⟨knownTail, dstsTail, writtenTail⟩ :=
        parallelMoveGo_reads temp fuel picked.rest tail (picked.move.dst :: known) step.tail_ok
          (fun m hm s hs => List.mem_cons_of_mem _ (srcsKnown m (restIn m hm) s hs))
      refine ⟨⟨srcsKnown _ mem, knownTail⟩, fun m hm => ?_, fun m hm => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl (List.mem_map_of_mem mem)
        · rcases dstsTail m hm with h | h
          · obtain ⟨m', hm', hEq⟩ := List.mem_map.mp h
            rw [← hEq]
            exact .inl (List.mem_map_of_mem (restIn m' hm'))
          · exact .inr h
      · by_cases same : m.dst = picked.move.dst
        · simp [same]
        · have inRest : m ∈ picked.rest := by
            rw [rest]
            simp [hm, same]
          exact List.mem_cons_of_mem _ (writtenTail m inRest)
    · -- Saving `first.dst` into `temp` reads a known spot and makes `temp` known for the tail.
      rw [step.seq_eq]
      have firstKnown := firstDst_known_of_noFree step.noFree srcsKnown
      have redKnown :
        ∀ m ∈ (first :: others).map (Move.redirect first.dst temp),
          ∀ s, m.src = .loc s → s ∈ temp :: known := by
        intro m hm s hs
        obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hm
        simp only [Move.redirect] at hs
        split at hs
        · cases hs
          simp
        · exact List.mem_cons_of_mem _ (srcsKnown orig horig s hs)
      obtain ⟨knownTail, dstsTail, writtenTail⟩ :=
        parallelMoveGo_reads temp fuel _ tail (temp :: known) step.tail_ok redKnown
      have copyKnown : ∀ s, Lin.Operand.loc first.dst = .loc s → s ∈ known := by
        intro s hs
        cases hs
        exact firstKnown
      refine ⟨⟨copyKnown, knownTail⟩, fun m hm => ?_, fun m hm => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr rfl
        · simpa [Function.comp_def] using dstsTail m hm
      · have hWritten := writtenTail _ (List.mem_map_of_mem (f := Move.redirect first.dst temp) hm)
        simp only [List.map_cons, List.mem_cons]
        exact .inr (by simpa using hWritten)

end Millipede.Backend
