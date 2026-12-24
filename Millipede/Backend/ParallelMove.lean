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
@[expose] public def Src.reads (spot : S) : Src S → Bool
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
@[expose] public def Src.eval {wordBits : Nat} (store : S → BitVec wordBits) : Src S → BitVec wordBits
  | .loc spot => store spot
  | .imm value => BitVec.ofNat wordBits value

/-- The store after one move. -/
@[expose] public def Move.exec {wordBits : Nat} (store : S → BitVec wordBits) (move : Move S) :
    S → BitVec wordBits := fun spot => if spot = move.dst then move.src.eval store else store spot

/-- The store after a sequence of moves, made in order. -/
@[expose] public def execMoves {wordBits : Nat} (store : S → BitVec wordBits) (moves : List (Move S)) :
    S → BitVec wordBits :=
  moves.foldl Move.exec store

public theorem Src.reads_iff (spot : S) (src : Src S) : src.reads spot = true ↔ src = .loc spot := by
  cases src <;> simp [Src.reads]

/-- A source that does not read a spot denotes the same word after the spot is written. -/
private theorem Src.eval_set {wordBits : Nat} (store : S → BitVec wordBits) (spot : S)
    (value : BitVec wordBits) (src : Src S) (h : src.reads spot = false) :
    src.eval (fun s => if s = spot then value else store s) = src.eval store := by
  cases src with
  | loc s =>
    simp only [Src.eval]
    exact ite_eq_right_iff.mpr fun he => absurd (he ▸ h) (by simp [Src.reads])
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

@[simp]
private theorem Move.redirect_dst (old new : S) (move : Move S) :
    (move.redirect old new).dst = move.dst := by
  unfold Move.redirect; split <;> rfl

/-- One round of `parallelMoveGo` on a nonempty set of moves: a free move goes first, or, when
every destination is read and no move reads `temp`, a copy of the first destination to `temp`
goes first and the moves read it from there. -/
public theorem parallelMoveGo_succ {temp : S} {fuel : Nat} {first : Move S} {others seq : List (Move S)}
    (ran : parallelMoveGo temp (fuel + 1) (first :: others) = .ok seq) :
    (∃ picked tail,
        pickFree (first :: others) = some picked ∧
          parallelMoveGo temp fuel picked.rest = .ok tail ∧ seq = picked.move :: tail) ∨
      (pickFree (first :: others) = none ∧
        (∀ m ∈ first :: others, m.src.reads temp = false) ∧
        ∃ tail,
          parallelMoveGo temp fuel ((first :: others).map (Move.redirect first.dst temp)) =
              .ok tail ∧
            seq = { dst := temp, src := .loc first.dst } :: tail) := by
  simp only [parallelMoveGo] at ran
  split at ran
  · rename_i picked hpick
    cases hgo : parallelMoveGo temp fuel picked.rest with
    | error _ => simp [Functor.map, Except.map, hgo] at ran
    | ok tail =>
      simp only [Functor.map, Except.map, hgo, Except.ok.injEq] at ran
      exact .inl ⟨picked, tail, hpick, hgo, ran.symm⟩
  · split at ran
    · cases ran
    · rename_i noTemp
      simp only [Functor.map, Except.map] at ran
      cases hgo :
        parallelMoveGo temp fuel ((first :: others).map (Move.redirect first.dst temp)) with
      | error _ =>
        rw [hgo] at ran; cases ran
      | ok tail =>
        rw [hgo] at ran; cases ran
        simp only [Bool.not_eq_true, List.any_eq_false] at noTemp
        exact .inr ⟨‹_›, noTemp, tail, rfl, rfl⟩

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

/-- **The parallel move is correct.** When `parallelMoveGo` orders moves with distinct destinations,
none of which is `temp`, into a sequence, running the sequence achieves the moves at once. -/
public theorem parallelMoveGo_correct {wordBits : Nat} (temp : S) :
    ∀ (fuel : Nat) (moves seq : List (Move S)) (store : S → BitVec wordBits),
      (moves.map (·.dst)).Nodup →
        (∀ move ∈ moves, move.dst ≠ temp) →
        parallelMoveGo temp fuel moves = .ok seq → MovesDone temp store moves (execMoves store seq)
  | 0, [], _, _, _, _, ran | _ + 1, [], _, _, _, _, ran => by
    simp [parallelMoveGo] at ran; subst ran; exact ⟨by simp, fun _ _ _ => rfl⟩
  | 0, _ :: _, _, _, _, _, ran => by cases ran
  | fuel + 1, first :: others, seq, store, distinct, noTemp, ran => by
    rcases parallelMoveGo_succ ran with ⟨picked, tail, hpick, hgo, rfl⟩ |
      ⟨-, readsTemp, tail, hgo, rfl⟩
    · obtain ⟨mem, free, rest⟩ := pickFree_spec hpick
      have restSub : (picked.rest.map (·.dst)).Sublist ((first :: others).map (·.dst)) :=
        rest ▸ List.filter_sublist.map _
      have done :=
        parallelMoveGo_correct temp fuel picked.rest tail (picked.move.exec store)
          (distinct.sublist restSub)
          (fun m hm =>
            noTemp m
              (by
                rw [rest] at hm; exact (List.mem_filter.mp hm).1))
          hgo
      have notInRest : picked.move.dst ∉ picked.rest.map (·.dst) := by
        rw [rest]; simp
      simp only [execMoves, List.foldl_cons] at done ⊢
      refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
      · by_cases same : m.dst = picked.move.dst
        · obtain rfl : m = picked.move := nodup_map_inj distinct hm mem same
          rw [done.others _ notInRest (noTemp _ mem)]; simp [Move.exec]
        · rw [done.dsts m
              (by
                rw [rest]; simp [hm, same])]
          exact Src.eval_set store _ _ _ (free m hm)
      · rw [done.others spot (fun h => notDst (restSub.subset h)) notTemp]
        have : spot ≠ picked.move.dst := fun e => notDst (e ▸ List.mem_map_of_mem mem)
        simp [Move.exec, this]
    · have done :=
        parallelMoveGo_correct temp fuel _ tail
          (Move.exec store { dst := temp, src := .loc first.dst })
          (by simpa [Function.comp_def] using distinct)
          (fun m hm => by
            simp only [List.mem_map] at hm; obtain ⟨o, ho, rfl⟩ := hm; simpa using noTemp o ho)
          hgo
      simp only [execMoves, List.foldl_cons] at done ⊢
      refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
      · have := done.dsts _ (List.mem_map_of_mem (f := Move.redirect first.dst temp) hm)
        simp only [Move.redirect] at this
        split at this
        · rename_i reads
          rw [this, (Src.reads_iff _ _).mp reads]; simp [Src.eval, Move.exec]
        · rw [this]; exact Src.eval_set store _ _ _ (readsTemp m hm)
      · rw [done.others spot (by simpa [Function.comp_def] using notDst) notTemp]
        simp [Move.exec, notTemp]

/-- Every spot a move of the sequence reads is in `known` or written by an earlier move. -/
@[expose] public def SpotsKnown (known : List S) : List (Move S) → Prop
  | [] => True
  | move :: rest => (∀ s, move.src = .loc s → s ∈ known) ∧ SpotsKnown (move.dst :: known) rest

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
    simp [parallelMoveGo] at ran; subst ran; simp [SpotsKnown]
  | 0, _ :: _, _, _, ran, _ => by cases ran
  | fuel + 1, first :: others, seq, known, ran, srcsKnown => by
    rcases parallelMoveGo_succ ran with ⟨picked, tail, hpick, hgo, rfl⟩ | ⟨hnone, -, tail, hgo, rfl⟩
    · obtain ⟨mem, -, rest⟩ := pickFree_spec hpick
      have restIn : ∀ m ∈ picked.rest, m ∈ first :: others := fun m hm => by
        rw [rest] at hm; exact (List.mem_filter.mp hm).1
      obtain ⟨knownTail, dstsTail, writtenTail⟩ :=
        parallelMoveGo_reads temp fuel picked.rest tail (picked.move.dst :: known) hgo
          (fun m hm s hs => List.mem_cons_of_mem _ (srcsKnown m (restIn m hm) s hs))
      refine ⟨⟨srcsKnown _ mem, knownTail⟩, fun m hm => ?_, fun m hm => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inl (List.mem_map_of_mem mem)
        · rcases dstsTail m hm with h | h
          · obtain ⟨m', hm', e⟩ := List.mem_map.mp h
            exact .inl (e ▸ List.mem_map_of_mem (restIn m' hm'))
          · exact .inr h
      · by_cases same : m.dst = picked.move.dst
        · simp [same]
        · exact
            List.mem_cons_of_mem _
              (writtenTail m
                (by
                  rw [rest]; simp [hm, same]))
    · have firstKnown : first.dst ∈ known := by
        simp only [pickFree, Option.map_eq_none_iff, List.find?_eq_none, List.all_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true, Classical.not_forall] at hnone
        obtain ⟨other, hother, reads⟩ := hnone first (by simp)
        exact srcsKnown other hother _ ((Src.reads_iff _ _).mp (by simpa using reads))
      obtain ⟨knownTail, dstsTail, writtenTail⟩ :=
        parallelMoveGo_reads temp fuel _ tail (temp :: known) hgo fun m hm s hs => by
          obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hm
          simp only [Move.redirect] at hs
          split at hs
          · cases hs; simp
          · exact List.mem_cons_of_mem _ (srcsKnown orig horig s hs)
      refine
        ⟨⟨fun s hs => by
            cases hs; exact firstKnown, knownTail⟩,
          fun m hm => ?_, fun m hm => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr rfl
        · simpa [Function.comp_def] using dstsTail m hm
      · have := writtenTail _ (List.mem_map_of_mem (f := Move.redirect first.dst temp) hm)
        simp only [List.map_cons, List.mem_cons]; exact .inr (by simpa using this)

end Millipede.Backend
