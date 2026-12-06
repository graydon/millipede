module

public import Millipede.Backend.Asm
public import Millipede.Compile.LinSyntax

/-!
# Parallel moves

Calls, system calls, returns and a function's entry move several words at once, from the places
the Lin code keeps them to the places the calling convention wants them, or back. A selector
orders such a set of moves into a sequence that reads every source before it is overwritten, and
it does so with `parallelMoveGo`, which works over the target's spots, the places a word can live
while the selected code runs, such as a register or a word of the frame.

`parallelMoveGo_correct` proves that the sequence, run one move after another on a store of
words at spots, leaves every destination holding the word its source held before the first move,
and leaves every other spot except the temporary as it was. The store is abstract, a function
from spots to words, which the machine's registers and stack words implement when no two memory
spots overlap. The proof is by induction on the rounds. A move none of whose sources is its
destination can be made first, because no pending source changes. Breaking a cycle copies one
destination to the temporary and redirects its readers there, which changes no pending source's
word.
-/

@[expose] public section

namespace Millipede.Backend

/-- A source of a word: a spot of type `S`, or an immediate taken modulo `2^64`. -/
abbrev Src (S : Type) := Lin.Operand S

/-- One move of a word from a source to a spot. This is data. -/
structure Move (S : Type) where
  /-- the spot written -/
  dst : S
  /-- the word read -/
  src : Src S
  deriving DecidableEq, Repr, Inhabited

variable {S : Type} [DecidableEq S]

/-- Whether a source reads a spot. -/
def Src.reads (spot : S) : Src S → Bool
  | .loc s => s == spot
  | .imm _ => false

/-- Replace each read of `old` by a read of `new`. -/
def Move.redirect (old new : S) (move : Move S) : Move S :=
  if move.src.reads old then { move with src := .loc new } else move

/-- A move none of whose other moves reads its destination, and the other moves. This is
data. -/
structure Picked (S : Type) where
  /-- the move that can be made now -/
  move : Move S
  /-- the moves still to make -/
  rest : List (Move S)

/-- Find a move whose destination no move reads, which can therefore be made first. -/
def pickFree (moves : List (Move S)) : Option (Picked S) :=
  (moves.find? fun move => moves.all fun other => !other.src.reads move.dst).map fun move =>
    { move, rest := moves.filter (·.dst != move.dst) }

/-- Order a set of moves whose destinations are distinct into a sequence that reads every source
before it is overwritten. While some move's destination is read by no other move, it is made
next. When none is, the remaining moves form cycles, and the destination of one of them is
copied to `temp` and read from there; that copy is refused when a pending move still reads
`temp`, which cannot happen because each cycle unwinds completely before the next is broken.
`fuel` bounds the rounds, and two per move suffice. -/
def parallelMoveGo (temp : S) : Nat → List (Move S) → Except String (List (Move S))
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
        else ({ dst := temp, src := .loc move.dst } :: ·) <$>
          parallelMoveGo temp fuel (moves.map (Move.redirect move.dst temp))

/-! ## Correctness -/

/-- The word a source denotes in a store of words at spots. -/
def Src.eval (store : S → BitVec 64) : Src S → BitVec 64
  | .loc spot => store spot
  | .imm value => BitVec.ofNat 64 value

/-- The store after one move. -/
def Move.exec (store : S → BitVec 64) (move : Move S) : S → BitVec 64 :=
  fun spot => if spot = move.dst then move.src.eval store else store spot

/-- The store after a sequence of moves, made in order. -/
def execMoves (store : S → BitVec 64) (moves : List (Move S)) : S → BitVec 64 :=
  moves.foldl Move.exec store

theorem Src.reads_iff (spot : S) (src : Src S) : src.reads spot = true ↔ src = .loc spot := by
  cases src <;> simp [Src.reads]

/-- A source that does not read a spot denotes the same word after the spot is written. -/
theorem Src.eval_set (store : S → BitVec 64) (spot : S) (value : BitVec 64) (src : Src S)
    (h : src.reads spot = false) :
    src.eval (fun s => if s = spot then value else store s) = src.eval store := by
  cases src with
  | loc s =>
    have : s ≠ spot := fun e => by subst e; simp [Src.reads] at h
    simp [Src.eval, this]
  | imm _ => rfl

/-- What a sequence of moves achieves for a set of moves: every destination holds its source's
word in the store before, and every other spot but `temp` keeps its word. This is proof-only
evidence. -/
structure MovesDone (temp : S) (store : S → BitVec 64) (moves : List (Move S))
    (final : S → BitVec 64) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ move ∈ moves, final move.dst = move.src.eval store
  /-- every other spot but the temporary keeps its word -/
  others : ∀ spot, spot ∉ moves.map (·.dst) → spot ≠ temp → final spot = store spot

/-- Two members of a list with the same image under a map whose images are distinct are equal. -/
theorem nodup_map_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: rest, distinct, a, b, ha, hb, same => by
    rw [List.map_cons, List.nodup_cons] at distinct
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (same ▸ List.mem_map_of_mem hb) distinct.1
    · exact absurd (same.symm ▸ List.mem_map_of_mem ha) distinct.1
    · exact nodup_map_inj distinct.2 ha hb same

/-- `allDistinct` decides that a list has no repeated element. -/
theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa using h.1, allDistinct_nodup h.2⟩

theorem pickFree_spec {moves : List (Move S)} {picked : Picked S} (h : pickFree moves = some picked) :
    picked.move ∈ moves ∧ (∀ other ∈ moves, other.src.reads picked.move.dst = false) ∧
      picked.rest = moves.filter (·.dst != picked.move.dst) := by
  simp only [pickFree, Option.map_eq_some_iff] at h
  obtain ⟨move, found, rfl⟩ := h
  have mem := List.mem_of_find?_eq_some found
  have free := List.find?_some found
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at free
  exact ⟨mem, free, rfl⟩

/-- **The parallel move is correct.** When `parallelMoveGo` orders moves with distinct
destinations, none of which is `temp`, into a sequence, running the sequence achieves the moves
at once. -/
theorem parallelMoveGo_correct (temp : S) :
    ∀ (fuel : Nat) (moves seq : List (Move S)) (store : S → BitVec 64),
      (moves.map (·.dst)).Nodup → (∀ move ∈ moves, move.dst ≠ temp) →
      parallelMoveGo temp fuel moves = .ok seq →
      MovesDone temp store moves (execMoves store seq) := by
  intro fuel
  induction fuel with
  | zero =>
    intro moves seq store _ _ ran
    cases moves with
    | nil => simp [parallelMoveGo] at ran; subst ran; exact ⟨by simp, fun _ _ _ => rfl⟩
    | cons _ _ => simp [parallelMoveGo] at ran
  | succ fuel ih =>
    intro moves seq store distinct noTemp ran
    cases moves with
    | nil => simp [parallelMoveGo] at ran; subst ran; exact ⟨by simp, fun _ _ _ => rfl⟩
    | cons first others =>
    simp only [parallelMoveGo] at ran
    split at ran
    · -- a free move goes first; the rest see the same sources
      rename_i picked hpick
      obtain ⟨mem, free, rest⟩ := pickFree_spec hpick
      cases hgo : parallelMoveGo temp fuel picked.rest with
      | error _ => simp [hgo, Functor.map, Except.map] at ran
      | ok tail =>
        simp only [hgo, Functor.map, Except.map, Except.ok.injEq] at ran
        subst ran
        have restSub : (picked.rest.map (·.dst)).Sublist ((first :: others).map (·.dst)) := by
          rw [rest]; exact (List.filter_sublist).map _
        have done := ih picked.rest tail (picked.move.exec store) (distinct.sublist restSub)
          (fun m hm => noTemp m (by rw [rest] at hm; exact (List.mem_filter.mp hm).1)) hgo
        have notInRest : picked.move.dst ∉ picked.rest.map (·.dst) := by
          rw [rest]; simp
        refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
        · simp only [execMoves, List.foldl_cons] at done ⊢
          by_cases same : m.dst = picked.move.dst
          · have eq : m = picked.move := nodup_map_inj distinct hm mem same
            subst eq
            rw [done.others _ notInRest (noTemp _ mem)]
            simp [Move.exec]
          · have inRest : m ∈ picked.rest := by rw [rest]; simp [hm, same]
            rw [done.dsts m inRest]
            exact Src.eval_set store _ _ _ (free m hm)
        · simp only [execMoves, List.foldl_cons] at done ⊢
          have notRest : spot ∉ picked.rest.map (·.dst) := fun h => notDst (restSub.subset h)
          rw [done.others spot notRest notTemp]
          have : spot ≠ picked.move.dst := fun e => notDst (e ▸ List.mem_map_of_mem mem)
          simp [Move.exec, this]
    · -- every destination is read: copy one to the temporary and read it from there
      split at ran
      · simp at ran
      · rename_i readsTemp
        simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at readsTemp
        generalize redirectedDef :
          (first :: others).map (Move.redirect first.dst temp) = redirected at ran
        cases hgo : parallelMoveGo temp fuel redirected with
        | error _ => rw [hgo] at ran; simp [Functor.map, Except.map] at ran
        | ok tail =>
          rw [hgo] at ran
          simp only [Functor.map, Except.map, Except.ok.injEq] at ran
          subst ran
          let copy : Move S := { dst := temp, src := .loc first.dst }
          have dstsSame : redirected.map (·.dst) = (first :: others).map (·.dst) := by
            simp only [← redirectedDef, List.map_map]
            congr 1; funext m; simp only [Function.comp, Move.redirect]; split <;> rfl
          have done := ih redirected tail (copy.exec store) (dstsSame ▸ distinct)
            (fun m hm => by
              simp only [← redirectedDef, List.mem_map] at hm
              obtain ⟨orig, horig, rfl⟩ := hm
              simp only [Move.redirect]; split <;> exact noTemp orig horig) hgo
          refine ⟨fun m hm => ?_, fun spot notDst notTemp => ?_⟩
          · simp only [execMoves, List.foldl_cons] at done ⊢
            have hr : Move.redirect first.dst temp m ∈ redirected :=
              redirectedDef ▸ List.mem_map_of_mem hm
            have := done.dsts _ hr
            simp only [Move.redirect] at this ⊢
            split at this
            · rename_i reads
              rw [this]
              have := (Src.reads_iff _ _).mp reads
              rw [this]; simp [Src.eval, Move.exec, copy]
            · rename_i reads
              rw [this]
              have notTempRead : m.src.reads temp = false := readsTemp m hm
              exact Src.eval_set store _ _ _ notTempRead
          · simp only [execMoves, List.foldl_cons] at done ⊢
            rw [done.others spot (dstsSame ▸ notDst) notTemp]
            simp [Move.exec, copy, notTemp]

/-- Every spot a move of the sequence reads is in `known` or written by an earlier move. -/
def SpotsKnown (known : List S) : List (Move S) → Prop
  | [] => True
  | move :: rest => (∀ s, move.src = .loc s → s ∈ known) ∧ SpotsKnown (move.dst :: known) rest

/-- What the ordered moves read and write: every spot a move reads is known or written by an
earlier move, every destination is one of the moves' or the temporary, and every move's
destination is written. -/
theorem parallelMoveGo_reads (temp : S) :
    ∀ (fuel : Nat) (moves seq : List (Move S)) (known : List S),
      parallelMoveGo temp fuel moves = .ok seq →
      (∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ known) →
      SpotsKnown known seq ∧ (∀ m ∈ seq, m.dst ∈ moves.map (·.dst) ∨ m.dst = temp) ∧
        (∀ m ∈ moves, m.dst ∈ seq.map (·.dst)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro moves seq known ran _
    cases moves with
    | nil => simp [parallelMoveGo] at ran; subst ran; simp [SpotsKnown]
    | cons _ _ => simp [parallelMoveGo] at ran
  | succ fuel ih =>
    intro moves seq known ran srcsKnown
    cases moves with
    | nil => simp [parallelMoveGo] at ran; subst ran; simp [SpotsKnown]
    | cons first others =>
    simp only [parallelMoveGo] at ran
    split at ran
    · -- a free move goes first
      rename_i picked hpick
      obtain ⟨mem, -, rest⟩ := pickFree_spec hpick
      cases hgo : parallelMoveGo temp fuel picked.rest with
      | error _ => simp [hgo, Functor.map, Except.map] at ran
      | ok tail =>
        simp only [hgo, Functor.map, Except.map, Except.ok.injEq] at ran
        subst ran
        have restIn : ∀ m ∈ picked.rest, m ∈ first :: others := by
          intro m hm; rw [rest] at hm; exact (List.mem_filter.mp hm).1
        obtain ⟨knownTail, dstsTail, writtenTail⟩ := ih picked.rest tail (picked.move.dst :: known)
          hgo (fun m hm s hs => List.mem_cons_of_mem _ (srcsKnown m (restIn m hm) s hs))
        refine ⟨⟨srcsKnown _ mem, knownTail⟩, fun m hm => ?_, fun m hm => ?_⟩
        · simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact .inl (List.mem_map_of_mem mem)
          · rcases dstsTail m hm with h | h
            · simp only [List.mem_map] at h
              obtain ⟨m', hm', e⟩ := h
              exact .inl (e ▸ List.mem_map_of_mem (restIn m' hm'))
            · exact .inr h
        · by_cases same : m.dst = picked.move.dst
          · simp [same]
          · have : m ∈ picked.rest := by rw [rest]; simp [hm, same]
            exact List.mem_cons_of_mem _ (writtenTail m this)
    · -- a cycle: copy one destination to the temporary, which is then known
      rename_i hnone
      split at ran
      · simp at ran
      · generalize redirectedDef :
          (first :: others).map (Move.redirect first.dst temp) = redirected at ran
        cases hgo : parallelMoveGo temp fuel redirected with
        | error _ => rw [hgo] at ran; simp [Functor.map, Except.map] at ran
        | ok tail =>
          rw [hgo] at ran
          simp only [Functor.map, Except.map, Except.ok.injEq] at ran
          subst ran
          -- the first destination is read by some move, so it is known
          have firstKnown : first.dst ∈ known := by
            simp only [pickFree, Option.map_eq_none_iff, List.find?_eq_none] at hnone
            have := hnone first (by simp)
            obtain ⟨other, hother, reads⟩ : ∃ other ∈ first :: others,
                other.src.reads first.dst = true := by
              simp only [List.all_cons, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                not_and] at this ⊢
              by_cases self : first.src.reads first.dst = true
              · exact ⟨first, by simp, self⟩
              · have := this (by simpa using self)
                apply Classical.byContradiction
                intro none
                exact this fun x hx => by
                  cases h : Src.reads first.dst x.src
                  · rfl
                  · exact absurd ⟨x, by simp [hx], h⟩ none
            exact srcsKnown other hother _ ((Src.reads_iff _ _).mp (by simpa using reads))
          obtain ⟨knownTail, dstsTail, writtenTail⟩ := ih redirected tail (temp :: known) hgo
            (fun m hm s hs => by
              rw [← redirectedDef] at hm
              simp only [List.mem_map] at hm
              obtain ⟨orig, horig, rfl⟩ := hm
              simp only [Move.redirect] at hs
              split at hs
              · cases hs; simp
              · exact List.mem_cons_of_mem _ (srcsKnown orig horig s hs))
          have dstsSame : redirected.map (·.dst) = (first :: others).map (·.dst) := by
            simp only [← redirectedDef, List.map_map]
            congr 1; funext m; simp only [Function.comp, Move.redirect]; split <;> rfl
          refine ⟨⟨fun s hs => by cases hs; exact firstKnown, knownTail⟩, fun m hm => ?_,
            fun m hm => ?_⟩
          · simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact .inr rfl
            · rw [← dstsSame]; exact dstsTail m hm
          · have hr : Move.redirect first.dst temp m ∈ redirected :=
              redirectedDef ▸ List.mem_map_of_mem hm
            have := writtenTail _ hr
            simp only [Move.redirect] at this
            split at this <;> exact List.mem_cons_of_mem _ this

end Millipede.Backend
