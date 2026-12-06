module

public import Millipede.Target.X64.Patterns

/-!
# The parallel move is correct

`parallelMoveGo` orders a set of moves into a sequence. `parallelMoveGo_correct` proves that the
sequence, run one move after another on a store of words at spots, leaves every destination
holding the word its source held before the first move, and leaves every other spot except the
temporary register as it was. The store is abstract: a function from spots to words, which the
machine's registers and stack words implement when no two memory spots overlap.

The proof is by induction on the rounds. A move none of whose sources is its destination can be
made first, because no pending source changes. Breaking a cycle copies one destination to the
temporary and redirects its readers there, which changes no pending source's word.
-/

@[expose] public section

namespace Millipede.X64

/-- The word a source denotes in a store of words at spots. -/
def Src.eval (store : Spot → BitVec 64) : Src → BitVec 64
  | .loc spot => store spot
  | .imm value => BitVec.ofNat 64 value

/-- The store after one move. -/
def Move.exec (store : Spot → BitVec 64) (move : Move) : Spot → BitVec 64 :=
  fun spot => if spot = move.dst then move.src.eval store else store spot

/-- The store after a sequence of moves, made in order. -/
def execMoves (store : Spot → BitVec 64) (moves : List Move) : Spot → BitVec 64 :=
  moves.foldl Move.exec store

theorem Src.reads_iff (spot : Spot) (src : Src) : src.reads spot = true ↔ src = .loc spot := by
  cases src <;> simp [Src.reads]

/-- A source that does not read a spot denotes the same word after the spot is written. -/
theorem Src.eval_set (store : Spot → BitVec 64) (spot : Spot) (value : BitVec 64) (src : Src)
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
structure MovesDone (temp : Reg) (store : Spot → BitVec 64) (moves : List Move)
    (final : Spot → BitVec 64) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ move ∈ moves, final move.dst = move.src.eval store
  /-- every other spot but the temporary keeps its word -/
  others : ∀ spot, spot ∉ moves.map (·.dst) → spot ≠ .reg temp → final spot = store spot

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

theorem pickFree_spec {moves : List Move} {picked : Picked} (h : pickFree moves = some picked) :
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
theorem parallelMoveGo_correct (temp : Reg) :
    ∀ (fuel : Nat) (moves seq : List Move) (store : Spot → BitVec 64),
      (moves.map (·.dst)).Nodup → (∀ move ∈ moves, move.dst ≠ .reg temp) →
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
          (first :: others).map (Move.redirect first.dst (.reg temp)) = redirected at ran
        cases hgo : parallelMoveGo temp fuel redirected with
        | error _ => rw [hgo] at ran; simp [Functor.map, Except.map] at ran
        | ok tail =>
          rw [hgo] at ran
          simp only [Functor.map, Except.map, Except.ok.injEq] at ran
          subst ran
          let copy : Move := { dst := .reg temp, src := .loc first.dst }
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
            have hr : Move.redirect first.dst (.reg temp) m ∈ redirected :=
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
              have notTempRead : m.src.reads (.reg temp) = false := readsTemp m hm
              exact Src.eval_set store _ _ _ notTempRead
          · simp only [execMoves, List.foldl_cons] at done ⊢
            rw [done.others spot (dstsSame ▸ notDst) notTemp]
            simp [Move.exec, copy, notTemp]

/-- What `parallelMove` returns is the code of a sequence of moves that achieves at once every
move whose source is not its own destination. -/
theorem parallelMove_correct (temp scratch : Reg) (moves : List Move) (code : List Instr)
    (store : Spot → BitVec 64) (ran : parallelMove temp scratch moves = .ok code) :
    ∃ seq : List Move, code = movesCode scratch seq ∧
      MovesDone temp store (moves.filter fun move => !move.src.reads move.dst)
        (execMoves store seq) := by
  simp only [parallelMove] at ran
  split at ran
  · simp at ran
  · rename_i distinct
    split at ran
    · simp at ran
    · rename_i noScratch
      split at ran
      · simp at ran
      · cases hgo : parallelMoveGo temp _ (moves.filter fun move => !move.src.reads move.dst) with
        | error _ => rw [hgo] at ran; simp [Functor.map, Except.map] at ran
        | ok seq =>
          rw [hgo] at ran
          simp only [Functor.map, Except.map, Except.ok.injEq] at ran
          refine ⟨seq, ran.symm, parallelMoveGo_correct temp _ _ seq store ?_ ?_ hgo⟩
          · exact allDistinct_nodup (by simpa using distinct)
          · intro move hm same
            simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at noScratch
            have := noScratch move hm
            simp [same, Spot.isReg] at this

end Millipede.X64
