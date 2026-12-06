module

public import Millipede.Target.X64.SelMem
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Backend.LinStep

/-!
# Moves on the machine and the prologue

`selectEntry` proves that from an entry under the C convention, the prologue
of a selected function runs in `stepCode` to the first pattern, with `rsp` within the call's
stack before each instruction, and leaves a state that agrees with Lin's entry state.
`head_run` runs `push rbp`, `mov rbp, rsp`, the pushes of the saved registers with `pushes_run`,
and the reservation of the body. `params_run` runs the parameter moves, and `entry_agrees`
checks each part of `Agrees` against what the two runs leave.

The parameter moves rest on `parallelMove_runs`, which the call and return patterns use too: the
code `parallelMove` gives, for moves between registers and words of the frame addressed from
`rsp`, leaves every destination holding its source's word from before the first move, and writes
nothing but the destinations, the temporary and the scratch register. It rests on
`parallelMoveGo_correct`, on `parallelMoveGo_reads`, which says that the ordered moves read only
words already known, and on `movesCode_runs`, which runs the code of a sequence of moves one move
at a time with `moveTo_runs`.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-! ## Words of the frame -/

/-- The address of the word `[rsp + disp]` of `m` when `rsp` holds `rspValue`. -/
def wordAddr (rspValue : BitVec 64) (m : Mem) : Nat := (rspValue + BitVec.ofInt 64 m.disp).toNat

theorem addr_wordAddr {state : MachState} {rspValue : BitVec 64} {m : Mem}
    (held : state.regs .rsp = some rspValue) (base : m.base = .rsp) :
    state.addr m = some (wordAddr rspValue m) := by
  simp [MachState.addr, base, held, wordAddr]

/-- The spots a set of moves may name, as the frame lays them out: registers other than `rsp` and
the scratch register, and words addressed from `rsp` that are equal or do not overlap. This is
proof-only evidence. -/
structure SpotsApart (scratch : Reg) (rspValue : BitVec 64) (spots : List Spot) : Prop where
  /-- the scratch register is not `rsp` -/
  scratchNotRsp : scratch ≠ .rsp
  /-- no spot is `rsp` or the scratch register -/
  regs : ∀ r, Spot.reg r ∈ spots → r ≠ .rsp ∧ r ≠ scratch
  /-- every word is addressed from `rsp` -/
  base : ∀ m, Spot.mem m ∈ spots → m.base = .rsp
  /-- two different words do not overlap -/
  apart : ∀ m m', Spot.mem m ∈ spots → Spot.mem m' ∈ spots → m ≠ m' →
    wordAddr rspValue m + 8 ≤ wordAddr rspValue m' ∨ wordAddr rspValue m' + 8 ≤ wordAddr rspValue m

/-- Every spot of `spots` holds its word in `store`. -/
def SpotsHold (state : MachState) (store : Spot → BitVec 64) (spots : List Spot) : Prop :=
  ∀ spot ∈ spots, state.spotValue spot = some (store spot)

/-- The address of the word a spot names, if it names one. -/
def Spot.words (rspValue : BitVec 64) : Spot → List Nat
  | .reg _ => []
  | .mem m => [wordAddr rspValue m]

/-- The register a spot names, if it names one. -/
def Spot.regs : Spot → List Reg
  | .reg r => [r]
  | .mem _ => []

/-- Moves between spots of the set write neither `rsp` nor, through the scratch register, `rsp`. -/
theorem SpotsApart.rsp_not_written {scratch : Reg} {rspValue : BitVec 64} {spots dsts : List Spot}
    (apart : SpotsApart scratch rspValue spots) (dstsIn : ∀ d ∈ dsts, d ∈ spots) :
    Reg.rsp ∉ scratch :: dsts.flatMap Spot.regs := by
  simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
  refine ⟨apart.scratchNotRsp.symm, fun d hd hr => ?_⟩
  cases d with
  | reg r =>
    simp only [Spot.regs, List.mem_singleton] at hr
    exact (apart.regs _ (hr ▸ dstsIn _ hd)).1 rfl
  | mem _ => simp [Spot.regs] at hr

/-- A spot that straight-line code does not write keeps its word, when the code writes only
spots of a set whose words do not overlap, and the scratch register. -/
theorem Writes.spotValue_apart {scratch : Reg} {rspValue : BitVec 64} {dsts spots : List Spot}
    {state final : MachState}
    (writes : Writes (scratch :: dsts.flatMap Spot.regs) (dsts.flatMap (Spot.words rspValue))
      state final)
    (apart : SpotsApart scratch rspValue spots) (dstsIn : ∀ d ∈ dsts, d ∈ spots)
    (held : state.regs .rsp = some rspValue) (defined : ∀ a, state.undef a = false)
    (spot : Spot) (inSpots : spot ∈ spots) (notDst : spot ∉ dsts) :
    final.spotValue spot = state.spotValue spot := by
  have notRsp := apart.rsp_not_written dstsIn
  cases spot with
  | reg r =>
    refine writes.regs r ?_
    simp only [List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and]
    refine ⟨(apart.regs r inSpots).2, fun d hd hr => ?_⟩
    cases d with
    | reg r' =>
      simp only [Spot.regs, List.mem_singleton] at hr
      exact notDst (hr ▸ hd)
    | mem _ => simp [Spot.regs] at hr
  | mem m =>
    have base := apart.base m inSpots
    simp only [MachState.spotValue, MachState.load,
      addr_wordAddr ((writes.regs .rsp notRsp).trans held) base,
      addr_wordAddr held base, Option.bind_eq_bind, Option.bind_some]
    rw [MachState.loadAt_congr writes.regions (fun i lt => writes.bytes _ fun w hw => ?_)
      (fun i lt => by rw [defined, writes.defined defined])]
    simp only [List.mem_flatMap] at hw
    obtain ⟨d, hd, hw⟩ := hw
    cases d with
    | reg _ => simp [Spot.words] at hw
    | mem m' =>
      simp only [Spot.words, List.mem_singleton] at hw
      subst hw
      have ne : m ≠ m' := fun e => notDst (e ▸ hd)
      have := apart.apart m m' inSpots (dstsIn _ hd) ne
      omega

/-! ## One move -/

theorem writes_setReg (state : MachState) (r : Reg) (value rip : BitVec 64) :
    Writes [r] [] state { state.setReg r value with rip } :=
  ((Writes.setReg state r value).trans (Writes.rip _ rip)).mono (by simp) (by simp)

theorem writes_stored (state : MachState) (addr : Nat) (value rip : BitVec 64) :
    Writes [] [addr] state { state.stored 8 addr value with rip } :=
  ((Writes.stored state addr value).trans (Writes.rip _ rip)).mono (by simp) (by simp)

/-- `store64` of a register holding `value` to a word of the frame stores it there, and a load of
the word then reads it. -/
theorem store64_spot {state : MachState} {rspValue : BitVec 64} {m : Mem} {s : Reg}
    {value : BitVec 64} (held : state.regs .rsp = some rspValue) (base : m.base = .rsp)
    (writable : state.mem.writable (wordAddr rspValue m) 8 = true)
    (src : state.regs s = some value) (rip : BitVec 64) :
    execPlain state rip (.store64 m s) =
        some { state.stored 8 (wordAddr rspValue m) value with rip } ∧
      MachState.spotValue { state.stored 8 (wordAddr rspValue m) value with rip } (.mem m) =
        some value := by
  refine ⟨?_, ?_⟩
  · simp [execPlain, src, MachState.store, addr_wordAddr held base,
      MachState.storeAt_some value writable]
  · have held' : MachState.regs { state.stored 8 (wordAddr rspValue m) value with rip } .rsp =
        some rspValue := held
    simp only [MachState.spotValue, MachState.load, addr_wordAddr held' base,
      Option.bind_eq_bind, Option.bind_some]
    exact congrArg (·.bind id) (MachState.loadAt_stored_same8 state value writable) |>.trans rfl

/-- **One move runs as `Move.exec` says.** The code of a move between spots of a set laid out as
`SpotsApart` says, reading a spot that holds its word, leaves the source's word in the
destination and writes nothing but the destination and the scratch register. -/
theorem moveTo_runs {scratch : Reg} {rspValue : BitVec 64} {spots : List Spot}
    (apart : SpotsApart scratch rspValue spots) (move : Move) (dstIn : move.dst ∈ spots)
    (state : MachState) (store : Spot → BitVec 64)
    (dstWritable : ∀ m, move.dst = .mem m → state.mem.writable (wordAddr rspValue m) 8 = true)
    (srcHolds : ∀ s, move.src = .loc s → s ∈ spots ∧ state.spotValue s = some (store s))
    (held : state.regs .rsp = some rspValue) :
    ∃ final, execStraight (moveTo scratch move.dst move.src) state = some final ∧
      final.spotValue move.dst = some (move.src.eval store) ∧
      Writes (scratch :: move.dst.regs) (move.dst.words rspValue) state final := by
  obtain ⟨dst, src⟩ := move
  simp only at dstIn dstWritable srcHolds ⊢
  have scratchHeld : ∀ (value rip : BitVec 64),
      MachState.regs { state.setReg scratch value with rip } .rsp = some rspValue := by
    intro value rip; simp [MachState.setReg, apart.scratchNotRsp.symm, held]
  cases dst with
  | reg d =>
    have dNe := apart.regs d dstIn
    cases src with
    | imm value =>
      refine ⟨{ state.setReg d (BitVec.ofNat 64 (wordOf value)) with rip := state.rip }, ?_, ?_,
        (writes_setReg _ _ _ _).mono (by simp [Spot.regs]) (by simp)⟩
      · simp [moveTo, execStraight, execPlain]
      · have : BitVec.ofNat 64 (wordOf value) = BitVec.ofNat 64 value := by
          apply BitVec.eq_of_toNat_eq; simp [wordOf]
        simp [MachState.spotValue, MachState.setReg, Src.eval, this]
    | loc spot =>
      obtain ⟨-, srcValue⟩ := srcHolds spot rfl
      cases spot with
      | reg s =>
        by_cases same : d = s
        · subst same
          exact ⟨state, by simp [moveTo, execStraight], srcValue,
            (Writes.refl state).mono (by simp) (by simp)⟩
        · refine ⟨{ state.setReg d (store (.reg s)) with rip := state.rip }, ?_, ?_,
            (writes_setReg _ _ _ _).mono (by simp [Spot.regs]) (by simp)⟩
          · simp only [MachState.spotValue] at srcValue
            simp [moveTo, same, execStraight, execPlain, srcValue]
          · simp [MachState.spotValue, MachState.setReg, Src.eval]
      | mem m =>
        refine ⟨{ state.setReg d (store (.mem m)) with rip := state.rip }, ?_, ?_,
          (writes_setReg _ _ _ _).mono (by simp [Spot.regs]) (by simp)⟩
        · simp only [MachState.spotValue] at srcValue
          simp [moveTo, execStraight, execPlain, srcValue]
        · simp [MachState.spotValue, MachState.setReg, Src.eval]
  | mem m =>
    have base := apart.base m dstIn
    have writable := dstWritable m rfl
    -- a store of the scratch register after it is loaded
    have viaScratch : ∀ value : BitVec 64,
        let loaded : MachState := { state.setReg scratch value with rip := state.rip }
        execPlain loaded loaded.rip (.store64 m scratch) =
            some { loaded.stored 8 (wordAddr rspValue m) value with rip := state.rip } ∧
          MachState.spotValue { loaded.stored 8 (wordAddr rspValue m) value with rip := state.rip }
            (.mem m) = some value ∧
          Writes (scratch :: Spot.regs (.mem m)) (Spot.words rspValue (.mem m)) state
            { loaded.stored 8 (wordAddr rspValue m) value with rip := state.rip } := by
      intro value loaded
      obtain ⟨ran, value'⟩ := store64_spot (state := loaded) (scratchHeld value state.rip) base
        writable (s := scratch) (value := value) (by simp [loaded, MachState.setReg]) state.rip
      exact ⟨ran, value', ((writes_setReg state scratch value state.rip).trans
        (writes_stored loaded _ value state.rip)).mono (by simp [Spot.regs])
          (by simp [Spot.words])⟩
    cases src with
    | imm value =>
      obtain ⟨ran, value', writes⟩ := viaScratch (BitVec.ofNat 64 (wordOf value))
      refine ⟨_, ?_, ?_, writes⟩
      · simp only [moveTo, execStraight]
        rw [show execPlain state state.rip (.movRI scratch (wordOf value)) =
          some { state.setReg scratch (BitVec.ofNat 64 (wordOf value)) with rip := state.rip }
          from rfl, Option.bind_some, ran]
        rfl
      · rw [value']
        congr 1; apply BitVec.eq_of_toNat_eq; simp [wordOf, Src.eval]
    | loc spot =>
      obtain ⟨-, srcValue⟩ := srcHolds spot rfl
      cases spot with
      | reg s =>
        simp only [MachState.spotValue] at srcValue
        obtain ⟨ran, value'⟩ := store64_spot held base writable srcValue state.rip
        exact ⟨_, by simp [moveTo, execStraight, ran], value',
          (writes_stored _ _ _ _).mono (by simp) (by simp [Spot.words])⟩
      | mem m' =>
        by_cases same : m = m'
        · subst same
          exact ⟨state, by simp [moveTo, execStraight], srcValue,
            (Writes.refl state).mono (by simp) (by simp)⟩
        · obtain ⟨ran, value', writes⟩ := viaScratch (store (.mem m'))
          simp only [MachState.spotValue] at srcValue
          refine ⟨_, ?_, value', writes⟩
          simp only [moveTo, same, ite_false, execStraight]
          rw [show execPlain state state.rip (.load64 scratch m') =
            some { state.setReg scratch (store (.mem m')) with rip := state.rip }
            by simp [execPlain, srcValue], Option.bind_some, ran]
          rfl

/-! ## A sequence of moves -/

/-- Every spot a move of the sequence reads is in `known` or written by an earlier move. -/
def SpotsKnown (known : List Spot) : List Move → Prop
  | [] => True
  | move :: rest => (∀ s, move.src = .loc s → s ∈ known) ∧ SpotsKnown (move.dst :: known) rest

/-- Where a set of moves happens: the temporary that breaks a cycle of moves, the scratch register
a move through memory uses, `rsp`, the spots the moves may name and the spots whose words are
known before the moves. This is data. -/
structure MoveSpots where
  /-- the register that breaks a cycle of moves -/
  temp : Reg
  /-- the register a move from memory to memory or of an immediate to memory goes through -/
  scratch : Reg
  /-- the value of `rsp`, from which the words of the frame are addressed -/
  rsp : BitVec 64
  /-- the spots the moves may name -/
  spots : List Spot
  /-- the spots whose words are known before the moves -/
  known : List Spot

/-- The state moves between spots of `place` start from: the spots are laid out as `SpotsApart`
says and contain the known ones and the destinations, every destination in memory may be written,
every known spot holds its word in `store`, `rsp` holds `place.rsp` and every byte is defined.
This is proof-only evidence. -/
structure MovesStart (place : MoveSpots) (moves : List Move) (state : MachState)
    (store : Spot → BitVec 64) : Prop where
  /-- the spots are registers other than `rsp` and the scratch register, and words that do not
  overlap -/
  apart : SpotsApart place.scratch place.rsp place.spots
  /-- the known spots are among them -/
  knownIn : ∀ s ∈ place.known, s ∈ place.spots
  /-- so are the destinations -/
  dstsIn : ∀ m ∈ moves, m.dst ∈ place.spots
  /-- every destination in memory may be written -/
  writable : ∀ m ∈ moves, ∀ word, m.dst = .mem word →
    state.mem.writable (wordAddr place.rsp word) 8 = true
  /-- every known spot holds its word -/
  holds : SpotsHold state store place.known
  /-- `rsp` holds `place.rsp` -/
  held : state.regs .rsp = some place.rsp
  /-- every byte is defined -/
  defined : ∀ a, state.undef a = false

/-- **A sequence of moves runs as `execMoves` says.** The code of moves between spots laid out as
`SpotsApart` says, each reading a spot that holds its word or that an earlier move wrote, leaves
every such spot holding the word `execMoves` gives, and writes nothing but the destinations and
the scratch register. -/
theorem movesCode_runs (place : MoveSpots) :
    ∀ (seq : List Move) (state : MachState) (store : Spot → BitVec 64),
      MovesStart place seq state store → SpotsKnown place.known seq →
      ∃ final, execStraight (movesCode place.scratch seq) state = some final ∧
        SpotsHold final (execMoves store seq) (place.known ++ seq.map (·.dst)) ∧
        Writes (place.scratch :: (seq.map (·.dst)).flatMap Spot.regs)
          ((seq.map (·.dst)).flatMap (Spot.words place.rsp)) state final := by
  intro seq
  induction seq generalizing place with
  | nil =>
    intro state store start _
    exact ⟨state, rfl, by simpa [execMoves] using start.holds,
      (Writes.refl state).mono (by simp) (by simp)⟩
  | cons move rest ih =>
    intro state store start known'
    obtain ⟨srcKnown, restKnown⟩ := known'
    -- the first move
    obtain ⟨first, runFirst, valueFirst, writesFirst⟩ :=
      moveTo_runs start.apart move (start.dstsIn move (by simp)) state store
        (start.writable move (by simp))
        (fun s hs => ⟨start.knownIn s (srcKnown s hs), start.holds s (srcKnown s hs)⟩)
        start.held
    have firstIn : ∀ d ∈ [move.dst], d ∈ place.spots := by
      simpa using start.dstsIn move (by simp)
    have holdsFirst : SpotsHold first (move.exec store) (move.dst :: place.known) := by
      intro s hs
      by_cases same : s = move.dst
      · subst same; simpa [Move.exec] using valueFirst
      · have hs' : s ∈ place.known := by simpa [same] using hs
        rw [Writes.spotValue_apart (dsts := [move.dst]) (by simpa using writesFirst) start.apart
          firstIn start.held start.defined s (start.knownIn s hs') (by simpa using same),
          start.holds s hs']
        simp [Move.exec, same]
    have notRsp := start.apart.rsp_not_written firstIn
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at notRsp
    -- the rest, with the first destination known
    obtain ⟨final, runRest, holdsRest, writesRest⟩ :=
      ih { place with known := move.dst :: place.known } first (move.exec store)
        { apart := start.apart
          knownIn := fun s hs => by
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact start.dstsIn move (by simp)
            · exact start.knownIn s hs
          dstsIn := fun m hm => start.dstsIn m (by simp [hm])
          writable := fun m hm word hw => by
            rw [writable_of_regions writesFirst.regions]
            exact start.writable m (by simp [hm]) word hw
          holds := holdsFirst
          held := (writesFirst.regs .rsp notRsp).trans start.held
          defined := writesFirst.defined start.defined }
        restKnown
    refine ⟨final, ?_, ?_, ?_⟩
    · simp only [movesCode, List.flatMap_cons, execStraight_append] at runRest ⊢
      rw [runFirst]; exact runRest
    · intro s hs
      apply holdsRest
      simp only [List.mem_append, List.mem_cons, List.map_cons] at hs ⊢
      grind
    · refine (writesFirst.trans writesRest).mono ?_ ?_
      · intro r hr; simp only [List.mem_append, List.mem_cons, List.map_cons,
          List.flatMap_cons] at hr ⊢; grind
      · intro w hw; simp only [List.mem_append, List.map_cons, List.flatMap_cons] at hw ⊢; grind

/-- What the ordered moves read and write: every spot a move reads is known or written by an
earlier move, every destination is one of the moves' or the temporary, and every move's
destination is written. -/
theorem parallelMoveGo_reads (temp : Reg) :
    ∀ (fuel : Nat) (moves seq : List Move) (known : List Spot),
      parallelMoveGo temp fuel moves = .ok seq →
      (∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ known) →
      SpotsKnown known seq ∧ (∀ m ∈ seq, m.dst ∈ moves.map (·.dst) ∨ m.dst = .reg temp) ∧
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
          (first :: others).map (Move.redirect first.dst (.reg temp)) = redirected at ran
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
          obtain ⟨knownTail, dstsTail, writtenTail⟩ := ih redirected tail (.reg temp :: known) hgo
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
          · have hr : Move.redirect first.dst (.reg temp) m ∈ redirected :=
              redirectedDef ▸ List.mem_map_of_mem hm
            have := writtenTail _ hr
            simp only [Move.redirect] at this
            split at this <;> exact List.mem_cons_of_mem _ this

/-- The code `parallelMove` gives is that of the moves `parallelMoveGo` orders from the moves
that are not of a spot to itself. -/
theorem parallelMove_seq {temp scratch : Reg} {moves : List Move} {code : List Instr}
    (ran : parallelMove temp scratch moves = .ok code) :
    ∃ seq, parallelMoveGo temp (2 * (moves.filter fun move => !move.src.reads move.dst).length + 1)
        (moves.filter fun move => !move.src.reads move.dst) = .ok seq ∧
      code = movesCode scratch seq := by
  simp only [parallelMove] at ran
  split at ran
  · simp at ran
  split at ran
  · simp at ran
  split at ran
  · simp at ran
  cases hgo : parallelMoveGo temp _ (moves.filter fun move => !move.src.reads move.dst) with
  | error _ => simp [hgo, Functor.map, Except.map] at ran
  | ok seq =>
    simp only [hgo, Functor.map, Except.map, Except.ok.injEq] at ran
    exact ⟨seq, rfl, ran.symm⟩

/-- A set of moves that `parallelMove` makes at once: the temporary is one of the spots, the
destinations are distinct and none is the temporary, and every source is known. This is
proof-only evidence. -/
structure ParallelOk (place : MoveSpots) (moves : List Move) : Prop where
  /-- the temporary is one of the spots -/
  tempIn : Spot.reg place.temp ∈ place.spots
  /-- the destinations are distinct -/
  distinct : (moves.map (·.dst)).Nodup
  /-- no destination is the temporary -/
  noTemp : ∀ m ∈ moves, m.dst ≠ .reg place.temp
  /-- every source is known -/
  srcsKnown : ∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ place.known

/-- What a parallel move leaves: every destination holds its source's word from before, every
other known spot but the temporary holds its word, and only the destinations, the temporary and
the scratch register are written. This is proof-only evidence. -/
structure ParallelDone (place : MoveSpots) (moves : List Move) (store : Spot → BitVec 64)
    (state final : MachState) : Prop where
  /-- every destination holds its source's word -/
  dsts : ∀ m ∈ moves, final.spotValue m.dst = some (m.src.eval store)
  /-- every other known spot but the temporary holds its word -/
  others : ∀ s ∈ place.known, s ∉ moves.map (·.dst) → s ≠ .reg place.temp →
    final.spotValue s = some (store s)
  /-- only the destinations, the temporary and the scratch register are written -/
  writes : Writes (place.scratch :: place.temp :: (moves.map (·.dst)).flatMap Spot.regs)
    ((moves.map (·.dst)).flatMap (Spot.words place.rsp)) state final

/-- **The ordered moves of a parallel move run on the machine.** The sequence `parallelMoveGo`
orders from the moves a parallel move keeps leaves the state `ParallelDone` describes, through
the scratch register of the spots. -/
theorem parallelMoveGo_runs (place : MoveSpots) (moves : List Move) (ok : ParallelOk place moves)
    {seq : List Move}
    (hgo : parallelMoveGo place.temp
      (2 * (moves.filter fun move => !move.src.reads move.dst).length + 1)
      (moves.filter fun move => !move.src.reads move.dst) = .ok seq)
    {state : MachState} {store : Spot → BitVec 64} (start : MovesStart place moves state store) :
    ∃ final, execStraight (movesCode place.scratch seq) state = some final ∧
      ParallelDone place moves store state final := by
  let kept := moves.filter fun move => !move.src.reads move.dst
  have keptIn : ∀ m ∈ kept, m ∈ moves := fun m hm => (List.mem_filter.mp hm).1
  have keptDistinct : (kept.map (·.dst)).Nodup := ok.distinct.sublist (List.filter_sublist.map _)
  have done := parallelMoveGo_correct place.temp _ kept seq store keptDistinct
    (fun m hm => ok.noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ := parallelMoveGo_reads place.temp _ kept seq place.known
    hgo (fun m hm => ok.srcsKnown m (keptIn m hm))
  have seqDst : ∀ m ∈ seq, (∃ m' ∈ moves, m'.dst = m.dst) ∨ m.dst = .reg place.temp := by
    intro m hm
    rcases dstsSeq m hm with h | h
    · simp only [List.mem_map] at h
      obtain ⟨m', hm', e⟩ := h
      exact .inl ⟨m', keptIn m' hm', e⟩
    · exact .inr h
  obtain ⟨final, run, holdsFinal, writes⟩ := movesCode_runs place seq state store
    { start with
      dstsIn := fun m hm => by
        rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · exact e ▸ start.dstsIn m' hm'
        · exact e ▸ ok.tempIn
      writable := fun m hm word hw => by
        rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · exact start.writable m' hm' word (e.trans hw)
        · rw [hw] at e; cases e }
    knownSeq
  -- a known spot that no kept move writes keeps its word
  have keepsOthers : ∀ s ∈ place.known, s ∉ kept.map (·.dst) → s ≠ .reg place.temp →
      final.spotValue s = some (store s) := by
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
        simp only [List.mem_map] at h
        obtain ⟨m', hm', e⟩ := h
        have := nodup_map_inj ok.distinct (keptIn m' hm') hm e
        subst this
        simp [kept, selfMove] at hm'
    · have hk : m ∈ kept := List.mem_filter.mpr ⟨hm, by simpa using selfMove⟩
      rw [holdsFinal m.dst (by simp [writtenSeq m hk]), done.dsts m hk]
  · refine writes.mono (fun r hr => ?_) (fun w hw => ?_)
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hr ⊢
      rcases hr with rfl | ⟨d, ⟨m, hm, rfl⟩, hr⟩
      · exact .inl rfl
      · rcases seqDst m hm with ⟨m', hm', e⟩ | e
        · exact .inr (.inr ⟨_, ⟨m', hm', e⟩, hr⟩)
        · rw [e] at hr; simp only [Spot.regs, List.mem_singleton] at hr; exact .inr (.inl hr)
    · simp only [List.mem_flatMap, List.mem_map] at hw ⊢
      obtain ⟨d, ⟨m, hm, rfl⟩, hw⟩ := hw
      rcases seqDst m hm with ⟨m', hm', e⟩ | e
      · exact ⟨_, ⟨m', hm', e⟩, hw⟩
      · rw [e] at hw; simp [Spot.words] at hw

/-- **The parallel move runs on the machine.** When `parallelMove` gives code for a set of moves
it can make at once, between spots laid out as `SpotsApart` says, the code leaves every
destination holding its source's word from before, every other known spot but the temporary
holding its word, and writes nothing but the destinations, the temporary and the scratch
register. -/
theorem parallelMove_runs (place : MoveSpots) (moves : List Move) (ok : ParallelOk place moves)
    {state : MachState} {store : Spot → BitVec 64} (start : MovesStart place moves state store)
    {code : List Instr} (ran : parallelMove place.temp place.scratch moves = .ok code) :
    ∃ final, execStraight code state = some final ∧ ParallelDone place moves store state final := by
  obtain ⟨seq, hgo, rfl⟩ := parallelMove_seq ran
  exact parallelMoveGo_runs place moves ok hgo start

/-! ## Pushes -/

/-- The memory after the words `words` are pushed one after another, the first at
`top - 8 * (start + 1)`, the next eight bytes below it, and so on. -/
def pushedMem (mem : Memory) (top start : Nat) (words : List (BitVec 64)) : Memory :=
  (words.zipIdx start).foldl (fun mem (word, i) => mem.writeNat (top - 8 * (i + 1)) 8 word.toNat)
    mem

theorem pushedMem_cons (mem : Memory) (top start : Nat) (word : BitVec 64)
    (words : List (BitVec 64)) :
    pushedMem mem top start (word :: words) =
      pushedMem (mem.writeNat (top - 8 * (start + 1)) 8 word.toNat) top (start + 1) words := rfl

@[simp] theorem pushedMem_regions (mem : Memory) (top start : Nat) (words : List (BitVec 64)) :
    (pushedMem mem top start words).regions = mem.regions := by
  induction words generalizing mem start with
  | nil => rfl
  | cons word words ih => rw [pushedMem_cons, ih]; rfl

/-- Pushes leave every byte outside the words they write as it was. -/
theorem pushedMem_bytes_apart (mem : Memory) (top start : Nat) (words : List (BitVec 64))
    (a : Nat) (apart : a < top - 8 * (start + words.length) ∨ top - 8 * start ≤ a)
    (fits : 8 * (start + words.length) ≤ top) :
    (pushedMem mem top start words).bytes a = mem.bytes a := by
  induction words generalizing mem start with
  | nil => rfl
  | cons word words ih =>
    simp only [List.length_cons] at apart fits
    rw [pushedMem_cons, ih _ _ (by omega) (by omega), Memory.writeNat_bytes_apart _ _ (by omega)]

/-- The word pushed `i`-th reads back from its place. -/
theorem pushedMem_readNat (mem : Memory) (top start : Nat) (words : List (BitVec 64)) (i : Nat)
    (hi : i < words.length) (fits : 8 * (start + words.length) ≤ top) :
    (pushedMem mem top start words).readNat (top - 8 * (start + i + 1)) 8 = words[i].toNat := by
  induction words generalizing mem start i with
  | nil => simp at hi
  | cons word words ih =>
    simp only [List.length_cons] at hi fits
    rw [pushedMem_cons]
    cases i with
    | zero =>
      rw [Memory.readNat_congr (mem' := pushedMem _ top (start + 1) words) (fun j lt =>
        pushedMem_bytes_apart _ _ _ _ _ (by omega) (by omega))]
      simp [Memory.readNat_writeNat, Nat.mod_eq_of_lt (show word.toNat < 256 ^ 8 by
        have := word.isLt; simpa using this)]
    | succ i =>
      rw [show start + (i + 1) + 1 = start + 1 + i + 1 by omega, ih _ _ i (by omega) (by omega)]
      simp

theorem ofNat_sub_eight {a : Nat} (low : 8 ≤ a) (high : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 8 = BitVec.ofNat 64 (a - 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

/-- What a run of pushes leaves: `rsp` lowered by eight bytes a word, the words in memory, and
everything else as it was. This is proof-only evidence. -/
structure Pushed (top count : Nat) (mem : Memory) (state final : MachState) : Prop where
  /-- `rsp` is lowered -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (top - 8 * count))
  /-- every other register is kept -/
  regs : ∀ r, r ≠ .rsp → final.regs r = state.regs r
  /-- the memory holds the pushed words -/
  mem : final.mem = mem
  /-- no byte is undefined -/
  defined : ∀ a, final.undef a = false
  /-- the instruction pointer is kept -/
  rip : final.rip = state.rip
  /-- the events are kept -/
  world : final.world = state.world
  /-- the exit status is kept -/
  exitStatus : final.exitStatus = state.exitStatus

/-- **Pushes of defined registers run.** From `rsp` at `top - 8 * start`, pushes of registers
that hold values, onto writable stack, leave `Pushed`. -/
theorem pushes_run (top : Nat) (fits : top < 2 ^ 64) :
    ∀ (regs : List Reg) (start : Nat) (state : MachState),
      state.regs .rsp = some (BitVec.ofNat 64 (top - 8 * start)) →
      (∀ r ∈ regs, r ≠ .rsp ∧ (state.regs r).isSome) →
      8 * (start + regs.length) ≤ top →
      state.mem.writable (top - 8 * (start + regs.length)) (8 * regs.length) = true →
      (∀ a, state.undef a = false) →
      ∃ final, execStraight (regs.map .push) state = some final ∧
        Pushed top (start + regs.length)
          (pushedMem state.mem top start (regs.map fun r => (state.regs r).getD 0)) state final := by
  intro regs
  induction regs with
  | nil =>
    intro start state held _ _ _ defined
    exact ⟨state, rfl, ⟨by simpa using held, fun _ _ => rfl, rfl, defined, rfl, rfl, rfl⟩⟩
  | cons r rest ih =>
    intro start state held regsOk fitsAll writable defined
    simp only [List.length_cons] at fitsAll writable
    obtain ⟨rNe, rSome⟩ := regsOk r (by simp)
    obtain ⟨value, hvalue⟩ := Option.isSome_iff_exists.mp rSome
    let addr : Nat := top - 8 * (start + 1)
    let lowered : MachState := state.setReg .rsp (BitVec.ofNat 64 addr)
    let first : MachState := { lowered.stored 8 addr value with rip := state.rip }
    have wordWritable : state.mem.writable addr 8 = true :=
      Memory.writable_sub writable (by omega) (by omega)
    have runFirst : execPlain state state.rip (.push r) = some first := by
      have sub : BitVec.ofNat 64 (top - 8 * start) - 8 = BitVec.ofNat 64 addr := by
        rw [ofNat_sub_eight (by omega) (by omega)]; (congr 1) <;> omega
      have toNat : (BitVec.ofNat 64 addr).toNat = addr := by
        simp only [BitVec.toNat_ofNat]; omega
      simp only [execPlain, MachState.pushOpt, held, hvalue, sub, toNat, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      rw [MachState.storeAt_some value (by simp [MachState.setReg, wordWritable])]
      rfl
    have firstRsp : first.regs .rsp = some (BitVec.ofNat 64 (top - 8 * (start + 1))) := by
      simp [first, lowered, addr, MachState.setReg]
    have firstRegs : ∀ r', r' ≠ .rsp → first.regs r' = state.regs r' := by
      intro r' ne; simp [first, lowered, MachState.setReg, ne]
    obtain ⟨final, runRest, pushed⟩ := ih (start + 1) first firstRsp
      (fun r' hr' => by
        obtain ⟨ne, some⟩ := regsOk r' (by simp [hr'])
        exact ⟨ne, by rw [firstRegs r' ne]; exact some⟩)
      (by omega)
      (by
        rw [writable_of_regions (mem := state.mem) (by simp [first, lowered, MachState.setReg])]
        exact Memory.writable_sub writable (by omega) (by omega))
      (fun a => MachState.stored_undef_false 8 addr value
        (fun a => by simp [lowered, MachState.setReg, defined]) a)
    have restWords : rest.map (fun r' => (first.regs r').getD 0) =
        rest.map (fun r' => (state.regs r').getD 0) :=
      List.map_congr_left fun r' hr' => by rw [firstRegs r' (regsOk r' (by simp [hr'])).1]
    refine ⟨final, ?_, ?_⟩
    · simp only [List.map_cons, execStraight, runFirst, Option.bind_some]; exact runRest
    · refine ⟨by rw [pushed.rsp, List.length_cons,
          show start + 1 + rest.length = start + (rest.length + 1) by omega],
        fun r' ne => (pushed.regs r' ne).trans (firstRegs r' ne), ?_, pushed.defined,
        pushed.rip, pushed.world, pushed.exitStatus⟩
      rw [pushed.mem, restWords, List.map_cons, pushedMem_cons, hvalue]
      rfl

/-! ## Prefixes of straight-line code -/

/-- A property of every state before an instruction of straight-line code: of the state after
each proper prefix. -/
def BeforeEach (piece : List Instr) (state : MachState) (prop : MachState → Prop) : Prop :=
  ∀ k st, k < piece.length → execStraight (piece.take k) state = some st → prop st

theorem BeforeEach.single (instr : Instr) {state : MachState} {prop : MachState → Prop}
    (holds : prop state) : BeforeEach [instr] state prop := by
  intro k st hk ran
  obtain rfl : k = 0 := by simp at hk; omega
  simp only [List.take_zero, execStraight, Option.some.injEq] at ran
  exact ran ▸ holds

theorem BeforeEach.append {first second : List Instr} {state middle : MachState}
    {prop : MachState → Prop} (one : BeforeEach first state prop)
    (ran : execStraight first state = some middle) (two : BeforeEach second middle prop) :
    BeforeEach (first ++ second) state prop := by
  intro k st hk run
  rw [List.take_append] at run
  by_cases short : k < first.length
  · rw [show k - first.length = 0 by omega, List.take_zero, List.append_nil] at run
    exact one k st short run
  · rw [List.take_of_length_le (by omega), execStraight_append, ran, Option.bind_some] at run
    exact two (k - first.length) st (by simp at hk; omega) run

/-- Straight-line code whose instructions keep `rsp` keeps `rsp` in bounds before each of them. -/
theorem BeforeEach.keepsRsp {piece : List Instr} {state : MachState} {low high : Nat}
    (keeps : ∀ i ∈ piece, i.keepsRsp = true) (start : RspIn low high state) :
    BeforeEach piece state (RspIn low high) := by
  intro k st _ ran
  rw [RspIn, execStraight_rsp (fun i hi => keeps i (List.mem_of_mem_take hi)) ran]
  exact start

theorem movesCode_keepsRsp (scratch : Reg) (scratchOk : scratch ≠ .rsp) (seq : List Move)
    (dsts : ∀ m ∈ seq, ∀ r, m.dst = .reg r → r ≠ .rsp) :
    ∀ i ∈ movesCode scratch seq, i.keepsRsp = true := by
  intro i hi
  simp only [movesCode, List.mem_flatMap] at hi
  obtain ⟨⟨dst, src⟩, hm, hi⟩ := hi
  have dstOk := dsts _ hm
  simp only at dstOk
  cases dst <;> cases src <;> rename_i spot <;> try cases spot
  all_goals simp only [moveTo] at hi; try split at hi
  all_goals simp at hi; try rcases hi with rfl | rfl
  all_goals (try subst hi); (simp [Instr.keepsRsp, scratchOk]; try exact dstOk _ rfl)

/-- The code of a parallel move whose destinations are not `rsp` keeps `rsp`. -/
theorem parallelMove_keepsRsp {temp scratch : Reg} {moves : List Move} {code : List Instr}
    (ran : parallelMove temp scratch moves = .ok code) (scratchOk : scratch ≠ .rsp)
    (tempOk : temp ≠ .rsp) (dsts : ∀ m ∈ moves, ∀ r, m.dst = .reg r → r ≠ .rsp) :
    ∀ i ∈ code, i.keepsRsp = true := by
  obtain ⟨seq, hgo, rfl⟩ := parallelMove_seq ran
  let kept := moves.filter fun move => !move.src.reads move.dst
  obtain ⟨-, seqDsts, -⟩ := parallelMoveGo_reads temp _ kept seq
    (kept.flatMap fun m => match m.src with | .loc s => [s] | .imm _ => []) hgo
    (fun m hm s hs => List.mem_flatMap.mpr ⟨m, hm, by simp [hs]⟩)
  refine movesCode_keepsRsp scratch scratchOk seq fun m hm r hr => ?_
  rcases seqDsts m hm with h | h
  · obtain ⟨m', hm', e⟩ := List.mem_map.mp h
    exact dsts m' (List.mem_filter.mp hm').1 r (e.trans hr)
  · rw [hr] at h; cases h; exact tempOk

/-! ## The prologue -/

/-- The instructions of the prologue before the parameter moves. -/
def prologueHead (frame : Frame) : List Instr :=
  [.push .rbp, .movRR .rbp .rsp] ++ frame.savedRegs.map .push ++
    (if frame.bodyBytes = 0 then [] else [.aluRI .sub .rsp frame.bodyBytes])

/-- The moves of the parameter words to their spots. -/
def paramMoves (frame : Frame) (params : List Spot) : List Move :=
  (params.zip (paramSources frame params.length)).map fun (dst, src) => { dst, src }

/-- What `prologue` checked, and the code it gives. -/
theorem prologue_ok {ctx : SelCtx} {params : List Spot} {pro : List Instr}
    (h : prologue ctx params = .ok pro) :
    allDistinct params = true ∧ ctx.frame.stackBytes + 8 * params.length < 2 ^ 31 ∧
      ∃ paramCode, parallelMove .r10 .r11 (paramMoves ctx.frame params) = .ok paramCode ∧
        pro = prologueHead ctx.frame ++ paramCode := by
  unfold prologue at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i distinct
  split at h
  · cases h
  rename_i fits
  split at h
  · cases h
  rename_i paramCode hcode
  cases h
  refine ⟨by simpa using distinct, by simp at fits; omega, paramCode, hcode, ?_⟩
  simp [prologueHead]

/-- What the head of the prologue leaves: `rsp` at the body's, `rbp` defined, `rbp` and the saved
registers pushed below the return address, and every other register as at entry. This is
proof-only evidence. -/
structure HeadDone (frame : Frame) (rsp : BitVec 64) (entry final : MachState) : Prop where
  /-- `rsp` is the body's -/
  rspBody : final.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat + 8 - frame.stackBytes))
  /-- `rbp` holds a value -/
  rbp : (final.regs .rbp).isSome
  /-- every other register is as at entry -/
  regs : ∀ r, r ≠ .rsp → r ≠ .rbp → final.regs r = entry.regs r
  /-- the memory holds the pushed words -/
  mem : final.mem = pushedMem entry.mem rsp.toNat 0
    ((Reg.rbp :: frame.savedRegs).map fun r => (entry.regs r).getD 0)
  /-- no byte is undefined -/
  defined : ∀ a, final.undef a = false
  /-- the events are kept -/
  world : final.world = entry.world
  /-- the exit status is kept -/
  exitStatus : final.exitStatus = entry.exitStatus

theorem savedRegs_ok (fn : Lin.Fn (Loc Reg)) :
    ∀ r ∈ (Frame.ofFn fn).savedRegs, r ∈ calleeSaved := by
  intro r hr
  simp only [Frame.ofFn, savedRegsOf, List.mem_filter] at hr
  exact hr.1

theorem calleeSaved_ne {r : Reg} (h : r ∈ calleeSaved) : r ≠ .rsp ∧ r ≠ .rbp := by
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem savedRegs_length (frame : Frame) : 8 * frame.savedRegs.length + 16 ≤ frame.stackBytes := by
  simp only [Frame.stackBytes, Frame.rbpOffset]; omega

/-- **The head of the prologue runs.** From an entry whose `rbp` and saved registers hold values,
with the frame's bytes below the return address writable, `push rbp`, `mov rbp, rsp`, the pushes
of the saved registers and the reservation of the body run, keeping `rsp` within the frame and
the return address before each instruction. -/
theorem head_run (fn : Lin.Fn (Loc Reg)) (entry : MachState) (rsp : BitVec 64)
    (held : entry.regs .rsp = some rsp) (defs : ∀ r, r ∈ Reg.rbp :: calleeSaved → (entry.regs r).isSome)
    (room : (Frame.ofFn fn).stackBytes ≤ rsp.toNat + 8) (noWrap : rsp.toNat + 8 < 2 ^ 64)
    (writable : entry.mem.writable (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)
      (Frame.ofFn fn).stackBytes = true)
    (defined : ∀ a, entry.undef a = false) :
    ∃ final, execStraight (prologueHead (Frame.ofFn fn)) entry = some final ∧
      HeadDone (Frame.ofFn fn) rsp entry final ∧
      BeforeEach (prologueHead (Frame.ofFn fn)) entry
        (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) := by
  have savedLen := savedRegs_length (Frame.ofFn fn)
  have bodyLe : (Frame.ofFn fn).bodyBytes + 8 * (Frame.ofFn fn).savedRegs.length + 16 =
      (Frame.ofFn fn).stackBytes := by
    unfold Frame.stackBytes Frame.rbpOffset; omega
  have inBounds : ∀ (st : MachState) (n : Nat), st.regs .rsp = some (BitVec.ofNat 64 n) →
      rsp.toNat + 8 - (Frame.ofFn fn).stackBytes ≤ n → n ≤ rsp.toNat + 8 →
      RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8) st := fun st n h lo hi =>
    ⟨_, h, by simp only [BitVec.toNat_ofNat]; omega, by simp only [BitVec.toNat_ofNat]; omega⟩
  have entryRsp : entry.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat - 8 * 0)) := by
    simp [held]
  -- push rbp
  obtain ⟨pushedRbp, runRbp, rbpDone⟩ := pushes_run rsp.toNat (by omega) [.rbp] 0 entry entryRsp
    (by simp [defs .rbp (by simp)]) (by simp; omega)
    (Memory.writable_sub writable (by simp; omega) (by simp; omega)) defined
  -- mov rbp, rsp
  let framed : MachState :=
    { pushedRbp.setReg .rbp (BitVec.ofNat 64 (rsp.toNat - 8 * (0 + [Reg.rbp].length))) with
      rip := pushedRbp.rip }
  have runMov : execPlain pushedRbp pushedRbp.rip (.movRR .rbp .rsp) = some framed := by
    simp [execPlain, rbpDone.rsp, framed]
  have framedRsp : framed.regs .rsp = some (BitVec.ofNat 64 (rsp.toNat - 8 * 1)) := by
    simp [framed, MachState.setReg, rbpDone.rsp]
  have framedRegs : ∀ r, r ≠ .rsp → r ≠ .rbp → framed.regs r = entry.regs r := by
    intro r ne ne'; simp [framed, MachState.setReg, ne', rbpDone.regs r ne]
  -- the pushes of the saved registers
  have savedOk : ∀ r ∈ (Frame.ofFn fn).savedRegs, r ≠ .rsp ∧ (framed.regs r).isSome := by
    intro r hr
    obtain ⟨ne, ne'⟩ := calleeSaved_ne (savedRegs_ok fn r hr)
    exact ⟨ne, by rw [framedRegs r ne ne']; exact defs r (by simp [savedRegs_ok fn r hr])⟩
  have framedWritable : ∀ count, 8 * (1 + count) ≤ 8 * (1 + (Frame.ofFn fn).savedRegs.length) →
      framed.mem.writable (rsp.toNat - 8 * (1 + count)) (8 * count) = true := by
    intro count le
    rw [writable_of_regions (mem := entry.mem) (by simp [framed, rbpDone.mem, MachState.setReg])]
    exact Memory.writable_sub writable (by omega) (by omega)
  have framedDefined : ∀ a, framed.undef a = false := rbpDone.defined
  obtain ⟨pushedAll, runSaved, savedDone⟩ := pushes_run rsp.toNat (by omega) (Frame.ofFn fn).savedRegs 1 framed
    framedRsp savedOk (by omega) (framedWritable _ (Nat.le_refl _)) framedDefined
  have savedWords : (Frame.ofFn fn).savedRegs.map (fun r => (framed.regs r).getD 0) =
      (Frame.ofFn fn).savedRegs.map (fun r => (entry.regs r).getD 0) :=
    List.map_congr_left fun r hr => by
      obtain ⟨ne, ne'⟩ := calleeSaved_ne (savedRegs_ok fn r hr); rw [framedRegs r ne ne']
  have memAll : pushedAll.mem = pushedMem entry.mem rsp.toNat 0
      ((Reg.rbp :: (Frame.ofFn fn).savedRegs).map fun r => (entry.regs r).getD 0) := by
    rw [savedDone.mem, savedWords, show framed.mem = pushedRbp.mem from rfl, rbpDone.mem]
    rfl
  have pushedAllRbp : (pushedAll.regs .rbp).isSome := by
    rw [savedDone.regs .rbp (by decide)]; simp [framed, MachState.setReg]
  have pushedAllRegs : ∀ r, r ≠ .rsp → r ≠ .rbp → pushedAll.regs r = entry.regs r :=
    fun r ne ne' => (savedDone.regs r ne).trans (framedRegs r ne ne')
  -- the prefixes up to the reservation
  have runPushes : execStraight ([.push .rbp, .movRR .rbp .rsp] ++ (Frame.ofFn fn).savedRegs.map .push) entry =
      some pushedAll := by
    rw [execStraight_append]
    simp only [execStraight]
    simp only [List.map_cons, List.map_nil, execStraight] at runRbp
    rw [show execPlain entry entry.rip (.push .rbp) = some pushedRbp by
      cases h : execPlain entry entry.rip (.push .rbp) <;> simp_all]
    simp only [Option.bind_some]
    rw [show pushedRbp.rip = pushedRbp.rip from rfl, runMov]
    simpa using runSaved
  have beforePushes : BeforeEach ([.push .rbp, .movRR .rbp .rsp] ++ (Frame.ofFn fn).savedRegs.map .push)
      entry (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) := by
    have one : BeforeEach [.push .rbp] entry (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) :=
      .single _ (inBounds entry rsp.toNat (by simpa using entryRsp) (by omega) (by omega))
    have runOne : execStraight [.push .rbp] entry = some pushedRbp := by simpa using runRbp
    have two : BeforeEach [.movRR .rbp .rsp] pushedRbp
        (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) :=
      .single _ (inBounds _ _ rbpDone.rsp (by simp; omega) (by simp; omega))
    have runTwo : execStraight [.movRR .rbp .rsp] pushedRbp = some framed := by
      simp [execStraight, runMov]
    have three : BeforeEach ((Frame.ofFn fn).savedRegs.map .push) framed
        (RspIn (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) (rsp.toNat + 8)) := by
      intro k st hk run
      rw [← List.map_take] at run
      have lenTake : ((Frame.ofFn fn).savedRegs.take k).length = k := by simp at hk; simp; omega
      obtain ⟨st', run', done⟩ := pushes_run rsp.toNat (by omega) ((Frame.ofFn fn).savedRegs.take k) 1 framed
        framedRsp (fun r hr => savedOk r (List.mem_of_mem_take hr)) (by simp at hk; omega)
        (framedWritable _ (by simp at hk; omega)) framedDefined
      rw [run', Option.some.injEq] at run
      subst run
      exact inBounds _ _ done.rsp (by rw [lenTake]; simp at hk; omega) (by omega)
    have runOneTwo : execStraight ([.push .rbp] ++ [.movRR .rbp .rsp]) entry = some framed := by
      rw [execStraight_append, runOne, Option.bind_some, runTwo]
    exact (BeforeEach.append one runOne two).append runOneTwo three
  have pushedAllRsp : pushedAll.regs .rsp = some
      (BitVec.ofNat 64 (rsp.toNat - 8 * (1 + (Frame.ofFn fn).savedRegs.length))) := savedDone.rsp
  have done : ∀ final, final.regs .rsp =
        some (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)) →
      (∀ r, r ≠ .rsp → final.regs r = pushedAll.regs r) → final.mem = pushedAll.mem →
      final.undef = pushedAll.undef → final.world = pushedAll.world →
      final.exitStatus = pushedAll.exitStatus → HeadDone (Frame.ofFn fn) rsp entry final := by
    intro final hrsp hregs hmem hundef hworld hexit
    refine ⟨hrsp, by rw [hregs .rbp (by decide)]; exact pushedAllRbp,
      fun r ne ne' => (hregs r ne).trans (pushedAllRegs r ne ne'), hmem.trans memAll,
      fun a => by rw [hundef]; exact savedDone.defined a, ?_, ?_⟩
    · rw [hworld, savedDone.world]; exact rbpDone.world
    · rw [hexit, savedDone.exitStatus]; exact rbpDone.exitStatus
  by_cases noBody : (Frame.ofFn fn).bodyBytes = 0
  · -- no reservation: the pushes already reach the body's `rsp`
    refine ⟨pushedAll, by simpa [prologueHead, noBody] using runPushes,
      done pushedAll (by rw [pushedAllRsp]; congr 2; omega) (fun _ _ => rfl) rfl rfl rfl rfl, ?_⟩
    simpa [prologueHead, noBody] using beforePushes
  · -- `sub rsp, body` reaches the body's `rsp`
    let reserved : MachState :=
      { pushedAll.setReg .rsp (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)) with
        flags := (AluOp.eval .sub
          (BitVec.ofNat 64 (rsp.toNat - 8 * (1 + (Frame.ofFn fn).savedRegs.length)))
          (BitVec.ofInt 64 ((Frame.ofFn fn).bodyBytes : Int))).flags,
        rip := pushedAll.rip }
    have runSub : execPlain pushedAll pushedAll.rip
        (.aluRI .sub .rsp ((Frame.ofFn fn).bodyBytes : Int)) = some reserved := by
      have sub : BitVec.ofNat 64 (rsp.toNat - 8 * (1 + (Frame.ofFn fn).savedRegs.length)) -
          BitVec.ofNat 64 (Frame.ofFn fn).bodyBytes =
          BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      simp [execPlain, pushedAllRsp, AluOp.eval, sub, reserved]
    refine ⟨reserved, ?_, done reserved (by simp [reserved, MachState.setReg])
      (fun r ne => by simp [reserved, MachState.setReg, ne]) rfl rfl rfl rfl, ?_⟩
    · simp only [prologueHead, noBody, ite_false, execStraight_append, runPushes, Option.bind_some]
      simp [execStraight, runSub]
    · simp only [prologueHead, noBody, ite_false]
      exact beforePushes.append runPushes
        (.single _ (inBounds _ _ pushedAllRsp (by omega) (by omega)))

/-! ## Words of the frame do not overlap -/

/-- A word of the frame: addressed from `rsp` at a displacement that is a multiple of eight and
reachable by a 32-bit displacement. -/
def FrameWord (m : Mem) : Prop :=
  m.base = .rsp ∧ ∃ d : Nat, m.disp = d ∧ d < 2 ^ 31 ∧ d % 8 = 0

theorem wordAddr_nat (rspValue : BitVec 64) (d : Nat) :
    wordAddr rspValue { base := .rsp, disp := (d : Int) } = (rspValue.toNat + d) % 2 ^ 64 := by
  have : BitVec.ofInt 64 (d : Int) = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq; simp
  simp [wordAddr, this, BitVec.toNat_add]

/-- Registers other than `rsp` and the scratch register, and words of the frame, are spots laid out as
`SpotsApart` says. Two words at different displacements below `2^31` do not overlap even when
one of them wraps around the end of the address space. -/
theorem SpotsApart.frame {scratch : Reg} (rspValue : BitVec 64) (spots : List Spot)
    (regs : ∀ r, Spot.reg r ∈ spots → r ≠ .rsp ∧ r ≠ scratch)
    (mems : ∀ m, Spot.mem m ∈ spots → FrameWord m) (scratchOk : scratch ≠ .rsp := by decide) :
    SpotsApart scratch rspValue spots where
  scratchNotRsp := scratchOk
  regs := regs
  base m h := (mems m h).1
  apart m m' h h' ne := by
    obtain ⟨base, d, hd, small, aligned⟩ := mems m h
    obtain ⟨base', d', hd', small', aligned'⟩ := mems m' h'
    have m_eq : m = { base := .rsp, disp := (d : Int) } := by cases m; simp_all
    have m'_eq : m' = { base := .rsp, disp := (d' : Int) } := by cases m'; simp_all
    have dne : d ≠ d' := fun e => ne (by rw [m_eq, m'_eq, e])
    rw [m_eq, m'_eq, wordAddr_nat, wordAddr_nat]
    have := rspValue.isLt
    omega

theorem spillMem_frameWord (frame : Frame) (n : Nat) (hn : n < frame.spillSlots)
    (fits : frame.stackBytes < 2 ^ 31) : FrameWord (frame.spillMem n) := by
  have := frame.spill_below_data n hn
  have := frame.data_below_saved
  have : frame.bodyBytes ≤ frame.stackBytes := by
    simp only [Frame.stackBytes, Frame.rbpOffset]; omega
  refine ⟨rfl, frame.spillOffset n, rfl, by omega, ?_⟩
  simp only [Frame.spillOffset]; omega

theorem incomingMem_frameWord (frame : Frame) (j : Nat)
    (fits : frame.stackBytes + 8 * j < 2 ^ 31) : FrameWord (frame.incomingMem j) := by
  have := frame.stackBytes_aligned
  refine ⟨rfl, frame.incomingOffset j, rfl, ?_, ?_⟩ <;>
    simp only [Frame.incomingOffset, Frame.stackBytes] at fits this ⊢ <;> omega

/-! ## Lin's entry -/

/-- Setting distinct destinations sets each to its own word. -/
theorem setVals_getElem {vals vals' : Loc Reg → Word 64} :
    ∀ {dsts : List (Loc Reg)} {values : List (Word 64)},
      Lin.setVals vals dsts values = some vals' → dsts.Nodup →
      dsts.length = values.length ∧
        ∀ i (h : i < dsts.length) (h' : i < values.length), vals' dsts[i] = values[i]
  | [], [], h, _ => ⟨rfl, fun _ h => by simp at h⟩
  | [], _ :: _, h, _ => by simp [Lin.setVals] at h
  | _ :: _, [], h, _ => by simp [Lin.setVals] at h
  | dst :: dsts, value :: values, h, distinct => by
    simp only [Lin.setVals] at h
    obtain ⟨len, rest⟩ := setVals_getElem h (List.nodup_cons.mp distinct).2
    refine ⟨by simp [len], fun i hi hi' => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [Backend.setVals_other h (List.nodup_cons.mp distinct).1]
      simp [Lin.setVal]
    | succ i => simpa using rest i (by simpa using hi) (by simpa using hi')

/-- The spot a parameter word arrives in under the C convention. -/
def srcSpot (frame : Frame) (i : Nat) : Spot :=
  if h : i < argRegs.length then .reg argRegs[i] else .mem (frame.incomingMem (i - argRegs.length))

theorem paramSources_eq (frame : Frame) (count : Nat) :
    paramSources frame count = (List.range count).map fun i => .loc (srcSpot frame i) := by
  simp only [paramSources, srcSpot]
  congr 1; funext i; split <;> rfl

theorem paramMoves_getElem (frame : Frame) (params : List Spot) (i : Nat)
    (h : i < (paramMoves frame params).length) (hi : i < params.length) :
    (paramMoves frame params)[i] = { dst := params[i], src := .loc (srcSpot frame i) } := by
  simp [paramMoves, paramSources_eq]

theorem paramMoves_length (frame : Frame) (params : List Spot) :
    (paramMoves frame params).length = params.length := by
  simp [paramMoves, paramSources_eq]

theorem paramMoves_dsts (frame : Frame) (params : List Spot) :
    (paramMoves frame params).map (·.dst) = params := by
  apply List.ext_getElem (by simp [paramMoves_length])
  intro i h h'
  simp only [List.getElem_map]
  rw [paramMoves_getElem frame params i (by simpa using h) h']

/-! ## The parameter moves -/

/-- After the head of the prologue, each parameter word is in the spot it arrived in: an argument
register, or a word above the return address, which the pushes did not touch. -/
theorem srcSpot_value (fn : Lin.Fn (Loc Reg)) (entry head : MachState) (rsp retAddr : BitVec 64)
    (need : Nat) (args : List (BitVec 64)) (ok : EntryOk entry.rip.toNat args retAddr need entry rsp)
    (defined : ∀ a, entry.undef a = false) (done : HeadDone (Frame.ofFn fn) rsp entry head)
    (room : (Frame.ofFn fn).stackBytes ≤ rsp.toNat + 8)
    (fits : (Frame.ofFn fn).stackBytes + 8 * args.length < 2 ^ 31)
    (i : Nat) (hi : i < args.length) :
    head.spotValue (srcSpot (Frame.ofFn fn) i) = some args[i] := by
  have savedLen := savedRegs_length (Frame.ofFn fn)
  have noWrap := ok.noWrap
  unfold srcSpot
  split
  · rename_i small
    have ne : argRegs[i] ≠ .rsp ∧ argRegs[i] ≠ .rbp := by
      have mem : argRegs[i] ∈ argRegs := List.getElem_mem small
      generalize argRegs[i] = r at mem ⊢
      simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [MachState.spotValue]
    rw [done.regs _ ne.1 ne.2]
    exact ok.regArgs i small hi
  · rename_i large
    have six : argRegs.length = 6 := rfl
    rw [six] at large ⊢
    have stack := ok.stackArgs i hi (by rw [six]; omega)
    rw [six] at stack
    generalize hj : i - 6 = j at stack ⊢
    have headAddr : head.addr ((Frame.ofFn fn).incomingMem j) =
        some ((rsp.toNat + 8 + 8 * j) % 2 ^ 64) := by
      rw [addr_wordAddr done.rspBody rfl]
      simp only [Frame.incomingMem]
      rw [wordAddr_nat]
      simp only [BitVec.toNat_ofNat, Frame.incomingOffset]
      congr 1
      have : (Frame.ofFn fn).rbpOffset + 16 = (Frame.ofFn fn).stackBytes := rfl
      omega
    have entryAddr : entry.addr (rspMem (8 * (j + 1))) = some ((rsp.toNat + 8 + 8 * j) % 2 ^ 64) := by
      rw [addr_wordAddr ok.rspAt rfl]
      simp only [rspMem]
      rw [wordAddr_nat]
      congr 1; omega
    simp only [MachState.spotValue, MachState.load, headAddr, entryAddr, Option.bind_eq_bind,
      Option.bind_some] at stack ⊢
    rw [MachState.loadAt_congr (state := entry) (by rw [done.mem]; simp) (fun k lt => ?_)
      (fun k _ => by rw [done.defined, defined])]
    · exact stack
    rw [done.mem, pushedMem_bytes_apart _ _ _ _ _ ?_ (by simp; omega)]
    simp only [List.length_map, List.length_cons]
    omega

/-- The spot of a location selection accepts is a register other than `rsp`, `r10` and `r11`,
or a word of the frame. -/
theorem spot_ok (fn : Lin.Fn (Loc Reg)) (loc : Loc Reg) (ok : locOk fn loc = true)
    (fits : (Frame.ofFn fn).stackBytes < 2 ^ 31) :
    (∀ r, (SelCtx.ofFn fn).spot loc = .reg r → r ≠ .rsp ∧ r ≠ .r11 ∧ r ≠ .r10) ∧
      (∀ m, (SelCtx.ofFn fn).spot loc = .mem m → FrameWord m) := by
  cases loc with
  | reg r =>
    simp only [locOk, reservedRegs, Bool.not_eq_true', List.contains_eq_any_beq, List.any_cons,
      List.any_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at ok
    refine ⟨fun r' h => ?_, fun m h => by simp [SelCtx.spot] at h⟩
    simp only [SelCtx.spot, Spot.reg.injEq] at h
    subst h
    exact ⟨ok.1, ok.2.2.2, ok.2.2.1⟩
  | stack n =>
    refine ⟨fun r h => by simp [SelCtx.spot] at h, fun m h => ?_⟩
    simp only [SelCtx.spot, Spot.mem.injEq] at h
    subst h
    exact spillMem_frameWord _ n (by simpa [locOk, Frame.ofFn, SelCtx.ofFn] using ok) fits

/-- **The parameter moves run.** After the head of the prologue, the parameter moves leave each
parameter's argument word in its spot, writing nothing but the parameters' spots and the scratch
registers, with `rsp` the body's throughout. -/
theorem params_run (fn : Lin.Fn (Loc Reg)) (paramCode : List Instr)
    (ran : parallelMove .r10 .r11
      (paramMoves (Frame.ofFn fn) (fn.params.map (SelCtx.ofFn fn).spot)) = .ok paramCode)
    (distinct : allDistinct (fn.params.map (SelCtx.ofFn fn).spot) = true)
    (fits : (Frame.ofFn fn).stackBytes + 8 * fn.params.length < 2 ^ 31)
    (locs : ∀ loc ∈ fn.params, locOk fn loc = true)
    (entry head : MachState) (rsp retAddr : BitVec 64) (need : Nat) (args : List (BitVec 64))
    (ok : EntryOk entry.rip.toNat args retAddr need entry rsp) (len : args.length = fn.params.length)
    (hneed : (Frame.ofFn fn).stackBytes ≤ need) (defined : ∀ a, entry.undef a = false)
    (done : HeadDone (Frame.ofFn fn) rsp entry head) :
    ∃ mach, execStraight paramCode head = some mach ∧
      (∀ i (h : i < fn.params.length) (h' : i < args.length),
        mach.spotValue ((SelCtx.ofFn fn).spot fn.params[i]) = some args[i]) ∧
      Writes (.r11 :: .r10 :: (fn.params.map (SelCtx.ofFn fn).spot).flatMap Spot.regs)
        ((fn.params.map (SelCtx.ofFn fn).spot).flatMap
          (Spot.words (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)))) head mach ∧
      BeforeEach paramCode head
        (RspIn (rsp.toNat + 8 - need) (rsp.toNat + 8)) := by
  let ctx := SelCtx.ofFn fn
  let params : List Spot := fn.params.map ctx.spot
  let body : BitVec 64 := BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)
  let known : List Spot := (List.range params.length).map (srcSpot (Frame.ofFn fn))
  let spots : List Spot := params ++ known ++ [.reg .r10]
  have room := ok.stackRoom
  have noWrap := ok.noWrap
  have stackFits : (Frame.ofFn fn).stackBytes < 2 ^ 31 := by omega
  have paramSpot : ∀ s ∈ params, ∃ loc ∈ fn.params, ctx.spot loc = s := by
    intro s hs; simpa [params] using hs
  have knownSpot : ∀ s ∈ known, ∃ i < fn.params.length, srcSpot (Frame.ofFn fn) i = s := by
    intro s hs; simpa [known, params] using hs
  -- the spots are laid out as the frame lays them out
  have apart : SpotsApart .r11 body spots := by
    refine SpotsApart.frame _ _ ?_ ?_
    · intro r hr
      simp only [spots, List.mem_append, List.mem_singleton] at hr
      rcases hr with (hr | hr) | hr
      · obtain ⟨loc, hloc, e⟩ := paramSpot _ hr
        have := (spot_ok fn loc (locs loc hloc) stackFits).1 r e
        exact ⟨this.1, this.2.1⟩
      · obtain ⟨i, hi, e⟩ := knownSpot _ hr
        simp only [srcSpot] at e
        split at e
        · rename_i small
          have mem : argRegs[i] ∈ argRegs := List.getElem_mem small
          simp only [Spot.reg.injEq] at e
          rw [e] at mem
          simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · cases e
      · cases hr; decide
    · intro m hm
      simp only [spots, List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm | hm) | hm
      · obtain ⟨loc, hloc, e⟩ := paramSpot _ hm
        exact (spot_ok fn loc (locs loc hloc) stackFits).2 m e
      · obtain ⟨i, hi, e⟩ := knownSpot _ hm
        simp only [srcSpot] at e
        split at e
        · cases e
        · simp only [Spot.mem.injEq] at e
          subst e
          exact incomingMem_frameWord _ _ (by omega)
      · cases hm
  have held : head.regs .rsp = some body := done.rspBody
  -- the parameter words are in the spots they arrive in
  let store : Spot → BitVec 64 := fun s => (head.spotValue s).getD 0
  have arrived : ∀ i (h : i < args.length),
      head.spotValue (srcSpot (Frame.ofFn fn) i) = some args[i] := fun i h =>
    srcSpot_value fn entry head rsp retAddr need args ok defined done (by omega) (by omega) i h
  have holds : SpotsHold head store known := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := knownSpot s hs
    simp only [store, arrived i (by omega), Option.getD_some]
  have moveAt : ∀ m ∈ paramMoves (Frame.ofFn fn) params, ∃ i, ∃ hi : i < fn.params.length,
      m = { dst := params[i]'(by simpa [params] using hi), src := .loc (srcSpot (Frame.ofFn fn) i) } := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < fn.params.length := by simpa [paramMoves_length, params] using hi
    exact ⟨i, hi', paramMoves_getElem _ _ i hi (by simpa [params] using hi')⟩
  have dstParam : ∀ m ∈ paramMoves (Frame.ofFn fn) params, m.dst ∈ params := by
    intro m hm; rw [← paramMoves_dsts (Frame.ofFn fn) params]; exact List.mem_map_of_mem hm
  let place : MoveSpots := { temp := .r10, scratch := .r11, rsp := body, spots, known }
  obtain ⟨mach, run, ⟨dsts, -, writes⟩⟩ := parallelMove_runs place
    (paramMoves (Frame.ofFn fn) params)
    { tempIn := by simp [place, spots]
      distinct := by rw [paramMoves_dsts]; exact allDistinct_nodup distinct
      noTemp := fun m hm e => by
        obtain ⟨loc, hloc, e'⟩ := paramSpot _ (dstParam m hm)
        exact ((spot_ok fn loc (locs loc hloc) stackFits).1 _ (e'.trans e)).2.2 rfl
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, hi, rfl⟩ := moveAt m hm
        cases hs
        exact List.mem_map_of_mem (List.mem_range.mpr (by simpa [params] using hi)) }
    (state := head) (store := store)
    { apart := apart
      knownIn := fun s hs => by simp [place, spots, hs]
      dstsIn := fun m hm => by simp [place, spots, dstParam m hm]
      holds := holds
      held := held
      defined := done.defined
      writable := fun m hm word hw => by
        obtain ⟨loc, hloc, e⟩ := paramSpot _ (dstParam m hm)
        cases loc with
        | reg r => simp [SelCtx.spot] at e; rw [← e] at hw; cases hw
        | stack n =>
          simp only [ctx, SelCtx.spot] at e
          rw [← e] at hw
          cases hw
          have slot : n < (Frame.ofFn fn).spillSlots := by
            simpa [locOk, Frame.ofFn] using locs _ hloc
          have below := (Frame.ofFn fn).spill_below_data n slot
          have dataBelow := (Frame.ofFn fn).data_below_saved
          have bodyBelow : (Frame.ofFn fn).bodyBytes ≤ (Frame.ofFn fn).stackBytes := by
            simp only [Frame.stackBytes, Frame.rbpOffset]; omega
          rw [writable_of_regions (mem := entry.mem) (by rw [done.mem]; simp)]
          simp only [Frame.spillMem]
          rw [wordAddr_nat]
          simp only [place, body, BitVec.toNat_ofNat]
          simp only [show (SelCtx.ofFn fn).frame = Frame.ofFn fn from rfl]
          rw [Nat.mod_eq_of_lt (show rsp.toNat + 8 - (Frame.ofFn fn).stackBytes < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show rsp.toNat + 8 - (Frame.ofFn fn).stackBytes +
              (Frame.ofFn fn).spillOffset n < 2 ^ 64 by omega)]
          exact Memory.writable_sub room.2 (by omega) (by omega) }
    ran
  refine ⟨mach, run, fun i h h' => ?_,
    writes.mono (fun r hr => by simpa [paramMoves_dsts, params, ctx] using hr)
      (fun w hw => by simpa [paramMoves_dsts, params, ctx] using hw),
    BeforeEach.keepsRsp ?_ ⟨body, held, ?_, ?_⟩⟩
  · -- each parameter's spot holds its word
    have hm : (paramMoves (Frame.ofFn fn) params)[i]'(by simpa [paramMoves_length, params] using h)
        ∈ paramMoves (Frame.ofFn fn) params := List.getElem_mem _
    have := dsts _ hm
    rw [paramMoves_getElem _ _ i _ (by simpa [params] using h)] at this
    simpa [params, Src.eval, store, arrived i h'] using this
  · refine parallelMove_keepsRsp ran (by decide) (by decide) fun m hm r hr => ?_
    obtain ⟨loc, hloc, e⟩ := paramSpot _ (dstParam m hm)
    exact ((spot_ok fn loc (locs loc hloc) stackFits).1 r (e.trans hr)).1
  · simp only [body, BitVec.toNat_ofNat]; omega
  · simp only [body, BitVec.toNat_ofNat]; omega

/-! ## Agreement at entry -/

theorem inRange_false {low count a : Nat} :
    inRange low count a = false ↔ a < low ∨ low + count ≤ a := by
  simp [inRange]; omega

theorem inRange_true {low count a : Nat} : inRange low count a = true ↔ low ≤ a ∧ a < low + count := by
  simp [inRange]

/-- Lin's entry state: the parameters set to the argument words, and the caller's memory with the
data block's region added. -/
theorem fn_entry_some {setting : Lin.Setting (Loc Reg) 64} {fn : Lin.Fn (Loc Reg)}
    {args : List (Word 64)} {mem : Memory} {world : World} {lin : Lin.State (Loc Reg) 64}
    (h : fn.entry setting args mem world = some lin) :
    ∃ vals, Lin.setVals (setting.junk 0) fn.params args = some vals ∧ lin.pc = 0 ∧
      lin.vals = vals ∧ lin.world = world ∧ lin.mem.bytes = mem.bytes ∧
      lin.mem.regions = frameRegion setting.dataAddr fn.dataBytes :: mem.regions := by
  simp only [Lin.Fn.entry, enterFrame, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨entryMem, hmem, vals, hvals, rfl⟩ := h
  split at hmem
  · cases hmem; exact ⟨vals, hvals, rfl, rfl, rfl, rfl, rfl⟩
  · cases hmem

theorem Region.contains_true {r : Region} {a : Nat} (h : r.contains a = true) :
    r.base ≤ a ∧ a < r.base + r.size := by
  unfold Region.contains at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

theorem readable_cons {mem : Memory} {region : Region} {rest : List Region} {a : Nat}
    (regions : mem.regions = region :: rest) (h : mem.readable a 1 = true) :
    region.contains a = true ∨ ∃ r ∈ rest, r.contains a = true := by
  simp [Memory.readable, regions] at h
  simpa using h

theorem writable_cons {mem : Memory} {region : Region} {rest : List Region} {a : Nat}
    (regions : mem.regions = region :: rest) (h : mem.writable a 1 = true) :
    region.contains a = true ∨ ∃ r ∈ rest, r.writable = true ∧ r.contains a = true := by
  simp [Memory.writable, regions] at h
  rcases h with h | h
  · exact .inl h.2
  · exact .inr h

/-- **The prologue leaves a state that agrees with Lin's entry.** -/
theorem entry_agrees (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (selOk : SelectOk fn instrs)
    (distinct : allDistinct (fn.params.map (SelCtx.ofFn fn).spot) = true)
    (fits : (Frame.ofFn fn).stackBytes + 8 * fn.params.length < 2 ^ 31)
    (env : MachEnv) (calls : CallEnv 64) (junk : Nat → Loc Reg → Word 64) (entry head mach : MachState)
    (rsp retAddr : BitVec 64) (need : Nat) (args : List (BitVec 64)) (linMem : Memory)
    (callerHidden : Nat → Bool) (lin : Lin.State (Loc Reg) 64)
    (hneed : (Frame.ofFn fn).stackBytes ≤ need)
    (ok : EntryOk entry.rip.toNat args retAddr need entry rsp)
    (view : MemView linMem entry.mem (fun a => callerHidden a || inRange (rsp.toNat + 8 - need) need a))
    (hlin : fn.entry (frameSetting env calls fn
        (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden) junk) args
      (withMachineBlock linMem entry.mem
        (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes + (Frame.ofFn fn).dataOffset)
        (Frame.ofFn fn).dataBytes) entry.world = some lin)
    (done : HeadDone (Frame.ofFn fn) rsp entry head)
    (values : ∀ i (h : i < fn.params.length) (h' : i < args.length),
        mach.spotValue ((SelCtx.ofFn fn).spot fn.params[i]) = some args[i])
    (writes : Writes (.r11 :: .r10 :: (fn.params.map (SelCtx.ofFn fn).spot).flatMap Spot.regs)
        ((fn.params.map (SelCtx.ofFn fn).spot).flatMap
          (Spot.words (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)))) head mach) :
    Agrees (SelCtx.ofFn fn) (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden) lin mach := by
  have ctxFrame : (SelCtx.ofFn fn).frame = Frame.ofFn fn := rfl
  have room := ok.stackRoom
  have noWrap := ok.noWrap
  have savedLen := savedRegs_length (Frame.ofFn fn)
  have dataBelow := (Frame.ofFn fn).data_below_saved
  have bodyLe : (Frame.ofFn fn).bodyBytes + 8 * (Frame.ofFn fn).savedRegs.length + 16 = (Frame.ofFn fn).stackBytes := by
    unfold Frame.stackBytes Frame.rbpOffset; omega
  have stackFits : (Frame.ofFn fn).stackBytes < 2 ^ 31 := by omega
  have bodyNat : (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)).toNat = (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) := by simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨vals, hvals, linPc, linVals, linWorld, linBytes, linRegions⟩ := fn_entry_some hlin
  -- the words the parameter moves write are spill slots, below the data block
  have privateWord : ∀ w ∈ (fn.params.map (SelCtx.ofFn fn).spot).flatMap
      (Spot.words (BitVec.ofNat 64 (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes))), (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) ≤ w ∧ w + 8 ≤ (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) + (Frame.ofFn fn).dataOffset := by
    intro w hw
    simp only [List.mem_flatMap, List.mem_map] at hw
    obtain ⟨_, ⟨loc, hloc, rfl⟩, hw⟩ := hw
    cases loc with
    | reg r => simp [SelCtx.spot, Spot.words] at hw
    | stack n =>
      simp only [SelCtx.spot, Spot.words, List.mem_singleton, Frame.spillMem] at hw
      subst hw
      have slot : n < (Frame.ofFn fn).spillSlots := by
        simpa [locOk, Frame.ofFn] using
          selOk.locs _ (List.mem_append_left _ hloc)
      have := (Frame.ofFn fn).spill_below_data n slot
      rw [wordAddr_nat, bodyNat]
      simp only [show (SelCtx.ofFn fn).frame = (Frame.ofFn fn) from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  -- the machine's bytes are the entry's, but for the saved area and the spill slots
  have savedBytes : ∀ a, ((rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) + (Frame.ofFn fn).dataOffset ≤ a ∨ a < (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes)) →
      mach.mem.bytes a = savedBytesOf (Frame.ofFn fn) entry rsp a := by
    intro a ha
    rw [writes.bytes a fun w hw => by have := privateWord w hw; omega, done.mem]
    rfl
  have entryBytes : ∀ a, ((rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) + (Frame.ofFn fn).dataOffset ≤ a ∧ a < (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) + (Frame.ofFn fn).bodyBytes) ∨ a < (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) ∨
      rsp.toNat ≤ a → mach.mem.bytes a = entry.mem.bytes a := by
    intro a ha
    rw [savedBytes a (by omega)]
    exact pushedMem_bytes_apart _ _ _ _ _ (by simp; omega) (by simp; omega)
  have regions : mach.mem.regions = entry.mem.regions := by
    rw [writes.regions, done.mem, pushedMem_regions]
  have stackWritable : ∀ a, rsp.toNat + 8 - need ≤ a → a < rsp.toNat + 8 →
      mach.mem.writable a 1 = true := fun a lo hi => by
    rw [writable_of_regions regions]; exact Memory.writable_sub room.2 (by omega) (by omega)
  have notWritten : ∀ r, r ∈ Reg.rsp :: Reg.rbp :: calleeSaved.filter (· ∉ (Frame.ofFn fn).savedRegs) →
      r ∉ Reg.r11 :: Reg.r10 :: (fn.params.map (SelCtx.ofFn fn).spot).flatMap Spot.regs := by
    intro r hr hin
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at hin
    rcases hin with rfl | rfl | ⟨_, ⟨loc, hloc, rfl⟩, hr'⟩
    · simp [calleeSaved] at hr
    · simp [calleeSaved] at hr
    · cases loc with
      | stack _ => simp [SelCtx.spot, Spot.regs] at hr'
      | reg r' =>
        simp only [SelCtx.spot, Spot.regs, List.mem_singleton] at hr'
        subst hr'
        have reserved := selOk.locs _ (List.mem_append_left _ hloc)
        simp only [List.mem_cons, List.mem_filter] at hr
        rcases hr with rfl | rfl | ⟨callee, notSaved⟩
        · simp [locOk, reservedRegs] at reserved
        · simp [locOk, reservedRegs] at reserved
        · have saved : r ∈ (Frame.ofFn fn).savedRegs := by
            simp only [Frame.ofFn, savedRegsOf, List.mem_filter, List.contains_iff_mem,
              List.mem_append, List.mem_flatMap]
            exact ⟨callee, .inl ⟨.reg r, hloc, by simp [locRegs]⟩⟩
          simp [saved] at notSaved
  have machRegs : ∀ r, r ∈ Reg.rsp :: Reg.rbp :: calleeSaved.filter (· ∉ (Frame.ofFn fn).savedRegs) →
      mach.regs r = head.regs r := fun r hr => writes.regs r (notWritten r hr)
  have frameAtRsp : (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden).rsp.toNat = (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes) := bodyNat
  refine
    { live := fun loc live => ?_
      rsp := (machRegs .rsp (by simp)).trans done.rspBody
      mem := ?_
      callerKept := fun a _ outside => by
        simp only [FrameAt.ofEntry, inRange_false] at outside
        exact entryBytes a (by omega)
      savedKept := fun a inSaved => by
        simp only [FrameAt.savedArea, inRange_true, frameAtRsp, ctxFrame] at inSaved
        exact savedBytes a (by omega)
      world := by rw [writes.world, done.world, linWorld]
      running := by rw [writes.exitStatus, done.exitStatus, ok.running]
      frameTop := by
        rw [frameAtRsp]; show _ + (Frame.ofFn fn).stackBytes = rsp.toNat + 8; omega
      stackWritable := ⟨by rw [frameAtRsp]; show rsp.toNat + 8 - need ≤ _; omega,
        by
          rw [writable_of_regions regions]
          simpa [FrameAt.ofEntry, show rsp.toNat + 8 - (rsp.toNat + 8 - need) = need by omega]
            using room.2⟩
      noWrap := by simp only [FrameAt.ofEntry]; omega
      defined := writes.defined done.defined
      regions := regions
      aligned := ok.aligned
      savedDefined := fun r hr => by
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [machRegs .rbp (by simp)]; exact done.rbp
        · by_cases w : r ∈ Reg.r11 :: Reg.r10 ::
              (fn.params.map (SelCtx.ofFn fn).spot).flatMap Spot.regs
          · apply writes.defRegs
            obtain ⟨ne, ne'⟩ := calleeSaved_ne hr
            rw [done.regs r ne ne']; exact ok.savedDefined r (by simp [hr])
          · rw [writes.regs r w]
            obtain ⟨ne, ne'⟩ := calleeSaved_ne hr
            rw [done.regs r ne ne']; exact ok.savedDefined r (by simp [hr])
      unsavedKept := fun r callee notSaved => by
        obtain ⟨ne, ne'⟩ := calleeSaved_ne callee
        rw [ctxFrame] at notSaved
        rw [machRegs r (by simp [callee, notSaved]), done.regs r ne ne']; rfl
      leaveView := fun a h => by
        rw [frameAtRsp, ctxFrame] at h
        have regs : (leaveFrame lin.mem (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes +
            (Frame.ofFn fn).dataOffset) (Frame.ofFn fn).dataBytes).regions = linMem.regions := by
          simp only [leaveFrame, linRegions, frameSetting, frameAtRsp]
          exact List.erase_cons_head _ _
        have := (view.readable a (by simpa [Memory.readable, regs] using h)).2
        simp only [Bool.or_eq_false_iff] at this
        simpa [FrameAt.ofEntry, show rsp.toNat + 8 - (rsp.toNat + 8 - need) = need by omega]
          using this.2 }
  · -- a live location at entry is a parameter, whose word the moves placed
    have check := selOk.live
    simp only [LiveInfo.check] at check
    split at check
    · cases check
    rename_i noOther
    rw [linPc] at live
    have inParams : loc ∈ fn.params := by
      apply contains_map_locIndex.mp
      apply Classical.byContradiction
      intro notIn
      apply noOther
      simp only [List.any_eq_true]
      exact ⟨locIndex loc, List.contains_iff_mem.mp live, by simpa using notIn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem inParams
    obtain ⟨len, get⟩ := setVals_getElem hvals
      (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup distinct))
    rw [linVals, get i hi (len ▸ hi)]
    exact values i hi (len ▸ hi)
  · -- Lin sees the data block and the caller's memory, which the prologue did not write
    have dataAddr : (frameSetting env calls fn
        (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden) junk).dataAddr =
        rsp.toNat + 8 - (Frame.ofFn fn).stackBytes + (Frame.ofFn fn).dataOffset := by
      simp only [frameSetting]; rw [frameAtRsp]
    have stackRange : ∀ a, inRange (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden).low
        ((FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden).top -
          (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden).low) a =
        inRange (rsp.toNat + 8 - need) need a := fun a => by
      simp only [FrameAt.ofEntry]; congr 1; omega
    have inData : ∀ a, (FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden).inData
        (SelCtx.ofFn fn).frame a = inRange (rsp.toNat + 8 - (Frame.ofFn fn).stackBytes +
          (Frame.ofFn fn).dataOffset) (Frame.ofFn fn).dataBytes a := fun a => by
      simp only [FrameAt.inData, frameAtRsp, ctxFrame]
    have outsideBlock : ∀ a, inRange (rsp.toNat + 8 - need) need a = false →
        lin.mem.bytes a = linMem.bytes a := fun a out => by
      rw [inRange_false] at out
      rw [linBytes]
      simp only [withMachineBlock]
      rw [ite_eq_right_iff.mpr (by omega)]
    rw [dataAddr, show fn.dataBytes = (Frame.ofFn fn).dataBytes from rfl] at linRegions
    refine ⟨fun a notHidden => ?_, fun a h => ?_, fun a h => ?_⟩
    · simp only [FrameAt.hidden, stackRange, inData] at notHidden
      split at notHidden
      · rename_i inStack
        simp only [Bool.not_eq_false', inRange_true] at notHidden inStack
        rw [entryBytes a (.inl (by omega)), linBytes]
        simp only [withMachineBlock]
        rw [ite_eq_left_iff.mpr (by omega)]
      · rename_i inStack
        simp only [Bool.not_eq_true] at inStack
        rw [outsideBlock a inStack, ← view.agree a
          (by simp only [Bool.or_eq_false_iff]; exact ⟨notHidden, inStack⟩)]
        rw [inRange_false] at inStack
        exact entryBytes a (by omega)
    · rcases readable_cons linRegions h with inBlock | ⟨region, mem, contains⟩
      · have inBlock := Region.contains_true inBlock
        simp only [frameRegion] at inBlock
        refine ⟨Memory.readable_of_writable (stackWritable a (by omega) (by omega)), ?_⟩
        simp only [FrameAt.hidden, stackRange, inData]
        rw [ite_eq_left_iff.mpr (fun h => absurd (inRange_true.mpr ⟨by omega, by omega⟩) h),
          inRange_true.mpr ⟨by omega, by omega⟩]
        rfl
      · have linReadable : linMem.readable a 1 = true := by
          simp only [Memory.readable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
            Nat.add_zero, List.any_eq_true]
          exact ⟨region, mem, contains⟩
        obtain ⟨machReadable, notHidden⟩ := view.readable a linReadable
        simp only [Bool.or_eq_false_iff] at notHidden
        refine ⟨by simpa [Memory.readable, regions] using machReadable, ?_⟩
        simp only [FrameAt.hidden, stackRange, notHidden.2]
        exact notHidden.1
    · rcases writable_cons linRegions h with inBlock | ⟨region, mem, writable, contains⟩
      · have inBlock := Region.contains_true inBlock
        simp only [frameRegion] at inBlock
        exact stackWritable a (by omega) (by omega)
      · have linWritable : linMem.writable a 1 = true := by
          simp only [Memory.writable, List.range_one, List.all_cons, List.all_nil, Bool.and_true,
            Nat.add_zero, List.any_eq_true, Bool.and_eq_true]
          exact ⟨region, mem, writable, contains⟩
        rw [writable_of_regions regions]
        exact view.writable a linWritable

/-! ## The prologue simulates Lin's entry -/

theorem movesCode_straight (scratch : Reg) (seq : List Move) :
    ∀ i ∈ movesCode scratch seq, i.isStraight = true := by
  intro i hi
  simp only [movesCode, List.mem_flatMap] at hi
  obtain ⟨⟨dst, src⟩, -, hi⟩ := hi
  cases dst <;> cases src <;> rename_i spot <;> try cases spot
  all_goals simp only [moveTo] at hi; try split at hi
  all_goals simp at hi; try rcases hi with rfl | rfl
  all_goals (try subst hi); rfl

theorem RspIn.widen {low high low' : Nat} {state : MachState} (h : RspIn low high state)
    (le : low' ≤ low) : RspIn low' high state := by
  obtain ⟨r, hr, lo, hi⟩ := h; exact ⟨r, hr, by omega, hi⟩

/-- **The prologue reaches an agreeing state.** From an entry under the C convention, the
selected instructions run the prologue to the start of the first pattern, in a state that agrees
with Lin's entry state on the caller's memory with the machine's bytes in the data block. -/
theorem selectEntry :
  ∀ (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) (env : MachEnv) (calls : CallEnv 64)
    (junk : Nat → Loc Reg → Word 64) (entry : MachState) (rsp retAddr : BitVec 64) (need : Nat)
    (args : List (BitVec 64)) (linMem : Memory) (callerHidden : Nat → Bool)
    (lin : Lin.State (Loc Reg) 64),
    select fn = .ok instrs → (Frame.ofFn fn).stackBytes ≤ need →
    EntryOk entry.rip.toNat args retAddr need entry rsp →
    MemView linMem entry.mem (fun a => callerHidden a || inRange (rsp.toNat + 8 - need) need a) →
    (∀ addr, entry.undef addr = false) →
    let frameAt := FrameAt.ofEntry (Frame.ofFn fn) entry rsp need callerHidden
    let setting := frameSetting env calls fn frameAt junk
    fn.entry setting args
      (withMachineBlock linMem entry.mem setting.dataAddr (Frame.ofFn fn).dataBytes) entry.world =
        some lin →
    ∃ mach : MachState, CodeStepsIn instrs frameAt.low frameAt.top 0 entry (patternStart fn 0) mach ∧
      Agrees (SelCtx.ofFn fn) frameAt lin mach := by
  intro fn instrs env calls junk entry rsp retAddr need args linMem callerHidden lin hsel hneed ok
    view defined frameAt setting hlin
  have selOk := select_ok hsel
  obtain ⟨pro, body, hpro, hbody, hinstrs⟩ := selOk.code
  obtain ⟨distinct, fits, paramCode, hparams, rfl⟩ := prologue_ok hpro
  simp only [List.length_map] at fits
  have room := ok.stackRoom
  have noWrap := ok.noWrap
  -- the head of the prologue, then the parameter moves
  obtain ⟨head, runHead, done, beforeHead⟩ := head_run fn entry rsp ok.rspAt ok.savedDefined
    (by omega) noWrap (Memory.writable_sub room.2 (by omega) (by omega)) defined
  have beforeHead : BeforeEach (prologueHead (Frame.ofFn fn)) entry
      (RspIn (rsp.toNat + 8 - need) (rsp.toNat + 8)) :=
    fun k st hk ran => (beforeHead k st hk ran).widen (by omega)
  have dataAddr : setting.dataAddr =
      rsp.toNat + 8 - (Frame.ofFn fn).stackBytes + (Frame.ofFn fn).dataOffset := by
    simp only [setting, frameAt, frameSetting, FrameAt.ofEntry, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [dataAddr] at hlin
  obtain ⟨vals, hvals, -⟩ := fn_entry_some hlin
  have len := (setVals_getElem hvals
    (List.Pairwise.of_map _ (fun _ _ h e => h (e ▸ rfl)) (allDistinct_nodup distinct))).1
  obtain ⟨mach, runParams, values, writes, beforeParams⟩ := params_run fn paramCode hparams
    distinct fits (fun loc hloc => selOk.locs loc (List.mem_append_left _ hloc)) entry head rsp
    retAddr need args ok len.symm hneed defined done
  refine ⟨mach, ?_, entry_agrees fn _ selOk distinct fits env calls junk entry head mach rsp
    retAddr need args linMem callerHidden lin hneed ok view hlin done values writes⟩
  -- the run of the whole prologue in `stepCode`
  have start : patternStart fn 0 = (prologueHead (Frame.ofFn fn) ++ paramCode).length := by
    simp [patternStart, hpro, selectCode, Except.toOption]; rfl
  rw [start, hinstrs, show (SelCtx.ofFn fn).frame = Frame.ofFn fn from rfl]
  show CodeStepsIn _ (rsp.toNat + 8 - need) (rsp.toNat + 8) _ _ _ _
  have run : execStraight (prologueHead (Frame.ofFn fn) ++ paramCode) entry = some mach := by
    rw [execStraight_append, runHead, Option.bind_some, runParams]
  have := codeSteps_straight (prologueHead (Frame.ofFn fn) ++ paramCode ++ body)
    (rsp.toNat + 8 - need) (rsp.toNat + 8) (prologueHead (Frame.ofFn fn) ++ paramCode) 0 entry mach
    (by
      intro i hi
      simp only [List.mem_append] at hi
      rcases hi with hi | hi
      · simp only [prologueHead, List.mem_append, List.mem_cons, List.mem_map,
          List.not_mem_nil, or_false] at hi
        rcases hi with (hi | ⟨_, -, rfl⟩) | hi
        · rcases hi with rfl | rfl <;> rfl
        · rfl
        · split at hi <;> simp at hi; subst hi; rfl
      · obtain ⟨seq, -, rfl⟩ := parallelMove_seq hparams
        exact movesCode_straight _ seq i hi)
    (fun i h => by rw [Nat.zero_add, List.getElem?_append_left h, List.getElem?_eq_getElem h])
    (fun k st hk ran => (beforeHead.append runHead beforeParams) k st hk ran)
    run
  simpa using this

end Millipede.X64
