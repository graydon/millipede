module

public import Millipede.Target.X64.SelMem

/-!
# Moves on the machine and the prologue

The first part proves that the code `parallelMove` gives runs on the machine as the moves say,
when the moves name registers and words of the frame addressed from `rsp`. `parallelMove_runs`
says that every destination ends holding its source's word from before the first move, and that
every other register but the temporary and the scratch register, and every byte outside the
destination words, keep their values. It rests on `parallelMoveGo_correct`, on
`parallelMoveGo_reads`, which says that the ordered moves read only words already known, and on
`movesCode_runs`, which runs the code of a sequence of moves one move at a time.
-/

@[expose] public section

namespace Millipede.X64

/-! ## Words of the frame -/

/-- The address of the word `[rsp + disp]` of `m` when `rsp` holds `rspValue`. -/
def wordAddr (rspValue : BitVec 64) (m : Mem) : Nat := (rspValue + BitVec.ofInt 64 m.disp).toNat

theorem addr_wordAddr {state : MachState} {rspValue : BitVec 64} {m : Mem}
    (held : state.regs .rsp = some rspValue) (base : m.base = .rsp) :
    state.addr m = some (wordAddr rspValue m) := by
  simp [MachState.addr, base, held, wordAddr]

theorem Memory.writable_congr {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) : mem'.writable addr count = mem.writable addr count := by
  simp [Memory.writable, regions]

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

/-- **A sequence of moves runs as `execMoves` says.** The code of moves between spots of a set
laid out as `SpotsApart` says, each reading a spot that holds its word or that an earlier move
wrote, leaves every such spot holding the word `execMoves` gives, and writes nothing but the
destinations and the scratch register. -/
theorem movesCode_runs {scratch : Reg} {rspValue : BitVec 64} {spots : List Spot}
    (apart : SpotsApart scratch rspValue spots) :
    ∀ (seq : List Move) (known : List Spot) (state : MachState) (store : Spot → BitVec 64),
      (∀ m ∈ seq, m.dst ∈ spots) → (∀ s ∈ known, s ∈ spots) →
      (∀ m ∈ seq, ∀ word, m.dst = .mem word →
        state.mem.writable (wordAddr rspValue word) 8 = true) →
      SpotsKnown known seq → SpotsHold state store known →
      state.regs .rsp = some rspValue → (∀ a, state.undef a = false) →
      ∃ final, execStraight (movesCode scratch seq) state = some final ∧
        SpotsHold final (execMoves store seq) (known ++ seq.map (·.dst)) ∧
        Writes (scratch :: (seq.map (·.dst)).flatMap Spot.regs)
          ((seq.map (·.dst)).flatMap (Spot.words rspValue)) state final := by
  intro seq
  induction seq with
  | nil =>
    intro known state store _ _ _ _ holds _ _
    exact ⟨state, rfl, by simpa [execMoves] using holds, (Writes.refl state).mono (by simp) (by simp)⟩
  | cons move rest ih =>
    intro known state store dstsIn knownIn writable known' holds held defined
    obtain ⟨srcKnown, restKnown⟩ := known'
    -- the first move
    obtain ⟨first, runFirst, valueFirst, writesFirst⟩ :=
      moveTo_runs apart move (dstsIn move (by simp)) state store (writable move (by simp))
        (fun s hs => ⟨knownIn s (srcKnown s hs), holds s (srcKnown s hs)⟩) held
    have firstIn : ∀ d ∈ [move.dst], d ∈ spots := by simpa using dstsIn move (by simp)
    have holdsFirst : SpotsHold first (move.exec store) (move.dst :: known) := by
      intro s hs
      by_cases same : s = move.dst
      · subst same; simpa [Move.exec] using valueFirst
      · have hs' : s ∈ known := by simpa [same] using hs
        rw [Writes.spotValue_apart (dsts := [move.dst]) (by simpa using writesFirst) apart firstIn
          held defined s (knownIn s hs') (by simpa using same), holds s hs']
        simp [Move.exec, same]
    have notRsp := apart.rsp_not_written firstIn
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at notRsp
    -- the rest
    obtain ⟨final, runRest, holdsRest, writesRest⟩ :=
      ih (move.dst :: known) first (move.exec store) (fun m hm => dstsIn m (by simp [hm]))
        (fun s hs => by
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact dstsIn move (by simp)
          · exact knownIn s hs)
        (fun m hm word hw => by
          rw [Memory.writable_congr writesFirst.regions]
          exact writable m (by simp [hm]) word hw)
        restKnown holdsFirst ((writesFirst.regs .rsp notRsp).trans held)
        (writesFirst.defined defined)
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

/-- **The parallel move runs on the machine.** When `parallelMove` gives code for moves with
distinct destinations, none of them the temporary, between spots of a set laid out as
`SpotsApart` says, reading spots that hold their words, the code leaves every destination
holding its source's word from before, every other known spot but the temporary holding its
word, and writes nothing but the destinations, the temporary and the scratch register. -/
theorem parallelMove_runs {temp scratch : Reg} {rspValue : BitVec 64} {spots : List Spot}
    (apart : SpotsApart scratch rspValue spots) (tempIn : Spot.reg temp ∈ spots)
    (moves : List Move) (code : List Instr) (ran : parallelMove temp scratch moves = .ok code)
    (distinct : (moves.map (·.dst)).Nodup) (noTemp : ∀ m ∈ moves, m.dst ≠ .reg temp)
    (dstsIn : ∀ m ∈ moves, m.dst ∈ spots) (known : List Spot) (knownIn : ∀ s ∈ known, s ∈ spots)
    (srcsKnown : ∀ m ∈ moves, ∀ s, m.src = .loc s → s ∈ known)
    (state : MachState) (store : Spot → BitVec 64)
    (writable : ∀ m ∈ moves, ∀ word, m.dst = .mem word →
      state.mem.writable (wordAddr rspValue word) 8 = true)
    (holds : SpotsHold state store known) (held : state.regs .rsp = some rspValue)
    (defined : ∀ a, state.undef a = false) :
    ∃ final, execStraight code state = some final ∧
      (∀ m ∈ moves, final.spotValue m.dst = some (m.src.eval store)) ∧
      (∀ s ∈ known, s ∉ moves.map (·.dst) → s ≠ .reg temp →
        final.spotValue s = some (store s)) ∧
      Writes (scratch :: temp :: (moves.map (·.dst)).flatMap Spot.regs)
        ((moves.map (·.dst)).flatMap (Spot.words rspValue)) state final := by
  -- the guards of `parallelMove` pass, and the code is that of the ordered moves
  let kept := moves.filter fun move => !move.src.reads move.dst
  have keptIn : ∀ m ∈ kept, m ∈ moves := fun m hm => (List.mem_filter.mp hm).1
  obtain ⟨seq, hgo, rfl⟩ : ∃ seq, parallelMoveGo temp (2 * kept.length + 1) kept = .ok seq ∧
      code = movesCode scratch seq := by
    simp only [parallelMove] at ran
    split at ran
    · simp at ran
    split at ran
    · simp at ran
    split at ran
    · simp at ran
    cases hgo : parallelMoveGo temp (2 * kept.length + 1) kept with
    | error _ => simp [kept, hgo, Functor.map, Except.map] at ran
    | ok seq =>
      simp only [kept, hgo, Functor.map, Except.map, Except.ok.injEq] at ran
      exact ⟨seq, rfl, ran.symm⟩
  have keptDistinct : (kept.map (·.dst)).Nodup := distinct.sublist (List.filter_sublist.map _)
  have done := parallelMoveGo_correct temp _ kept seq store keptDistinct
    (fun m hm => noTemp m (keptIn m hm)) hgo
  obtain ⟨knownSeq, dstsSeq, writtenSeq⟩ := parallelMoveGo_reads temp _ kept seq known hgo
    (fun m hm => srcsKnown m (keptIn m hm))
  have seqDst : ∀ m ∈ seq, (∃ m' ∈ moves, m'.dst = m.dst) ∨ m.dst = .reg temp := by
    intro m hm
    rcases dstsSeq m hm with h | h
    · simp only [List.mem_map] at h
      obtain ⟨m', hm', e⟩ := h
      exact .inl ⟨m', keptIn m' hm', e⟩
    · exact .inr h
  obtain ⟨final, run, holdsFinal, writes⟩ := movesCode_runs apart seq known state store
    (fun m hm => by
      rcases seqDst m hm with ⟨m', hm', e⟩ | e
      · exact e ▸ dstsIn m' hm'
      · exact e ▸ tempIn)
    knownIn
    (fun m hm word hw => by
      rcases seqDst m hm with ⟨m', hm', e⟩ | e
      · exact writable m' hm' word (e.trans hw)
      · rw [hw] at e; cases e)
    knownSeq holds held defined
  -- a known spot that no kept move writes keeps its word
  have keepsOthers : ∀ s ∈ known, s ∉ kept.map (·.dst) → s ≠ .reg temp →
      final.spotValue s = some (store s) := by
    intro s hs notDst notTemp
    rw [holdsFinal s (by simp [hs]), done.others s notDst notTemp]
  refine ⟨final, run, fun m hm => ?_, fun s hs notDst notTemp =>
    keepsOthers s hs (fun h => notDst ((List.filter_sublist.map _).subset h)) notTemp, ?_⟩
  · by_cases selfMove : m.src.reads m.dst = true
    · -- a move of a spot to itself was dropped, and no other move writes the spot
      have srcIs := (Src.reads_iff _ _).mp selfMove
      rw [srcIs, keepsOthers m.dst (srcsKnown m hm _ srcIs) ?_ (noTemp m hm)]
      · rfl
      · intro h
        simp only [List.mem_map] at h
        obtain ⟨m', hm', e⟩ := h
        have := nodup_map_inj distinct (keptIn m' hm') hm e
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

end Millipede.X64
