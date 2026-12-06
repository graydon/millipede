module

public import Millipede.Backend.SelEntry

/-!
# The return pattern

`selectReturn` proves that from a state that agrees with Lin at a `ret`, the machine moves the
result words to the result registers with `parallelMove_runs`, runs the epilogue but its return
as the target's `Patterns.leave_runs` says, which gives the kept registers their values at entry
back from the saved area that `Agrees.savedKept` keeps, and returns with `Patterns.ret_step`.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-- Lin returns only at a `ret`, with the words of its operands, its memory without the data
block's region, and its events. -/
theorem step_returned {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {state : Lin.State L 64} {dataAddr dataBytes : Nat}
    {out : Lin.Returned 64}
    (h : (Lin.step setting code state).map (Lin.Config.leave dataAddr dataBytes) =
      some (.returned out)) :
    ∃ vals, code[state.pc]? = some (.ret vals) ∧
      out.outcome.results = Lin.Operand.evalList state.vals vals ∧
      out.outcome.mem = leaveFrame state.mem dataAddr dataBytes ∧
      out.outcome.world = state.world := by
  simp only [Lin.step] at h
  split at h
  · simp at h
  rename_i instr hget
  cases instr
  case ret vals =>
    simp only [Option.map_some, Lin.Config.leave, Option.some.injEq, Lin.Config.returned.injEq] at h
    exact ⟨vals, hget, by rw [← h], by rw [← h], by rw [← h]⟩
  all_goals
    simp only [Lin.State.next, Lin.State.jump, Option.map_eq_some_iff] at h
    obtain ⟨config, hconfig, hleave⟩ := h
    cases config
    · simp [Lin.Config.leave] at hleave
    first
    | (simp at hconfig; done)
    | (simp only [Lin.State.jump] at hconfig; simp at hconfig; done)
    | (split at hconfig <;> simp at hconfig <;> done)
    | (split at hconfig <;> simp only [Lin.State.jump] at hconfig <;> simp at hconfig <;> done)

/-- What the pattern of a return is: the results, as many as the result registers take, moved
at once, then the epilogue and the return. -/
theorem selectRet_ok {t : SelTarget} {ctx : SelCtx t.Reg} {srcs : List (Src (Spot t.Reg))}
    {pat : List t.Instr} (h : t.kit.selectRet ctx srcs = .ok pat) :
    srcs.length ≤ t.kit.conv.results.length ∧ ∃ code,
      t.kit.parallelMove t.kit.temp (regMoves t.kit.conv.results srcs) = .ok code ∧
      pat = code ++ t.kit.leave ctx.frame ++ [t.kit.ret] := by
  simp only [SelKit.selectRet, bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i few
  split at h
  · cases h
  rename_i code hcode
  cases h
  exact ⟨by simp at few; omega, code, hcode, rfl⟩

/-- The first components of a zip with a list without repeats have no repeats. -/
theorem nodup_zip_fst {α β : Type} : ∀ {l₁ : List α}, l₁.Nodup → ∀ (l₂ : List β),
    ((l₁.zip l₂).map Prod.fst).Nodup
  | [], _, _ => by simp
  | a :: rest, h, l₂ => by
    cases l₂ with
    | nil => simp
    | cons b l₂ =>
      simp only [List.zip_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => (List.nodup_cons.mp h).1 ?_, nodup_zip_fst (List.nodup_cons.mp h).2 l₂⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      exact e ▸ (List.of_mem_zip hp).1

/-- **The result moves run.** At a `ret`, from a state that agrees with Lin, the parallel move of
the result words leaves each in its result register, writing no memory and nothing but the
result registers and scratch registers. -/
theorem return_moves {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {instrs : List t.Instr} (ok : t.SelectOk fn instrs)
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {vals : List (Lin.Operand (Loc t.Reg))}
    (hget : fn.code[lin.pc]? = some (.ret vals)) {code : List t.Instr}
    (hcode : t.kit.parallelMove t.kit.temp
      (regMoves t.kit.conv.results (vals.map (t.kit.ctxOf fn).src)) = .ok code) :
    ∃ moved, t.Straight code mach moved ∧
      (∀ i (h : i < vals.length) (h' : i < t.kit.conv.results.length),
        t.regs moved t.kit.conv.results[i] = some (vals[i].eval lin.vals)) ∧
      ∃ regs, t.Writes regs [] mach moved ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.results ∨ r ∈ t.kit.conv.scratch := by
  let srcs := vals.map (t.kit.ctxOf fn).src
  let moves := regMoves t.kit.conv.results srcs
  let known := (usesOf (Lin.Instr.ret vals)).map (t.kit.ctxOf fn).spot
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (t.kit.conv.results.map Spot.reg ++ known)
      known := known }
  have live := (liveAt laws ok hget).reads
  have fw := frame_words (t.frameOf fn)
  have inBody := agrees.inBody
  have useIn : ∀ v ∈ vals, ∀ l, v = .loc l → l ∈ usesOf (Lin.Instr.ret vals) :=
    fun v hv l e => List.mem_flatMap.mpr ⟨v, hv, by simp [e, operandLocs]⟩
  have moveOf : ∀ m ∈ moves, ∃ i, ∃ (h : i < vals.length) (h' : i < t.kit.conv.results.length),
      m = { dst := .reg t.kit.conv.results[i], src := (t.kit.ctxOf fn).src vals[i] } := by
    intro m hm
    obtain ⟨⟨r, src⟩, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    simp only [List.length_zip, Nat.lt_min] at hi
    exact ⟨i, by simpa [srcs] using hi.2, hi.1, by rw [← e.1, ← e.2]; simp [srcs]⟩
  have resultOk := fun r (h : r ∈ t.kit.conv.results) =>
    laws.allocatable_ok r (laws.results_ok r h).1
  have knownLoc : ∀ s ∈ known, ∃ loc ∈ usesOf (Lin.Instr.ret vals), s = (t.kit.ctxOf fn).spot loc ∧
      t.kit.locOk fn loc = true := fun s hs =>
    let ⟨loc, hloc, e⟩ := List.mem_map.mp hs
    ⟨loc, hloc, e.symm, live_locOk laws ok (live loc hloc)⟩
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue mach s).getD 0
  have srcEval : ∀ i (h : i < vals.length), ((t.kit.ctxOf fn).src vals[i]).eval store =
      vals[i].eval lin.vals := by
    intro i h
    cases hv : vals[i] with
    | loc l =>
      simp [store, Src.eval, SelCtx.src, Lin.Operand.eval,
        agrees.live l (live l (useIn _ (List.getElem_mem h) l hv))]
    | imm value => rfl
  obtain ⟨moved, run, done⟩ := parallelMove_runs laws patterns place moves
    { tempIn := List.mem_cons_self ..
      distinct := by
        have : moves.map (·.dst) = ((t.kit.conv.results.zip srcs).map Prod.fst).map Spot.reg := by
          simp [moves, regMoves]
        rw [this]
        exact List.Pairwise.map Spot.reg (fun _ _ h e => h (Spot.reg.inj e))
          (nodup_zip_fst laws.results_nodup srcs)
      noTemp := fun m hm e => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact (resultOk _ (List.getElem_mem h')).2 (by rw [Spot.reg.inj e]; exact laws.temp_scratch)
      srcsKnown := fun m hm s hs => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        cases hv : vals[i] with
        | loc l =>
          simp only [hv, SelCtx.src] at hs; cases hs
          exact List.mem_map_of_mem (useIn _ (List.getElem_mem h) l hv)
        | imm _ => simp [hv, SelCtx.src] at hs }
    (store := store)
    { apart :=
        { regs := fun r hr => by
            rcases List.mem_cons.mp hr with e | hr
            · cases e; exact .inr rfl
            rcases List.mem_append.mp hr with hr | hr
            · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (resultOk r hr').2
            · obtain ⟨loc, -, e, locOk⟩ := knownLoc _ hr
              cases loc with
              | reg _ => cases e; exact .inl ((locOk_spot laws locOk).2.1 _ rfl).1
              | stack _ => cases e
          apart := fun o o' ho ho' ne _ => by
            have spill : ∀ o, Spot.slot o ∈ place.spots → ∃ n, n < (t.frameOf fn).spillSlots ∧
                o = (t.frameOf fn).spillOffset n := fun o h => by
              rcases List.mem_cons.mp h with e | h
              · cases e
              rcases List.mem_append.mp h with h | h
              · obtain ⟨_, -, e⟩ := List.mem_map.mp h; cases e
              · obtain ⟨loc, -, e, locOk⟩ := knownLoc _ h
                cases loc with
                | reg _ => cases e
                | stack n => cases e; exact ⟨n, ((locOk_spot laws locOk).2.2 n rfl).1, rfl⟩
            obtain ⟨n, hn, rfl⟩ := spill o ho
            obtain ⟨n', hn', rfl⟩ := spill o' ho'
            have := (t.frameOf fn).spill_below_data n hn
            have := fw.2.2.2
            have noWrap : frameAt.sp.toNat + (t.frameOf fn).stackBytes < 2 ^ 64 := inBody.noWrap
            show (frameAt.sp + _).toNat + 8 ≤ frameAt.sp.toNat + _ ∨
              frameAt.sp.toNat + _ + 8 ≤ (frameAt.sp + _).toNat
            rw [wordAt_addr _ (by omega)]
            have := fw.2.1 n n' (fun e => ne (by rw [e])); omega }
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_right _ hs)
      dstsIn := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (List.getElem_mem h')))
      dstOk := fun m hm => by
        obtain ⟨i, h, h', rfl⟩ := moveOf m hm
        exact .inl (laws.results_ok _ (List.getElem_mem h')).1
      holds := fun s hs => by
        obtain ⟨loc, hloc, rfl, -⟩ := knownLoc s hs
        simp [store, agrees.live loc (live loc hloc)]
      body := inBody }
    hcode
  obtain ⟨regs, writes, which⟩ := done.writes
  refine ⟨moved, run, fun i h h' => ?_, regs, ?_, fun r hr => ?_⟩
  · have := done.dsts _ (show { dst := .reg t.kit.conv.results[i], src := (t.kit.ctxOf fn).src vals[i] }
      ∈ moves from List.mem_map.mpr ⟨(t.kit.conv.results[i], srcs[i]'(by simpa [srcs] using h)),
        List.mem_iff_getElem.mpr ⟨i, by simp [srcs]; omega, by simp⟩, by simp [srcs]⟩)
    rw [srcEval i h] at this
    exact this
  · refine writes.mono (fun r h => h) fun w hw => ?_
    obtain ⟨d, hd, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, h, h', rfl⟩ := moveOf m hm
    simp [spotWords] at hw
  · rcases which r hr with hr | hr
    · obtain ⟨d, hd, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hd
      obtain ⟨i, h, h', rfl⟩ := moveOf m hm
      simp only [spotRegs, List.mem_singleton] at hr; subst hr
      exact .inl (List.getElem_mem h')
    · exact .inr hr

end SelTarget

end Millipede.Backend
