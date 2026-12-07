module

public import Millipede.Backend.SelCall

/-!
# The pattern of a system call

`syscall_pattern` proves that the pattern of a Lin `syscall` simulates Lin's step. The pattern
stores the registers of the save order live after the call to their save slots, puts the number
and the arguments where the trap reads them, traps, and after the trap loads the saved registers
back and stores the result to the destination. A call that ends the process ends the run there,
with Lin's events. `perform_view` shows that the call Lin makes on its view of memory is the
machine's, and `select_call` joins `call_pattern` and `syscall_pattern`.
-/

@[expose] public section

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## A system call seen through Lin's view of memory -/

/-- A system call keeps the regions, gives one result word and appends one event, the call of the
number its first argument word holds. -/
theorem perform_shape {width : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {args : List (Word width)} {out : CallOutcome width}
    (perform : spec.perform oracle world mem args = some out) :
    out.mem.regions = mem.regions ∧ ∃ number rest result call, args = number :: rest ∧
      out.results = [result] ∧ out.world = world ++ [call] ∧
      call.call.name = .syscall number.toNat := by
  unfold SyscallSpec.perform at perform
  split at perform
  · cases perform
  simp only at perform
  split at perform
  · cases perform
    exact ⟨by split <;> rfl, _, _, _, _, rfl, rfl, rfl, rfl⟩
  · cases perform

/-- The machine's outcome `out'` of a system call is Lin's outcome `out` seen through the view that
hides `hidden`, with the regions and the hidden bytes of the machine's memory before. This is
proof-only evidence. -/
structure SyscallView (out out' : CallOutcome 64) (machMem : Memory) (hidden : Nat → Bool) :
    Prop where
  /-- the same result words -/
  results : out'.results = out.results
  /-- the same events -/
  world : out'.world = out.world
  /-- Lin's memory after the call is a view of the machine's -/
  view : MemView out.mem out'.mem hidden
  /-- the regions are the machine's before the call -/
  regions : out'.mem.regions = machMem.regions
  /-- the hidden bytes are the machine's before the call -/
  hiddenKept : ∀ a, hidden a = true → out'.mem.bytes a = machMem.bytes a

/-- The buffers of a call that Lin's memory lets through are accessible on the machine, and its
input buffers hold the machine's bytes. -/
theorem view_buffers {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) :
    buffers.accessible args machMem = true ∧
      (buffers.inputs.flatMap fun buf => machMem.readBytes (buf.addr args) buf.len) =
        buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr args) buf.len := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access ⊢
  refine ⟨⟨fun buf hbuf => readable_iff.mpr fun i lt =>
      (view.readable _ (readable_iff.mp (access.1 buf hbuf) i lt)).1,
    fun buf hbuf => writable_iff.mpr fun i lt =>
      view.writable _ (writable_iff.mp (access.2 buf hbuf) i lt)⟩,
    congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)⟩
  exact List.map_congr_left fun i hi =>
    view.agree _ (view.readable _ (readable_iff.mp (access.1 buf hbuf) i (by simpa using hi))).2

/-- **A system call Lin makes on its view is the machine's.** When Lin's memory is a view of the
machine's, a system call that Lin's memory lets through is let through by the machine's, reads
the same bytes, and so makes the same event and writes the same answer, where Lin sees it. -/
theorem perform_view {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {linMem machMem : Memory} {hidden : Nat → Bool} (view : MemView linMem machMem hidden)
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (perform : spec.perform oracle world linMem args = some out) :
    ∃ out', spec.perform oracle world machMem args = some out' ∧
      SyscallView out out' machMem hidden := by
  unfold SyscallSpec.perform at perform ⊢
  split at perform
  · cases perform
  rename_i number rest
  simp only at perform ⊢
  by_cases access : (spec.buffers number.toNat (rest.map (·.toNat))).accessible
    (rest.map (·.toNat)) linMem = true
  rotate_left
  · simp [access] at perform
  simp only [access, ↓reduceIte, Option.some.injEq] at perform
  subst perform
  obtain ⟨machAccess, inputs⟩ := view_buffers view access
  simp only [machAccess, ↓reduceIte, inputs]
  refine ⟨_, rfl, rfl, rfl, ?_, by split <;> rfl, fun a hidden' => ?_⟩
  · -- the answer is written at the same buffer on both sides, which Lin sees
    split
    · exact view
    · refine ⟨fun a notHidden => ?_, fun a h => view.readable a (by
        simpa [Memory.readable, Memory.writeBytes] using h), fun a h => view.writable a (by
        simpa [Memory.writable, Memory.writeBytes] using h)⟩
      simp only [Memory.writeBytes]
      split
      · rfl
      · exact view.agree a notHidden
  · split
    · rfl
    · rename_i buf hbuf
      have writable : linMem.writable (buf.addr (rest.map (·.toNat))) buf.len = true := by
        simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access
        exact access.2 buf (by simp [SyscallBuffers.writes, hbuf])
      simp only [Memory.writeBytes, List.length_take]
      split
      · rename_i inside
        rw [MemView.visibleOfWritable view writable inside.1 (by omega)] at hidden'
        cases hidden'
      · rfl

/-! ## The pattern -/

/-- What Lin's step at a system call does: the system call gives an outcome with one result word,
which the destination takes, and the memory and the events are the outcome's. -/
theorem lin_step_syscall {L : Type} [DecidableEq L] {setting : Lin.Setting L 64}
    {code : List (Lin.Instr L)} {lin lin' : Lin.State L 64} {args : List (Lin.Operand L)} {dst : L}
    (hget : code[lin.pc]? = some (.syscall args dst))
    (h : Lin.step setting code lin = some (.running lin')) :
    ∃ outcome result, setting.syscalls.perform setting.oracle lin.world lin.mem
        (Lin.Operand.evalList lin.vals args) = some outcome ∧ outcome.results = [result] ∧
      lin' = { lin with pc := lin.pc + 1, vals := Lin.setVal lin.vals dst result,
                        mem := outcome.mem, world := outcome.world, calls := lin.calls + 1 } := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  rename_i outcome hperform
  obtain ⟨-, _, _, result, _, -, hresult, -⟩ := perform_shape hperform
  rw [hresult] at h
  simp only [Lin.setVals, Option.map_some, Option.some.injEq, Lin.Config.running.injEq] at h
  exact ⟨outcome, result, hperform, hresult, h.symm⟩

/-- What the pattern of a system call is: the saves, the setup, the trap and the code after it,
the loads of the saved registers and the store of the result. -/
theorem selectSyscall_ok {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat}
    {srcs : List (Src (Spot t.Reg))} {dst : Spot t.Reg} {pat : List t.Instr}
    (h : t.kit.selectSyscall ctx pc srcs dst = .ok pat) :
    ∃ setup, t.kit.syscallSetup ctx srcs = .ok setup ∧
      pat = (t.kit.syscallKept ctx pc dst).flatMap (fun r =>
          t.kit.moveTo (.slot (t.kit.saveOffset ctx r)) (.loc (.reg r))) ++ setup ++ [t.kit.trap] ++
        t.kit.trapPost ++
        (t.kit.syscallKept ctx pc dst).flatMap (fun r =>
          t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset ctx r)))) ++
        t.kit.moveTo dst (.loc (.reg t.kit.resultScratch)) := by
  simp only [SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i setup hsetup
  cases h
  exact ⟨setup, hsetup, rfl⟩

/-- Reading the images of a list with `f` gives the list `g` gives, when each reads so. -/
theorem mapM_map_of_each {α β γ : Type} {f : β → Option γ} {h : α → β} {g : α → γ} :
    ∀ {xs : List α}, (∀ x ∈ xs, f (h x) = some (g x)) → (xs.map h).mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.map_cons, List.mapM_cons, each x (by simp),
      mapM_map_of_each fun y hy => each y (List.mem_cons_of_mem _ hy)]
    rfl

/-! ## Saving and loading the kept registers -/

/-- **Stores of registers to frame words run**: from a state in the body of a frame, the moves
of registers that are not scratch registers to distinct frame words at multiples of eight leave
each word holding its register's word, writing only scratch registers and those words. -/
theorem stores_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {base : BitVec 64}
    {size : Nat} (offset : t.Reg → Nat) :
    ∀ (regs : List t.Reg) (state : t.State), t.InBody base size state →
      (∀ r ∈ regs, offset r % 8 = 0 ∧ offset r + 8 ≤ size ∧ (t.regs state r).isSome ∧
        r ∉ t.kit.conv.scratch) → (regs.map offset).Nodup →
      ∃ next, t.Straight (regs.flatMap fun r => t.kit.moveTo (.slot (offset r)) (.loc (.reg r)))
          state next ∧
        (∀ r ∈ regs, t.spotValue next (.slot (offset r)) = t.regs state r) ∧
        ∃ written, t.Writes written (regs.map fun r => base.toNat + offset r) state next ∧
          ∀ r ∈ written, r ∈ t.kit.conv.scratch
  | [], state, _, _, _ => ⟨state, .nil _, by simp, [], Writes.refl _, by simp⟩
  | r :: rest, state, body, each, nodup => by
    obtain ⟨h8, fits, held, notScratch⟩ := each r (by simp)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp held
    obtain ⟨mid, run, value, written, writes, which⟩ := patterns.moveTo_runs base size state
      (.slot (offset r)) (.loc (.reg r)) v body fits
      (fun _ e hs => by cases e; exact absurd hs notScratch) hv
    have scratch : ∀ r' ∈ written, r' ∈ t.kit.conv.scratch := fun r' h => by
      rcases which r' h with h | ⟨rfl, -⟩ | h
      · simp [spotRegs] at h
      · exact laws.moveScratch_scratch
      · exact h.1
    have kept : ∀ r' ∈ rest, t.regs mid r' = t.regs state r' := fun r' h =>
      writes.regs r' fun hw => (each r' (by simp [h])).2.2.2 (scratch r' hw)
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at nodup
    obtain ⟨next, runRest, valuesRest, writtenRest, writesRest, whichRest⟩ := stores_run laws
      patterns offset rest mid (body.of_writes writes run.sp)
      (fun r' h => by rw [kept r' h]; exact each r' (by simp [h])) nodup.2
    refine ⟨next, by simpa using run.append runRest, fun r' hr' => ?_, written ++ writtenRest,
      by simpa [spotWords] using writes.trans writesRest, fun r' h => ?_⟩
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · -- the first word, apart from the words the rest writes
        have := body.noWrap
        rw [writesRest.slot_apart (runRest.sp.trans (run.sp.trans body.sp)) (run.sp.trans body.sp)
          (writes.defined body.defined) fun w hw => ?_, value, hv]
        obtain ⟨r'', hr'', rfl⟩ := List.mem_map.mp hw
        have := each r'' (by simp [hr''])
        have := nodup.1 r'' hr''
        rw [wordAt_addr _ (by omega)]; omega
      · rw [valuesRest r' hr', kept r' hr']
    · exact (List.mem_append.mp h).elim (scratch r') (whichRest r')

/-- **Loads of registers from frame words run**: each register gets the word its frame word holds,
and only the registers and scratch registers other than the temporary and `moveScratch` are
written, which keeps a result waiting in `resultScratch`. -/
theorem restores_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {base : BitVec 64}
    {size : Nat} (offset : t.Reg → Nat) :
    ∀ (regs : List t.Reg) (state : t.State), t.InBody base size state →
      (∀ r ∈ regs, r ∈ t.kit.conv.allocatable) →
      (∀ r ∈ regs, (t.spotValue state (.slot (offset r))).isSome) →
      ∃ next, t.Straight (regs.flatMap fun r => t.kit.moveTo (.reg r) (.loc (.slot (offset r))))
          state next ∧
        (∀ r ∈ regs, t.regs next r = t.spotValue state (.slot (offset r))) ∧
        ∃ written, t.Writes written [] state next ∧ ∀ r ∈ written, r ∈ regs ∨
          (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch)
  | [], state, _, _, _ => ⟨state, .nil _, by simp, [], Writes.refl _, by simp⟩
  | r :: rest, state, body, alloc, held => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (held r (by simp))
    obtain ⟨mid, run, value, written, writes, which⟩ := patterns.moveTo_runs base size state (.reg r)
      (.loc (.slot (offset r))) v body (.inl (alloc r (by simp))) (fun _ e => by cases e) hv
    simp only [spotWords] at writes
    have same : ∀ o, t.spotValue mid (.slot o) = t.spotValue state (.slot o) := fun o =>
      writes.slot_apart (run.sp.trans body.sp) body.sp body.defined (by simp)
    obtain ⟨next, runRest, valuesRest, writtenRest, writesRest, whichRest⟩ :=
      restores_run laws patterns offset rest mid (body.of_writes writes run.sp)
        (fun r' h => alloc r' (by simp [h])) (fun r' h => by rw [same]; exact held r' (by simp [h]))
    refine ⟨next, by simpa using run.append runRest, fun r' hr' => ?_, written ++ writtenRest,
      writes.trans writesRest, fun r' hr' => ?_⟩
    · by_cases inRest : r' ∈ rest
      · rw [valuesRest r' inRest, same]
      obtain rfl : r' = r := by simpa [inRest] using hr'
      rw [writesRest.regs r' fun h => (whichRest r' h).elim inRest fun h' =>
        (laws.allocatable_ok r' (alloc r' (by simp))).2 h'.1, hv]
      simpa [spotValue] using value
    · rcases List.mem_append.mp hr' with h | h
      · rcases which r' h with h | ⟨-, _, e⟩ | h
        · exact .inl (by simp_all [spotRegs])
        · cases e
        · exact .inr h
      · exact (whichRest r' h).imp_left (List.mem_cons_of_mem _)

/-! ## The system call -/

/-- **The pattern of a system call simulates Lin's step.** From a state that agrees with Lin at a
`syscall`, at the start of its pattern, the machine keeps the registers of the save order live
after the call in their save slots, places the number and the arguments, and traps. When the call
ends the process the run ends there with Lin's events; otherwise the machine loads the kept
registers back and stores the result to the destination, reaching the start of the next pattern
in a state that agrees with Lin's state after the call. -/
theorem syscall_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {image : t.SelImage} {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) 64}
    {mach : t.State} (at_ : t.CallStepAt image frameAt lin lin' mach)
    {args : List (Lin.Operand (Loc t.Reg))} {dst : Loc t.Reg}
    (hget : image.fn.code[lin.pc]? = some (.syscall args dst)) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have ok := select_ok at_.placed.selected
  have agrees := at_.at_.agrees
  let ctx := t.kit.ctxOf image.fn
  let kept := t.kit.syscallKept ctx lin.pc (ctx.spot dst)
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at at_.placed.selected hget
  have h : t.StepAt image.fn image.instrs frameAt lin mach (.syscall args dst) pat :=
    ⟨at_.placed.selected, agrees, hget, hpat, hat, hnext⟩
  obtain ⟨setup, hsetup, shape⟩ := selectSyscall_ok hpat
  obtain ⟨outcome, result, hperform, hresult, rfl⟩ := lin_step_syscall hget hstep
  have frameTop : frameAt.sp.toNat + (t.frameOf image.fn).stackBytes = frameAt.top := agrees.frameTop
  have noWrap := agrees.noWrap
  have fw := frame_words (t.frameOf image.fn)
  have spillData : (t.frameOf image.fn).spillOffset 0 ≤ (t.frameOf image.fn).dataOffset := by
    simp only [Frame.spillOffset, Frame.dataOffset, roundUp16]; omega
  have used : ∀ a ∈ args, ∀ l, a = .loc l → l ∈ usesOf (Lin.Instr.syscall args dst) :=
    fun a ha l e => List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
  have inOrder : ∀ r ∈ kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ kept) => (laws.saveOrder_ok r (inOrder r hr)).1
  have dstOk := h.locOk (loc := dst) (.inr (by simp [defsOf]))
  -- a save slot is below the spill slots
  have saveAt : ∀ r ∈ kept, ∀ n, t.kit.saveOffset ctx r % 8 = 0 ∧
      t.kit.saveOffset ctx r + 8 ≤ (t.frameOf image.fn).spillOffset n := fun r hr n => by
    have := List.idxOf_lt_length_of_mem (inOrder r hr)
    have slots := h.saveSlots laws (laws.frameConv_syscall args dst)
    simp only [SelKit.saveOffset, Frame.saveOffset, Frame.spillOffset, ctx, ctxOf_frame] at slots ⊢
    omega
  -- the saves, to distinct save slots, which keep every location's spot
  have idxAt : ∀ r ∈ kept, t.kit.saveOrder[t.kit.saveOrder.idxOf r]? = some r := fun r hr => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (inOrder r hr)), List.getElem_idxOf]
  obtain ⟨saved, runSaves, savedSlots, savesRegs, savesWrites, savesScratch⟩ :=
    stores_run laws patterns (t.kit.saveOffset ctx) kept mach agrees.inBody
      (fun r hr => ⟨(saveAt r hr 0).1, by
        have := (saveAt r hr 0).2; have := fw.2.2.2; simp only [ctxOf_frame]; omega,
        h.keptHeld laws rfl r (List.mem_filter.mp hr).2,
        (laws.allocatable_ok r (keptAlloc r hr)).2⟩)
      (by
        rw [List.Nodup, List.pairwise_map]
        refine (laws.saveOrder_nodup.sublist List.filter_sublist).imp_of_mem
          fun {a b} ha hb ne e => ne ?_
        have idx : t.kit.saveOrder.idxOf a = t.kit.saveOrder.idxOf b := by
          simp only [SelKit.saveOffset, Frame.saveOffset] at e; omega
        have := idxAt a ha; rw [idx, idxAt b hb] at this; exact (Option.some.inj this).symm)
  -- the setup, from the operands, which the saves kept
  have bodySaved := agrees.inBody.of_writes savesWrites runSaves.sp
  obtain ⟨set, runSetup, ready, setupRegs, setupWrites, setupWhich⟩ := patterns.setup_runs ctx
    frameAt.sp saved args setup (Lin.Operand.evalList lin.vals args) hsetup bodySaved
    (fun a ha => h.operandOk a (used a ha))
    (mapM_map_of_each fun a ha => by
      rw [← h.srcValue laws a (used a ha)]
      cases a with
      | imm _ => rfl
      | loc l =>
        have locOk := h.locOk (.inl (used _ ha l rfl))
        exact h.spotKept laws savesWrites runSaves.sp locOk (fun r e => savesWrites.regs r fun hr =>
            ((locOk_spot laws locOk).2.1 r e).1 (savesScratch r hr))
          fun n _ w hw => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
            have := (saveAt r hr n).2; omega)
  have preWrites := savesWrites.trans setupWrites
  have notCallee : ∀ r ∈ savesRegs ++ setupRegs, r ∉ t.kit.conv.calleeSaved := fun r hr =>
    not_callee laws ((List.mem_append.mp hr).elim (fun h => .inr (savesScratch r h))
      fun h => (setupWhich r h).imp_left fun h => (laws.saveOrder_ok r h).2)
  rw [shape] at hat hnext
  refine around_done laws at_ ⟨by simpa using hat, by simpa using hnext⟩
    ⟨runSaves.append runSetup, _, _, preWrites, (runSaves.append runSetup).sp, notCallee,
      fun w hw => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa using hw)
        have := (saveAt r hr 0).2; omega⟩
    fun instr codeIn pre => ?_
  -- the trap, which makes on the machine the call Lin makes on its view
  have agreesTrap := agrees_at_call agrees pre
  obtain ⟨out', machPerform, sv⟩ := perform_view agreesTrap.mem hperform
  obtain ⟨keepsRegions, number, rest, result', call, hvals, results', worldEq, name⟩ :=
    perform_shape hperform
  obtain ⟨next, hstepT, spNext, worldNext, exits, notExits⟩ := patterns.trap_step image.env
    image.placement image.instrs image.asm _ _ _ out'
    (at_.placed.placedIn (by rwa [laws.mem_withPc])) instr (laws.pc_withPc _ _) agreesTrap.running
    ((laws.trapReady_withPc _ _ _).mpr ready) agreesTrap.defined
    (by rw [agreesTrap.world]; exact machPerform)
  have spIn : t.SpIn frameAt.low frameAt.top next := agreesTrap.spIn.of_sp spNext
  have within := SpWithin.one agreesTrap.spIn hstepT spIn
  rw [hvals] at exits notExits
  by_cases ends : linuxSyscallExits number.toNat = true
  · -- the call ends the process, with Lin's events
    exact ⟨1, next, congrArg (Option.bind · (t.stepN image.env 0)) hstepT, within, .inr ⟨exits ends, by rw [worldNext, sv.world]; exact List.prefix_refl _,
      ⟨number.toNat, by simp [worldNext, sv.world, worldEq, name], ends⟩⟩⟩
  obtain ⟨running, pcNext, final, runPost, resultHeld, regsKept, defRegs, memFinal, undefFinal,
    worldFinal, exitFinal⟩ := notExits (by simpa using ends)
  -- the trap keeps the frame
  have trapKept : t.FrameKept frameAt (t.frameOf image.fn) _ final outcome.mem :=
    ⟨runPost.sp.trans spNext, fun r callee => regsKept r
      (fun h => not_callee laws (.inl (laws.saveOrder_ok r h).2) callee)
      (fun h => not_callee laws (.inr h) callee), fun r _ h => defRegs r h,
      by rw [memFinal]; exact sv.view, fun a h _ => by rw [memFinal]; exact sv.hiddenKept a h,
      by rw [memFinal]; exact sv.regions, undefFinal, exitFinal⟩
  have agreesSys := agreesTrap.past trapKept (worldFinal.trans sv.world) keepsRegions
  have trapSlot : ∀ r ∈ kept, t.spotValue final (.slot (t.kit.saveOffset ctx r)) = t.regs mach r :=
    fun r hr => by
      rw [trapKept.slot agreesTrap (by have := (saveAt r hr 0).2; omega),
        ← savedSlots r hr, ← setupWrites.slot_apart (runSetup.sp.trans bodySaved.sp) bodySaved.sp
          bodySaved.defined (by simp)]
      simp [spotValue, wordAt, load8, anyUndef, laws.regs_withPc, laws.mem_withPc, laws.undef_withPc]
  -- the kept registers back from their save slots
  obtain ⟨restored, runRestores, restoredRegs, writtenR, writesR, whichR⟩ := restores_run laws
    patterns (t.kit.saveOffset ctx) kept final agreesSys.inBody keptAlloc fun r hr => by
      rw [trapSlot r hr]; exact h.keptHeld laws rfl r (List.mem_filter.mp hr).2
  -- the result to the destination
  have resultKept : t.regs restored t.kit.resultScratch = some result := by
    rw [writesR.regs _ fun hr => ?_, resultHeld, sv.results, hresult]; rfl
    rcases whichR _ hr with h | h
    · exact (laws.allocatable_ok _ (keptAlloc _ h)).2 laws.resultScratch_scratch
    · exact laws.resultScratch_kept.elim h.2.1 h.2.2
  obtain ⟨after, runResult, holds, writtenF, writesF, whichF⟩ := patterns.moveTo_runs frameAt.sp
    (t.frameOf image.fn).stackBytes restored (ctx.spot dst) (.loc (.reg t.kit.resultScratch)) result
    (agreesSys.inBody.of_writes writesR runRestores.sp) (locOk_spot laws dstOk).1
    (fun _ e _ => by cases e; exact laws.resultScratch_kept) resultKept
  have postF : ∀ r ∈ writtenF, Loc.reg r = dst ∨ r ∈ t.kit.conv.scratch := fun r h => by
    rcases whichF r h with h | ⟨rfl, -⟩ | h
    · cases dst <;> simp_all [SelCtx.spot, spotRegs]
    · exact .inr laws.moveScratch_scratch
    · exact .inr h.1
  refine ⟨1, next, congrArg (Option.bind · (t.stepN image.env 0)) hstepT, within, .inl ⟨pcNext, after,
    by simpa using runPost.append (runRestores.append runResult), ?_⟩⟩
  -- the state after the pattern agrees with Lin's after the call
  have around : t.Around image.fn frameAt lin [dst] mach _ final after outcome.mem :=
    ⟨agrees, pre, trapKept, ⟨_, by simpa [spotWords] using writesR.trans writesF,
      fun r hr callee => by
        rcases List.mem_append.mp hr with h | h
        · exact absurd callee (not_callee laws ((whichR r h).imp
            (fun h => (laws.saveOrder_ok r (inOrder r h)).2) (·.1)))
        · exact (postF r h).elim (by simp [·]) fun h => absurd callee (not_callee laws (.inr h))⟩,
      (runRestores.append runResult).sp, by simpa using dstOk,
      fun r hr callee => defs_saved laws hget (by simpa [defsOf] using hr) callee⟩
  have succ : lin.pc + 1 ∈ successors ctx.live.code lin.pc
      (instrIndex t.kit.locIndex (.syscall args dst)) := by
    simp [StepAt.successors_next _ _ _ (Lin.Instr.syscall args dst) trivial]
  refine around.agrees_after laws (worldFinal.trans sv.world) rfl keepsRegions fun loc live => ?_
  -- the destination holds the result, and every other live location kept its word
  by_cases isDst : loc = dst
  · subst isDst; simpa [Lin.setVal] using holds
  have before := ((liveAt laws ok hget).after _ succ loc live).resolve_left (by simp [defsOf, isDst])
  have locOk := live_locOk laws ok before
  show t.spotValue after (ctx.spot loc) = some (Lin.setVal lin.vals dst result loc)
  rw [show Lin.setVal lin.vals dst result loc = lin.vals loc by simp [Lin.setVal, isDst],
    ← agrees.live loc before]
  cases loc with
  | reg r =>
    obtain ⟨notScratch, notReserved⟩ := (locOk_spot laws locOk).2.1 r rfl
    show t.regs after r = t.regs mach r
    rw [writesF.regs r fun h => (postF r h).elim (fun e => isDst e) notScratch]
    by_cases inK : r ∈ kept
    · rw [restoredRegs r inK, trapSlot r inK]
    -- a register not kept is not in the save order, so neither the code nor the trap writes it
    have notSave : r ∉ t.kit.saveOrder := fun hs => inK (List.mem_filter.mpr ⟨hs, by
      simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨liveAfterAt_of_succ hget succ live, ?_⟩
      cases dst with
      | reg d =>
        simp only [SelCtx.spot, Spot.isReg, beq_eq_false_iff_ne]; exact fun e => isDst (by rw [e])
      | stack _ => rfl⟩)
    rw [writesR.regs r fun h => (whichR r h).elim inK fun h => notScratch h.1,
      regsKept r notSave notScratch, laws.regs_withPc, preWrites.regs r fun h =>
        (List.mem_append.mp h).elim (fun h => notScratch (savesScratch r h))
          fun h => (setupWhich r h).elim notSave notScratch]
  | stack n => exact around.slot (by simpa using isDst) ((locOk_spot laws locOk).2.2 n rfl).1

/-- Whether a Lin instruction calls a symbol or the system. -/
def instrCalls {L : Type} : Lin.Instr L → Bool
  | .call .. | .syscall .. => true
  | _ => false

/-- **A call or a system call simulates Lin's step on the machine.** From a machine state that
agrees with Lin's state at a call or a system call, at the address of its pattern, the machine
runs to the address of the next pattern in a state that agrees with Lin's state after the call,
or ends the process at an `exit` whose events begin Lin's. -/
theorem select_call {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns) {image : t.SelImage}
    {frameAt : t.FrameAt} {lin lin' : Lin.State (Loc t.Reg) 64} {mach : t.State}
    (at_ : t.CallStepAt image frameAt lin lin' mach)
    (kind : (image.fn.code[lin.pc]?).any instrCalls = true) :
    ∃ steps mach', t.CallStepDone image frameAt lin' mach steps mach' := by
  cases hget : image.fn.code[lin.pc]? with
  | none => simp [hget] at kind
  | some instr =>
    rw [hget] at kind
    cases instr <;> simp [instrCalls] at kind
    case call => exact call_pattern laws patterns at_ hget
    case syscall => exact syscall_pattern laws patterns at_ hget

end SelTarget

end Millipede.Backend
