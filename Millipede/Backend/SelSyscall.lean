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

/-- The moves of the registers a system call keeps to their save slots. -/
def saveMoves (t : SelTarget) (ctx : SelCtx t.Reg) (pc : Nat) (dst : Spot t.Reg) :
    List (Move (Spot t.Reg)) :=
  (t.kit.syscallKept ctx pc dst).map fun r =>
    { dst := .slot (t.kit.saveOffset ctx r), src := .loc (.reg r) }

/-- What the pattern of a system call is: the saves, the setup, the trap and the code after it,
the loads of the saved registers and the store of the result. -/
theorem selectSyscall_ok {t : SelTarget} {ctx : SelCtx t.Reg} {pc : Nat}
    {srcs : List (Src (Spot t.Reg))} {dst : Spot t.Reg} {pat : List t.Instr}
    (h : t.kit.selectSyscall ctx pc srcs dst = .ok pat) :
    ∃ setup, t.kit.syscallSetup ctx srcs = .ok setup ∧
      pat = t.kit.movesCode (t.saveMoves ctx pc dst) ++ setup ++ [t.kit.trap] ++ t.kit.trapPost ++
        (t.kit.syscallKept ctx pc dst).flatMap (fun r =>
          t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset ctx r)))) ++
        t.kit.moveTo dst (.loc (.reg t.kit.resultScratch)) := by
  simp only [SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i setup hsetup
  cases h
  exact ⟨setup, hsetup, by simp [saveMoves, MoveKit.movesCode, List.flatMap_map]⟩

/-- Reading each image of a list with `f`, when each reads as `g` gives it, reads the list `g`
gives. -/
theorem mapM_map_of_each {α β γ : Type} {f : β → Option γ} {h : α → β} {g : α → γ} :
    ∀ {xs : List α}, (∀ x ∈ xs, f (h x) = some (g x)) → (xs.map h).mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.map_cons, List.mapM_cons, each x (by simp),
      mapM_map_of_each fun y hy => each y (List.mem_cons_of_mem _ hy)]
    rfl

/-! ## Saving and loading the kept registers -/

/-- **The saves run.** From a state that agrees with Lin, the moves of the registers a system call
keeps to their save slots leave each slot holding its register's word, writing only scratch
registers and the save slots. -/
theorem saves_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {fn : Lin.Fn (Loc t.Reg)} {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64}
    {mach : t.State} (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin mach) {pc : Nat}
    {dst : Spot t.Reg} (slots : (t.frameOf fn).saveSlots = t.kit.saveOrder.length)
    (held : ∀ r ∈ t.kit.syscallKept (t.kit.ctxOf fn) pc dst, (t.regs mach r).isSome) :
    ∃ saved, t.Straight (t.kit.movesCode (t.saveMoves (t.kit.ctxOf fn) pc dst)) mach saved ∧
      (∀ r ∈ t.kit.syscallKept (t.kit.ctxOf fn) pc dst,
        t.spotValue saved (.slot (t.kit.saveOffset (t.kit.ctxOf fn) r)) = t.regs mach r) ∧
      ∃ regs, t.Writes regs ((t.kit.syscallKept (t.kit.ctxOf fn) pc dst).map fun r =>
          frameAt.sp.toNat + t.kit.saveOffset (t.kit.ctxOf fn) r) mach saved ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.scratch := by
  let ctx := t.kit.ctxOf fn
  let kept := t.kit.syscallKept ctx pc dst
  let seq := t.saveMoves ctx pc dst
  have inOrder : ∀ r ∈ kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have dataLe := (frame_words (t.frameOf fn)).2.2.2
  have offAt : ∀ r ∈ kept, t.kit.saveOffset ctx r % 8 = 0 ∧
      t.kit.saveOffset ctx r + 8 ≤ (t.frameOf fn).dataOffset := fun r hr => by
    have lt := List.idxOf_lt_length_of_mem (inOrder r hr)
    have := (frame_words (t.frameOf fn)).2.2.1 (t.kit.saveOrder.idxOf r) (by omega)
    simp only [ctx, SelKit.saveOffset, ctxOf_frame, Frame.saveOffset] at this ⊢; omega
  have at_ : ∀ r ∈ kept, t.kit.saveOrder[t.kit.saveOrder.idxOf r]? = some r := fun r hr => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (inOrder r hr)), List.getElem_idxOf]
  have dsts : seq.map (·.dst) = kept.map fun r => Spot.slot (t.kit.saveOffset ctx r) := by
    simp only [seq, saveMoves, List.map_map]; rfl
  have alloc := fun r (hr : r ∈ kept) => laws.allocatable_ok r (laws.saveOrder_ok r (inOrder r hr)).1
  let place : t.MoveSpots :=
    { base := frameAt.sp
      size := (t.frameOf fn).stackBytes
      spots := .reg t.kit.temp :: (kept.map Spot.reg ++ seq.map (·.dst))
      known := kept.map Spot.reg }
  let store : Spot t.Reg → BitVec 64 := fun s => (t.spotValue mach s).getD 0
  have moveOf : ∀ m ∈ seq, ∃ r ∈ kept, m = ⟨.slot (t.kit.saveOffset ctx r), .loc (.reg r)⟩ :=
    fun m hm => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm; exact ⟨r, hr, rfl⟩
  obtain ⟨saved, run, holds, regs, writes, which⟩ := movesCode_runs laws patterns place seq mach store
    { apart := SpotsApart.of_frame agrees.inBody.noWrap
        (fun r hr => by
          rcases List.mem_cons.mp hr with e | hr
          · cases e; exact .inr rfl
          rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨r', hr', e⟩ := List.mem_map.mp hr; cases e; exact .inl (alloc r hr').2
          · rw [dsts] at hr; obtain ⟨r', -, e⟩ := List.mem_map.mp hr; cases e)
        (fun o ho => by
          rcases List.mem_cons.mp ho with e | ho
          · cases e
          rcases List.mem_append.mp ho with ho | ho
          · obtain ⟨r', -, e⟩ := List.mem_map.mp ho; cases e
          · rw [dsts] at ho; obtain ⟨r, hr, e⟩ := List.mem_map.mp ho; cases e
            exact ⟨(offAt r hr).1, by show _ ≤ (t.frameOf fn).stackBytes; have := (offAt r hr).2; omega⟩)
      knownIn := fun s hs => List.mem_cons_of_mem _ (List.mem_append_left _ hs)
      dstsIn := fun m hm => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hm))
      dstOk := fun m hm => by
        obtain ⟨r, hr, rfl⟩ := moveOf m hm
        show _ ≤ (t.frameOf fn).stackBytes; have := (offAt r hr).2; omega
      holds := fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (held r hr)
        simp [store, spotValue, hv]
      body := agrees.inBody }
    (SpotsKnown.of_all _ _ fun m hm s e => by
      obtain ⟨r, hr, rfl⟩ := moveOf m hm; cases e; exact List.mem_map_of_mem hr)
  obtain ⟨done, -⟩ := execMoves_apart store seq
    (fun m hm m' hm' => by
      obtain ⟨r, -, rfl⟩ := moveOf m hm; obtain ⟨r', -, rfl⟩ := moveOf m' hm'; simp [Src.reads])
    (by
      rw [dsts, List.Nodup, List.pairwise_map]
      refine (laws.saveOrder_nodup.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb ne e => ne ?_
      have idx : t.kit.saveOrder.idxOf a = t.kit.saveOrder.idxOf b := by
        simp only [Spot.slot.injEq, SelKit.saveOffset, Frame.saveOffset] at e; omega
      have := at_ a ha; rw [idx, at_ b hb] at this; exact (Option.some.inj this).symm)
  refine ⟨saved, run, fun r hr => ?_, regs, ?_, fun r hr => ?_⟩
  · have hm : (⟨.slot (t.kit.saveOffset ctx r), .loc (.reg r)⟩ : Move (Spot t.Reg)) ∈ seq :=
      List.mem_map_of_mem (f := fun r => (⟨.slot (t.kit.saveOffset ctx r), .loc (.reg r)⟩ :
        Move (Spot t.Reg))) hr
    rw [holds _ (List.mem_append_right _ (List.mem_map_of_mem hm)), done _ hm]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (held r hr)
    simp [store, Src.eval, spotValue, hv]
  · refine writes.mono (fun r h => h) fun w hw => ?_
    rw [dsts] at hw
    simp only [spotWords, List.flatMap_map, List.mem_flatMap, List.mem_singleton] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact List.mem_map_of_mem hr
  · rcases which r hr with h | h
    · rw [dsts] at h; simp [spotRegs, List.flatMap_map] at h
    · exact h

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
      (.loc (.slot (offset r))) v body (.inl (alloc r (by simp))) hv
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

/-! ## The trap -/

/-- What the trap of a system call and the code after it leave, from `state` to `final`, as
`Patterns.trap_step` says of a call that does not end the process. This is proof-only evidence. -/
structure TrapRan (t : SelTarget) (state final : t.State) (out : CallOutcome 64) : Prop where
  /-- the stack pointer is kept -/
  sp : t.regs final t.sp = t.regs state t.sp
  /-- every register outside the save order and the scratch registers is kept -/
  regs : ∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs final r = t.regs state r
  /-- a register that holds a value still holds one -/
  defRegs : ∀ r, (t.regs state r).isSome → (t.regs final r).isSome
  /-- the memory is the call's -/
  mem : t.mem final = out.mem
  /-- no byte is undefined -/
  defined : ∀ a, t.undef final a = false
  /-- the events are the call's -/
  world : t.world final = out.world
  /-- the process is running -/
  running : t.exitStatus final = none

/-- **Agreement survives a system call's trap.** When the trap and the code after it leave what
`TrapRan` says of the machine's outcome of the call Lin makes, the machine agrees with Lin's state
past the code with the call's memory and events. -/
theorem Agrees.of_trap {t : SelTarget} (laws : t.Laws) {fn : Lin.Fn (Loc t.Reg)}
    {frameAt : t.FrameAt} {lin : Lin.State (Loc t.Reg) 64} {state final : t.State}
    {out out' : CallOutcome 64} (agrees : t.Agrees (t.kit.ctxOf fn) frameAt lin state)
    (view : SyscallView out out' (t.mem state) (frameAt.hidden (t.frameOf fn)))
    (ran : t.TrapRan state final out') (keepsRegions : out.mem.regions = lin.mem.regions) :
    t.Agrees (t.kit.ctxOf fn) frameAt
      { lin with pc := t.pastCode fn, mem := out.mem, world := out.world } final := by
  have frameTop := agrees.frameTop
  have low := agrees.stackWritable.1
  have regions : (t.mem final).regions = (t.mem state).regions := by rw [ran.mem]; exact view.regions
  have hiddenKept : ∀ a, frameAt.hidden (t.frameOf fn) a = true →
      (t.mem final).bytes a = (t.mem state).bytes a := fun a h => by
    rw [ran.mem]; exact view.hiddenKept a h
  exact
    { live := fun loc h => by simp [liveBefore_pastCode] at h
      sp := ran.sp.trans agrees.sp
      mem := by rw [ran.mem]; exact view.view
      callerKept := fun a caller outside => by
        rw [hiddenKept a (FrameAt.callerHidden_hidden caller outside)]
        exact agrees.callerKept a caller outside
      savedKept := fun a inSaved => by
        rw [hiddenKept a (FrameAt.savedArea_hidden inSaved frameTop low)]
        exact agrees.savedKept a inSaved
      world := ran.world.trans view.world
      running := ran.running
      frameTop := frameTop
      stackWritable := ⟨low, by rw [(access_of_regions regions _ _).2]; exact agrees.stackWritable.2⟩
      noWrap := agrees.noWrap
      defined := ran.defined
      regions := regions.trans agrees.regions
      aligned := agrees.aligned
      keptDefined := fun r hr => ran.defRegs r (agrees.keptDefined r hr)
      unsavedKept := fun r callee notSaved => by
        rw [ran.regs r (fun h => not_callee laws (.inl (laws.saveOrder_ok r h).2) callee)
          (fun h => not_callee laws (.inr h) callee)]
        exact agrees.unsavedKept r callee notSaved
      leaveView := fun a h => agrees.leaveView a (by
        simpa [leaveFrame, Memory.readable, keepsRegions] using h)
      entered := agrees.entered }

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
  have placed := at_.placed
  have ok := select_ok placed.selected
  have agrees := at_.at_.agrees
  let ctx := t.kit.ctxOf image.fn
  let kept := t.kit.syscallKept ctx lin.pc (ctx.spot dst)
  obtain ⟨pat, hpat, -, hat, hnext⟩ := pattern_at placed.selected hget
  have h : t.StepAt image.fn image.instrs frameAt lin mach (.syscall args dst) pat :=
    ⟨placed.selected, agrees, hget, hpat, hat, hnext⟩
  obtain ⟨setup, hsetup, shape⟩ := selectSyscall_ok hpat
  obtain ⟨outcome, result, hperform, hresult, rfl⟩ := lin_step_syscall hget hstep
  have frameTop : frameAt.sp.toNat + (t.frameOf image.fn).stackBytes = frameAt.top := agrees.frameTop
  have noWrap := agrees.noWrap
  have fw := frame_words (t.frameOf image.fn)
  have used : ∀ a ∈ args, ∀ l, a = .loc l → l ∈ usesOf (Lin.Instr.syscall args dst) :=
    fun a ha l e => List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
  have inOrder : ∀ r ∈ kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ kept) => (laws.saveOrder_ok r (inOrder r hr)).1
  have dstOk := h.locOk (loc := dst) (.inr (by simp [defsOf]))
  -- a save slot is below the spill slots and the data block
  have saveAt : ∀ r ∈ kept, (t.frameOf image.fn).saveOffset (t.kit.saveOrder.idxOf r) + 8 ≤
      (t.frameOf image.fn).dataOffset ∧ ∀ n, (t.frameOf image.fn).saveOffset
        (t.kit.saveOrder.idxOf r) + 8 ≤ (t.frameOf image.fn).spillOffset n := fun r hr => by
    have := List.idxOf_lt_length_of_mem (inOrder r hr)
    have slots := h.saveSlots laws (laws.frameConv_syscall args dst)
    rw [ctxOf_frame] at slots
    exact ⟨fw.2.2.1 _ (by omega), fun n => (fw.1 _ n).resolve_right (by omega)⟩
  -- the saves, which keep every location's spot
  obtain ⟨saved, runSaves, savedSlots, savesRegs, savesWrites, savesScratch⟩ :=
    saves_run laws patterns agrees (pc := lin.pc) (dst := ctx.spot dst)
      (h.saveSlots laws (laws.frameConv_syscall args dst))
      (fun r hr => h.keptHeld laws rfl r (List.mem_filter.mp hr).2)
  have savesKeep : ∀ loc, t.kit.locOk image.fn loc = true →
      t.spotValue saved (ctx.spot loc) = t.spotValue mach (ctx.spot loc) := fun loc locOk =>
    h.spotKept laws savesWrites runSaves.sp locOk
      (fun r e => savesWrites.regs r fun hr => ((locOk_spot laws locOk).2.1 r e).1 (savesScratch r hr))
      (fun n _ w hw => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
        have := (saveAt r hr).2 n
        simp only [SelKit.saveOffset, ctxOf_frame] at this ⊢; omega)
  -- the setup, from the operands, which the saves kept
  have bodySaved := agrees.inBody.of_writes savesWrites runSaves.sp
  obtain ⟨set, runSetup, ready, setupRegs, setupWrites, setupWhich⟩ := patterns.setup_runs ctx
    frameAt.sp saved args setup (Lin.Operand.evalList lin.vals args) hsetup bodySaved
    (fun a ha => h.operandOk a (used a ha))
    (mapM_map_of_each fun a ha => by
      rw [← h.srcValue laws a (used a ha)]
      cases a with
      | imm _ => rfl
      | loc l => exact savesKeep l (h.locOk (.inl (used _ ha l rfl))))
  -- the agreement before the trap, past the code
  have preWrites := savesWrites.trans setupWrites
  have notCallee : ∀ r ∈ savesRegs ++ setupRegs, r ∉ t.kit.conv.calleeSaved := fun r hr =>
    not_callee laws ((List.mem_append.mp hr).elim (fun h => .inr (savesScratch r h))
      fun h => (setupWhich r h).imp_left fun h => (laws.saveOrder_ok r h).2)
  rw [shape] at hat hnext
  have p1 := PieceAt.append hat
  have p2 := PieceAt.append p1.1
  have p3 := PieceAt.append p2.1
  have p4 := PieceAt.append p3.1
  let start := t.patternStart image.fn lin.pc
  let index := start + (t.kit.movesCode (t.saveMoves ctx lin.pc (ctx.spot dst)) ++ setup).length
  obtain ⟨first, hfirst, withinFirst⟩ := ((runSaves.append runSetup).codeSteps p4.1 agrees.spIn).machine
    laws (placed.placedIn at_.at_.codeIn) agrees.running (agrees.spIn.of_sp (runSaves.append runSetup).sp)
  rw [show codeAddr image.placement image.asm start = t.pc mach from at_.at_.pc.symm,
    laws.withPc_pc] at hfirst withinFirst
  let atTrap := t.withPc set (codeAddr image.placement image.asm index)
  have agreesTrap : t.Agrees ctx frameAt { lin with pc := t.pastCode image.fn } atTrap :=
    (agrees.of_writes (lin' := { lin with pc := t.pastCode image.fn }) ⟨⟨_, _, preWrites, fun r hr callee => absurd callee (notCallee r hr),
      fun w hw => by
        simp only [List.append_nil] at hw
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
        have := (saveAt r hr).1
        exact ⟨by omega, by simp only [SelKit.saveOffset, ctxOf_frame] at this ⊢; omega⟩⟩,
      (runSaves.append runSetup).sp⟩ ⟨rfl, rfl⟩ fun loc h => by
        simp [liveBefore_pastCode] at h).withPc laws _
  -- the trap, which makes on the machine the call Lin makes on its view
  obtain ⟨out', machPerform, sv⟩ := perform_view agreesTrap.mem hperform
  obtain ⟨keepsRegions, number, rest, result', call, hvals, results', worldEq, name⟩ :=
    perform_shape hperform
  obtain ⟨next, hstepT, spNext, worldNext, exits, notExits⟩ := patterns.trap_step image.env
    image.placement image.instrs image.asm atTrap index _ out'
    (placed.placedIn ((placed.placedIn at_.at_.codeIn).of_kept
      (MemKept.of_stepN laws first hfirst)).codeIn)
    (by have := p4.2 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at this; exact this)
    (laws.pc_withPc _ _) agreesTrap.running ((laws.trapReady_withPc _ _ _).mpr ready)
    agreesTrap.defined (by rw [agreesTrap.world]; exact machPerform)
  have stepped : t.stepN image.env (first + 1) mach = some next := by
    rw [stepN_add, hfirst, Option.bind_some]
    show t.stepN image.env 1 atTrap = some next; simp [stepN, hstepT]
  have spIn : t.SpIn frameAt.low frameAt.top next := agreesTrap.spIn.of_sp spNext
  have within := withinFirst.append hfirst (SpWithin.one agreesTrap.spIn hstepT spIn)
  rw [hvals] at exits notExits
  by_cases ends : linuxSyscallExits number.toNat = true
  · -- the call ends the process, with Lin's events
    exact ⟨first + 1, next, stepped, within, .inr ⟨exits ends,
      by rw [worldNext, sv.world]; exact List.prefix_refl _,
      ⟨number.toNat, by simp [worldNext, sv.world, worldEq, name], ends⟩⟩⟩
  obtain ⟨running, pcNext, final, runPost, resultHeld, regsKept, defRegs, memFinal, undefFinal,
    worldFinal, exitFinal⟩ := notExits (by simpa using ends)
  have ran : t.TrapRan atTrap final out' :=
    ⟨runPost.sp.trans spNext, regsKept, defRegs, memFinal, undefFinal, worldFinal, exitFinal⟩
  have agreesSys := agreesTrap.of_trap laws sv ran keepsRegions
  -- a frame word below the data block keeps across the trap
  have trapSlot : ∀ o, o + 8 ≤ (t.frameOf image.fn).dataOffset →
      t.spotValue final (.slot o) = t.spotValue saved (.slot o) := fun o below => by
    rw [← setupWrites.slot_apart (runSetup.sp.trans bodySaved.sp) bodySaved.sp bodySaved.defined
      (by simp)]
    have spSet : t.regs set t.sp = some frameAt.sp := (runSaves.append runSetup).sp.trans agrees.sp
    simp only [spotValue, agreesSys.sp, spSet, Option.bind_some, wordAt,
      wordAt_addr _ (show frameAt.sp.toNat + o < 2 ^ 64 by omega)]
    have := load8_congr (t := t) (state := atTrap) (state' := final)
      (addr := frameAt.sp.toNat + o) (by rw [memFinal]; exact sv.regions)
      (fun i lt => by
        rw [memFinal]; exact sv.hiddenKept _ (FrameAt.private_byte (frame := t.frameOf image.fn)
          (w := frameAt.sp.toNat + o) ⟨by omega, by omega⟩ (by omega) (by omega) frameTop
          agrees.stackWritable.1).2.1)
      (fun i _ => by rw [undefFinal, agreesTrap.defined])
    rw [this]; simp only [atTrap, load8, anyUndef, laws.mem_withPc, laws.undef_withPc]; rfl
  -- the kept registers back from their save slots
  obtain ⟨restored, runRestores, restoredRegs, writtenR, writesR, whichR⟩ := restores_run laws
    patterns (t.kit.saveOffset ctx) kept final agreesSys.inBody keptAlloc fun r hr => by
      rw [trapSlot _ (by simp only [SelKit.saveOffset, ctx, ctxOf_frame]; exact (saveAt r hr).1),
        savedSlots r hr]
      exact h.keptHeld laws rfl r (List.mem_filter.mp hr).2
  -- the result to the destination
  have resultKept : t.regs restored t.kit.resultScratch = some result := by
    rw [writesR.regs _ fun hr => ?_, resultHeld, sv.results, hresult]; rfl
    rcases whichR _ hr with h | h
    · exact (laws.allocatable_ok _ (keptAlloc _ h)).2 laws.resultScratch_scratch
    · rcases laws.resultScratch_kept with e | e
      · exact h.2.1 e
      · exact h.2.2 e
  obtain ⟨after, runResult, holds, writtenF, writesF, whichF⟩ := patterns.moveTo_runs frameAt.sp
    (t.frameOf image.fn).stackBytes restored (ctx.spot dst) (.loc (.reg t.kit.resultScratch)) result
    (agreesSys.inBody.of_writes writesR runRestores.sp) (locOk_spot laws dstOk).1 resultKept
  -- the code after the trap, in `stepCode` and so on the machine
  have tailAt : PieceAt image.instrs (t.kit.trapPost ++ ((kept.flatMap fun r =>
      t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset ctx r)))) ++
      t.kit.moveTo (ctx.spot dst) (.loc (.reg t.kit.resultScratch)))) (index + 1) := by
    have := (PieceAt.append (first := t.kit.movesCode (t.saveMoves ctx lin.pc (ctx.spot dst)) ++
      setup ++ [t.kit.trap]) (by simpa only [List.append_assoc] using hat)).2
    simpa [index, Nat.add_assoc] using this
  have tailRun := (runPost.append (runRestores.append runResult)).codeSteps tailAt spIn
  rw [show index + 1 + _ = t.patternStart image.fn (lin.pc + 1) by rw [hnext]; simp [index, ctx, kept]; omega]
    at tailRun
  refine Reached.done laws placed ⟨stepped, within, pcNext, running,
    ((placed.placedIn at_.at_.codeIn).of_kept (MemKept.of_stepN laws _ stepped)).codeIn⟩ tailRun ?_
  -- the state after the pattern agrees with Lin's after the call
  have spRestored : t.regs restored t.sp = some frameAt.sp := runRestores.sp.trans agreesSys.sp
  have succ : lin.pc + 1 ∈ successors ctx.live.code lin.pc
      (instrIndex t.kit.locIndex (.syscall args dst)) := by
    simp [StepAt.successors_next _ _ _ (Lin.Instr.syscall args dst) trivial]
  refine agreesSys.of_writes ⟨⟨_, _, writesR.trans writesF, fun r hr callee => ?_, fun w hw => ?_⟩,
    (runRestores.append runResult).sp⟩ ⟨rfl, rfl⟩ fun loc live => ?_
  · -- a callee-saved register written is the destination's, which the prologue saves
    rcases List.mem_append.mp hr with h | h
    · exact ((whichR r h).elim (fun h => not_callee laws (.inl (laws.saveOrder_ok r (inOrder r h)).2))
        fun h => not_callee laws (.inr h.1)) callee |>.elim
    · rcases whichF r h with h | ⟨rfl, -⟩ | h
      · left
        cases dst with
        | reg d =>
          simp only [SelCtx.spot, spotRegs, List.mem_singleton] at h; subst h
          exact defs_saved laws hget (by simp [defsOf]) callee
        | stack _ => simp [SelCtx.spot, spotRegs] at h
      · exact (not_callee laws (.inr laws.moveScratch_scratch) callee).elim
      · exact (not_callee laws (.inr h.1) callee).elim
  · -- the word written is the destination's spill slot
    simp only [List.nil_append] at hw
    cases dst with
    | reg _ => simp [SelCtx.spot, spotWords] at hw
    | stack n =>
      simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; subst hw
      have := ((locOk_spot laws dstOk).2.2 n rfl).2
      exact ⟨by omega, by rw [ctxOf_frame]; omega⟩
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
    rw [writesF.regs r fun h => by
      rcases whichF r h with h | ⟨rfl, -⟩ | h
      · cases dst with
        | reg d => simp only [SelCtx.spot, spotRegs, List.mem_singleton] at h; subst h; exact isDst rfl
        | stack _ => simp [SelCtx.spot, spotRegs] at h
      · exact notScratch laws.moveScratch_scratch
      · exact notScratch h.1]
    by_cases inK : r ∈ kept
    · rw [restoredRegs r inK, trapSlot _ (by
        simp only [SelKit.saveOffset, ctx, ctxOf_frame]; exact (saveAt r inK).1), savedSlots r inK]
    -- a register not kept is not in the save order, so neither the code nor the trap writes it
    have notSave : r ∉ t.kit.saveOrder := fun hs => inK (List.mem_filter.mpr ⟨hs, by
      simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨liveAfterAt_of_succ hget succ live, ?_⟩
      cases dst with
      | reg d =>
        simp only [SelCtx.spot, Spot.isReg, beq_eq_false_iff_ne]; exact fun e => isDst (by rw [e])
      | stack _ => rfl⟩)
    rw [writesR.regs r fun h => (whichR r h).elim inK fun h => notScratch h.1,
      ran.regs r notSave notScratch, laws.regs_withPc, preWrites.regs r fun h =>
        (List.mem_append.mp h).elim (fun h => notScratch (savesScratch r h))
          fun h => (setupWhich r h).elim notSave notScratch]
  | stack n =>
    have spill := (locOk_spot laws locOk).2.2 n rfl
    show t.spotValue after (.slot ((t.frameOf image.fn).spillOffset n)) =
      t.spotValue mach (.slot ((t.frameOf image.fn).spillOffset n))
    rw [writesF.slot_apart (runResult.sp.trans spRestored) spRestored
        (writesR.defined agreesSys.defined) fun w hw => ?_,
      writesR.slot_apart spRestored agreesSys.sp agreesSys.defined (by simp), trapSlot _ spill.2]
    · exact savesKeep (.stack n) locOk
    cases dst with
    | reg _ => simp [SelCtx.spot, spotWords] at hw
    | stack n' =>
      simp only [SelCtx.spot, spotWords, List.mem_singleton] at hw; subst hw
      have := fw.2.1 n n' fun e => isDst (by rw [e])
      have := ((locOk_spot laws dstOk).2.2 n' rfl).2
      have : ctx.frame.spillOffset n' = (t.frameOf image.fn).spillOffset n' := rfl
      rw [wordAt_addr _ (by omega)]; omega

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
