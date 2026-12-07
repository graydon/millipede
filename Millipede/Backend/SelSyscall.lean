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

/-- A word the operands of a list hold, read with `f`, is the list of their words. -/
theorem mapM_of_each {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = some (g x)) → xs.mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, h x (by simp), mapM_of_each fun y hy => h y (List.mem_cons_of_mem _ hy)]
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

end SelTarget

end Millipede.Backend
