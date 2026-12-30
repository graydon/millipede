module

public import Millipede.Backend.SelCall

/-!
# The pattern of a system call

`syscall_pattern` proves that the pattern of a Lin `syscall` simulates Lin's step. The pattern
stores the registers of the save order live after the call to their save slots, puts the number
and the arguments where the trap reads them, traps, and after the trap loads the saved registers
back and stores the result to the destination. A call that ends the process ends the run there,
with Lin's events. `perform_view` shows that the call Lin makes on its view of memory is the
machine's.
-/

namespace Millipede.Backend

namespace SelTarget

open Millipede.Lin (Loc)

/-! ## A system call seen through Lin's view of memory -/

/-- Shape of a successful `SyscallSpec.perform` call, where the argument list starts with the
syscall number, one result word is returned, and one syscall event is appended to the world. This
is proof-only evidence. -/
public structure PerformCall {width : Nat} (world : World) (args : List (Word width))
    (out : CallOutcome width) (number : Word width) (rest : List (Word width)) (result : Word width)
    (call : Event) : Prop where
  /-- the argument list starts with the syscall number followed by the remaining arguments -/
  argsEq : args = number :: rest
  /-- the outcome carries a single result word -/
  resultsEq : out.results = [result]
  /-- the outcome appends one event to the world -/
  worldEq : out.world = world ++ [call]
  /-- the appended event records the syscall number -/
  nameEq : call.call.name = .syscall number.toNat

/-- A system call keeps the regions, gives one result word and appends one event, the call of the
number its first argument word holds. -/
public theorem perform_shape {width : Nat} {c : PerformCtx width} {out : CallOutcome width}
    (perform : c.spec.perform c.oracle c.world c.mem c.args = some out) :
    out.mem.regions = c.mem.regions ∧
      ∃ number rest result call, PerformCall c.world c.args out number rest result call := by
  cases c with
  | mk spec oracle world mem args =>
    dsimp only at perform ⊢
    unfold SyscallSpec.perform at perform
    split at perform
    · cases perform
    simp only at perform
    split at perform
    · cases perform
      exact ⟨by split <;> rfl, _, _, _, _, rfl, rfl, rfl, rfl⟩
    · cases perform

/-- Data unpacked from a successful `SyscallSpec.perform` call. This is data. -/
public structure PerformData (width : Nat) where
  /-- syscall number from the first argument word -/
  number : Word width
  /-- remaining syscall argument words -/
  rest : List (Word width)
  /-- result word returned by the syscall -/
  result : Word width
  /-- syscall event appended to the world -/
  call : Event

/-- Proof-only evidence unpacked from a successful `SyscallSpec.perform` call. -/
public structure PerformUnpacked {width : Nat} (c : PerformCtx width) (out : CallOutcome width)
    (d : PerformData width) : Prop where
  /-- memory regions are unchanged by the syscall -/
  keepsRegions : out.mem.regions = c.mem.regions
  /-- shape of the call arguments, result, and world event -/
  callShape : PerformCall c.world c.args out d.number d.rest d.result d.call

/-- A successful `SyscallSpec.perform` call unpacks into named data and proof fields. -/
public theorem perform_unpacked {width : Nat} {c : PerformCtx width} {out : CallOutcome width}
    (perform : c.spec.perform c.oracle c.world c.mem c.args = some out) :
    ∃ d : PerformData width, PerformUnpacked c out d := by
  have h := perform_shape (c := c) perform
  match h.2 with
  | ⟨number, rest, result, call, pc⟩ => exact ⟨⟨number, rest, result, call⟩, h.1, pc⟩

/-- The buffers of a call that Lin's memory lets through are accessible on the machine, and its
input buffers hold the machine's bytes. -/
public theorem view_buffers {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) :
    buffers.accessible args machMem = true ∧
      (buffers.inputs.flatMap fun buf => machMem.readBytes (buf.addr args) buf.len) =
        buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr args) buf.len := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access ⊢
  refine
    ⟨⟨fun buf hbuf =>
        readable_iff.mpr fun i lt => (view.readable _ (readable_iff.mp (access.1 buf hbuf) i lt)).1,
        fun buf hbuf =>
        writable_iff.mpr fun i lt => view.writable _ (writable_iff.mp (access.2 buf hbuf) i lt)⟩,
      congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)⟩
  exact
    List.map_congr_left fun i hi =>
      view.agree _ (view.readable _ (readable_iff.mp (access.1 buf hbuf) i (by simpa using hi))).2

/-- Relationship between a system call performed on Lin's memory view and on machine memory. This is
proof-only evidence. -/
public structure PerformView (spec : SyscallSpec) (oracle : Oracle) (world : World)
    (linMem machMem : Memory) (hidden : Nat → Bool) {wordBits : Nat} (args : List (BitVec wordBits))
    (out out' : CallOutcome wordBits) : Prop where
  /-- performing the system call on machine memory succeeds with `out'` -/
  perform : spec.perform oracle world machMem args = some out'
  /-- machine and Lin return the same result words -/
  results : out'.results = out.results
  /-- machine and Lin record the same world -/
  world : out'.world = out.world
  /-- Lin's updated memory remains a view of machine memory -/
  view : MemView out.mem out'.mem hidden
  /-- machine memory regions are preserved -/
  regions : out'.mem.regions = machMem.regions
  /-- hidden bytes of machine memory are unchanged -/
  hiddenEq : ∀ a, hidden a = true → out'.mem.bytes a = machMem.bytes a

/-- A system call Lin makes on its view is the machine's. When Lin's memory is a view of the
machine's, a system call that Lin's memory lets through is let through by the machine's, reads
the same bytes, and so makes the same event and writes the same answer, where Lin sees it. -/
public theorem perform_view {wordBits : Nat} {c : PerformCtx wordBits} {target : MemViewTarget}
    {out : CallOutcome wordBits} (view : MemView c.mem target.machMem target.hidden)
    (perform : c.spec.perform c.oracle c.world c.mem c.args = some out) :
    ∃ out',
      PerformView c.spec c.oracle c.world c.mem target.machMem target.hidden c.args out out' := by
  cases c with
  | mk spec oracle world linMem args =>
    cases target with
    | mk machMem hidden =>
      dsimp only at view perform ⊢
      unfold SyscallSpec.perform at perform
      split at perform
      · cases perform
      rename_i number rest
      simp only at perform
      by_cases access :
        (spec.buffers number.toNat (rest.map (·.toNat))).accessible (rest.map (·.toNat)) linMem =
          true
      rotate_left
      · simp [access] at perform
      simp only [access, ↓reduceIte, Option.some.injEq] at perform
      subst perform
      obtain ⟨machAccess, inputs⟩ := view_buffers view access
      cases hmach : spec.perform oracle world machMem (number :: rest) with
      | none => simp [SyscallSpec.perform, machAccess] at hmach
      | some out' =>
        have hout' := hmach
        simp only [SyscallSpec.perform, machAccess, ↓reduceIte, inputs, Option.some.injEq] at hout'
        subst hout'
        refine ⟨_, hmach, rfl, rfl, ?_, by split <;> rfl, fun a hidden' => ?_⟩
        · -- the answer is written at the same buffer on both sides, which Lin sees
          split
          · exact view
          · refine
              ⟨fun a notHidden => ?_, fun a h =>
                view.readable a (by simpa [Memory.readable, Memory.writeBytes] using h), fun a h =>
                view.writable a (by simpa [Memory.writable, Memory.writeBytes] using h)⟩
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
              rw [MemView.visibleOfWritable view writable ⟨inside.1, by omega⟩] at hidden'
              cases hidden'
            · rfl

/-! ## The pattern -/

/-- Parameters of a Lin `syscall` step. This is data. -/
private structure LinSyscallCtx (L : Type) (wordBits : Nat) where
  /-- Lin execution setting -/
  setting : Lin.Setting L wordBits
  /-- Lin instruction list -/
  code : List (Lin.Instr L)
  /-- Lin state before the syscall -/
  lin : Lin.State L wordBits
  /-- Lin state after the syscall -/
  lin' : Lin.State L wordBits
  /-- syscall argument operands -/
  args : List (Lin.Operand L)
  /-- destination location -/
  dst : L

/-- Evidence describing a Lin `syscall` step. This is proof-only evidence. -/
private structure LinSyscallStep {L : Type} [DecidableEq L] {wordBits : Nat}
    (c : LinSyscallCtx L wordBits) (outcome : CallOutcome wordBits) (result : Word wordBits) :
    Prop where
  /-- the syscall specification performs the call and returns `outcome` -/
  perform :
    c.setting.syscalls.perform c.setting.oracle c.lin.world c.lin.mem
        (Lin.Operand.evalList c.lin.vals c.args) =
      some outcome
  /-- the outcome carries the single result word `result` -/
  resultEq : outcome.results = [result]
  /-- `c.lin'` advances PC, writes `c.dst`, updates memory and world, and increments `calls` -/
  linEq :
    c.lin' =
      { c.lin with
        pc := c.lin.pc + 1, vals := Lin.setVal c.lin.vals c.dst result, mem := outcome.mem,
        world := outcome.world, calls := c.lin.calls + 1 }

/-- What Lin's step at a system call does: the system call gives an outcome with one result word,
which the destination takes, and the memory and the events are the outcome's. -/
private theorem lin_step_syscall {L : Type} [DecidableEq L] {wordBits : Nat}
    {c : LinSyscallCtx L wordBits} (hget : c.code[c.lin.pc]? = some (.syscall c.args c.dst))
    (h : Lin.step c.setting c.code c.lin = some (.running c.lin')) :
    ∃ outcome result, LinSyscallStep c outcome result := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  rename_i outcome hperform
  obtain ⟨u, hu⟩ :=
    perform_unpacked (c :=
      ⟨c.setting.syscalls, c.setting.oracle, c.lin.world, c.lin.mem,
        Lin.Operand.evalList c.lin.vals c.args⟩)
      hperform
  have hresult := hu.callShape.resultsEq
  rw [hresult] at h
  simp only [Lin.setVals, Option.map_some, Option.some.injEq, Lin.Config.running.injEq] at h
  exact ⟨outcome, u.result, hperform, hresult, h.symm⟩

/-- Parameters of `SelKit.selectSyscall`. This is data. -/
private structure SelectSyscallCtx (t : SelTarget) where
  /-- selection context -/
  ctx : SelCtx t.Reg
  /-- Lin instruction index -/
  pc : Nat
  /-- source spots for syscall arguments -/
  srcs : List (Src (Spot t.Reg))
  /-- destination spot -/
  dst : Spot t.Reg
  /-- selected syscall pattern -/
  pat : List t.Instr

/-- What the pattern of a system call is: the saves, the setup, the trap and the code after it,
the loads of the saved registers and the store of the result. -/
private theorem selectSyscall_ok {t : SelTarget} {c : SelectSyscallCtx t}
    (h : t.kit.selectSyscall c.ctx c.pc c.srcs c.dst = .ok c.pat) :
    ∃ setup,
      t.kit.syscallSetup c.ctx c.srcs = .ok setup ∧
        c.pat =
          (t.kit.syscallKept c.ctx c.pc c.dst).flatMap
              (fun r => t.kit.moveTo (.slot (t.kit.saveOffset c.ctx r)) (.loc (.reg r))) ++
            setup ++
            [t.kit.trap] ++
            t.kit.trapPost ++
            (t.kit.syscallKept c.ctx c.pc c.dst).flatMap
              (fun r => t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset c.ctx r)))) ++
            t.kit.moveTo c.dst (.loc (.reg t.kit.resultScratch)) := by
  simp only [SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  exact ⟨_, ‹_›, (Except.ok.inj h).symm⟩

/-- Reading the images of a list with `f` gives the list `g` gives, when each reads so. -/
private theorem mapM_map_of_each {α β γ : Type} {f : β → Option γ} {h : α → β} {g : α → γ} :
    ∀ {xs : List α}, (∀ x ∈ xs, f (h x) = some (g x)) → (xs.map h).mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.map_cons, List.mapM_cons, each x (by simp),
      mapM_map_of_each fun y hy => each y (List.mem_cons_of_mem _ hy)]
    rfl

/-! ## Saving and loading the kept registers -/

/-- Outcome of reloading saved registers from frame word slots. This is proof-only evidence. -/
private structure RestoresOut (t : SelTarget) (offset : t.Reg → Nat) (regs : List t.Reg)
    (state next : t.State) : Prop where
  /-- the emitted restore loads run straight from `state` to `next` -/
  straight :
    t.Straight (regs.flatMap fun r => t.kit.moveTo (.reg r) (.loc (.slot (offset r)))) state next
  /-- each restored register holds the word from its save slot in `state` -/
  regsHeld : ∀ r ∈ regs, t.regs next r = t.spotValue state (.slot (offset r))
  /-- only the restored registers and non-temp, non-moveScratch scratch registers were written -/
  writes :
    ∃ written,
      t.Writes written [] state next ∧
        ∀ r ∈ written, r ∈ regs ∨ (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch)

/-- **Loads of registers from frame words run**: each register gets the word its frame word holds,
and only the registers and scratch registers other than the temporary and `moveScratch` are
written, which keeps a result waiting in `resultScratch`. -/
private theorem restores_run {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {base : BitVec t.wordBits} {size : Nat} (offset : t.Reg → Nat) :
    ∀ (regs : List t.Reg) (state : t.State),
      t.InBody base size state →
        (∀ r ∈ regs, r ∈ t.kit.conv.allocatable) →
        (∀ r ∈ regs, (t.spotValue state (.slot (offset r))).isSome) →
        ∃ next, RestoresOut t offset regs state next
  | [], state, _, _, _ => ⟨state, .nil _, by simp, [], Writes.refl _, by simp⟩
  | r :: rest, state, body, alloc, held => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (held r (by simp))
    have hmove :=
      patterns.moveTo_runs base size state (.reg r) (.loc (.slot (offset r))) v body
        (.inl (alloc r (by simp))) (fun _ e => by cases e) hv
    obtain ⟨mid, hm⟩ := hmove
    have run := hm.1
    have value := hm.2.1
    obtain ⟨written, writes, which⟩ := hm.2.2
    simp only [spotWords] at writes
    have same : ∀ o, t.spotValue mid (.slot o) = t.spotValue state (.slot o) := fun o =>
      writes.slot_apart ⟨_, run.sp.trans body.sp, body.sp, body.defined, by simp⟩
    obtain ⟨next, restOut⟩ :=
      restores_run laws patterns offset rest mid (body.of_writes ⟨_, _, writes, run.sp⟩)
        (fun r' h => alloc r' (by simp [h]))
        (fun r' h => by
          rw [same]
          exact held r' (by simp [h]))
    obtain ⟨writtenRest, writesRest, whichRest⟩ := restOut.writes
    refine
      ⟨next, by simpa using run.append restOut.straight, fun r' hr' => ?_, written ++ writtenRest,
        writes.trans writesRest, fun r' hr' => ?_⟩
    · by_cases inRest : r' ∈ rest
      · rw [restOut.regsHeld r' inRest, same]
      obtain rfl : r' = r := by simpa [inRest] using hr'
      rw [writesRest.regs r' fun h =>
          (whichRest r' h).elim inRest fun h' =>
            (laws.allocatable_ok r' (alloc r' (by simp))).2 h'.1,
        hv]
      simpa [spotValue] using value
    · rcases List.mem_append.mp hr' with h | h
      · rcases which r' h with h | ⟨-, _, e⟩ | h
        · cases List.mem_singleton.mp h
          exact .inl (List.mem_cons_self ..)
        · cases e
        · exact .inr h
      · exact (whichRest r' h).imp_left (List.mem_cons_of_mem _)

/-! ## The system call -/

/-- Step context specialized to a Lin `syscall` instruction. This is data. -/
private structure SyscallStepCtx (t : SelTarget) where
  /-- enclosing Lin function -/
  fn : Lin.Fn (Loc t.Reg)
  /-- selected instructions for `fn` -/
  instrs : List t.Instr
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the syscall -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the syscall pattern -/
  mach : t.State
  /-- syscall argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- destination location -/
  dst : Loc t.Reg
  /-- selected syscall pattern -/
  pat : List t.Instr

/-- Project a `SyscallStepCtx` to a `StepCtx`. -/
@[reducible]
private def SyscallStepCtx.stepCtx {t : SelTarget} (c : SyscallStepCtx t) : t.StepCtx :=
  ⟨c.fn, c.instrs, c.frameAt, c.lin, c.mach, .syscall c.args c.dst, c.pat⟩

/-- Every register saved across a system call maps to a word-aligned save slot below the first
spill slot. -/
private theorem syscall_saveAt {t : SelTarget} (laws : t.Laws) {c : SyscallStepCtx t}
    (h : StepAt c.stepCtx) {r : t.Reg}
    (hr : r ∈ t.kit.syscallKept (t.kit.ctxOf c.fn) c.lin.pc ((t.kit.ctxOf c.fn).spot c.dst)) :
    t.kit.saveOffset (t.kit.ctxOf c.fn) r % t.wordBytes = 0 ∧
      t.kit.saveOffset (t.kit.ctxOf c.fn) r + t.wordBytes ≤ (t.frameOf c.fn).spillOffset 0 := by
  have inOrder : r ∈ t.kit.saveOrder := (List.mem_filter.mp hr).1
  have := List.idxOf_lt_length_of_mem inOrder
  have hwb : (t.frameOf c.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have slots := h.saveSlots laws (laws.frameConv_syscall c.args c.dst)
  dsimp only [SyscallStepCtx.stepCtx] at slots
  rw [ctxOf_frame] at slots
  have hle :
    t.wordBytes * t.kit.saveOrder.idxOf r + t.wordBytes ≤
      t.wordBytes * (t.frameOf c.fn).saveSlots := by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left t.wordBytes (by omega)
  refine
    ⟨by simpa [SelKit.saveOffset, ctxOf_frame] using saveOffset_mod t (t.frameOf c.fn) hwb _, ?_⟩
  simp only [SelKit.saveOffset, Frame.saveOffset, Frame.spillOffset, ctxOf_frame, hwb] at slots ⊢
  omega

/-- Witness states and register sets produced by the pre-trap saves and syscall setup. This is
data. -/
private structure SyscallPreData (t : SelTarget) where
  /-- machine state after saving kept registers -/
  saved : t.State
  /-- machine state after setting up syscall arguments -/
  set : t.State
  /-- scratch registers written by register saves -/
  savesRegs : List t.Reg
  /-- registers written by syscall setup -/
  setupRegs : List t.Reg

/-- Outcome of running the pre-trap register saves and syscall argument setup. This is proof-only
evidence. -/
private structure SyscallPreOut (t : SelTarget) (c : SyscallStepCtx t) (setup : List t.Instr)
    (d : SyscallPreData t) : Prop where
  /-- the register saves run straight from `c.mach` to `d.saved` -/
  runSaves :
    t.Straight
      ((t.kit.syscallKept (t.kit.ctxOf c.fn) c.lin.pc ((t.kit.ctxOf c.fn).spot c.dst)).flatMap
        fun r => t.kit.moveTo (.slot (t.kit.saveOffset (t.kit.ctxOf c.fn) r)) (.loc (.reg r)))
      c.mach d.saved
  /-- the syscall setup runs straight from `d.saved` to `d.set` -/
  runSetup : t.Straight setup d.saved d.set
  /-- each saved register's slot holds its original value from `c.mach` -/
  savedSlots :
    ∀ r ∈ t.kit.syscallKept (t.kit.ctxOf c.fn) c.lin.pc ((t.kit.ctxOf c.fn).spot c.dst),
      t.spotValue d.saved (.slot (t.kit.saveOffset (t.kit.ctxOf c.fn) r)) = t.regs c.mach r
  /-- the saves write only `d.savesRegs` and the save slots -/
  savesWrites :
    t.Writes d.savesRegs
      ((t.kit.syscallKept (t.kit.ctxOf c.fn) c.lin.pc ((t.kit.ctxOf c.fn).spot c.dst)).map fun r =>
        c.frameAt.sp.toNat + t.kit.saveOffset (t.kit.ctxOf c.fn) r)
      c.mach d.saved
  /-- every register written by the saves is scratch -/
  savesScratch : ∀ r ∈ d.savesRegs, r ∈ t.kit.conv.scratch
  /-- the setup writes only `d.setupRegs` and no memory -/
  setupWrites : t.Writes d.setupRegs [] d.saved d.set
  /-- every register written by the setup is in `saveOrder` or scratch -/
  setupWhich : ∀ r ∈ d.setupRegs, r ∈ t.kit.saveOrder ∨ r ∈ t.kit.conv.scratch
  /-- `d.set` is ready for the trap instruction with the evaluated arguments -/
  ready : t.trapReady d.set (Lin.Operand.evalList c.lin.vals c.args)
  /-- the combined pre-trap sequence satisfies `PreWrites` -/
  preWrites : t.PreWrites c.fn c.frameAt c.mach d.set

/-- The pre-trap register saves run straight into distinct save slots. -/
private theorem syscall_saves_run {t : SelTarget} (sp : t.TargetProof) {c : SyscallStepCtx t}
    (h : StepAt c.stepCtx) :
    ∃ saved,
      t.StoresOut c.frameAt.sp (t.kit.saveOffset (t.kit.ctxOf c.fn)) (fun r => .loc (.reg r))
        (t.kit.syscallKept (t.kit.ctxOf c.fn) c.lin.pc ((t.kit.ctxOf c.fn).spot c.dst)) c.mach
        saved := by
  let ctx := t.kit.ctxOf c.fn
  let kept := t.kit.syscallKept ctx c.lin.pc (ctx.spot c.dst)
  have fw := frame_words (t.frameOf c.fn)
  have spillData : (t.frameOf c.fn).spillOffset 0 ≤ (t.frameOf c.fn).dataOffset := by
    simp only [Frame.spillOffset, Frame.dataOffset, roundUp16]
    omega
  have inOrder : ∀ r ∈ kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ kept) => (sp.laws.saveOrder_ok r (inOrder r hr)).1
  have hwb : (t.frameOf c.fn).wordBytes = t.wordBytes := sp.laws.frameConv_wordBytes
  have hwbPos : 0 < t.wordBytes := by
    rcases sp.laws.wordBits_eq with hb | hb <;> simp [wordBytes, hb]
  have idxAt : ∀ r ∈ kept, t.kit.saveOrder[t.kit.saveOrder.idxOf r]? = some r := fun r hr => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (inOrder r hr)), List.getElem_idxOf]
  exact
    stores_run sp (sp :=
      ⟨c.frameAt.sp, (t.frameOf c.fn).stackBytes, t.kit.saveOffset ctx, fun r => .loc (.reg r)⟩)
      { state := c.mach
        body := h.agrees.inBody
        each := fun r hr =>
          { aligned := (syscall_saveAt sp.laws h hr).1
            fits := by
              have hsave := (syscall_saveAt sp.laws h hr).2
              have hdl := fw.2.2.2
              simp only [ctx] at hsave ⊢
              omega
            held := h.keptHeld sp.laws rfl r (List.mem_filter.mp hr).2
            notScratch := fun r' e => by
              cases e
              exact (sp.laws.allocatable_ok r (keptAlloc r hr)).2
            slotDisjoint := fun o e => by cases e }
        nodup := by
          rw [List.Nodup, List.pairwise_map]
          refine
            (sp.laws.saveOrder_nodup.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb ne e =>
              ne ?_
          have idx :=
            Nat.eq_of_mul_eq_mul_left hwbPos
              (by simpa [SelKit.saveOffset, Frame.saveOffset, ctx, ctxOf_frame, hwb] using e)
          have hidx := idxAt a ha
          rw [idx, idxAt b hb] at hidx
          exact (Option.some.inj hidx).symm }

/-- The pre-trap register saves and syscall argument setup run straight to a trap-ready state. -/
private theorem syscall_pre_run {t : SelTarget} (sp : t.TargetProof) {c : SyscallStepCtx t}
    (h : StepAt c.stepCtx) {setup : List t.Instr}
    (hsetup :
      t.kit.syscallSetup (t.kit.ctxOf c.fn) (c.args.map (t.kit.ctxOf c.fn).src) = .ok setup) :
    ∃ d : SyscallPreData t, SyscallPreOut t c setup d := by
  let ctx := t.kit.ctxOf c.fn
  obtain ⟨saved, stOut⟩ := syscall_saves_run sp h
  obtain ⟨savesRegs, savesWrites, savesScratch⟩ := stOut.writes
  have bodySaved := h.agrees.inBody.of_writes ⟨_, _, savesWrites, stOut.straight.sp⟩
  have used : ∀ a ∈ c.args, ∀ l, a = .loc l → l ∈ usesOf c.stepCtx.instr := fun a ha l e =>
    List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
  have hsetupRun :=
    sp.patterns.setup_runs ctx c.frameAt.sp saved c.args setup
      (Lin.Operand.evalList c.lin.vals c.args) sp.laws.frameConv_wordBytes hsetup bodySaved
      (fun a ha => h.operandOk a (used a ha))
      (mapM_map_of_each fun a ha => by
        rw [← h.srcValue sp.laws a (used a ha)]
        cases a with
        | imm _ => rfl
        | loc l =>
          have locOk := h.locOk (.inl (used _ ha l rfl))
          exact
            h.spotKept sp.laws (k := ⟨saved, savesRegs, _, l⟩)
              ⟨savesWrites, stOut.straight.sp, locOk, fun r e =>
                savesWrites.regs r fun hr =>
                  ((locOk_spot sp.laws locOk).2.1 r e).1 (savesScratch r hr),
                fun n _ w hw =>
                  let ⟨r, hr, e⟩ := List.mem_map.mp hw
                  by
                have hsave := (syscall_saveAt sp.laws h hr).2
                simp only [Frame.spillOffset] at hsave ⊢
                rw [← e]
                omega⟩)
  obtain ⟨set, hs⟩ := hsetupRun
  have runSetup := hs.1
  have ready := hs.2.1
  obtain ⟨setupRegs, setupWrites, setupWhich⟩ := hs.2.2
  have notCallee : ∀ r ∈ savesRegs ++ setupRegs, r ∉ t.kit.conv.calleeSaved := fun r hr =>
    not_callee sp.laws
      ((List.mem_append.mp hr).elim (fun hsc => .inr (savesScratch r hsc)) fun hsc =>
        (setupWhich r hsc).imp_left fun hi => (sp.laws.saveOrder_ok r hi).2)
  exact
    ⟨⟨saved, set, savesRegs, setupRegs⟩, stOut.straight, runSetup, stOut.stored, savesWrites,
      savesScratch, setupWrites, setupWhich, ready,
      ⟨savesRegs ++ setupRegs, _, savesWrites.trans setupWrites,
        (stOut.straight.append runSetup).sp, notCallee, fun w hw => by
        simp only [List.append_nil, List.mem_map] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        have hsave := (syscall_saveAt sp.laws h hr).2
        omega⟩⟩

/-- Outcome of the non-exiting branch of a syscall trap instruction and its post-trap sequence.
This is proof-only evidence. -/
private structure SyscallTrapPost (t : SelTarget) (image : t.SelImage) (index : Nat)
    (mid next final : t.State) (out' : CallOutcome t.wordBits) : Prop where
  /-- the machine is still running immediately after the trap -/
  running : t.exitStatus next = none
  /-- the program counter after the trap points to the post-trap instruction -/
  pcNext : t.pc next = codeAddr image.placement image.asm (index + 1) t.wordBits
  /-- `trapPost` runs straight from `next` to `final` -/
  runPost : t.Straight t.kit.trapPost next final
  /-- the syscall result sits in `resultScratch` -/
  resultHeld : t.regs final t.kit.resultScratch = out'.results.head?
  /-- every register outside `saveOrder` and scratch is unchanged -/
  regsKept : ∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs final r = t.regs mid r
  /-- every defined register remains defined -/
  defRegs : ∀ r, (t.regs mid r).isSome → (t.regs final r).isSome
  /-- memory equals `out'.mem` -/
  memFinal : t.mem final = out'.mem
  /-- no memory byte is undefined -/
  undefFinal : ∀ a, t.undef final a = false
  /-- world equals `out'.world` -/
  worldFinal : t.world final = out'.world
  /-- the machine is still running after `trapPost` -/
  exitFinal : t.exitStatus final = none

/-- Outcome of executing a syscall trap instruction. This is proof-only evidence. -/
private structure SyscallTrapOut (t : SelTarget) (image : t.SelImage) (index : Nat)
    (mid next : t.State) (number : BitVec t.wordBits) (out' : CallOutcome t.wordBits) : Prop where
  /-- one step executes the trap instruction -/
  hstep : t.step image.env mid = some next
  /-- stack pointer is unchanged by the trap -/
  spNext : t.regs next t.sp = t.regs mid t.sp
  /-- world equals `out'.world` immediately after the trap -/
  worldNext : t.world next = out'.world
  /-- if the syscall exits, the machine enters an exited status -/
  exits : linuxSyscallExits number.toNat = true → (t.exitStatus next).isSome
  /-- otherwise `trapPost` runs to a state meeting `SyscallTrapPost` -/
  notExits :
    linuxSyscallExits number.toNat = false →
      ∃ final, SyscallTrapPost t image index mid next final out'

/-- Data and proof-only evidence for executing a syscall trap instruction. This holds both data
and proof-only evidence. -/
private structure SyscallTrapIn (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the syscall -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the trap -/
  mid : t.State
  /-- instruction index of `t.kit.trap` -/
  index : Nat
  /-- syscall number word -/
  number : BitVec t.wordBits
  /-- remaining syscall argument words -/
  rest : List (BitVec t.wordBits)
  /-- machine syscall outcome -/
  out' : CallOutcome t.wordBits
  /-- the function image is placed in memory -/
  placed : t.SelPlaced image
  /-- executable code is placed at `mid` -/
  codeIn : t.CodeIn image.env (t.mem mid) image.placement.code
  /-- the instruction at `index` is `t.kit.trap` -/
  instr : image.instrs[index]? = some t.kit.trap
  /-- `mid` at the trap address agrees with Lin past the code -/
  agreesTrap :
    t.Agrees (t.kit.ctxOf image.fn) frameAt { lin with pc := t.pastCode image.fn }
      (t.withPc mid (codeAddr image.placement image.asm index t.wordBits))
  /-- `mid` holds the syscall arguments in trap registers -/
  ready : t.trapReady mid (number :: rest)
  /-- performing the syscall on machine memory returns `out'` -/
  machPerform :
    (t.syscalls image.env).perform (t.oracle image.env) lin.world
        (t.mem (t.withPc mid (codeAddr image.placement image.asm index t.wordBits)))
        (number :: rest) =
      some out'

/-- A syscall trap instruction steps via `patterns.trap_step` to a `SyscallTrapOut` state. -/
private theorem syscall_trap_step {t : SelTarget} (sp : t.TargetProof) (c : SyscallTrapIn t) :
    ∃ next,
      SyscallTrapOut t c.image c.index
        (t.withPc c.mid (codeAddr c.image.placement c.image.asm c.index t.wordBits)) next c.number
        c.out' := by
  have htrap :=
    sp.patterns.trap_step c.image.env c.image.placement c.image.instrs c.image.asm
      (t.withPc c.mid (codeAddr c.image.placement c.image.asm c.index t.wordBits)) c.index
      (c.number :: c.rest) c.out' (c.placed.placedIn (by simpa [sp.laws.mem_withPc] using c.codeIn))
      c.instr (sp.laws.pc_withPc _ _) c.agreesTrap.running
      ((sp.laws.trapReady_withPc _ _ _).mpr c.ready) c.agreesTrap.defined
      (by
        rw [c.agreesTrap.world]
        exact c.machPerform)
  match htrap with
  |
  ⟨next, hstep, spNext, worldNext, exits,
      notExits⟩ =>
    refine ⟨next, hstep, spNext, worldNext, exits, fun hno => ?_⟩
    match notExits hno with
    |
    ⟨exitNext, pcNext, final, runPost, resScratch, regsKept, defRegs, memFinal, defined, worldFinal,
        exitFinal⟩ =>
      exact
        ⟨final, exitNext, pcNext, runPost, resScratch, regsKept, defRegs, memFinal, defined,
          worldFinal, exitFinal⟩

/-- Witness states and written register lists produced by post-trap restores and result store.
This is data. -/
private structure SyscallPostData (t : SelTarget) where
  /-- machine state after restoring saved registers -/
  restored : t.State
  /-- machine state after storing the syscall result -/
  after : t.State
  /-- registers written by the register restores -/
  writtenR : List t.Reg
  /-- registers written by the result store -/
  writtenF : List t.Reg

/-- Outcome of running the post-trap register restores and result move. This is proof-only
evidence. -/
private structure SyscallPostRun (t : SelTarget) (fn : Lin.Fn (Loc t.Reg)) (frameAt : t.FrameAt)
    (lin : Lin.State (Loc t.Reg) t.wordBits) (mach mid final : t.State) (dst : Loc t.Reg)
    (outcome : CallOutcome t.wordBits) (result : BitVec t.wordBits) (d : SyscallPostData t) :
    Prop where
  /-- the trap and `trapPost` kept the frame with Lin's memory updated to `outcome.mem` -/
  trapKept : t.FrameKept frameAt (t.frameOf fn) mid final outcome.mem
  /-- each saved register's slot in `final` holds its original value from `mach` -/
  trapSlot :
    ∀ r ∈ t.kit.syscallKept (t.kit.ctxOf fn) lin.pc ((t.kit.ctxOf fn).spot dst),
      t.spotValue final (.slot (t.kit.saveOffset (t.kit.ctxOf fn) r)) = t.regs mach r
  /-- the register restores run straight from `final` to `d.restored` -/
  runRestores :
    t.Straight
      ((t.kit.syscallKept (t.kit.ctxOf fn) lin.pc ((t.kit.ctxOf fn).spot dst)).flatMap fun r =>
        t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset (t.kit.ctxOf fn) r))))
      final d.restored
  /-- each restored register holds its saved slot value from `final` -/
  restoredRegs :
    ∀ r ∈ t.kit.syscallKept (t.kit.ctxOf fn) lin.pc ((t.kit.ctxOf fn).spot dst),
      t.regs d.restored r = t.spotValue final (.slot (t.kit.saveOffset (t.kit.ctxOf fn) r))
  /-- the restores write only `d.writtenR` and no memory -/
  writesR : t.Writes d.writtenR [] final d.restored
  /-- every register written by the restores is kept or non-temp, non-moveScratch scratch -/
  whichR :
    ∀ r ∈ d.writtenR,
      r ∈ t.kit.syscallKept (t.kit.ctxOf fn) lin.pc ((t.kit.ctxOf fn).spot dst) ∨
        (r ∈ t.kit.conv.scratch ∧ r ≠ t.kit.temp ∧ r ≠ t.kit.moveScratch)
  /-- the result move runs straight from `d.restored` to `d.after` -/
  runResult :
    t.Straight (t.kit.moveTo ((t.kit.ctxOf fn).spot dst) (.loc (.reg t.kit.resultScratch)))
      d.restored d.after
  /-- the destination spot holds `result` in `d.after` -/
  holds : t.spotValue d.after ((t.kit.ctxOf fn).spot dst) = some result
  /-- the result move writes only `d.writtenF` and the destination slot -/
  writesF :
    t.Writes d.writtenF (t.spotWords frameAt.sp ((t.kit.ctxOf fn).spot dst)) d.restored d.after
  /-- every register written by the result move is `dst` or scratch -/
  postF : ∀ r ∈ d.writtenF, Loc.reg r = dst ∨ r ∈ t.kit.conv.scratch

/-- Parameters for the post-trap verification helpers of a system call. This is data. -/
private structure SyscallPostCtx (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the syscall -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the syscall pattern -/
  mach : t.State
  /-- pre-trap witness data -/
  preData : SyscallPreData t
  /-- machine state immediately after the trap -/
  next : t.State
  /-- machine state after `trapPost` -/
  final : t.State
  /-- syscall argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- destination location -/
  dst : Loc t.Reg
  /-- syscall setup instructions -/
  setup : List t.Instr
  /-- instruction index of `t.kit.trap` -/
  index : Nat
  /-- Lin syscall outcome -/
  outcome : CallOutcome t.wordBits
  /-- machine syscall outcome -/
  out' : CallOutcome t.wordBits
  /-- single result word returned by the syscall -/
  result : BitVec t.wordBits
  /-- selected syscall pattern -/
  pat : List t.Instr

/-- Project a `SyscallPostCtx` to its `SyscallStepCtx`. -/
@[reducible]
private def SyscallPostCtx.step {t : SelTarget} (c : SyscallPostCtx t) : SyscallStepCtx t :=
  ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.args, c.dst, c.pat⟩

/-- Pre-trap state at the trap instruction address. -/
@[reducible]
private def SyscallPostCtx.trapState {t : SelTarget} (c : SyscallPostCtx t) : t.State :=
  t.withPc c.preData.set (codeAddr c.image.placement c.image.asm c.index t.wordBits)

/-- Preconditions shared by `syscall_trap_kept`, `syscall_trap_slot`, `syscall_post_run`, and
`syscall_post_agrees`. This is proof-only evidence. -/
private structure SyscallPostReq (t : SelTarget) (c : SyscallPostCtx t) : Prop where
  /-- selection accepted the function -/
  ok : t.SelectOk c.image.fn c.image.instrs
  /-- the current instruction is the syscall -/
  hget : c.image.fn.code[c.lin.pc]? = some (.syscall c.args c.dst)
  /-- `StepAt` holds at the syscall -/
  h : StepAt c.step.stepCtx
  /-- pre-trap saves and setup completed -/
  preOut : SyscallPreOut t c.step c.setup c.preData
  /-- pre-trap writes hold at the trap address -/
  pre : t.PreWrites c.image.fn c.frameAt c.mach c.trapState
  /-- Lin's syscall corresponds to the machine's via `PerformView` -/
  pv :
    PerformView (t.syscalls c.image.env) (t.oracle c.image.env) c.lin.world c.lin.mem
      (t.mem c.trapState) (c.frameAt.hidden (t.frameOf c.image.fn))
      (Lin.Operand.evalList c.lin.vals c.args) c.outcome c.out'
  /-- the syscall preserves memory regions -/
  keepsRegions : c.outcome.mem.regions = c.lin.mem.regions
  /-- the syscall returns the single word `c.result` -/
  hresult : c.outcome.results = [c.result]
  /-- the trap preserves the stack pointer -/
  spNext : t.regs c.next t.sp = t.regs c.trapState t.sp
  /-- `trapPost` ran from `c.next` to `c.final` -/
  post : SyscallTrapPost t c.image c.index c.trapState c.next c.final c.out'

/-- The syscall trap and `trapPost` satisfy `FrameKept`. -/
private theorem syscall_trap_kept {t : SelTarget} (laws : t.Laws) {c : SyscallPostCtx t}
    (req : SyscallPostReq t c) :
    t.FrameKept c.frameAt (t.frameOf c.image.fn) c.trapState c.final c.outcome.mem :=
  ⟨req.post.runPost.sp.trans req.spNext, fun r callee =>
    req.post.regsKept r (fun hs => not_callee laws (.inl (laws.saveOrder_ok r hs).2) callee)
      (fun hs => not_callee laws (.inr hs) callee),
    fun r _ hd => req.post.defRegs r hd, by
    rw [req.post.memFinal]
    exact req.pv.view, fun a ha _ => by
    rw [req.post.memFinal]
    exact req.pv.hiddenEq a ha, by
    rw [req.post.memFinal]
    exact req.pv.regions, req.post.undefFinal, req.post.exitFinal⟩

/-- Each saved register's save slot holds its original pre-syscall value immediately after
`trapPost`. -/
private theorem syscall_trap_slot {t : SelTarget} (laws : t.Laws) {c : SyscallPostCtx t}
    (req : SyscallPostReq t c) {r : t.Reg}
    (hr :
      r ∈
        t.kit.syscallKept (t.kit.ctxOf c.image.fn) c.lin.pc ((t.kit.ctxOf c.image.fn).spot c.dst)) :
    t.spotValue c.final (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)) =
      t.regs c.mach r := by
  have agrees := req.h.agrees
  have agreesTrap :=
    agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, c.trapState⟩) agrees req.pre
  have spillData : (t.frameOf c.image.fn).spillOffset 0 ≤ (t.frameOf c.image.fn).dataOffset := by
    simp only [Frame.spillOffset, Frame.dataOffset, roundUp16]
    omega
  have bodySaved := agrees.inBody.of_writes ⟨_, _, req.preOut.savesWrites, req.preOut.runSaves.sp⟩
  have hsave :
    t.kit.saveOffset (t.kit.ctxOf c.image.fn) r + t.wordBytes ≤
      (t.frameOf c.image.fn).spillOffset 0 :=
    (syscall_saveAt laws req.h hr).2
  have trapKept := syscall_trap_kept laws req
  rw [FrameKept.slot (c :=
      ⟨c.image.fn, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.trapState, c.final,
        c.outcome.mem, t.kit.saveOffset (t.kit.ctxOf c.image.fn) r⟩)
      ⟨agreesTrap, trapKept, by
        dsimp only
        omega⟩,
    ← req.preOut.savedSlots r hr, ←
    req.preOut.setupWrites.slot_apart
      ⟨_, req.preOut.runSetup.sp.trans bodySaved.sp, bodySaved.sp, bodySaved.defined, by simp⟩]
  simp [SyscallPostCtx.trapState, spotValue, wordAt, load8, anyUndef, laws.regs_withPc,
    laws.mem_withPc, laws.undef_withPc]

/-- The post-trap register restores and result store run straight to a state meeting
`SyscallPostRun`. -/
private theorem syscall_post_run {t : SelTarget} (sp : t.TargetProof) {c : SyscallPostCtx t}
    (req : SyscallPostReq t c) :
    ∃ d : SyscallPostData t,
      SyscallPostRun t c.image.fn c.frameAt c.lin c.mach c.trapState c.final c.dst c.outcome
        c.result d := by
  let ctx := t.kit.ctxOf c.image.fn
  let kept := t.kit.syscallKept ctx c.lin.pc (ctx.spot c.dst)
  have agrees := req.h.agrees
  have agreesTrap :=
    agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, c.trapState⟩) agrees req.pre
  have inOrder : ∀ r ∈ kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ kept) => (sp.laws.saveOrder_ok r (inOrder r hr)).1
  have dstOk := req.h.locOk (loc := c.dst) (.inr (by simp [defsOf]))
  have trapKept := syscall_trap_kept sp.laws req
  have agreesSys :=
    Agrees.past (c :=
      ⟨c.image.fn, c.frameAt, { c.lin with pc := t.pastCode c.image.fn }, c.trapState, c.final,
        c.outcome.mem, c.outcome.world⟩)
      ⟨agreesTrap, trapKept, req.post.worldFinal.trans req.pv.world, req.keepsRegions⟩
  obtain ⟨restored, restOut⟩ :=
    restores_run sp.laws sp.patterns (t.kit.saveOffset ctx) kept c.final agreesSys.inBody keptAlloc
      fun r hr => by
      rw [syscall_trap_slot sp.laws req hr]
      exact req.h.keptHeld sp.laws rfl r (List.mem_filter.mp hr).2
  obtain ⟨writtenR, writesR, whichR⟩ := restOut.writes
  have resultKept : t.regs restored t.kit.resultScratch = some c.result := by
    rw [writesR.regs _ fun hr =>
        (whichR _ hr).elim
          (fun hk => (sp.laws.allocatable_ok _ (keptAlloc _ hk)).2 sp.laws.resultScratch_scratch)
          fun hk => sp.laws.resultScratch_kept.elim hk.2.1 hk.2.2,
      req.post.resultHeld, req.pv.results, req.hresult]
    rfl
  have hmove :=
    sp.patterns.moveTo_runs c.frameAt.sp (t.frameOf c.image.fn).stackBytes restored (ctx.spot c.dst)
      (.loc (.reg t.kit.resultScratch)) c.result
      (agreesSys.inBody.of_writes ⟨_, _, writesR, restOut.straight.sp⟩) (locOk_spot sp.laws dstOk).1
      (fun _ e _ => by
        cases e
        exact sp.laws.resultScratch_kept)
      resultKept
  obtain ⟨after, hm⟩ := hmove
  have runResult := hm.1
  have holds := hm.2.1
  obtain ⟨writtenF, writesF, whichF⟩ := hm.2.2
  have postF : ∀ r ∈ writtenF, Loc.reg r = c.dst ∨ r ∈ t.kit.conv.scratch := fun r hr =>
    (whichF r hr).elim (fun h' => .inl (mem_spotRegs_spot h')) fun h' =>
      h'.elim
        (fun ⟨e, _⟩ =>
          .inr
            (by
              rw [e]
              exact sp.laws.moveScratch_scratch))
        fun h' => .inr h'.1
  exact
    ⟨⟨restored, after, writtenR, writtenF⟩, trapKept, fun _ hr => syscall_trap_slot sp.laws req hr,
      restOut.straight, restOut.regsHeld, writesR, whichR, runResult, holds, writesF, postF⟩

/-- A `SyscallPostRun` yields `Around` for the system call. -/
private theorem syscall_post_around {t : SelTarget} (laws : t.Laws) {c : SyscallPostCtx t}
    (req : SyscallPostReq t c) {d : SyscallPostData t}
    (pr :
      SyscallPostRun t c.image.fn c.frameAt c.lin c.mach c.trapState c.final c.dst c.outcome
        c.result d) :
    Around
      ⟨c.image.fn, c.frameAt, c.lin, [c.dst], c.mach, c.trapState, c.final, d.after,
        c.outcome.mem⟩ := by
  have dstOk := req.h.locOk (loc := c.dst) (.inr (by simp [defsOf]))
  have inOrder :
    ∀ r ∈ t.kit.syscallKept (t.kit.ctxOf c.image.fn) c.lin.pc ((t.kit.ctxOf c.image.fn).spot c.dst),
      r ∈ t.kit.saveOrder :=
    fun r hr => (List.mem_filter.mp hr).1
  exact
    ⟨req.h.agrees, req.pre, pr.trapKept,
      ⟨_, by simpa [spotWords] using pr.writesR.trans pr.writesF, fun r hr callee =>
        (List.mem_append.mp hr).elim
          (fun h' =>
            absurd callee
              (not_callee laws
                ((pr.whichR r h').imp (fun hs => (laws.saveOrder_ok r (inOrder r hs)).2) (·.1))))
          fun h' =>
          (pr.postF r h').elim (by simp [·]) fun hs => absurd callee (not_callee laws (.inr hs))⟩,
      (pr.runRestores.append pr.runResult).sp, by simpa using dstOk, fun r hr callee =>
      defs_saved laws ⟨_, List.mem_of_getElem? req.hget, by simpa [defsOf] using hr⟩ callee⟩

/-- Post-trap state and agreement after restoring saved registers and storing the syscall result. -/
private theorem syscall_post_agrees {t : SelTarget} (sp : t.TargetProof) {c : SyscallPostCtx t}
    (req : SyscallPostReq t c) :
    ∃ after,
      t.Straight
          (t.kit.trapPost ++
            (t.kit.syscallKept (t.kit.ctxOf c.image.fn) c.lin.pc
                  ((t.kit.ctxOf c.image.fn).spot c.dst)).flatMap
              (fun r =>
                t.kit.moveTo (.reg r)
                  (.loc (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)))) ++
            t.kit.moveTo ((t.kit.ctxOf c.image.fn).spot c.dst) (.loc (.reg t.kit.resultScratch)))
          c.next after ∧
        t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
          { c.lin with
            pc := c.lin.pc + 1, vals := Lin.setVal c.lin.vals c.dst c.result, mem := c.outcome.mem,
            world := c.outcome.world, calls := c.lin.calls + 1 }
          after := by
  let ctx := t.kit.ctxOf c.image.fn
  let kept := t.kit.syscallKept ctx c.lin.pc (ctx.spot c.dst)
  have agrees := req.h.agrees
  obtain ⟨d, pr⟩ := syscall_post_run sp req
  refine
    ⟨d.after, by
      simpa [List.append_assoc] using req.post.runPost.append (pr.runRestores.append pr.runResult),
      ?_⟩
  have around := syscall_post_around sp.laws req pr
  have succ :
    c.lin.pc + 1 ∈
      successors ctx.live.code c.lin.pc (instrIndex t.kit.locIndex (.syscall c.args c.dst)) := by
    simp [StepAt.successors_next]
  refine
    around.agrees_after sp.laws
      ⟨req.post.worldFinal.trans req.pv.world, rfl, req.keepsRegions, fun loc live => ?_⟩
  by_cases isDst : loc = c.dst
  · subst isDst
    simpa [Lin.setVal] using pr.holds
  have before :=
    ((liveAt sp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) req.ok req.hget).after _ succ
          loc live).resolve_left
      (by simp [defsOf, isDst])
  have locOk := live_locOk sp.laws req.ok before
  show t.spotValue d.after (ctx.spot loc) = some (Lin.setVal c.lin.vals c.dst c.result loc)
  rw [show Lin.setVal c.lin.vals c.dst c.result loc = c.lin.vals loc by simp [Lin.setVal, isDst], ←
    agrees.live loc before]
  cases loc with
  | reg r =>
    obtain ⟨notScratch, _⟩ := (locOk_spot sp.laws locOk).2.1 r rfl
    show t.regs d.after r = t.regs c.mach r
    rw [pr.writesF.regs r fun hr => (pr.postF r hr).elim (fun e => isDst e) notScratch]
    by_cases inK : r ∈ kept
    · rw [pr.restoredRegs r inK, pr.trapSlot r inK]
    have notSave : r ∉ t.kit.saveOrder := fun hs =>
      inK
        (List.mem_filter.mpr
          ⟨hs, by
            simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true']
            exact
              ⟨liveAfterAt_of_succ ⟨req.hget, succ, live⟩,
                match hdst : c.dst with
                | .reg _ => by
                  simp only [SelCtx.spot, Spot.isReg, beq_eq_false_iff_ne]
                  exact fun e => isDst (by rw [hdst, e])
                | .stack _ => rfl⟩⟩)
    rw [pr.writesR.regs r fun hr => (pr.whichR r hr).elim inK fun hk => notScratch hk.1,
      req.post.regsKept r notSave notScratch, sp.laws.regs_withPc,
      (req.preOut.savesWrites.trans req.preOut.setupWrites).regs r fun hr =>
        (List.mem_append.mp hr).elim (fun hk => notScratch (req.preOut.savesScratch r hk)) fun hk =>
          (req.preOut.setupWhich r hk).elim notSave notScratch]
  | stack n =>
    exact around.slot sp.laws ⟨by simpa using isDst, ((locOk_spot sp.laws locOk).2.2 n rfl).1⟩

/-- Parameters of a Lin `syscall` site for `syscall_pattern`. This is data. -/
public structure SyscallSite (t : SelTarget) where
  /-- selected function image -/
  image : t.SelImage
  /-- active frame placement -/
  frameAt : t.FrameAt
  /-- Lin state before the syscall -/
  lin : Lin.State (Loc t.Reg) t.wordBits
  /-- Lin state after the syscall -/
  lin' : Lin.State (Loc t.Reg) t.wordBits
  /-- machine state before the syscall pattern -/
  mach : t.State
  /-- syscall argument operands -/
  args : List (Lin.Operand (Loc t.Reg))
  /-- destination location -/
  dst : Loc t.Reg

/-- Combined view and unpacked syscall evidence for `perform_view_unpacked`. This is proof-only
evidence. -/
private structure PerformViewUnpacked {wordBits : Nat} (c : PerformCtx wordBits)
    (target : MemViewTarget) (out out' : CallOutcome wordBits) (u : PerformData wordBits) :
    Prop where
  /-- machine-memory view correspondence for the syscall -/
  pv : PerformView c.spec c.oracle c.world c.mem target.machMem target.hidden c.args out out'
  /-- unpacked syscall shape evidence -/
  hu : PerformUnpacked c out u
  /-- machine-memory syscall result phrased with the unpacked number and arguments -/
  machPerf : c.spec.perform c.oracle c.world target.machMem (u.number :: u.rest) = some out'

/-- A syscall on Lin's memory view simultaneously yields `PerformView` and `PerformUnpacked`. -/
private theorem perform_view_unpacked {wordBits : Nat} {c : PerformCtx wordBits}
    {target : MemViewTarget} {out : CallOutcome wordBits}
    (view : MemView c.mem target.machMem target.hidden)
    (perform : c.spec.perform c.oracle c.world c.mem c.args = some out) :
    ∃ (out' : CallOutcome wordBits) (u : PerformData wordBits),
      PerformViewUnpacked c target out out' u := by
  obtain ⟨out', pv⟩ := perform_view (c := c) (target := target) view perform
  obtain ⟨u, hu⟩ := perform_unpacked (c := c) perform
  have machPerf := pv.perform
  rw [hu.callShape.argsEq] at machPerf
  exact ⟨out', u, pv, hu, machPerf⟩

/-- The pattern of a system call simulates Lin's step. It saves the registers of the save order
live after the call, places the number and the arguments and traps, and unless the call ends the
process, loads the saved registers back and stores the result to the destination. -/
public theorem syscall_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.SyscallSite} (at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach)
    (hget : c.image.fn.code[c.lin.pc]? = some (.syscall c.args c.dst)) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  have agrees := at_.at_.agrees
  obtain ⟨pat, pAt⟩ :=
    pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) at_.placed.selected hget
  let sc : SyscallStepCtx t :=
    ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, c.args, c.dst, pat⟩
  have h : StepAt sc.stepCtx := ⟨at_.placed.selected, agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
  obtain ⟨setup, hsetup, shape⟩ :=
    selectSyscall_ok (c := ⟨t.kit.ctxOf c.image.fn, c.lin.pc, _, _, pat⟩) pAt.selected
  obtain ⟨outcome, result, linSys⟩ :=
    lin_step_syscall (c := ⟨_, c.image.fn.code, c.lin, c.lin', c.args, c.dst⟩) hget hstep
  have hlin' := linSys.linEq
  dsimp only at hlin' shape
  obtain ⟨preData, preOut⟩ := syscall_pre_run ⟨laws, patterns⟩ h hsetup
  refine
    around_done laws (c :=
      ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, preData.set, _, _, t.kit.trap⟩) at_
      ⟨⟨by simpa [sc, shape, SelCtx.spot, List.append_assoc] using pAt.at_, by
          simpa [hlin', sc, shape, SelCtx.spot, List.append_assoc] using pAt.next⟩,
        by
        simpa [sc, shape, SelCtx.spot, List.append_assoc] using
          t.kit.maxInstrLen_ge c.image.fn hget pAt.selected,
        ⟨preOut.runSaves.append preOut.runSetup, preOut.preWrites⟩, fun instr codeIn pre => ?_⟩
  have agreesTrap := agrees_at_call (c := ⟨c.image.fn, c.frameAt, c.lin, c.mach, _⟩) agrees pre
  obtain ⟨out', u, pvu⟩ :=
    perform_view_unpacked (c :=
      ⟨t.syscalls c.image.env, t.oracle c.image.env, c.lin.world, c.lin.mem,
        Lin.Operand.evalList c.lin.vals c.args⟩)
      (target := ⟨t.mem _, c.frameAt.hidden (t.frameOf c.image.fn)⟩) agreesTrap.mem linSys.perform
  have ready' : t.trapReady preData.set (u.number :: u.rest) := by
    rw [← pvu.hu.callShape.argsEq]
    exact preOut.ready
  obtain ⟨next, trapOut⟩ :=
    syscall_trap_step ⟨laws, patterns⟩
      ⟨c.image, c.frameAt, c.lin, preData.set, _, u.number, u.rest, out', at_.placed, codeIn, instr,
        agreesTrap, ready', pvu.machPerf⟩
  refine
    ⟨1, next, fun _ _ => by omega, congrArg (Option.bind · (t.stepN c.image.env 0)) trapOut.hstep,
      SpWithin.one ⟨next, agreesTrap.spIn, trapOut.hstep, agreesTrap.spIn.of_sp trapOut.spNext⟩, ?_⟩
  by_cases ends : linuxSyscallExits u.number.toNat = true
  · exact
      .inr
        ⟨trapOut.exits ends, by simp [hlin', trapOut.worldNext, pvu.pv.world],
          ⟨u.number.toNat, by
            simp [trapOut.worldNext, pvu.pv.world, pvu.hu.callShape.worldEq,
              pvu.hu.callShape.nameEq],
            ends⟩⟩
  obtain ⟨final, post⟩ := trapOut.notExits (by simpa using ends)
  obtain ⟨after, runPost, agreesAfter⟩ :=
    syscall_post_agrees ⟨laws, patterns⟩ (c :=
      ⟨c.image, c.frameAt, c.lin, c.mach, preData, next, final, c.args, c.dst, setup, _, outcome,
        out', result, pat⟩)
      ⟨select_ok at_.placed.selected, hget, h, preOut, pre, pvu.pv, pvu.hu.keepsRegions,
        linSys.resultEq, trapOut.spNext, post⟩
  exact
    .inl
      ⟨post.pcNext, after, by simpa [SelCtx.spot, List.append_assoc] using runPost, by
        simpa [hlin'] using agreesAfter⟩

end SelTarget

end Millipede.Backend
