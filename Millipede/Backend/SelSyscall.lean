module

public import Millipede.Backend.SelCall

/-!
# The pattern of a system call

`syscall_pattern` instantiates `EffectEnvelope.run` to prove that the pattern of a Lin `syscall`
simulates Lin's step. The pattern stores the registers of the save order live after the call to
their save slots, puts the number and the arguments where the trap reads them, traps, and after
the trap runs `trapPost`, loads the saved registers back, and stores the result to the destination.
A call that ends the process ends the run there with Lin's events. `perform_view` shows that the
call Lin makes on its view of memory is the machine's.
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
  cases hargs : c.args with
  | nil => simp [SyscallSpec.perform, hargs] at perform
  | cons number rest =>
    simp only [SyscallSpec.perform, hargs] at perform
    split at perform
    · cases perform
      exact ⟨by split <;> rfl, number, rest, _, _, rfl, rfl, rfl, rfl⟩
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
  cases hargs : c.args with
  | nil => simp [SyscallSpec.perform, hargs] at perform
  | cons number rest =>
    simp only [SyscallSpec.perform, hargs] at perform
    by_cases access :
      (c.spec.buffers number.toNat (rest.map (·.toNat))).accessible (rest.map (·.toNat)) c.mem =
        true
    rotate_left
    · simp [access] at perform
    simp only [access, ↓reduceIte, Option.some.injEq] at perform
    subst perform
    obtain ⟨machAccess, inputs⟩ := view_buffers view access
    cases hmach : c.spec.perform c.oracle c.world target.machMem (number :: rest) with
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
          have writable : c.mem.writable (buf.addr (rest.map (·.toNat))) buf.len = true := by
            simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access
            exact access.2 buf (by simp [SyscallBuffers.writes, hbuf])
          simp only [Memory.writeBytes, List.length_take]
          split
          · rename_i inside
            rw [MemView.visibleOfWritable view writable ⟨inside.1, by omega⟩] at hidden'
            cases hidden'
          · rfl

/-! ## Syscall site, pattern shape, and register restores -/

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

namespace SyscallSite

/-- Kept save-order registers saved across the system call. -/
private abbrev kept {t : SelTarget} (c : t.SyscallSite) : List t.Reg :=
  t.kit.syscallKept (t.kit.ctxOf c.image.fn) c.lin.pc ((t.kit.ctxOf c.image.fn).spot c.dst)

/-- Instructions storing each kept register to its save slot before the trap. -/
private abbrev saves {t : SelTarget} (c : t.SyscallSite) : List t.Instr :=
  c.kept.flatMap fun r =>
    t.kit.moveTo (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)) (.loc (.reg r))

/-- Instructions reloading each kept register from its save slot after the trap. -/
private abbrev restores {t : SelTarget} (c : t.SyscallSite) : List t.Instr :=
  c.kept.flatMap fun r =>
    t.kit.moveTo (.reg r) (.loc (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)))

/-- Instructions moving the syscall result from `resultScratch` to `c.dst`. -/
private abbrev resultMove {t : SelTarget} (c : t.SyscallSite) : List t.Instr :=
  t.kit.moveTo ((t.kit.ctxOf c.image.fn).spot c.dst) (.loc (.reg t.kit.resultScratch))

/-- Project a `SyscallSite` and its selected pattern to a `StepCtx`. -/
private abbrev stepCtx {t : SelTarget} (c : t.SyscallSite) (pat : List t.Instr) : t.StepCtx :=
  ⟨c.image.fn, c.image.instrs, c.frameAt, c.lin, c.mach, .syscall c.args c.dst, pat⟩

/-- Four-phase external-step envelope instantiated for a Lin `syscall` site. -/
private abbrev envelope {t : SelTarget} (c : t.SyscallSite) (setup : List t.Instr) (mid : t.State) :
    t.EffectEnvelope :=
  ⟨c.image, c.frameAt, c.lin, c.lin', c.mach, mid, c.saves ++ setup, t.kit.trap, t.kit.trapPost,
    c.restores ++ c.resultMove, [c.dst]⟩

end SyscallSite

/-- Evidence describing a Lin `syscall` step at a `SyscallSite`. This is proof-only evidence. -/
private structure LinSyscallStep {t : SelTarget} (c : t.SyscallSite)
    (outcome : CallOutcome t.wordBits) (result : Word t.wordBits) : Prop where
  /-- the syscall specification performs the call and returns `outcome` -/
  perform :
    (t.syscalls c.image.env).perform (t.oracle c.image.env) c.lin.world c.lin.mem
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

/-- Lin's step at a system call produces an outcome with one result word stored to `c.dst` and
updates memory and events. -/
private theorem lin_step_syscall {t : SelTarget} {c : t.SyscallSite}
    {junk : Nat → Loc t.Reg → Word t.wordBits}
    (hget : c.image.fn.code[c.lin.pc]? = some (.syscall c.args c.dst))
    (h :
      Lin.step (t.frameSetting c.image.env c.image.calls c.image.fn c.frameAt junk) c.image.fn.code
          c.lin =
        some (.running c.lin')) :
    ∃ outcome result, LinSyscallStep c outcome result := by
  simp only [Lin.step, hget] at h
  split at h
  · cases h
  rename_i outcome hperform
  obtain ⟨u, hu⟩ :=
    perform_unpacked (c :=
      ⟨t.syscalls c.image.env, t.oracle c.image.env, c.lin.world, c.lin.mem,
        Lin.Operand.evalList c.lin.vals c.args⟩)
      hperform
  have hresult := hu.callShape.resultsEq
  rw [hresult] at h
  simp only [Lin.setVals, Option.map_some, Option.some.injEq, Lin.Config.running.injEq] at h
  exact ⟨outcome, u.result, hperform, hresult, h.symm⟩

/-- A selected syscall pattern splits into saves, setup, trap, `trapPost`, restores, and result
move. -/
private theorem selectSyscall_ok {t : SelTarget} {c : t.SyscallSite} {pat : List t.Instr}
    (h :
      t.kit.selectSyscall (t.kit.ctxOf c.image.fn) c.lin.pc
          (c.args.map (t.kit.ctxOf c.image.fn).src) ((t.kit.ctxOf c.image.fn).spot c.dst) =
        .ok pat) :
    ∃ setup,
      t.kit.syscallSetup (t.kit.ctxOf c.image.fn) (c.args.map (t.kit.ctxOf c.image.fn).src) =
          .ok setup ∧
        pat =
          (c.saves ++ setup) ++ t.kit.trap :: (t.kit.trapPost ++ (c.restores ++ c.resultMove)) := by
  simp only [SelKit.selectSyscall, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  exact ⟨_, ‹_›, by simpa [List.append_assoc] using (Except.ok.inj h).symm⟩

/-- Reading the images of a list with `f` gives the list `g` gives, when each reads so. -/
private theorem mapM_map_of_each {α β γ : Type} {f : β → Option γ} {h : α → β} {g : α → γ} :
    ∀ {xs : List α}, (∀ x ∈ xs, f (h x) = some (g x)) → (xs.map h).mapM f = some (xs.map g)
  | [], _ => rfl
  | x :: xs, each => by
    rw [List.map_cons, List.mapM_cons, each x (by simp),
      mapM_map_of_each fun y hy => each y (List.mem_cons_of_mem _ hy)]
    rfl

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

/-- Loads of registers from frame words run straight, restoring each register while keeping
`resultScratch` untouched. -/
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
    obtain ⟨mid, hm⟩ :=
      patterns.moveTo_runs base size state (.reg r) (.loc (.slot (offset r))) v body
        (.inl (alloc r (by simp))) (fun _ e => by cases e) hv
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

/-! ## Phase 1 (saves + setup), Phase 2 (trap + `trapPost`), and Phase 3 (restores + result) -/

/-- Every register saved across a system call maps to a word-aligned save slot below the first
spill slot. -/
private theorem syscall_saveAt {t : SelTarget} (laws : t.Laws) {c : t.SyscallSite}
    {pat : List t.Instr} (h : StepAt (c.stepCtx pat)) :
    ∀ {r : t.Reg},
      r ∈ c.kept →
        t.kit.saveOffset (t.kit.ctxOf c.image.fn) r % t.wordBytes = 0 ∧
          t.kit.saveOffset (t.kit.ctxOf c.image.fn) r + t.wordBytes ≤
            (t.frameOf c.image.fn).spillOffset 0 := by
  intro r hr
  have inOrder : r ∈ t.kit.saveOrder := (List.mem_filter.mp hr).1
  have := List.idxOf_lt_length_of_mem inOrder
  have hwb : (t.frameOf c.image.fn).wordBytes = t.wordBytes := laws.frameConv_wordBytes
  have slots := h.saveSlots laws (laws.frameConv_syscall c.args c.dst)
  dsimp only [SyscallSite.stepCtx] at slots
  rw [ctxOf_frame] at slots
  have hle :
    t.wordBytes * t.kit.saveOrder.idxOf r + t.wordBytes ≤
      t.wordBytes * (t.frameOf c.image.fn).saveSlots := by
    rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_left t.wordBytes (by omega)
  refine
    ⟨by simpa [SelKit.saveOffset, ctxOf_frame] using saveOffset_mod t (t.frameOf c.image.fn) hwb _,
      ?_⟩
  simp only [SelKit.saveOffset, Frame.saveOffset, Frame.spillOffset, ctxOf_frame, hwb] at slots ⊢
  omega

/-- Outcome of running the pre-trap register saves and syscall argument setup. This is proof-only
evidence. -/
private structure SyscallPreOut (t : SelTarget) (c : t.SyscallSite) (setup : List t.Instr)
    (mid : t.State) : Prop where
  /-- the saves followed by syscall setup run straight from `c.mach` to `mid` -/
  runPre : t.Straight (c.saves ++ setup) c.mach mid
  /-- each saved register's slot holds its original value from `c.mach` in `mid` -/
  savedSlots :
    ∀ r ∈ c.kept,
      t.spotValue mid (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)) = t.regs c.mach r
  /-- every register outside `saveOrder` and scratch keeps its value from `c.mach` in `mid` -/
  nonSavedReg : ∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs mid r = t.regs c.mach r
  /-- `mid` is ready for the trap instruction with the evaluated arguments -/
  ready : t.trapReady mid (Lin.Operand.evalList c.lin.vals c.args)
  /-- the combined pre-trap sequence satisfies `PreWrites` -/
  preWrites : t.PreWrites c.image.fn c.frameAt c.mach mid

/-- The pre-trap register saves run straight into distinct save slots. -/
private theorem syscall_saves_run {t : SelTarget} (sp : t.TargetProof) {c : t.SyscallSite}
    {pat : List t.Instr} (h : StepAt (c.stepCtx pat)) :
    ∃ saved,
      t.StoresOut c.frameAt.sp (t.kit.saveOffset (t.kit.ctxOf c.image.fn)) (fun r => .loc (.reg r))
        c.kept c.mach saved := by
  let ctx := t.kit.ctxOf c.image.fn
  have fw := frame_words (t.frameOf c.image.fn)
  have spillData : (t.frameOf c.image.fn).spillOffset 0 ≤ (t.frameOf c.image.fn).dataOffset := by
    simp only [Frame.spillOffset, Frame.dataOffset, roundUp16]
    omega
  have inOrder : ∀ r ∈ c.kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ c.kept) => (sp.laws.saveOrder_ok r (inOrder r hr)).1
  have hwb : (t.frameOf c.image.fn).wordBytes = t.wordBytes := sp.laws.frameConv_wordBytes
  have hwbPos : 0 < t.wordBytes := by
    rcases sp.laws.wordBits_eq with hb | hb <;> simp [wordBytes, hb]
  have idxAt : ∀ r ∈ c.kept, t.kit.saveOrder[t.kit.saveOrder.idxOf r]? = some r := fun r hr => by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem (inOrder r hr)), List.getElem_idxOf]
  exact
    stores_run sp (sp :=
      ⟨c.frameAt.sp, (t.frameOf c.image.fn).stackBytes, t.kit.saveOffset ctx, fun r =>
        .loc (.reg r)⟩)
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
private theorem syscall_pre_run {t : SelTarget} (sp : t.TargetProof) {c : t.SyscallSite}
    {pat setup : List t.Instr} (h : StepAt (c.stepCtx pat))
    (hsetup :
      t.kit.syscallSetup (t.kit.ctxOf c.image.fn) (c.args.map (t.kit.ctxOf c.image.fn).src) =
        .ok setup) :
    ∃ mid, SyscallPreOut t c setup mid := by
  let ctx := t.kit.ctxOf c.image.fn
  obtain ⟨saved, stOut⟩ := syscall_saves_run sp h
  obtain ⟨savesRegs, savesWrites, savesScratch⟩ := stOut.writes
  have bodySaved := h.agrees.inBody.of_writes ⟨_, _, savesWrites, stOut.straight.sp⟩
  have used : ∀ a ∈ c.args, ∀ l, a = .loc l → l ∈ usesOf (c.stepCtx pat).instr := fun a ha l e =>
    List.mem_flatMap.mpr ⟨a, ha, by simp [e, operandLocs]⟩
  obtain ⟨set, hs⟩ :=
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
  have runSetup := hs.1
  have ready := hs.2.1
  obtain ⟨setupRegs, setupWrites, setupWhich⟩ := hs.2.2
  have notCallee : ∀ r ∈ savesRegs ++ setupRegs, r ∉ t.kit.conv.calleeSaved := fun r hr =>
    not_callee sp.laws
      ((List.mem_append.mp hr).elim (fun hsc => .inr (savesScratch r hsc)) fun hsc =>
        (setupWhich r hsc).imp_left fun hi => (sp.laws.saveOrder_ok r hi).2)
  refine
    ⟨set, stOut.straight.append runSetup, fun r hr => ?_, fun r notSave notScratch => ?_, ready,
      ⟨savesRegs ++ setupRegs, _, savesWrites.trans setupWrites,
        (stOut.straight.append runSetup).sp, notCallee, fun w hw => by
        simp only [List.append_nil, List.mem_map] at hw
        obtain ⟨r, hr, rfl⟩ := hw
        have hsave := (syscall_saveAt sp.laws h hr).2
        omega⟩⟩
  · rw [setupWrites.slot_apart
        ⟨_, runSetup.sp.trans bodySaved.sp, bodySaved.sp, bodySaved.defined, by simp⟩,
      stOut.stored r hr]
    rfl
  · exact
      (savesWrites.trans setupWrites).regs r fun hr =>
        (List.mem_append.mp hr).elim (fun hk => notScratch (savesScratch r hk)) fun hk =>
          (setupWhich r hk).elim notSave notScratch

/-- Non-exiting continuation of a syscall trap instruction through `trapPost`. This is proof-only
evidence. -/
private structure SyscallTrapCont (t : SelTarget) (e : t.EffectEnvelope) (next final : t.State)
    (result : Word t.wordBits) : Prop where
  /-- `trapPost` bridges `next` to `final` meeting `EffectKept` -/
  kept : t.EffectKept e next final
  /-- the syscall result sits in `resultScratch` -/
  resultHeld : t.regs final t.kit.resultScratch = some result
  /-- every register outside `saveOrder` and scratch is unchanged -/
  regsKept :
    ∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs final r = t.regs e.midAtCall r

/-- Outcome of executing a syscall trap instruction. This is proof-only evidence. -/
private structure SyscallTrapOut (t : SelTarget) (e : t.EffectEnvelope) (next : t.State)
    (number result : BitVec t.wordBits) (out' : CallOutcome t.wordBits) : Prop where
  /-- one step executes the trap instruction -/
  hstep : t.step e.image.env e.midAtCall = some next
  /-- stack pointer is unchanged by the trap -/
  spNext : t.regs next t.sp = t.regs e.midAtCall t.sp
  /-- world equals `out'.world` immediately after the trap -/
  worldNext : t.world next = out'.world
  /-- if the syscall exits, the machine enters an exited status -/
  exits : linuxSyscallExits number.toNat = true → (t.exitStatus next).isSome
  /-- otherwise `trapPost` runs to a state meeting `SyscallTrapCont` -/
  notExits : linuxSyscallExits number.toNat = false → ∃ final, SyscallTrapCont t e next final result

/-- A syscall trap instruction steps via `patterns.trap_step` to a `SyscallTrapOut` state whose
non-exiting branch already satisfies `EffectKept`. -/
private theorem syscall_trap_step {t : SelTarget} (sp : t.TargetProof) {c : t.SyscallSite}
    {setup : List t.Instr} {mid : t.State} (midReady : t.EffectMidReady (c.envelope setup mid)) :
    ∀ {u : PerformData t.wordBits} {outcome out' : CallOutcome t.wordBits}
      {result : Word t.wordBits},
      t.SelPlaced c.image →
        t.trapReady mid (u.number :: u.rest) →
        LinSyscallStep c outcome result →
        PerformView (t.syscalls c.image.env) (t.oracle c.image.env) c.lin.world c.lin.mem
          (t.mem (c.envelope setup mid).midAtCall) (c.frameAt.hidden (t.frameOf c.image.fn))
          (Lin.Operand.evalList c.lin.vals c.args) outcome out' →
        outcome.mem.regions = c.lin.mem.regions →
        (t.syscalls c.image.env).perform (t.oracle c.image.env) c.lin.world
            (t.mem (c.envelope setup mid).midAtCall) (u.number :: u.rest) =
          some out' →
        ∃ next, SyscallTrapOut t (c.envelope setup mid) next u.number result out' := by
  intro u outcome out' result placed ready linSys pv keepsRegions machPerform
  let e := c.envelope setup mid
  match
    sp.patterns.trap_step c.image.env c.image.placement c.image.instrs c.image.asm e.midAtCall
      e.callIndex (u.number :: u.rest) out' (placed.placedIn midReady.codeIn) midReady.instr
      (sp.laws.pc_withPc _ _) midReady.agreesMid.running
      ((sp.laws.trapReady_withPc _ _ _).mpr ready) midReady.agreesMid.defined
      (by
        rw [midReady.agreesMid.world]
        exact machPerform) with
  |
  ⟨next, hstep, spNext, worldNext, exits,
      notExits⟩ =>
    refine ⟨next, hstep, spNext, worldNext, exits, fun hno => ?_⟩
    match notExits hno with
    |
    ⟨_, pcNext, final, runPost, resScratch, regsKept, defRegs, memFinal, defined, worldFinal,
        exitFinal⟩ =>
      refine
        ⟨final,
          ⟨pcNext, runPost,
            ⟨runPost.sp.trans spNext, fun r callee =>
              regsKept r (fun hs => not_callee sp.laws (.inl (sp.laws.saveOrder_ok r hs).2) callee)
                (fun hs => not_callee sp.laws (.inr hs) callee),
              fun r _ hd => defRegs r hd, by
              dsimp only [e, SyscallSite.envelope]
              rw [memFinal, linSys.linEq]
              exact pv.view, fun a ha _ => by
              rw [memFinal]
              exact pv.hiddenEq a ha, by
              rw [memFinal]
              exact pv.regions, defined, exitFinal⟩,
            by simpa [e, linSys.linEq] using worldFinal.trans pv.world, by
            simpa [e, linSys.linEq] using keepsRegions⟩,
          by
          rw [resScratch, pv.results, linSys.resultEq]
          rfl, regsKept⟩

/-- Outcome of running post-trap register restores and the result store. This is proof-only
evidence. -/
private structure SyscallPostMoves (t : SelTarget) (c : t.SyscallSite) (final after : t.State)
    (result : Word t.wordBits) : Prop where
  /-- restores followed by result move run straight from `final` to `after` -/
  straight : t.Straight (c.restores ++ c.resultMove) final after
  /-- writes only `[c.dst]` and allowed non-callee-saved or destination registers -/
  post :
    ∃ regs,
      t.Writes regs (([c.dst].map (t.kit.ctxOf c.image.fn).spot).flatMap (t.spotWords c.frameAt.sp))
          final after ∧
        ∀ r ∈ regs, r ∈ t.kit.conv.calleeSaved → Loc.reg r ∈ [c.dst]
  /-- `c.dst` holds `result` in `after` -/
  holds : t.spotValue after ((t.kit.ctxOf c.image.fn).spot c.dst) = some result
  /-- any non-destination non-scratch register keeps its value across the syscall -/
  regKept :
    ∀ r,
      Loc.reg r ≠ c.dst →
        r ∉ t.kit.conv.scratch →
        (r ∉ c.kept → r ∉ t.kit.saveOrder) → t.regs after r = t.regs c.mach r

/-- Each saved register's save slot holds its original pre-syscall value after `trapPost`. -/
private theorem syscall_trap_slot {t : SelTarget} (laws : t.Laws) {c : t.SyscallSite}
    {pat setup : List t.Instr} {mid : t.State} (h : StepAt (c.stepCtx pat)) :
    ∀ {next final : t.State},
      SyscallPreOut t c setup mid →
        t.EffectMidReady (c.envelope setup mid) →
        t.EffectKept (c.envelope setup mid) next final →
        ∀ r ∈ c.kept,
          t.spotValue final (.slot (t.kit.saveOffset (t.kit.ctxOf c.image.fn) r)) =
            t.regs c.mach r := by
  intro next final preOut midReady ek r hr
  have spillData : (t.frameOf c.image.fn).spillOffset 0 ≤ (t.frameOf c.image.fn).dataOffset := by
    simp only [Frame.spillOffset, Frame.dataOffset, roundUp16]
    omega
  have hsave := (syscall_saveAt laws h hr).2
  rw [ek.slot midReady _
      (by
        dsimp only [SyscallSite.envelope]
        omega),
    ← preOut.savedSlots r hr]
  simp [EffectEnvelope.midAtCall, spotValue, wordAt, load8, anyUndef, laws.regs_withPc,
    laws.mem_withPc, laws.undef_withPc]

/-- Post-trap register restores and result move run straight and preserve non-destination
registers. -/
private theorem syscall_post_moves {t : SelTarget} (sp : t.TargetProof) {c : t.SyscallSite}
    {pat setup : List t.Instr} {mid : t.State} (h : StepAt (c.stepCtx pat)) :
    ∀ {next final : t.State} {result : Word t.wordBits},
      SyscallPreOut t c setup mid →
        t.EffectMidReady (c.envelope setup mid) →
        SyscallTrapCont t (c.envelope setup mid) next final result →
        t.InBody c.frameAt.sp (t.frameOf c.image.fn).stackBytes final →
        ∃ after, SyscallPostMoves t c final after result := by
  intro next final result preOut midReady cont bodyFinal
  let ctx := t.kit.ctxOf c.image.fn
  have inOrder : ∀ r ∈ c.kept, r ∈ t.kit.saveOrder := fun r hr => (List.mem_filter.mp hr).1
  have keptAlloc := fun r (hr : r ∈ c.kept) => (sp.laws.saveOrder_ok r (inOrder r hr)).1
  have dstOk := h.locOk (loc := c.dst) (.inr (by simp [defsOf]))
  have trapSlot := syscall_trap_slot sp.laws h preOut midReady cont.kept
  obtain ⟨restored, restOut⟩ :=
    restores_run sp.laws sp.patterns (t.kit.saveOffset ctx) c.kept final bodyFinal keptAlloc
      fun r hr => by
      rw [trapSlot r hr]
      exact h.keptHeld sp.laws rfl r (List.mem_filter.mp hr).2
  obtain ⟨writtenR, writesR, whichR⟩ := restOut.writes
  have resultKept : t.regs restored t.kit.resultScratch = some result := by
    rw [writesR.regs _ fun hr =>
        (whichR _ hr).elim
          (fun hk => (sp.laws.allocatable_ok _ (keptAlloc _ hk)).2 sp.laws.resultScratch_scratch)
          fun hk => sp.laws.resultScratch_kept.elim hk.2.1 hk.2.2,
      cont.resultHeld]
  obtain ⟨after, hm⟩ :=
    sp.patterns.moveTo_runs c.frameAt.sp (t.frameOf c.image.fn).stackBytes restored (ctx.spot c.dst)
      (.loc (.reg t.kit.resultScratch)) result
      (bodyFinal.of_writes ⟨_, _, writesR, restOut.straight.sp⟩) (locOk_spot sp.laws dstOk).1
      (fun _ e _ => by
        cases e
        exact sp.laws.resultScratch_kept)
      resultKept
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
  refine
    ⟨after, restOut.straight.append hm.1,
      ⟨writtenR ++ writtenF, by simpa [spotWords] using writesR.trans writesF, fun r hr callee =>
        (List.mem_append.mp hr).elim
          (fun h' =>
            absurd callee
              (not_callee sp.laws
                ((whichR r h').imp (fun hs => (sp.laws.saveOrder_ok r (inOrder r hs)).2) (·.1))))
          fun h' =>
          (postF r h').elim (by simp [·]) fun hs => absurd callee (not_callee sp.laws (.inr hs))⟩,
      hm.2.1, fun r isDst notScratch notIn => ?_⟩
  rw [writesF.regs r fun hr => (postF r hr).elim (fun e => isDst e) notScratch]
  by_cases inK : r ∈ c.kept
  · rw [restOut.regsHeld r inK, trapSlot r inK]
  have notSave := notIn inK
  rw [writesR.regs r fun hr => (whichR r hr).elim inK fun hk => notScratch hk.1,
    cont.regsKept r notSave notScratch, sp.laws.regs_withPc,
    preOut.nonSavedReg r notSave notScratch]

/-- Phase 3 post-trap register restores and result store, producing `EffectPostDone` for
`EffectEnvelope.run`. -/
private theorem syscall_post_done {t : SelTarget} (sp : t.TargetProof) {c : t.SyscallSite}
    {pat setup : List t.Instr} {mid : t.State} (h : StepAt (c.stepCtx pat)) :
    ∀ {next final : t.State} {outcome : CallOutcome t.wordBits} {result : Word t.wordBits},
      c.image.fn.code[c.lin.pc]? = some (.syscall c.args c.dst) →
        SyscallPreOut t c setup mid →
        t.EffectMidReady (c.envelope setup mid) →
        LinSyscallStep c outcome result →
        SyscallTrapCont t (c.envelope setup mid) next final result →
        t.Agrees (t.kit.ctxOf c.image.fn) c.frameAt
          { c.lin with
            pc := t.pastCode c.image.fn, mem := c.lin'.mem, world := c.lin'.world }
          final →
        ∃ after, t.EffectPostDone (c.envelope setup mid) final after := by
  intro next final outcome result hget preOut midReady linSys cont past
  obtain ⟨after, pm⟩ := syscall_post_moves sp h preOut midReady cont past.inBody
  refine ⟨after, pm.straight, pm.post, fun around loc live => ?_⟩
  dsimp only [SyscallSite.envelope] at live ⊢
  rw [linSys.linEq] at live ⊢
  dsimp only at live ⊢
  by_cases isDst : loc = c.dst
  · subst isDst
    simpa [Lin.setVal] using pm.holds
  have succ :
    c.lin.pc + 1 ∈
      successors (t.kit.ctxOf c.image.fn).live.code c.lin.pc
        (instrIndex t.kit.locIndex (.syscall c.args c.dst)) := by
    simp [StepAt.successors_next]
  have before :=
    ((liveAt sp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) (select_ok h.sel) hget).after _
          succ loc live).resolve_left
      (by simp [defsOf, isDst])
  have locOk :=
    live_locOk sp.laws (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) (select_ok h.sel) before
  rw [show Lin.setVal c.lin.vals c.dst result loc = c.lin.vals loc by simp [Lin.setVal, isDst], ←
    h.agrees.live loc before]
  cases loc with
  | reg r =>
    obtain ⟨notScratch, _⟩ := (locOk_spot sp.laws locOk).2.1 r rfl
    exact
      pm.regKept r isDst notScratch fun inK hs =>
        inK
          (List.mem_filter.mpr
            ⟨hs, by
              simp only [SelCtx.keeps, Bool.and_eq_true, Bool.not_eq_true']
              exact
                ⟨liveAfterAt_of_succ ⟨hget, succ, live⟩,
                  match hdst : c.dst with
                  | .reg _ => by
                    simp only [SelCtx.spot, Spot.isReg, beq_eq_false_iff_ne]
                    exact fun e => isDst (by rw [hdst, e])
                  | .stack _ => rfl⟩⟩)
  | stack n =>
    exact around.slot sp.laws (by simpa using isDst) ((locOk_spot sp.laws locOk).2.2 n rfl).1

/-- The pattern of a system call simulates Lin's step. It saves the registers of the save order
live after the call, places the number and the arguments and traps, and unless the call ends the
process, runs `trapPost`, loads the saved registers back, and stores the result to the destination. -/
public theorem syscall_pattern {t : SelTarget} (laws : t.Laws) (patterns : t.Patterns)
    {c : t.SyscallSite} (at_ : t.CallStepAt c.image c.frameAt c.lin c.lin' c.mach)
    (hget : c.image.fn.code[c.lin.pc]? = some (.syscall c.args c.dst)) :
    ∃ steps mach', t.CallStepDone c.image c.frameAt c.lin.pc c.lin' c.mach steps mach' := by
  obtain ⟨junk, hstep⟩ := at_.step
  obtain ⟨pat, pAt⟩ :=
    pattern_at (ps := ⟨c.image.fn, c.image.instrs, c.lin.pc⟩) at_.placed.selected hget
  have h : StepAt (c.stepCtx pat) :=
    ⟨at_.placed.selected, at_.at_.agrees, hget, pAt.selected, pAt.at_, pAt.next⟩
  obtain ⟨setup, hsetup, shape⟩ := selectSyscall_ok pAt.selected
  obtain ⟨outcome, result, linSys⟩ := lin_step_syscall hget hstep
  -- Phase 1: save live save-order registers and set up trap arguments.
  obtain ⟨mid, preOut⟩ := syscall_pre_run ⟨laws, patterns⟩ h hsetup
  have patEq : pat = (c.envelope setup mid).pattern := shape
  refine
    EffectEnvelope.run laws (e := c.envelope setup mid) at_
      ⟨⟨by simpa [← patEq] using pAt.at_, by simpa [linSys.linEq, ← patEq] using pAt.next⟩, by
        rw [← patEq]
        exact t.kit.maxInstrLen_ge c.image.fn hget pAt.selected, ⟨preOut.runPre, preOut.preWrites⟩,
        fun _ hl => h.locOk (.inr (by simpa [defsOf] using hl)), fun _ hr =>
        defs_saved laws ⟨_, List.mem_of_getElem? hget, by simpa [defsOf] using hr⟩, fun midReady =>
        ?_⟩
  -- Phase 2: execute the trap instruction and either exit early or bridge via `trapPost`.
  obtain ⟨out', pv⟩ :=
    perform_view (c :=
      ⟨t.syscalls c.image.env, t.oracle c.image.env, c.lin.world, c.lin.mem,
        Lin.Operand.evalList c.lin.vals c.args⟩)
      (target := ⟨t.mem _, c.frameAt.hidden (t.frameOf c.image.fn)⟩) midReady.agreesMid.mem
      linSys.perform
  obtain ⟨u, unpacked⟩ :=
    perform_unpacked (c :=
      ⟨t.syscalls c.image.env, t.oracle c.image.env, c.lin.world, c.lin.mem,
        Lin.Operand.evalList c.lin.vals c.args⟩)
      linSys.perform
  have machPerf := pv.perform
  rw [unpacked.callShape.argsEq] at machPerf
  have ready' : t.trapReady mid (u.number :: u.rest) := by
    rw [← unpacked.callShape.argsEq]
    exact preOut.ready
  obtain ⟨next, trapOut⟩ :=
    syscall_trap_step ⟨laws, patterns⟩ midReady at_.placed ready' linSys pv unpacked.keepsRegions
      machPerf
  refine
    ⟨1, next, fun _ _ => by omega, congrArg (Option.bind · (t.stepN c.image.env 0)) trapOut.hstep,
      SpWithin.one
        ⟨next, midReady.agreesMid.spIn, trapOut.hstep,
          midReady.agreesMid.spIn.of_sp trapOut.spNext⟩,
      ?_⟩
  by_cases ends : linuxSyscallExits u.number.toNat = true
  · exact
      .inr
        ⟨trapOut.exits ends, by simp [linSys.linEq, trapOut.worldNext, pv.world],
          ⟨u.number.toNat, by
            simp [trapOut.worldNext, pv.world, unpacked.callShape.worldEq,
              unpacked.callShape.nameEq],
            ends⟩⟩
  obtain ⟨final, cont⟩ := trapOut.notExits (by simpa using ends)
  -- Phase 3: restore saved registers and store the syscall result.
  exact
    .inl
      ⟨final, cont.kept, fun past =>
        syscall_post_done ⟨laws, patterns⟩ h hget preOut midReady linSys cont past⟩

end SelTarget

end Millipede.Backend
