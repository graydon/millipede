module

public import Millipede.Target.X64.SelCall

/-!
# A call reaches its callee and comes back

`call_runs` runs the `call` of a selected function and its callee, from a state ready for a call
under the C convention, to the return `ExitOk` describes or to an `exit` on the way, reaching the
callee only through `CalleesRealise`. At the entry of a C function the machine makes the whole
call in one step, and `callC_exits` shows that it returns with the outcome `cCallMeaning` gives.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)

/-! ## Writing the answer of a call of C -/

/-- Writing the answer keeps the regions. -/
@[simp] theorem Memory.writeBuffers_regions (mem : Memory) (args : List Nat) :
    ∀ (bufs : List Buffer) (out : List UInt8), (mem.writeBuffers args bufs out).regions = mem.regions
  | [], _ => rfl
  | buf :: bufs, out => by
    simp only [Memory.writeBuffers]
    rw [Memory.writeBuffers_regions _ args bufs]
    rfl

/-- A byte outside every buffer keeps its value. -/
theorem Memory.writeBuffers_outside (args : List Nat) (a : Nat) :
    ∀ (bufs : List Buffer) (mem : Memory) (out : List UInt8),
      (∀ buf ∈ bufs, ¬ (buf.addr args ≤ a ∧ a < buf.addr args + buf.len)) →
      (mem.writeBuffers args bufs out).bytes a = mem.bytes a
  | [], _, _, _ => rfl
  | buf :: bufs, mem, out, outside => by
    simp only [Memory.writeBuffers]
    rw [Memory.writeBuffers_outside args a bufs _ _ fun b hb => outside b (by simp [hb])]
    have := outside buf (by simp)
    simp only [Memory.writeBytes, List.length_take]
    split
    · omega
    · rfl

/-- Two memories that hold the same byte at `a` still do after the same answer is written. -/
theorem Memory.writeBuffers_congr (args : List Nat) (a : Nat) :
    ∀ (bufs : List Buffer) (mem mem' : Memory) (out : List UInt8), mem.bytes a = mem'.bytes a →
      (mem.writeBuffers args bufs out).bytes a = (mem'.writeBuffers args bufs out).bytes a
  | [], _, _, _, same => same
  | buf :: bufs, mem, mem', out, same => by
    simp only [Memory.writeBuffers]
    apply Memory.writeBuffers_congr args a bufs
    simp only [Memory.writeBytes]
    split
    · rfl
    · exact same

/-- Writing the answer on the machine writes it on the machine's memory and leaves every defined
byte defined. -/
theorem MachState.writeBuffers_eq (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8), ∃ undef : Nat → Bool,
      state.writeBuffers args bufs out =
        { state with mem := state.mem.writeBuffers args bufs out, undef } ∧
      ((∀ a, state.undef a = false) → ∀ a, undef a = false)
  | [], state, _ => ⟨state.undef, rfl, fun h => h⟩
  | buf :: bufs, state, out => by
    obtain ⟨undef, eq, defined⟩ := MachState.writeBuffers_eq args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } (out.drop buf.len)
    refine ⟨undef, by simp only [MachState.writeBuffers]; rw [eq]; rfl, fun h => defined ?_⟩
    intro a
    simp only [MachState.markBytes]
    split <;> simp [h]

/-! ## The view across a call of C -/

/-- Every buffer a call of C reads or writes is accessible on the machine when it is in Lin's
view. -/
theorem _root_.Millipede.Backend.MemView.accessible {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) : buffers.accessible args machMem = true := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access ⊢
  refine ⟨fun buf hbuf => ?_, fun buf hbuf => ?_⟩
  · exact Memory.readable_of_each fun i lt =>
      (view.readable _ (Memory.readable_byte (access.1 buf hbuf) lt)).1
  · exact Memory.writable_of_each fun i lt =>
      view.writable _ (Memory.writable_of_writable (access.2 buf hbuf) lt)

/-- The bytes a readable buffer in Lin's view holds are the machine's. -/
theorem _root_.Millipede.Backend.MemView.readBytes {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {addr count : Nat}
    (readable : linMem.readable addr count = true) :
    machMem.readBytes addr count = linMem.readBytes addr count := by
  simp only [Memory.readBytes]
  apply List.map_congr_left
  intro i hi
  exact view.agree _ (view.readable _ (Memory.readable_byte readable (by simpa using hi))).2

/-- The input buffers of a call Lin's memory lets through hold the machine's bytes. -/
theorem _root_.Millipede.Backend.MemView.inputs {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) :
    (buffers.inputs.flatMap fun buf => machMem.readBytes (buf.addr args) buf.len) =
      buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr args) buf.len := by
  refine congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access
  exact view.readBytes (access.1 buf hbuf)

/-- A byte of a buffer Lin may write is not hidden. -/
theorem _root_.Millipede.Backend.MemView.buffer_visible {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) {buf : Buffer} (written : buf ∈ buffers.writes)
    {a : Nat} (inside : buf.addr args ≤ a ∧ a < buf.addr args + buf.len) : hidden a = false :=
  view.writable_visible (SyscallBuffers.writes_writable access buf written) inside.1 inside.2

/-! ## The arguments of a call of C -/

/-- A `mapM` that gives each element's image gives the list of images. -/
theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]) → xs.mapM f = some ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, each => by
    have head : f x = some y := each 0 (by simp) (by simp)
    simp only [List.mapM_cons, head, Option.bind_eq_bind, Option.bind_some,
      mapM_some f xs ys (by simpa using len) (fun i h h' => each (i + 1) (by simpa using h)
        (by simpa using h')), Option.pure_def]
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

/-- The machine's `callC` reads the argument words of a call ready under the C convention. -/
theorem callC_args (call : CallFrom) (ready : CallReady call) (arity : Nat)
    (count : call.args.length = arity) :
    (cArgRegs.take arity).mapM call.state.regs = some (call.args.take argRegs.length) ∧
      (List.range (arity - cArgRegs.length)).mapM (fun i =>
          (call.state.loadAt 8 (call.rsp + BitVec.ofNat 64 (8 * i)).toNat).bind fun word => word) =
        some (call.args.drop argRegs.length) := by
  subst count
  have noWrap := ready.noWrap
  refine ⟨mapM_some _ _ _ (by simp [cArgRegs, argRegs, Nat.min_comm]) fun i h h' => ?_,
    mapM_some _ _ _ (by simp [cArgRegs, argRegs]) fun i h h' => ?_⟩
  · simp only [List.getElem_take]
    exact ready.regArgs i (by simp [cArgRegs] at h; simp [argRegs]; omega) (by simp at h'; omega)
  · simp only [List.getElem_range, List.getElem_drop]
    have lt : argRegs.length + i < call.args.length := by simp at h'; omega
    have load := ready.stackArgs (argRegs.length + i) lt (by omega)
    rw [show argRegs.length + i - argRegs.length = i by omega] at load
    have fits : (call.rsp + BitVec.ofNat 64 (8 * i)).toNat = call.rsp.toNat + 8 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [argRegs, List.length_cons, List.length_nil] at noWrap lt
      rw [Nat.mod_eq_of_lt (a := 8 * i) (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [fits, load, Option.bind_some]

/-! ## A call of C -/

theorem callC_exits (env : MachEnv) (call : CallFrom) (ready : CallReady call) (entry : CEntry)
    {outcome : CallOutcome 64}
    (meaning : cCallMeaning env.oracle entry call.state.world call.args call.linMem = some outcome) :
    ∃ final, callC env call.state entry call.next = some final ∧
      ExitOk call.entry (call.rsp - 8) call.next call.need call.hidden outcome final := by
  simp only [cCallMeaning] at meaning
  split at meaning
  · rename_i ok
    obtain ⟨count, access⟩ := ok
    simp only [Option.some.injEq] at meaning
    subst meaning
    obtain ⟨regs, stack⟩ := callC_args call ready entry.arity count
    have := ready.below; have := ready.room
    have hsub := toNat_sub_eight (rsp := call.rsp) (by omega)
    have hpush := push_eq call.next ready.held (by
      rw [hsub]; exact Memory.writable_sub ready.writable (by omega) (by omega))
    simp only [callC, ready.held, regs, stack, hpush, Option.bind_eq_bind, Option.bind_some,
      List.take_append_drop]
    -- the machine's checks pass, and it reads the bytes Lin reads
    have defIn : ∀ words : List Nat, (entry.buffers words).definedIn words call.state = true := by
      intro words; simp [SyscallBuffers.definedIn, MachState.anyUndef, ready.defined]
    simp only [show (call.rsp.toNat % 16 != 0) = false by simp [ready.aligned],
      ready.view.accessible access, ready.view.inputs access, defIn, Bool.not_true, Bool.or_false,
      Bool.false_eq_true, ite_false]
    -- name the words, the buffers and the extern call's outcome
    generalize call.args.map (·.toNat) = words at *
    generalize entry.buffers words = buffers at *
    generalize (World.callExtern env.oracle call.state.world
      { name := .cfn entry.symbol
        args := keepWords buffers.addrArgs 0 (maskWords entry.argBytes words)
        bytesIn := buffers.inputs.flatMap fun buf => call.linMem.readBytes (buf.addr words) buf.len })
      = extern
    obtain ⟨undef, written, writtenDefined⟩ := MachState.writeBuffers_eq words buffers.writes
      ((call.state.setReg .rsp (call.rsp - 8)).stored 8 (call.rsp - 8).toNat call.next)
      extern.answer.bytesOut
    rw [written]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨-, entryExit, entryRegions, entryDefined, entryRegs, -, entryBytes⟩ :=
      calleeEntry_facts call.state call.rsp call.next call.addr
    -- the state after the call with its result registers still to set
    let base : MachState := ({ call.entry with
      mem := call.entry.mem.writeBuffers words buffers.writes extern.answer.bytesOut, undef }.forgetRegs
        callerSavedRegs).setReg .rsp call.rsp
    have key : ∀ result : MachState, result.mem = base.mem → result.exitStatus = base.exitStatus →
        result.undef = base.undef → (∀ r, r ≠ .rax → r ≠ .rdx → result.regs r = base.regs r) →
        (∀ i (h : i < (cResults entry words extern.answer.result).length)
          (h' : i < resultRegs.length),
          result.regs resultRegs[i] = some (cResults entry words extern.answer.result)[i]) →
        ExitOk call.entry (call.rsp - 8) call.next call.need call.hidden
          { results := cResults entry words extern.answer.result,
            mem := call.linMem.writeBuffers words buffers.writes extern.answer.bytesOut,
            world := extern.world }
          { result with world := extern.world, flags := Flags.undefined, rip := call.next } := by
      intro result mem exit undefs regs results
      have regions : result.mem.regions = call.entry.mem.regions := by
        rw [mem]; simp [base, MachState.setReg, MachState.forgetRegs]
      have linRegions : (call.linMem.writeBuffers words buffers.writes
          extern.answer.bytesOut).regions = call.linMem.regions := by simp
      refine
        { rip := rfl
          running := exit.trans (entryExit.trans ready.running)
          rspPopped := by
            rw [regs _ (by decide) (by decide)]
            simp [base, MachState.setReg, BitVec.sub_add_cancel]
          saved := fun r hr => ?_
          results := results
          world := rfl
          mem := fun a outside => ?_
          regions := regions
          defined := fun a => by rw [undefs]; exact writtenDefined (entryDefined ready.defined) a
          readable := fun a h => ?_
          writable := fun a h => ?_ }
      · -- `rbp` and the callee-saved registers are neither caller-saved nor results
        have notCaller := (by decide : ∀ r ∈ Reg.rbp :: calleeSaved,
          r ∉ callerSavedRegs ∧ r ≠ .rsp ∧ r ≠ .rax ∧ r ≠ .rdx) r hr
        simp [regs r notCaller.2.2.1 notCaller.2.2.2, base, MachState.setReg, MachState.forgetRegs,
          notCaller.1, notCaller.2.1]
      · -- a byte outside the callee's stack is the outcome's, or as at entry when hidden
        rw [hsub, show call.rsp.toNat - 8 + 8 - call.need = call.rsp.toNat - call.need by omega]
          at outside
        simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le,
          Nat.not_lt] at outside
        rw [show result.mem.bytes a = (call.entry.mem.writeBuffers words buffers.writes
          extern.answer.bytesOut).bytes a by rw [mem]; rfl]
        cases hidden : call.hidden a
        · simp only [Bool.false_eq_true, ite_false]
          apply Memory.writeBuffers_congr
          rw [CallFrom.entry, entryBytes a (by rw [hsub]; omega)]
          exact ready.view.agree a hidden
        · exact Memory.writeBuffers_outside words a _ _ _ fun buf hbuf inside => by
            rw [ready.view.buffer_visible access hbuf inside] at hidden; cases hidden
      · rw [Memory.readable, linRegions] at h
        obtain ⟨readable, visible⟩ := ready.view.readable a h
        exact ⟨by simpa [Memory.readable, regions, CallFrom.entry, entryRegions] using readable,
          visible⟩
      · rw [Memory.writable, linRegions] at h
        simpa [Memory.writable, regions, CallFrom.entry, entryRegions] using ready.view.writable a h
    -- the result registers in each of the three cases
    by_cases hidden : entry.hiddenResult = true <;> by_cases two : entry.resultWords = 2 <;>
      simp only [hidden, two, ite_true, ite_false, Bool.false_eq_true] <;>
      refine key _ rfl rfl rfl (fun r ne ne' => by
        simp [base, MachState.setReg, ne, ne', CallFrom.entry, calleeEntry]; rfl) ?_ <;>
      intro i h h' <;> simp only [cResults, hidden, two, ite_true, ite_false,
        Bool.false_eq_true, List.length_take, List.length_cons, List.length_nil] at h ⊢ <;>
      rcases i with _ | _ | i <;>
      first
        | (simp only [resultRegs, List.length_cons, List.length_nil] at h'; omega)
        | simp_all [resultRegs, MachState.setReg]
  · cases meaning

/-! ## A call of a symbol -/

/-- The call is the `call` of a placed selected function: the instruction names a symbol the
function calls, placed at the call's address with the call's stack, the state is at the
instruction, the return address is the next instruction's, and the code is placed. This is
proof-only evidence. -/
structure CallSite (image : SelImage) (call : CallFrom) : Prop where
  /-- the state is at a `call` of the symbol, and the return address follows it -/
  instr : ∃ index, image.instrs[index]? = some (.call call.sym) ∧
    call.state.rip = codeAddr image.placement image.asm index ∧
    call.next = codeAddr image.placement image.asm (index + 1)
  /-- the function's code calls the symbol -/
  called : call.sym ∈ callSyms image.fn.code
  /-- the symbol is placed at the call's address -/
  addr : image.placement.symbolAddr call.sym = some call.addr
  /-- the call's stack is the symbol's -/
  need : call.need = image.placement.symbolStack call.sym
  /-- the code is placed -/
  codeIn : CodeIn image.env call.state.mem image.placement.code

/-- **A call returns as `ExitOk` says.** From the `call` of a placed selected function, ready under
the C convention with a view of memory that hides the callee's stack, the machine runs the call
of the symbol to a return as `ExitOk` says of the callee's entry, or to an `exit` on the way, and
keeps `rsp` within the callee's stack and the word of the return address.

The `call` instruction reaches the symbol's address. At the entry of a C function the machine
makes the call in that step, as `callC_exits` says; otherwise it enters the callee, whose code
realises its meaning. -/
theorem call_runs (image : SelImage) (placed : SelPlaced image) (call : CallFrom)
    (ready : CallReady call) (site : CallSite image call) {outcome : CallOutcome 64}
    (meaning : image.calls call.sym call.state.world call.args call.linMem = some outcome) :
    ∃ steps final, stepN image.env (1 + steps) call.state = some final ∧
      RspWithin image.env call.state (1 + steps) (call.rsp.toNat - call.need) call.rsp.toNat ∧
      (ExitOk call.entry (call.rsp - 8) call.next call.need call.hidden outcome final ∨
        ExitedEarly outcome final) := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  obtain ⟨index, hget, hrip, hnext⟩ := site.instr
  have := ready.below; have := ready.room
  have hsub := toNat_sub_eight (rsp := call.rsp) (by omega)
  have hcode := site.codeIn _ hpiece
  have stepped := call_step placed.assembled hpatch ⟨hcode.1, hcode.2, hcode.3, hcode.4⟩ hget
    site.addr ready.running hrip
  -- the `call` reaches the symbol's address
  have htarget := callRel_target image.placement.codeBase (image.asm.offsets.getD index 0) call.addr
  push_cast at htarget
  simp only [codeAddr] at hrip hnext
  have start : RspIn (call.rsp.toNat - call.need) call.rsp.toNat call.state :=
    ⟨call.rsp, ready.held, by omega, by omega⟩
  cases hc : cEntryAt image.env call.addr with
  | some entry =>
    -- a C function: the machine makes the call in this one step
    have cMeaning := placed.callees.realiseC call.sym site.called call.addr entry site.addr hc _ _ _
      _ meaning
    obtain ⟨final, ran, exit⟩ := callC_exits image.env call ready entry cMeaning
    have hstep : step image.env call.state = some final := by
      rw [stepped]
      simp only [cEntryAt] at hc
      simp only [exec, hrip, htarget, hc, ← hnext, ran]
    have hone : stepN image.env 1 call.state = some final := by simp [stepN, hstep]
    refine ⟨0, final, hone, RspWithin.upToOne start hone (Nat.le_refl 1)
      ⟨call.rsp, by rw [exit.rspPopped, BitVec.sub_add_cancel], by omega, by omega⟩, .inl exit⟩
  | none =>
    -- the callee's code: the `call` enters it, and it realises its meaning from there
    have hpush := push_eq call.next ready.held (by
      rw [hsub]; exact Memory.writable_sub ready.writable (by omega) (by omega))
    have hstep : step image.env call.state = some call.entry := by
      rw [stepped]
      simp only [cEntryAt] at hc
      simp only [exec, hrip, htarget, hc, ← hnext, hpush, Option.bind_eq_bind, Option.bind_some]
      rfl
    obtain ⟨hworld, -, hregions, hdef, -, hrspE, hbytes⟩ :=
      calleeEntry_facts call.state call.rsp call.next call.addr
    have viewE : MemView call.linMem call.entry.mem (fun a => call.hidden a ||
        inRange ((call.rsp - 8).toNat + 8 - call.need) call.need a) := by
      rw [hsub, show call.rsp.toNat - 8 + 8 - call.need = call.rsp.toNat - call.need by omega]
      refine (ready.view.of_hidden_change hregions fun a ha => hbytes a ?_).hide
        fun a ha readable => ?_
      · rw [hsub]
        refine Classical.byContradiction fun hin => ?_
        have := ready.hiddenStack a (by simp [inRange]; omega)
        simp_all
      · have := (ready.view.readable a readable).2
        rw [ready.hiddenStack a ha] at this; cases this
    have realises := placed.callees.realise call.sym site.called call.addr site.addr hc
    rw [← site.need] at realises
    obtain ⟨steps, final, hrun, hexitOk, hwithin⟩ := realises call.entry (call.rsp - 8) call.next
      call.args call.linMem call.hidden outcome (CodeIn.of_kept site.codeIn (MemKept.of_step hstep))
      (calleeEntry_ok call ready) viewE (hdef ready.defined) (by rw [CallFrom.entry, hworld]; exact meaning)
    refine ⟨steps, final, by rw [stepN_add]; simp [stepN, hstep, hrun], ?_, hexitOk⟩
    have hone : stepN image.env 1 call.state = some call.entry := by simp [stepN, hstep]
    rw [hsub, show call.rsp.toNat - 8 + 8 = call.rsp.toNat by omega] at hwithin
    exact RspWithin.append (RspWithin.upToOne start hone (Nat.le_refl 1)
      ⟨call.rsp - 8, hrspE, by rw [hsub]; omega, by rw [hsub]; omega⟩) hone hwithin

end Millipede.X64
