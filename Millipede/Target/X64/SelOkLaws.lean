module

public import Millipede.Target.X64.Target
public import Millipede.Target.X64.AsmLayout
public import Millipede.Backend.SelRuns

/-!
# The laws of the x86-64 machine for selection

`laws : target.Laws` gives what the generic proof of selection asks of the x86-64 model. Most of
its fields are facts about `withPc`, which only sets `rip`, and register facts that `decide`
checks. A plain instruction and a step of the machine keep every byte that may not be written,
`MemKept.of_execPlain` and `MemKept.of_step`, because each write is checked to be writable.
`assembledRuns` says that placed assembled bytes step as `stepCode` steps: `step_at` fetches and
executes an instruction that asks for no relocation, and a jump reads its label's offset from the
layout the assembler checked.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (MemKept codeAddr)

/-- How the target sees an instruction's control. -/
@[simp] theorem ctl_eq (instr : target.Instr) : target.ctl instr = ctlOf instr := rfl

/-- How the target runs a plain instruction. -/
@[simp] theorem exec_eq (state : target.State) (instr : target.Instr) :
    target.exec state instr = execPlain state state.rip instr := rfl

/-! ## Memory kept -/

/-- Writing bytes into memory that may be written keeps the code. -/
theorem MemKept.of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
    (hwritable : mem.writable addr count = true) (hlen : data.length ≤ count) :
    MemKept mem (mem.writeBytes addr data) := by
  refine ⟨rfl, fun a hnot => ?_⟩
  simp only [Memory.writeBytes]
  split
  · simp only [Memory.writable, List.all_eq_true, List.mem_range] at hwritable hnot
    have := hwritable (a - addr) (by omega)
    rw [show addr + (a - addr) = a by omega] at this
    simp [this] at hnot
  · rfl

/-- A store, defined or not, keeps the code and the exit status. -/
theorem MemKept.of_storeAt {state next : MachState} {count addr : Nat} {value : Option (BitVec 64)}
    (hstore : state.storeAt count addr value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  unfold MachState.storeAt storeWord at hstore
  split at hstore <;> (try split at hstore) <;>
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq] at hstore
  all_goals first
    | (obtain ⟨_, rfl, rfl⟩ := hstore
       exact ⟨MemKept.of_writeBytes _ (by assumption) (by simp [Memory.natBytes]), rfl⟩)
    | (obtain ⟨_, h, _⟩ := hstore; exact h.elim)
    | (subst hstore; exact ⟨MemKept.refl _, rfl⟩)

/-- A push keeps the code and the exit status. -/
theorem MemKept.of_pushOpt {state next : MachState} {value : Option (BitVec 64)}
    (hpush : state.pushOpt value = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  simp only [MachState.pushOpt, bind, Option.bind_eq_some_iff] at hpush
  exact (MemKept.of_storeAt hpush.choose_spec.2 :)

/-- A plain instruction keeps the code and the exit status. -/
theorem MemKept.of_execPlain {state next : MachState} {nextRip : BitVec 64} {instr : Instr}
    (hexec : execPlain state nextRip instr = some next) :
    MemKept state.mem next.mem ∧ next.exitStatus = state.exitStatus := by
  cases instr <;> simp only [execPlain, MachState.store, MachState.pop, MachState.setReg,
    MachState.setRegOpt, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at hexec
  case div =>
    split at hexec <;> simp only [Option.bind_eq_some_iff] at hexec <;>
      obtain ⟨_, _, _, _, hif⟩ := hexec <;> split at hif <;> cases hif <;>
      exact ⟨MemKept.refl _, rfl⟩
  all_goals grind [MemKept.refl, MemKept.of_storeAt, MemKept.of_pushOpt]

/-- Every buffer a call writes may be written when its buffers are accessible. -/
theorem writes_writable {buffers : SyscallBuffers} {args : List Nat} {mem : Memory}
    (haccess : buffers.accessible args mem = true) :
    ∀ buf ∈ buffers.writes, mem.writable (buf.addr args) buf.len = true := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at haccess
  exact haccess.2

/-- A system call as the shared model makes it keeps the code. -/
theorem MemKept.of_perform {width : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {args : List (Word width)} {out : CallOutcome width}
    (hperform : spec.perform oracle world mem args = some out) : MemKept mem out.mem := by
  unfold SyscallSpec.perform at hperform
  split at hperform; · cases hperform
  simp only at hperform
  split at hperform <;> cases hperform
  split
  · exact MemKept.refl _
  · exact MemKept.of_writeBytes _ (writes_writable ‹_› _ (by simp [SyscallBuffers.writes, *]))
      (List.length_take_le _ _)

/-- Writing the answer of a call of C over buffers that may be written keeps the code. -/
theorem MemKept.of_writeBuffers (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8),
      (∀ buf ∈ bufs, state.mem.writable (buf.addr args) buf.len = true) →
      MemKept state.mem (state.writeBuffers args bufs out).mem
  | [], _, _, _ => MemKept.refl _
  | buf :: bufs, state, out, hwritable => by
    simp only [MachState.writeBuffers]
    have hfirst := MemKept.of_writeBytes (out.take buf.len)
      (hwritable buf (List.mem_cons_self ..)) (List.length_take_le _ _)
    refine hfirst.trans (MemKept.of_writeBuffers args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } _ fun other hother => ?_)
    rw [(SelTarget.access_of_regions hfirst.regions _ _).2]
    exact hwritable other (List.mem_cons_of_mem _ hother)

/-- A call of C keeps the code. -/
theorem MemKept.of_callC {env : MachEnv} {state next : MachState} {entry : CEntry}
    {nextRip : BitVec 64} (hcall : callC env state entry nextRip = some next) :
    MemKept state.mem next.mem := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at hcall
  obtain ⟨rsp, -, regArgs, -, stackArgs, -, pushed, hpushed, hrest⟩ := hcall
  split at hrest
  · cases hrest
  · rename_i hok
    simp only [Option.some.injEq] at hrest
    subst hrest
    have hpush := (MemKept.of_pushOpt hpushed).1
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      not_or, Bool.not_eq_false] at hok
    refine hpush.trans ?_
    have hwritable := fun buf hbuf => (SelTarget.access_of_regions hpush.regions _ _).2.trans
      (writes_writable hok.1.2 buf hbuf)
    split <;> (try split) <;> exact MemKept.of_writeBuffers _ _ pushed _ hwritable

/-- A step of the machine keeps the code. -/
theorem MemKept.of_step {env : MachEnv} {state next : MachState}
    (hstep : step env state = some next) : MemKept state.mem next.mem := by
  simp only [step, bind] at hstep
  split at hstep
  · simp at hstep
  simp only [Option.bind_eq_some_iff] at hstep
  obtain ⟨_, _, hexec⟩ := hstep
  unfold exec at hexec
  split at hexec <;> try
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hexec
  · obtain ⟨effect, heffect, hrest⟩ := hexec
    split at hrest <;> cases hrest
    simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at heffect
    obtain ⟨_, _, _, _, _, _, out, hout, _, _, rfl⟩ := heffect
    exact MemKept.of_perform hout
  · exact (MemKept.of_execPlain hexec).1
  all_goals try first
    | (subst hexec; exact MemKept.refl _)
    | (obtain ⟨_, _, rfl⟩ := hexec; exact MemKept.refl _)
  split at hexec
  · exact MemKept.of_callC hexec
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hexec
    obtain ⟨_, hpushed, rfl⟩ := hexec
    exact (MemKept.of_pushOpt hpushed).1

/-! ## The next address -/

/-- A plain instruction does not read `rip` from the state, only the address of the next
instruction it is given. -/
theorem execPlain_withRip (state : MachState) (rip next : BitVec 64) (instr : Instr) :
    execPlain { state with rip } next instr = execPlain state next instr := by
  cases instr
  case push src =>
    simp only [execPlain, MachState.pushOpt, MachState.storeAt, MachState.setReg, bind,
      Option.bind_assoc]
    cases state.regs .rsp <;> cases state.regs src <;>
      simp only [Option.bind_none, Option.bind_some, Option.bind_assoc] <;> first
        | rfl
        | (split <;> rename_i hwrite <;>
            simp only [hwrite, ↓reduceIte, Option.bind_some, Option.bind_none] <;> rfl)
  all_goals first
    | rfl
    | (simp only [execPlain, MachState.store, MachState.storeAt, MachState.pop, MachState.addr,
        bind, Option.bind_assoc]; rfl)
    | (simp only [execPlain, bind]; congr 1; funext a; congr 1; funext b; split <;> rfl)
    | (simp only [execPlain, bind]; congr 1; funext a; split <;> rfl)

/-- A plain instruction runs alike from any next address and keeps it. -/
theorem exec_withPc (state : MachState) (addr : BitVec 64) (instr : Instr)
    (plain : ctlOf instr = .plain) :
    target.exec { state with rip := addr } instr =
      (target.exec state instr).map ({ · with rip := addr }) := by
  show execPlain _ addr instr = (execPlain state state.rip instr).map _
  rw [execPlain_withRip, execPlain_rip state state.rip addr instr (by rintro rfl; cases plain)]
  rfl

/-! ## Assembled bytes run as their instructions -/

/-- The patched bytes of an assembled function placed in executable memory. This is proof-only
evidence. -/
structure AssembledAt (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (mem : Memory) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : assemble instrs = .ok asm
  /-- the relocations are patched for the placement -/
  patched : patchedBytes placement asm = some bytes
  /-- the patched bytes are in executable memory at the code address -/
  placed : X64.Placed env mem placement.codeBase bytes

/-- A placed function in the sense of `SelTarget.Placed` is assembled at its address. -/
theorem assembledAt {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {mem : Memory} (placed : target.Placed env placement instrs asm mem) :
    ∃ bytes, AssembledAt env placement instrs asm bytes mem := by
  obtain ⟨bytes, hpatch, hmem⟩ := placed.placed
  have piece := placed.codeIn _ hmem
  exact ⟨bytes, placed.assembled, hpatch, piece.bytesAt, piece.fetchable, piece.noWrap⟩

/-- One patch of `patchedBytes`. -/
def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let field : Int := target + reloc.addend - (placement.codeBase + reloc.offset)
  if fitsSigned 32 field then
    some (bytes.take reloc.offset ++ Memory.natBytes (field % 2 ^ 32).toNat 4 ++
      bytes.drop (reloc.offset + 4))
  else none

/-- A patch keeps the length and every byte outside its field. -/
theorem patchStep_keeps (placement : Placement) :
    ∀ bytes reloc out, patchStep placement bytes reloc = some out →
      reloc.offset + 4 ≤ bytes.length → out.length = bytes.length ∧
        ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]? := by
  intro bytes reloc out h hfit
  simp only [patchStep] at h
  cases htarget : placement.symbolAddr reloc.symbol <;>
    simp only [htarget, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  split at h <;> cases h
  exact patch_preserves bytes _ reloc.offset (by simp [Memory.natBytes]) hfit

/-- Patching keeps the length of the bytes and every byte outside all the relocations' fields. -/
theorem patched_keeps {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} (layout : asm.Layout instrs) (patched : patchedBytes placement asm = some bytes)
    (p : Nat) (hp : ∀ reloc ∈ asm.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p) :
    bytes.length = asm.bytes.length ∧ bytes[p]? = asm.bytes[p]? :=
  foldlM_patch _ (patchStep_keeps placement) _ _ _ patched layout.reloc_fit p hp

/-- A relocation is the one the instruction at `pc` asks for, or its field lies outside that
instruction's bytes, in those of the instruction that asks for it. -/
theorem reloc_apart {instrs : List Instr} {asm : AsmOut} (layout : asm.Layout instrs) {pc : Nat}
    {instr : Instr} (hget : instrs[pc]? = some instr) (reloc : AsmReloc) (hmem : reloc ∈ asm.relocs) :
    relocAt instr (asm.offsets.getD pc 0) = some reloc ∨ reloc.offset + 4 ≤ asm.offsets.getD pc 0 ∨
      asm.offsets.getD (pc + 1) 0 ≤ reloc.offset := by
  obtain ⟨index, other, hother, hreloc, hstart, hend⟩ := layout.reloc_field reloc hmem
  have hpc := (List.getElem?_eq_some_iff.mp hget).1
  have hindex := (List.getElem?_eq_some_iff.mp hother).1
  rcases Nat.lt_trichotomy index pc with hlt | rfl | hgt
  · have := layout.mono (index + 1) pc (by omega) (by omega); omega
  · rw [hget] at hother; cases hother; exact .inl hreloc
  · have := layout.mono (pc + 1) index (by omega) (by omega); omega

/-- Patching the relocations of an assembled function keeps the bytes of every instruction that
asks for no relocation, such as the one at index `pc`. -/
theorem patched_slice {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} (layout : asm.Layout instrs) (patched : patchedBytes placement asm = some bytes)
    {pc : Nat} {instr : Instr} (hget : instrs[pc]? = some instr)
    (noReloc : relocAt instr (asm.offsets.getD pc 0) = none) :
    bytes.length = asm.bytes.length ∧
      ∀ count, asm.offsets.getD pc 0 + count ≤ asm.offsets.getD (pc + 1) 0 →
        (bytes.drop (asm.offsets.getD pc 0)).take count =
          (asm.bytes.drop (asm.offsets.getD pc 0)).take count := by
  refine ⟨(patched_keeps layout patched asm.bytes.length fun r hr => .inr (layout.reloc_fit r hr)).1,
    fun count hcount => List.ext_getElem? fun i => ?_⟩
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · refine (patched_keeps layout patched _ fun reloc hmem => ?_).2
    rcases reloc_apart layout hget reloc hmem with h | h | h
    · rw [noReloc] at h; cases h
    all_goals omega
  · rfl

/-- From the offset of an instruction that is not a label and asks for no relocation, the
machine fetches the machine instruction it stands for and executes it, falling through to the
offset of the next instruction. -/
theorem step_at {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {bytes : List UInt8} {state : MachState} {pc : Nat} {instr : Instr} {expected : MachInstr}
    (code : AssembledAt env placement instrs asm bytes state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc)
    (hget : instrs[pc]? = some instr) (hnotLabel : ∀ label, instr ≠ .label label)
    (hreloc : relocAt instr (asm.offsets.getD pc 0) = none)
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) :
    step env state = exec env state (codeAddr placement asm (pc + 1)) expected := by
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hok := layout.instrOk pc instr hget
  unfold AsmOut.instrOk at hok
  split at hok
  · exact absurd rfl (hnotLabel _)
  simp only [hexp] at hok
  split at hok
  · rename_i enc henc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hlen, hnext⟩, hslice⟩ := hok
    -- the bytes of the instruction are the assembled ones
    obtain ⟨hbytesLen, hsame⟩ := patched_slice layout code.patched hget hreloc
    have hend := layout.le_length (pc + 1) (by omega)
    have hfetch := fetch_at env state placement.codeBase (asm.offsets.getD pc 0) bytes enc expected
      code.placed hrip henc hlen (by omega) ((hsame enc.length (by omega)).trans hslice)
    simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
      Option.bind_eq_bind, Option.bind_some, hrip, codeAddr, BitVec.ofNat_add_ofNat, hnext,
      Nat.add_assoc]
  · cases hok

/-- An address plus the difference of two offsets from it is the other offset. -/
theorem ofNat_add_ofInt_sub (base offset target : Nat) :
    BitVec.ofNat 64 (base + offset) + BitVec.ofInt 64 ((target : Int) - offset) =
      BitVec.ofNat 64 (base + target) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The index of a label in a list of instructions is where it first is. -/
theorem labelIndex_eq (code : List Instr) (l : Nat) :
    target.labelIndex code l =
      code.findIdx? fun i => match ctlOf i with | .label l' => l' == l | _ => false := by
  unfold SelTarget.labelIndex; congr 1; funext i; cases i <;> rfl

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_get (code : List Instr) (label index : Nat)
    (h : target.labelIndex code label = some index) : code[index]? = some (.label label) := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp ((labelIndex_eq _ _).symm.trans h)
  rw [List.getElem?_eq_some_iff]
  exact ⟨hlt, by revert hp; cases code[index] <;> simp [ctlOf]⟩

/-- **The assembler's bytes run as its instructions do.** From the offset of the instruction of
index `pc` the machine takes the step `stepCode` takes: none for a label, and otherwise one fetch,
decode and execution, which lands at the offset of the instruction `stepCode` goes on to. A plain
instruction is fetched by `step_at` and runs as `execPlain` does whatever it falls through to; a
jump reads its label's offset from the labels, which the check ties to the label's index. Before
the step, if any, the state is the first. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (pc : Nat) (next : target.CodeStep)
    (placed : target.Placed env placement instrs asm state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm pc)
    (hstep : target.stepCode instrs pc state = some next) :
    ∃ steps, target.stepN env steps state =
        some { next.state with rip := codeAddr placement asm next.pc } ∧
      ∀ k inner, k < steps → target.stepN env k state = some inner →
        inner.regs .rsp = state.regs .rsp := by
  obtain ⟨bytes, code⟩ := assembledAt placed
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget'
  have hget : instrs[pc]? = some instr := hget'
  have stepAt := fun {expected} (notLabel : ∀ label, instr ≠ .label label) noReloc
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) =>
    step_at (env := env) code hrun hrip hget notLabel noReloc hexp
  simp only [ctl_eq] at hstep
  cases instr
  case label label =>
    -- no step: a label takes no bytes
    simp only [ctlOf, Option.some.injEq] at hstep
    subst hstep
    have hok := layout.instrOk pc _ hget
    simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
    refine ⟨0, ?_, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [show codeAddr placement asm (pc + 1) = state.rip by rw [hrip, codeAddr, codeAddr, hok.1]]
    rfl
  all_goals refine ⟨1, ?_, fun k inner hk h => by obtain rfl : k = 0 := (by omega); cases h; rfl⟩
  all_goals show (step env state).bind (target.stepN env 0) = _
  case jmp label =>
    simp only [ctlOf, Option.map_eq_some_iff] at hstep
    obtain ⟨index, hindex, rfl⟩ := hstep
    rw [stepAt (expected := .jmpRel ((asm.offsets.getD index 0 : Int) - asm.offsets.getD pc 0))
      (fun _ h => by cases h) rfl (by simp [expectedAt, layout.label_offset label index
      (labelIndex_get instrs label index hindex)])]
    simp only [exec, hrip, codeAddr, ofNat_add_ofInt_sub]
    rfl
  case jcc cond label =>
    simp only [ctlOf] at hstep
    cases hholds : cond.eval state.flags with
    | none => simp [hholds] at hstep
    | some holds =>
    simp only [hholds, Option.bind_some] at hstep
    -- the assembler found the label, or it would have refused the jump
    obtain ⟨found, hfound⟩ : ∃ found, asm.labels.find? (·.label == label) = some found := by
      have hok := layout.instrOk pc _ hget
      cases hf : asm.labels.find? (·.label == label) with
      | none => simp [AsmOut.instrOk, expectedAt, hf] at hok
      | some found => exact ⟨found, rfl⟩
    rw [stepAt (expected := .jccRel cond ((found.offset : Int) - asm.offsets.getD pc 0))
      (fun _ h => by cases h) rfl (by simp [expectedAt, hfound])]
    cases holds
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep; simp only [exec, hholds]; rfl
    · simp only [↓reduceIte, Option.map_eq_some_iff] at hstep
      obtain ⟨index, hindex, rfl⟩ := hstep
      have hlabel := layout.label_offset label index (labelIndex_get instrs label index hindex)
      rw [hfound, Option.some.injEq] at hlabel
      subst hlabel
      simp only [exec, hholds, hrip, codeAddr, ofNat_add_ofInt_sub]
      rfl
  all_goals try (simp [ctlOf] at hstep; done)
  -- a plain instruction, which falls through
  all_goals
    simp only [ctlOf, Option.map_eq_some_iff] at hstep
    obtain ⟨after, hafter, rfl⟩ := hstep
    rw [stepAt (expected := .plain _) (fun _ h => by cases h) rfl rfl]
    simp only [exec]
    rw [execPlain_rip state state.rip _ _ (by simp),
      (exec_eq state _).symm.trans hafter]
    rfl

/-- An assembled function's first instruction is at offset zero. -/
theorem offset_zero (instrs : List Instr) (asm : AsmOut) (h : assemble instrs = .ok asm) :
    asm.offsets.getD 0 0 = 0 := by
  unfold assemble at h
  split at h
  · cases h
  rename_i out hout
  split at h <;> cases h
  unfold assembleUnchecked at hout
  simp only [bind, Except.bind, pure, Except.pure] at hout
  split at hout
  · cases hout
  rename_i items _
  generalize growJumps _ items = grown at hout
  split at hout
  · simp [throw, throwThe, MonadExceptOf.throw] at hout
  split at hout
  · cases hout
  rename_i result hresult
  cases hout
  -- with no items the loop emits no bytes, and otherwise the first item is at zero
  cases grown with
  | nil => simp only [itemOffsets, List.zip_nil_left, List.forIn_nil] at hresult; cases hresult; rfl
  | cons item rest => simp [itemOffsets]

/-- The register numbers are distinct. -/
theorem regNum_inj (r r' : Reg) (h : r.num = r'.num) : r = r' := by
  cases r <;> cases r' <;> first | rfl | (simp [Reg.num] at h)

/-- A register that is neither reserved nor scratch is caller-saved or callee-saved, not both. -/
theorem saved_ok (r : Reg) : r ∉ regConv.reserved → r ∉ regConv.scratch →
    (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
      ¬ (r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) := by
  cases r <;> decide

/-- Each step of a fold of patches that succeeds succeeds. -/
theorem foldlM_step {f : List UInt8 → AsmReloc → Option (List UInt8)} {r : AsmReloc} :
    ∀ {relocs : List AsmReloc} {init result : List UInt8}, relocs.foldlM f init = some result →
      r ∈ relocs → ∃ bytes out, f bytes r = some out
  | [], _, _, _, hmem => by cases hmem
  | reloc :: rest, init, result, h, hmem => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨mid, hstep, h⟩ := h
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact ⟨_, _, hstep⟩
    · exact foldlM_step h hmem

/-- **A symbol a call names has an address** in every placement whose patch succeeds: the call
asks for a relocation against it, and the patch of that relocation looks the symbol up. -/
theorem call_symbol (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (i : Nat) (sym : String) (assembled : assemble instrs = .ok asm)
    (patched : patchedBytes placement asm = some bytes) (hget : instrs[i]? = some (.call sym)) :
    ∃ addr, placement.symbolAddr sym = some addr := by
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  have patched' : asm.relocs.foldlM (patchStep placement) asm.bytes = some bytes := patched
  obtain ⟨_, _, h⟩ := foldlM_step patched'
    (r := { offset := asm.offsets.getD i 0 + 1, symbol := sym, kind := .pc32, addend := -4 }) (by
      rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
      exact ⟨(.call sym, i), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt]⟩)
  simp only [patchStep] at h
  cases ha : placement.symbolAddr sym <;> simp_all

/-- The laws of x86-64 that the proof of selection uses. -/
theorem laws : target.Laws where
  -- `withPc` sets only `rip`
  pc_withPc _ _ := rfl; regs_withPc _ _ := rfl; mem_withPc _ _ := rfl; undef_withPc _ _ := rfl
  world_withPc _ _ := rfl; exitStatus_withPc _ _ := rfl; withPc_withPc _ _ _ := rfl
  withPc_pc _ := rfl; exec_withPc := exec_withPc
  retAt_withPc _ _ _ := Iff.rfl; trapReady_withPc _ _ _ := Iff.rfl
  branch_withPc instr holds l state addr h := by
    cases instr <;> simp [target, ctlOf] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  -- the machine keeps the code
  exec_exitStatus _ _ _ h := (MemKept.of_execPlain h).2
  exec_kept _ _ _ h := (MemKept.of_execPlain h).1
  step_kept _ _ _ h := MemKept.of_step h
  assembledRuns := assembledRuns
  offset_zero := offset_zero
  call_symbol := call_symbol
  resultScratch_kept := .inr rfl
  -- the registers and the convention
  regNum_inj := regNum_inj; regNum_lt r := (by cases r <;> decide); saved_ok := saved_ok
  sp_reserved := (by decide); fp_reserved := (by decide); fp_ne_sp := (by decide)
  allocatable_ok := (by decide); args_ok := (by decide); results_ok := (by decide)
  saveOrder_ok := (by decide); saveOrder_nodup := (by decide); args_nodup := (by decide)
  results_nodup := (by decide); calleeSaved_ok := (by decide); temp_scratch := (by decide)
  resultScratch_scratch := (by decide); moveScratch_scratch := (by decide)
  temp_ne_moveScratch := (by decide)
  frameConv_calleeSaved := rfl; frameConv_argRegCount := rfl; frameConv_saves := rfl
  frameConv_syscall _ _ := rfl
  -- how the target sees control
  ctl_label _ := rfl; ctl_jmp _ := rfl; ctl_call _ := rfl; ctl_trap := rfl; ctl_ret := rfl

end Millipede.X64.Sel
