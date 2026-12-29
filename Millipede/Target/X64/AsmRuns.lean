module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.AsmLayout
public import Millipede.Backend.FixedAsmRuns

/-!
# Assembled bytes run as their instructions

`assembledRuns` proves that placed assembled bytes take, from the offset of each instruction, the
step `stepCode` takes, and `step_at` fetches and executes an instruction without a relocation.
-/

namespace Millipede.X64

open Millipede.Backend

/-- A patch keeps the length and every byte outside its field. -/
public theorem patchStep_keeps (placement : Placement) : PatchStepKeeps (patchStep placement) := by
  refine ⟨fun bytes reloc out h hfit => ?_⟩
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h <;> cases h
  exact patch_preserves bytes _ reloc.offset (by simp [Memory.natBytes]) hfit

/-- A function's instructions, assembled output, placement, and patched bytes. This is data. -/
public structure PatchedCode where
  /-- placement of the assembled image -/
  placement : Placement
  /-- instruction list before assembly -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- patched machine bytes -/
  bytes : List UInt8

/-- Evidence that `code` satisfies the assembler layout and patched bytes match `patchedBytes`.
This is proof-only evidence. -/
public structure PatchedCode.Valid (code : PatchedCode) : Prop where
  /-- `code.asm` satisfies the checked layout for `code.instrs` -/
  layout : code.asm.Layout code.instrs
  /-- patching `code.asm` for `code.placement` yields `code.bytes` -/
  patched : patchedBytes code.placement code.asm = some code.bytes

/-- Patching keeps the length of the bytes and every byte outside all relocation fields. -/
public theorem patched_keeps {code : PatchedCode} (valid : code.Valid) (pos : Nat)
    (apart : ∀ reloc ∈ code.asm.relocs, pos < reloc.offset ∨ reloc.offset + 4 ≤ pos) :
    code.bytes.length = code.asm.bytes.length ∧ code.bytes[pos]? = code.asm.bytes[pos]? :=
  foldlM_patch
    { stepKeeps := patchStep_keeps code.placement
      folded := valid.patched
      fits := valid.layout.reloc_fit
      apart }

/-- Patching keeps the length and the bytes of an instruction that asks for no relocation. -/
private theorem patched_slice {code : PatchedCode} (valid : code.Valid) {pc : Nat} {instr : Instr}
    (hget : code.instrs[pc]? = some instr)
    (noReloc : relocAt instr (code.asm.offsets.getD pc 0) = none) :
    code.bytes.length = code.asm.bytes.length ∧
      ∀ count,
        code.asm.offsets.getD pc 0 + count ≤ code.asm.offsets.getD (pc + 1) 0 →
          (code.bytes.drop (code.asm.offsets.getD pc 0)).take count =
            (code.asm.bytes.drop (code.asm.offsets.getD pc 0)).take count := by
  have hpc : pc < code.instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hapart :
    ∀ pos,
      code.asm.offsets.getD pc 0 ≤ pos →
        pos < code.asm.offsets.getD (pc + 1) 0 →
        ∀ reloc ∈ code.asm.relocs, pos < reloc.offset ∨ reloc.offset + 4 ≤ pos := by
    intro pos hlow hhigh reloc hmem
    obtain ⟨index, other, field⟩ := valid.layout.reloc_field reloc hmem
    have hstart := field.startLe
    have hend := field.endLe
    rcases Nat.lt_trichotomy index pc with hlt | rfl | hgt
    · have hmono := valid.layout.mono (index + 1) pc (by omega) (by omega)
      omega
    · have hfi := field.instrAt
      rw [hget, Option.some.injEq] at hfi
      have hrel := field.relocEq
      rw [← hfi, noReloc] at hrel
      cases hrel
    · have hotherLt := (List.getElem?_eq_some_iff.mp field.instrAt).1
      have hmono := valid.layout.mono (pc + 1) index (by omega) (by omega)
      omega
  have hlen :=
    (patched_keeps valid code.asm.bytes.length fun r hr => .inr (valid.layout.reloc_fit r hr)).1
  refine ⟨hlen, fun count hcount => List.ext_getElem? fun i => ?_⟩
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact (patched_keeps valid _ (hapart _ (by omega) (by omega))).2
  · rfl

/-- Inputs describing one non-relocated instruction step from placed patched code. This is data. -/
public structure StepAtSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- current machine state -/
  state : MachState
  /-- patched assembled code -/
  code : PatchedCode
  /-- instruction index in `code.instrs` -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr
  /-- expected decoded machine instruction -/
  expected : MachInstr

/-- Preconditions ensuring that `site` executes `site.expected` at `site.pc`. This is proof-only
evidence. -/
public structure StepAtReady (site : StepAtSite) : Prop where
  /-- the patched code satisfies the assembler layout -/
  valid : site.code.Valid
  /-- the patched bytes are placed in executable memory -/
  placed : CodePlaced site.env site.state.mem site.code.placement site.code.bytes
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `rip` points to the offset of `site.pc` -/
  rip :
    site.state.rip =
      BitVec.ofNat 64 (site.code.placement.codeBase + site.code.asm.offsets.getD site.pc 0)
  /-- `site.instr` sits at `site.pc` -/
  instrAt : site.code.instrs[site.pc]? = some site.instr
  /-- `site.instr` is not a label pseudo-instruction -/
  notLabel : ∀ label, site.instr ≠ .label label
  /-- `site.instr` requires no relocation -/
  noReloc : relocAt site.instr (site.code.asm.offsets.getD site.pc 0) = none
  /-- the expected machine instruction at `site.pc` is `site.expected` -/
  expectedAt :
    expectedAt site.code.asm.labels site.instr (site.code.asm.offsets.getD site.pc 0) =
      some site.expected

/-- At an instruction with no relocation and no label, the machine runs what it stands for. -/
public theorem step_at (site : StepAtSite) (ready : StepAtReady site) :
    step site.env site.state =
      exec site.env site.state
        (BitVec.ofNat 64
          (site.code.placement.codeBase + site.code.asm.offsets.getD (site.pc + 1) 0))
        site.expected := by
  have hpc : site.pc < site.code.instrs.length := (List.getElem?_eq_some_iff.mp ready.instrAt).1
  have hok := ready.valid.layout.instrOk site.pc site.instr ready.instrAt
  unfold AsmOut.instrOk at hok
  split at hok
  · exact absurd ‹_› (ready.notLabel _)
  simp only [ready.expectedAt] at hok
  split at hok
  · rename_i enc henc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    have hlen := hok.1.1
    have hnext := hok.1.2
    have hslice := hok.2
    obtain ⟨hbytesLen, hsame⟩ := patched_slice ready.valid ready.instrAt ready.noReloc
    have hend := ready.valid.layout.le_length (site.pc + 1) (by omega)
    have hfetch :=
      fetch_at
        { env := site.env
          state := site.state
          placement := site.code.placement
          offset := site.code.asm.offsets.getD site.pc 0
          bytes := site.code.bytes
          enc
          instr := site.expected }
        { placed := ready.placed
          rip := ready.rip
          encoded := henc
          lenLe := hlen
          fits :=
            show site.code.asm.offsets.getD site.pc 0 + enc.length ≤ site.code.bytes.length by omega
          slice := (hsame enc.length (by omega)).trans hslice }
    simp only [step, ready.running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
      Option.bind_eq_bind, Option.bind_some, ready.rip, BitVec.ofNat_add_ofNat, hnext,
      Nat.add_assoc]
  · cases hok

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_get (code : List Instr) (label target : Nat)
    (h : labelIndex code label = some target) : code[target]? = some (.label label) := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simpa [List.getElem?_eq_getElem hlt] using hp

/-- An assembled function, patched and placed at its address. This is proof-only evidence. -/
public structure AssembledAt (env : MachEnv) (placement : Placement) (instrs : List Instr)
    (asm : AsmOut) (bytes : List UInt8) (mem : Memory) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : assemble instrs = .ok asm
  /-- the relocations are patched for the placement -/
  patched : patchedBytes placement asm = some bytes
  /-- the patched bytes are in executable memory at the code address -/
  placed : CodePlaced env mem placement bytes
  /-- they end below `2^64` -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64

/-- Inputs for `assembledRuns`, naming the environment, patched code, current state, instruction
index, and resulting `CodeStep`. This is data. -/
public structure AssembledStep where
  /-- machine execution environment -/
  env : MachEnv
  /-- patched assembled code -/
  code : PatchedCode
  /-- machine state before the step -/
  state : MachState
  /-- current instruction index -/
  pc : Nat
  /-- next instruction index and state produced by `stepCode` -/
  next : CodeStep

/-- Preconditions for `assembledRuns`, ensuring that `s.code` is assembled and placed in memory,
the machine is running at `s.pc`, and `stepCode` advances to `s.next`. This is proof-only
evidence. -/
public structure AssembledStepReady (s : AssembledStep) : Prop where
  /-- the code is assembled, patched, and placed in `s.state.mem` -/
  atMem : AssembledAt s.env s.code.placement s.code.instrs s.code.asm s.code.bytes s.state.mem
  /-- the machine has not exited -/
  running : s.state.exitStatus = none
  /-- `rip` points to the offset of `s.pc` -/
  rip : s.state.rip = BitVec.ofNat 64 (s.code.placement.codeBase + s.code.asm.offsets.getD s.pc 0)
  /-- `stepCode` takes `s.pc` and `s.state` to `s.next` -/
  stepped : stepCode s.code.instrs s.pc s.state = some s.next

/-- A conditional jump instruction in placed assembled code takes one machine step matching
`stepCode`. -/
private theorem assembledRuns_jcc (s : AssembledStep) (ready : AssembledStepReady s) {cond : Cond}
    {label : Nat} (hget : s.code.instrs[s.pc]? = some (.jcc cond label)) :
    stepN s.env 1 s.state =
      some
        { s.next.state with
          rip :=
            BitVec.ofNat 64
              (s.code.placement.codeBase + s.code.asm.offsets.getD s.next.pc 0) } := by
  have layout :=
    s.code.asm.layout_of_holds s.code.instrs
      (assemble_holds s.code.instrs s.code.asm ready.atMem.assembled)
  have valid : s.code.Valid := { layout, patched := ready.atMem.patched }
  have hstep := ready.stepped
  simp only [stepCode, hget] at hstep
  cases hholds : cond.eval s.state.flags with
  | none => simp [hholds] at hstep
  | some holds =>
    simp only [hholds, Option.bind_some] at hstep
    have hok := layout.instrOk s.pc _ hget
    cases hf : s.code.asm.labels.find? (·.label == label) with
    | none => simp [AsmOut.instrOk, expectedAt, hf] at hok
    | some
      found =>
      have hstepAt :=
        step_at
          { env := s.env
            state := s.state
            code := s.code
            pc := s.pc
            instr := .jcc cond label
            expected := .jccRel cond ((found.offset : Int) - s.code.asm.offsets.getD s.pc 0) }
          { valid
            placed := ready.atMem.placed
            running := ready.running
            rip := ready.rip
            instrAt := hget
            notLabel := by simp
            noReloc := rfl
            expectedAt := by simp [expectedAt, hf] }
      show (step s.env s.state).bind (stepN s.env 0) = _
      rw [hstepAt]
      cases holds
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        rw [← hstep]
        simp only [exec, hholds]
        rfl
      · obtain ⟨target, htarget, hnext⟩ := Option.map_eq_some_iff.mp (by simpa using hstep)
        have hlabel :=
          layout.label_offset label target (labelIndex_get s.code.instrs label target htarget)
        rw [hf, Option.some.injEq] at hlabel
        subst hlabel
        rw [← hnext]
        simp only [exec, hholds, ready.rip, ofNat_add_ofInt_sub]
        rfl

/-- An unconditional jump instruction in placed assembled code takes one machine step matching
`stepCode`. -/
private theorem assembledRuns_jmp (s : AssembledStep) (ready : AssembledStepReady s) {label : Nat}
    (hget : s.code.instrs[s.pc]? = some (.jmp label)) :
    stepN s.env 1 s.state =
      some
        { s.next.state with
          rip :=
            BitVec.ofNat 64
              (s.code.placement.codeBase + s.code.asm.offsets.getD s.next.pc 0) } := by
  have layout :=
    s.code.asm.layout_of_holds s.code.instrs
      (assemble_holds s.code.instrs s.code.asm ready.atMem.assembled)
  have hstep := ready.stepped
  simp only [stepCode, hget] at hstep
  obtain ⟨target, htarget, hnext⟩ := Option.map_eq_some_iff.mp hstep
  have hstepAt :=
    step_at
      { env := s.env
        state := s.state
        code := s.code
        pc := s.pc
        instr := .jmp label
        expected :=
          .jmpRel ((s.code.asm.offsets.getD target 0 : Int) - s.code.asm.offsets.getD s.pc 0) }
      { valid := ⟨layout, ready.atMem.patched⟩
        placed := ready.atMem.placed
        running := ready.running
        rip := ready.rip
        instrAt := hget
        notLabel := by simp
        noReloc := rfl
        expectedAt := by
          simp [expectedAt,
            layout.label_offset label target (labelIndex_get s.code.instrs label target htarget)] }
  show (step s.env s.state).bind (stepN s.env 0) = _
  rw [hstepAt, ← hnext]
  simp only [exec, ready.rip, ofNat_add_ofInt_sub]
  rfl

/-- The assembler's bytes run as its instructions do. From the offset of the instruction of
index `s.pc`, the machine takes the step `stepCode` takes in at most one step. -/
public theorem assembledRuns (s : AssembledStep) (ready : AssembledStepReady s) :
    ∃ steps : Nat,
      steps ≤ 1 ∧
        stepN s.env steps s.state =
          some
            { s.next.state with
              rip :=
                BitVec.ofNat 64
                  (s.code.placement.codeBase + s.code.asm.offsets.getD s.next.pc 0) } := by
  have layout :=
    s.code.asm.layout_of_holds s.code.instrs
      (assemble_holds s.code.instrs s.code.asm ready.atMem.assembled)
  have hstep := ready.stepped
  cases hget : s.code.instrs[s.pc]? with
  | none => simp [stepCode, hget] at hstep
  | some instr =>
    simp only [stepCode, hget] at hstep
    cases instr
    case label label =>
      simp only [Option.some.injEq] at hstep
      have hok := layout.instrOk s.pc _ hget
      simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
      rw [← hstep]
      exact ⟨0, Nat.zero_le _, by simp only [stepN, hok.1, ← ready.rip]⟩
    case jmp label => exact ⟨1, Nat.le_refl _, assembledRuns_jmp s ready hget⟩
    case jcc cond label => exact ⟨1, Nat.le_refl _, assembledRuns_jcc s ready hget⟩
    all_goals
      try
        simp [execPlain] at hstep
        done
    all_goals
      refine ⟨1, Nat.le_refl _, ?_⟩
      show (step s.env s.state).bind (stepN s.env 0) = _
      obtain ⟨after, hafter, hnext⟩ := Option.map_eq_some_iff.mp hstep
      have hstepAt :=
        step_at
          { env := s.env
            state := s.state
            code := s.code
            pc := s.pc
            instr := _
            expected := .plain _ }
          { valid := ⟨layout, ready.atMem.patched⟩
            placed := ready.atMem.placed
            running := ready.running
            rip := ready.rip
            instrAt := hget
            notLabel := fun _ h => by cases h
            noReloc := rfl
            expectedAt := rfl }
      rw [hstepAt, ← hnext]
      simp only [exec]
      rw [execPlain_rip s.state s.state.rip _ _ (by simp), hafter]
      rfl

/-- A fold that succeeds applies its step successfully to every element, at some point. -/
public theorem foldlM_some_mem {α β : Type} (f : β → α → Option β) :
    ∀ (xs : List α) (init result : β),
      xs.foldlM f init = some result → ∀ x ∈ xs, ∃ b out, f b x = some out
  | [], _, _, _, _, hx => by cases hx
  | y :: rest, init, result, h, x, hx => by
    cases hy : f init y <;> simp [hy] at h
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨init, _, hy⟩
    · exact foldlM_some_mem f rest _ result h x hrest

/-- The relocation of a `call` of an assembled function patches the field after its opcode. -/
public theorem AsmOut.Layout.call_reloc {asm : AsmOut} {instrs : List Instr}
    (layout : asm.Layout instrs) {index : Nat} {sym : String}
    (hget : instrs[index]? = some (.call sym)) :
    { offset := asm.offsets.getD index 0 + 1, symbol := sym, kind := .pc32, addend := -4 } ∈
      asm.relocs := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
  exact ⟨(.call sym, index), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt]⟩

end Millipede.X64
