module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.AsmLayout
public import Millipede.Backend.FixedAsmRuns

/-!
# Assembled bytes run as their instructions

`assembledRuns` proves that placed assembled bytes take, from the offset of each instruction, the
step `stepCode` takes; `step_at` fetches an instruction without a relocation.
-/

namespace Millipede.X64

open Millipede.Backend

/-- A patch keeps the length and every byte outside its field. -/
public theorem patchStep_keeps (placement : Placement) :
    ∀ bytes reloc out,
      patchStep placement bytes reloc = some out →
        reloc.offset + 4 ≤ bytes.length →
        out.length = bytes.length ∧
          ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]? := by
  intro bytes reloc out h hfit
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h; split at h <;> cases h
  exact patch_preserves bytes _ reloc.offset (by simp [Memory.natBytes]) hfit

/-- Patching keeps the length of the bytes and every byte outside all the relocations' fields. -/
public theorem patched_keeps {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} (layout : asm.Layout instrs)
    (patched : patchedBytes placement asm = some bytes) (p : Nat)
    (hp : ∀ reloc ∈ asm.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p) :
    bytes.length = asm.bytes.length ∧ bytes[p]? = asm.bytes[p]? :=
  foldlM_patch _ (patchStep_keeps placement) asm.relocs asm.bytes bytes patched layout.reloc_fit p
    hp

/-- Patching keeps the length and the bytes of an instruction that asks for no relocation. -/
private theorem patched_slice {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} (layout : asm.Layout instrs)
    (patched : patchedBytes placement asm = some bytes) {pc : Nat} {instr : Instr}
    (hget : instrs[pc]? = some instr) (noReloc : relocAt instr (asm.offsets.getD pc 0) = none) :
    bytes.length = asm.bytes.length ∧
      ∀ count,
        asm.offsets.getD pc 0 + count ≤ asm.offsets.getD (pc + 1) 0 →
          (bytes.drop (asm.offsets.getD pc 0)).take count =
            (asm.bytes.drop (asm.offsets.getD pc 0)).take count := by
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hapart :
    ∀ p,
      asm.offsets.getD pc 0 ≤ p →
        p < asm.offsets.getD (pc + 1) 0 →
        ∀ reloc ∈ asm.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p := by
    intro p hlow hhigh reloc hmem
    obtain ⟨index, other, hother, hhas, hstart, hend⟩ := layout.reloc_field reloc hmem
    rcases Nat.lt_trichotomy index pc with hlt | rfl | hgt
    · have := layout.mono (index + 1) pc (by omega) (by omega); omega
    · simp_all
    · have :=
        layout.mono (pc + 1) index (by omega)
          (by
            have := (List.getElem?_eq_some_iff.mp hother).1; omega)
      omega
  refine
    ⟨(patched_keeps layout patched asm.bytes.length fun r hr => .inr (layout.reloc_fit r hr)).1,
      fun count hcount => List.ext_getElem? fun i => ?_⟩
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact (patched_keeps layout patched _ (hapart _ (by omega) (by omega))).2
  · rfl

/-- At an instruction with no relocation and no label, the machine runs what it stands for. -/
public theorem step_at {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {bytes : List UInt8} {state : MachState} {pc : Nat} {instr : Instr} {expected : MachInstr}
    (layout : asm.Layout instrs) (hpatch : patchedBytes placement asm = some bytes)
    (hplaced : CodePlaced env state.mem placement bytes) (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0))
    (hget : instrs[pc]? = some instr) (hnotLabel : ∀ label, instr ≠ .label label)
    (hreloc : relocAt instr (asm.offsets.getD pc 0) = none)
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) :
    step env state =
      exec env state (BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (pc + 1) 0))
        expected := by
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hok := layout.instrOk pc instr hget
  unfold AsmOut.instrOk at hok; split at hok; · exact absurd rfl (hnotLabel _)
  simp only [hexp] at hok; split at hok
  · rename_i enc henc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hlen, hnext⟩, hslice⟩ := hok
    obtain ⟨_, hsame⟩ := patched_slice layout hpatch hget hreloc
    have hend := layout.le_length (pc + 1) (by omega)
    have hfetch :=
      fetch_at env state placement (asm.offsets.getD pc 0) bytes enc expected hplaced hrip henc hlen
        (by omega) ((hsame enc.length (by omega)).trans hslice)
    simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
      Option.bind_eq_bind, Option.bind_some, hrip, BitVec.ofNat_add_ofNat, hnext, Nat.add_assoc]
  · cases hok

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_get (code : List Instr) (label target : Nat)
    (h : labelIndex code label = some target) : code[target]? = some (.label label) := by
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simpa [List.getElem?_eq_getElem hlt] using hp

/-- An assembled function, patched and placed at its address. This is proof-only evidence. -/
public structure AssembledAt (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (mem : Memory) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : assemble instrs = .ok asm
  /-- the relocations are patched for the placement -/
  patched : patchedBytes placement asm = some bytes
  /-- the patched bytes are in executable memory at the code address -/
  placed : CodePlaced env mem placement bytes
  /-- they end below `2^64` -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64

/-- **The assembler's bytes run as its instructions do.** From the offset of the instruction of
index `pc`, the machine takes the step `stepCode` takes, in at most one step. -/
public theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (state : MachState) (pc : Nat) (next : CodeStep)
    (code : AssembledAt env placement instrs asm bytes state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0))
    (hstep : stepCode instrs pc state = some next) :
    ∃ steps : Nat,
      steps ≤ 1 ∧
        stepN env steps state =
          some
            { next.state with
              rip := BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD next.pc 0) } := by
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)
  cases hget : instrs[pc]? with
  | none => simp [stepCode, hget] at hstep
  | some
    instr =>
    have stepAt :=
      fun {expected} (notLabel : ∀ l, instr ≠ .label l) noReloc
        (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) =>
      step_at layout code.patched code.placed hrun hrip hget notLabel noReloc hexp
    simp only [stepCode, hget] at hstep; cases instr
    case label label =>
      cases hstep
      have hok := layout.instrOk pc _ hget
      simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨0, Nat.zero_le _, by simp only [stepN, hok.1, ← hrip]⟩
    all_goals refine ⟨1, Nat.le_refl _, ?_⟩; show (step env state).bind (stepN env 0) = _
    case jmp label =>
      obtain ⟨target, htarget, rfl⟩ := Option.map_eq_some_iff.mp hstep
      rw [stepAt (expected := .jmpRel ((asm.offsets.getD target 0 : Int) - asm.offsets.getD pc 0))
          (by simp) rfl
          (by
            simp [expectedAt,
              layout.label_offset label target (labelIndex_get instrs label target htarget)])]
      simp only [exec, hrip, ofNat_add_ofInt_sub]; rfl
    case jcc cond label =>
      cases hholds : cond.eval state.flags with
      | none => simp [hholds] at hstep
      | some holds =>
        simp only [hholds, Option.bind_some] at hstep
        have hok := layout.instrOk pc _ hget
        cases hf : asm.labels.find? (·.label == label) with
        | none => simp [AsmOut.instrOk, expectedAt, hf] at hok
        | some
          found =>
          rw [stepAt (expected := .jccRel cond ((found.offset : Int) - asm.offsets.getD pc 0))
              (by simp) rfl (by simp [expectedAt, hf])]
          cases holds
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
            subst hstep; simp only [exec, hholds]; rfl
          · obtain ⟨target, htarget, rfl⟩ := Option.map_eq_some_iff.mp (by simpa using hstep)
            have hlabel :=
              layout.label_offset label target (labelIndex_get instrs label target htarget)
            rw [hf, Option.some.injEq] at hlabel; subst hlabel
            simp only [exec, hholds, hrip, ofNat_add_ofInt_sub]; rfl
    all_goals try (simp [execPlain] at hstep; done)
    all_goals
      obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
      rw [stepAt (expected := .plain _) (fun _ h => by cases h) rfl rfl]
      simp only [exec]; rw [execPlain_rip state state.rip _ _ (by simp), hafter]; rfl

/-- A fold that succeeds applies its step successfully to every element, at some point. -/
public theorem foldlM_some_mem {α β : Type} (f : β → α → Option β) :
    ∀ (xs : List α) (init result : β),
      xs.foldlM f init = some result → ∀ x ∈ xs, ∃ b out, f b x = some out
  | [], _, _, _, _, hx => by cases hx
  | y :: rest, init, result, h, x, hx => by
    cases hy : f init y <;> simp [hy] at h
    exact (List.mem_cons.mp hx).elim (· ▸ ⟨init, _, hy⟩) (foldlM_some_mem f rest _ result h x)

/-- The relocation of a `call` of an assembled function patches the field after its opcode. -/
public theorem AsmOut.Layout.call_reloc {asm : AsmOut} {instrs : List Instr} (layout : asm.Layout instrs)
    {index : Nat} {sym : String} (hget : instrs[index]? = some (.call sym)) :
    { offset := asm.offsets.getD index 0 + 1, symbol := sym, kind := .pc32, addend := -4 } ∈
      asm.relocs := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
  exact ⟨(.call sym, index), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt]⟩

end Millipede.X64
