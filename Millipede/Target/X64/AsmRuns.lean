module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.AsmLayout

/-!
# Assembled bytes run as their instructions

`assembledRuns` proves that the machine running the patched bytes of an assembled function takes, from the offset of each instruction, the step `stepCode` takes on the
instruction list. It rests on `assemble_holds`, which gives the layout the assembler checked, and
on `decode_encode`, the round trip of the encoder, through the lemmas of
`Millipede.Target.X64.AsmLayout`.

`patched_slice` shows that the patched bytes of an instruction without a relocation are the
assembled ones, and `step_at` fetches such an instruction and executes it. The theorem then takes
each kind of instruction in turn.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

/-- An assembled function with its relocations patched: the instructions, what the assembler
gave for them, the placement and the patched bytes. This is data, used in proofs. -/
structure PatchedAsm where
  /-- the function's instructions -/
  instrs : List Instr
  /-- the assembler's output for them -/
  asm : AsmOut
  /-- where the code and the symbols are placed -/
  placement : Placement
  /-- the assembled bytes with the relocations patched for the placement -/
  bytes : List UInt8

/-- The patched bytes are those of a checked layout: the assembler's layout holds for the
instructions and `bytes` is what patching gives. This is proof-only evidence. -/
structure PatchedAsm.Ok (code : PatchedAsm) : Prop where
  /-- the layout the assembler checked -/
  layout : code.asm.Layout code.instrs
  /-- the bytes are the patched ones -/
  patched : patchedBytes code.placement code.asm = some code.bytes

/-- Patching the relocations of an assembled function keeps its length and the bytes of every
instruction that asks for no relocation, such as the one at index `pc`. -/
theorem patched_slice (code : PatchedAsm) (ok : code.Ok) (pc : Nat)
    (noReloc : ∃ instr, code.instrs[pc]? = some instr ∧ instr.hasReloc = false) :
    code.bytes.length = code.asm.bytes.length ∧
      ∀ count, code.asm.offsets.getD pc 0 + count ≤ code.asm.offsets.getD (pc + 1) 0 →
        (code.bytes.drop (code.asm.offsets.getD pc 0)).take count =
          (code.asm.bytes.drop (code.asm.offsets.getD pc 0)).take count := by
  -- the pieces as plain names
  obtain ⟨instrs, asm, placement, bytes⟩ := code
  obtain ⟨layout, hpatch⟩ := ok
  obtain ⟨instr, hget, hreloc⟩ := noReloc
  dsimp only at layout hpatch hget ⊢
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  -- every relocation field lies in the bytes of another instruction
  have hfield := layout.reloc_field
  have hfit : ∀ reloc ∈ asm.relocs, reloc.offset + 4 ≤ asm.bytes.length := by
    intro reloc hmem
    obtain ⟨index, other, hother, -, -, hend⟩ := hfield reloc hmem
    have := layout.le_length (index + 1)
      (by have := (List.getElem?_eq_some_iff.mp hother).1; omega)
    omega
  have hapart : ∀ p, asm.offsets.getD pc 0 ≤ p → p < asm.offsets.getD (pc + 1) 0 →
      ∀ reloc ∈ asm.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p := by
    intro p hlow hhigh reloc hmem
    obtain ⟨index, other, hother, hhas, hstart, hend⟩ := hfield reloc hmem
    have hindex : index < instrs.length := (List.getElem?_eq_some_iff.mp hother).1
    have hne : index ≠ pc := by
      rintro rfl
      rw [hget] at hother
      cases hother
      rw [hreloc] at hhas
      cases hhas
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := layout.mono (index + 1) pc (by omega) (by omega)
      omega
    · have := layout.mono (pc + 1) index (by omega) (by omega)
      omega
  -- each patch writes four bytes inside the bytes and keeps the rest
  unfold patchedBytes at hpatch
  have hkeep := fun p hp => foldlM_patch _ (by
    intro current reloc out hout hfitOne
    revert hout
    cases htarget : placement.symbolAddr reloc.symbol <;> simp only [Option.bind_eq_bind,
      Option.bind_none, Option.bind_some, reduceCtorEq, false_implies]
    intro hout
    split at hout
    · cases hout
      exact patch_preserves current _ reloc.offset (by simp [Memory.natBytes]) hfitOne
    · cases hout)
    asm.relocs asm.bytes bytes hpatch hfit p hp
  refine ⟨(hkeep asm.bytes.length fun reloc hmem => .inr (hfit reloc hmem)).1, ?_⟩
  intro count hcount
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact (hkeep _ (hapart _ (by omega) (by omega))).2
  · rfl

/-- From the offset of an instruction that is not a label and asks for no relocation, the
machine fetches the machine instruction it stands for and executes it, falling through to the
offset of the next instruction. -/
theorem step_at {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {bytes : List UInt8} {state : MachState} {pc : Nat} {instr : Instr} {expected : MachInstr}
    (layout : asm.Layout instrs) (hpatch : patchedBytes placement asm = some bytes)
    (hplaced : CodePlaced env state.mem placement bytes)
    (hwrap : placement.codeBase + bytes.length < 2 ^ 64) (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0))
    (hget : instrs[pc]? = some instr) (hnotLabel : ∀ label, instr ≠ .label label)
    (hreloc : instr.hasReloc = false)
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) :
    step env state = exec env state
      (BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (pc + 1) 0)) expected := by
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
    -- the bytes of the instruction are the assembled ones; `dsimp` reads the bundle's fields
    have sliced := patched_slice ⟨instrs, asm, placement, bytes⟩ ⟨layout, hpatch⟩ pc
      ⟨instr, hget, hreloc⟩
    dsimp only at sliced
    obtain ⟨hbytesLen, hsame⟩ := sliced
    have hend := layout.le_length (pc + 1) (by omega)
    have hfetch := fetch_at env state placement.codeBase (asm.offsets.getD pc 0) bytes enc expected
      ⟨hplaced.bytesAt, hplaced.fetchable, hwrap⟩ hrip henc hlen (by omega)
      ((hsame enc.length (by omega)).trans hslice)
    simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
      Option.bind_eq_bind, Option.bind_some, hrip, BitVec.ofNat_add_ofNat, hnext, Nat.add_assoc]
  · cases hok

/-- Whether an instruction is plain for `stepCode`: neither a label, a jump, a call, `leaSym`,
`ret` nor `syscall`. -/
def Instr.isPlainStep : Instr → Bool
  | .label _ | .jmp _ | .jcc _ _ | .call _ | .leaSym _ _ _ | .ret | .syscall => false
  | _ => true

/-- What a plain instruction is for the assembler and the machine: it stands for itself, asks for
no relocation, is neither a label nor `ret`, and the machine executes it as `execPlain` does. This
is proof-only evidence. -/
structure Instr.PlainFacts (instr : Instr) : Prop where
  /-- at every offset, whatever the labels, the assembler expects the instruction itself -/
  expected : ∀ labels offset, expectedAt labels instr offset = some (.plain instr)
  /-- it asks for no relocation -/
  noReloc : instr.hasReloc = false
  /-- it is not a label -/
  notLabel : ∀ label, instr ≠ .label label
  /-- it is not `ret` -/
  notRet : instr ≠ .ret
  /-- the machine executes it as `execPlain` does -/
  execs : ∀ env state next, exec env state next (.plain instr) = execPlain state next instr

/-- A plain instruction has the facts of `Instr.PlainFacts`. -/
theorem Instr.isPlainStep_facts (instr : Instr) (hplain : instr.isPlainStep = true) :
    instr.PlainFacts := by
  constructor <;> cases instr <;> simp_all [Instr.isPlainStep, expectedAt, Instr.hasReloc, exec]

/-- `stepCode` on a plain instruction executes it and goes on to the next index. -/
theorem stepCode_plain (code : List Instr) (pc : Nat) (state : MachState) (instr : Instr)
    (hget : code[pc]? = some instr) (hplain : instr.isPlainStep = true) :
    stepCode code pc state =
      (execPlain state state.rip instr).map fun next => { pc := pc + 1, state := next } := by
  cases instr <;> simp_all [Instr.isPlainStep, stepCode]

/-- An address plus the difference of two offsets from it is the other offset. -/
theorem ofNat_add_ofInt_sub (base offset target : Nat) :
    BitVec.ofNat 64 (base + offset) + BitVec.ofInt 64 ((target : Int) - offset) =
      BitVec.ofNat 64 (base + target) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- The index `labelIndex` finds holds the label. -/
theorem labelIndex_get (code : List Instr) (label target : Nat)
    (h : labelIndex code label = some target) : code[target]? = some (.label label) := by
  unfold labelIndex at h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [beq_iff_eq] at hp
  rw [List.getElem?_eq_getElem hlt, hp]

/-- An assembled function placed in memory: its instructions assembled to `asm`, patched to
`bytes` for the placement, and those bytes placed at the code address in `mem`, below the end of
the address space. This is proof-only evidence. -/
structure AssembledAt (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (mem : Memory) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : assemble instrs = .ok asm
  /-- the relocations are patched for the placement -/
  patched : patchedBytes placement asm = some bytes
  /-- the patched bytes are in executable memory at the code address -/
  placed : CodePlaced env mem placement bytes
  /-- they end below `2^64` -/
  noWrap : placement.codeBase + bytes.length < 2 ^ 64

/-- **The assembler's bytes run as its instructions do.** When an assembled function is placed in
memory and the machine is running at the offset of its instruction of index `pc`, the machine
takes the step `stepCode` takes: none for a label, and otherwise one fetch, decode and execution,
which lands at the offset of the instruction `stepCode` goes on to.

The proof reads the layout off the assembler's check. A plain instruction is fetched by
`step_at` and executes as `execPlain` does whatever it falls through to; a jump reads its label's
offset from the list of labels, which the check ties to the offset of the instruction `label`. -/
theorem assembledRuns (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (bytes : List UInt8) (state : MachState) (pc : Nat) (next : CodeStep)
    (code : AssembledAt env placement instrs asm bytes state.mem) (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD pc 0))
    (hstep : stepCode instrs pc state = some next) :
    ∃ steps : Nat, steps ≤ 1 ∧ stepN env steps state =
      some { next.state with
        rip := BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD next.pc 0) } := by
  have hpatch := code.patched
  have hplaced := code.placed
  have hwrap := code.noWrap
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)
  cases hget : instrs[pc]? with
  | none => simp [stepCode, hget] at hstep
  | some instr =>
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  by_cases hplain : instr.isPlainStep = true
  · -- a plain instruction: one step, which falls through
    have plain : instr.PlainFacts := instr.isPlainStep_facts hplain
    rw [stepCode_plain instrs pc state instr hget hplain] at hstep
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    refine ⟨1, Nat.le_refl _, ?_⟩
    show (step env state).bind (stepN env 0) = _
    rw [step_at layout hpatch hplaced hwrap hrun hrip hget plain.notLabel plain.noReloc
      (plain.expected _ _), plain.execs, execPlain_rip state state.rip _ instr plain.notRet, hafter]
    rfl
  · cases instr <;> simp [Instr.isPlainStep] at hplain
    case label label =>
      -- no step: a label takes no bytes
      simp only [stepCode, hget, Option.some.injEq] at hstep
      subst hstep
      have hok := layout.instrOk pc _ hget
      simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [stepN, hok.1, ← hrip]
    case jmp label =>
      simp only [stepCode, hget, Option.map_eq_some_iff] at hstep
      obtain ⟨target, htarget, rfl⟩ := hstep
      have hexp : expectedAt asm.labels (.jmp label) (asm.offsets.getD pc 0) =
          some (.jmpRel ((asm.offsets.getD target 0 : Int) - asm.offsets.getD pc 0)) := by
        simp [expectedAt, layout.label_offset label target (labelIndex_get instrs label target htarget)]
      refine ⟨1, Nat.le_refl _, ?_⟩
      show (step env state).bind (stepN env 0) = _
      rw [step_at layout hpatch hplaced hwrap hrun hrip hget (by simp) rfl hexp]
      simp only [exec, hrip, ofNat_add_ofInt_sub]
      rfl
    case jcc cond label =>
      simp only [stepCode, hget] at hstep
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
      have hexp : expectedAt asm.labels (.jcc cond label) (asm.offsets.getD pc 0) =
          some (.jccRel cond ((found.offset : Int) - asm.offsets.getD pc 0)) := by
        simp [expectedAt, hfound]
      refine ⟨1, Nat.le_refl _, ?_⟩
      show (step env state).bind (stepN env 0) = _
      rw [step_at layout hpatch hplaced hwrap hrun hrip hget (by simp) rfl hexp]
      cases holds
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep
        simp only [exec, hholds]
        rfl
      · simp only [↓reduceIte, Option.map_eq_some_iff] at hstep
        obtain ⟨target, htarget, rfl⟩ := hstep
        have hlabel := layout.label_offset label target (labelIndex_get instrs label target htarget)
        rw [hfound, Option.some.injEq] at hlabel
        subst hlabel
        simp only [exec, hholds, hrip, ofNat_add_ofInt_sub]
        rfl
    all_goals simp [stepCode, hget, execPlain] at hstep

end Millipede.X64
