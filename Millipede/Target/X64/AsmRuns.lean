module

public import Millipede.Target.X64.SelectCorrect
public import Millipede.Target.X64.AsmLayout
public import Millipede.Backend.FixedAsmRuns

/-!
# Assembled bytes run as their instructions

`assembledRuns` proves that the machine running the patched bytes of an assembled function takes,
from the offset of each instruction, the step `stepCode` takes on the instruction list. It rests
on the layout the assembler checked and on the round trip of the encoder, and `step_at` fetches
and executes an instruction without a relocation.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

/-- One patch of `patchedBytes`. -/
def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let field : Int := target + reloc.addend - (placement.codeBase + reloc.offset)
  if fitsSigned 32 field then
    some (bytes.take reloc.offset ++ Memory.natBytes (field % 2 ^ 32).toNat 4 ++
      bytes.drop (reloc.offset + 4))
  else none

theorem patchedBytes_eq (placement : Placement) (asm : AsmOut) :
    patchedBytes placement asm = asm.relocs.foldlM (patchStep placement) asm.bytes := rfl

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
  foldlM_patch _ (patchStep_keeps placement) asm.relocs asm.bytes bytes patched layout.reloc_fit p hp

/-- Patching the relocations of an assembled function keeps its length and the bytes of every
instruction that asks for no relocation, such as the one at index `pc`. -/
theorem patched_slice {instrs : List Instr} {asm : AsmOut} {placement : Placement}
    {bytes : List UInt8} (layout : asm.Layout instrs) (patched : patchedBytes placement asm = some bytes)
    {pc : Nat} {instr : Instr} (hget : instrs[pc]? = some instr)
    (noReloc : relocAt instr (asm.offsets.getD pc 0) = none) :
    bytes.length = asm.bytes.length ∧
      ∀ count, asm.offsets.getD pc 0 + count ≤ asm.offsets.getD (pc + 1) 0 →
        (bytes.drop (asm.offsets.getD pc 0)).take count =
          (asm.bytes.drop (asm.offsets.getD pc 0)).take count := by
  have hpc : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  -- every relocation field lies in the bytes of another instruction
  have hapart : ∀ p, asm.offsets.getD pc 0 ≤ p → p < asm.offsets.getD (pc + 1) 0 →
      ∀ reloc ∈ asm.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p := by
    intro p hlow hhigh reloc hmem
    obtain ⟨index, other, hother, hhas, hstart, hend⟩ := layout.reloc_field reloc hmem
    have hindex : index < instrs.length := (List.getElem?_eq_some_iff.mp hother).1
    have hne : index ≠ pc := by rintro rfl; simp_all
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := layout.mono (index + 1) pc (by omega) (by omega); omega
    · have := layout.mono (pc + 1) index (by omega) (by omega); omega
  refine ⟨(patched_keeps layout patched asm.bytes.length fun r hr => .inr (layout.reloc_fit r hr)).1,
    fun count hcount => List.ext_getElem? fun i => ?_⟩
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact (patched_keeps layout patched _ (hapart _ (by omega) (by omega))).2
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
    (hreloc : relocAt instr (asm.offsets.getD pc 0) = none)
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
    -- the bytes of the instruction are the assembled ones
    obtain ⟨hbytesLen, hsame⟩ := patched_slice layout hpatch hget hreloc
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
  noReloc : ∀ offset, relocAt instr offset = none
  /-- it is not a label -/
  notLabel : ∀ label, instr ≠ .label label
  /-- it is not `ret` -/
  notRet : instr ≠ .ret
  /-- the machine executes it as `execPlain` does -/
  execs : ∀ env state next, exec env state next (.plain instr) = execPlain state next instr

/-- A plain instruction has the facts of `Instr.PlainFacts`. -/
theorem Instr.isPlainStep_facts (instr : Instr) (hplain : instr.isPlainStep = true) :
    instr.PlainFacts := by
  constructor <;> cases instr <;> simp_all [Instr.isPlainStep, expectedAt, relocAt, exec]

/-- `stepCode` on a plain instruction executes it and goes on to the next index. -/
theorem stepCode_plain (code : List Instr) (pc : Nat) (state : MachState) (instr : Instr)
    (hget : code[pc]? = some instr) (hplain : instr.isPlainStep = true) :
    stepCode code pc state =
      (execPlain state state.rip instr).map fun next => { pc := pc + 1, state := next } := by
  cases instr <;> simp_all [Instr.isPlainStep, stepCode]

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
  obtain ⟨hasm, hpatch, hplaced, hwrap⟩ := code
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm hasm)
  cases hget : instrs[pc]? with
  | none => simp [stepCode, hget] at hstep
  | some instr =>
  have stepAt := fun {expected} (notLabel : ∀ label, instr ≠ .label label) noReloc
    (hexp : expectedAt asm.labels instr (asm.offsets.getD pc 0) = some expected) =>
    step_at layout hpatch hplaced hwrap hrun hrip hget notLabel noReloc hexp
  -- every instruction but a label takes one step
  by_cases hlabel : ∃ label, instr = .label label
  · -- no step: a label takes no bytes
    obtain ⟨label, rfl⟩ := hlabel
    simp only [stepCode, hget, Option.some.injEq] at hstep
    subst hstep
    have hok := layout.instrOk pc _ hget
    simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨0, Nat.zero_le _, by simp only [stepN, hok.1, ← hrip]⟩
  refine ⟨1, Nat.le_refl _, ?_⟩
  show (step env state).bind (stepN env 0) = _
  by_cases hplain : instr.isPlainStep = true
  · -- a plain instruction, which falls through
    have plain : instr.PlainFacts := instr.isPlainStep_facts hplain
    rw [stepCode_plain instrs pc state instr hget hplain] at hstep
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    rw [stepAt plain.notLabel (plain.noReloc _) (plain.expected _ _), plain.execs,
      execPlain_rip state state.rip _ instr plain.notRet, hafter]
    rfl
  · cases instr <;> simp [Instr.isPlainStep] at hplain
    case label label => exact absurd ⟨label, rfl⟩ hlabel
    case jmp label =>
      simp only [stepCode, hget, Option.map_eq_some_iff] at hstep
      obtain ⟨target, htarget, rfl⟩ := hstep
      rw [stepAt (expected := .jmpRel ((asm.offsets.getD target 0 : Int) - asm.offsets.getD pc 0))
        (by simp) rfl (by simp [expectedAt, layout.label_offset label target
        (labelIndex_get instrs label target htarget)])]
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
      rw [stepAt (expected := .jccRel cond ((found.offset : Int) - asm.offsets.getD pc 0))
        (by simp) rfl (by simp [expectedAt, hfound])]
      cases holds
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        subst hstep; simp only [exec, hholds]; rfl
      · simp only [↓reduceIte, Option.map_eq_some_iff] at hstep
        obtain ⟨target, htarget, rfl⟩ := hstep
        have hlabel := layout.label_offset label target (labelIndex_get instrs label target htarget)
        rw [hfound, Option.some.injEq] at hlabel
        subst hlabel
        simp only [exec, hholds, hrip, ofNat_add_ofInt_sub]
        rfl
    all_goals simp [stepCode, hget, execPlain] at hstep

/-- A fold that succeeds applies its step successfully to every element, at some point. -/
theorem foldlM_some_mem {α β : Type} (f : β → α → Option β) :
    ∀ (xs : List α) (init result : β), xs.foldlM f init = some result → ∀ x ∈ xs,
      ∃ b out, f b x = some out
  | [], _, _, _, _, hx => by cases hx
  | y :: rest, init, result, h, x, hx => by
    cases hy : f init y <;> simp [hy] at h
    rcases List.mem_cons.mp hx with rfl | e
    · exact ⟨init, _, hy⟩
    · exact foldlM_some_mem f rest _ result h x e

/-- The relocation of a `call` of an assembled function patches the field after its opcode. -/
theorem AsmOut.Layout.call_reloc {asm : AsmOut} {instrs : List Instr} (layout : asm.Layout instrs)
    {index : Nat} {sym : String} (hget : instrs[index]? = some (.call sym)) :
    { offset := asm.offsets.getD index 0 + 1, symbol := sym, kind := .pc32, addend := -4 } ∈
      asm.relocs := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
  exact ⟨(.call sym, index), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt]⟩

end Millipede.X64
