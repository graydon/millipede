module

public import Millipede.Backend.SelMem
public import Millipede.Backend.SelFixed
public import Millipede.Backend.Machine
public import Millipede.Backend.Encoding
public import Millipede.Backend.LinuxSyscall
public import Millipede.Backend.FixedCCall
public import Millipede.Object.LinkProofs

/-!
# Placed fixed-width code fetches as it was assembled

On a target whose machine instructions are four bytes, `FixedAsm.Placed.fetch_plain` says that the
machine fetches, at the address of an instruction of a placed function plus four bytes for each
machine instruction before, the encoding of the machine instruction the assembler chose there, and
`FixedAsm.Placed.fetch_reloc` that at an instruction with a relocation it fetches the field the
linker writes. A target gives the facts of `FixedAsm.Sound` about its assembler.

`FixedIsa` packages those fetching facts with instruction decoding and stepping to derive
`placedFixed`, `step_sub`, `step_single`, `step_reloc`, `step_label_addr`, `label_offset`,
`offset_zero`, and `call_symbol` once for every fixed-width target. `FixedCCall` and `FixedSteps`
factor the shared return, direct-call, C-ABI call, and Linux syscall trap machine steps across
fixed-width targets. `RiscSel` factors the shared load-store RISC selection-pattern algebra
(`toReg_lhs`, `toReg_two`, `finish_runs`, `store_done`, `locOk_dst`), alongside the standalone
`genericSyscallSetup_ok`, `genericSyscallSetup_noLabels`, and `rol32_bitvec_64` helpers.

`label_offset` finds a label's offset, and `offset_zero`, `offset_succ`, `codeAddr_succ_w`, and
`offset_mod` lay out the offsets. `MemKept.of_storeWord` and `MemKept.of_perform` say that a store
and a system call keep the code, and `SyscallAbi.perform_ready` that a trap makes the call the
registers name.
-/

namespace Millipede.Backend

namespace FixedAsm

variable {I M : Type}

/-- What a target's fixed-width assembler keeps: machine instructions of four bytes, an
instruction's size the bytes of what it stands for, and a relocation only on an instruction of
four bytes, at its offset, with a field of four bytes. This is proof-only evidence. -/
public structure Sound (asm : FixedAsm I M) : Prop where
  /-- a machine instruction encodes to four bytes -/
  encode_length : ∀ machInstr word, asm.encode machInstr = some word → word.length = 4
  /-- an instruction's size is four bytes for each machine instruction it stands for -/
  machInstrs_size :
    ∀ labels instr offset machInstrs,
      asm.machInstrsAt labels instr offset = .ok machInstrs → 4 * machInstrs.length = asm.size instr
  /-- every size is a multiple of four -/
  size_mod : ∀ instr, asm.size instr % 4 = 0
  /-- a relocation is at its instruction's offset, of four bytes, on an instruction of four -/
  reloc :
    ∀ instr offset reloc,
      asm.relocAt instr offset = some reloc →
        reloc.offset = offset ∧
          Linker.fieldWidth reloc.kind = 4 ∧ asm.size instr = 4 ∧ reloc.kind.isAbsolute = false

/-- The bytes `bytes` begin with what an instruction at an offset assembles to: the encodings of
the machine instructions it stands for, four bytes apart. This is proof-only evidence. -/
public def Emits (asm : FixedAsm I M) (labels : List LabelOffset) (instr : I) (offset : Nat)
    (bytes : List UInt8) : Prop :=
  ∃ machInstrs,
    asm.machInstrsAt labels instr offset = .ok machInstrs ∧
      ∀ j (h : j < machInstrs.length),
        ∃ word, asm.encode machInstrs[j] = some word ∧ word <+: bytes.drop (4 * j)

/-- Result of encoding one instruction's machine instructions in `encodeLoop`. This is proof-only
evidence. -/
private structure EncodeLoopOut (asm : FixedAsm I M) (machInstrs : List M) (bytes : Array UInt8)
    (step : ForInStep (Array UInt8)) (chunk : List UInt8) : Prop where
  /-- the chunk has four bytes per machine instruction -/
  length : chunk.length = 4 * machInstrs.length
  /-- each machine instruction's encoding sits at four times its index in `chunk` -/
  words :
    ∀ j (h : j < machInstrs.length),
      ∃ word, asm.encode machInstrs[j] = some word ∧ word <+: chunk.drop (4 * j)
  /-- the loop yields `bytes` with `chunk` appended -/
  stepEq : step = .yield (bytes ++ chunk.toArray)

/-- The inner loop of `assemble`, over the machine instructions of one instruction, appends their
encodings, four bytes each. The loop's body is any function that appends one encoding or fails. -/
private theorem encodeLoop {asm : FixedAsm I M} (sound : asm.Sound)
    {body : ForInStep (Array UInt8) → M → Except String (ForInStep (Array UInt8))}
    (hbody :
      ∀ bytes machInstr step,
        body (.yield bytes) machInstr = .ok step →
          ∃ word, asm.encode machInstr = some word ∧ step = .yield (bytes ++ word.toArray)) :
    ∀ (machInstrs : List M) (bytes : Array UInt8) step,
      machInstrs.foldlM body (.yield bytes) = .ok step →
        ∃ chunk : List UInt8, EncodeLoopOut asm machInstrs bytes step chunk
  | [], bytes, step, h => by
    cases h
    exact ⟨[], { length := rfl, words := by simp, stepEq := by simp }⟩
  | machInstr :: rest, bytes, step, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    obtain ⟨word, hword, rfl⟩ := hbody _ _ _ ‹_›
    obtain ⟨chunk, hLoop⟩ := encodeLoop sound hbody rest _ _ h
    have hfour := sound.encode_length _ _ hword
    have hLen : (word ++ chunk).length = 4 * (machInstr :: rest).length := by
      simp [hLoop.length, hfour]
      omega
    refine ⟨word ++ chunk, { length := hLen, words := fun j hj => ?_, stepEq := ?_ }⟩
    · cases j with
      | zero => exact ⟨word, hword, by simp⟩
      | succ j =>
        simpa [show 4 * (j + 1) = word.length + 4 * j by omega, List.drop_length_add_append] using
          hLoop.words j (by simpa using hj)
    · rw [hLoop.stepEq]
      simp

/-- Result of emitting a list of instructions in `emitLoop`. This is proof-only evidence. -/
private structure EmitLoopOut (asm : FixedAsm I M) (labels : List LabelOffset) (instrs : List I)
    (bytes : Array UInt8) (relocs : Array AsmReloc)
    (step : ForInStep (Array UInt8 × Array AsmReloc)) (rest : List UInt8) : Prop where
  /-- the emitted byte count equals the sum of the instruction sizes -/
  length : rest.length = (instrs.map asm.size).sum
  /-- at each instruction's offset, the combined bytes begin with what that instruction emits -/
  emits :
    ∀ k (h : k < instrs.length),
      asm.Emits labels instrs[k] ((asm.offsets instrs bytes.size).getD k 0)
        ((bytes.toList ++ rest).drop ((asm.offsets instrs bytes.size).getD k 0))
  /-- the loop yields the bytes and relocations appended in order -/
  stepEq :
    step =
      .yield
        (bytes ++ rest.toArray,
          relocs ++
            List.toArray
              ((instrs.zip (asm.offsets instrs bytes.size)).filterMap fun p => asm.relocAt p.1 p.2))

/-- Outcome of emitting one instruction inside `emitLoop`. This is proof-only evidence. -/
private structure EmitOneOut (asm : FixedAsm I M) (labels : List LabelOffset) (bytes : Array UInt8)
    (relocs : Array AsmReloc) (pair : I × Nat) (step : ForInStep (Array UInt8 × Array AsmReloc))
    (chunk : List UInt8) : Prop where
  /-- the emitted chunk length equals the instruction's size -/
  length : chunk.length = asm.size pair.1
  /-- the chunk emits `pair.1` at offset `pair.2` -/
  emits : asm.Emits labels pair.1 pair.2 chunk
  /-- the loop step appends `chunk` and any relocation -/
  stepEq :
    step = .yield (bytes ++ chunk.toArray, relocs ++ (asm.relocAt pair.1 pair.2).toList.toArray)

/-- The outer loop of `assemble`, over the instructions and their offsets from the bytes so far,
appends the bytes each instruction emits, as many as its size, and the relocation each asks for.
The loop's body is any function that does so for one instruction or fails. -/
private theorem emitLoop {asm : FixedAsm I M} {labels : List LabelOffset}
    {body :
      ForInStep (Array UInt8 × Array AsmReloc) →
        I × Nat → Except String (ForInStep (Array UInt8 × Array AsmReloc))}
    (hbody :
      ∀ bytes relocs pair step,
        body (.yield (bytes, relocs)) pair = .ok step →
          ∃ chunk, EmitOneOut asm labels bytes relocs pair step chunk) :
    ∀ (instrs : List I) (bytes : Array UInt8) (relocs : Array AsmReloc) step,
      (instrs.zip (asm.offsets instrs bytes.size)).foldlM body (.yield (bytes, relocs)) = .ok step →
        ∃ rest : List UInt8, EmitLoopOut asm labels instrs bytes relocs step rest
  | [], bytes, relocs, step, h => by
    cases h
    exact ⟨[], { length := rfl, emits := by simp, stepEq := by simp }⟩
  | instr :: instrs, bytes, relocs, step, h => by
    simp only [offsets, List.zip_cons_cons, List.foldlM_cons, bind, Except.bind] at h
    split at h
    · cases h
    obtain ⟨chunk, hOne⟩ := hbody bytes relocs (instr, bytes.size) _ ‹_›
    rw [hOne.stepEq] at h
    have hsize : (bytes ++ chunk.toArray).size = bytes.size + asm.size instr := by
      simp [hOne.length]
    rw [← hsize] at h
    obtain ⟨rest, hRest⟩ := emitLoop hbody instrs _ _ _ h
    have hemitsRest := hRest.emits
    rw [hsize] at hemitsRest
    refine
      ⟨chunk ++ rest,
        { length := by simp [hOne.length, hRest.length], emits := fun k hk => ?_, stepEq := ?_ }⟩
    · cases k with
      | zero =>
        obtain ⟨machInstrs, hmach, hwords⟩ := hOne.emits
        refine ⟨machInstrs, by simpa [offsets] using hmach, fun j hj => ?_⟩
        obtain ⟨word, henc, hword⟩ := hwords j hj
        simpa [offsets, List.drop_left', List.drop_append] using
          ⟨word, henc, hword.trans (List.prefix_append _ (rest.drop (4 * j - chunk.length)))⟩
      | succ k => simpa [offsets] using hemitsRest k (by simpa using hk)
    · rw [hRest.stepEq]
      cases hr : asm.relocAt instr bytes.size <;> simp [hr, offsets, hsize]

/-- `assemble` produces offsets from zero, distinct `labelOffsets`, and for a sound assembler,
bytes whose length matches the instruction sizes, emitting each instruction at its offset together
with the instructions' relocations in order. -/
public theorem assembled_of_ok [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) :
    out.offsets = asm.offsets instrs 0 ∧
      out.labels = asm.labelOffsets instrs ∧
      labelsDistinct out.labels = true ∧
      (asm.Sound →
        out.bytes.length = (instrs.map asm.size).sum ∧
          (∀ k (h : k < instrs.length),
            asm.Emits out.labels instrs[k] (out.offsets.getD k 0)
              (out.bytes.drop (out.offsets.getD k 0))) ∧
          out.relocs =
            (instrs.zip (asm.offsets instrs 0)).filterMap fun pair =>
              asm.relocAt pair.1 pair.2) := by
  unfold FixedAsm.assemble at h
  simp only [List.forIn_eq_foldlM, bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases h
  rename_i hdistinct
  split at h
  · cases h
  rename_i hloop
  split at hloop
  · cases hloop
  rename_i forStep hfold
  cases hloop
  cases h
  refine ⟨rfl, rfl, by simpa using hdistinct, fun sound => ?_⟩
  obtain ⟨rest, hEmit⟩ :=
    emitLoop (asm := asm) (labels := asm.labelOffsets instrs)
      (fun bytes relocs pair step hstep => by
        simp only at hstep
        split at hstep
        · cases hstep
        rename_i machInstrs hmach
        split at hstep
        · cases hstep
        rename_i words hwords
        split at hwords
        · cases hwords
        rename_i wordStep hwordFold
        cases hwords
        obtain ⟨chunk, hEnc⟩ :=
          encodeLoop sound
            (fun _ _ _ hone => by
              simp only at hone
              split at hone <;> cases hone
              exact ⟨_, ‹_›, rfl⟩)
            _ _ _ hwordFold
        have hStepEq :
          step =
            .yield
              (bytes ++ chunk.toArray, relocs ++ (asm.relocAt pair.1 pair.2).toList.toArray) := by
          cases hEnc.stepEq
          split at hstep <;> cases hstep <;> simp_all [Option.eq_none_iff_forall_ne_some]
        exact
          ⟨chunk,
            { length := by
                rw [hEnc.length,
                  sound.machInstrs_size (asm.labelOffsets instrs) pair.1 pair.2 machInstrs hmach]
              emits := ⟨machInstrs, hmach, hEnc.words⟩
              stepEq := hStepEq }⟩)
      instrs #[] #[] forStep hfold
  cases hEmit.stepEq
  exact ⟨by simpa using hEmit.length, fun k hk => by simpa using hEmit.emits k hk, by simp⟩

/-- Named projection bundle for `assembled_of_ok`. This is proof-only evidence. -/
private structure AssembledSpec (asm : FixedAsm I M) (instrs : List I) (out : AsmOut) : Prop where
  /-- the offsets match `asm.offsets instrs 0` -/
  offsets : out.offsets = asm.offsets instrs 0
  /-- the labels match `asm.labelOffsets instrs` -/
  labels : out.labels = asm.labelOffsets instrs
  /-- the label offsets are distinct -/
  distinct : labelsDistinct out.labels = true
  /-- for a sound assembler, the bytes and relocations match the instructions -/
  soundPart :
    asm.Sound →
      out.bytes.length = (instrs.map asm.size).sum ∧
        (∀ k (h : k < instrs.length),
          asm.Emits out.labels instrs[k] (out.offsets.getD k 0)
            (out.bytes.drop (out.offsets.getD k 0))) ∧
        out.relocs =
          (instrs.zip (asm.offsets instrs 0)).filterMap fun pair => asm.relocAt pair.1 pair.2

/-- Named projection bundle for `FixedAsm.Sound.reloc`. This is proof-only evidence. -/
private structure RelocSpec (asm : FixedAsm I M) (instr : I) (offset : Nat) (reloc : AsmReloc) :
    Prop where
  /-- the relocation sits at `offset` -/
  offsetEq : reloc.offset = offset
  /-- the relocation field is four bytes wide -/
  fieldWidth : Linker.fieldWidth reloc.kind = 4
  /-- the relocated instruction is four bytes wide -/
  sizeEq : asm.size instr = 4
  /-- the relocation kind is PC-relative rather than absolute -/
  notAbsolute : reloc.kind.isAbsolute = false

/-- Unpack `assembled_of_ok` into named fields. -/
private theorem assembled_spec [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) : AssembledSpec asm instrs out := by
  have hAsm := assembled_of_ok h
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- Unpack `FixedAsm.Sound.reloc` into named fields. -/
private theorem Sound.reloc_spec {asm : FixedAsm I M} (sound : asm.Sound) {instr : I} {offset : Nat}
    {reloc : AsmReloc} (h : asm.relocAt instr offset = some reloc) :
    RelocSpec asm instr offset reloc := by
  have hRel := sound.reloc instr offset reloc h
  exact ⟨by grind, by grind, by grind, by grind⟩

/-- The relocations of a list of instructions from `start` lie inside its bytes. -/
private theorem relocs_fit_aux {asm : FixedAsm I M} (sound : asm.Sound) :
    ∀ (instrs : List I) (start : Nat),
      ∀
        reloc ∈
          (instrs.zip (asm.offsets instrs start)).filterMap (fun pair => asm.relocAt pair.1 pair.2),
        Linker.fieldWidth reloc.kind = 4 ∧
          reloc.offset + 4 ≤ start + (instrs.map asm.size).sum ∧ reloc.kind.isAbsolute = false
  | [], _, reloc, member => by simp [offsets] at member
  | instr :: rest, start, reloc, member => by
    simp only [offsets, List.zip_cons_cons, List.filterMap_cons, List.map_cons,
      List.sum_cons] at member ⊢
    cases hreloc : asm.relocAt instr start <;> rw [hreloc] at member
    · obtain ⟨hw, hfit, hrel⟩ := relocs_fit_aux sound rest (start + asm.size instr) reloc member
      exact ⟨hw, by omega, hrel⟩
    · rcases List.mem_cons.mp member with rfl | member
      · have hSound := sound.reloc_spec hreloc
        have hOff := hSound.offsetEq
        have hSize := hSound.sizeEq
        exact ⟨hSound.fieldWidth, by omega, hSound.notAbsolute⟩
      · obtain ⟨hw, hfit, hrel⟩ := relocs_fit_aux sound rest (start + asm.size instr) reloc member
        exact ⟨hw, by omega, hrel⟩

/-- The relocations of assembled code are fields of four bytes inside it. -/
public theorem relocs_fit [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) :
    ∀ reloc ∈ out.relocs,
      Linker.fieldWidth reloc.kind = 4 ∧
        reloc.offset + 4 ≤ out.bytes.length ∧ reloc.kind.isAbsolute = false :=
  fun reloc member => by
  obtain ⟨length, -, relocs⟩ := (assembled_spec h).soundPart sound
  rw [relocs] at member
  obtain ⟨hw, hfit, hrel⟩ := relocs_fit_aux sound instrs 0 reloc member
  exact ⟨hw, by omega, hrel⟩

/-! ## Offsets and labels -/

/-- The offsets of a list of instructions are one more than the instructions. -/
private theorem length_offsets (asm : FixedAsm I M) :
    ∀ (instrs : List I) (start : Nat), (asm.offsets instrs start).length = instrs.length + 1
  | [], _ => rfl
  | _ :: rest, start => by simp [offsets, length_offsets asm rest]

/-- The offset of instruction `k` is the sum of the sizes before it. -/
public theorem offsets_getD (asm : FixedAsm I M) :
    ∀ (instrs : List I) (start k : Nat),
      k ≤ instrs.length →
        (asm.offsets instrs start).getD k 0 = start + ((instrs.take k).map asm.size).sum
  | [], start, k, hk => by
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk
    rfl
  | instr :: rest, start, 0, _ => by simp [offsets]
  | instr :: rest, start, k + 1, hk => by
    simp only [offsets, List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [offsets_getD asm rest _ k (by simpa using hk)]
    omega

/-- The first instruction of an accepted function is at its first byte. -/
public theorem offset_zero [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) : out.offsets.getD 0 0 = 0 := by
  rw [(assembled_of_ok h).1]
  cases instrs <;> rfl

/-- A fixed-width instruction list together with its accepted assembly output. This is a mix:
`instrs` and `out` are data, and `ok` is proof-only evidence. -/
public structure Assembled [Repr I] (asm : FixedAsm I M) where
  /-- the instruction list passed to the assembler -/
  instrs : List I
  /-- the assembly output returned by the assembler -/
  out : AsmOut
  /-- proof that `asm.assemble` accepted `instrs` with `out` -/
  ok : asm.assemble instrs = .ok out

/-- An instruction located at index `index` in `instrs`. This is a mix: `index` and `instr` are
data, and `atIdx` is proof-only evidence. -/
public structure InstrAt (instrs : List I) where
  /-- instruction index in `instrs` -/
  index : Nat
  /-- instruction found at `index` -/
  instr : I
  /-- proof that `instrs[index]? = some instr` -/
  atIdx : instrs[index]? = some instr

/-- An assembly output together with its placement and patched bytes. This is a mix: `placement`
and `bytes` are data, and `patched` is proof-only evidence. -/
public structure PatchedOut (out : AsmOut) where
  /-- linker placement whose symbol addresses were patched into `out` -/
  placement : Placement
  /-- patched instruction bytes -/
  bytes : List UInt8
  /-- proof that `patchedBytes` succeeded with `bytes` -/
  patched : patchedBytes placement out = some bytes

/-- A fixed-width instruction at `index` in `instrs` that requests no relocation in `out`. This is
a mix: `index` and `instr` are data, and `atIdx` and `noReloc` are proof-only evidence. -/
public structure PlainAt (asm : FixedAsm I M) (instrs : List I) (out : AsmOut) where
  /-- instruction index in `instrs` -/
  index : Nat
  /-- instruction found at `index` -/
  instr : I
  /-- proof that `instrs[index]? = some instr` -/
  atIdx : instrs[index]? = some instr
  /-- proof that `instr` requests no relocation at its offset -/
  noReloc : asm.relocAt instr (out.offsets.getD index 0) = none

/-- A fixed-width instruction at `index` in `instrs` that requests `reloc` in `out`. This is a
mix: `index`, `instr`, and `reloc` are data, and `atIdx` and `relocAt` are proof-only evidence. -/
public structure RelocAt (asm : FixedAsm I M) (instrs : List I) (out : AsmOut) where
  /-- instruction index in `instrs` -/
  index : Nat
  /-- instruction found at `index` -/
  instr : I
  /-- relocation requested by `instr` -/
  reloc : AsmReloc
  /-- proof that `instrs[index]? = some instr` -/
  atIdx : instrs[index]? = some instr
  /-- proof that `asm.relocAt` emits `reloc` at `index`'s offset -/
  relocAt : asm.relocAt instr (out.offsets.getD index 0) = some reloc

/-- The instruction after instruction `at_.index` is at its offset plus its size. -/
public theorem offset_succ [Repr I] {asm : FixedAsm I M} (code : asm.Assembled)
    (at_ : InstrAt code.instrs) :
    code.out.offsets.getD (at_.index + 1) 0 =
      code.out.offsets.getD at_.index 0 + asm.size at_.instr := by
  have hlt : at_.index < code.instrs.length := (List.getElem?_eq_some_iff.mp at_.atIdx).1
  rw [(assembled_of_ok code.ok).1, offsets_getD asm code.instrs 0 _ hlt,
    offsets_getD asm code.instrs 0 _ (Nat.le_of_lt hlt), List.take_add_one, at_.atIdx]
  simp

/-- The address after an instruction is its address plus its size at any word width `wordBits`. -/
public theorem codeAddr_succ_w [Repr I] {asm : FixedAsm I M} (code : asm.Assembled)
    (at_ : InstrAt code.instrs) (placement : Placement) {wordBits : Nat} :
    SelTarget.codeAddr placement code.out (at_.index + 1) wordBits =
      SelTarget.codeAddr placement code.out at_.index wordBits +
        BitVec.ofNat wordBits (asm.size at_.instr) := by
  simp only [SelTarget.codeAddr, offset_succ code at_, BitVec.ofNat_add_ofNat, Nat.add_assoc]

/-- The address after an instruction is its address plus its size. -/
public theorem codeAddr_succ [Repr I] {asm : FixedAsm I M} (code : asm.Assembled)
    (at_ : InstrAt code.instrs) (placement : Placement) :
    SelTarget.codeAddr placement code.out (at_.index + 1) =
      SelTarget.codeAddr placement code.out at_.index + BitVec.ofNat 64 (asm.size at_.instr) :=
  codeAddr_succ_w code at_ placement

/-- Every offset of an accepted function is a multiple of four. -/
public theorem offset_mod [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) (code : asm.Assembled)
    (i : Nat) : code.out.offsets.getD i 0 % 4 = 0 := by
  rw [(assembled_of_ok code.ok).1]
  by_cases hi : i ≤ code.instrs.length
  · rw [offsets_getD asm code.instrs 0 i hi, Nat.zero_add]
    induction code.instrs.take i with
    | nil => rfl
    | cons instr rest ih =>
      have hMod := sound.size_mod instr
      simp only [List.map_cons, List.sum_cons]
      omega
  · simp [List.getD_eq_getElem?_getD, length_offsets, show code.instrs.length + 1 ≤ i by omega]

/-- Erasing duplicates never lengthens a list, and a list it does not shorten has no duplicates. -/
private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length → l.Nodup) := by
  match l with
  | [] => simp
  | a :: as =>
    have ih := eraseDups_nodup (as.filter fun b => !b == a)
    have hle := List.length_filter_le (fun b => !b == a) as
    simp only [List.eraseDups_cons, List.length_cons]
    refine ⟨by omega, fun h => ?_⟩
    have hkeep :=
      List.length_filter_eq_length_iff.mp
        (show (as.filter fun b => !b == a).length = as.length by omega)
    rw [List.filter_eq_self.mpr hkeep] at ih h
    exact List.nodup_cons.mpr ⟨fun hmem => by simpa using hkeep a hmem, ih.2 (by omega)⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The label of an accepted function's instruction `at_.index` is at the offset of
`at_.index`. -/
public theorem label_offset [Repr I] {asm : FixedAsm I M} (code : asm.Assembled)
    (at_ : InstrAt code.instrs) {label : Nat} (hlabel : asm.label? at_.instr = some label) :
    findLabelOffset code.out.labels label = .ok (code.out.offsets.getD at_.index 0) := by
  have hAsm := assembled_spec code.ok
  have hoffsets := hAsm.offsets
  have hlabels := hAsm.labels
  have hd := hAsm.distinct
  obtain ⟨hlt, hEq⟩ := List.getElem?_eq_some_iff.mp at_.atIdx
  have hlen : at_.index < (asm.offsets code.instrs 0).length := by
    simp [length_offsets]
    omega
  have hZipLen : at_.index < (code.instrs.zip (asm.offsets code.instrs 0)).length := by
    simp [length_offsets]
    omega
  have hmem :
    ({ label, offset := code.out.offsets.getD at_.index 0 } : LabelOffset) ∈ code.out.labels := by
    rw [hlabels, labelOffsets, List.mem_filterMap]
    refine
      ⟨_,
        List.getElem_mem (l := code.instrs.zip (asm.offsets code.instrs 0)) (n := at_.index)
          hZipLen,
        ?_⟩
    simp [hoffsets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, hEq, hlabel]
  have hnodup :=
    (eraseDups_nodup (code.out.labels.map (·.label))).2 (by simpa [labelsDistinct] using hd)
  have hfind :
    code.out.labels.find? (·.label == label) = some ⟨label, code.out.offsets.getD at_.index 0⟩ := by
    refine List.find?_eq_some_iff_append.mpr ⟨by simp, ?_⟩
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
    refine ⟨pre, post, hsplit, fun x hx => ?_⟩
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnodup
    simpa using fun heq => hnodup.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) heq
  simp [findLabelOffset, hfind]

/-! ## Patching -/

/-- The field a relocation writes for a placement: the linker's field for the address of its
symbol. This is proof-only evidence. -/
@[expose]
public def Patched (placement : Placement) (reloc : AsmReloc) (field : List UInt8) : Prop :=
  ∃ target,
    placement.symbolAddr reloc.symbol = some target ∧
      Linker.relocField ⟨reloc.kind, target, placement.codeBase + reloc.offset, reloc.addend⟩ true =
        .ok field

/-- One patch of `patchedBytes`. -/
@[expose]
public def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let request : Linker.FieldRequest :=
    ⟨reloc.kind, target, placement.codeBase + reloc.offset, reloc.addend⟩
  let field ← (Linker.relocField request true).toOption
  some (Linker.patch bytes reloc.offset field)

/-- Result of applying one four-byte relocation patch to `bytes`. This is proof-only evidence. -/
private structure PatchStepOut (placement : Placement) (bytes out : List UInt8) (reloc : AsmReloc)
    (field : List UInt8) : Prop where
  /-- `field` is the linker's field for `reloc` under `placement` -/
  patched : Patched placement reloc field
  /-- `field` has four bytes -/
  fieldLen : field.length = 4
  /-- patching preserves the byte list length -/
  outLen : out.length = bytes.length
  /-- bytes inside `[reloc.offset, reloc.offset + 4)` come from `field` and others stay unchanged -/
  at_ :
    ∀ p,
      out[p]? =
        if reloc.offset ≤ p ∧ p < reloc.offset + 4 then field[p - reloc.offset]? else bytes[p]?

/-- A patch of a field of four bytes inside the bytes writes those four bytes and keeps the
others. -/
private theorem patchStep_some {placement : Placement} {bytes out : List UInt8} {reloc : AsmReloc}
    (h : patchStep placement bytes reloc = some out) (hwidth : Linker.fieldWidth reloc.kind = 4)
    (hfit : reloc.offset + 4 ≤ bytes.length) :
    ∃ field, PatchStepOut placement bytes out reloc field := by
  simp only [patchStep, Option.bind_eq_bind] at h
  cases htarget : placement.symbolAddr reloc.symbol with
  | none => simp [htarget] at h
  | some target =>
    simp only [htarget, Option.bind_some] at h
    cases hok :
      Linker.relocField ⟨reloc.kind, target, placement.codeBase + reloc.offset, reloc.addend⟩
        true with
    | error _ => simp [hok, Except.toOption] at h
    | ok field =>
      simp only [hok, Except.toOption, Option.bind_some, Option.some.injEq] at h
      subst h
      have hlen := (Linker.relocField_length hok).trans hwidth
      have fits :
        (⟨reloc.offset, field⟩ : Linker.Fix).offset +
            (⟨reloc.offset, field⟩ : Linker.Fix).field.length ≤
          bytes.length := by
        simp
        omega
      refine
        ⟨field,
          { patched := ⟨target, htarget, hok⟩
            fieldLen := hlen
            outLen := Linker.patch_length fits
            at_ := fun p => by
              rw [Linker.patch_getElem? fits]
              simp [hlen] }⟩

/-- What patching `bytes` into `patched` leaves of an instruction at an offset: its bytes when it
asks for no relocation, and the field the linker writes when it asks for one. -/
public def PatchedAt (asm : FixedAsm I M) (placement : Placement) (instr : I) (offset : Nat)
    (bytes patched : List UInt8) : Prop :=
  match asm.relocAt instr offset with
  | none => ∀ p, offset ≤ p → p < offset + asm.size instr → patched[p]? = bytes[p]?
  | some reloc => ∃ field, Patched placement reloc field ∧ field <+: patched.drop offset

/-- Patching the relocations that instructions from offset `start` ask for, in bytes long enough
for them, keeps the length and every byte before `start`, and leaves of each instruction what
`PatchedAt` says. -/
private theorem patchFold {asm : FixedAsm I M} (sound : asm.Sound) (placement : Placement) :
    ∀ (instrs : List I) (start : Nat) (bytes patched : List UInt8),
      ((instrs.zip (asm.offsets instrs start)).filterMap fun pair =>
                asm.relocAt pair.1 pair.2).foldlM
            (patchStep placement) bytes =
          some patched →
        start + (instrs.map asm.size).sum ≤ bytes.length →
        patched.length = bytes.length ∧
          (∀ p, p < start → patched[p]? = bytes[p]?) ∧
          ∀ k (h : k < instrs.length),
            asm.PatchedAt placement instrs[k] ((asm.offsets instrs start).getD k 0) bytes patched
  | [], _, bytes, patched, h, _ => by
    cases h
    exact ⟨rfl, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | instr :: instrs, start, bytes, patched, h, hfit => by
    simp only [offsets, List.zip_cons_cons, List.filterMap_cons] at h
    simp only [List.map_cons, List.sum_cons] at hfit
    cases hr : asm.relocAt instr start with
    | none =>
      rw [hr] at h
      obtain ⟨hlen, hkeep, hat⟩ := patchFold sound placement instrs _ bytes patched h (by omega)
      refine ⟨hlen, fun p hp => hkeep p (by omega), fun k hk => ?_⟩
      cases k with
      | zero => simpa [PatchedAt, offsets, hr] using fun p _ hp => hkeep p hp
      | succ k => simpa [offsets] using hat k (by simpa using hk)
    | some reloc =>
      rw [hr] at h
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨middle, hfirst, hrest⟩ := h
      have hRelocSound := sound.reloc_spec hr
      have hoffset := hRelocSound.offsetEq
      have hwidth := hRelocSound.fieldWidth
      have hSize := hRelocSound.sizeEq
      obtain ⟨field, hStep⟩ := patchStep_some hfirst hwidth (by omega)
      have hRestFit : start + asm.size instr + (instrs.map asm.size).sum ≤ middle.length := by
        rw [hStep.outLen]
        omega
      obtain ⟨hlen, hkeep, hat⟩ := patchFold sound placement instrs _ middle patched hrest hRestFit
      have hout : ∀ p, p < start ∨ start + 4 ≤ p → middle[p]? = bytes[p]? := fun p hp => by
        rw [hStep.at_]
        split <;>
          first
          | rfl
          | omega
      refine
        ⟨hlen.trans hStep.outLen, fun p hp => by rw [hkeep p (by omega), hout p (.inl hp)],
          fun k hk => ?_⟩
      cases k with
      | zero =>
        simp only [PatchedAt, offsets, List.getD_cons_zero, List.getElem_cons_zero, hr]
        refine ⟨field, hStep.patched, List.prefix_iff_getElem?.mpr fun q hq => ?_⟩
        have hq4 : q < 4 := by
          rw [← hStep.fieldLen]
          exact hq
        rw [List.getElem?_drop, hkeep _ (by omega), hStep.at_]
        simp [hoffset, List.getElem?_eq_getElem hq, hq4]
      | succ k =>
        have hat' := hat k (by simpa using hk)
        simp only [PatchedAt, offsets, List.getD_cons_succ, List.getElem_cons_succ] at hat' ⊢
        split at hat' <;> rename_i hr' <;> simp only [hr']
        · intro p h1 h2
          have hGe : start + 4 ≤ p := by
            have hk' : k < instrs.length := by simpa using hk
            rw [offsets_getD asm _ _ _ (by omega)] at h1
            omega
          rw [hat' p h1 h2, hout p (.inr hGe)]
        · exact hat'

/-- Patching an accepted function's relocations keeps the length and leaves of each instruction
what `PatchedAt` says, whose bytes begin at its offset with what it emits. -/
public theorem patched_of_ok [Repr I] {asm : FixedAsm I M} (sound : asm.Sound)
    (code : asm.Assembled) (p : PatchedOut code.out) :
    p.bytes.length = code.out.bytes.length ∧
      ∀ k (hk : k < code.instrs.length),
        asm.Emits code.out.labels code.instrs[k] (code.out.offsets.getD k 0)
            (code.out.bytes.drop (code.out.offsets.getD k 0)) ∧
          asm.PatchedAt p.placement code.instrs[k] (code.out.offsets.getD k 0) code.out.bytes
            p.bytes := by
  have hAsm := assembled_spec code.ok
  have hoffsets := hAsm.offsets
  obtain ⟨_, hemits, hrelocs⟩ := hAsm.soundPart sound
  have hpatch := p.patched
  obtain ⟨hplen, -, hat⟩ :=
    patchFold sound p.placement code.instrs 0 code.out.bytes p.bytes
      (by rwa [patchedBytes, hrelocs] at hpatch) (by omega)
  refine ⟨hplen, fun k hk => ⟨hemits k hk, ?_⟩⟩
  rw [hoffsets]
  exact hat k hk

/-! ## Fetching placed bytes -/

/-- Bytes placed in memory at `base` where the machine may fetch them: they are there, executable,
below the end of the address space, and `base` is a multiple of four. This is proof-only
evidence. -/
public structure BytesPlaced (env : MachEnv) (mem : Memory) (base : Nat) (bytes : List UInt8) :
    Prop where
  /-- the bytes are in memory -/
  bytesAt : mem.readBytes base bytes.length = bytes
  /-- the machine may fetch them -/
  fetchable : env.executable base bytes.length = true
  /-- they end below the end of the address space -/
  noWrap : base + bytes.length < 2 ^ 64
  /-- they start at a multiple of four -/
  aligned : base % 4 = 0

/-- An assembled function placed in memory: accepted by the assembler, patched for the placement,
and the patched bytes placed at the code address. This is proof-only evidence. -/
public structure Placed [Repr I] (asm : FixedAsm I M) (env : MachEnv) (mem : Memory)
    (placement : Placement) (instrs : List I) (out : AsmOut) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : asm.assemble instrs = .ok out
  /-- the patched bytes are placed at the code address -/
  placed :
    ∃ bytes, patchedBytes placement out = some bytes ∧ BytesPlaced env mem placement.codeBase bytes

/-- A four-byte word sitting at a four-byte-aligned offset inside a placed byte list. This is
proof-only evidence. -/
public structure WordAt (bytes : List UInt8) (offset : Nat) (word : List UInt8) : Prop where
  /-- the offset is a multiple of four -/
  aligned : offset % 4 = 0
  /-- `word` is a prefix of `bytes` starting at `offset` -/
  isPrefix : word <+: bytes.drop offset
  /-- `word` is four bytes long -/
  lengthEq : word.length = 4

/-- The machine fetches four bytes that the placed bytes hold at a multiple of four. -/
public theorem BytesPlaced.fetch {env : MachEnv} {mem : Memory} {base at_ : Nat}
    {bytes word : List UInt8} (placed : BytesPlaced env mem base bytes)
    (wordAt : WordAt bytes at_ word) :
    env.fetchBytes mem (BitVec.ofNat 64 (base + at_)) = some word := by
  have hAlignedAt := wordAt.aligned
  have hword := wordAt.isPrefix
  have hlen := wordAt.lengthEq
  have hInside : word.length ≤ bytes.length - at_ := by
    simpa [List.length_drop] using hword.length_le
  have hAligned := placed.aligned
  have hNoWrap := placed.noWrap
  have hexec : env.executable (base + at_) 4 = true :=
    List.all_eq_true.mpr fun i hi => by
      have hiLt := List.mem_range.mp hi
      have hExecAt := List.all_eq_true.mp placed.fetchable (at_ + i) (List.mem_range.mpr (by omega))
      simpa [Nat.add_assoc] using hExecAt
  simp only [MachEnv.fetchBytes, BitVec.toNat_ofNat, hexec, show (base + at_) % 4 = 0 by omega,
    Nat.mod_eq_of_lt (by omega : base + at_ < 2 ^ 64)]
  rw [List.prefix_iff_eq_take.mp hword, hlen, ← placed.bytesAt]
  simp [List.ext_getElem_iff, Memory.readBytes, Nat.add_assoc]
  omega

/-- Data describing where an assembled fixed-width function is placed in machine memory. This is
data. -/
public structure PlacedCtx (I : Type) where
  /-- machine environment holding executable code regions -/
  env : MachEnv
  /-- machine memory holding the placed bytes -/
  mem : Memory
  /-- linker placement of the function -/
  placement : Placement
  /-- source instruction list -/
  instrs : List I
  /-- assembled output of `instrs` -/
  out : AsmOut

/-- At the address of instruction `site.index` of a placed function plus `4 * j`, the machine
fetches the encoding of the `j`th machine instruction the instruction stands for. -/
public theorem Placed.fetch_plain [Repr I] {asm : FixedAsm I M} (sound : asm.Sound)
    {ctx : PlacedCtx I} (placed : asm.Placed ctx.env ctx.mem ctx.placement ctx.instrs ctx.out)
    (site : asm.PlainAt ctx.instrs ctx.out) :
    ∃ machInstrs,
      asm.machInstrsAt ctx.out.labels site.instr (ctx.out.offsets.getD site.index 0) =
          .ok machInstrs ∧
        ∀ j (h : j < machInstrs.length),
          ∃ word,
            asm.encode machInstrs[j] = some word ∧
              ctx.env.fetchBytes ctx.mem
                  (BitVec.ofNat 64
                    (ctx.placement.codeBase + (ctx.out.offsets.getD site.index 0 + 4 * j))) =
                some word := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp site.atIdx
  let code : asm.Assembled := ⟨ctx.instrs, ctx.out, placed.assembled⟩
  obtain ⟨hEmits, hkeep⟩ :=
    (patched_of_ok sound code ⟨ctx.placement, bytes, hpatch⟩).2 site.index hi
  dsimp only [code] at hEmits hkeep
  rw [hEq] at hEmits hkeep
  obtain ⟨machInstrs, hmach, hwords⟩ := hEmits
  simp only [PatchedAt, site.noReloc] at hkeep
  have hsize :=
    sound.machInstrs_size ctx.out.labels site.instr (ctx.out.offsets.getD site.index 0) machInstrs
      hmach
  refine ⟨machInstrs, hmach, fun j hj => ?_⟩
  obtain ⟨word, henc, hword⟩ := hwords j hj
  have hfour := sound.encode_length _ _ henc
  have hMod : (ctx.out.offsets.getD site.index 0 + 4 * j) % 4 = 0 := by
    have hOffMod : ctx.out.offsets.getD site.index 0 % 4 = 0 := offset_mod sound code site.index
    omega
  exact
    ⟨word, henc,
      hplaced.fetch
        ⟨hMod,
          List.prefix_iff_getElem?.mpr fun q hq => by
            rw [List.getElem?_drop, hkeep _ (by omega) (by omega)]
            simpa [Nat.add_assoc] using List.prefix_iff_getElem?.mp hword q hq,
          hfour⟩⟩

/-- A symbol an accepted function's instruction relocates against has an address in every
placement whose patch succeeds, since patching looks every relocation's symbol up. -/
private theorem reloc_symbol [Repr I] {asm : FixedAsm I M} (sound : asm.Sound)
    (code : asm.Assembled) (p : PatchedOut code.out) (site : asm.RelocAt code.instrs code.out) :
    ∃ addr, p.placement.symbolAddr site.reloc.symbol = some addr := by
  obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp site.atIdx
  have hat := ((patched_of_ok sound code p).2 site.index hi).2
  rw [hEq] at hat
  simp only [PatchedAt, site.relocAt] at hat
  obtain ⟨_, hPatched, -⟩ := hat
  obtain ⟨addr, haddr, -⟩ := hPatched
  exact ⟨addr, haddr⟩

/-- Evidence that the machine fetches a relocation's linker field at `offset` in `placement`. This
is proof-only evidence. -/
public structure FetchedReloc (placement : Placement) (env : MachEnv) (mem : Memory) (offset : Nat)
    (reloc : AsmReloc) (field : List UInt8) : Prop where
  /-- `field` is the linker field for `reloc` under `placement` -/
  patched : Patched placement reloc field
  /-- the relocation sits at `offset` -/
  offsetEq : reloc.offset = offset
  /-- the machine fetches `field` at `placement.codeBase + offset` -/
  fetched : env.fetchBytes mem (BitVec.ofNat 64 (placement.codeBase + offset)) = some field

/-- At the address of instruction `site.index` of a placed function that asks for a relocation, the
machine fetches the field the linker writes for the relocation, which lies at the instruction's
offset. -/
public theorem Placed.fetch_reloc [Repr I] {asm : FixedAsm I M} (sound : asm.Sound)
    {ctx : PlacedCtx I} (placed : asm.Placed ctx.env ctx.mem ctx.placement ctx.instrs ctx.out)
    (site : asm.RelocAt ctx.instrs ctx.out) :
    ∃ field,
      FetchedReloc ctx.placement ctx.env ctx.mem (ctx.out.offsets.getD site.index 0) site.reloc
        field := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  obtain ⟨hi, hEq⟩ := List.getElem?_eq_some_iff.mp site.atIdx
  let code : asm.Assembled := ⟨ctx.instrs, ctx.out, placed.assembled⟩
  have hat := ((patched_of_ok sound code ⟨ctx.placement, bytes, hpatch⟩).2 site.index hi).2
  dsimp only [code] at hat
  rw [hEq] at hat
  simp only [PatchedAt, site.relocAt] at hat
  obtain ⟨field, hPatched, hfield⟩ := hat
  obtain ⟨target, htarget, hok⟩ := hPatched
  have hRelocSound := sound.reloc_spec site.relocAt
  have hLen := (Linker.relocField_length hok).trans hRelocSound.fieldWidth
  exact
    ⟨field,
      { patched := ⟨target, htarget, hok⟩
        offsetEq := hRelocSound.offsetEq
        fetched := hplaced.fetch ⟨offset_mod sound code site.index, hfield, hLen⟩ }⟩

end FixedAsm

/-! ## Writes that keep the code -/

/-- An address plus the difference of another address from it is the other address modulo
`2^wordBits`. -/
public theorem ofNat_add_ofInt_sub_w (wordBits base addr target : Nat) :
    BitVec.ofNat wordBits (base + addr) + BitVec.ofInt wordBits ((target : Int) - addr) =
      BitVec.ofNat wordBits (base + target) := by
  have hpos : (0 : Int) < (2 ^ wordBits : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Int.natCast_add, Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))]
  rw [← Int.add_emod]
  congr 1
  omega

/-- An address plus the difference of another address from it is the other address. -/
public theorem ofNat_add_ofInt_sub (base addr target : Nat) :
    BitVec.ofNat 64 (base + addr) + BitVec.ofInt 64 ((target : Int) - addr) =
      BitVec.ofNat 64 (base + target) :=
  ofNat_add_ofInt_sub_w 64 base addr target

/-- Fetching bytes at an address below `2^wordBits` agrees between `BitVec wordBits` and
`BitVec 64`. -/
private theorem fetchBytes_ofNat_eq_64 {wordBits : Nat} (hw : wordBits = 32 ∨ wordBits = 64)
    {env : MachEnv} {mem : Memory} {addr : Nat} (hlt : addr < 2 ^ wordBits) :
    env.fetchBytes mem (BitVec.ofNat wordBits addr) =
      env.fetchBytes mem (BitVec.ofNat 64 addr) := by
  rcases hw with rfl | rfl
  · simp [MachEnv.fetchBytes, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64)]
  · rfl

/-- The four bytes of a word are the little-endian bytes of its number, as the linker writes a
field. -/
public theorem wordBytes_eq_le (word : BitVec 32) : wordBytes word = Bytes.le 4 word.toNat := by
  simp [wordBytes, Bytes.le, Memory.natBytes, List.range_succ]

namespace SelTarget

/-- Writing bytes into memory that may be written keeps the regions and every byte that may not
be written. -/
public theorem MemKept.of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
    (hwritable : mem.writable addr count = true) (hlen : data.length ≤ count) :
    MemKept mem (mem.writeBytes addr data) := by
  refine ⟨rfl, fun a hnot => ?_⟩
  simp only [Memory.writeBytes]
  split
  · have hWrite := writable_iff.mp hwritable (a - addr) (by omega)
    rw [show addr + (a - addr) = a by omega] at hWrite
    simp [hWrite] at hnot
  · rfl

/-- A store keeps the regions and every byte that may not be written. -/
public theorem MemKept.of_storeWord {wordBits : Nat} {mem mem' : Memory} {count addr : Nat}
    {value : BitVec wordBits} (h : storeWord mem count addr value = some mem') :
    MemKept mem mem' := by
  obtain ⟨hwritable, rfl⟩ := storeWord_some.mp h
  exact MemKept.of_writeBytes _ hwritable (by simp [Memory.natBytes])

/-- The target ABI, syscall specification, oracle, and machine state passed to
`SyscallAbi.perform`. This is data. -/
public structure SyscallAbiCall (R : Type) (wordBits : Nat := 64) where
  /-- target system call ABI -/
  abi : SyscallAbi R
  /-- syscall buffer specification -/
  spec : SyscallSpec
  /-- oracle answering extern calls -/
  oracle : Oracle
  /-- machine registers, memory, and world before the call -/
  machine : SyscallMachine R wordBits

/-- A system call keeps the regions and every byte that may not be written, since it writes only
an output buffer that may be written. -/
public theorem MemKept.of_perform {R : Type} {wordBits : Nat} {call : SyscallAbiCall R wordBits}
    {effect : SyscallEffect wordBits}
    (h : call.abi.perform call.spec call.oracle call.machine = some effect) :
    MemKept call.machine.mem effect.mem := by
  simp only [SyscallAbi.perform, performService, Option.bind_eq_bind, Option.pure_def] at h
  cases hReg : call.machine.regs call.abi.numberReg with
  | none => simp [hReg] at h
  | some rawNum =>
    simp only [hReg, Option.bind_some] at h
    cases hCanon : call.abi.canonical rawNum.toNat with
    | none => simp [hCanon] at h
    | some number =>
      simp only [hCanon, Option.bind_some] at h
      cases hArity : linuxSyscallArity number with
      | none => simp [hArity] at h
      | some arity =>
        simp only [hArity, Option.bind_some] at h
        cases hArgs : (call.abi.argRegs.take arity).mapM call.machine.regs with
        | none => simp [hArgs] at h
        | some args =>
          simp only [hArgs, Option.bind_some] at h
          cases hPerf :
            call.spec.perform call.oracle call.machine.world call.machine.mem
              (BitVec.ofNat wordBits number :: args) with
          | none => simp [hPerf] at h
          | some outcome =>
            simp only [hPerf, Option.bind_some] at h
            cases hHead : outcome.results.head? with
            | none => simp [hHead] at h
            | some result =>
              simp only [hHead, Option.bind_some, Option.some.injEq] at h
              subst h
              simp only [SyscallSpec.perform] at hPerf
              split at hPerf <;> cases hPerf
              rename_i haccess
              split
              · exact ⟨rfl, fun _ _ => rfl⟩
              · rename_i buf hout
                simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout,
                  Option.toList_some, List.cons_append, List.all_cons, Bool.and_eq_true] at haccess
                exact MemKept.of_writeBytes _ haccess.2.1 (List.length_take_le _ _)

/-- The machine runs from `state` to `final` in at most two steps before each of which the stack
pointer is as at the start, as `Laws.assembledRuns` asks of a step of `stepCode`. -/
@[expose]
public def RunsTo (t : SelTarget) (env : t.Env) (state final : t.State) : Prop :=
  ∃ steps,
    steps ≤ 2 ∧
      t.stepN env steps state = some final ∧
      ∀ k inner,
        k < steps → t.stepN env k state = some inner → t.regs inner t.sp = t.regs state t.sp

/-- One machine step is such a run. -/
public theorem runs_one {t : SelTarget} {env : t.Env} {state next : t.State}
    (h : t.step env state = some next) : t.RunsTo env state next :=
  ⟨1, by omega, by simp [stepN, h], fun k inner hk hrun => by
    obtain rfl : k = 0 := by omega
    cases hrun
    rfl⟩

/-- Two machine steps, the first of which keeps the stack pointer, are such a run. -/
public theorem runs_two {t : SelTarget} {env : t.Env} {state middle next : t.State}
    (first : t.step env state = some middle) (keeps : t.regs middle t.sp = t.regs state t.sp)
    (second : t.step env middle = some next) : t.RunsTo env state next :=
  ⟨2, Nat.le_refl _, by simp [stepN, first, second], fun k inner hk hrun => by
    match k, hk with
    | 0, _ =>
      cases hrun
      rfl
    | 1, _ =>
      simp [stepN, first] at hrun
      subst hrun
      exact keeps⟩

/-- The index `labelIndex` finds holds an instruction that is the label to the target. -/
public theorem labelIndex_ctl {t : SelTarget} {code : List t.Instr} {l k : Nat}
    (h : t.labelIndex code l = some k) :
    ∃ instr, code[k]? = some instr ∧ t.ctl instr = .label l := by
  unfold labelIndex at h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨code[k], List.getElem?_eq_getElem hlt, ?_⟩
  split at hp <;> simp_all

end SelTarget

/-! ## System calls -/

/-- The registers `regs` hold the number and arguments of a system call as `abi` reads them: the
number register a number of the kernel's that names `number`, and the argument registers the
words `rest`, as many as the call takes. This is proof-only evidence. -/
public structure SyscallAbi.Ready {R : Type} {wordBits : Nat} (abi : SyscallAbi R)
    (regs : R → Option (BitVec wordBits)) (number : BitVec wordBits)
    (rest : List (BitVec wordBits)) : Prop where
  /-- the number register holds a number of the kernel's that names `number` -/
  numberReg :
    ∃ native,
      native < 2 ^ wordBits ∧
        abi.canonical native = some number.toNat ∧
        regs abi.numberReg = some (BitVec.ofNat wordBits native)
  /-- the call takes as many arguments as `rest` holds -/
  arity : linuxSyscallArity number.toNat = some rest.length
  /-- there are enough argument registers -/
  fits : rest.length ≤ abi.argRegs.length
  /-- the argument registers hold `rest` -/
  args : ∀ i (h : i < rest.length) (h' : i < abi.argRegs.length), regs abi.argRegs[i] = some rest[i]

/-- Reading registers that hold given words, one by one, gives the words. -/
public theorem mapM_regs {R : Type} {wordBits : Nat} (regs : R → Option (BitVec wordBits)) :
    ∀ (names : List R) (words : List (BitVec wordBits)),
      names.length = words.length →
        (∀ i (h : i < names.length) (h' : i < words.length), regs names[i] = some words[i]) →
        names.mapM regs = some words
  | [], [], _, _ => rfl
  | name :: names, word :: words, hlen, h => by
    simp [List.mapM_cons,
      mapM_regs regs names words (by simpa using hlen) fun i hi hi' =>
          h (i + 1) (by simpa using hi) (by simpa using hi'),
      show regs name = some word from h 0 (by simp) (by simp)]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

/-- A system call that `SyscallSpec.perform` makes gives one result word. -/
public theorem perform_results {wordBits : Nat} {c : SelTarget.PerformCtx wordBits}
    {outcome : CallOutcome wordBits}
    (h : c.spec.perform c.oracle c.world c.mem c.args = some outcome) :
    outcome.results = [outcome.results.headD 0] := by
  unfold SyscallSpec.perform at h
  split at h
  · cases h
  simp only at h
  split at h <;> cases h <;> rfl

/-- Unpacked fields of `SyscallAbi.Ready.numberReg`. This is proof-only evidence. -/
private structure NumberRegSpec {R : Type} {wordBits : Nat} (abi : SyscallAbi R)
    (regs : R → Option (BitVec wordBits)) (number : BitVec wordBits) (native : Nat) : Prop where
  /-- `native` fits in `wordBits` bits -/
  lt : native < 2 ^ wordBits
  /-- `abi.canonical` maps `native` to `number.toNat` -/
  canon : abi.canonical native = some number.toNat
  /-- `regs abi.numberReg` holds `native` -/
  reg : regs abi.numberReg = some (BitVec.ofNat wordBits native)

/-- Unpack an existential `numberReg` witness into `NumberRegSpec`. -/
private theorem numberReg_spec {R : Type} {wordBits : Nat} {abi : SyscallAbi R}
    {regs : R → Option (BitVec wordBits)} {number : BitVec wordBits}
    (h :
      ∃ native,
        native < 2 ^ wordBits ∧
          abi.canonical native = some number.toNat ∧
          regs abi.numberReg = some (BitVec.ofNat wordBits native)) :
    ∃ native, NumberRegSpec abi regs number native := by
  obtain ⟨native, hSpec⟩ := h
  exact ⟨native, by grind, by grind, by grind⟩

/-- Witness data unpacked from the existential input to `SyscallAbi.ready_of`. This is data. -/
private structure GenericReadyWitness (wordBits : Nat) where
  /-- canonical syscall number word -/
  number : BitVec wordBits
  /-- syscall argument words -/
  rest : List (BitVec wordBits)
  /-- kernel-native syscall number -/
  native : Nat

/-- Unpacked facts for `GenericReadyWitness` in `SyscallAbi.ready_of`. This is proof-only
evidence. -/
private structure GenericReadySpec {R : Type} {wordBits : Nat} (abi : SyscallAbi R)
    (regs : R → Option (BitVec wordBits)) (vals : List (BitVec wordBits))
    (w : GenericReadyWitness wordBits) : Prop where
  /-- `vals` splits into `w.number :: w.rest` -/
  valsEq : vals = w.number :: w.rest
  /-- `genericCanonical` maps `w.native` to `w.number.toNat` -/
  generic : genericCanonical w.native = some w.number.toNat
  /-- `regs abi.numberReg` holds `w.native` -/
  reg : regs abi.numberReg = some (BitVec.ofNat wordBits w.native)
  /-- `linuxSyscallArity` expects `w.rest.length` arguments -/
  arity : linuxSyscallArity w.number.toNat = some w.rest.length
  /-- each argument register holds the matching word in `w.rest` -/
  args :
    ∀ i (h : i < w.rest.length) (h' : i < abi.argRegs.length), regs abi.argRegs[i] = some w.rest[i]

/-- Unpack the existential input of `SyscallAbi.ready_of` into `GenericReadyWitness` and
`GenericReadySpec`. -/
private theorem genericReady_spec {R : Type} {wordBits : Nat} {abi : SyscallAbi R}
    {regs : R → Option (BitVec wordBits)} {vals : List (BitVec wordBits)}
    (h :
      ∃ number rest native,
        vals = number :: rest ∧
          genericCanonical native = some number.toNat ∧
          regs abi.numberReg = some (BitVec.ofNat wordBits native) ∧
          linuxSyscallArity number.toNat = some rest.length ∧
          ∀ i (h : i < rest.length) (h' : i < abi.argRegs.length),
            regs abi.argRegs[i] = some rest[i]) :
    ∃ w : GenericReadyWitness wordBits, GenericReadySpec abi regs vals w :=
  Exists.elim h fun number h1 =>
    Exists.elim h1 fun rest h2 =>
      Exists.elim h2 fun native hGen =>
        ⟨⟨number, rest, native⟩, by grind, by grind, by grind, by grind, by grind⟩

/-- A system call invocation's canonical number, argument words, and model outcome. This is
data. -/
public structure SyscallInvocation (wordBits : Nat := 64) where
  /-- canonical system call number word -/
  number : BitVec wordBits
  /-- remaining system call argument words -/
  rest : List (BitVec wordBits)
  /-- outcome produced by `SyscallSpec.perform` -/
  outcome : CallOutcome wordBits

/-- From registers ready for a system call that the shared model makes, the kernel's call has the
model's result, memory and world, and it ends the process exactly at an exit. -/
public theorem SyscallAbi.perform_ready {R : Type} {wordBits : Nat}
    {call : SelTarget.SyscallAbiCall R wordBits} {inv : SyscallInvocation wordBits}
    (ready : call.abi.Ready call.machine.regs inv.number inv.rest)
    (h :
      call.spec.perform call.oracle call.machine.world call.machine.mem (inv.number :: inv.rest) =
        some inv.outcome) :
    call.abi.perform call.spec call.oracle call.machine =
      some
        { result := inv.outcome.results.headD 0, mem := inv.outcome.mem, world := inv.outcome.world,
          exitStatus :=
            if linuxSyscallExits inv.number.toNat then some ((inv.rest.headD 0).toNat % 256)
            else none } := by
  obtain ⟨native, hNum⟩ := numberReg_spec ready.numberReg
  have hargs : (call.abi.argRegs.take inv.rest.length).mapM call.machine.regs = some inv.rest :=
    mapM_regs _ _ _ (by simp [ready.fits]) fun i hi hi' => by
      have hiBound : i < call.abi.argRegs.length := by
        simp at hi
        omega
      simpa using ready.args i hi' hiBound
  simp only [SyscallAbi.perform, performService, hNum.reg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hNum.lt, hNum.canon, ready.arity, hargs, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [perform_results (c :=
      ⟨call.spec, call.oracle, call.machine.world, call.machine.mem, inv.number :: inv.rest⟩) h]
  rfl

/-- Evidence that `abi` follows the kernel's generic Linux syscall numbering with six argument
registers on a machine of at least 32 bits. This is proof-only evidence. -/
public structure SyscallAbi.IsGeneric {R : Type} (abi : SyscallAbi R) (wordBits : Nat) : Prop where
  /-- `abi.canonical` is the kernel's generic syscall table -/
  canonical : abi.canonical = genericCanonical
  /-- `abi` passes arguments in six registers -/
  argCount : abi.argRegs.length = 6
  /-- machine words are at least 32 bits wide -/
  wordBitsGe : 32 ≤ wordBits

/-- A register bank and syscall argument words checked against a generic Linux syscall ABI. This is
data. -/
public structure SyscallAbi.GenericQuery (R : Type) (wordBits : Nat := 64) where
  /-- target system call ABI -/
  abi : SyscallAbi R
  /-- register values at the trap instruction -/
  regs : R → Option (BitVec wordBits)
  /-- syscall number and argument words expected by the model -/
  vals : List (BitVec wordBits)

/-- Registers ready for `svc` or `ecall`, under the kernel's generic numbering with six argument
registers, are ready for the kernel. -/
public theorem SyscallAbi.ready_of {R : Type} {wordBits : Nat}
    (query : SyscallAbi.GenericQuery R wordBits) (generic : query.abi.IsGeneric wordBits)
    (h :
      ∃ number rest native,
        query.vals = number :: rest ∧
          genericCanonical native = some number.toNat ∧
          query.regs query.abi.numberReg = some (BitVec.ofNat wordBits native) ∧
          linuxSyscallArity number.toNat = some rest.length ∧
          ∀ i (h : i < rest.length) (h' : i < query.abi.argRegs.length),
            query.regs query.abi.argRegs[i] = some rest[i]) :
    ∃ number rest, query.vals = number :: rest ∧ query.abi.Ready query.regs number rest := by
  obtain ⟨w, hSpec⟩ := genericReady_spec h
  have hlt32 : w.native < 2 ^ 32 := genericCanonical_lt hSpec.generic
  have hlt : w.native < 2 ^ wordBits :=
    Nat.lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) generic.wordBitsGe)
  have hRestLe : w.rest.length ≤ 6 := (linuxSyscallArity_bounds hSpec.arity).2
  have hArgCount := generic.argCount
  have hCanonEq : query.abi.canonical w.native = some w.number.toNat := by
    rw [generic.canonical]
    exact hSpec.generic
  exact
    ⟨w.number, w.rest, hSpec.valsEq, ⟨w.native, hlt, hCanonEq, hSpec.reg⟩, hSpec.arity, by omega,
      hSpec.args⟩

/-! ## Finite register numbering helpers -/

/-- Enumeration of a finite register type `R` by indices below `count` with left inverse `ofNum`.
This is a mix of data functions and proof-only laws. -/
public structure RegEnum (R : Type) where
  /-- number of architectural registers -/
  count : Nat
  /-- register index used by liveness and register allocation -/
  num : R → Nat
  /-- inverse mapping from indices to registers -/
  ofNum : Nat → R
  /-- `ofNum` inverts `num` on every register -/
  ofNum_num : ∀ r, ofNum (num r) = r
  /-- every register index lies below `count` -/
  num_lt : ∀ r, num r < count

/-- A register enumeration's numbering is injective. -/
public theorem RegEnum.inj {R : Type} (e : RegEnum R) {r1 r2 : R} (heq : e.num r1 = e.num r2) :
    r1 = r2 :=
  (e.ofNum_num r1).symm.trans ((congrArg e.ofNum heq).trans (e.ofNum_num r2))

/-- A Boolean predicate that holds on `e.ofNum 0` through `e.ofNum (e.count - 1)` holds for every
register. -/
public theorem RegEnum.all {R : Type} (e : RegEnum R) {pred : R → Bool}
    (allOk : (List.range e.count).all (fun i => pred (e.ofNum i)) = true) (r : R) :
    pred r = true := by
  rw [← e.ofNum_num r]
  exact List.all_eq_true.mp allOk (e.num r) (List.mem_range.mpr (e.num_lt r))

/-! ## Shared fixed-width ISA law builder -/

/-- Shared fixed-width 4-byte ISA interface connecting a `SelTarget` to `FixedAsm` fetching,
decoding, and single-step machine execution. This is a mix of data functions and proof-only
laws. -/
public structure FixedIsa (t : SelTarget) (M : Type) [Repr t.Instr] where
  /-- fixed-width assembler chosen for an instruction list -/
  asmOf : List t.Instr → FixedAsm t.Instr M
  /-- underlying machine environment holding executable code regions -/
  machEnv : t.Env → MachEnv
  /-- execution of a decoded machine instruction given the fallthrough address -/
  exec : t.Env → t.State → BitVec t.wordBits → M → Option t.State
  /-- four-byte encoder for machine instructions -/
  encode : M → Option (List UInt8)
  /-- every chosen assembler encodes machine instructions via `encode` -/
  asm_encode : ∀ instrs, (asmOf instrs).encode = encode
  /-- every chosen assembler satisfies `FixedAsm.Sound` -/
  asm_sound : ∀ instrs, (asmOf instrs).Sound
  /-- target assembly agrees with `asmOf` -/
  asm_eq : ∀ instrs, t.assemble instrs = (asmOf instrs).assemble instrs
  /-- target word width is 32 or 64 bits -/
  wordBits_eq : t.wordBits = 32 ∨ t.wordBits = 64
  /-- target placement supplies patched bytes placed in executable memory below `2^wordBits` -/
  placed_bytes :
    ∀ {env placement instrs asm mem},
      t.Placed env placement instrs asm mem →
        ∃ bytes,
          patchedBytes placement asm = some bytes ∧
            FixedAsm.BytesPlaced (machEnv env) mem placement.codeBase bytes ∧
            placement.codeBase + bytes.length < 2 ^ t.wordBits
  /-- fetching bytes that encode `machInstr` steps the machine via `exec` -/
  step_of_fetch :
    ∀ env state word machInstr,
      t.exitStatus state = none →
        (machEnv env).fetchBytes (t.mem state) (t.pc state) = some word →
        encode machInstr = some word →
        t.step env state = exec env state (t.pc state + BitVec.ofNat t.wordBits 4) machInstr
  /-- assembler label extraction matches `t.ctl` on label instructions -/
  label_of_ctl :
    ∀ instrs instr label, t.ctl instr = .label label → (asmOf instrs).label? instr = some label

namespace FixedIsa

variable {t : SelTarget} {M : Type} [Repr t.Instr]

/-- Assembled code together with its execution environment and placement. This is data. -/
public structure Code (t : SelTarget) where
  /-- target machine environment -/
  env : t.Env
  /-- linker placement of the code -/
  placement : Placement
  /-- selector instruction list -/
  instrs : List t.Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut

/-- Byte address of instruction `pc` of `code` at `t.wordBits`. -/
@[expose]
public def Code.addr (code : Code t) (pc : Nat) : BitVec t.wordBits :=
  SelTarget.codeAddr code.placement code.asm pc t.wordBits

/-- Byte address of sub-instruction `sub` of instruction `pc` of `code` at `t.wordBits`. -/
@[expose]
public def Code.addrAt (code : Code t) (pc sub : Nat) : BitVec t.wordBits :=
  BitVec.ofNat t.wordBits (code.placement.codeBase + (code.asm.offsets.getD pc 0 + 4 * sub))

/-- An execution site inside `code` at selector instruction `pc` and sub-instruction `sub`. This
is data. -/
public structure SubSite (t : SelTarget) where
  /-- placed code being executed -/
  code : Code t
  /-- current machine state -/
  state : t.State
  /-- selector instruction index -/
  pc : Nat
  /-- sub-instruction index within `instr`'s machine expansion -/
  sub : Nat
  /-- selector instruction at index `pc` -/
  instr : t.Instr

/-- Proof-only evidence that the machine is running at `site` inside placed code. -/
public structure At (site : SubSite t) : Prop where
  /-- the function is placed in `t.mem site.state` -/
  placed :
    t.Placed site.code.env site.code.placement site.code.instrs site.code.asm (t.mem site.state)
  /-- the machine is still running -/
  running : t.exitStatus site.state = none
  /-- `pc` points to sub-instruction `site.sub` of `site.pc` -/
  pcAt : t.pc site.state = site.code.addrAt site.pc site.sub
  /-- `site.code.instrs[site.pc]` is `site.instr` -/
  atPc : site.code.instrs[site.pc]? = some site.instr

/-- Target placement implies `FixedAsm.Placed` for `isa.asmOf instrs`. -/
public theorem placedFixed (isa : FixedIsa t M) {code : Code t} {mem : Memory}
    (placed : t.Placed code.env code.placement code.instrs code.asm mem) :
    (isa.asmOf code.instrs).Placed (isa.machEnv code.env) mem code.placement code.instrs code.asm :=
  let ⟨bytes, hpatch, hbp, _⟩ := isa.placed_bytes placed
  ⟨(isa.asm_eq code.instrs).symm.trans placed.assembled, bytes, hpatch, hbp⟩

/-- The first instruction of an accepted fixed-width function sits at offset zero. -/
public theorem offset_zero (isa : FixedIsa t M) {instrs : List t.Instr} {asm : AsmOut}
    (hasm : t.assemble instrs = .ok asm) : asm.offsets.getD 0 0 = 0 :=
  FixedAsm.offset_zero (by rwa [← isa.asm_eq])

/-- A call instruction whose assembler emits a relocation for its symbol has a resolved symbol
address in every patched placement. -/
public theorem call_symbol (isa : FixedIsa t M)
    (callReloc :
      ∀ instrs sym offset,
        ∃ reloc,
          (isa.asmOf instrs).relocAt (t.kit.call sym) offset = some reloc ∧ reloc.symbol = sym) :
    ∀ placement instrs asm bytes (idx : Nat) sym,
      t.assemble instrs = .ok asm →
        patchedBytes placement asm = some bytes →
        instrs[idx]? = some (t.kit.call sym) → ∃ addr, placement.symbolAddr sym = some addr := by
  intro placement instrs asm bytes idx sym hasm hpatch hget
  obtain ⟨reloc, hrel, hsym⟩ := callReloc instrs sym (asm.offsets.getD idx 0)
  rw [← hsym]
  exact
    FixedAsm.reloc_symbol (isa.asm_sound instrs) ⟨instrs, asm, by rwa [← isa.asm_eq]⟩
      ⟨placement, bytes, hpatch⟩ ⟨idx, t.kit.call sym, reloc, hget, hrel⟩

/-- The label found by `t.labelIndex` resolves to its instruction's offset in `asm.labels`. -/
public theorem label_offset (isa : FixedIsa t M) {instrs : List t.Instr} {asm : AsmOut}
    {label idx : Nat} (hasm : t.assemble instrs = .ok asm)
    (hidx : t.labelIndex instrs label = some idx) :
    findLabelOffset asm.labels label = .ok (asm.offsets.getD idx 0) := by
  obtain ⟨instr, hget, hctl⟩ := SelTarget.labelIndex_ctl hidx
  exact
    FixedAsm.label_offset ⟨instrs, asm, by rwa [← isa.asm_eq]⟩ ⟨idx, instr, hget⟩
      (isa.label_of_ctl instrs instr label hctl)

/-- The end address of instruction `site.pc` in a placed function stays below `2^t.wordBits`. -/
private theorem placed_offset_lt (isa : FixedIsa t M) {site : SubSite t}
    (placed :
      t.Placed site.code.env site.code.placement site.code.instrs site.code.asm (t.mem site.state))
    (hget : site.code.instrs[site.pc]? = some site.instr) :
    site.code.placement.codeBase +
        (site.code.asm.offsets.getD site.pc 0 + (isa.asmOf site.code.instrs).size site.instr) <
      2 ^ t.wordBits := by
  obtain ⟨bytes, hpatch, hRest⟩ := isa.placed_bytes placed
  have hnoWrap := hRest.2
  have hsound := isa.asm_sound site.code.instrs
  have hasm : (isa.asmOf site.code.instrs).assemble site.code.instrs = .ok site.code.asm := by
    rw [← isa.asm_eq]
    exact placed.assembled
  have hplen := (FixedAsm.patched_of_ok hsound ⟨_, _, hasm⟩ ⟨_, _, hpatch⟩).1
  have hAsmSpec := FixedAsm.assembled_spec hasm
  have hlen := (hAsmSpec.soundPart hsound).1
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  have htake :
    site.code.asm.offsets.getD site.pc 0 + (isa.asmOf site.code.instrs).size site.instr ≤
      site.code.asm.bytes.length := by
    rw [hAsmSpec.offsets, FixedAsm.offsets_getD _ site.code.instrs 0 site.pc (Nat.le_of_lt hlt),
      Nat.zero_add, hlen]
    have hsplit := List.take_append_drop (site.pc + 1) site.code.instrs
    have hsum :
      ((site.code.instrs.take (site.pc + 1)).map (isa.asmOf site.code.instrs).size).sum ≤
        (site.code.instrs.map (isa.asmOf site.code.instrs).size).sum := by
      have heq := congrArg (fun l => (l.map (isa.asmOf site.code.instrs).size).sum) hsplit
      simp only [List.map_append, List.sum_append] at heq
      omega
    rw [List.take_add_one, hget] at hsum
    simpa using hsum
  rw [← hplen] at htake
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left htake _) hnoWrap

/-- At sub-instruction `site.sub` of a relocation-free instruction, the machine steps by executing
`machs[site.sub]`. -/
public theorem step_sub (isa : FixedIsa t M) {site : SubSite t} {machs : List M} (at_ : At site) :
    (isa.asmOf site.code.instrs).machInstrsAt site.code.asm.labels site.instr
          (site.code.asm.offsets.getD site.pc 0) =
        .ok machs →
      (isa.asmOf site.code.instrs).relocAt site.instr (site.code.asm.offsets.getD site.pc 0) =
        none →
      ∀ (subLt : site.sub < machs.length),
        t.step site.code.env site.state =
          isa.exec site.code.env site.state (t.pc site.state + BitVec.ofNat t.wordBits 4)
            (machs[site.sub]'subLt) := by
  intro machEq noReloc subLt
  have fixed := isa.placedFixed at_.placed
  have hsound := isa.asm_sound site.code.instrs
  obtain ⟨_, hmach', hfetch⟩ :=
    fixed.fetch_plain (ctx :=
      ⟨isa.machEnv site.code.env, t.mem site.state, site.code.placement, site.code.instrs,
        site.code.asm⟩)
      hsound ⟨site.pc, site.instr, at_.atPc, noReloc⟩
  cases machEq.symm.trans hmach'
  obtain ⟨word, henc, hf⟩ := hfetch site.sub subLt
  have hlt := isa.placed_offset_lt at_.placed at_.atPc
  have hsize :=
    hsound.machInstrs_size site.code.asm.labels site.instr (site.code.asm.offsets.getD site.pc 0)
      machs machEq
  have h4 : 4 * (site.sub + 1) ≤ (isa.asmOf site.code.instrs).size site.instr := by
    rw [← hsize]
    exact Nat.mul_le_mul_left 4 subLt
  have hfetch' :
    (isa.machEnv site.code.env).fetchBytes (t.mem site.state) (t.pc site.state) = some word := by
    rw [at_.pcAt, Code.addrAt, fetchBytes_ofNat_eq_64 isa.wordBits_eq (by omega)]
    exact hf
  rw [isa.asm_encode] at henc
  exact isa.step_of_fetch site.code.env site.state word _ at_.running hfetch' henc

/-- Evidence that a placed function is positioned at a zero-size label instruction. This is
proof-only evidence. -/
public structure LabelAt (isa : FixedIsa t M) (code : Code t) (state : t.State) (pc : Nat)
    (instr : t.Instr) : Prop where
  /-- the function is placed in `t.mem state` -/
  placed : t.Placed code.env code.placement code.instrs code.asm (t.mem state)
  /-- `pc` points to instruction `pc` of `code` -/
  pcAt : t.pc state = code.addr pc
  /-- `code.instrs[pc]` is `instr` -/
  get : code.instrs[pc]? = some instr
  /-- `instr` occupies zero bytes -/
  sizeZero : (isa.asmOf code.instrs).size instr = 0

/-- A zero-size label instruction leaves `code.addr (pc + 1)` equal to `t.pc state`. -/
public theorem step_label_addr (isa : FixedIsa t M) {code : Code t} {state : t.State} {pc : Nat}
    {instr : t.Instr} (at_ : LabelAt isa code state pc instr) :
    code.addr (pc + 1) = t.pc state := by
  have hsucc :=
    FixedAsm.codeAddr_succ_w (wordBits := t.wordBits) ⟨_, _, (isa.placedFixed at_.placed).assembled⟩
      ⟨pc, instr, at_.get⟩ code.placement
  rw [Code.addr, hsucc, at_.sizeZero, BitVec.add_zero]
  exact at_.pcAt.symm

/-- At a single-word relocation-free instruction (`site.sub = 0`), the machine steps by executing
`machInstr` with fallthrough address `site.code.addr (site.pc + 1)`. -/
public theorem step_single (isa : FixedIsa t M) {site : SubSite t} {machInstr : M} (at_ : At site) :
    site.sub = 0 →
      (isa.asmOf site.code.instrs).machInstrsAt site.code.asm.labels site.instr
          (site.code.asm.offsets.getD site.pc 0) =
        .ok [machInstr] →
      (isa.asmOf site.code.instrs).relocAt site.instr (site.code.asm.offsets.getD site.pc 0) =
        none →
      t.step site.code.env site.state =
        isa.exec site.code.env site.state (site.code.addr (site.pc + 1)) machInstr := by
  intro hsub machEq noReloc
  have fixed := isa.placedFixed at_.placed
  have hsound := isa.asm_sound site.code.instrs
  have hsize :=
    hsound.machInstrs_size site.code.asm.labels site.instr (site.code.asm.offsets.getD site.pc 0)
      [machInstr] machEq
  have hstep := isa.step_sub at_ machEq noReloc (by simp [hsub])
  have hpc0 : t.pc site.state = site.code.addr site.pc := by
    simpa [Code.addrAt, Code.addr, SelTarget.codeAddr, hsub] using at_.pcAt
  have hnext : t.pc site.state + BitVec.ofNat t.wordBits 4 = site.code.addr (site.pc + 1) := by
    rw [hpc0, Code.addr, Code.addr,
      FixedAsm.codeAddr_succ_w ⟨_, _, fixed.assembled⟩ ⟨site.pc, site.instr, at_.atPc⟩, ← hsize]
    rfl
  simpa [hnext, hsub] using hstep

/-- At an instruction carrying a four-byte relocation whose patched field encodes `machInstr`, the
machine steps by executing `machInstr` with fallthrough address `site.code.addr (site.pc + 1)`. -/
public theorem step_reloc (isa : FixedIsa t M) {site : SubSite t} {reloc : AsmReloc} {callee : Nat}
    {machInstr : M} (at_ : At site) :
    site.sub = 0 →
      (isa.asmOf site.code.instrs).relocAt site.instr (site.code.asm.offsets.getD site.pc 0) =
        some reloc →
      site.code.placement.symbolAddr reloc.symbol = some callee →
      (∀ field,
        Linker.relocField
              { kind := reloc.kind, target := callee,
                place := site.code.placement.codeBase + reloc.offset, addend := reloc.addend }
              true =
            .ok field →
          isa.encode machInstr = some field) →
      t.step site.code.env site.state =
        isa.exec site.code.env site.state (site.code.addr (site.pc + 1)) machInstr := by
  intro hsub relocAt symAddr fieldEncode
  have fixed := isa.placedFixed at_.placed
  have hsound := isa.asm_sound site.code.instrs
  obtain ⟨field, hfr⟩ :=
    fixed.fetch_reloc (ctx :=
      ⟨isa.machEnv site.code.env, t.mem site.state, site.code.placement, site.code.instrs,
        site.code.asm⟩)
      hsound ⟨site.pc, site.instr, reloc, at_.atPc, relocAt⟩
  obtain ⟨addr, haddr, hok⟩ := hfr.patched
  cases symAddr.symm.trans haddr
  have hrelSpec := hsound.reloc_spec relocAt
  have hlt := isa.placed_offset_lt at_.placed at_.atPc
  have hltSite :
    site.code.placement.codeBase + site.code.asm.offsets.getD site.pc 0 < 2 ^ t.wordBits := by
    have hSize := hrelSpec.sizeEq
    omega
  have hpc0 : t.pc site.state = site.code.addr site.pc := by
    simpa [Code.addrAt, Code.addr, SelTarget.codeAddr, hsub] using at_.pcAt
  have hfetch' :
    (isa.machEnv site.code.env).fetchBytes (t.mem site.state) (t.pc site.state) = some field := by
    rw [hpc0, Code.addr, SelTarget.codeAddr, fetchBytes_ofNat_eq_64 isa.wordBits_eq hltSite]
    exact hfr.fetched
  have hSizeEq : (isa.asmOf site.code.instrs).size site.instr = 4 := hrelSpec.sizeEq
  have hnext : t.pc site.state + BitVec.ofNat t.wordBits 4 = site.code.addr (site.pc + 1) := by
    rw [hpc0, Code.addr, Code.addr,
      FixedAsm.codeAddr_succ_w ⟨_, _, fixed.assembled⟩ ⟨site.pc, site.instr, at_.atPc⟩, hSizeEq]
  rw [← hnext]
  exact
    isa.step_of_fetch site.code.env site.state field machInstr at_.running hfetch'
      (fieldEncode field hok)

end FixedIsa

/-! ## Shared C-call step builder -/

/-- Argument words placed by `ArgsAt` in `argRegs` and on the stack match the register and stack
`mapM` reads of a fixed-width target's `callC`. -/
public theorem callC_args_at {t : SelTarget} {isHidden : Bool} {state : t.State}
    {sp : BitVec t.wordBits} {args : List (BitVec t.wordBits)}
    (hargs : t.ArgsAt isHidden state sp args) :
    ∀ {argRegs : List t.Reg} {readStack : Nat → Option (BitVec t.wordBits)},
      t.kit.conv.argRegs isHidden = argRegs →
        (∀ j, readStack j = t.wordAt state sp (t.wordBytes * j)) →
        (argRegs.take args.length).mapM (t.regs state) = some (args.take argRegs.length) ∧
          (List.range (args.length - argRegs.length)).mapM readStack =
            some (args.drop argRegs.length) := by
  intro argRegs readStack hregs hstk
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simp only [List.getElem_take]
          have h1 : j < (t.kit.conv.argRegs isHidden).length := by
            simp [hregs] at h ⊢
            omega
          have h2 : j < args.length := by
            simp at h'
            omega
          simpa [hregs] using hargs.regArgs j h1 h2⟩,
      mapM_some_iff.mpr
        ⟨by simp, fun j _ h' => by
          simp only [List.getElem_range, List.getElem_drop, hstk]
          have hlt : argRegs.length + j < args.length := by
            simp at h'
            omega
          have hge : (t.kit.conv.argRegs isHidden).length ≤ argRegs.length + j := by
            rw [hregs]
            exact Nat.le_add_right _ _
          have hs := hargs.stackArgs (argRegs.length + j) hlt hge
          rwa [hregs, Nat.add_sub_cancel_left] at hs⟩⟩

/-- Shared C-call model for a fixed-width target whose call pushes no return address onto the stack
and returns through a single `returned` state transformer. This is a mix of data functions and
proof-only laws. -/
public structure FixedCCall (t : SelTarget) where
  /-- calls push zero return-address bytes onto the stack -/
  noRet : t.retBytes = 0
  /-- C entry table lookup at `addr` -/
  cEntryAt : t.Env → Nat → Option CEntry
  /-- `t.cCall` agrees with `cEntryAt` followed by `cCallMeaning` -/
  cCall_eq : ∀ env addr, t.cCall env addr = (cEntryAt env addr).map (cCallMeaning (t.oracle env))
  /-- `t.cHiddenAt` agrees with `CEntry.hiddenResult` from `cEntryAt` -/
  cHiddenAt_eq :
    ∀ env addr,
      t.cHiddenAt env addr =
        match cEntryAt env addr with
        | some entry => entry.hiddenResult
        | none => false
  /-- machine state produced when a C call returns `outcome` to `nextPc` -/
  returned : t.State → CallOutcome t.wordBits → BitVec t.wordBits → t.State
  /-- `returned` sets `pc` to `nextPc` -/
  returned_pc : ∀ state outcome nextPc, t.pc (returned state outcome nextPc) = nextPc
  /-- `returned` preserves `exitStatus` -/
  returned_exitStatus :
    ∀ state outcome nextPc, t.exitStatus (returned state outcome nextPc) = t.exitStatus state
  /-- `returned` preserves `sp` -/
  returned_sp :
    ∀ state outcome nextPc, t.regs (returned state outcome nextPc) t.sp = t.regs state t.sp
  /-- `returned` preserves every kept register -/
  returned_kept :
    ∀ state outcome nextPc,
      ∀ r ∈ t.keptRegs, t.regs (returned state outcome nextPc) r = t.regs state r
  /-- `returned` installs `outcome.world` -/
  returned_world : ∀ state outcome nextPc, t.world (returned state outcome nextPc) = outcome.world
  /-- `returned` installs `outcome.mem` -/
  returned_mem : ∀ state outcome nextPc, t.mem (returned state outcome nextPc) = outcome.mem
  /-- `returned` leaves no byte undefined -/
  returned_undef : ∀ state outcome nextPc a, t.undef (returned state outcome nextPc) a = false
  /-- `returned` places result words into the result registers -/
  returned_results :
    ∀ state outcome nextPc i (h : i < outcome.results.length) (h' : i < t.kit.conv.results.length),
      t.regs (returned state outcome nextPc) t.kit.conv.results[i] = some outcome.results[i]

/-! ## Shared fixed-width control-transfer, syscall, and pattern builder -/

/-- Post-step state invariant required by `SelTarget.Patterns.ret_step`. -/
public abbrev RetPost (t : SelTarget) (state : t.State) (retAddr sp : BitVec t.wordBits)
    (next : t.State) : Prop :=
  t.pc next = retAddr ∧
    t.regs next t.sp = some (sp + BitVec.ofNat t.wordBits t.retBytes) ∧
    (∀ r, r ≠ t.sp → t.regs next r = t.regs state r) ∧
    t.mem next = t.mem state ∧
    t.undef next = t.undef state ∧ t.world next = t.world state ∧ t.exitStatus next = none

/-- Post-step state invariant required by `SelTarget.Patterns.call_step`. -/
public abbrev CallPost (t : SelTarget) (state : t.State) (callee : Nat)
    (sp nextPc : BitVec t.wordBits) (next : t.State) : Prop :=
  t.pc next = BitVec.ofNat t.wordBits callee ∧
    t.regs next t.sp = some (sp - BitVec.ofNat t.wordBits t.retBytes) ∧
    t.retAt next nextPc ∧
    (∀ hiddenResult r,
      r ∈ t.kit.conv.argRegs hiddenResult ∨ r ∈ t.keptRegs → t.regs next r = t.regs state r) ∧
    (∀ a,
      inRange (sp.toNat - t.retBytes) t.retBytes a = false →
        (t.mem next).bytes a = (t.mem state).bytes a) ∧
    (t.mem next).regions = (t.mem state).regions ∧
    (∀ a, t.undef next a = false) ∧ t.world next = t.world state ∧ t.exitStatus next = none

/-- Named proof-only post-step state invariant for a non-C call, unpacking to `CallPost`. -/
public structure CallStepOut (t : SelTarget) (state : t.State) (callee : Nat)
    (sp nextPc : BitVec t.wordBits) (next : t.State) : Prop where
  /-- `pc` points to `callee` -/
  pc : t.pc next = BitVec.ofNat t.wordBits callee
  /-- `sp` decreases by `t.retBytes` -/
  spAt : t.regs next t.sp = some (sp - BitVec.ofNat t.wordBits t.retBytes)
  /-- the return address `nextPc` is installed -/
  retAt : t.retAt next nextPc
  /-- argument and kept registers are preserved -/
  keptRegs :
    ∀ hiddenResult r,
      r ∈ t.kit.conv.argRegs hiddenResult ∨ r ∈ t.keptRegs → t.regs next r = t.regs state r
  /-- memory bytes outside the return-address slot are unchanged -/
  memBytes :
    ∀ a,
      inRange (sp.toNat - t.retBytes) t.retBytes a = false →
        (t.mem next).bytes a = (t.mem state).bytes a
  /-- memory regions are unchanged -/
  memRegions : (t.mem next).regions = (t.mem state).regions
  /-- no byte is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- world events are unchanged -/
  world : t.world next = t.world state
  /-- the process remains running -/
  running : t.exitStatus next = none

/-- Unpacks `CallStepOut` into `CallPost`. -/
public theorem CallStepOut.toPost {t : SelTarget} {state : t.State} {callee : Nat}
    {sp nextPc : BitVec t.wordBits} {next : t.State}
    (out : CallStepOut t state callee sp nextPc next) : CallPost t state callee sp nextPc next :=
  ⟨out.pc, out.spAt, out.retAt, out.keptRegs, out.memBytes, out.memRegions, out.defined, out.world,
    out.running⟩

/-- Post-`trapPost` state invariant required by `SelTarget.Patterns.trap_step`. -/
public abbrev TrapContPost (t : SelTarget) (state : t.State) (outcome : CallOutcome t.wordBits)
    (final : t.State) : Prop :=
  t.regs final t.kit.resultScratch = outcome.results.head? ∧
    (∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs final r = t.regs state r) ∧
    (∀ r, (t.regs state r).isSome → (t.regs final r).isSome) ∧
    t.mem final = outcome.mem ∧
    (∀ a, t.undef final a = false) ∧ t.world final = outcome.world ∧ t.exitStatus final = none

/-- Named proof-only post-`trapPost` state invariant, unpacking to `TrapContPost`. -/
public structure TrapContOut (t : SelTarget) (state : t.State) (outcome : CallOutcome t.wordBits)
    (final : t.State) : Prop where
  /-- `resultScratch` holds the syscall result word -/
  result : t.regs final t.kit.resultScratch = outcome.results.head?
  /-- registers outside `saveOrder` and `scratch` are preserved -/
  keptRegs : ∀ r, r ∉ t.kit.saveOrder → r ∉ t.kit.conv.scratch → t.regs final r = t.regs state r
  /-- every previously defined register stays defined -/
  definedRegs : ∀ r, (t.regs state r).isSome → (t.regs final r).isSome
  /-- memory equals `outcome.mem` -/
  mem : t.mem final = outcome.mem
  /-- no byte is undefined -/
  defined : ∀ a, t.undef final a = false
  /-- world equals `outcome.world` -/
  world : t.world final = outcome.world
  /-- the process remains running -/
  running : t.exitStatus final = none

/-- Unpacks `TrapContOut` into `TrapContPost`. -/
public theorem TrapContOut.toPost {t : SelTarget} {state : t.State}
    {outcome : CallOutcome t.wordBits} {final : t.State} (out : TrapContOut t state outcome final) :
    TrapContPost t state outcome final :=
  ⟨out.result, out.keptRegs, out.definedRegs, out.mem, out.defined, out.world, out.running⟩

/-- Post-trap state invariant required by `SelTarget.Patterns.trap_step`. -/
public abbrev TrapNextPost (t : SelTarget) (state : t.State) (vals : List (BitVec t.wordBits))
    (outcome : CallOutcome t.wordBits) (nextPc : BitVec t.wordBits) (next : t.State) : Prop :=
  t.regs next t.sp = t.regs state t.sp ∧
    t.world next = outcome.world ∧
    (linuxSyscallExits (vals.headD 0).toNat = true → (t.exitStatus next).isSome) ∧
    (linuxSyscallExits (vals.headD 0).toNat = false →
      t.exitStatus next = none ∧
        t.pc next = nextPc ∧
        ∃ final, t.Straight t.kit.trapPost next final ∧ TrapContPost t state outcome final)

/-- Named state fields preserved or installed by `FixedSteps.afterTrap`. This is proof-only
evidence. -/
public structure AfterTrapFields (t : SelTarget) (state : t.State)
    (effect : SyscallEffect t.wordBits) (nextPc : BitVec t.wordBits) (after : t.State) : Prop where
  /-- `sp` is preserved -/
  sp : t.regs after t.sp = t.regs state t.sp
  /-- world becomes `effect.world` -/
  world : t.world after = effect.world
  /-- exit status becomes `effect.exitStatus` -/
  exitStatus : t.exitStatus after = effect.exitStatus
  /-- `pc` advances to `nextPc` -/
  pc : t.pc after = nextPc

/-- Data parameters shared by non-C and C-call machine execution steps. This is data. -/
public structure CallExecSite (t : SelTarget) where
  /-- target environment -/
  env : t.Env
  /-- machine state before the call -/
  state : t.State
  /-- fallthrough return address -/
  nextPc : BitVec t.wordBits
  /-- callee address -/
  callee : Nat
  /-- signed relative displacement from `pc` to `callee` -/
  delta : Int
  /-- stack pointer value -/
  sp : BitVec t.wordBits

/-- Preconditions for executing a non-C relative call at `site`. This is proof-only evidence. -/
public structure NonCExecReady {t : SelTarget} (cc : FixedCCall t) (site : CallExecSite t) :
    Prop where
  /-- `pc + delta` lands on `callee` -/
  target :
    t.pc site.state + BitVec.ofInt t.wordBits site.delta = BitVec.ofNat t.wordBits site.callee
  /-- `nextPc` is 4-byte aligned -/
  nextAligned : site.nextPc.toNat % 4 = 0
  /-- `callee` is not a C entry -/
  noC : cc.cEntryAt site.env site.callee = none
  /-- the process is running -/
  running : t.exitStatus site.state = none
  /-- `sp` holds `site.sp` -/
  spAt : t.regs site.state t.sp = some site.sp

/-- C-call descriptor and arguments paired with a `CallExecSite`. This is data. -/
public structure CExecArgs (t : SelTarget) where
  /-- whether the C entry returns through a hidden pointer -/
  isHidden : Bool
  /-- C entry descriptor at `callee` -/
  entry : CEntry
  /-- argument words passed to `entry` -/
  args : List (BitVec t.wordBits)
  /-- C-call outcome on machine memory -/
  machOut : CallOutcome t.wordBits

/-- Preconditions for executing a relative call toward a C entry at `site` with `c`. This is
proof-only evidence. -/
public structure CExecReady {t : SelTarget} (cc : FixedCCall t) (site : CallExecSite t)
    (c : CExecArgs t) : Prop where
  /-- `pc + delta` lands on `callee` -/
  target :
    t.pc site.state + BitVec.ofInt t.wordBits site.delta = BitVec.ofNat t.wordBits site.callee
  /-- `callee` resolves to `c.entry` -/
  entryAt : cc.cEntryAt site.env site.callee = some c.entry
  /-- `c.entry.hiddenResult` matches `c.isHidden` -/
  hiddenEq : c.entry.hiddenResult = c.isHidden
  /-- argument count matches `c.entry.arity` -/
  arity : c.args.length = c.entry.arity
  /-- `sp` holds `site.sp` -/
  spAt : t.regs site.state t.sp = some site.sp
  /-- `sp` is 16-byte aligned -/
  aligned : site.sp.toNat % 16 = 0
  /-- arguments lie in ABI registers and stack slots -/
  argsAt : t.ArgsAt c.isHidden site.state site.sp c.args
  /-- `cCallMeaning` evaluates to `c.machOut` on machine memory -/
  meaning :
    cCallMeaning (t.oracle site.env) c.entry (t.world site.state) c.args (t.mem site.state) =
      some c.machOut

/-- Unified return, call, C-call, and Linux generic-syscall stepping laws for a fixed-width ISA
with zero stack return bytes. This is a mix of data and proof-only laws. -/
public structure FixedSteps {t : SelTarget} {M : Type} [Repr t.Instr] (isa : FixedIsa t M) where
  /-- machine laws for `t` -/
  laws : t.Laws
  /-- shared C-call return model for `t` -/
  cc : FixedCCall t
  /-- hidden-result C calls use a dedicated convention on `t` -/
  hasHiddenArgs : t.kit.conv.hiddenArgs.isSome = true
  /-- machine instruction emitted for `t.kit.ret` -/
  retMach : M
  /-- `t.kit.ret` assembles to `[retMach]` with no relocation -/
  ret_asm :
    ∀ instrs labels offset,
      (isa.asmOf instrs).machInstrsAt labels t.kit.ret offset = .ok [retMach] ∧
        (isa.asmOf instrs).relocAt t.kit.ret offset = none
  /-- executing `retMach` with `t.retAt state retAddr` updates only `pc` to `retAddr` -/
  exec_ret :
    ∀ env state nextPc retAddr,
      t.retAt state retAddr → isa.exec env state nextPc retMach = some (t.withPc state retAddr)
  /-- linker relocation kind emitted for `t.kit.call sym` -/
  relocKind : Obj.RelocKind
  /-- relative call machine instruction for signed byte displacement `delta` -/
  callMach : Int → M
  /-- `t.kit.call sym` emits a single relocation of `relocKind` with zero addend -/
  call_reloc :
    ∀ instrs sym offset,
      (isa.asmOf instrs).relocAt (t.kit.call sym) offset = some ⟨offset, sym, relocKind, 0⟩
  /-- the patched linker field encodes `callMach (callee - place)` -/
  reloc_field :
    ∀ callee place field,
      Linker.relocField { kind := relocKind, target := callee, place, addend := 0 } true =
          .ok field →
        isa.encode (callMach ((callee : Int) - place)) = some field
  /-- executing `callMach` toward a non-C callee jumps to `callee` and satisfies `CallStepOut` -/
  exec_nonC :
    ∀ (site : CallExecSite t),
      NonCExecReady cc site →
        ∃ next,
          isa.exec site.env site.state site.nextPc (callMach site.delta) = some next ∧
            CallStepOut t site.state site.callee site.sp site.nextPc next
  /-- executing `callMach` toward a C entry evaluates `cCallMeaning` and returns via
  `cc.returned` -/
  exec_c :
    ∀ (site : CallExecSite t) (c : CExecArgs t),
      CExecReady cc site c →
        isa.exec site.env site.state site.nextPc (callMach site.delta) =
          some
            (cc.returned site.state
              (if c.isHidden then { c.machOut with results := [] } else c.machOut) site.nextPc)
  /-- Linux syscall ABI for `t` -/
  abi : SyscallAbi t.Reg
  /-- the ABI uses Linux's generic syscall table with six argument registers -/
  isGeneric : abi.IsGeneric t.wordBits
  /-- machine instruction emitted for `t.kit.trap` -/
  trapMach : M
  /-- state produced after `abi.perform` returns `effect` with fallthrough `nextPc` -/
  afterTrap : t.State → SyscallEffect t.wordBits → BitVec t.wordBits → t.State
  /-- `t.kit.trap` assembles to `[trapMach]` with no relocation -/
  trap_asm :
    ∀ instrs labels offset,
      (isa.asmOf instrs).machInstrsAt labels t.kit.trap offset = .ok [trapMach] ∧
        (isa.asmOf instrs).relocAt t.kit.trap offset = none
  /-- `t.trapReady` matches `FixedTrapReady` for `abi` -/
  trapReady_eq :
    ∀ state vals, t.trapReady state vals → t.FixedTrapReady abi.argRegs abi.numberReg state vals
  /-- executing `trapMach` runs `abi.perform` and builds `afterTrap` -/
  exec_trap :
    ∀ env state nextPc effect,
      abi.perform (t.syscalls env) (t.oracle env)
            { regs := t.regs state, mem := t.mem state, world := t.world state } =
          some effect →
        isa.exec env state nextPc trapMach = some (afterTrap state effect nextPc)
  /-- `afterTrap` preserves `sp` and installs `effect.world`, `effect.exitStatus`, and `nextPc` -/
  afterTrap_fields :
    ∀ state effect nextPc, AfterTrapFields t state effect nextPc (afterTrap state effect nextPc)
  /-- single plain instruction copying the syscall result into `t.kit.resultScratch` -/
  trapPostInstr : t.Instr
  /-- `t.kit.trapPost` is `[trapPostInstr]` and `trapPostInstr` is plain -/
  trapPost_ok : t.kit.trapPost = [trapPostInstr] ∧ t.ctl trapPostInstr = .plain
  /-- executing `trapPostInstr` after a non-exiting syscall satisfies `TrapContOut` -/
  trapPost_exec :
    ∀ state (outcome : CallOutcome t.wordBits) nextPc,
      outcome.results = [outcome.results.headD 0] →
        let after :=
          afterTrap state ⟨outcome.results.headD 0, outcome.mem, outcome.world, none⟩ nextPc
        ∃ final,
          t.exec after trapPostInstr = some final ∧
            t.regs final t.sp = t.regs after t.sp ∧ TrapContOut t state outcome final

namespace FixedSteps

variable {t : SelTarget} {M : Type} [Repr t.Instr] {isa : FixedIsa t M}

/-- Helper factoring the common `step_reloc` displacement step for `FixedSteps`. -/
private theorem step_callMach (s : FixedSteps isa) :
    ∀ {code : FixedIsa.Code t} {state : t.State} {idx : Nat} {sym : String} {callee : Nat},
      FixedIsa.At (site := ⟨code, state, idx, 0, t.kit.call sym⟩) →
        code.placement.symbolAddr sym = some callee →
          let place := code.placement.codeBase + code.asm.offsets.getD idx 0
          t.step code.env state =
              isa.exec code.env state (code.addr (idx + 1)) (s.callMach ((callee : Int) - place)) ∧
            t.pc state + BitVec.ofInt t.wordBits ((callee : Int) - place) =
              BitVec.ofNat t.wordBits callee := by
  intro code state idx sym callee at_ hsym
  have hstep :=
    isa.step_reloc (reloc := ⟨code.asm.offsets.getD idx 0, sym, s.relocKind, 0⟩) (callee := callee)
      (machInstr :=
      s.callMach
        ((callee : Int) - ((code.placement.codeBase + code.asm.offsets.getD idx 0 : Nat) : Int)))
      at_ rfl (s.call_reloc code.instrs sym _) hsym fun field hok =>
      s.reloc_field callee _ field hok
  have hpc0 :
    t.pc state =
      BitVec.ofNat t.wordBits (code.placement.codeBase + code.asm.offsets.getD idx 0) := by
    simpa [FixedIsa.Code.addrAt] using at_.pcAt
  exact
    ⟨hstep, by
      rw [hpc0]
      simpa using
        ofNat_add_ofInt_sub_w t.wordBits 0 (code.placement.codeBase + code.asm.offsets.getD idx 0)
          callee⟩

/-- The next instruction address after a placed call instruction is 4-byte aligned. -/
private theorem nextPc_aligned (isa : FixedIsa t M) {code : FixedIsa.Code t} {mem : Memory}
    (placed : t.Placed code.env code.placement code.instrs code.asm mem) (idx : Nat) :
    (code.addr (idx + 1)).toNat % 4 = 0 := by
  obtain ⟨_, _, hbpRest⟩ := isa.placed_bytes placed
  have hcodeAlign : code.placement.codeBase % 4 = 0 := hbpRest.1.aligned
  have hasm : (isa.asmOf code.instrs).assemble code.instrs = .ok code.asm :=
    (isa.asm_eq code.instrs).symm.trans placed.assembled
  have hoffMod : code.asm.offsets.getD (idx + 1) 0 % 4 = 0 :=
    FixedAsm.offset_mod (isa.asm_sound code.instrs) ⟨code.instrs, code.asm, hasm⟩ (idx + 1)
  have hdvd : 2 ^ 2 ∣ 2 ^ t.wordBits :=
    Nat.pow_dvd_pow 2 (by rcases isa.wordBits_eq with hw | hw <;> omega)
  rw [FixedIsa.Code.addr, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- Bundled call-site data for a placed C-call step. This is data. -/
private structure CCallSite (t : SelTarget) where
  /-- placed code context -/
  code : FixedIsa.Code t
  /-- machine state at the call -/
  state : t.State
  /-- instruction index of the call -/
  idx : Nat
  /-- called symbol name -/
  sym : String
  /-- resolved callee address -/
  callee : Nat
  /-- stack pointer value -/
  sp : BitVec t.wordBits
  /-- whether the C entry returns through a hidden pointer -/
  isHidden : Bool
  /-- C entry meaning at `callee` -/
  meaning : World → List (BitVec t.wordBits) → Memory → Option (CallOutcome t.wordBits)
  /-- argument words passed to the C entry -/
  args : List (BitVec t.wordBits)
  /-- Lin's memory view at the call -/
  linMem : Memory
  /-- bytes hidden from Lin -/
  hidden : Nat → Bool
  /-- outcome produced on Lin's memory view -/
  outcome : CallOutcome t.wordBits

/-- Preconditions for stepping a placed C call at `c`. This is proof-only evidence. -/
private structure CCallReady {t : SelTarget} (c : CCallSite t) : Prop where
  /-- placed code positioned at `t.kit.call c.sym` -/
  at_ : FixedIsa.At (site := ⟨c.code, c.state, c.idx, 0, t.kit.call c.sym⟩)
  /-- `c.sym` resolves to `c.callee` -/
  symAddr : c.code.placement.symbolAddr c.sym = some c.callee
  /-- `c.callee` is a C entry with meaning `c.meaning` -/
  isC : t.cCall c.code.env c.callee = some c.meaning
  /-- hidden-result flag agrees with `c.isHidden` -/
  hiddenEq : t.cHiddenAt c.code.env c.callee = c.isHidden
  /-- `sp` holds `c.sp` -/
  spAt : t.regs c.state t.sp = some c.sp
  /-- `sp` is 16-byte aligned -/
  aligned : c.sp.toNat % 16 = 0
  /-- arguments lie in ABI registers and stack slots -/
  argsAt : t.ArgsAt c.isHidden c.state c.sp c.args
  /-- Lin's memory views machine memory modulo hidden and return bytes -/
  view :
    MemView c.linMem (t.mem c.state)
      (fun a => c.hidden a || inRange (c.sp.toNat - t.retBytes) t.retBytes a)
  /-- `c.meaning` produces `c.outcome` on `c.linMem` -/
  meaningOk : c.meaning (t.world c.state) c.args c.linMem = some c.outcome

/-- Bundled C-call stepping core theorem for `FixedSteps`. -/
private theorem ccall_step_at (s : FixedSteps isa) (c : CCallSite t) (ready : CCallReady c) :
    ∃ next,
      t.step c.code.env c.state = some next ∧
        t.ExitOk c.state (c.sp - BitVec.ofNat t.wordBits t.retBytes) (c.code.addr (c.idx + 1))
          t.retBytes c.hidden (if c.isHidden then { c.outcome with results := [] } else c.outcome)
          next := by
  obtain ⟨hstep, htarget⟩ := s.step_callMach ready.at_ ready.symAddr
  have hisC := ready.isC
  rw [s.cc.cCall_eq, Option.map_eq_some_iff] at hisC
  obtain ⟨entry, hentry, hmeaningEq⟩ := hisC
  have hmeaning :
    cCallMeaning (t.oracle c.code.env) entry (t.world c.state) c.args c.linMem =
      some c.outcome := by
    rw [hmeaningEq]
    exact ready.meaningOk
  obtain ⟨count, -⟩ :=
    cCallMeaning_arity ⟨t.oracle c.code.env, entry, t.world c.state, c.args, c.linMem⟩ hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (c :=
      ⟨t.oracle c.code.env, entry, t.world c.state, c.args, c.linMem⟩) (target :=
      ⟨t.mem c.state, fun a => c.hidden a || inRange (c.sp.toNat - t.retBytes) t.retBytes a⟩)
      ready.view hmeaning
  have hiddenEq : entry.hiddenResult = c.isHidden := by
    have hhid := ready.hiddenEq
    rw [s.cc.cHiddenAt_eq, hentry] at hhid
    exact hhid
  let resMach := if c.isHidden then { machOut with results := [] } else machOut
  let exitCtx : SelTarget.CCallExitCtx t :=
    ⟨t.oracle c.code.env, entry, c.state, s.cc.returned c.state resMach (c.code.addr (c.idx + 1)),
      c.sp, c.code.addr (c.idx + 1), c.args, c.linMem, c.hidden, c.outcome, machOut⟩
  have exitBase : SelTarget.CCallExitBase t exitCtx :=
    { view := ready.view, called := hmeaning, machine, pc := s.cc.returned_pc c.state resMach _,
      running := (s.cc.returned_exitStatus c.state resMach _).trans ready.at_.running,
      spKept := (s.cc.returned_sp c.state resMach _).trans ready.spAt,
      kept := s.cc.returned_kept c.state resMach _,
      world := by
        rw [s.cc.returned_world]
        cases h : c.isHidden <;> simp [resMach, exitCtx, h]
      mem := by
        rw [s.cc.returned_mem]
        cases h : c.isHidden <;> simp [resMach, exitCtx, h]
      defined := s.cc.returned_undef c.state resMach _ }
  refine
    ⟨s.cc.returned c.state resMach (c.code.addr (c.idx + 1)),
      hstep.trans
        (s.exec_c ⟨c.code.env, c.state, c.code.addr (c.idx + 1), c.callee, _, c.sp⟩
          ⟨c.isHidden, entry, c.args, machOut⟩
          ⟨htarget, hentry, hiddenEq, count, ready.spAt, ready.aligned, ready.argsAt, machine⟩),
      ?_⟩
  cases hhid' : c.isHidden
  · simp only [Bool.false_eq_true, ite_false]
    refine SelTarget.ExitOk.of_cCall t s.cc.noRet exitBase fun j h h' => ?_
    simpa [exitCtx, resMach, hhid'] using s.cc.returned_results c.state machOut _ j h h'
  · simp only [ite_true]
    exact SelTarget.ExitOk.of_cCallHidden t s.cc.noRet exitBase

/-- Target-code site `(code, state, idx)` for a single placed instruction step in `FixedSteps`.
This is data. -/
private structure StepAt (t : SelTarget) where
  /-- placed code bundle -/
  code : FixedIsa.Code t
  /-- machine state before the step -/
  state : t.State
  /-- index of the instruction being stepped -/
  idx : Nat

/-- Bundled return-instruction stepping core theorem for `FixedSteps`. -/
private theorem ret_step_at (s : FixedSteps isa) {at_ : StepAt t} {retAddr sp : BitVec t.wordBits}
    (atEv : FixedIsa.At (site := ⟨at_.code, at_.state, at_.idx, 0, t.kit.ret⟩))
    (hret : t.retAt at_.state retAddr) (hsp : t.regs at_.state t.sp = some sp) :
    ∃ next, t.step at_.code.env at_.state = some next ∧ RetPost t at_.state retAddr sp next := by
  have hstep :=
    isa.step_single atEv rfl (s.ret_asm at_.code.instrs at_.code.asm.labels _).1
      (s.ret_asm at_.code.instrs at_.code.asm.labels _).2
  rw [s.exec_ret _ _ _ retAddr hret] at hstep
  refine
    ⟨t.withPc at_.state retAddr, hstep, s.laws.pc_withPc at_.state retAddr, ?_, fun reg _ =>
      congrFun (s.laws.regs_withPc at_.state retAddr) reg, s.laws.mem_withPc at_.state retAddr,
      s.laws.undef_withPc at_.state retAddr, s.laws.world_withPc at_.state retAddr,
      (s.laws.exitStatus_withPc at_.state retAddr).trans atEv.running⟩
  rw [s.laws.regs_withPc, s.cc.noRet]
  simpa using hsp

/-- Preconditions for stepping a placed non-C call at `pos`. This is proof-only evidence. -/
private structure CallReady {t : SelTarget} (pos : StepAt t) (sym : String) (callee : Nat)
    (sp : BitVec t.wordBits) : Prop where
  /-- placed code positioned at `t.kit.call sym` -/
  at_ : FixedIsa.At (site := ⟨pos.code, pos.state, pos.idx, 0, t.kit.call sym⟩)
  /-- `sym` resolves to `callee` -/
  symAddr : pos.code.placement.symbolAddr sym = some callee
  /-- `callee` is not a C entry -/
  noC : t.cCall pos.code.env callee = none
  /-- `sp` holds `sp` -/
  spAt : t.regs pos.state t.sp = some sp

/-- Bundled non-C call stepping core theorem for `FixedSteps`. -/
private theorem call_step_at (s : FixedSteps isa) {at_ : StepAt t} {sym : String} {callee : Nat}
    {sp : BitVec t.wordBits} (ready : CallReady at_ sym callee sp) :
    ∃ next,
      t.step at_.code.env at_.state = some next ∧
        CallPost t at_.state callee sp (at_.code.addr (at_.idx + 1)) next := by
  obtain ⟨hstep, htarget⟩ := s.step_callMach ready.at_ ready.symAddr
  have hce : s.cc.cEntryAt at_.code.env callee = none := by
    have hnoC := ready.noC
    rw [s.cc.cCall_eq, Option.map_eq_none_iff] at hnoC
    exact hnoC
  obtain ⟨next, hexec, out⟩ :=
    s.exec_nonC ⟨at_.code.env, at_.state, at_.code.addr (at_.idx + 1), callee, _, sp⟩
      ⟨htarget, nextPc_aligned isa ready.at_.placed at_.idx, hce, ready.at_.running, ready.spAt⟩
  exact ⟨next, hstep.trans hexec, out.toPost⟩

/-- Target-code site and syscall arguments/outcome for a Linux trap step in `FixedSteps`. This is
data. -/
private structure TrapData (t : SelTarget) where
  /-- placed code site of the trap instruction -/
  at_ : StepAt t
  /-- syscall number and argument words -/
  vals : List (BitVec t.wordBits)
  /-- syscall outcome returned by the environment -/
  outcome : CallOutcome t.wordBits

/-- Bundled Linux syscall trap stepping core theorem for `FixedSteps`. -/
private theorem trap_step_at (s : FixedSteps isa) {tr : TrapData t}
    (atEv : FixedIsa.At (site := ⟨tr.at_.code, tr.at_.state, tr.at_.idx, 0, t.kit.trap⟩))
    (hready : t.trapReady tr.at_.state tr.vals)
    (hperf :
      (t.syscalls tr.at_.code.env).perform (t.oracle tr.at_.code.env) (t.world tr.at_.state)
          (t.mem tr.at_.state) tr.vals =
        some tr.outcome) :
    ∃ next,
      t.step tr.at_.code.env tr.at_.state = some next ∧
        TrapNextPost t tr.at_.state tr.vals tr.outcome (tr.at_.code.addr (tr.at_.idx + 1))
          next := by
  rcases tr with ⟨at_, vals, outcome⟩
  obtain ⟨number, rest, hTail⟩ :=
    SyscallAbi.ready_of ⟨s.abi, t.regs at_.state, vals⟩ s.isGeneric
      (s.trapReady_eq at_.state vals hready)
  cases hTail.1
  let effect : SyscallEffect t.wordBits :=
    { result := outcome.results.headD 0, mem := outcome.mem, world := outcome.world,
      exitStatus :=
        if linuxSyscallExits number.toNat then some ((rest.headD 0).toNat % 256) else none }
  have hsys :
    s.abi.perform (t.syscalls at_.code.env) (t.oracle at_.code.env)
        { regs := t.regs at_.state, mem := t.mem at_.state, world := t.world at_.state } =
      some effect :=
    SyscallAbi.perform_ready (call :=
      ⟨s.abi, t.syscalls at_.code.env, t.oracle at_.code.env,
        { regs := t.regs at_.state, mem := t.mem at_.state, world := t.world at_.state }⟩)
      (inv := ⟨number, rest, outcome⟩) hTail.2 hperf
  have hstep :=
    isa.step_single atEv rfl (s.trap_asm at_.code.instrs at_.code.asm.labels _).1
      (s.trap_asm at_.code.instrs at_.code.asm.labels _).2
  rw [s.exec_trap at_.code.env at_.state (at_.code.addr (at_.idx + 1)) effect hsys] at hstep
  have hf := s.afterTrap_fields at_.state effect (at_.code.addr (at_.idx + 1))
  refine
    ⟨s.afterTrap at_.state effect (at_.code.addr (at_.idx + 1)), hstep, hf.sp, hf.world,
      fun hexit => ?_, fun hnoExit => ?_⟩
  · simp only [List.headD_cons] at hexit
    rw [hf.exitStatus]
    simp [effect, hexit]
  · simp only [List.headD_cons] at hnoExit
    have heff : effect = ⟨outcome.results.headD 0, outcome.mem, outcome.world, none⟩ := by
      simp [effect, hnoExit]
    rw [heff]
    have hf0 :=
      s.afterTrap_fields at_.state ⟨outcome.results.headD 0, outcome.mem, outcome.world, none⟩
        (at_.code.addr (at_.idx + 1))
    obtain ⟨final, hexec, hrest⟩ :=
      s.trapPost_exec at_.state outcome (at_.code.addr (at_.idx + 1))
        (perform_results (c :=
          ⟨t.syscalls at_.code.env, t.oracle at_.code.env, t.world at_.state, t.mem at_.state,
            number :: rest⟩)
          hperf)
    refine ⟨hf0.exitStatus, hf0.pc, final, ?_, hrest.2.toPost⟩
    rw [s.trapPost_ok.1]
    exact
      SelTarget.Straight.cons s.trapPostInstr [] _ final final s.trapPost_ok.2 hexec hrest.1
        (.nil _)

/-- Type of `FixedSteps.ccall_step_for` matching `RV.ccall_step_aux`. -/
public abbrev CCallStepFor (t : SelTarget) (isHidden : Bool) : Prop :=
  ∀ env placement instrs asm state idx sym callee (sp : BitVec t.wordBits) meaning args linMem
    hidden outcome,
    t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some (t.kit.call sym) →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      placement.symbolAddr sym = some callee →
      t.cCall env callee = some meaning →
      t.cHiddenAt env callee = isHidden →
      t.regs state t.sp = some sp →
      sp.toNat % 16 = 0 →
      t.ArgsAt isHidden state sp args →
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a) →
      meaning (t.world state) args linMem = some outcome →
      ∃ next,
        t.step env state = some next ∧
          t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes)
            (SelTarget.codeAddr placement asm (idx + 1) t.wordBits) t.retBytes hidden
            (if isHidden then { outcome with results := [] } else outcome) next

/-- Direct and hidden-result C-call stepping adapter from `FixedSteps`. -/
public theorem ccall_step_for (s : FixedSteps isa) (isHidden : Bool) : CCallStepFor t isHidden :=
  fun env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome placed
    hget hpc hrun hsym hisC hhid hsp halign hargs hview hmeaning =>
  s.ccall_step_at
    ⟨⟨env, placement, instrs, asm⟩, state, idx, sym, callee, sp, isHidden, meaning, args, linMem,
      hidden, outcome⟩
    ⟨⟨placed, hrun, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using hpc, hget⟩, hsym,
      hisC, hhid, hsp, halign, hargs, hview, hmeaning⟩

/-- Type of `SelTarget.Patterns.ccall_step`. -/
public abbrev CCallStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state idx sym callee (sp : BitVec t.wordBits) meaning args linMem
    hidden outcome,
    t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some (t.kit.call sym) →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      placement.symbolAddr sym = some callee →
      t.cCall env callee = some meaning →
      (t.kit.conv.hiddenArgs.isSome → t.cHiddenAt env callee = false) →
      t.regs state t.sp = some sp →
      sp.toNat % 16 = 0 →
      t.retBytes ≤ sp.toNat →
      (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
      (∀ a, t.undef state a = false) →
      (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
      t.ArgsAt false state sp args →
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a) →
      meaning (t.world state) args linMem = some outcome →
      ∃ next,
        t.step env state = some next ∧
          t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes)
            (SelTarget.codeAddr placement asm (idx + 1) t.wordBits) t.retBytes hidden outcome next

/-- Direct C-call stepping adapter for `SelTarget.Patterns.ccall_step`. -/
public theorem ccall_step (s : FixedSteps isa) : CCallStep t :=
  fun env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome placed
    hget hpc hrun hsym hisC hnotHid hsp halign _room _wr _undef _kept hargs hview hmeaning =>
  s.ccall_step_for false env placement instrs asm state idx sym callee sp meaning args linMem hidden
    outcome placed hget hpc hrun hsym hisC (hnotHid s.hasHiddenArgs) hsp halign hargs hview hmeaning

/-- Type of `SelTarget.Patterns.hccall_step`. -/
public abbrev HCCallStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state idx sym callee (sp : BitVec t.wordBits) meaning args linMem
    hidden outcome,
    t.kit.conv.hiddenArgs.isSome →
      t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some (t.kit.call sym) →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      placement.symbolAddr sym = some callee →
      t.cCall env callee = some meaning →
      t.cHiddenAt env callee = true →
      t.regs state t.sp = some sp →
      sp.toNat % 16 = 0 →
      t.retBytes ≤ sp.toNat →
      (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
      (∀ a, t.undef state a = false) →
      (∀ r ∈ t.keptRegs, (t.regs state r).isSome) →
      t.ArgsAt true state sp args →
      MemView linMem (t.mem state)
        (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a) →
      meaning (t.world state) args linMem = some outcome →
      ∃ next,
        t.step env state = some next ∧
          t.ExitOk state (sp - BitVec.ofNat t.wordBits t.retBytes)
            (SelTarget.codeAddr placement asm (idx + 1) t.wordBits) t.retBytes hidden
            { outcome with results := [] } next

/-- Hidden-result C-call stepping adapter for `SelTarget.Patterns.hccall_step`. -/
public theorem hccall_step (s : FixedSteps isa) : HCCallStep t :=
  fun env placement instrs asm state idx sym callee sp meaning args linMem hidden outcome _hasHid
    placed hget hpc hrun hsym hisC hhid hsp halign _room _wr _undef _kept hargs hview hmeaning =>
  s.ccall_step_for true env placement instrs asm state idx sym callee sp meaning args linMem hidden
    outcome placed hget hpc hrun hsym hisC hhid hsp halign hargs hview hmeaning

/-- Type of `SelTarget.Patterns.ret_step`. -/
public abbrev RetStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state idx retAddr (sp : BitVec t.wordBits),
    t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some t.kit.ret →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      t.retAt state retAddr →
      t.regs state t.sp = some sp →
      ∃ next, t.step env state = some next ∧ RetPost t state retAddr sp next

/-- Return-instruction stepping adapter for `SelTarget.Patterns.ret_step`. -/
public theorem ret_step (s : FixedSteps isa) : RetStep t :=
  fun env placement instrs asm state idx retAddr sp placed hget hpc hrun hret hsp =>
  s.ret_step_at (at_ := ⟨⟨env, placement, instrs, asm⟩, state, idx⟩)
    ⟨placed, hrun, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using hpc, hget⟩ hret hsp

/-- Type of `SelTarget.Patterns.call_step`. -/
public abbrev CallStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state idx sym callee (sp : BitVec t.wordBits),
    t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some (t.kit.call sym) →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      placement.symbolAddr sym = some callee →
      t.cCall env callee = none →
      t.regs state t.sp = some sp →
      sp.toNat % 16 = 0 →
      t.retBytes ≤ sp.toNat →
      (t.mem state).writable (sp.toNat - t.retBytes) t.retBytes = true →
      (∀ a, t.undef state a = false) →
      ∃ next,
        t.step env state = some next ∧
          CallPost t state callee sp (SelTarget.codeAddr placement asm (idx + 1) t.wordBits) next

/-- Direct non-C call stepping adapter for `SelTarget.Patterns.call_step`. -/
public theorem call_step (s : FixedSteps isa) : CallStep t :=
  fun env placement instrs asm state idx sym callee sp placed hget hpc hrun hsym hnoC hsp _align
    _room _wr _undef =>
  s.call_step_at (at_ := ⟨⟨env, placement, instrs, asm⟩, state, idx⟩)
    ⟨⟨placed, hrun, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using hpc, hget⟩, hsym,
      hnoC, hsp⟩

/-- Type of `SelTarget.Patterns.trap_step`. -/
public abbrev TrapStep (t : SelTarget) : Prop :=
  ∀ env placement instrs asm state idx vals outcome,
    t.Placed env placement instrs asm (t.mem state) →
      instrs[idx]? = some t.kit.trap →
      t.pc state = SelTarget.codeAddr placement asm idx t.wordBits →
      t.exitStatus state = none →
      t.trapReady state vals →
      (∀ a, t.undef state a = false) →
      (t.syscalls env).perform (t.oracle env) (t.world state) (t.mem state) vals = some outcome →
      ∃ next,
        t.step env state = some next ∧
          TrapNextPost t state vals outcome (SelTarget.codeAddr placement asm (idx + 1) t.wordBits)
            next

/-- Linux generic-syscall trap stepping adapter for `SelTarget.Patterns.trap_step`. -/
public theorem trap_step (s : FixedSteps isa) : TrapStep t :=
  fun env placement instrs asm state idx vals outcome placed hget hpc hrun hready _undef hperf =>
  s.trap_step_at (tr := ⟨⟨⟨env, placement, instrs, asm⟩, state, idx⟩, vals, outcome⟩)
    ⟨placed, hrun, by simpa [FixedIsa.Code.addrAt, SelTarget.codeAddr] using hpc, hget⟩ hready hperf

end FixedSteps

/-! ## Shared load-store RISC selection-pattern algebra -/

namespace SelTarget

/-- Unpacks `StraightBin` into the postcondition required by `SelTarget.Patterns`. -/
public theorem StraightBin.toPost {t : SelTarget} {site : t.PatSite} {code : List t.Instr}
    {value : BitVec t.wordBits} {next : t.State} (ev : StraightBin site code value next) :
    t.Straight code site.state next ∧
      t.spotValue next site.dst = some value ∧
      t.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨ev.run, ev.valueHeld, ev.patDone⟩

/-- Proof-only outcome of a store pattern updating memory to `mem` and writing only scratch
registers. -/
public structure StoreOut (t : SelTarget) (code : List t.Instr) (state : t.State) (mem : Memory)
    (next : t.State) : Prop where
  /-- the store sequence runs straight from `state` to `next` -/
  ran : t.Straight code state next
  /-- memory in `next` equals `mem` -/
  memEq : t.mem next = mem
  /-- no byte in `next` is undefined -/
  defined : ∀ a, t.undef next a = false
  /-- only scratch registers were modified -/
  regWrites : ∃ regs, t.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- Unpacks `StoreOut` into the postcondition required by `SelTarget.Patterns`. -/
public theorem StoreOut.toPost {t : SelTarget} {code : List t.Instr} {state : t.State}
    {mem : Memory} {next : t.State} (out : StoreOut t code state mem next) :
    t.Straight code state next ∧
      t.mem next = mem ∧
      (∀ a, t.undef next a = false) ∧
      ∃ regs, t.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch :=
  ⟨out.ran, out.memEq, out.defined, out.regWrites⟩

/-- Data produced by a conditional-branch selection pattern: straight-line prefix, closing branch
instruction, branch predicate, and state after the prefix. This is data. -/
public structure BranchData (t : SelTarget) where
  /-- straight-line prefix preceding the branch -/
  pre : List t.Instr
  /-- closing conditional branch instruction -/
  branch : t.Instr
  /-- machine predicate evaluated by `branch` -/
  holds : t.State → Option Bool
  /-- machine state after executing `pre` -/
  next : t.State

/-- Proof-only outcome of a conditional-branch pattern splitting `code` into
`res.pre ++ [res.branch]` jumping to `label` when `taken` holds and writing only scratch
registers. -/
public structure BranchOut (t : SelTarget) (code : List t.Instr) (label : Nat) (taken : Bool)
    (state : t.State) (res : BranchData t) : Prop where
  /-- `code` equals `res.pre ++ [res.branch]` -/
  codeEq : code = res.pre ++ [res.branch]
  /-- `res.branch` branches on `res.holds` to `label` -/
  branchCtl : t.ctl res.branch = .branch res.holds label
  /-- `res.pre` runs straight from `state` to `res.next` -/
  ran : t.Straight res.pre state res.next
  /-- `res.holds` evaluates to `some taken` in `res.next` -/
  holdsEq : res.holds res.next = some taken
  /-- `res.pre` writes only scratch registers and no memory -/
  writes : ∃ regs, t.Writes regs [] state res.next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- Postcondition shape required by `SelTarget.Patterns.{jnz_runs, jcmp_runs}`. -/
public abbrev BranchPost (t : SelTarget) (code : List t.Instr) (label : Nat) (taken : Bool)
    (state : t.State) (pre : List t.Instr) (branch : t.Instr) (holds : t.State → Option Bool)
    (next : t.State) : Prop :=
  code = pre ++ [branch] ∧
    t.ctl branch = .branch holds label ∧
    t.Straight pre state next ∧
    holds next = some taken ∧
    ∃ regs, t.Writes regs [] state next ∧ ∀ r ∈ regs, r ∈ t.kit.conv.scratch

/-- Unpacks `BranchOut` into the postcondition required by `SelTarget.Patterns`. -/
public theorem BranchOut.toPost {t : SelTarget} {code : List t.Instr} {label : Nat} {taken : Bool}
    {state : t.State} (h : ∃ res : BranchData t, BranchOut t code label taken state res) :
    ∃ pre branch holds next, BranchPost t code label taken state pre branch holds next :=
  let ⟨res, out⟩ := h
  ⟨res.pre, res.branch, res.holds, res.next, out.codeEq, out.branchCtl, out.ran, out.holdsEq,
    out.writes⟩

end SelTarget

/-- Shared 64-bit masked left-rotation identity: masking `x` to 32 bits, rotating left by
`y &&& 31`, and masking the result to 32 bits computes `Flat.BinOp.eval .rol32 x y`. -/
public theorem rol32_bitvec_64 (x y : BitVec 64) :
    let m32 : BitVec 64 := BitVec.ofNat 64 (2 ^ 32 - 1)
    let x32 : BitVec 64 := x &&& m32
    let k : BitVec 64 := y &&& BitVec.ofNat 64 31
    let nk : BitVec 64 := BitVec.ofNat 64 32 - k
    (((x32 <<< (k.toNat % 64)) ||| (x32 >>> (nk.toNat % 64))) &&& m32) =
      Flat.BinOp.eval .rol32 x y := by
  intro m32 x32 k nk
  have hk : k.toNat = y.toNat % 32 := by
    simp only [k, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide), show (31 : Nat) = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hkl : k.toNat < 32 := by
    rw [hk]
    exact Nat.mod_lt _ (by decide)
  have hnk : nk.toNat = 32 - y.toNat % 32 := by
    simp only [nk, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hk64 : k.toNat % 64 = y.toNat % 32 := by omega
  have hnk64 : nk.toNat % 64 = 32 - y.toNat % 32 := by omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hk64, hnk64, x32, m32, Flat.BinOp.eval,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, hi,
    Nat.testBit_two_pow_sub_one]
  dsimp only [BitVec.getLsbD]
  by_cases hi32 : i < 32
  · by_cases hik : y.toNat % 32 ≤ i
    · simp [hi32, hik, show ¬(i < y.toNat % 32) by omega,
        show ¬(32 - y.toNat % 32 + i < 32) by omega, show i - y.toNat % 32 < 32 by omega,
        show i - y.toNat % 32 < 64 by omega]
    · simp [hi32, hik, show i < y.toNat % 32 by omega, show i + (32 - y.toNat % 32) < 32 by omega,
        show i + (32 - y.toNat % 32) < 64 by omega, Nat.add_comm (32 - y.toNat % 32) i]
  · simp [hi32, show ¬(32 - y.toNat % 32 + i < 32) by omega]

/-- Decoded components of an accepted generic Linux syscall setup call. This is data. -/
public structure SyscallParts (t : SelTarget) where
  /-- canonical Linux syscall number -/
  number : Nat
  /-- argument sources after the syscall number -/
  rest : List (Src (Spot t.Reg))
  /-- target-native Linux syscall number -/
  native : Nat
  /-- parallel-move instructions placing `rest` into the syscall argument registers -/
  argCode : List t.Instr

/-- Evidence relating `SyscallParts` to an accepted generic Linux syscall setup call. This is
proof-only evidence. -/
public structure SyscallOk {t : SelTarget} (argRegs : List t.Reg) (numCode : Nat → List t.Instr)
    (args : List (Src (Spot t.Reg))) (code : List t.Instr) (p : SyscallParts t) : Prop where
  /-- `args` begins with immediate `p.number` followed by `p.rest` -/
  argsEq : args = .imm p.number :: p.rest
  /-- `p.number` maps to `p.native` in the generic Linux table -/
  nativeEq : genericNumber p.number = some p.native
  /-- `p.number` has arity `p.rest.length` -/
  arityEq : linuxSyscallArity p.number = some p.rest.length
  /-- `parallelMove` produces `p.argCode` -/
  moveOk : t.kit.parallelMove t.kit.temp (regMoves argRegs p.rest) = .ok p.argCode
  /-- `code` concatenates `p.argCode` and `numCode p.native` -/
  codeEq : code = p.argCode ++ numCode p.native

/-- Shared Linux generic syscall setup template matching `A64.syscallSetupWith` and
`RV.syscallSetupWith`. -/
@[expose]
public def genericSyscallSetup {t : SelTarget} (argRegs : List t.Reg) (numCode : Nat → List t.Instr)
    (ctx : SelCtx t.Reg) (args : List (Src (Spot t.Reg))) : Except String (List t.Instr) := do
  let native ←
    match args.head? with
    | some (.imm number) =>
      match genericNumber number, linuxSyscallArity number with
      | some native, some arity =>
        if arity = args.length - 1 then
          pure native
        else
          ctx.refuse s!"system call {number} with {args.length - 1} arguments"
      | _, _ =>
        ctx.refuse s!"system call {number}, which the machine model does not support"
    | _ =>
      ctx.refuse "a system call whose number is not a constant"
  let argCode ← t.kit.parallelMove t.kit.temp (regMoves argRegs (args.drop 1))
  return argCode ++ numCode native

/-- An accepted generic Linux syscall setup call decomposes into `SyscallParts` satisfying
`SyscallOk`. -/
public theorem genericSyscallSetup_ok {t : SelTarget} {argRegs : List t.Reg}
    {numCode : Nat → List t.Instr} {ctx : SelCtx t.Reg} {args : List (Src (Spot t.Reg))} :
    ∀ {code : List t.Instr},
      genericSyscallSetup (t := t) argRegs numCode ctx args = .ok code →
        ∃ p : SyscallParts t, SyscallOk argRegs numCode args code p := by
  intro code h
  unfold genericSyscallSetup at h
  rcases args with _ | ⟨(_ | _) | number, rest⟩
  · simp [SelCtx.refuse, bind, Except.bind] at h
  · simp [SelCtx.refuse, bind, Except.bind] at h
  · simp [SelCtx.refuse, bind, Except.bind] at h
  · simp only [List.head?_cons, List.drop_succ_cons, List.drop_zero, List.length_cons,
      Nat.add_sub_cancel, bind, Except.bind] at h
    cases hnat : genericNumber number <;> cases har : linuxSyscallArity number <;>
      simp only [hnat, har, SelCtx.refuse] at h <;>
      try cases h
    split at h
    · rename_i hsame
      cases hmv : t.kit.parallelMove t.kit.temp (regMoves argRegs rest) with
      | error _ => simp [hmv, pure, Except.pure] at h
      | ok argCode =>
        simp only [hmv, pure, Except.pure, Except.ok.injEq] at h
        rw [hsame] at har
        exact ⟨⟨number, rest, _, argCode⟩, rfl, hnat, har, hmv, h.symm⟩
    · cases h

/-- An accepted `genericSyscallSetup` defines no labels when `moveTo` and `numCode` define none. -/
public theorem genericSyscallSetup_noLabels {t : SelTarget} {argRegs : List t.Reg}
    {numCode : Nat → List t.Instr} (hmove : ∀ d s, t.NoLabels (t.kit.moveTo d s))
    (hnum : ∀ n, t.NoLabels (numCode n)) :
    ∀ {ctx : SelCtx t.Reg} {args : List (Src (Spot t.Reg))} {code : List t.Instr},
      genericSyscallSetup (t := t) argRegs numCode ctx args = .ok code → t.NoLabels code := by
  intro ctx args code hok
  obtain ⟨parts, out⟩ := genericSyscallSetup_ok hok
  obtain ⟨_, -, hseq⟩ := SelTarget.parallelMove_seq (t := t) out.moveOk
  rw [out.codeEq, hseq]
  intro instr hm l hctl
  rcases List.mem_append.mp hm with h1 | h2
  · obtain ⟨m, -, hm'⟩ := List.mem_flatMap.mp h1
    exact hmove m.dst m.src instr hm' l hctl
  · exact hnum parts.native instr h2 l hctl

/-- Shared site, binary inputs, and destination location for two-operand body patterns. This is
data. -/
public structure BinSite (t : SelTarget) where
  /-- selection site holding context, pc, frame base, destination spot, and state -/
  site : t.PatSite
  /-- left and right source operands and their evaluated words -/
  inputs : t.BinInputs
  /-- Lin destination location written by the pattern -/
  dst : Lin.Loc t.Reg

/-- Shared load-store destination preconditions for body patterns writing to `loc`. This is
proof-only evidence. -/
public structure BodyDstReady (t : SelTarget) (site : t.PatSite) (loc : Lin.Loc t.Reg) : Prop where
  /-- `site.dst` is the spot for `loc` -/
  dstEq : site.dst = site.ctx.spot loc
  /-- `site.state` lies in the function body -/
  body : t.InBody site.base site.ctx.frame.stackBytes site.state
  /-- `loc` is accepted by the frame -/
  locOk : t.LocOk site.ctx.frame loc

/-- Shared memory-load data inputs for `load_runs` patterns. This is data. -/
public structure LoadTask (t : SelTarget) where
  /-- selection site holding context, pc, frame base, destination spot, and state -/
  site : t.PatSite
  /-- width of the loaded value -/
  width : Flat.Width
  /-- byte offset added to the base address -/
  offset : Nat
  /-- base address operand -/
  addr : Lin.Operand (Lin.Loc t.Reg)
  /-- selected instruction sequence -/
  code : List t.Instr
  /-- evaluated base address word -/
  addrVal : BitVec t.wordBits
  /-- word read from memory -/
  value : BitVec t.wordBits

/-- Shared memory-load preconditions for `load_runs` patterns. This is proof-only evidence. -/
public structure LoadReady {t : SelTarget} (task : LoadTask t) : Prop where
  /-- the address operand is accepted by the frame -/
  addrOk : t.OperandOk task.site.ctx.frame task.addr
  /-- the address operand evaluates to `task.addrVal` -/
  addrHeld : t.srcValue task.site.state (task.site.ctx.src task.addr) = some task.addrVal
  /-- loading `task.width` bytes at `effectiveAddr task.addrVal task.offset` yields `task.value` -/
  loaded :
    loadWord t.wordBits (t.mem task.site.state) task.width.bytes
        (effectiveAddr task.addrVal task.offset) =
      some task.value

/-- Shared memory-store data inputs for `store_runs` patterns. This is data. -/
public structure StoreTask (t : SelTarget) where
  /-- selection site holding context, frame base, and entry state -/
  site : t.PatSite
  /-- width of the stored value -/
  width : Flat.Width
  /-- byte offset added to the base address -/
  offset : Nat
  /-- base address operand -/
  addr : Lin.Operand (Lin.Loc t.Reg)
  /-- stored value operand -/
  src : Lin.Operand (Lin.Loc t.Reg)
  /-- selected instruction sequence -/
  code : List t.Instr
  /-- evaluated base address word -/
  addrVal : BitVec t.wordBits
  /-- evaluated stored value word -/
  val : BitVec t.wordBits
  /-- resulting memory after the store -/
  mem : Memory

/-- Shared memory-store preconditions for `store_runs` patterns. This is proof-only evidence. -/
public structure StoreReady {t : SelTarget} (task : StoreTask t) : Prop where
  /-- `task.site.state` lies in the function body -/
  body : t.InBody task.site.base task.site.ctx.frame.stackBytes task.site.state
  /-- the address operand is accepted by the frame -/
  addrOk : t.OperandOk task.site.ctx.frame task.addr
  /-- the stored value operand is accepted by the frame -/
  srcOk : t.OperandOk task.site.ctx.frame task.src
  /-- the address operand evaluates to `task.addrVal` -/
  addrHeld : t.srcValue task.site.state (task.site.ctx.src task.addr) = some task.addrVal
  /-- the stored value operand evaluates to `task.val` -/
  srcHeld : t.srcValue task.site.state (task.site.ctx.src task.src) = some task.val
  /-- storing `task.width` bytes of `task.val` at `effectiveAddr task.addrVal task.offset` yields
  `task.mem` -/
  stored :
    storeWord (t.mem task.site.state) task.width.bytes (effectiveAddr task.addrVal task.offset)
        task.val =
      some task.mem

/-- Shared load-store RISC scratch invariants for an extra `toReg` register `r`. This is
proof-only evidence. -/
public structure ExtraScratchOk (t : SelTarget) (clobbers : List t.Reg) (r : t.Reg) : Prop where
  /-- `r` is a scratch register -/
  inScratch : r ∈ t.kit.conv.scratch
  /-- `r` lies in `clobbers` -/
  inClobbers : r ∈ clobbers
  /-- `r` is distinct from `t.kit.temp` -/
  neTemp : r ≠ t.kit.temp
  /-- `r` is distinct from `t.kit.moveScratch` -/
  neMove : r ≠ t.kit.moveScratch

/-- Shared load-store RISC register exclusion invariants for an allocatable or non-scratch
register `r`. This is proof-only evidence. -/
public structure AllocRegOk (t : SelTarget) (clobbers : List t.Reg) (r : t.Reg) : Prop where
  /-- `r` is not `t.sp` -/
  notSp : r ≠ t.sp
  /-- `r` does not lie in `clobbers` -/
  notClobber : r ∉ clobbers
  /-- `r` is not a scratch register -/
  notScratch : r ∉ t.kit.conv.scratch

/-- Shared load-store RISC instruction-selection interface for a fixed-width `SelTarget`.
Factoring `toReg`, scratch/clobber invariants, and `moveTo_runs` lets `srcValue_kept`,
`toReg_not_mem`, `locOk_dst`, `toReg_lhs`, `toReg_two`, `finish_runs`, and `store_done` be proved
once for AArch64, RV64, and RV32. This is a mix of data functions and proof-only laws. -/
public structure RiscSel (t : SelTarget) where
  /-- brings a source operand into a register using `scratch` for memory slots or immediates -/
  toReg : t.Reg → Src (Spot t.Reg) → InReg t.Reg t.Instr
  /-- extra scratch registers (such as RISC-V's `t4`) that `toReg` may modify -/
  toRegExtra : List t.Reg
  /-- all non-destination registers that body patterns may clobber -/
  clobbers : List t.Reg
  /-- `moveTo` is sound on `t` -/
  moveTo_runs : t.MoveToRuns
  /-- word byte size fits in 8 bytes -/
  wordBytes_le : t.wordBytes ≤ 8
  /-- `t.kit.temp` and `t.kit.moveScratch` are distinct -/
  temp_ne_move : t.kit.temp ≠ t.kit.moveScratch
  /-- `t.kit.temp` lies in `clobbers` -/
  temp_clobber : t.kit.temp ∈ clobbers
  /-- `t.kit.moveScratch` lies in `clobbers` -/
  move_clobber : t.kit.moveScratch ∈ clobbers
  /-- every extra `toReg` scratch satisfies `ExtraScratchOk` -/
  extra_ok : ∀ r ∈ toRegExtra, ExtraScratchOk t clobbers r
  /-- every `clobbers` register is either scratch or reserved-and-non-`sp` -/
  clobber_ok : ∀ r ∈ clobbers, r ∈ t.kit.conv.scratch ∨ (r ∈ t.kit.conv.reserved ∧ r ≠ t.sp)
  /-- every scratch register lies in `clobbers` -/
  scratch_clobber : ∀ r ∈ t.kit.conv.scratch, r ∈ clobbers
  /-- `t.sp` is not in `clobbers` -/
  sp_not_clobber : t.sp ∉ clobbers
  /-- every allocatable register satisfies `AllocRegOk` -/
  alloc_ok : ∀ r ∈ t.kit.conv.allocatable, AllocRegOk t clobbers r
  /-- no byte in the target model is ever undefined -/
  undef_false : ∀ state a, t.undef state a = false
  /-- `toReg` keeps a register operand in place with no code -/
  toReg_reg_loc : ∀ scratch r, toReg scratch (.loc (.reg r)) = ⟨[], r⟩
  /-- `toReg` on a non-register operand chooses either `scratch` or a register satisfying
  `AllocRegOk` -/
  toReg_reg_other :
    ∀ scratch src,
      (∀ r, src ≠ .loc (.reg r)) →
        (toReg scratch src).reg = scratch ∨ AllocRegOk t clobbers (toReg scratch src).reg
  /-- running `toReg scratch src` for `scratch ∈ {temp, moveScratch}` leaves `value` in
  `(toReg scratch src).reg`, writing only `toRegExtra ++ [scratch]` -/
  toReg_runs :
    ∀ {base size state scratch src value},
      t.InBody base size state →
        (scratch = t.kit.temp ∨ scratch = t.kit.moveScratch) →
        t.srcValue state src = some value →
        ∃ next,
          t.Runs (toReg scratch src).code (toRegExtra ++ [scratch]) [] state next ∧
            t.regs next (toReg scratch src).reg = some value

namespace RiscSel

open Millipede.Lin (Loc)
open Millipede.Backend.SelTarget (InBody PatSite BinInputs BinOperands StraightBin)
variable {t : SelTarget}

/-- Destination register in which a body pattern computes its result: the destination's own
register, or `t.kit.temp` when the destination is a frame slot. -/
@[expose]
public def resultReg (_rs : RiscSel t) : Spot t.Reg → t.Reg
  | .reg r => r
  | .slot _ => t.kit.temp

/-- `rs.resultReg dst` lies in `t.spotRegs dst` or `rs.clobbers`. -/
public theorem resultReg_mem (rs : RiscSel t) (dst : Spot t.Reg) :
    rs.resultReg dst ∈ t.spotRegs dst ∨ rs.resultReg dst ∈ rs.clobbers := by
  cases dst with
  | reg _ => exact .inl (by simp [resultReg, SelTarget.spotRegs])
  | slot _ => exact .inr rs.temp_clobber

/-- Finishing move sequence storing `resultReg dst` back into `dst`. -/
@[expose]
public def finish (rs : RiscSel t) (dst : Spot t.Reg) : List t.Instr :=
  t.kit.moveTo dst (.loc (.reg (rs.resultReg dst)))

/-- Any register named by a valid Lin operand is allocatable. -/
private theorem operandOk_reg (_rs : RiscSel t) {ctx : SelCtx t.Reg} {op : Lin.Operand (Loc t.Reg)}
    (ok : t.OperandOk ctx.frame op) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∈ t.kit.conv.allocatable := fun r e => by
  rcases op with (r' | _) | _ <;> simp [SelCtx.src, SelCtx.spot] at e
  subst e
  exact ok

/-- A memory-free write run keeping `sp` preserves `t.srcValue` for any source whose register lies
outside `regs`. -/
public theorem srcValue_kept (rs : RiscSel t) {state next : t.State} {regs : List t.Reg}
    (writes : t.Writes regs [] state next) (spKept : t.regs next t.sp = t.regs state t.sp) :
    ∀ {src : Src (Spot t.Reg)},
      (∀ r, src = .loc (.reg r) → r ∉ regs) → t.srcValue next src = t.srcValue state src := by
  intro src apart
  rcases src with (r | offset) | imm
  · exact writes.regs r (apart r rfl)
  · cases hsp : t.regs state t.sp with
    | none =>
      show (t.regs next t.sp).bind _ = (t.regs state t.sp).bind _
      rw [spKept, hsp]
      rfl
    | some base =>
      exact
        SelTarget.Writes.slot_apart writes
          ⟨base, spKept.trans hsp, hsp, rs.undef_false state, by simp⟩
  · rfl

/-- No register of a valid Lin operand lies inside a list of registers contained in `rs.clobbers`. -/
public theorem operand_apart (rs : RiscSel t) {ctx : SelCtx t.Reg} {op : Lin.Operand (Loc t.Reg)}
    (ok : t.OperandOk ctx.frame op) {regs : List t.Reg} (hsub : ∀ r ∈ regs, r ∈ rs.clobbers) :
    ∀ r, ctx.src op = .loc (.reg r) → r ∉ regs := fun r e mem =>
  (rs.alloc_ok r (rs.operandOk_reg ok r e)).notClobber (hsub r mem)

/-- The register chosen by `rs.toReg scratch (ctx.src op)` lies outside any register list
contained in `rs.clobbers ∪ {t.sp}` that excludes `scratch`. -/
public theorem toReg_not_mem (rs : RiscSel t) {ctx : SelCtx t.Reg} {op : Lin.Operand (Loc t.Reg)}
    (ok : t.OperandOk ctx.frame op) {scratch : t.Reg} :
    ∀ {regs : List t.Reg},
      (∀ r ∈ regs, (r ∈ rs.clobbers ∨ r = t.sp) ∧ r ≠ scratch) →
        (rs.toReg scratch (ctx.src op)).reg ∉ regs :=
  fun others mem => by
  have ⟨hkind, hne⟩ := others _ mem
  cases hsrc : ctx.src op with
  | loc sp =>
    cases sp with
    | reg
      r =>
      have hreg : (rs.toReg scratch (ctx.src op)).reg = r := by rw [hsrc, rs.toReg_reg_loc]
      rw [hreg] at mem hkind hne
      have ha := rs.alloc_ok r (rs.operandOk_reg ok r hsrc)
      exact hkind.elim ha.notClobber ha.notSp
    | slot _ =>
      exact
        (rs.toReg_reg_other scratch _ (by simp [hsrc])).elim hne fun h =>
          hkind.elim h.notClobber h.notSp
  | imm _ =>
    exact
      (rs.toReg_reg_other scratch _ (by simp [hsrc])).elim hne fun h =>
        hkind.elim h.notClobber h.notSp

/-- Properties of a valid Lin destination location's spot and result register. This is proof-only
evidence. -/
public structure DstProps (rs : RiscSel t) (ctx : SelCtx t.Reg) (loc : Loc t.Reg) : Prop where
  /-- the destination spot fits inside the frame for `moveTo` -/
  dstOk : t.DstOk ctx.frame.stackBytes (ctx.spot loc)
  /-- `resultReg` is not `sp` -/
  resultNotSp : rs.resultReg (ctx.spot loc) ≠ t.sp
  /-- `resultReg` is not `t.kit.moveScratch` -/
  resultNotMove : rs.resultReg (ctx.spot loc) ≠ t.kit.moveScratch
  /-- `resultReg` is not any extra `toReg` scratch register -/
  resultNotExtra : ∀ r ∈ rs.toRegExtra, rs.resultReg (ctx.spot loc) ≠ r
  /-- no register of `spotRegs` is `sp` -/
  spotNotSp : ∀ r ∈ t.spotRegs (ctx.spot loc), r ≠ t.sp
  /-- if the spot is a register, it is not a scratch register -/
  notScratch : ∀ r, ctx.spot loc = .reg r → r ∉ t.kit.conv.scratch

/-- A valid Lin destination location satisfies `DstProps`. -/
public theorem locOk_dst (rs : RiscSel t) {ctx : SelCtx t.Reg} {loc : Loc t.Reg}
    (ok : t.LocOk ctx.frame loc) : DstProps rs ctx loc := by
  cases loc with
  | reg r =>
    have ha := rs.alloc_ok r ok
    exact
      { dstOk := .inl ok
        resultNotSp := ha.notSp
        resultNotMove := by
          rintro rfl
          exact ha.notClobber rs.move_clobber
        resultNotExtra := fun _ he => by
          rintro rfl
          exact ha.notClobber (rs.extra_ok r he).inClobbers
        spotNotSp := by simpa [SelCtx.spot, SelTarget.spotRegs] using ha.notSp
        notScratch := fun _ e => by
          cases e
          exact ha.notScratch }
  | stack n =>
    have hwb := rs.wordBytes_le
    have hdata := SelTarget.dataOffset_le ctx.frame
    have hspill := ctx.frame.spill_below_data n ok
    have hstack : ctx.frame.bodyBytes + 16 ≤ ctx.frame.stackBytes := by
      simp [Frame.stackBytes, Frame.rbpOffset]
    exact
      { dstOk := show ctx.frame.spillOffset n + t.wordBytes ≤ ctx.frame.stackBytes by omega
        resultNotSp := by
          intro h
          change t.kit.temp = t.sp at h
          have hcl := rs.temp_clobber
          rw [h] at hcl
          exact rs.sp_not_clobber hcl
        resultNotMove := rs.temp_ne_move
        resultNotExtra := fun e he => (rs.extra_ok e he).neTemp.symm
        spotNotSp := by simp [SelCtx.spot, SelTarget.spotRegs]
        notScratch := fun _ e => by cases e }

/-- Outcome of bringing `inputs.lhs` into `t.kit.temp` while preserving `InBody` and `inputs.rhs`.
This is proof-only evidence. -/
public structure LhsOut (rs : RiscSel t) (site : t.PatSite) (inputs : t.BinInputs)
    (next : t.State) : Prop where
  /-- loading `inputs.lhs` runs straight writing only `rs.toRegExtra ++ [t.kit.temp]` -/
  run :
    t.Runs (rs.toReg t.kit.temp (site.ctx.src inputs.lhs)).code (rs.toRegExtra ++ [t.kit.temp]) []
      site.state next
  /-- the loaded left register holds `inputs.lhsVal` -/
  lhsHeld : t.regs next (rs.toReg t.kit.temp (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal
  /-- `next` remains in the frame body -/
  body : InBody t site.base site.ctx.frame.stackBytes next
  /-- `inputs.rhs` still evaluates to `inputs.rhsVal` -/
  rhsHeld : t.srcValue next (site.ctx.src inputs.rhs) = some inputs.rhsVal

/-- Brings the left binary operand into `t.kit.temp`, preserving `InBody` and the right operand. -/
public theorem toReg_lhs (rs : RiscSel t) {site : t.PatSite} {inputs : t.BinInputs}
    (body : InBody t site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) : ∃ next, LhsOut rs site inputs next := by
  obtain ⟨next, run, lhsHeld⟩ := rs.toReg_runs body (.inl rfl) ops.lhsHeld
  have hsub : ∀ r ∈ rs.toRegExtra ++ [t.kit.temp], r ∈ rs.clobbers := fun r hr => by
    rcases List.mem_append.mp hr with he | ht
    · exact (rs.extra_ok r he).inClobbers
    · rw [List.mem_singleton.mp ht]
      exact rs.temp_clobber
  exact
    ⟨next,
      { run
        lhsHeld
        body := body.of_writes ⟨_, _, run.writes, run.straight.sp⟩
        rhsHeld :=
          (rs.srcValue_kept run.writes run.straight.sp (rs.operand_apart ops.rhsOk hsub)).trans
            ops.rhsHeld }⟩

/-- Outcome of bringing two source operands into opposite scratch registers `first` and `second`.
This is proof-only evidence. -/
public structure TwoOut (rs : RiscSel t) (site : t.PatSite) (first second : t.Reg)
    (inputs : t.BinInputs) (next : t.State) : Prop where
  /-- loading both operands runs straight writing only `rs.toRegExtra ++ [first, second]` -/
  ran :
    t.Runs
      ((rs.toReg first (site.ctx.src inputs.lhs)).code ++
        (rs.toReg second (site.ctx.src inputs.rhs)).code)
      (rs.toRegExtra ++ [first, second]) [] site.state next
  /-- the first operand's register holds `inputs.lhsVal` -/
  lhsHeld : t.regs next (rs.toReg first (site.ctx.src inputs.lhs)).reg = some inputs.lhsVal
  /-- the second operand's register holds `inputs.rhsVal` -/
  rhsHeld : t.regs next (rs.toReg second (site.ctx.src inputs.rhs)).reg = some inputs.rhsVal
  /-- `next` remains in the frame body -/
  body : InBody t site.base site.ctx.frame.stackBytes next

/-- Brings both operands of `inputs` into distinct scratch registers `(temp, moveScratch)` when
`swap = false`, or `(moveScratch, temp)` when `swap = true`, without either clobbering the other. -/
public theorem toReg_two (rs : RiscSel t) (swap : Bool) {site : t.PatSite} {inputs : t.BinInputs}
    (body : InBody t site.base site.ctx.frame.stackBytes site.state)
    (ops : BinOperands site inputs) :
    let first := if swap then t.kit.moveScratch else t.kit.temp
    let second := if swap then t.kit.temp else t.kit.moveScratch
    ∃ next, TwoOut rs site first second inputs next := by
  let first := if swap then t.kit.moveScratch else t.kit.temp
  let second := if swap then t.kit.temp else t.kit.moveScratch
  have h1Or : first = t.kit.temp ∨ first = t.kit.moveScratch := by cases swap <;> simp [first]
  have h2Or : second = t.kit.temp ∨ second = t.kit.moveScratch := by cases swap <;> simp [second]
  have hne : second ≠ first := by
    cases swap <;> simp [first, second, rs.temp_ne_move, rs.temp_ne_move.symm]
  have hcl (x : t.Reg) (hx : x = t.kit.temp ∨ x = t.kit.moveScratch) : x ∈ rs.clobbers := by
    rcases hx with rfl | rfl
    · exact rs.temp_clobber
    · exact rs.move_clobber
  have h1Sub : ∀ r ∈ rs.toRegExtra ++ [first], r ∈ rs.clobbers := fun r hr =>
    (List.mem_append.mp hr).elim (fun he => (rs.extra_ok r he).inClobbers) fun hf => by
      rw [List.mem_singleton.mp hf]
      exact hcl first h1Or
  obtain ⟨mid, run1, lhsHeld1⟩ := rs.toReg_runs body h1Or ops.lhsHeld
  have bodyMid := body.of_writes ⟨_, _, run1.writes, run1.straight.sp⟩
  have rhsMid :=
    (rs.srcValue_kept run1.writes run1.straight.sp (rs.operand_apart ops.rhsOk h1Sub)).trans
      ops.rhsHeld
  obtain ⟨next, run2, rhsHeld2⟩ := rs.toReg_runs bodyMid h2Or rhsMid
  have lhsNotWritten : (rs.toReg first (site.ctx.src inputs.lhs)).reg ∉ rs.toRegExtra ++ [second] :=
    rs.toReg_not_mem ops.lhsOk fun r hr =>
      (List.mem_append.mp hr).elim
        (fun he =>
          let hex := rs.extra_ok r he
          ⟨.inl hex.inClobbers,
            h1Or.elim
              (fun h => by
                rw [h]
                exact hex.neTemp)
              (fun h => by
                rw [h]
                exact hex.neMove)⟩)
        fun hs => by
        rw [List.mem_singleton.mp hs]
        exact ⟨.inl (hcl second h2Or), hne⟩
  exact
    ⟨next,
      { ran :=
          (run1.append run2).mono
            (fun r hr => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
              rcases hr with (h | h) | (h | h) <;> simp [h, first, second])
            (by simp)
        lhsHeld := (run2.writes.regs _ lhsNotWritten).trans lhsHeld1
        rhsHeld := rhsHeld2
        body := bodyMid.of_writes ⟨_, _, run2.writes, run2.straight.sp⟩ }⟩

/-- Inputs for appending `rs.finish site.dst` to a straight-line computation prefix. This is
data. -/
public structure FinishTask (t : SelTarget) where
  /-- Lin destination location matching `site.dst` -/
  loc : Loc t.Reg
  /-- straight-line computation prefix before `finish` -/
  code : List t.Instr
  /-- registers modified by `code` -/
  regs : List t.Reg
  /-- machine state after executing `code` -/
  computed : t.State
  /-- computed word held in `rs.resultReg site.dst` -/
  value : BitVec t.wordBits

/-- Preconditions for appending `rs.finish site.dst` to `task.code`. This is proof-only
evidence. -/
public structure FinishReady (rs : RiscSel t) (site : t.PatSite) (task : FinishTask t) : Prop where
  /-- `site.dst` is the spot for `task.loc` -/
  dstEq : site.dst = site.ctx.spot task.loc
  /-- `site.state` lies in the frame body -/
  body : InBody t site.base site.ctx.frame.stackBytes site.state
  /-- `task.loc` is accepted by the frame -/
  locOk : t.LocOk site.ctx.frame task.loc
  /-- `task.code` runs straight from `site.state` to `task.computed`, writing only `task.regs` and
  no memory -/
  compute : t.Runs task.code task.regs [] site.state task.computed
  /-- every register written by `task.code` lies in `spotRegs site.dst` or `rs.clobbers` -/
  regsOk : ∀ r ∈ task.regs, r ∈ t.spotRegs site.dst ∨ r ∈ rs.clobbers
  /-- `rs.resultReg site.dst` holds `task.value` in `task.computed` -/
  holds : t.regs task.computed (rs.resultReg site.dst) = some task.value

/-- Appending `rs.finish site.dst` to any straight-line computation leaving `task.value` in
`rs.resultReg site.dst` yields a `StraightBin` run putting `task.value` in `site.dst`. -/
public theorem finish_runs (rs : RiscSel t) {site : t.PatSite} {task : FinishTask t}
    (ready : FinishReady rs site task) :
    ∃ next, StraightBin site (task.code ++ rs.finish site.dst) task.value next := by
  have props := rs.locOk_dst ready.locOk
  have bodyAfter := ready.body.of_writes ⟨_, _, ready.compute.writes, ready.compute.straight.sp⟩
  have srcOk :
    ∀ r,
      (Lin.Operand.loc (.reg (rs.resultReg site.dst)) : Src (Spot t.Reg)) = .loc (.reg r) →
        r ∈ t.kit.conv.scratch → r = t.kit.temp ∨ r = t.kit.moveScratch :=
    fun r he hs => by
    cases he
    cases hdst : site.dst with
    | reg d =>
      rw [hdst] at hs
      rw [ready.dstEq] at hdst
      exact absurd hs (props.notScratch d hdst)
    | slot _ => exact .inl rfl
  obtain ⟨next, mvRun, mvTail⟩ :=
    rs.moveTo_runs site.base site.ctx.frame.stackBytes task.computed site.dst
      (.loc (.reg (rs.resultReg site.dst))) task.value bodyAfter
      (by
        rw [ready.dstEq]
        exact props.dstOk)
      srcOk ready.holds
  obtain ⟨mvRegs, mvWrites, mvWhich⟩ := mvTail.2
  have all := ready.compute.append ⟨mvRun, mvWrites⟩
  have allRegsOk : ∀ r ∈ task.regs ++ mvRegs, r ∈ t.spotRegs site.dst ∨ r ∈ rs.clobbers :=
    fun r hr =>
    (List.mem_append.mp hr).elim (ready.regsOk r) fun hmv =>
      (mvWhich r hmv).elim .inl fun hm =>
        .inr
          (hm.elim
            (fun ⟨h, _⟩ => by
              rw [h]
              exact rs.move_clobber)
            fun ⟨hscr, _⟩ => rs.scratch_clobber r hscr)
  refine
    ⟨next,
      { spStart := ready.body.sp
        run := all.straight
        valueHeld := mvTail.1
        patDone :=
          ⟨task.regs ++ mvRegs, [] ++ t.spotWords site.base site.dst, all.writes, fun hsp =>
            (allRegsOk t.sp hsp).elim
              (fun hs => by
                rw [ready.dstEq] at hs
                exact props.spotNotSp t.sp hs rfl)
              rs.sp_not_clobber,
            fun r hr =>
            (allRegsOk r hr).elim .inl fun hcl =>
              (rs.clobber_ok r hcl).elim (fun hs => .inr (.inl hs))
                (fun hres => .inr (.inr (.inl hres))),
            fun w hw => .inl (by simpa using hw)⟩ }⟩

/-- Turns a scratch-only `Runs` ending in `t.mem next = mem` into `SelTarget.StoreOut`. -/
public theorem store_done (rs : RiscSel t) {code : List t.Instr} {regs : List t.Reg}
    {words : List Nat} {state next : t.State} (hrun : t.Runs code regs words state next) :
    (∀ r ∈ regs, r ∈ t.kit.conv.scratch) →
      ∀ {mem}, t.mem next = mem → SelTarget.StoreOut t code state mem next :=
  fun hscratch {_} hmem =>
  { ran := hrun.straight
    memEq := hmem
    defined := rs.undef_false next
    regWrites := ⟨regs, hrun.writes.toRegWrites, hscratch⟩ }

end RiscSel

end Millipede.Backend
