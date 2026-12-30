module

public import Millipede.Backend.SelMem
public import Millipede.Backend.Machine
public import Millipede.Backend.Encoding
public import Millipede.Backend.LinuxSyscall
public import Millipede.Object.LinkProofs

/-!
# Placed fixed-width code fetches as it was assembled

On a target whose machine instructions are four bytes, `FixedAsm.Placed.fetch_plain` says that the
machine fetches, at the address of an instruction of a placed function plus four bytes for each
machine instruction before, the encoding of the machine instruction the assembler chose there, and
`FixedAsm.Placed.fetch_reloc` that at an instruction with a relocation it fetches the field the
linker writes. A target gives the facts of `FixedAsm.Sound` about its assembler.

`label_offset` finds a label's offset, and `offset_zero`, `offset_succ` and `offset_mod` lay out
the offsets. `MemKept.of_storeWord` and `MemKept.of_perform` say that a store and a system call
keep the code, and `SyscallAbi.perform_ready` that a trap makes the call the registers name.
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
  /-- four bytes fit inside `asm.size instr` -/
  sizeFits : 4 ≤ asm.size instr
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
        have hSize := hSound.sizeFits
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

/-- The address after an instruction is its address plus its size. -/
public theorem codeAddr_succ [Repr I] {asm : FixedAsm I M} (code : asm.Assembled)
    (at_ : InstrAt code.instrs) (placement : Placement) :
    SelTarget.codeAddr placement code.out (at_.index + 1) =
      SelTarget.codeAddr placement code.out at_.index + BitVec.ofNat 64 (asm.size at_.instr) := by
  simp only [SelTarget.codeAddr, offset_succ code at_, BitVec.ofNat_add_ofNat, Nat.add_assoc]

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
      have hSize := hRelocSound.sizeFits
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
public theorem reloc_symbol [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) (code : asm.Assembled)
    (p : PatchedOut code.out) (site : asm.RelocAt code.instrs code.out) :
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

/-- An address plus the difference of another address from it is the other address. -/
public theorem ofNat_add_ofInt_sub (base addr target : Nat) :
    BitVec.ofNat 64 (base + addr) + BitVec.ofInt 64 ((target : Int) - addr) =
      BitVec.ofNat 64 (base + target) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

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

/-- Inputs to `SyscallAbi.perform`: the ABI, syscall specification, oracle, and machine state.
This is data. -/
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
  cases call with
  | mk abi spec oracle machine =>
    dsimp only at h ⊢
    simp only [SyscallAbi.perform, performService, Option.bind_eq_bind, Option.pure_def] at h
    cases hReg : machine.regs abi.numberReg with
    | none => simp [hReg] at h
    | some rawNum =>
      simp only [hReg, Option.bind_some] at h
      cases hCanon : abi.canonical rawNum.toNat with
      | none => simp [hCanon] at h
      | some number =>
        simp only [hCanon, Option.bind_some] at h
        cases hArity : linuxSyscallArity number with
        | none => simp [hArity] at h
        | some arity =>
          simp only [hArity, Option.bind_some] at h
          cases hArgs : (abi.argRegs.take arity).mapM machine.regs with
          | none => simp [hArgs] at h
          | some args =>
            simp only [hArgs, Option.bind_some] at h
            cases hPerf :
              spec.perform oracle machine.world machine.mem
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
                    Option.toList_some, List.cons_append, List.all_cons,
                    Bool.and_eq_true] at haccess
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
  cases call with
  | mk abi spec oracle machine =>
    cases inv with
    | mk number rest outcome =>
      dsimp only at ready h ⊢
      obtain ⟨native, hNum⟩ := numberReg_spec ready.numberReg
      have hargs : (abi.argRegs.take rest.length).mapM machine.regs = some rest :=
        mapM_regs _ _ _ (by simp [ready.fits]) fun i hi hi' => by
          have hiBound : i < abi.argRegs.length := by
            simp at hi
            omega
          simpa using ready.args i hi' hiBound
      simp only [SyscallAbi.perform, performService, hNum.reg, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hNum.lt, hNum.canon, ready.arity, hargs, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      rw [perform_results (c := ⟨spec, oracle, machine.world, machine.mem, number :: rest⟩) h]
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

end Millipede.Backend
