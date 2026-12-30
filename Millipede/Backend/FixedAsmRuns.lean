module

public import Millipede.Backend.SelMem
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
`placedFixed`, `step_sub`, `step_single`, `step_reloc`, `label_offset`, `offset_zero`, and
`call_symbol` once for every fixed-width target. `FixedCCall` and `FixedTrap` factor the shared
C-ABI call and Linux syscall machine steps across fixed-width targets.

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
  obtain ⟨hoff, -, htail⟩ := FixedAsm.assembled_of_ok hasm
  have hlen := (htail.2 hsound).1
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  have htake :
    site.code.asm.offsets.getD site.pc 0 + (isa.asmOf site.code.instrs).size site.instr ≤
      site.code.asm.bytes.length := by
    rw [hoff, FixedAsm.offsets_getD _ site.code.instrs 0 site.pc (Nat.le_of_lt hlt), Nat.zero_add,
      hlen]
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
    have hSize := hrelSpec.sizeFits
    omega
  have hpc0 : t.pc site.state = site.code.addr site.pc := by
    simpa [Code.addrAt, Code.addr, SelTarget.codeAddr, hsub] using at_.pcAt
  have hfetch' :
    (isa.machEnv site.code.env).fetchBytes (t.mem site.state) (t.pc site.state) = some field := by
    rw [hpc0, Code.addr, SelTarget.codeAddr, fetchBytes_ofNat_eq_64 isa.wordBits_eq hltSite]
    exact hfr.fetched
  have hSizeEq : (isa.asmOf site.code.instrs).size site.instr = 4 :=
    (hsound.reloc site.instr _ reloc relocAt).2.2.1
  have hnext : t.pc site.state + BitVec.ofNat t.wordBits 4 = site.code.addr (site.pc + 1) := by
    rw [hpc0, Code.addr, Code.addr,
      FixedAsm.codeAddr_succ_w ⟨_, _, fixed.assembled⟩ ⟨site.pc, site.instr, at_.atPc⟩, hSizeEq]
  rw [← hnext]
  exact
    isa.step_of_fetch site.code.env site.state field machInstr at_.running hfetch'
      (fieldEncode field hok)

end FixedIsa

/-! ## Shared C-call and trap step builders -/

/-- Register list, register reader, and stack reader used by `callC` to fetch C-call arguments.
This is data. -/
public structure CCallReader (R : Type) (wordBits : Nat) where
  /-- argument register list in ABI order -/
  regs : List R
  /-- reads a register value from the machine state -/
  readReg : R → Option (BitVec wordBits)
  /-- loads the `j`-th stack argument word above `sp` -/
  readStack : Nat → Option (BitVec wordBits)

/-- Argument words placed by `ArgsAt` in `reader.regs` and on the stack match the register and
stack reads of a fixed-width target's `callC`. -/
public theorem callC_args_of {R : Type} {wordBits : Nat} {reader : CCallReader R wordBits}
    {args : List (BitVec wordBits)}
    (regArgs :
      ∀ i (h : i < reader.regs.length) (h' : i < args.length),
        reader.readReg reader.regs[i] = some args[i])
    (stackArgs :
      ∀ j (h : reader.regs.length + j < args.length),
        reader.readStack j = some args[reader.regs.length + j]) :
    (reader.regs.take args.length).mapM reader.readReg = some (args.take reader.regs.length) ∧
      (List.range (args.length - reader.regs.length)).mapM reader.readStack =
        some (args.drop reader.regs.length) := by
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simp only [List.getElem_take]
          exact
            regArgs j
              (by
                simp at h
                omega)
              (by
                simp at h'
                omega)⟩,
      mapM_some_iff.mpr
        ⟨by simp, fun j _ h' => by
          simp only [List.getElem_range, List.getElem_drop]
          exact
            stackArgs j
              (by
                simp at h'
                omega)⟩⟩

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

/-- Inputs and preconditions for `FixedCCall.step_of`. This mixes data parameters with proof-only
obligations. -/
public structure FixedCCallStep {t : SelTarget} (cc : FixedCCall t) where
  /-- target environment -/
  env : t.Env
  /-- machine state at the call -/
  state : t.State
  /-- target callee address -/
  callee : Nat
  /-- stack pointer at the call -/
  sp : BitVec t.wordBits
  /-- fallthrough return address after the call -/
  retAddr : BitVec t.wordBits
  /-- whether the C entry uses a hidden result pointer -/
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
  /-- the process is still running -/
  running : t.exitStatus state = none
  /-- `callee` is a C entry with meaning `meaning` -/
  isC : t.cCall env callee = some meaning
  /-- the hidden-result flag of `callee` matches `isHidden` -/
  hiddenEq : t.cHiddenAt env callee = isHidden
  /-- `sp` holds `sp` -/
  spAt : t.regs state t.sp = some sp
  /-- `sp` is 16-byte aligned -/
  aligned : sp.toNat % 16 = 0
  /-- arguments sit according to `isHidden` -/
  argsAt : t.ArgsAt isHidden state sp args
  /-- Lin's memory views the machine memory modulo hidden and return bytes -/
  view :
    MemView linMem (t.mem state) (fun a => hidden a || inRange (sp.toNat - t.retBytes) t.retBytes a)
  /-- `meaning` produces `outcome` on `linMem` -/
  meaningOk : meaning (t.world state) args linMem = some outcome
  /-- when `callee` resolves to `entry` and evaluates to `machOut` on machine memory, the machine
  steps to `cc.returned` -/
  stepToReturned :
    ∀ entry machOut,
      cc.cEntryAt env callee = some entry →
        entry.hiddenResult = isHidden →
        args.length = entry.arity →
        cCallMeaning (t.oracle env) entry (t.world state) args (t.mem state) = some machOut →
        t.step env state =
          some
            (cc.returned state (if isHidden then { machOut with results := [] } else machOut)
              retAddr)

/-- Stepping a C call on any fixed-width target satisfying `FixedCCall` produces a state meeting
`SelTarget.ExitOk`, dropping register results when `s.isHidden` is `true`. -/
public theorem FixedCCall.step_of {t : SelTarget} (cc : FixedCCall t) (s : FixedCCallStep cc) :
    ∃ next,
      t.step s.env s.state = some next ∧
        t.ExitOk s.state (s.sp - BitVec.ofNat t.wordBits t.retBytes) s.retAddr t.retBytes s.hidden
          (if s.isHidden then { s.outcome with results := [] } else s.outcome) next := by
  have hisC := s.isC
  rw [cc.cCall_eq, Option.map_eq_some_iff] at hisC
  obtain ⟨entry, hentry, hmeaningEq⟩ := hisC
  have hmeaning :
    cCallMeaning (t.oracle s.env) entry (t.world s.state) s.args s.linMem = some s.outcome := by
    rw [hmeaningEq]
    exact s.meaningOk
  obtain ⟨count, -⟩ :=
    cCallMeaning_arity ⟨t.oracle s.env, entry, t.world s.state, s.args, s.linMem⟩ hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (c := ⟨t.oracle s.env, entry, t.world s.state, s.args, s.linMem⟩)
      (target :=
      ⟨t.mem s.state, fun a => s.hidden a || inRange (s.sp.toNat - t.retBytes) t.retBytes a⟩) s.view
      hmeaning
  have hiddenEq : entry.hiddenResult = s.isHidden := by
    have hh := s.hiddenEq
    rw [cc.cHiddenAt_eq, hentry] at hh
    exact hh
  let resMach := if s.isHidden then { machOut with results := [] } else machOut
  have hstep := s.stepToReturned entry machOut hentry hiddenEq count machine
  let exitCtx : SelTarget.CCallExitCtx t :=
    { oracle := t.oracle s.env, entry := entry, state := s.state,
      final := cc.returned s.state resMach s.retAddr, sp := s.sp, retAddr := s.retAddr,
      args := s.args, linMem := s.linMem, hidden := s.hidden, outcome := s.outcome,
      machOut := machOut }
  have exitBase : SelTarget.CCallExitBase t exitCtx :=
    { view := s.view, called := hmeaning, machine := machine,
      pc := cc.returned_pc s.state resMach s.retAddr,
      running := (cc.returned_exitStatus s.state resMach s.retAddr).trans s.running,
      spKept := (cc.returned_sp s.state resMach s.retAddr).trans s.spAt,
      kept := cc.returned_kept s.state resMach s.retAddr,
      world := by
        rw [cc.returned_world]
        dsimp only [resMach]
        cases s.isHidden <;> rfl
      mem := by
        rw [cc.returned_mem]
        dsimp only [resMach]
        cases s.isHidden <;> rfl
      defined := cc.returned_undef s.state resMach s.retAddr }
  refine ⟨cc.returned s.state resMach s.retAddr, hstep, ?_⟩
  cases hhid : s.isHidden
  · simp only [Bool.false_eq_true, ite_false]
    refine SelTarget.ExitOk.of_cCall t cc.noRet exitBase fun j h h' => ?_
    simpa [exitCtx, resMach, hhid] using cc.returned_results s.state machOut s.retAddr j h h'
  · simp only [ite_true]
    exact SelTarget.ExitOk.of_cCallHidden t cc.noRet exitBase

end Millipede.Backend
