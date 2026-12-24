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
        reloc.offset = offset ∧ Linker.fieldWidth reloc.kind = 4 ∧ asm.size instr = 4 ∧
          reloc.kind.isAbsolute = false

/-- The bytes `bytes` begin with what an instruction at an offset assembles to: the encodings of
the machine instructions it stands for, four bytes apart. This is proof-only evidence. -/
public def Emits (asm : FixedAsm I M) (labels : List LabelOffset) (instr : I) (offset : Nat)
    (bytes : List UInt8) : Prop :=
  ∃ machInstrs,
    asm.machInstrsAt labels instr offset = .ok machInstrs ∧
      ∀ j (h : j < machInstrs.length),
        ∃ word, asm.encode machInstrs[j] = some word ∧ word <+: bytes.drop (4 * j)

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
        ∃ chunk : List UInt8,
          chunk.length = 4 * machInstrs.length ∧
            (∀ j (h : j < machInstrs.length),
              ∃ word, asm.encode machInstrs[j] = some word ∧ word <+: chunk.drop (4 * j)) ∧
            step = .yield (bytes ++ chunk.toArray)
  | [], bytes, step, h => by
    cases h; exact ⟨[], rfl, by simp, by simp⟩
  | machInstr :: rest, bytes, step, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    split at h; · cases h
    rename_i first hfirst
    obtain ⟨word, hword, rfl⟩ := hbody _ _ _ hfirst
    obtain ⟨chunk, hlen, hwords, rfl⟩ := encodeLoop sound hbody rest _ _ h
    have hfour := sound.encode_length _ _ hword
    refine
      ⟨word ++ chunk, by
        simp [hlen, hfour]; omega, fun j hj => ?_, by simp⟩
    cases j with
    | zero => exact ⟨word, hword, by simp⟩
    | succ j =>
      simpa [show 4 * (j + 1) = word.length + 4 * j by omega, List.drop_length_add_append] using
        hwords j (by simpa using hj)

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
          ∃ chunk,
            chunk.length = asm.size pair.1 ∧
              asm.Emits labels pair.1 pair.2 chunk ∧
              step =
                .yield
                  (bytes ++ chunk.toArray, relocs ++ (asm.relocAt pair.1 pair.2).toList.toArray)) :
    ∀ (instrs : List I) (bytes : Array UInt8) (relocs : Array AsmReloc) step,
      (instrs.zip (asm.offsets instrs bytes.size)).foldlM body (.yield (bytes, relocs)) = .ok step →
        ∃ rest : List UInt8,
          rest.length = (instrs.map asm.size).sum ∧
            (∀ k (h : k < instrs.length),
              asm.Emits labels instrs[k] ((asm.offsets instrs bytes.size).getD k 0)
                ((bytes.toList ++ rest).drop ((asm.offsets instrs bytes.size).getD k 0))) ∧
            step =
              .yield
                (bytes ++ rest.toArray,
                  relocs ++
                    List.toArray
                      ((instrs.zip (asm.offsets instrs bytes.size)).filterMap fun p =>
                        asm.relocAt p.1 p.2))
  | [], bytes, relocs, step, h => by
    cases h; exact ⟨[], rfl, by simp, by simp⟩
  | instr :: instrs, bytes, relocs, step, h => by
    simp only [offsets, List.zip_cons_cons, List.foldlM_cons, bind, Except.bind] at h
    split at h; · cases h
    rename_i first hfirst
    obtain ⟨chunk, hlen, hemits, rfl⟩ := hbody _ _ _ _ hfirst
    have hsize : (bytes ++ chunk.toArray).size = bytes.size + asm.size instr := by simp [hlen]
    rw [← hsize] at h
    obtain ⟨rest, hrest, hemitsRest, rfl⟩ := emitLoop hbody instrs _ _ _ h
    rw [hsize] at hemitsRest
    refine ⟨chunk ++ rest, by simp [hlen, hrest], fun k hk => ?_, ?_⟩
    · cases k with
      | zero =>
        obtain ⟨machInstrs, hmach, hwords⟩ := hemits
        refine ⟨machInstrs, by simpa [offsets] using hmach, fun j hj => ?_⟩
        obtain ⟨word, henc, hword⟩ := hwords j hj
        simpa [offsets, List.drop_left', List.drop_append] using
          ⟨word, henc, hword.trans (List.prefix_append _ (rest.drop (4 * j - chunk.length)))⟩
      | succ k => simpa [offsets] using hemitsRest k (by simpa using hk)
    · cases hr : asm.relocAt instr bytes.size <;> simp [hr, offsets, hsize]

/-- **What `assemble` gives.** An accepted function's offsets are `offsets` from 0, its labels are
`labelOffsets` and distinct, and for a sound assembler its bytes are as long as the sizes and begin
at each instruction's offset with what it emits, and its relocations are those its instructions
ask for in order. The proof reads the two loops of `assemble` with `encodeLoop` and `emitLoop`. -/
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
  split at h; · cases h
  rename_i hdistinct
  split at h; · cases h
  rename_i step hloop
  split at hloop; · cases hloop
  rename_i forStep hfold
  cases hloop; cases h
  refine ⟨rfl, rfl, by simpa using hdistinct, fun sound => ?_⟩
  obtain ⟨rest, hlen, hemits, hstep⟩ :=
    emitLoop (asm := asm) (labels := asm.labelOffsets instrs)
      (by
        intro bytes relocs pair step hstep
        simp only at hstep
        split at hstep; · cases hstep
        rename_i machInstrs hmach
        split at hstep; · cases hstep
        rename_i words hwords
        split at hwords; · cases hwords
        rename_i wordStep hwordFold
        cases hwords
        obtain ⟨chunk, hlen, henc, rfl⟩ :=
          encodeLoop sound
            (fun _ _ _ hone => by
              simp only at hone; split at hone <;> cases hone; exact ⟨_, ‹_›, rfl⟩)
            _ _ _ hwordFold
        refine
          ⟨chunk, by rw [hlen, sound.machInstrs_size _ _ _ _ hmach], ⟨machInstrs, hmach, henc⟩, ?_⟩
        split at hstep <;> cases hstep
        · rename_i hrel; simp [hrel]
        · rename_i hnone; cases hr : asm.relocAt pair.1 pair.2
          · simp
          · exact absurd hr (hnone _))
      instrs #[] #[] _ hfold
  cases hstep
  exact ⟨by simpa using hlen, fun k hk => by simpa using hemits k hk, by simp⟩

/-- The relocations of a list of instructions from `start` lie inside its bytes. -/
private theorem relocs_fit_aux {asm : FixedAsm I M} (sound : asm.Sound) :
    ∀ (instrs : List I) (start : Nat),
      ∀
        reloc ∈
          (instrs.zip (asm.offsets instrs start)).filterMap (fun pair => asm.relocAt pair.1 pair.2),
        Linker.fieldWidth reloc.kind = 4 ∧
          reloc.offset + 4 ≤ start + (instrs.map asm.size).sum ∧
          reloc.kind.isAbsolute = false
  | [], _, reloc, member => by simp [offsets] at member
  | instr :: rest, start, reloc, member => by
    simp only [offsets, List.zip_cons_cons, List.filterMap_cons, List.map_cons,
      List.sum_cons] at member ⊢
    cases hreloc : asm.relocAt instr start <;> rw [hreloc] at member
    · have := relocs_fit_aux sound rest (start + asm.size instr) reloc member;
      exact ⟨this.1, by omega, this.2.2⟩
    · rcases List.mem_cons.mp member with rfl | member
      · obtain ⟨_, width, size, rel⟩ := sound.reloc _ _ _ hreloc; exact ⟨width, by omega, rel⟩
      · have := relocs_fit_aux sound rest (start + asm.size instr) reloc member;
        exact ⟨this.1, by omega, this.2.2⟩

/-- **The relocations of assembled code are fields of four bytes inside it.** -/
public theorem relocs_fit [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) :
    ∀ reloc ∈ out.relocs,
      Linker.fieldWidth reloc.kind = 4 ∧ reloc.offset + 4 ≤ out.bytes.length ∧
        reloc.kind.isAbsolute = false :=
  fun reloc member => by
  obtain ⟨length, -, relocs⟩ := (assembled_of_ok h).2.2.2 sound
  have := relocs_fit_aux sound instrs 0 reloc (relocs ▸ member)
  exact ⟨this.1, by omega, this.2.2⟩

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
    simp only [List.length_nil, Nat.le_zero] at hk; subst hk; rfl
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

/-- The instruction after instruction `i` is at its offset plus its size. -/
public theorem offset_succ [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {i : Nat} {instr : I} (hget : instrs[i]? = some instr) :
    out.offsets.getD (i + 1) 0 = out.offsets.getD i 0 + asm.size instr := by
  have hlt : i < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [(assembled_of_ok h).1, offsets_getD asm instrs 0 _ hlt,
    offsets_getD asm instrs 0 _ (Nat.le_of_lt hlt), List.take_add_one, hget]
  simp

/-- The address after an instruction is its address plus its size. -/
public theorem codeAddr_succ [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {i : Nat} {instr : I} (hget : instrs[i]? = some instr)
    (placement : Placement) :
    SelTarget.codeAddr placement out (i + 1) =
      SelTarget.codeAddr placement out i + BitVec.ofNat 64 (asm.size instr) := by
  simp only [SelTarget.codeAddr, offset_succ h hget, BitVec.ofNat_add_ofNat, Nat.add_assoc]

/-- Every offset of an accepted function is a multiple of four. -/
public theorem offset_mod [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) (i : Nat) :
    out.offsets.getD i 0 % 4 = 0 := by
  rw [(assembled_of_ok h).1]
  by_cases hi : i ≤ instrs.length
  · rw [offsets_getD asm instrs 0 i hi, Nat.zero_add]
    induction instrs.take i with
    | nil => rfl
    | cons instr rest ih =>
      have := sound.size_mod instr; simp only [List.map_cons, List.sum_cons]; omega
  · simp [List.getD_eq_getElem?_getD, length_offsets, show instrs.length + 1 ≤ i by omega]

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

/-- The label of an accepted function's instruction `k` is at the offset of `k`. -/
public theorem label_offset [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {k : Nat} {instr : I} {label : Nat}
    (hget : instrs[k]? = some instr) (hlabel : asm.label? instr = some label) :
    findLabelOffset out.labels label = .ok (out.offsets.getD k 0) := by
  obtain ⟨hoffsets, hlabels, hd, -⟩ := assembled_of_ok h
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  have hlen : k < (asm.offsets instrs 0).length := by
    simp [length_offsets]; omega
  have hmem : ({ label, offset := out.offsets.getD k 0 } : LabelOffset) ∈ out.labels := by
    rw [hlabels, labelOffsets, List.mem_filterMap]
    refine
      ⟨_,
        List.getElem_mem (l := instrs.zip (asm.offsets instrs 0)) (n := k)
          (by
            simp [length_offsets]; omega),
        ?_⟩
    simp [hoffsets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, hlabel]
  have hnodup := (eraseDups_nodup (out.labels.map (·.label))).2 (by simpa [labelsDistinct] using hd)
  have hfind : out.labels.find? (·.label == label) = some ⟨label, out.offsets.getD k 0⟩ := by
    refine List.find?_eq_some_iff_append.mpr ⟨by simp, ?_⟩
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
    refine ⟨pre, post, hsplit, fun x hx => ?_⟩
    rw [hsplit, List.map_append, List.map_cons, List.nodup_append] at hnodup
    simpa using fun heq => hnodup.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) heq
  simp [findLabelOffset, hfind]

/-! ## Patching -/

/-- The field a relocation writes for a placement: the linker's field for the address of its
symbol. This is proof-only evidence. -/
@[expose] public def Patched (placement : Placement) (reloc : AsmReloc) (field : List UInt8) : Prop :=
  ∃ target,
    placement.symbolAddr reloc.symbol = some target ∧
      Linker.relocField ⟨reloc.kind, target, placement.codeBase + reloc.offset, reloc.addend⟩ true =
        .ok field

/-- One patch of `patchedBytes`. -/
@[expose] public def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let request : Linker.FieldRequest :=
    ⟨reloc.kind, target, placement.codeBase + reloc.offset, reloc.addend⟩
  let field ← (Linker.relocField request true).toOption
  some (Linker.patch bytes reloc.offset field)

/-- A patch of a field of four bytes inside the bytes writes those four bytes and keeps the
others. -/
private theorem patchStep_some {placement : Placement} {bytes out : List UInt8} {reloc : AsmReloc}
    (h : patchStep placement bytes reloc = some out) (hwidth : Linker.fieldWidth reloc.kind = 4)
    (hfit : reloc.offset + 4 ≤ bytes.length) :
    ∃ field,
      Patched placement reloc field ∧
        field.length = 4 ∧
        out.length = bytes.length ∧
        ∀ p,
          out[p]? =
            if reloc.offset ≤ p ∧ p < reloc.offset + 4 then field[p - reloc.offset]?
            else bytes[p]? := by
  simp only [patchStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨target, htarget, field, hfield, rfl⟩ := h
  have hok :=
    (show ∀ {e : Except String (List UInt8)}, e.toOption = some field → e = .ok field by
        intro e; cases e <;> simp [Except.toOption])
      hfield
  have hlen := (Linker.relocField_length hok).trans hwidth
  have fits :
    (⟨reloc.offset, field⟩ : Linker.Fix).offset +
        (⟨reloc.offset, field⟩ : Linker.Fix).field.length ≤
      bytes.length := by
    simp; omega
  refine ⟨field, ⟨target, htarget, hok⟩, hlen, Linker.patch_length fits, fun p => ?_⟩
  rw [Linker.patch_getElem? fits]
  simp [hlen]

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
    cases h; exact ⟨rfl, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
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
      obtain ⟨hoffset, hwidth, hsize⟩ := sound.reloc _ _ _ hr
      obtain ⟨field, hpatched, hflen, hmidLen, hmid⟩ := patchStep_some hfirst hwidth (by omega)
      obtain ⟨hlen, hkeep, hat⟩ := patchFold sound placement instrs _ _ _ hrest (by omega)
      have hout : ∀ p, p < start ∨ start + 4 ≤ p → middle[p]? = bytes[p]? := fun p hp => by
        rw [hmid];
        split <;>
          first
          | rfl
          | omega
      refine
        ⟨hlen.trans hmidLen, fun p hp => by rw [hkeep p (by omega), hout p (.inl hp)], fun k hk =>
          ?_⟩
      cases k with
      | zero =>
        simp only [PatchedAt, offsets, List.getD_cons_zero, List.getElem_cons_zero, hr]
        refine ⟨field, hpatched, List.prefix_iff_getElem?.mpr fun q hq => ?_⟩
        rw [List.getElem?_drop, hkeep _ (by omega), hmid]
        simp [hoffset, List.getElem?_eq_getElem hq, show q < 4 by omega]
      | succ k =>
        have hk' : k < instrs.length := by simpa using hk
        have hat' := hat k hk'
        simp only [PatchedAt, offsets, List.getD_cons_succ, List.getElem_cons_succ] at hat' ⊢
        split at hat' <;> rename_i hr' <;> simp only [hr']
        · intro p h1 h2; rw [hat' p h1 h2, hout p (.inr ?_)]
          rw [offsets_getD asm _ _ _ (by omega)] at h1; omega
        · exact hat'

/-- Patching an accepted function's relocations keeps the length and leaves of each instruction
what `PatchedAt` says, whose bytes begin at its offset with what it emits. -/
public theorem patched_of_ok [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) {placement : Placement} {bytes : List UInt8}
    (hpatch : patchedBytes placement out = some bytes) :
    bytes.length = out.bytes.length ∧
      ∀ k (hk : k < instrs.length),
        asm.Emits out.labels instrs[k] (out.offsets.getD k 0)
            (out.bytes.drop (out.offsets.getD k 0)) ∧
          asm.PatchedAt placement instrs[k] (out.offsets.getD k 0) out.bytes bytes := by
  obtain ⟨hoffsets, -, -, laid⟩ := assembled_of_ok h
  obtain ⟨_, hemits, hrelocs⟩ := laid sound
  obtain ⟨hplen, -, hat⟩ :=
    patchFold sound placement instrs 0 out.bytes bytes (by rwa [patchedBytes, hrelocs] at hpatch)
      (by omega)
  exact ⟨hplen, fun k hk => ⟨hemits k hk, hoffsets ▸ hat k hk⟩⟩

/-! ## Fetching placed bytes -/

/-- Bytes placed in memory at `base` where the machine may fetch them: they are there, executable,
below the end of the address space, and `base` is a multiple of four. This is proof-only
evidence. -/
public structure BytesPlaced (env : MachEnv) (mem : Memory) (base : Nat) (bytes : List UInt8) : Prop where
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

/-- The machine fetches four bytes that the placed bytes hold at a multiple of four. -/
public theorem BytesPlaced.fetch {env : MachEnv} {mem : Memory} {base : Nat} {bytes : List UInt8}
    (placed : BytesPlaced env mem base bytes) {at_ : Nat} (aligned : at_ % 4 = 0)
    {word : List UInt8} (hword : word <+: bytes.drop at_) (hlen : word.length = 4) :
    env.fetchBytes mem (BitVec.ofNat 64 (base + at_)) = some word := by
  have inside := hword.length_le
  have ⟨bytesAt, fetchable, noWrap, haligned⟩ := placed
  simp only [List.length_drop] at inside
  have hexec : env.executable (base + at_) 4 = true :=
    (List.all_eq_true.mpr fun i hi => by
      have :=
        List.all_eq_true.mp fetchable (at_ + i)
          (List.mem_range.mpr
            (by
              have := (List.mem_range.mp hi); omega))
      simpa [Nat.add_assoc] using this)
  simp only [MachEnv.fetchBytes, BitVec.toNat_ofNat, hexec, show (base + at_) % 4 = 0 by omega,
    Nat.mod_eq_of_lt (by omega : base + at_ < 2 ^ 64)]
  rw [List.prefix_iff_eq_take.mp hword, hlen, ← bytesAt]
  simp [List.ext_getElem_iff, Memory.readBytes, Nat.add_assoc]; omega

/-- **The machine fetches what an instruction without a relocation stands for.** At the address of
instruction `i` of a placed function plus `4 * j`, the machine fetches the encoding of the `j`th
machine instruction the instruction stands for. -/
public theorem Placed.fetch_plain [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {env : MachEnv}
    {mem : Memory} {placement : Placement} {instrs : List I} {out : AsmOut}
    (placed : asm.Placed env mem placement instrs out) {i : Nat} {instr : I}
    (hget : instrs[i]? = some instr) (noReloc : asm.relocAt instr (out.offsets.getD i 0) = none) :
    ∃ machInstrs,
      asm.machInstrsAt out.labels instr (out.offsets.getD i 0) = .ok machInstrs ∧
        ∀ j (h : j < machInstrs.length),
          ∃ word,
            asm.encode machInstrs[j] = some word ∧
              env.fetchBytes mem
                  (BitVec.ofNat 64 (placement.codeBase + (out.offsets.getD i 0 + 4 * j))) =
                some word := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  obtain ⟨⟨machInstrs, hmach, hwords⟩, hkeep⟩ :=
    (patched_of_ok sound placed.assembled hpatch).2 i hi
  simp only [PatchedAt, noReloc] at hkeep
  have hsize := sound.machInstrs_size _ _ _ _ hmach
  refine ⟨machInstrs, hmach, fun j hj => ?_⟩
  obtain ⟨word, henc, hword⟩ := hwords j hj
  have hfour := sound.encode_length _ _ henc
  refine
    ⟨word, henc,
      hplaced.fetch
        (by
          have := offset_mod sound placed.assembled i; omega)
        (List.prefix_iff_getElem?.mpr fun q hq => by
          rw [List.getElem?_drop, hkeep _ (by omega) (by omega)]
          simpa [Nat.add_assoc] using List.prefix_iff_getElem?.mp hword q hq)
        hfour⟩

/-- A symbol an accepted function's instruction relocates against has an address in every
placement whose patch succeeds, since patching looks every relocation's symbol up. -/
public theorem reloc_symbol [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} {placement : Placement} {bytes : List UInt8} (h : asm.assemble instrs = .ok out)
    (hpatch : patchedBytes placement out = some bytes) {i : Nat} {instr : I} {reloc : AsmReloc}
    (hget : instrs[i]? = some instr)
    (hreloc : asm.relocAt instr (out.offsets.getD i 0) = some reloc) :
    ∃ addr, placement.symbolAddr reloc.symbol = some addr := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  have hat := ((patched_of_ok sound h hpatch).2 i hi).2
  simp only [PatchedAt, hreloc] at hat; obtain ⟨_, ⟨addr, haddr, -⟩, -⟩ := hat; exact ⟨addr, haddr⟩

/-- **The machine fetches a relocation's field.** At the address of instruction `i` of a placed
function that asks for a relocation, the machine fetches the field the linker writes for the
relocation, which lies at the instruction's offset. -/
public theorem Placed.fetch_reloc [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {env : MachEnv}
    {mem : Memory} {placement : Placement} {instrs : List I} {out : AsmOut}
    (placed : asm.Placed env mem placement instrs out) {i : Nat} {instr : I} {reloc : AsmReloc}
    (hget : instrs[i]? = some instr)
    (hreloc : asm.relocAt instr (out.offsets.getD i 0) = some reloc) :
    ∃ field,
      Patched placement reloc field ∧
        reloc.offset = out.offsets.getD i 0 ∧
        env.fetchBytes mem (BitVec.ofNat 64 (placement.codeBase + out.offsets.getD i 0)) =
          some field := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
  have hat := ((patched_of_ok sound placed.assembled hpatch).2 i hi).2
  simp only [PatchedAt, hreloc] at hat
  obtain ⟨field, ⟨target, htarget, hok⟩, hfield⟩ := hat
  obtain ⟨hoffset, hwidth, -⟩ := sound.reloc _ _ _ hreloc
  exact
    ⟨field, ⟨target, htarget, hok⟩, hoffset,
      hplaced.fetch (offset_mod sound placed.assembled i) hfield
        ((Linker.relocField_length hok).trans hwidth)⟩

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
  · have := writable_iff.mp hwritable (a - addr) (by omega)
    rw [show addr + (a - addr) = a by omega] at this
    simp [this] at hnot
  · rfl

/-- A store keeps the regions and every byte that may not be written. -/
public theorem MemKept.of_storeWord {wordBits : Nat} {mem mem' : Memory} {count addr : Nat}
    {value : BitVec wordBits} (h : storeWord mem count addr value = some mem') :
    MemKept mem mem' := by
  obtain ⟨hwritable, rfl⟩ := storeWord_some.mp h
  exact MemKept.of_writeBytes _ hwritable (by simp [Memory.natBytes])

/-- A system call keeps the regions and every byte that may not be written, since it writes only
an output buffer that may be written. -/
public theorem MemKept.of_perform {R : Type} {wordBits : Nat} {abi : SyscallAbi R} {spec : SyscallSpec}
    {oracle : Oracle} {machine : SyscallMachine R wordBits} {effect : SyscallEffect wordBits}
    (h : abi.perform spec oracle machine = some effect) : MemKept machine.mem effect.mem := by
  simp only [SyscallAbi.perform, performService, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, number, -, _, -, args, -, outcome, hperform, _, -, rfl⟩ := h
  simp only [SyscallSpec.perform] at hperform
  split at hperform <;> cases hperform
  rename_i haccess
  split
  · exact ⟨rfl, fun _ _ => rfl⟩
  · rename_i buf hout
    simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
      List.cons_append, List.all_cons, Bool.and_eq_true] at haccess
    exact MemKept.of_writeBytes _ haccess.2.1 (List.length_take_le _ _)

/-- The machine runs from `state` to `final` in at most two steps before each of which the stack
pointer is as at the start, as `Laws.assembledRuns` asks of a step of `stepCode`. -/
@[expose] public def RunsTo (t : SelTarget) (env : t.Env) (state final : t.State) : Prop :=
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
    cases hrun; rfl⟩

/-- Two machine steps, the first of which keeps the stack pointer, are such a run. -/
public theorem runs_two {t : SelTarget} {env : t.Env} {state middle next : t.State}
    (first : t.step env state = some middle) (keeps : t.regs middle t.sp = t.regs state t.sp)
    (second : t.step env middle = some next) : t.RunsTo env state next :=
  ⟨2, Nat.le_refl _, by simp [stepN, first, second], fun k inner hk hrun => by
    match k, hk with
    | 0, _ =>
      cases hrun; rfl
    | 1, _ =>
      simp [stepN, first] at hrun; subst hrun; exact keeps⟩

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
public theorem perform_results {wordBits : Nat} {spec : SyscallSpec} {oracle : Oracle} {world : World}
    {mem : Memory} {vals : List (BitVec wordBits)} {outcome : CallOutcome wordBits}
    (h : spec.perform oracle world mem vals = some outcome) :
    outcome.results = [outcome.results.headD 0] := by
  unfold SyscallSpec.perform at h; split at h; · cases h
  simp only at h; split at h <;> cases h <;> rfl

/-- **A trap makes the system call the registers name.** From registers ready for a system call
that the shared model makes, the kernel's call has the model's result, memory and world, and it
ends the process exactly at an exit. -/
public theorem SyscallAbi.perform_ready {R : Type} {wordBits : Nat} {abi : SyscallAbi R}
    {spec : SyscallSpec} {oracle : Oracle} {machine : SyscallMachine R wordBits}
    {number : BitVec wordBits} {rest : List (BitVec wordBits)} {outcome : CallOutcome wordBits}
    (ready : abi.Ready machine.regs number rest)
    (h : spec.perform oracle machine.world machine.mem (number :: rest) = some outcome) :
    abi.perform spec oracle machine =
      some
        { result := outcome.results.headD 0, mem := outcome.mem, world := outcome.world,
          exitStatus :=
            if linuxSyscallExits number.toNat then some ((rest.headD 0).toNat % 256)
            else none } := by
  obtain ⟨native, hlt, hcanon, hreg⟩ := ready.numberReg
  have hargs : (abi.argRegs.take rest.length).mapM machine.regs = some rest :=
    mapM_regs _ _ _ (by simp [ready.fits]) fun i hi hi' => by
      simpa using
        ready.args i hi'
          (by
            simp at hi; omega)
  simp only [SyscallAbi.perform, performService, hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    hcanon, ready.arity, hargs, BitVec.ofNat_toNat, BitVec.setWidth_eq, h, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  rw [perform_results h]; rfl

/-- Registers ready for `svc` or `ecall`, under the kernel's generic numbering with six argument
registers, are ready for the kernel. -/
public theorem SyscallAbi.ready_of {R : Type} {wordBits : Nat} {abi : SyscallAbi R}
    {regs : R → Option (BitVec wordBits)} {vals : List (BitVec wordBits)}
    (hcanon : abi.canonical = genericCanonical) (hlen : abi.argRegs.length = 6)
    (h :
      ∃ number rest native,
        vals = number :: rest ∧
          genericCanonical native = some number.toNat ∧
          regs abi.numberReg = some (BitVec.ofNat wordBits native) ∧
          linuxSyscallArity number.toNat = some rest.length ∧
          ∀ i (h : i < rest.length) (h' : i < abi.argRegs.length),
            regs abi.argRegs[i] = some rest[i])
    (h32 : 32 ≤ wordBits) : ∃ number rest, vals = number :: rest ∧ abi.Ready regs number rest := by
  obtain ⟨number, rest, native, rfl, hgeneric, hreg, harity, hargs⟩ := h
  have hlt32 : native < 2 ^ 32 := by
    revert hgeneric; unfold genericCanonical;
    split <;> intro hgeneric <;>
      first
      | (simp only [Option.some.injEq] at hgeneric; omega)
      | cases hgeneric
      | omega
  have hlt : native < 2 ^ wordBits :=
    Nat.lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) h32)
  have : rest.length ≤ 6 := by
    unfold linuxSyscallArity at harity; split at harity <;> simp at harity <;> omega
  exact ⟨number, rest, rfl, ⟨native, hlt, hcanon ▸ hgeneric, hreg⟩, harity, by omega, hargs⟩

end Millipede.Backend
