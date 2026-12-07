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
linker writes. A target gives the facts of `FixedAsm.Sound` about its assembler, and its decoder
then reads back what the machine runs.

The proofs rest on `assembled_of_ok`, which reads the two loops of `FixedAsm.assemble` into the
bytes each instruction emits, laid end to end at the offsets `offsets_getD` sums, and on
`patchFold`, which says that patching relocations that lie apart writes each field in its place and
keeps every other byte. `label_offset` finds a label's offset, and `offset_zero`, `offset_succ` and
`offset_mod` lay out the offsets. The memory laws `MemKept.of_storeWord` and `MemKept.of_perform`
say that a store and a system call keep the code.
-/

@[expose] public section

namespace Millipede.Backend

namespace FixedAsm

variable {I M : Type}

/-- The bytes an instruction at an offset assembles to: the encodings of the machine instructions
it stands for, in order. This is proof-only evidence. -/
def Emits (asm : FixedAsm I M) (labels : List LabelOffset) (instr : I) (offset : Nat)
    (chunk : List UInt8) : Prop :=
  ∃ (machInstrs : List M) (words : List (List UInt8)),
    asm.machInstrsAt labels instr offset = .ok machInstrs ∧ words.length = machInstrs.length ∧
    (∀ j (h : j < machInstrs.length) (h' : j < words.length), asm.encode machInstrs[j] = some words[j]) ∧
    chunk = words.flatten

/-- The inner loop of `assemble`, over the machine instructions of one instruction, appends their
encodings. The loop's body is any function that appends one encoding or fails. -/
theorem encodeLoop {enc : M → Option (List UInt8)}
    {body : ForInStep (Array UInt8) → M → Except String (ForInStep (Array UInt8))}
    (hbody : ∀ bytes machInstr step, body (.yield bytes) machInstr = .ok step →
      ∃ word, enc machInstr = some word ∧ step = .yield (bytes ++ word.toArray)) :
    ∀ (machInstrs : List M) (bytes : Array UInt8) step,
      machInstrs.foldlM body (.yield bytes) = .ok step →
      ∃ words : List (List UInt8), words.length = machInstrs.length ∧
        (∀ j (h : j < machInstrs.length) (h' : j < words.length), enc machInstrs[j] = some words[j]) ∧
        step = .yield (bytes ++ words.flatten.toArray)
  | [], bytes, step, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨[], rfl, by simp, by simp⟩
  | machInstr :: rest, bytes, step, h => by
    simp only [List.foldlM_cons] at h
    cases hfirst : body (.yield bytes) machInstr with
    | error e => simp [hfirst] at h; cases h
    | ok first =>
      obtain ⟨word, hword, rfl⟩ := hbody _ _ _ hfirst
      simp only [hfirst] at h
      obtain ⟨words, hlen, henc, rfl⟩ := encodeLoop hbody rest _ _ h
      refine ⟨word :: words, by simp [hlen], fun j h h' => ?_, by simp⟩
      cases j with
      | zero => simpa using hword
      | succ j => simpa using henc j (by simpa using h) (by simpa using h')

/-- The outer loop of `assemble`, over the instructions and their offsets, appends the bytes each
instruction emits and the relocation each asks for. The loop's body is any function that does so
for one instruction or fails. -/
theorem emitLoop {asm : FixedAsm I M} {labels : List LabelOffset}
    {body : ForInStep (Array UInt8 × Array AsmReloc) → I × Nat →
      Except String (ForInStep (Array UInt8 × Array AsmReloc))}
    (hbody : ∀ bytes relocs pair step, body (.yield (bytes, relocs)) pair = .ok step →
      ∃ chunk, asm.Emits labels pair.1 pair.2 chunk ∧
        step = .yield (bytes ++ chunk.toArray, relocs ++ (asm.relocAt pair.1 pair.2).toList.toArray)) :
    ∀ (pairs : List (I × Nat)) (bytes : Array UInt8) (relocs : Array AsmReloc) step,
      pairs.foldlM body (.yield (bytes, relocs)) = .ok step →
      ∃ chunks : List (List UInt8), chunks.length = pairs.length ∧
        (∀ k (h : k < pairs.length) (h' : k < chunks.length),
          asm.Emits labels pairs[k].1 pairs[k].2 chunks[k]) ∧
        step = .yield (bytes ++ chunks.flatten.toArray,
          relocs ++ (pairs.filterMap fun pair => asm.relocAt pair.1 pair.2).toArray)
  | [], bytes, relocs, step, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨[], rfl, by simp, by simp⟩
  | pair :: rest, bytes, relocs, step, h => by
    simp only [List.foldlM_cons] at h
    cases hfirst : body (.yield (bytes, relocs)) pair with
    | error e => simp [hfirst] at h; cases h
    | ok first =>
      obtain ⟨chunk, hchunk, rfl⟩ := hbody _ _ _ _ hfirst
      simp only [hfirst] at h
      obtain ⟨chunks, hlen, hemits, rfl⟩ := emitLoop hbody rest _ _ _ h
      refine ⟨chunk :: chunks, by simp [hlen], fun k h h' => ?_, ?_⟩
      · cases k with
        | zero => simpa using hchunk
        | succ k => simpa using hemits k (by simpa using h) (by simpa using h')
      · cases hr : asm.relocAt pair.1 pair.2 <;> simp [hr]

/-- What `assemble` gives when it accepts a function: the offsets and labels it computes, labels
that are distinct, the bytes each instruction emits laid end to end, and the relocations its
instructions ask for in order. This is proof-only evidence. -/
structure Assembled [Repr I] (asm : FixedAsm I M) (instrs : List I) (out : AsmOut) : Prop where
  /-- the offsets are `offsets` from 0 -/
  offsets : out.offsets = asm.offsets instrs 0
  /-- the labels are `labelOffsets` -/
  labels : out.labels = asm.labelOffsets instrs
  /-- no label is defined twice -/
  distinct : labelsDistinct out.labels = true
  /-- the bytes are each instruction's in turn -/
  chunks : ∃ chunks : List (List UInt8), chunks.length = instrs.length ∧
    (∀ k (h : k < instrs.length) (h' : k < chunks.length),
      asm.Emits out.labels instrs[k] (out.offsets.getD k 0) chunks[k]) ∧
    out.bytes = chunks.flatten
  /-- the relocations are those the instructions ask for -/
  relocs : out.relocs = (instrs.zip (asm.offsets instrs 0)).filterMap fun pair =>
    asm.relocAt pair.1 pair.2

/-- The offsets of a list of instructions are one more than the instructions. -/
theorem length_offsets (asm : FixedAsm I M) :
    ∀ (instrs : List I) (start : Nat), (asm.offsets instrs start).length = instrs.length + 1
  | [], _ => rfl
  | _ :: rest, start => by simp [offsets, length_offsets asm rest]

/-- **What `assemble` gives.** An accepted function's bytes are the encodings of its instructions'
machine instructions, at the offsets and with the labels and relocations `assemble` computes. The
proof reads the two loops of `assemble` with `encodeLoop` and `emitLoop`. -/
theorem assembled_of_ok [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) : asm.Assembled instrs out := by
  unfold FixedAsm.assemble at h
  simp only [List.forIn_eq_foldlM] at h
  split at h
  · cases h
  rename_i hdistinct
  simp only [bind, Except.bind, Functor.map, Except.map] at h
  split at h
  · cases h
  rename_i step hloop
  split at hloop
  · cases hloop
  rename_i forStep hfold
  cases hloop
  cases h
  obtain ⟨chunks, hlen, hemits, hstep⟩ := emitLoop (asm := asm) (labels := asm.labelOffsets instrs)
    (by
      intro bytes relocs pair step hstep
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
      obtain ⟨encs, hencLen, henc, rfl⟩ := encodeLoop (enc := asm.encode)
        (by
          intro bytes machInstr step hone
          simp only at hone
          split at hone
          · rename_i word hword; cases hone; exact ⟨word, hword, rfl⟩
          · cases hone) _ _ _ hwordFold
      refine ⟨encs.flatten, ⟨machInstrs, encs, hmach, hencLen, henc, rfl⟩, ?_⟩
      split at hstep <;> cases hstep
      · simp_all
      · rename_i hnone; cases hr : asm.relocAt pair.1 pair.2 <;> simp_all) _ _ _ _ hfold
  cases hstep
  have hzip : (instrs.zip (asm.offsets instrs 0)).length = instrs.length := by
    simp [length_offsets]
  refine ⟨rfl, rfl, by simpa using hdistinct, ⟨chunks, hlen.trans hzip, fun k h h' => ?_, by simp⟩,
    by simp⟩
  have := hemits k (by omega) h'
  simp only [List.getElem_zip] at this
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [length_offsets]; omega :
    k < (asm.offsets instrs 0).length)] using this

/-! ## Offsets and labels -/

/-- What a target's fixed-width assembler keeps: machine instructions of four bytes, an
instruction's size the bytes of what it stands for, and a relocation only on an instruction of
four bytes, at its offset, with a field of four bytes. This is proof-only evidence. -/
structure Sound (asm : FixedAsm I M) : Prop where
  /-- a machine instruction encodes to four bytes -/
  encode_length : ∀ machInstr word, asm.encode machInstr = some word → word.length = 4
  /-- an instruction's size is four bytes for each machine instruction it stands for -/
  machInstrs_size : ∀ labels instr offset machInstrs,
    asm.machInstrsAt labels instr offset = .ok machInstrs → 4 * machInstrs.length = asm.size instr
  /-- every size is a multiple of four -/
  size_mod : ∀ instr, asm.size instr % 4 = 0
  /-- a relocation is at its instruction's offset, of four bytes, on an instruction of four -/
  reloc : ∀ instr offset reloc, asm.relocAt instr offset = some reloc →
    reloc.offset = offset ∧ Linker.fieldWidth reloc.kind = 4 ∧ asm.size instr = 4

/-- The offset of instruction `k` is the sum of the sizes before it. -/
theorem offsets_getD (asm : FixedAsm I M) :
    ∀ (instrs : List I) (start k : Nat), k ≤ instrs.length →
      (asm.offsets instrs start).getD k 0 = start + ((instrs.take k).map asm.size).sum
  | [], start, k, hk => by simp_all [offsets]
  | instr :: rest, start, 0, _ => by simp [offsets]
  | instr :: rest, start, k + 1, hk => by
    simp only [offsets, List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [offsets_getD asm rest _ k (by simpa using hk)]
    omega

/-- The instructions and their offsets: each pair's offset plus its instruction's size is at most
every later pair's offset, and every pair's offset is at least the start. -/
theorem zip_offsets (asm : FixedAsm I M) :
    ∀ (instrs : List I) (start : Nat),
      (∀ pair ∈ instrs.zip (asm.offsets instrs start), start ≤ pair.2) ∧
      (instrs.zip (asm.offsets instrs start)).Pairwise fun a b => a.2 + asm.size a.1 ≤ b.2
  | [], _ => by simp [offsets]
  | instr :: rest, start => by
    obtain ⟨hge, hpair⟩ := zip_offsets asm rest (start + asm.size instr)
    simp only [offsets, List.zip_cons_cons, List.mem_cons, List.pairwise_cons, forall_eq_or_imp]
    exact ⟨⟨Nat.le_refl _, fun pair hp => by have := hge pair hp; omega⟩,
      fun pair hp => hge pair hp, hpair⟩

/-- The first instruction of an accepted function is at its first byte. -/
theorem offset_zero [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) : out.offsets.getD 0 0 = 0 := by
  rw [(assembled_of_ok h).offsets]
  cases instrs <;> rfl

/-- The instruction after instruction `i` is at its offset plus its size. -/
theorem offset_succ [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {i : Nat} {instr : I} (hget : instrs[i]? = some instr) :
    out.offsets.getD (i + 1) 0 = out.offsets.getD i 0 + asm.size instr := by
  have hlt : i < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [(assembled_of_ok h).offsets, offsets_getD asm instrs 0 _ hlt,
    offsets_getD asm instrs 0 _ (Nat.le_of_lt hlt), List.take_add_one, hget]
  simp

/-- The address after an instruction is its address plus its size. -/
theorem codeAddr_succ [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {i : Nat} {instr : I} (hget : instrs[i]? = some instr)
    (placement : Placement) :
    SelTarget.codeAddr placement out (i + 1) =
      SelTarget.codeAddr placement out i + BitVec.ofNat 64 (asm.size instr) := by
  simp only [SelTarget.codeAddr, offset_succ h hget, BitVec.ofNat_add_ofNat, Nat.add_assoc]

/-- Every offset of an accepted function is a multiple of four. -/
theorem offset_mod [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) (i : Nat) : out.offsets.getD i 0 % 4 = 0 := by
  rw [(assembled_of_ok h).offsets]
  by_cases hi : i ≤ instrs.length
  · rw [offsets_getD asm instrs 0 i hi, Nat.zero_add]
    induction instrs.take i with
    | nil => rfl
    | cons instr rest ih =>
      have := sound.size_mod instr
      simp only [List.map_cons, List.sum_cons]
      omega
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [length_offsets]; omega)]
    rfl

/-- Erasing duplicates never lengthens a list. -/
theorem length_eraseDups_le {α : Type} [BEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: as, hn => by
    simp only [List.eraseDups_cons, List.length_cons]
    have := length_eraseDups_le n (as.filter fun b => !b == a)
      (by have := List.length_filter_le (fun b => !b == a) as; simp at hn; omega)
    have := List.length_filter_le (fun b => !b == a) as
    omega

/-- A list whose duplicates `eraseDups` finds none of has no duplicates. -/
theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length = l.length → l.Nodup
  | _, [], _, _ => List.nodup_nil
  | n + 1, a :: as, hn, h => by
    simp only [List.eraseDups_cons, List.length_cons] at h
    have hle := length_eraseDups_le n (as.filter fun b => !b == a)
      (by have := List.length_filter_le (fun b => !b == a) as; simp at hn; omega)
    have hall : (as.filter fun b => !b == a).length = as.length := by
      have := List.length_filter_le (fun b => !b == a) as; omega
    have hkeep := List.length_filter_eq_length_iff.mp hall
    rw [List.filter_eq_self.mpr hkeep] at h
    refine List.nodup_cons.mpr ⟨fun hmem => by simpa using hkeep a hmem,
      nodup_of_eraseDups n as (by simp at hn; omega) (by omega)⟩

/-- In a list whose keys are distinct, looking a member's key up finds the member. -/
theorem find?_key {α : Type} (key : α → Nat) :
    ∀ (l : List α) (entry : α), (l.map key).Nodup → entry ∈ l →
      l.find? (key · == key entry) = some entry
  | [], _, _, hmem => by cases hmem
  | first :: rest, entry, hnodup, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hne : key first ≠ key entry := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem hrest)
      simp [hne, find?_key key rest entry hnodup.2 hrest]

/-- The label of an accepted function's instruction `k` is at the offset of `k`. -/
theorem label_offset [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {k : Nat} {instr : I} {label : Nat}
    (hget : instrs[k]? = some instr) (hlabel : asm.label? instr = some label) :
    findLabelOffset out.labels label = .ok (out.offsets.getD k 0) := by
  have assembled := assembled_of_ok h
  have hlt : k < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlen : k < (asm.offsets instrs 0).length := by simp [length_offsets]; omega
  have hmem : ({ label, offset := out.offsets.getD k 0 } : LabelOffset) ∈ out.labels := by
    rw [assembled.labels, labelOffsets, List.mem_filterMap]
    refine ⟨(instrs[k], (asm.offsets instrs 0)[k]), ?_, ?_⟩
    · have := List.getElem_mem (l := instrs.zip (asm.offsets instrs 0)) (n := k)
        (by simp [length_offsets]; omega)
      simpa using this
    simp [assembled.offsets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      (List.getElem?_eq_some_iff.mp hget).2, hlabel]
  have hnodup : (out.labels.map (·.label)).Nodup := by
    have hd := assembled.distinct
    simp only [labelsDistinct, beq_iff_eq] at hd
    exact nodup_of_eraseDups _ _ (Nat.le_refl _) (by simpa using hd)
  simp [findLabelOffset, find?_key (·.label) _ _ hnodup hmem]

/-! ## The bytes of each instruction -/

/-- An element of a flattened list, found by the list it lies in and its index there. -/
theorem getElem?_flatten_at {α : Type} :
    ∀ (lists : List (List α)) (k q : Nat) (hk : k < lists.length), q < lists[k].length →
      lists.flatten[((lists.take k).map List.length).sum + q]? = lists[k][q]?
  | [], _, _, hk, _ => absurd hk (by simp)
  | first :: rest, 0, q, _, hq => by
    simp only [List.getElem_cons_zero] at hq
    simp [List.getElem?_append_left hq]
  | first :: rest, k + 1, q, hk, hq => by
    have := getElem?_flatten_at rest k q (by simpa using hk) (by simpa using hq)
    simp only [List.flatten_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getElem_cons_succ]
    rw [List.getElem?_append_right (by omega)]
    simpa [Nat.add_assoc] using this

/-- Lists of four elements each have four for each list in all. -/
theorem sum_lengths_four {α : Type} :
    ∀ (lists : List (List α)), (∀ l ∈ lists, l.length = 4) →
      (lists.map List.length).sum = 4 * lists.length
  | [], _ => rfl
  | first :: rest, h => by
    have := sum_lengths_four rest fun l hl => h l (by simp [hl])
    simp only [List.map_cons, List.sum_cons, h first (by simp), List.length_cons]
    omega

/-- The bytes an instruction emits are as many as its size. -/
theorem Emits.length {asm : FixedAsm I M} (sound : asm.Sound) {labels : List LabelOffset}
    {instr : I} {offset : Nat} {chunk : List UInt8} (h : asm.Emits labels instr offset chunk) :
    chunk.length = asm.size instr := by
  obtain ⟨machInstrs, words, hmach, hlen, henc, rfl⟩ := h
  rw [← sound.machInstrs_size _ _ _ _ hmach, ← hlen, List.length_flatten]
  refine sum_lengths_four words fun word hword => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hword
  exact sound.encode_length _ _ (henc j (by omega) hj)

/-- The bytes of instruction `k` of an accepted function, and their place: it stands for machine
instructions that encode to words, and the word of the `j`th lies at the offset of `k` plus
`4 * j`, inside the bytes. -/
theorem bytes_at [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) {k : Nat} {instr : I}
    (hget : instrs[k]? = some instr) :
    out.offsets.getD k 0 + asm.size instr ≤ out.bytes.length ∧
    ∃ (machInstrs : List M) (words : List (List UInt8)),
      asm.machInstrsAt out.labels instr (out.offsets.getD k 0) = .ok machInstrs ∧
      words.length = machInstrs.length ∧
      ∀ j (h : j < machInstrs.length) (h' : j < words.length),
        asm.encode machInstrs[j] = some words[j] ∧
        ∀ q, q < 4 → out.bytes[out.offsets.getD k 0 + 4 * j + q]? = words[j][q]? := by
  have assembled := assembled_of_ok h
  obtain ⟨chunks, hlen, hemits, hbytes⟩ := assembled.chunks
  have hk : k < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hinstr : instrs[k] = instr := (List.getElem?_eq_some_iff.mp hget).2
  -- the chunks are as long as the instructions' sizes
  have hsizes : chunks.map List.length = instrs.map asm.size :=
    List.ext_getElem (by simp [hlen]) fun i h1 h2 => by
      simpa using (hemits i (by simpa using h2) (by simpa using h1)).length sound
  have hoffset : out.offsets.getD k 0 = ((chunks.take k).map List.length).sum := by
    rw [assembled.offsets, offsets_getD asm instrs 0 k (Nat.le_of_lt hk), List.map_take,
      List.map_take, hsizes, Nat.zero_add]
  have hemit := hemits k hk (by omega)
  have hchunkLen := hemit.length sound
  rw [hinstr] at hemit hchunkLen
  refine ⟨?_, ?_⟩
  · -- the instruction's bytes end inside the bytes
    have hsplit := congrArg (fun l => (l.map List.length).sum) (List.take_append_drop (k + 1) chunks)
    simp only [List.map_append, List.sum_append, List.take_add_one, List.getElem?_eq_getElem
      (show k < chunks.length by omega), Option.toList_some, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hsplit
    rw [hbytes, List.length_flatten, ← hsplit, hoffset, ← hchunkLen]
    omega
  obtain ⟨machInstrs, words, hmach, hwordsLen, henc, hchunk⟩ := hemit
  refine ⟨machInstrs, words, hmach, hwordsLen, fun j hj hj' => ⟨henc j hj hj', fun q hq => ?_⟩⟩
  have hfour : ∀ w ∈ words, w.length = 4 := fun w hw => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact sound.encode_length _ _ (henc i (by omega) hi)
  have hwordLen := hfour _ (List.getElem_mem hj')
  have hinner := getElem?_flatten_at words j q hj' (by omega)
  rw [sum_lengths_four _ fun w hw => hfour w (List.mem_of_mem_take hw),
    List.length_take, Nat.min_eq_left (by omega)] at hinner
  have hk' : k < chunks.length := by omega
  have houter := getElem?_flatten_at chunks k (4 * j + q) hk' (by rw [hchunkLen, ← sound.machInstrs_size _ _ _ _ hmach]; omega)
  rw [hbytes, hoffset, Nat.add_assoc, houter, hchunk, hinner]

/-! ## Patching -/

/-- The linker's request for the field of a relocation against a symbol at `target`. -/
def relocRequest (placement : Placement) (reloc : AsmReloc) (target : Nat) : Linker.FieldRequest :=
  { kind := reloc.kind, target, place := placement.codeBase + reloc.offset, addend := reloc.addend }

/-- The field a relocation writes for a placement: the linker's field for the address of its
symbol. This is proof-only evidence. -/
def Patched (placement : Placement) (reloc : AsmReloc) (field : List UInt8) : Prop :=
  ∃ target, placement.symbolAddr reloc.symbol = some target ∧
    Linker.relocField (relocRequest placement reloc target) true = .ok field

/-- One patch of `patchedBytes`. -/
def patchStep (placement : Placement) (bytes : List UInt8) (reloc : AsmReloc) :
    Option (List UInt8) := do
  let target ← placement.symbolAddr reloc.symbol
  let field ← (Linker.relocField (relocRequest placement reloc target) true).toOption
  some (Linker.patch bytes reloc.offset field)

/-- A field the linker writes is as wide as its kind says. -/
theorem relocField_length {request : Linker.FieldRequest} {field : List UInt8}
    (h : Linker.relocField request true = .ok field) :
    field.length = Linker.fieldWidth request.kind := by
  have holds := Linker.relocField_holds h
  unfold Linker.FieldHolds at holds
  split at holds <;> rename_i hkind <;> simp [hkind, Linker.fieldWidth, holds.1]

/-- A patch of a field of four bytes inside the bytes writes those four bytes and keeps the
others. -/
theorem patchStep_some {placement : Placement} {bytes out : List UInt8} {reloc : AsmReloc}
    (h : patchStep placement bytes reloc = some out) (hwidth : Linker.fieldWidth reloc.kind = 4)
    (hfit : reloc.offset + 4 ≤ bytes.length) :
    ∃ field, Patched placement reloc field ∧ field.length = 4 ∧ out.length = bytes.length ∧
      ∀ p, out[p]? = if reloc.offset ≤ p ∧ p < reloc.offset + 4 then field[p - reloc.offset]?
        else bytes[p]? := by
  simp only [patchStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨target, htarget, field, hfield, rfl⟩ := h
  have hok : Linker.relocField (relocRequest placement reloc target) true = .ok field := by
    revert hfield; cases Linker.relocField (relocRequest placement reloc target) true <;>
      simp [Except.toOption]
  have hlen := (relocField_length hok).trans hwidth
  have fits : (⟨reloc.offset, field⟩ : Linker.Fix).offset +
      (⟨reloc.offset, field⟩ : Linker.Fix).field.length ≤ bytes.length := by simp; omega
  refine ⟨field, ⟨target, htarget, hok⟩, hlen, Linker.patch_length fits, fun p => ?_⟩
  rw [show Linker.patch bytes reloc.offset field =
    Linker.patch bytes (⟨reloc.offset, field⟩ : Linker.Fix).offset
      (⟨reloc.offset, field⟩ : Linker.Fix).field from rfl, Linker.patch_getElem? fits]
  simp [hlen]

/-- Patching relocations of four bytes inside the bytes, in increasing order and apart, keeps the
length and every byte outside their fields, and leaves each relocation's field in its place. -/
theorem patchFold (placement : Placement) :
    ∀ (relocs : List AsmReloc) (start bytes : List UInt8),
      relocs.foldlM (patchStep placement) start = some bytes →
      (∀ reloc ∈ relocs, Linker.fieldWidth reloc.kind = 4 ∧ reloc.offset + 4 ≤ start.length) →
      relocs.Pairwise (fun a b => a.offset + 4 ≤ b.offset) →
      bytes.length = start.length ∧
      (∀ p, (∀ reloc ∈ relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p) → bytes[p]? = start[p]?) ∧
      ∀ reloc ∈ relocs, ∃ field, Patched placement reloc field ∧
        ∀ q, q < 4 → bytes[reloc.offset + q]? = field[q]?
  | [], start, bytes, h, _, _ => by cases h; simp
  | reloc :: rest, start, bytes, h, hfit, hsorted => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨middle, hfirst, hrest⟩ := h
    have ⟨hwidth, hin⟩ := hfit reloc (by simp)
    obtain ⟨field, hpatched, hlen, hmidLen, hmid⟩ := patchStep_some hfirst hwidth hin
    rw [List.pairwise_cons] at hsorted
    obtain ⟨hlenRest, hkeep, hfields⟩ := patchFold placement rest middle bytes hrest
      (fun r hr => ⟨(hfit r (by simp [hr])).1, hmidLen ▸ (hfit r (by simp [hr])).2⟩) hsorted.2
    refine ⟨hlenRest.trans hmidLen, fun p hp => ?_, fun r hr => ?_⟩
    · rw [hkeep p fun r hr => hp r (by simp [hr]), hmid p]
      have := hp reloc (by simp)
      simp [show ¬ (reloc.offset ≤ p ∧ p < reloc.offset + 4) by omega]
    · rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨field, hpatched, fun q hq => ?_⟩
        rw [hkeep _ fun r' hr' => .inl (by have := hsorted.1 r' hr'; omega), hmid]
        simp [hq]
      · exact hfields r hr

/-- An instruction's bytes end at or before the offset of every later instruction. -/
theorem offset_apart [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {a b : Nat} (hab : a < b) (hb : b < instrs.length)
    {instr : I} (hget : instrs[a]? = some instr) :
    out.offsets.getD a 0 + asm.size instr ≤ out.offsets.getD b 0 := by
  have hlen : (instrs.zip (asm.offsets instrs 0)).length = instrs.length := by
    simp [length_offsets]
  have := List.pairwise_iff_getElem.mp (zip_offsets asm instrs 0).2 a b (by omega) (by omega) hab
  have hoffs : (asm.offsets instrs 0).length = instrs.length + 1 := length_offsets asm instrs 0
  simp only [List.getElem_zip] at this
  rw [(assembled_of_ok h).offsets, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simpa [(List.getElem?_eq_some_iff.mp hget).2] using this

/-! ## Fetching placed bytes -/

/-- Bytes placed in memory at `base` where the machine may fetch them: they are there, executable,
below the end of the address space, and `base` is a multiple of four. This is proof-only
evidence. -/
structure BytesPlaced (env : MachEnv) (mem : Memory) (base : Nat) (bytes : List UInt8) : Prop where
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
structure Placed [Repr I] (asm : FixedAsm I M) (env : MachEnv) (mem : Memory)
    (placement : Placement) (instrs : List I) (out : AsmOut) : Prop where
  /-- the assembler accepted the instructions -/
  assembled : asm.assemble instrs = .ok out
  /-- the patched bytes are placed at the code address -/
  placed : ∃ bytes, patchedBytes placement out = some bytes ∧
    BytesPlaced env mem placement.codeBase bytes

/-- The machine fetches the four placed bytes at a multiple of four inside them. -/
theorem BytesPlaced.fetch {env : MachEnv} {mem : Memory} {base : Nat} {bytes : List UInt8}
    (placed : BytesPlaced env mem base bytes) {at_ : Nat} (aligned : at_ % 4 = 0)
    (inside : at_ + 4 ≤ bytes.length) {word : List UInt8}
    (hword : ∀ q, q < 4 → bytes[at_ + q]? = word[q]?) (hlen : word.length = 4) :
    env.fetchBytes mem (BitVec.ofNat 64 (base + at_)) = some word := by
  have hpc : (BitVec.ofNat 64 (base + at_)).toNat = base + at_ := by
    simp only [BitVec.toNat_ofNat]; have := placed.noWrap; omega
  have hexec : env.executable (base + at_) 4 = true := by
    have := placed.fetchable
    simp only [MachEnv.executable, List.all_eq_true, List.mem_range] at this ⊢
    intro i hi
    simpa [Nat.add_assoc] using this (at_ + i) (by omega)
  have haligned := placed.aligned
  simp only [MachEnv.fetchBytes, hpc, hexec, Bool.not_true, Bool.or_false, bne_iff_ne, ne_eq,
    show (base + at_) % 4 = 0 by omega, not_true_eq_false, ite_false,
    Option.some.injEq]
  apply List.ext_getElem? fun q => ?_
  by_cases hq : q < 4
  · rw [← hword q hq, ← placed.bytesAt]
    simp [Memory.readBytes, hq, show at_ + q < bytes.length by omega, Nat.add_assoc]
  · simp [Memory.readBytes, hq, List.getElem?_eq_none (show word.length ≤ q by omega)]

/-- The relocations of an accepted function lie inside its bytes, in increasing order and apart,
each of four bytes at the offset of an instruction of four bytes that asks for it. -/
theorem relocs_apart [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} (h : asm.assemble instrs = .ok out) :
    (∀ reloc ∈ out.relocs, Linker.fieldWidth reloc.kind = 4 ∧
      ∃ k instr, instrs[k]? = some instr ∧ asm.relocAt instr (out.offsets.getD k 0) = some reloc ∧
        reloc.offset = out.offsets.getD k 0 ∧ asm.size instr = 4 ∧
        reloc.offset + 4 ≤ out.bytes.length) ∧
    out.relocs.Pairwise (fun a b => a.offset + 4 ≤ b.offset) := by
  have assembled := assembled_of_ok h
  have hlen : instrs.length ≤ (asm.offsets instrs 0).length := by simp [length_offsets]
  refine ⟨fun reloc hreloc => ?_, ?_⟩
  · rw [assembled.relocs, List.mem_filterMap] at hreloc
    obtain ⟨pair, hpair, hat⟩ := hreloc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpair
    simp only [List.getElem_zip] at hat
    have hkI : k < instrs.length := by simp at hk; omega
    have hoff : out.offsets.getD k 0 = (asm.offsets instrs 0)[k] := by
      simp [assembled.offsets, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega :
        k < (asm.offsets instrs 0).length)]
    obtain ⟨hoffset, hwidth, hsize⟩ := sound.reloc _ _ _ hat
    have hinside := (bytes_at sound h (List.getElem?_eq_getElem hkI)).1
    refine ⟨hwidth, k, instrs[k], List.getElem?_eq_getElem hkI, hoff ▸ hat, hoff ▸ hoffset, hsize,
      by rw [hoffset, ← hoff]; omega⟩
  · rw [assembled.relocs, List.pairwise_filterMap]
    refine (zip_offsets asm instrs 0).2.imp fun {a b} hab ra hra rb hrb => ?_
    obtain ⟨ha, -, hsize⟩ := sound.reloc _ _ _ (Option.mem_def.mp hra)
    obtain ⟨hb, -, -⟩ := sound.reloc _ _ _ (Option.mem_def.mp hrb)
    omega

/-- **The machine fetches what an instruction without a relocation stands for.** At the address of
instruction `i` of a placed function plus `4 * j`, the machine fetches the encoding of the `j`th
machine instruction the instruction stands for. The proof finds the bytes with `bytes_at`, which
no relocation's field covers because fields lie in the bytes of the other instructions. -/
theorem Placed.fetch_plain [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {env : MachEnv}
    {mem : Memory} {placement : Placement} {instrs : List I} {out : AsmOut}
    (placed : asm.Placed env mem placement instrs out) {i : Nat} {instr : I}
    (hget : instrs[i]? = some instr) (noReloc : asm.relocAt instr (out.offsets.getD i 0) = none) :
    ∃ machInstrs, asm.machInstrsAt out.labels instr (out.offsets.getD i 0) = .ok machInstrs ∧
      ∀ j (h : j < machInstrs.length), ∃ word, asm.encode machInstrs[j] = some word ∧
        env.fetchBytes mem (BitVec.ofNat 64 (placement.codeBase + (out.offsets.getD i 0 + 4 * j))) =
          some word := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  have h := placed.assembled
  obtain ⟨hinside, machInstrs, words, hmach, hwordsLen, hwords⟩ := bytes_at sound h hget
  obtain ⟨hrelocs, hsorted⟩ := relocs_apart sound h
  obtain ⟨hlen, hkeep, -⟩ := patchFold placement out.relocs out.bytes bytes hpatch
    (fun r hr => have ⟨hw, _, _, _, _, _, _, hfit⟩ := hrelocs r hr; ⟨hw, hfit⟩) hsorted
  have hsize := sound.machInstrs_size _ _ _ _ hmach
  have hi : i < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨machInstrs, hmach, fun j hj => ⟨words[j], (hwords j hj (by omega)).1, ?_⟩⟩
  -- every relocation's field lies in another instruction's bytes
  have apart : ∀ p, out.offsets.getD i 0 ≤ p → p < out.offsets.getD i 0 + asm.size instr →
      ∀ reloc ∈ out.relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p := by
    intro p hlow hhigh reloc hreloc
    obtain ⟨-, k, other, hother, hat, hoffset, hotherSize, -⟩ := hrelocs reloc hreloc
    have hk : k < instrs.length := (List.getElem?_eq_some_iff.mp hother).1
    have hne : k ≠ i := by rintro rfl; simp_all
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := offset_apart h hlt hi hother; omega
    · have := offset_apart h hgt hk hget; omega
  refine BytesPlaced.fetch hplaced (by have := offset_mod sound h i; omega)
    (by rw [hlen]; omega) (fun q hq => ?_) (sound.encode_length _ _ (hwords j hj (by omega)).1)
  rw [hkeep _ (apart _ (by omega) (by omega))]
  exact (hwords j hj (by omega)).2 q hq

/-- The relocation an accepted function's instruction asks for is among its relocations. -/
theorem reloc_mem [Repr I] {asm : FixedAsm I M} {instrs : List I} {out : AsmOut}
    (h : asm.assemble instrs = .ok out) {i : Nat} {instr : I} {reloc : AsmReloc}
    (hget : instrs[i]? = some instr)
    (hreloc : asm.relocAt instr (out.offsets.getD i 0) = some reloc) : reloc ∈ out.relocs := by
  have assembled := assembled_of_ok h
  have hi : i < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [assembled.relocs, List.mem_filterMap]
  refine ⟨(instr, (asm.offsets instrs 0)[i]'(by simp [length_offsets]; omega)), ?_, ?_⟩
  · have := List.getElem_mem (l := instrs.zip (asm.offsets instrs 0)) (n := i)
      (by simp [length_offsets]; omega)
    simpa [(List.getElem?_eq_some_iff.mp hget).2] using this
  · simpa [assembled.offsets, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (asm.offsets instrs 0).length by
        simp [length_offsets]; omega)] using hreloc

/-- A symbol an accepted function's instruction relocates against has an address in every
placement whose patch succeeds, since patching looks every relocation's symbol up. -/
theorem reloc_symbol [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {instrs : List I}
    {out : AsmOut} {placement : Placement} {bytes : List UInt8}
    (h : asm.assemble instrs = .ok out) (hpatch : patchedBytes placement out = some bytes)
    {i : Nat} {instr : I} {reloc : AsmReloc} (hget : instrs[i]? = some instr)
    (hreloc : asm.relocAt instr (out.offsets.getD i 0) = some reloc) :
    ∃ addr, placement.symbolAddr reloc.symbol = some addr := by
  obtain ⟨hrelocs, hsorted⟩ := relocs_apart sound h
  obtain ⟨-, -, hfields⟩ := patchFold placement out.relocs out.bytes bytes hpatch
    (fun r hr => have ⟨hw, _, _, _, _, _, _, hfit⟩ := hrelocs r hr; ⟨hw, hfit⟩) hsorted
  obtain ⟨_, ⟨addr, haddr, -⟩, -⟩ := hfields reloc (reloc_mem h hget hreloc)
  exact ⟨addr, haddr⟩

/-- **The machine fetches a relocation's field.** At the address of instruction `i` of a placed
function that asks for a relocation, the machine fetches the field the linker writes for the
relocation, which lies at the instruction's offset. -/
theorem Placed.fetch_reloc [Repr I] {asm : FixedAsm I M} (sound : asm.Sound) {env : MachEnv}
    {mem : Memory} {placement : Placement} {instrs : List I} {out : AsmOut}
    (placed : asm.Placed env mem placement instrs out) {i : Nat} {instr : I} {reloc : AsmReloc}
    (hget : instrs[i]? = some instr)
    (hreloc : asm.relocAt instr (out.offsets.getD i 0) = some reloc) :
    ∃ field, Patched placement reloc field ∧ reloc.offset = out.offsets.getD i 0 ∧
      env.fetchBytes mem (BitVec.ofNat 64 (placement.codeBase + out.offsets.getD i 0)) =
        some field := by
  obtain ⟨bytes, hpatch, hplaced⟩ := placed.placed
  have h := placed.assembled
  have assembled := assembled_of_ok h
  obtain ⟨hrelocs, hsorted⟩ := relocs_apart sound h
  obtain ⟨hlen, -, hfields⟩ := patchFold placement out.relocs out.bytes bytes hpatch
    (fun r hr => have ⟨hw, _, _, _, _, _, _, hfit⟩ := hrelocs r hr; ⟨hw, hfit⟩) hsorted
  have hmem := reloc_mem h hget hreloc
  obtain ⟨field, hpatched, hfield⟩ := hfields reloc hmem
  obtain ⟨hoffset, hwidth, hsize⟩ := sound.reloc _ _ _ hreloc
  obtain ⟨target, -, hok⟩ := id hpatched
  refine ⟨field, hpatched, hoffset, BytesPlaced.fetch hplaced (offset_mod sound h i)
    (by have := (bytes_at sound h hget).1; omega) (fun q hq => hoffset ▸ hfield q hq)
    ((relocField_length hok).trans hwidth)⟩

end FixedAsm

/-! ## Writes that keep the code -/

/-- An address plus the difference of another address from it is the other address. -/
theorem ofNat_add_ofInt_sub (base addr target : Nat) :
    BitVec.ofNat 64 (base + addr) + BitVec.ofInt 64 ((target : Int) - addr) =
      BitVec.ofNat 64 (base + target) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega


/-- The four bytes of a word are the little-endian bytes of its number, as the linker writes a
field. -/
theorem wordBytes_eq_le (word : BitVec 32) : wordBytes word = Elf.le 4 word.toNat := by
  simp [wordBytes, Elf.le, Memory.natBytes, List.range_succ]

namespace SelTarget

/-- Writing bytes into memory that may be written keeps the regions and every byte that may not
be written. -/
theorem MemKept.of_writeBytes {mem : Memory} {addr count : Nat} (data : List UInt8)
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
theorem MemKept.of_storeWord {mem mem' : Memory} {count addr : Nat} {value : BitVec 64}
    (h : storeWord mem count addr value = some mem') : MemKept mem mem' := by
  obtain ⟨hwritable, rfl⟩ := storeWord_some.mp h
  exact MemKept.of_writeBytes _ hwritable (by simp [Memory.natBytes])

/-- A system call keeps the regions and every byte that may not be written, since it writes only
an output buffer that may be written. -/
theorem MemKept.of_perform {R : Type} {abi : SyscallAbi R} {spec : SyscallSpec} {oracle : Oracle}
    {machine : SyscallMachine R} {effect : SyscallEffect}
    (h : abi.perform spec oracle machine = some effect) : MemKept machine.mem effect.mem := by
  simp only [SyscallAbi.perform, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, _, number, -, _, -, args, -, outcome, hperform, _, -, rfl⟩ := h
  simp only [SyscallSpec.perform] at hperform
  split at hperform
  · rename_i haccess
    cases hperform
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i buf hout
      simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
        List.cons_append, List.all_cons, Bool.and_eq_true] at haccess
      exact MemKept.of_writeBytes _ haccess.2.1 (List.length_take_le _ _)
  · cases hperform

/-- The machine runs from `state` to `final` in steps before each of which the stack pointer is
as at the start, as `Laws.assembledRuns` asks of a step of `stepCode`. -/
def RunsTo (t : SelTarget) (env : t.Env) (state final : t.State) : Prop :=
  ∃ steps, t.stepN env steps state = some final ∧
    ∀ k inner, k < steps → t.stepN env k state = some inner → t.regs inner t.sp = t.regs state t.sp

/-- One machine step is such a run. -/
theorem runs_one {t : SelTarget} {env : t.Env} {state next : t.State}
    (h : t.step env state = some next) : t.RunsTo env state next :=
  ⟨1, by simp [stepN, h], fun k inner hk hrun => by
    obtain rfl : k = 0 := by omega
    cases hrun; rfl⟩

/-- Two machine steps, the first of which keeps the stack pointer, are such a run. -/
theorem runs_two {t : SelTarget} {env : t.Env} {state middle next : t.State}
    (first : t.step env state = some middle) (keeps : t.regs middle t.sp = t.regs state t.sp)
    (second : t.step env middle = some next) : t.RunsTo env state next :=
  ⟨2, by simp [stepN, first, second], fun k inner hk hrun => by
    match k, hk with
    | 0, _ => cases hrun; rfl
    | 1, _ => simp [stepN, first] at hrun; subst hrun; exact keeps⟩

/-- The index `labelIndex` finds holds an instruction that is the label to the target. -/
theorem labelIndex_ctl {t : SelTarget} {code : List t.Instr} {l k : Nat}
    (h : t.labelIndex code l = some k) : ∃ instr, code[k]? = some instr ∧ t.ctl instr = .label l := by
  unfold labelIndex at h
  obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨code[k], List.getElem?_eq_getElem hlt, ?_⟩
  split at hp
  · rename_i hctl
    simp only [beq_iff_eq] at hp
    exact hp ▸ hctl
  · cases hp

end SelTarget

/-! ## System calls -/

/-- The registers `regs` hold the number and arguments of a system call as `abi` reads them: the
number register a number of the kernel's that names `number`, and the argument registers the
words `rest`, as many as the call takes. This is proof-only evidence. -/
structure SyscallAbi.Ready {R : Type} (abi : SyscallAbi R) (regs : R → Option (BitVec 64))
    (number : BitVec 64) (rest : List (BitVec 64)) : Prop where
  /-- the number register holds a number of the kernel's that names `number` -/
  numberReg : ∃ native, native < 2 ^ 64 ∧ abi.canonical native = some number.toNat ∧
    regs abi.numberReg = some (BitVec.ofNat 64 native)
  /-- the call takes as many arguments as `rest` holds -/
  arity : linuxSyscallArity number.toNat = some rest.length
  /-- there are enough argument registers -/
  fits : rest.length ≤ abi.argRegs.length
  /-- the argument registers hold `rest` -/
  args : ∀ i (h : i < rest.length) (h' : i < abi.argRegs.length), regs abi.argRegs[i] = some rest[i]

/-- Reading registers that hold given words, one by one, gives the words. -/
theorem mapM_regs {R : Type} (regs : R → Option (BitVec 64)) :
    ∀ (names : List R) (words : List (BitVec 64)), names.length = words.length →
      (∀ i (h : i < names.length) (h' : i < words.length), regs names[i] = some words[i]) →
      names.mapM regs = some words
  | [], [], _, _ => rfl
  | name :: names, word :: words, hlen, h => by
    have hfirst := h 0 (by simp) (by simp)
    have hrest := mapM_regs regs names words (by simpa using hlen) fun i hi hi' =>
      h (i + 1) (by simpa using hi) (by simpa using hi')
    simp only [List.getElem_cons_zero] at hfirst
    simp [List.mapM_cons, hfirst, hrest]
  | [], _ :: _, hlen, _ | _ :: _, [], hlen, _ => by simp at hlen

/-- A system call that `SyscallSpec.perform` makes gives one result word. -/
theorem perform_results {spec : SyscallSpec} {oracle : Oracle} {world : World} {mem : Memory}
    {vals : List (BitVec 64)} {outcome : CallOutcome 64}
    (h : spec.perform oracle world mem vals = some outcome) :
    outcome.results = [outcome.results.headD 0] := by
  unfold SyscallSpec.perform at h
  split at h
  · cases h
  · simp only at h
    split at h <;> cases h
    rfl

/-- **A trap makes the system call the registers name.** From registers ready for a system call
that the shared model makes, the kernel's call has the model's result, memory and world, and it
ends the process exactly at an exit. -/
theorem SyscallAbi.perform_ready {R : Type} {abi : SyscallAbi R} {spec : SyscallSpec}
    {oracle : Oracle} {machine : SyscallMachine R} {number : BitVec 64} {rest : List (BitVec 64)}
    {outcome : CallOutcome 64} (ready : abi.Ready machine.regs number rest)
    (h : spec.perform oracle machine.world machine.mem (number :: rest) = some outcome) :
    abi.perform spec oracle machine =
      some { result := outcome.results.headD 0, mem := outcome.mem, world := outcome.world,
             exitStatus := if linuxSyscallExits number.toNat then
               some ((rest.headD 0).toNat % 256) else none } := by
  obtain ⟨native, hlt, hcanon, hreg⟩ := ready.numberReg
  have hargs : (abi.argRegs.take rest.length).mapM machine.regs = some rest :=
    mapM_regs _ _ _ (by simp [ready.fits]) fun i hi hi' => by
      simpa using ready.args i hi' (by simp at hi; omega)
  have hresults := perform_results h
  simp only [SyscallAbi.perform, hreg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hcanon,
    ready.arity, hargs, BitVec.ofNat_toNat, BitVec.setWidth_eq, h, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def]
  rw [hresults]
  rfl

/-- A number of the kernel's generic table that names a call is below `2^64`. -/
theorem genericCanonical_lt {native number : Nat} (h : genericCanonical native = some number) :
    native < 2 ^ 64 := by
  unfold genericCanonical at h
  split at h <;> first | omega | cases h

/-- A modelled system call takes at most three arguments. -/
theorem linuxSyscallArity_le {number arity : Nat} (h : linuxSyscallArity number = some arity) :
    arity ≤ 3 := by
  unfold linuxSyscallArity at h
  split at h <;> cases h <;> omega

/-- Registers ready for `svc` or `ecall`, under the kernel's generic numbering with six argument
registers, are ready for the kernel. -/
theorem SyscallAbi.ready_of {R : Type} {abi : SyscallAbi R} {regs : R → Option (BitVec 64)}
    {vals : List (BitVec 64)} (hcanon : abi.canonical = genericCanonical)
    (hlen : abi.argRegs.length = 6)
    (h : ∃ number rest native, vals = number :: rest ∧
      genericCanonical native = some number.toNat ∧
      regs abi.numberReg = some (BitVec.ofNat 64 native) ∧
      linuxSyscallArity number.toNat = some rest.length ∧
      ∀ i (h : i < rest.length) (h' : i < abi.argRegs.length), regs abi.argRegs[i] = some rest[i]) :
    ∃ number rest, vals = number :: rest ∧ abi.Ready regs number rest := by
  obtain ⟨number, rest, native, rfl, hgeneric, hreg, harity, hargs⟩ := h
  have := linuxSyscallArity_le harity
  exact ⟨number, rest, rfl, ⟨native, genericCanonical_lt hgeneric, hcanon ▸ hgeneric, hreg⟩,
    harity, by omega, hargs⟩

end Millipede.Backend
