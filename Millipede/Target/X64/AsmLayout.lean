module

public import Millipede.Target.X64.Asm
public import Millipede.Target.X64.Sem
public import Millipede.Target.X64.RoundTrip

/-!
# The layout of assembled code

Lemmas about the code `assemble` gives, which `Millipede.Target.X64.AsmRuns` uses to show that
the machine runs it as its instructions. `AsmOut.holds_at` reads the layout of one instruction off
the assembler's check, `offsets_mono` orders the offsets, `fetch_at` fetches and decodes an
instruction from placed code, `patch_preserves` shows that patching a relocation field leaves the
bytes outside it alone, and `execPlain_rip` shows that a plain instruction's effect does not
depend on the address it falls through to.
-/

@[expose] public section

namespace Millipede.X64

/-! ## Reading placed code -/

/-- Each byte of placed code is in memory at its address. -/
theorem byte_placed (mem : Memory) (base : Nat) (bytes : List UInt8)
    (placed : mem.readBytes base bytes.length = bytes) (i : Nat) (h : i < bytes.length) :
    mem.bytes (base + i) = bytes[i] := by
  have := congrArg (·[i]?) placed
  simpa [Memory.readBytes, h] using this

/-- The bytes read from placed code at an offset are the code's bytes from that offset. -/
theorem readBytes_placed (mem : Memory) (base : Nat) (bytes : List UInt8)
    (placed : mem.readBytes base bytes.length = bytes) (offset count : Nat)
    (fits : offset + count ≤ bytes.length) :
    mem.readBytes (base + offset) count = (bytes.drop offset).take count := by
  apply List.ext_getElem
  · simp [Memory.readBytes]; omega
  · intro i h1 _
    simp only [Memory.readBytes, List.length_map, List.length_range] at h1
    simp [Memory.readBytes, Nat.add_assoc, byte_placed mem base bytes placed (offset + i) (by omega)]

/-- Reading `count + more` bytes reads `count` bytes and then `more`. -/
theorem readBytes_add (mem : Memory) (addr count more : Nat) :
    mem.readBytes addr (count + more) =
      mem.readBytes addr count ++ mem.readBytes (addr + count) more := by
  simp [Memory.readBytes, List.range_add, Function.comp_def, Nat.add_assoc]

/-- Executable code is executable from each of its offsets. -/
theorem executable_sub (env : MachEnv) (base length offset count : Nat)
    (fetchable : executable env base length = true) (fits : offset + count ≤ length) :
    executable env (base + offset) count = true := by
  simp only [executable, List.all_eq_true, List.mem_range] at fetchable ⊢
  intro i hi
  simpa [Nat.add_assoc] using fetchable (offset + i) (by omega)

/-- What placed code is: its bytes in memory at `base`, executable, below the end of the address
space. This is proof-only evidence. -/
structure Placed (env : MachEnv) (mem : Memory) (base : Nat) (bytes : List UInt8) : Prop where
  /-- the bytes are in memory at `base` -/
  bytesAt : mem.readBytes base bytes.length = bytes
  /-- the machine may fetch them -/
  fetchable : executable env base bytes.length = true
  /-- they end below `2^64` -/
  noWrap : base + bytes.length < 2 ^ 64

/-- The machine fetches from placed code, at an offset that holds the encoding of a machine
instruction, that instruction. The proof reads the bytes at `rip`, which start with the encoding,
and decodes them by the round trip. -/
theorem fetch_at (env : MachEnv) (state : MachState) (base offset : Nat) (bytes enc : List UInt8)
    (instr : MachInstr) (placed : Placed env state.mem base bytes)
    (hrip : state.rip = BitVec.ofNat 64 (base + offset)) (henc : encode instr = some enc)
    (hlen : enc.length ≤ maxInstrLength) (hfit : offset + enc.length ≤ bytes.length)
    (hslice : (bytes.drop offset).take enc.length = enc) :
    fetch env state = some { instr, length := enc.length } := by
  have hripNat : state.rip.toNat = base + offset := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := placed.noWrap; omega)]
  have hread : state.mem.readBytes (base + offset) maxInstrLength =
      enc ++ state.mem.readBytes (base + offset + enc.length) (maxInstrLength - enc.length) := by
    rw [show maxInstrLength = enc.length + (maxInstrLength - enc.length) by omega, readBytes_add,
      readBytes_placed state.mem base bytes placed.bytesAt offset enc.length hfit, hslice]
    simp
  simp [fetch, hripNat, hread, decode_encode instr enc _ henc,
    executable_sub env base bytes.length offset enc.length placed.fetchable hfit]

/-! ## Patching relocation fields -/

/-- Writing four bytes at `offset` keeps the length and every byte outside the field. -/
theorem patch_preserves (bytes field : List UInt8) (offset : Nat) (hfield : field.length = 4)
    (hfit : offset + 4 ≤ bytes.length) :
    (bytes.take offset ++ field ++ bytes.drop (offset + 4)).length = bytes.length ∧
      ∀ p, p < offset ∨ offset + 4 ≤ p →
        (bytes.take offset ++ field ++ bytes.drop (offset + 4))[p]? = bytes[p]? := by
  refine ⟨by simp [hfield]; omega, fun p hp => ?_⟩
  rcases hp with hp | hp
  · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take]
    simp [hp]
  · rw [List.getElem?_append_right (by simp [hfield]; omega), List.getElem?_drop]
    congr 1
    simp [hfield]
    omega

/-- A fold of patches, each of which keeps the length and the bytes outside its field, keeps
every byte outside all the fields. -/
theorem foldlM_patch (f : List UInt8 → AsmReloc → Option (List UInt8))
    (hf : ∀ bytes reloc out, f bytes reloc = some out → reloc.offset + 4 ≤ bytes.length →
      out.length = bytes.length ∧
        ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]?)
    (relocs : List AsmReloc) (init result : List UInt8) (h : relocs.foldlM f init = some result)
    (hfit : ∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length) (p : Nat)
    (hp : ∀ reloc ∈ relocs, p < reloc.offset ∨ reloc.offset + 4 ≤ p) :
    result.length = init.length ∧ result[p]? = init[p]? := by
  induction relocs generalizing init with
  | nil => simp at h; simp [h]
  | cons reloc rest ih =>
    simp only [List.foldlM_cons] at h
    cases hstep : f init reloc with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨hlen, hkeep⟩ := hf init reloc mid hstep (hfit reloc (by simp))
      obtain ⟨hlen', hkeep'⟩ := ih mid h (fun r hr => hlen ▸ hfit r (by simp [hr]))
        (fun r hr => hp r (by simp [hr]))
      exact ⟨hlen'.trans hlen, hkeep'.trans (hkeep p (hp reloc (by simp)))⟩

/-! ## Plain instructions -/

/-- A plain instruction other than `ret` has the same effect whatever address it falls through
to, apart from `rip`. -/
theorem execPlain_rip (state : MachState) (next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execPlain state next' instr = (execPlain state next instr).map fun t => { t with rip := next' } := by
  cases instr <;> simp [execPlain, Function.comp_def] at hret ⊢
  -- `div`, whose divisor may be zero
  split
  · simp
  · cases state.regs _ <;> cases state.regs .rax <;> simp
    split <;> simp

/-! ## The checked layout -/

/-- The layout the assembler checks, as separate facts. This is proof-only evidence. -/
structure AsmOut.Layout (out : AsmOut) (instrs : List Instr) : Prop where
  /-- one offset for each instruction and one for the end -/
  length : out.offsets.length = instrs.length + 1
  /-- the last offset is the end of the bytes -/
  last : out.offsets.getD instrs.length 0 = out.bytes.length
  /-- each instruction is laid out right between its offset and the next -/
  instrOk : ∀ index instr, instrs[index]? = some instr →
    out.instrOk instr (out.offsets.getD index 0) (out.offsets.getD (index + 1) 0) = true
  /-- the relocations are those the instructions ask for -/
  relocs : out.relocs = out.expectedRelocs instrs
  /-- no label is listed twice -/
  labelsNodup : (out.labels.map (·.label)).Nodup

/-- The assembler's check gives the layout. -/
theorem AsmOut.layout_of_holds (out : AsmOut) (instrs : List Instr) (h : out.holds instrs = true) :
    out.Layout instrs := by
  simp only [AsmOut.holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨hlen, hlast⟩, hall⟩, hrelocs⟩, hnodup⟩ := h
  refine ⟨hlen, hlast, fun index instr hget => ?_, hrelocs, hnodup⟩
  have hlt : index < instrs.length := by
    rcases List.getElem?_eq_some_iff.mp hget with ⟨h, _⟩; exact h
  have := hall index hlt
  rwa [List.getD_eq_getElem?_getD, hget, Option.getD_some] at this

/-- An instruction's offset is at most the next one's. -/
theorem AsmOut.instrOk_le (out : AsmOut) (instr : Instr) (offset next : Nat)
    (h : out.instrOk instr offset next = true) : offset ≤ next := by
  unfold AsmOut.instrOk at h
  split at h
  · simp at h; omega
  · split at h
    · split at h
      · simp at h; omega
      · cases h
    · cases h

/-- The offsets increase along the instructions. -/
theorem AsmOut.Layout.mono {out : AsmOut} {instrs : List Instr} (layout : out.Layout instrs)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ instrs.length) :
    out.offsets.getD i 0 ≤ out.offsets.getD j 0 := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction gap with
  | zero => exact Nat.le_refl _
  | succ gap ih =>
    have hlt : i + gap < instrs.length := by omega
    exact Nat.le_trans (ih (by omega) (by omega))
      (out.instrOk_le _ _ _ (layout.instrOk (i + gap) instrs[i + gap] (List.getElem?_eq_getElem hlt)))

/-- Every offset is within the bytes. -/
theorem AsmOut.Layout.le_length {out : AsmOut} {instrs : List Instr} (layout : out.Layout instrs)
    (i : Nat) (hi : i ≤ instrs.length) : out.offsets.getD i 0 ≤ out.bytes.length :=
  layout.last ▸ layout.mono i instrs.length hi (Nat.le_refl _)

/-- Whether an instruction asks for a relocation. -/
def Instr.hasReloc : Instr → Bool
  | .call _ => true
  | .leaSym _ _ _ => true
  | _ => false

/-- Each relocation's field lies within the bytes of an instruction that asks for one. -/
theorem AsmOut.Layout.reloc_field {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (reloc : AsmReloc) (hmem : reloc ∈ out.relocs) :
    ∃ index instr, instrs[index]? = some instr ∧ instr.hasReloc = true ∧
      out.offsets.getD index 0 ≤ reloc.offset ∧
      reloc.offset + 4 ≤ out.offsets.getD (index + 1) 0 := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap] at hmem
  obtain ⟨⟨instr, index⟩, hzip, hreloc⟩ := hmem
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  have hok := layout.instrOk index instr hzip
  refine ⟨index, instr, hzip, ?_⟩
  cases instr <;> simp [relocAt] at hreloc <;> subst hreloc
  · simp [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned, leBytes, Instr.hasReloc] at hok ⊢
    omega
  · simp [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned, leBytes, leaRelLength,
      Instr.hasReloc] at hok ⊢
    omega

/-- In a list of labels with no label twice, looking a listed label up finds its entry. -/
theorem find_label (labels : List LabelOffset) (nodup : (labels.map (·.label)).Nodup)
    (entry : LabelOffset) (hmem : entry ∈ labels) :
    labels.find? (·.label == entry.label) = some entry := by
  induction labels with
  | nil => cases hmem
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    rw [List.find?_cons]
    by_cases hhead : head = entry
    · simp [hhead]
    · have hrest : entry ∈ rest := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hhead
        · exact h
      have hlabel : (head.label == entry.label) = false := by
        simpa using fun heq => nodup.1 ⟨entry, hrest, heq.symm⟩
      simp only [hlabel, ih nodup.2 hrest]

/-- The offset of a jump's label, as the machine instruction of the jump reads it, is the offset
of the instruction `label`. -/
theorem AsmOut.Layout.label_offset {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (label target : Nat)
    (htarget : instrs[target]? = some (.label label)) :
    out.labels.find? (·.label == label) =
      some { label, offset := out.offsets.getD target 0 } := by
  have hok := layout.instrOk target _ htarget
  simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  exact find_label out.labels layout.labelsNodup _ hok.2

end Millipede.X64
