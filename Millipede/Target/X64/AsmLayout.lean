module

public import Millipede.Target.X64.Asm
public import Millipede.Target.X64.Sem
public import Millipede.Target.X64.RoundTrip
public import Millipede.Target.X64.SelectCorrect

/-!
# The layout of assembled code

`AsmOut.layout_of_holds` reads the layout off the assembler's check, `fetch_at` fetches and
decodes an instruction from placed code, and `foldlM_patch` proves that patching relocation
fields preserves bytes outside those fields.
-/

namespace Millipede.X64

/-! ## Reading placed code -/

/-- Reading `count + more` bytes reads `count` bytes and then `more`. -/
private theorem readBytes_add (mem : Memory) (addr count more : Nat) :
    mem.readBytes addr (count + more) =
      mem.readBytes addr count ++ mem.readBytes (addr + count) more := by
  simp [Memory.readBytes, List.range_add, Function.comp_def, Nat.add_assoc]

/-- Inputs describing an instruction fetch from placed code at `offset`. This is data. -/
public structure FetchSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- current machine state -/
  state : MachState
  /-- placement of the assembled code -/
  placement : Backend.Placement
  /-- byte offset of the instruction within `bytes` -/
  offset : Nat
  /-- placed code bytes -/
  bytes : List UInt8
  /-- encoded bytes of `instr` -/
  enc : List UInt8
  /-- decoded machine instruction expected at `offset` -/
  instr : MachInstr

/-- Preconditions ensuring that `site` holds an encoded instruction at `site.offset` in placed
executable code. This is proof-only evidence. -/
public structure FetchReady (site : FetchSite) : Prop where
  /-- `site.bytes` are placed at `site.placement.codeBase` in executable memory -/
  placed : CodePlaced site.env site.state.mem site.placement site.bytes
  /-- `rip` points to `site.placement.codeBase + site.offset` -/
  rip : site.state.rip = BitVec.ofNat 64 (site.placement.codeBase + site.offset)
  /-- `site.enc` is the encoding of `site.instr` -/
  encoded : encode site.instr = some site.enc
  /-- the encoding fits within the maximum instruction length -/
  lenLe : site.enc.length ≤ maxInstrLength
  /-- the encoding fits within `site.bytes` starting at `site.offset` -/
  fits : site.offset + site.enc.length ≤ site.bytes.length
  /-- slicing `site.bytes` at `site.offset` recovers `site.enc` -/
  slice : (site.bytes.drop site.offset).take site.enc.length = site.enc

/-- The machine fetches, at an offset of placed code that holds an encoding, what it encodes. -/
public theorem fetch_at (site : FetchSite) (ready : FetchReady site) :
    fetch site.env site.state = some { instr := site.instr, length := site.enc.length } := by
  have hnoWrap := ready.placed.noWrap
  have hfits := ready.fits
  have hlenLe := ready.lenLe
  have hripNat : site.state.rip.toNat = site.placement.codeBase + site.offset := by
    rw [ready.rip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hencAt :
    site.state.mem.readBytes (site.placement.codeBase + site.offset) site.enc.length =
      site.enc := by
    have hreadLen :
      (site.state.mem.readBytes (site.placement.codeBase + site.offset) site.enc.length).length =
        ((site.bytes.drop site.offset).take site.enc.length).length := by
      simp [Memory.readBytes]
      omega
    refine Eq.trans (List.ext_getElem hreadLen fun i h1 _ => ?_) ready.slice
    have hbyte := congrArg (·[site.offset + i]?) ready.placed.bytesAt
    simp only [Memory.readBytes, List.length_map, List.length_range] at h1
    simpa [Memory.readBytes, Nat.add_assoc, show site.offset + i < site.bytes.length by omega] using
      hbyte
  have hread :
    site.state.mem.readBytes (site.placement.codeBase + site.offset) maxInstrLength =
      site.enc ++
        site.state.mem.readBytes (site.placement.codeBase + site.offset + site.enc.length)
          (maxInstrLength - site.enc.length) := by
    rw [show maxInstrLength = site.enc.length + (maxInstrLength - site.enc.length) by omega,
      readBytes_add, hencAt]
    simp
  have hexec :
    executable site.env (site.placement.codeBase + site.offset) site.enc.length = true := by
    have fetchable := ready.placed.fetchable
    simp only [executable, List.all_eq_true, List.mem_range] at fetchable ⊢
    intro i hi
    simpa [Nat.add_assoc] using fetchable (site.offset + i) (by omega)
  simp [fetch, hripNat, hread, decode_encode site.instr site.enc _ ready.encoded, hexec]

/-! ## Patching relocation fields -/

/-- Writing four bytes at `offset` keeps the length and every byte outside the field. -/
public theorem patch_preserves (bytes field : List UInt8) (offset : Nat) (hfield : field.length = 4)
    (hfit : offset + 4 ≤ bytes.length) :
    (bytes.take offset ++ field ++ bytes.drop (offset + 4)).length = bytes.length ∧
      ∀ p,
        p < offset ∨ offset + 4 ≤ p →
          (bytes.take offset ++ field ++ bytes.drop (offset + 4))[p]? = bytes[p]? := by
  have hlen : (bytes.take offset ++ field ++ bytes.drop (offset + 4)).length = bytes.length := by
    simp [hfield]
    omega
  refine ⟨hlen, fun p hp => ?_⟩
  rcases hp with hp | hp
  · have hleft : p < (bytes.take offset).length := by
      simp
      omega
    rw [List.append_assoc, List.getElem?_append_left hleft, List.getElem?_take]
    simp [hp]
  · have hright : (bytes.take offset ++ field).length ≤ p := by
      simp [hfield]
      omega
    rw [List.getElem?_append_right hright, List.getElem?_drop]
    congr 1
    simp [hfield]
    omega

/-- A single relocation patch step `f` keeps the byte length and every byte outside the patched
4-byte field. This is proof-only evidence. -/
public structure PatchStepKeeps (f : List UInt8 → AsmReloc → Option (List UInt8)) : Prop where
  /-- patching an in-bounds relocation keeps total length and bytes outside `[offset, offset + 4)` -/
  keeps :
    ∀ bytes reloc out,
      f bytes reloc = some out →
        reloc.offset + 4 ≤ bytes.length →
        out.length = bytes.length ∧
          ∀ pos, pos < reloc.offset ∨ reloc.offset + 4 ≤ pos → out[pos]? = bytes[pos]?

/-- Preconditions for `foldlM_patch`, packaging the successful fold, relocation bounds, and
disjointness of position `pos` from every relocation field. This is proof-only evidence. -/
public structure PatchFoldReady (f : List UInt8 → AsmReloc → Option (List UInt8))
    (relocs : List AsmReloc) (init result : List UInt8) (pos : Nat) : Prop where
  /-- each single patch step preserves length and outside bytes -/
  stepKeeps : PatchStepKeeps f
  /-- folding `f` over `relocs` from `init` produces `result` -/
  folded : relocs.foldlM f init = some result
  /-- every relocation field lies inside `init` -/
  fits : ∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length
  /-- position `pos` lies outside every relocation field -/
  apart : ∀ reloc ∈ relocs, pos < reloc.offset ∨ reloc.offset + 4 ≤ pos

/-- A fold of patches that each keep the bytes outside their field keeps those bytes. -/
public theorem foldlM_patch {f : List UInt8 → AsmReloc → Option (List UInt8)}
    {relocs : List AsmReloc} {init result : List UInt8} {pos : Nat}
    (ready : PatchFoldReady f relocs init result pos) :
    result.length = init.length ∧ result[pos]? = init[pos]? := by
  induction relocs generalizing init with
  | nil =>
    have hfold := ready.folded
    simp at hfold
    simp [hfold]
  | cons reloc rest ih =>
    have hfold := ready.folded
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hfold
    obtain ⟨mid, hstep, hrest⟩ := hfold
    obtain ⟨hlen, hkeep⟩ := ready.stepKeeps.keeps init reloc mid hstep (ready.fits reloc (by simp))
    have restFits : ∀ r ∈ rest, r.offset + 4 ≤ mid.length := by
      intro r hr
      rw [hlen]
      exact ready.fits r (by simp [hr])
    obtain ⟨hlen', hkeep'⟩ :=
      ih {
          stepKeeps := ready.stepKeeps
          folded := hrest
          fits := restFits
          apart := fun r hr => ready.apart r (by simp [hr]) }
    exact ⟨hlen'.trans hlen, hkeep'.trans (hkeep pos (ready.apart reloc (by simp)))⟩

/-! ## Plain instructions -/

/-- A plain instruction other than `ret` runs alike whatever address it falls through to. -/
public theorem execPlain_rip (state : MachState) (next next' : BitVec 64) (instr : Instr)
    (hret : instr ≠ .ret) :
    execPlain state next' instr =
      (execPlain state next instr).map fun t => { t with rip := next' } := by
  cases instr <;> simp [execPlain, Function.comp_def] at hret ⊢
  case div src =>
    split
    · simp
    · cases state.regs src <;> cases state.regs .rax <;> simp
      split <;> simp

/-! ## The checked layout -/

/-- The layout the assembler checks, as separate facts. This is proof-only evidence. -/
public structure AsmOut.Layout (out : AsmOut) (instrs : List Instr) : Prop where
  /-- one offset for each instruction and one for the end -/
  length : out.offsets.length = instrs.length + 1
  /-- the last offset is the end of the bytes -/
  last : out.offsets.getD instrs.length 0 = out.bytes.length
  /-- each instruction is laid out right between its offset and the next -/
  instrOk :
    ∀ index instr,
      instrs[index]? = some instr →
        out.instrOk instr (out.offsets.getD index 0) (out.offsets.getD (index + 1) 0) = true
  /-- the relocations are those the instructions ask for -/
  relocs : out.relocs = out.expectedRelocs instrs
  /-- no label is listed twice -/
  labelsNodup : (out.labels.map (·.label)).Nodup

/-- The assembler's check gives the layout. -/
public theorem AsmOut.layout_of_holds (out : AsmOut) (instrs : List Instr)
    (h : out.holds instrs = true) : out.Layout instrs := by
  simp only [AsmOut.holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have hall :
    ∀ index < instrs.length,
      out.instrOk (instrs.getD index .ret) (out.offsets.getD index 0)
          (out.offsets.getD (index + 1) 0) =
        true := by
    grind
  refine ⟨by grind, by grind, fun index instr hget => ?_, by grind, by grind⟩
  have hok := hall index (List.getElem?_eq_some_iff.mp hget).1
  rwa [List.getD_eq_getElem?_getD, hget, Option.getD_some] at hok

/-- The offsets increase along the instructions, as the check of each instruction says. -/
public theorem AsmOut.Layout.mono {out : AsmOut} {instrs : List Instr} (layout : out.Layout instrs)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ instrs.length) :
    out.offsets.getD i 0 ≤ out.offsets.getD j 0 := by
  have instrOk_le : ∀ instr offset next, out.instrOk instr offset next = true → offset ≤ next := by
    intro instr offset next h
    unfold AsmOut.instrOk at h
    repeat' split at h
    all_goals simp at h
    all_goals try omega
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction gap with
  | zero => exact Nat.le_refl _
  | succ gap ih =>
    have hlt : i + gap < instrs.length := by omega
    exact
      Nat.le_trans (ih (by omega) (by omega))
        (instrOk_le _ _ _ (layout.instrOk (i + gap) instrs[i + gap] (List.getElem?_eq_getElem hlt)))

/-- Every offset is within the bytes. -/
public theorem AsmOut.Layout.le_length {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (i : Nat) (hi : i ≤ instrs.length) :
    out.offsets.getD i 0 ≤ out.bytes.length := by
  rw [← layout.last]
  exact layout.mono i instrs.length hi (Nat.le_refl _)

/-- Evidence locating a relocation inside the instruction that requested it. This is proof-only
evidence. -/
public structure AsmOut.RelocField (out : AsmOut) (instrs : List Instr) (reloc : AsmReloc)
    (index : Nat) (instr : Instr) : Prop where
  /-- the instruction sits at `index` in `instrs` -/
  instrAt : instrs[index]? = some instr
  /-- `reloc` is the relocation emitted by `instr` at its offset -/
  relocEq : relocAt instr (out.offsets.getD index 0) = some reloc
  /-- the relocation starts at or after the instruction's offset -/
  startLe : out.offsets.getD index 0 ≤ reloc.offset
  /-- the 4-byte relocation field ends at or before the next instruction's offset -/
  endLe : reloc.offset + 4 ≤ out.offsets.getD (index + 1) 0

/-- Each relocation is one an instruction asks for, with its field within that instruction's
bytes. -/
public theorem AsmOut.Layout.reloc_field {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (reloc : AsmReloc) (hmem : reloc ∈ out.relocs) :
    ∃ index instr, out.RelocField instrs reloc index instr := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap] at hmem
  obtain ⟨entry, hzip, hreloc⟩ := hmem
  rcases entry with ⟨instr, index⟩
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  have hok := layout.instrOk index instr hzip
  have hbounds :
    out.offsets.getD index 0 ≤ reloc.offset ∧
      reloc.offset + 4 ≤ out.offsets.getD (index + 1) 0 := by
    cases instr <;> simp [relocAt] at hreloc <;> subst hreloc <;>
      simp [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned, leBytes,
        leaRelLength] at hok ⊢ <;>
      omega
  exact
    ⟨index, instr, { instrAt := hzip, relocEq := hreloc, startLe := hbounds.1, endLe := hbounds.2 }⟩

/-- Each relocation's field lies within the bytes. -/
public theorem AsmOut.Layout.reloc_fit {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) : ∀ reloc ∈ out.relocs, reloc.offset + 4 ≤ out.bytes.length :=
  fun reloc hmem => by
  obtain ⟨index, _, field⟩ := layout.reloc_field reloc hmem
  have hlt := (List.getElem?_eq_some_iff.mp field.instrAt).1
  have hlen := layout.le_length (index + 1) (by omega)
  have hend := field.endLe
  omega

/-- In a list of labels with no label twice, looking a listed label up finds its entry. -/
private theorem find_label (labels : List LabelOffset) (nodup : (labels.map (·.label)).Nodup)
    (entry : LabelOffset) (hmem : entry ∈ labels) :
    labels.find? (·.label == entry.label) = some entry := by
  induction labels with
  | nil => cases hmem
  | cons head rest
    ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp
    · have hlabel : (head.label == entry.label) = false := by
        simpa using fun heq => nodup.1 ⟨entry, hrest, heq.symm⟩
      simp only [List.find?_cons, hlabel, ih nodup.2 hrest]

/-- A jump's label is found at the offset of the instruction `label`. -/
public theorem AsmOut.Layout.label_offset {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (label target : Nat)
    (htarget : instrs[target]? = some (.label label)) :
    out.labels.find? (·.label == label) = some { label, offset := out.offsets.getD target 0 } := by
  have hok := layout.instrOk target _ htarget
  simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hok
  exact find_label out.labels layout.labelsNodup _ hok.2

end Millipede.X64
