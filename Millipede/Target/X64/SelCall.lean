module

public import Millipede.Target.X64.SelPattern
public import Millipede.Target.X64.AsmRuns

/-!
# Calls and system calls on the machine

The pieces of `SelectCall.Statement`.

`call_step` runs the `call` of a selected function on the machine: the patched field of the
instruction reaches the symbol's address, because `patchedBytes` patched it and no other
relocation touches the instruction's bytes, and the machine decodes it as a call of that
address.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-! ## The bytes of a patched call -/

/-- Each relocation of an assembled function is the one an instruction asks for, and its field
lies within that instruction's bytes. -/
theorem AsmOut.Layout.reloc_at {out : AsmOut} {instrs : List Instr}
    (layout : out.Layout instrs) (reloc : AsmReloc) (hmem : reloc ∈ out.relocs) :
    ∃ index instr, instrs[index]? = some instr ∧
      relocAt instr (out.offsets.getD index 0) = some reloc ∧
      out.offsets.getD index 0 ≤ reloc.offset ∧
      reloc.offset + 4 ≤ out.offsets.getD (index + 1) 0 := by
  rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap] at hmem
  obtain ⟨⟨instr, index⟩, hzip, hreloc⟩ := hmem
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  have hok := layout.instrOk index instr hzip
  refine ⟨index, instr, hzip, hreloc, ?_⟩
  cases instr <;> simp [relocAt] at hreloc <;> subst hreloc
  · simp [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned, leBytes] at hok ⊢
    omega
  · simp [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned, leBytes, leaRelLength] at hok ⊢
    omega

/-- The field a patch writes for a relocation, when the symbol has an address and the field
fits. -/
def patchField (placement : Placement) (reloc : AsmReloc) (target : Nat) : List UInt8 :=
  Memory.natBytes ((target + reloc.addend - (placement.codeBase + reloc.offset) : Int) % 2 ^ 32).toNat 4

/-- A fold of patches leaves in the field of one relocation the bytes its own patch writes, when
every relocation of the fold is that one or has a field apart from it. -/
theorem foldlM_patch_field (f : List UInt8 → AsmReloc → Option (List UInt8)) (r : AsmReloc)
    (field : List UInt8) (hfield : field.length = 4)
    (hr : ∀ bytes out, f bytes r = some out → r.offset + 4 ≤ bytes.length →
      out = bytes.take r.offset ++ field ++ bytes.drop (r.offset + 4))
    (hf : ∀ bytes reloc out, f bytes reloc = some out → reloc.offset + 4 ≤ bytes.length →
      out.length = bytes.length ∧
        ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]?) :
    ∀ (relocs : List AsmReloc) (init result : List UInt8), relocs.foldlM f init = some result →
      (∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length) → r ∈ relocs →
      (∀ reloc ∈ relocs, reloc = r ∨ reloc.offset + 4 ≤ r.offset ∨ r.offset + 4 ≤ reloc.offset) →
      ∀ i, i < 4 → result[r.offset + i]? = field[i]? := by
  intro relocs
  induction relocs with
  | nil => intro _ _ _ _ hmem; cases hmem
  | cons reloc rest ih =>
    intro init result h hfit hmem hapart i hi
    simp only [List.foldlM_cons] at h
    cases hstep : f init reloc with
    | none => simp [hstep] at h
    | some mid =>
      simp only [hstep, Option.bind_eq_bind, Option.bind_some] at h
      obtain ⟨hlen, -⟩ := hf init reloc mid hstep (hfit reloc (by simp))
      by_cases inRest : r ∈ rest
      · exact ih mid result h (fun x hx => hlen ▸ hfit x (by simp [hx])) inRest
          (fun x hx => hapart x (by simp [hx])) i hi
      · have heq : reloc = r := by
          rcases List.mem_cons.mp hmem with e | e
          · exact e.symm
          · exact absurd e inRest
        subst heq
        have hmid := hr init mid hstep (hfit reloc (by simp))
        -- the later patches keep the field
        have hkeep := foldlM_patch f hf rest mid result h
          (fun x hx => hlen ▸ hfit x (by simp [hx])) (reloc.offset + i) (fun x hx => by
            rcases hapart x (by simp [hx]) with e | e | e
            · exact absurd (e ▸ hx) inRest
            · right; omega
            · left; omega)
        rw [hkeep.2, hmid, List.append_assoc, List.getElem?_append_right (by simp; have := hfit reloc (by simp); omega)]
        have := hfit reloc (by simp)
        simp only [List.length_take, Nat.min_eq_left (by omega : reloc.offset ≤ init.length)]
        rw [List.getElem?_append_left (by omega)]
        congr 1
        omega

/-- The little-endian bytes of a number are its four low bytes as the encoder writes them. -/
theorem natBytes_four (value : Nat) : Memory.natBytes value 4 = leBytes 4 value := by
  simp only [Memory.natBytes, leBytes, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, Nat.pow_zero, Nat.div_one, Nat.pow_one,
    Nat.div_div_eq_div_mul]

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
  split at h
  · cases h; exact patch_preserves bytes _ reloc.offset (by simp [Memory.natBytes]) hfit
  · cases h

/-- A fold that succeeds applies its step successfully to every element, at some point. -/
theorem foldlM_some_mem {α β : Type} (f : β → α → Option β) :
    ∀ (xs : List α) (init result : β), xs.foldlM f init = some result → ∀ x ∈ xs,
      ∃ b out, f b x = some out := by
  intro xs
  induction xs with
  | nil => intro _ _ _ x hx; cases hx
  | cons y rest ih =>
    intro init result h x hx
    simp only [List.foldlM_cons] at h
    cases hy : f init y with
    | none => simp [hy] at h
    | some mid =>
      simp only [hy, Option.bind_eq_bind, Option.bind_some] at h
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact ⟨init, mid, hy⟩
      · exact ih mid result h x e


/-- **The machine runs a patched `call` as a call of its symbol's address.** At the offset of a
`call` of a symbol that the placement gives an address, the machine decodes the patched bytes as
a call whose target is that address, falling through to the next instruction's offset. -/
theorem call_step {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {bytes : List UInt8} {state : MachState} {index : Nat} {sym : String} {addr : Nat}
    (assembled : assemble instrs = .ok asm) (patched : patchedBytes placement asm = some bytes)
    (placed : CodePlaced env state.mem placement bytes)
    (hget : instrs[index]? = some (.call sym)) (hsym : placement.symbolAddr sym = some addr)
    (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD index 0)) :
    step env state = exec env state
      (BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (index + 1) 0))
      (.callRel ((addr : Int) - (placement.codeBase + asm.offsets.getD index 0))) := by
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  rw [patchedBytes_eq] at patched
  have hindex : index < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  -- the assembled bytes of the call: the opcode, then a zero field
  have hok := layout.instrOk index _ hget
  simp only [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned] at hok
  simp only [show (-(2 : Int) ^ (32 - 1) ≤ 5 - 5 && 5 - 5 < (2 : Int) ^ (32 - 1)) = true by decide,
    ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨-, hnext⟩, hslice⟩ := hok
  simp only [leBytes, List.length_cons, List.length_nil] at hnext hslice
  generalize hoff : asm.offsets.getD index 0 = off at hrip hnext hslice ⊢
  have hend := layout.le_length (index + 1) (by omega)
  -- this call's relocation, and every other relocation lies outside the call's bytes
  let r : AsmReloc := { offset := off + 1, symbol := sym, kind := .pc32, addend := -4 }
  have hrmem : r ∈ asm.relocs := by
    rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
    exact ⟨(.call sym, index), List.mem_zipIdx_iff_getElem?.mpr hget, by simp [relocAt, ← hoff, r]⟩
  have hapart : ∀ reloc ∈ asm.relocs, reloc = r ∨ reloc.offset + 4 ≤ off ∨
      off + 5 ≤ reloc.offset := by
    intro reloc hmem
    obtain ⟨j, instr, hj, hreloc, hlow, hhigh⟩ := layout.reloc_at reloc hmem
    have hjlt : j < instrs.length := (List.getElem?_eq_some_iff.mp hj).1
    rcases Nat.lt_trichotomy j index with hlt | heq | hgt
    · have := layout.mono (j + 1) index (by omega) (by omega); right; left; omega
    · subst heq; rw [hget] at hj; cases hj
      left; simp [relocAt] at hreloc; rw [← hreloc]; simp [r, ← hoff]
    · have := layout.mono (index + 1) j (by omega) (by omega); right; right; omega
  have hfit : ∀ reloc ∈ asm.relocs, reloc.offset + 4 ≤ asm.bytes.length := by
    intro reloc hmem
    obtain ⟨j, instr, hj, -, -, hhigh⟩ := layout.reloc_at reloc hmem
    have := layout.le_length (j + 1) (by have := (List.getElem?_eq_some_iff.mp hj).1; omega)
    omega
  -- the patch of this call's field
  let field : Int := addr + r.addend - (placement.codeBase + r.offset)
  have hpatchR : ∀ current out, patchStep placement current r = some out →
      fitsSigned 32 field = true ∧
        out = current.take r.offset ++ Memory.natBytes (field % 2 ^ 32).toNat 4 ++
          current.drop (r.offset + 4) := by
    intro current out h
    simp only [patchStep, show r.symbol = sym from rfl, hsym, Option.bind_eq_bind,
      Option.bind_some] at h
    split at h
    · cases h; exact ⟨by assumption, rfl⟩
    · cases h
  obtain ⟨current, out, hcur⟩ := foldlM_some_mem _ asm.relocs asm.bytes bytes patched r hrmem
  have hfits := (hpatchR current out hcur).1
  have hkeepStep := patchStep_keeps placement
  -- the patched bytes of the call: the opcode, then the field
  have hlenBytes := (foldlM_patch _ hkeepStep asm.relocs asm.bytes bytes patched hfit
    asm.bytes.length (fun x hx => .inr (hfit x hx))).1
  have hop : bytes[off]? = asm.bytes[off]? := (foldlM_patch _ hkeepStep asm.relocs asm.bytes bytes
    patched hfit off (fun x hx => by
      rcases hapart x hx with e | e | e
      · subst e; left; simp [r]
      · right; omega
      · left; omega)).2
  have hfield := foldlM_patch_field _ r _ (by simp [Memory.natBytes])
    (fun current out h _ => (hpatchR current out h).2) hkeepStep asm.relocs asm.bytes bytes patched
    hfit hrmem (fun x hx => by
      rcases hapart x hx with e | e | e
      · left; exact e
      · right; left; simp [r]; omega
      · right; right; simp [r]; omega)
  have henc : encode (.callRel (field + 5)) = some (232 :: leSigned 4 field) := by
    simp [encode, hfits]
  have hslice' : (bytes.drop off).take (232 :: leSigned 4 field).length =
      232 :: leSigned 4 field := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_take, List.getElem?_drop]
    have hlen4 : (leSigned 4 field).length = 4 := by simp [leSigned, leBytes]
    rcases i with _ | i
    · have h0 := congrArg (·[0]?) hslice
      simp at h0
      simpa [hop] using h0
    · by_cases hi : i < 4
      · have := hfield i hi
        simp only [r] at this
        rw [show off + (i + 1) = off + 1 + i by omega, this, natBytes_four]
        simp [hlen4, hi, leSigned]
      · simp [hlen4, hi]; omega
  have hfetch := fetch_at env state placement.codeBase off bytes _ _
    ⟨placed.bytesAt, placed.fetchable, placed.noWrap⟩ hrip henc (by simp [leSigned, leBytes, maxInstrLength])
    (by simp [leSigned, leBytes]; omega) hslice'
  simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
    Option.bind_eq_bind, Option.bind_some, hrip, hnext]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp [leSigned, leBytes]; omega
  · congr 1; simp [field, r]; omega

end Millipede.X64
