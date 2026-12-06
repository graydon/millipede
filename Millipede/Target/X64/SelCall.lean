module

public import Millipede.Target.X64.SelPattern
public import Millipede.Target.X64.SelRunsIn
public import Millipede.Target.X64.SelEntry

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
        simp [leSigned]
      · simp [hlen4, hi]; omega
  have hfetch := fetch_at env state placement.codeBase off bytes _ _
    ⟨placed.bytesAt, placed.fetchable, placed.noWrap⟩ hrip henc (by simp [leSigned, leBytes, maxInstrLength])
    (by simp [leSigned, leBytes]; omega) hslice'
  simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
    Option.bind_eq_bind, Option.bind_some, hrip, hnext]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp [leSigned, leBytes]; omega
  · congr 1; simp [field, r]; omega

/-! ## The callee's entry -/

/-- The state a `call` leaves before the callee runs: `rsp` lowered by a word and the return
address stored there. -/
def calleeEntry (state : MachState) (rsp next : BitVec 64) (addr : Nat) : MachState :=
  { (state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat next with rip := BitVec.ofNat 64 addr }

/-- A load of `[rsp + disp]` reads the bytes at `rsp + disp`. -/
theorem load_rspMem {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    (disp : Nat) (fits : rsp.toNat + disp < 2 ^ 64) :
    state.load 8 (rspMem disp) = (state.loadAt 8 (rsp.toNat + disp)).bind id := by
  simp only [MachState.load, rspMem, MachState.addr_rsp held disp fits, Option.bind_eq_bind,
    Option.bind_some]
  rfl

/-- A load does not depend on the registers. -/
theorem setReg_loadAt (state : MachState) (r : Reg) (value : BitVec 64) (count addr : Nat) :
    (state.setReg r value).loadAt count addr = state.loadAt count addr := rfl

/-- The callee's entry loads as the state with the return address stored. -/
theorem calleeEntry_loadAt (state : MachState) (rsp next : BitVec 64) (addr count at_ : Nat) :
    (calleeEntry state rsp next addr).loadAt count at_ =
      ((state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat next).loadAt count at_ := rfl

/-- The callee's entry may write what the state before the call may write. -/
theorem calleeEntry_writable (state : MachState) (rsp next : BitVec 64) (addr at_ count : Nat) :
    (calleeEntry state rsp next addr).mem.writable at_ count = state.mem.writable at_ count := by
  simp [calleeEntry, Memory.writable, Memory.writeNat, Memory.writeBytes, MachState.setReg]

/-- A push of a defined word at a writable word below `rsp` stores it there. -/
theorem push_eq {state : MachState} {rsp : BitVec 64} (value : BitVec 64)
    (held : state.regs .rsp = some rsp)
    (writable : state.mem.writable (rsp - 8).toNat 8 = true) :
    state.push value = some ((state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat value) := by
  simp only [MachState.push, MachState.pushOpt, held, Option.bind_eq_bind, Option.bind_some]
  rw [MachState.storeAt_some value (by simpa [MachState.setReg] using writable)]

/-- `rsp` less a word, when `rsp` is at least a word. -/
theorem toNat_sub_eight {rsp : BitVec 64} (h : 8 ≤ rsp.toNat) : (rsp - 8).toNat = rsp.toNat - 8 := by
  rw [BitVec.toNat_sub]; simp; omega

/-- **A call enters its callee under the C convention.** From a state with `rsp` aligned, the
argument words in the argument registers and in the outgoing words above `rsp`, `rbp` and the
callee-saved registers defined, and `need` writable bytes below `rsp` that
hold the return address, the `call` stores the return address and enters the callee at `addr`
as `EntryOk` asks. -/
theorem calleeEntry_ok {state : MachState} {rsp next : BitVec 64} {addr need : Nat}
    {args : List (BitVec 64)} (running : state.exitStatus = none)
    (aligned : rsp.toNat % 16 = 0) (room : 8 ≤ need) (below : need + 8 ≤ rsp.toNat)
    (writable : state.mem.writable (rsp.toNat - need) need = true)
    (regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
      state.regs argRegs[i] = some args[i])
    (stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
      state.loadAt 8 (rsp.toNat + 8 * (i - argRegs.length)) = some (some args[i]))
    (noWrap : rsp.toNat + 8 * (args.length - argRegs.length) < 2 ^ 64)
    (savedDefined : ∀ r, r ∈ Reg.rbp :: calleeSaved → (state.regs r).isSome) :
    EntryOk addr args next need (calleeEntry state rsp next addr) (rsp - 8) := by
  have hsub := toNat_sub_eight (rsp := rsp) (by omega)
  have hwrap : rsp.toNat < 2 ^ 64 := rsp.isLt
  have pushWritable : state.mem.writable (rsp.toNat - 8) 8 = true :=
    Memory.writable_sub writable (by omega) (by omega)
  have heldE : (calleeEntry state rsp next addr).regs .rsp = some (rsp - 8) := by
    simp [calleeEntry, MachState.setReg]
  refine
    { rip := rfl
      running := running
      rspAt := heldE
      aligned := by rw [hsub]; omega
      retAt := ?_
      regArgs := fun i h h' => by
        have hne : argRegs[i] ≠ .rsp :=
          (by decide : ∀ r ∈ argRegs, r ≠ .rsp) _ (List.getElem_mem h)
        simp [calleeEntry, MachState.setReg, hne, regArgs i h h']
      stackArgs := fun i h h6 => ?_
      savedDefined := fun r hr => by
        have hne : r ≠ .rsp := by
          simp [calleeSaved] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        simpa [calleeEntry, MachState.setReg, hne] using savedDefined r hr
      stackRoom := ⟨by omega, by
        rw [hsub, show rsp.toNat - 8 + 8 - need = rsp.toNat - need by omega]
        rw [calleeEntry_writable]; exact writable⟩
      noWrap := by omega }
  · rw [load_rspMem heldE 0 (by omega), Nat.add_zero, calleeEntry_loadAt,
      MachState.loadAt_stored_same8 _ _ (by rw [hsub]; exact pushWritable)]
    rfl
  · rw [load_rspMem heldE _ (by omega), calleeEntry_loadAt, hsub,
      show rsp.toNat - 8 + 8 * (i - argRegs.length + 1) = rsp.toNat + 8 * (i - argRegs.length) by
        omega, MachState.loadAt_stored_apart _ _ (by omega), setReg_loadAt, stackArgs i h h6]
    rfl

/-- The callee's entry has the state's events, exit status and regions, and no byte undefined
when the state has none. -/
theorem calleeEntry_facts (state : MachState) (rsp next : BitVec 64) (addr : Nat) :
    (calleeEntry state rsp next addr).world = state.world ∧
      (calleeEntry state rsp next addr).exitStatus = state.exitStatus ∧
      (calleeEntry state rsp next addr).mem.regions = state.mem.regions ∧
      ((∀ a, state.undef a = false) → ∀ a, (calleeEntry state rsp next addr).undef a = false) ∧
      (∀ r, r ≠ .rsp → (calleeEntry state rsp next addr).regs r = state.regs r) ∧
      (calleeEntry state rsp next addr).regs .rsp = some (rsp - 8) ∧
      (∀ a, a < (rsp - 8).toNat ∨ (rsp - 8).toNat + 8 ≤ a →
        (calleeEntry state rsp next addr).mem.bytes a = state.mem.bytes a) := by
  refine ⟨rfl, rfl, rfl, fun h a => MachState.stored_undef_false 8 _ next (by simpa [MachState.setReg]
    using h) a, fun r hr => by simp [calleeEntry, MachState.setReg, hr], by
    simp [calleeEntry, MachState.setReg], fun a ha => ?_⟩
  simp only [calleeEntry, MachState.stored_mem]
  exact Memory.writeNat_bytes_apart _ _ ha

/-- A view of memory with more addresses hidden is still a view. -/
theorem MemView.hide {linMem machMem : Memory} {hidden more : Nat → Bool}
    (view : MemView linMem machMem hidden)
    (moreHidden : ∀ a, more a = true → linMem.readable a 1 = true → False) :
    MemView linMem machMem (fun a => hidden a || more a) where
  agree a h := view.agree a (by simp only [Bool.or_eq_false_iff] at h; exact h.1)
  readable a h := by
    refine ⟨(view.readable a h).1, ?_⟩
    cases hm : more a
    · simp [(view.readable a h).2]
    · exact absurd h (fun h' => moreHidden a hm h')
  writable := view.writable

/-- A view of memory survives a change of hidden bytes that keeps the regions. -/
theorem MemView.of_hidden_change {linMem machMem machMem' : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) (regions : machMem'.regions = machMem.regions)
    (bytes : ∀ a, hidden a = false → machMem'.bytes a = machMem.bytes a) :
    MemView linMem machMem' hidden where
  agree a h := (bytes a h).trans (view.agree a h)
  readable a h := by
    rw [show machMem'.readable a 1 = machMem.readable a 1 by simp [Memory.readable, regions]]
    exact view.readable a h
  writable a h := by
    rw [show machMem'.writable a 1 = machMem.writable a 1 by simp [Memory.writable, regions]]
    exact view.writable a h

/-- The address a `call` reaches is the symbol's address. -/
theorem callRel_target (codeBase off addr : Nat) :
    BitVec.ofNat 64 (codeBase + off) + BitVec.ofInt 64 ((addr : Int) - (codeBase + off)) =
      BitVec.ofNat 64 addr := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- **A call of a symbol whose code realises its meaning returns as `ExitOk` says.** From the
`call` of a placed selected function, with the argument words placed and a view of memory that
hides the callee's stack, the machine enters the callee and runs it to a return as `ExitOk` says
of the callee's entry, or to an `exit` on the way, keeping `rsp` within the callee's stack and
the word of the return address. The symbol's address is not the entry of a C function, which the
machine would call in one step instead. -/
theorem callee_runs {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} {asm : AsmOut} {env : MachEnv}
    {placement : Placement} {calls : CallEnv 64} (placed : SelPlaced fn instrs asm env placement calls)
    {state : MachState} {index : Nat} {sym : String} {addr : Nat} {rsp : BitVec 64}
    {args : List (BitVec 64)} {linMem : Memory} {hidden : Nat → Bool} {outcome : CallOutcome 64}
    (hget : instrs[index]? = some (.call sym)) (hsym : placement.symbolAddr sym = some addr)
    (notC : env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (codeIn : CodeIn env state.mem placement.code) (running : state.exitStatus = none)
    (hrip : state.rip = codeAddr placement asm index) (held : state.regs .rsp = some rsp)
    (aligned : rsp.toNat % 16 = 0) (below : placement.symbolStack sym + 8 ≤ rsp.toNat)
    (writable : state.mem.writable (rsp.toNat - placement.symbolStack sym)
      (placement.symbolStack sym) = true)
    (defined : ∀ a, state.undef a = false)
    (regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
      state.regs argRegs[i] = some args[i])
    (stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
      state.loadAt 8 (rsp.toNat + 8 * (i - argRegs.length)) = some (some args[i]))
    (noWrap : rsp.toNat + 8 * (args.length - argRegs.length) < 2 ^ 64)
    (savedDefined : ∀ r, r ∈ Reg.rbp :: calleeSaved → (state.regs r).isSome)
    (view : MemView linMem state.mem hidden)
    (hiddenStack : ∀ a, inRange (rsp.toNat - placement.symbolStack sym) (placement.symbolStack sym)
      a = true → hidden a = true)
    (meaning : calls sym state.world args linMem = some outcome) :
    ∃ steps final, stepN env (1 + steps) state = some final ∧
      RspWithin env state (1 + steps) (rsp.toNat - placement.symbolStack sym) rsp.toNat ∧
      (ExitOk (calleeEntry state rsp (codeAddr placement asm (index + 1)) addr) (rsp - 8)
          (codeAddr placement asm (index + 1)) (placement.symbolStack sym) hidden outcome final ∨
        ExitedEarly outcome final) := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have need8 := placed.callees.stackRoom sym addr state.world args linMem outcome hsym meaning
  have hsub := toNat_sub_eight (rsp := rsp) (by omega)
  let next := codeAddr placement asm (index + 1)
  let entry := calleeEntry state rsp next addr
  have hcode := codeIn _ hpiece
  -- the `call` enters the callee
  have hstep : step env state = some entry := by
    rw [call_step placed.assembled hpatch ⟨hcode.1, hcode.2, hcode.3, hcode.4⟩ hget hsym running
      hrip]
    have htarget : BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD index 0) +
        BitVec.ofInt 64 ((addr : Int) - (placement.codeBase + asm.offsets.getD index 0)) =
        BitVec.ofNat 64 addr := by
      have := callRel_target placement.codeBase (asm.offsets.getD index 0) addr
      push_cast at this; exact this
    have hwr : state.mem.writable (rsp - 8).toNat 8 = true := by
      rw [hsub]; exact Memory.writable_sub writable (by omega) (by omega)
    have hpush := push_eq (BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (index + 1) 0))
      held hwr
    simp only [exec, hrip, codeAddr, htarget, notC, hpush, Option.bind_eq_bind, Option.bind_some]
    rfl
  obtain ⟨hworld, hexit, hregions, hdef, hregs, hrspE, hbytes⟩ := calleeEntry_facts state rsp next addr
  -- the callee realises its meaning from there
  have entryOk := calleeEntry_ok (addr := addr) (next := next) running aligned need8 below writable
    regArgs stackArgs noWrap savedDefined
  have viewE : MemView linMem entry.mem (fun a => hidden a ||
      inRange ((rsp - 8).toNat + 8 - placement.symbolStack sym) (placement.symbolStack sym) a) := by
    rw [hsub, show rsp.toNat - 8 + 8 - placement.symbolStack sym =
      rsp.toNat - placement.symbolStack sym by omega]
    refine (view.of_hidden_change hregions fun a ha => hbytes a ?_).hide fun a ha readable => ?_
    · rw [hsub]
      by_cases hin : rsp.toNat - 8 ≤ a ∧ a < rsp.toNat
      · have := hiddenStack a (by simp [inRange]; omega)
        simp_all
      · omega
    · have := (view.readable a readable).2
      simp_all
  obtain ⟨steps, final, hrun, hexitOk, hwithin⟩ := placed.callees.realise sym addr hsym entry
    (rsp - 8) next args linMem hidden outcome (CodeIn.of_kept codeIn (MemKept.of_step hstep))
    entryOk viewE (hdef defined) (by rw [hworld]; exact meaning)
  refine ⟨steps, final, by rw [stepN_add]; simp [stepN, hstep, hrun], ?_, hexitOk⟩
  have hone : stepN env 1 state = some entry := by simp [stepN, hstep]
  rw [hsub, show rsp.toNat - 8 + 8 = rsp.toNat by omega] at hwithin
  exact RspWithin.append (RspWithin.upToOne ⟨rsp, held, by omega, by omega⟩ hone (Nat.le_refl 1)
    ⟨rsp - 8, hrspE, by rw [hsub]; omega, by rw [hsub]; omega⟩) hone hwithin

end Millipede.X64
