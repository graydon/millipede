module

public import Millipede.Target.X64.SelRunsIn
public import Millipede.Target.X64.MachLemmas

/-!
# Calls on the x86-64 machine

`call_step` decodes the patched `call` of an assembled function, and `calleeEntry_ok` shows that
the state it steps to is an entry of the callee under the C convention, as `EntryOk` says. The
reactor's proof uses them for its calls of `init` and `step`.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

open Millipede.Lin (Loc)
open Millipede.Backend

open Millipede.Lin (Loc)

/-! ## The bytes of a patched call -/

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
      · obtain rfl : reloc = r := (List.mem_cons.mp hmem).elim Eq.symm (absurd · inRest)
        have hmid := hr init mid hstep (hfit reloc (by simp))
        -- the later patches keep the field
        have hkeep := foldlM_patch f hf rest mid result h
          (fun x hx => hlen ▸ hfit x (by simp [hx])) (reloc.offset + i) (fun x hx =>
            (hapart x (by simp [hx])).elim (fun e => absurd (e ▸ hx) inRest) fun e => by omega)
        have := hfit reloc (by simp)
        rw [hkeep.2, hmid, List.append_assoc, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_take, Nat.min_eq_left (by omega : reloc.offset ≤ init.length)]
        rw [List.getElem?_append_left (by omega)]
        congr 1; omega

/-- The little-endian bytes of a number are its four low bytes as the encoder writes them. -/
theorem natBytes_four (value : Nat) : Memory.natBytes value 4 = leBytes 4 value := by
  simp [Memory.natBytes, leBytes, List.range_succ, Nat.div_div_eq_div_mul]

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
  have folded := patched
  rw [patchedBytes_eq] at folded
  have hindex : index < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
  -- the assembled bytes of the call: the opcode, then a zero field
  have hok := layout.instrOk index _ hget
  simp only [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned] at hok
  simp only [show (-(2 : Int) ^ (32 - 1) ≤ 5 - 5 && 5 - 5 < (2 : Int) ^ (32 - 1)) = true by decide,
    ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨-, hnext⟩, hslice⟩ := hok
  simp only [leBytes, List.length_cons, List.length_nil] at hnext hslice
  have hrmem := layout.call_reloc hget
  generalize hoff : asm.offsets.getD index 0 = off at hrip hnext hslice hrmem ⊢
  have hend := layout.le_length (index + 1) (by omega)
  -- this call's relocation, and every other relocation lies outside the call's bytes
  let r : AsmReloc := { offset := off + 1, symbol := sym, kind := .pc32, addend := -4 }
  have hapart : ∀ reloc ∈ asm.relocs, reloc = r ∨ reloc.offset + 4 ≤ off ∨
      off + 5 ≤ reloc.offset := by
    intro reloc hmem
    obtain ⟨j, instr, hj, hreloc, hlow, hhigh⟩ := layout.reloc_field reloc hmem
    have hjlt : j < instrs.length := (List.getElem?_eq_some_iff.mp hj).1
    rcases Nat.lt_trichotomy j index with hlt | heq | hgt
    · have := layout.mono (j + 1) index (by omega) (by omega); right; left; omega
    · subst heq; rw [hget] at hj; cases hj
      left; simp [relocAt] at hreloc; rw [← hreloc]; simp [r, ← hoff]
    · have := layout.mono (index + 1) j (by omega) (by omega); right; right; omega
  have hfit := layout.reloc_fit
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
  obtain ⟨current, out, hcur⟩ := foldlM_some_mem _ asm.relocs asm.bytes bytes folded r hrmem
  have hfits := (hpatchR current out hcur).1
  -- the patched bytes of the call: the opcode, then the field
  have hop : bytes[off]? = asm.bytes[off]? := (patched_keeps layout patched off
    (fun x hx => by rcases hapart x hx with rfl | e | e <;> first | omega | simp [r])).2
  have := (patched_keeps layout patched asm.bytes.length (fun x hx => .inr (hfit x hx))).1
  have hfield := foldlM_patch_field _ r _ (by simp [Memory.natBytes])
    (fun current out h _ => (hpatchR current out h).2) (patchStep_keeps placement) asm.relocs
    asm.bytes bytes folded hfit hrmem (fun x hx => (hapart x hx).imp_right fun e => by simp [r]; omega)
  have henc : encode (.callRel (field + 5)) = some (232 :: leSigned 4 field) := by
    simp [encode, hfits]
  have hslice' : (bytes.drop off).take (232 :: leSigned 4 field).length =
      232 :: leSigned 4 field := by
    apply List.ext_getElem?
    rintro (_ | i) <;> simp only [List.getElem?_take, List.getElem?_drop]
    · have h0 := congrArg (·[0]?) hslice; simp at h0; simpa [hop] using h0
    · by_cases hi : i < 4
      · have := hfield i hi
        simp only [r] at this
        rw [show off + (i + 1) = off + 1 + i by omega, this, natBytes_four]
        simp [leSigned]
      · simp [leSigned, leBytes, hi]; omega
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

/-- The word at `[rsp + offset]` of a state is read at `rsp + offset`. -/
theorem load_at_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {offset : Nat} (fits : rsp.toNat + offset < 2 ^ 64) :
    state.load 8 { base := .rsp, disp := (offset : Int) } =
      (state.loadAt 8 (rsp.toNat + offset)).bind id := by
  simp only [MachState.load, MachState.addr_rsp held offset fits, Option.bind_eq_bind,
    Option.bind_some]
  rfl

/-- Two states with the same `rsp`, regions and bytes of a word of the frame, and every byte
defined, load the same word there. -/
theorem load_frame_congr {state state' : MachState} {rsp : BitVec 64} {offset : Nat}
    (held : state.regs .rsp = some rsp) (held' : state'.regs .rsp = some rsp)
    (fits : rsp.toNat + offset < 2 ^ 64) (regions : state'.mem.regions = state.mem.regions)
    (defined : ∀ a, state.undef a = false) (defined' : ∀ a, state'.undef a = false)
    (bytes : ∀ i, i < 8 → state'.mem.bytes (rsp.toNat + offset + i) =
      state.mem.bytes (rsp.toNat + offset + i)) :
    state'.load 8 { base := .rsp, disp := (offset : Int) } =
      state.load 8 { base := .rsp, disp := (offset : Int) } := by
  simp only [MachState.load, MachState.addr_rsp held offset fits,
    MachState.addr_rsp held' offset fits, Option.bind_eq_bind, Option.bind_some]
  rw [MachState.loadAt_congr regions bytes (fun i _ => by rw [defined, defined'])]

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

/-- A register a call keeps, `rbp` or a callee-saved one, is not `rsp`. -/
theorem kept_ne_rsp {r : Reg} (h : r ∈ Reg.rbp :: calleeSaved) : r ≠ .rsp :=
  (by decide : ∀ r ∈ Reg.rbp :: calleeSaved, r ≠ .rsp) r h

/-- A register a call keeps is not caller-saved. -/
theorem kept_not_caller {r : Reg} (h : r ∈ Reg.rbp :: calleeSaved) :
    r ∉ X64.regConv.callerSaved :=
  (by decide : ∀ r ∈ Reg.rbp :: calleeSaved, r ∉ X64.regConv.callerSaved) r h

/-- A call as the caller's code makes it at its `call` instruction: the state there, the return
address, the symbol and the address the call reaches, the stack the callee may use, the argument
words and what Lin sees of memory. This is data. -/
structure CallFrom where
  /-- the machine state at the `call` instruction -/
  state : MachState
  /-- `rsp` at the `call` -/
  rsp : BitVec 64
  /-- the return address, the address of the instruction after the `call` -/
  next : BitVec 64
  /-- the symbol the call names -/
  sym : String
  /-- the address the call reaches -/
  addr : Nat
  /-- the stack bytes below `rsp` the callee may use, its return address included -/
  need : Nat
  /-- the argument words -/
  args : List (BitVec 64)
  /-- the memory Lin sees at the call -/
  linMem : Memory
  /-- the addresses the caller hides from Lin -/
  hidden : Nat → Bool

/-- The state the `call` leaves before the callee runs. -/
def CallFrom.entry (call : CallFrom) : MachState :=
  calleeEntry call.state call.rsp call.next call.addr

/-- The state at a `call` is ready for a call under the C convention: the process runs, `rsp` is
aligned with `need` writable bytes below it, the argument words are in the argument registers and
in the outgoing words above `rsp`, `rbp` and the callee-saved registers hold values, and Lin's
memory is a view of the machine's that hides the callee's stack. This is proof-only evidence. -/
structure CallReady (call : CallFrom) : Prop where
  /-- the process is running -/
  running : call.state.exitStatus = none
  /-- `rsp` holds `call.rsp` -/
  held : call.state.regs .rsp = some call.rsp
  /-- `rsp` is 16-byte aligned -/
  aligned : call.rsp.toNat % 16 = 0
  /-- the callee may use at least the word of its return address -/
  room : 8 ≤ call.need
  /-- the callee's stack does not wrap below zero -/
  below : call.need + 8 ≤ call.rsp.toNat
  /-- the callee's stack may be written -/
  writable : call.state.mem.writable (call.rsp.toNat - call.need) call.need = true
  /-- no byte is undefined -/
  defined : ∀ a, call.state.undef a = false
  /-- the first six argument words are in the argument registers -/
  regArgs : ∀ i (h : i < argRegs.length) (h' : i < call.args.length),
    call.state.regs argRegs[i] = some call.args[i]
  /-- the other argument words are in the outgoing words above `rsp`, in order -/
  stackArgs : ∀ i (h : i < call.args.length), argRegs.length ≤ i →
    call.state.loadAt 8 (call.rsp.toNat + 8 * (i - argRegs.length)) = some (some call.args[i])
  /-- the outgoing words do not wrap -/
  noWrap : call.rsp.toNat + 8 * (call.args.length - argRegs.length) < 2 ^ 64
  /-- `rbp` and the callee-saved registers hold values -/
  savedDefined : ∀ r, r ∈ Reg.rbp :: calleeSaved → (call.state.regs r).isSome
  /-- Lin's memory is a view of the machine's -/
  view : MemView call.linMem call.state.mem call.hidden
  /-- the callee's stack is hidden from Lin -/
  hiddenStack : ∀ a, inRange (call.rsp.toNat - call.need) call.need a = true → call.hidden a = true

/-- **A call enters its callee under the C convention.** From a state ready for a call, the
`call` stores the return address and enters the callee at its address as `EntryOk` asks. -/
theorem calleeEntry_ok (call : CallFrom) (ready : CallReady call) :
    EntryOk call.addr call.args call.next call.need call.entry (call.rsp - 8) := by
  have hsub := toNat_sub_eight (rsp := call.rsp) (by have := ready.below; omega)
  have := call.rsp.isLt
  have := ready.below; have := ready.room; have := ready.noWrap
  have heldE : call.entry.regs .rsp = some (call.rsp - 8) := by
    simp [CallFrom.entry, calleeEntry, MachState.setReg]
  refine
    { rip := rfl
      running := ready.running
      rspAt := heldE
      aligned := by rw [hsub]; have := ready.aligned; omega
      retAt := ?_
      regArgs := fun i h h' => by
        have hne : argRegs[i] ≠ .rsp :=
          (by decide : ∀ r ∈ argRegs, r ≠ .rsp) _ (List.getElem_mem h)
        simp [CallFrom.entry, calleeEntry, MachState.setReg, hne, ready.regArgs i h h']
      stackArgs := fun i h h6 => ?_
      savedDefined := fun r hr => by
        simpa [CallFrom.entry, calleeEntry, MachState.setReg, kept_ne_rsp hr] using
          ready.savedDefined r hr
      stackRoom := ⟨by omega, by
        rw [hsub, show call.rsp.toNat - 8 + 8 - call.need = call.rsp.toNat - call.need by omega]
        rw [CallFrom.entry, calleeEntry_writable]; exact ready.writable⟩
      noWrap := by omega }
  · rw [rspMem, load_at_rsp heldE (by omega), Nat.add_zero, CallFrom.entry, calleeEntry_loadAt,
      MachState.loadAt_stored_same8 _ _ (by
        rw [hsub]; exact Memory.writable_sub ready.writable (by omega) (by omega))]
    rfl
  · rw [rspMem, load_at_rsp heldE (by omega), CallFrom.entry, calleeEntry_loadAt, hsub,
      show call.rsp.toNat - 8 + 8 * (i - argRegs.length + 1) =
        call.rsp.toNat + 8 * (i - argRegs.length) by omega,
      MachState.loadAt_stored_apart _ _ (by omega), setReg_loadAt, ready.stackArgs i h h6]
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



/-- The address a `call` reaches is the symbol's address. -/
theorem callRel_target (codeBase off addr : Nat) :
    BitVec.ofNat 64 (codeBase + off) + BitVec.ofInt 64 ((addr : Int) - (codeBase + off)) =
      BitVec.ofNat 64 addr := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-! ## Lin's call -/


end Millipede.X64
