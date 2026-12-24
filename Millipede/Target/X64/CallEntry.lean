module

public import Millipede.Target.X64.SelOkLaws
public import Millipede.Target.X64.MachLemmas

/-!
# Calls on the x86-64 machine

`call_step` decodes the patched `call` of an assembled function, and `calleeEntry_facts` says what
the callee's entry keeps of the state before the call. The pattern of a call uses them.
-/

namespace Millipede.X64

open Millipede.Backend

/-! ## The bytes of a patched call -/

/-- A fold of patches whose relocations are `r` or apart from it meets `r`'s condition `fits` and
leaves in `r`'s field the bytes its patch writes. -/
private theorem foldlM_patch_field (f : List UInt8 → AsmReloc → Option (List UInt8)) (r : AsmReloc)
    (field : List UInt8) (fits : Prop)
    (hr :
      ∀ bytes out,
        f bytes r = some out →
          fits ∧ out = bytes.take r.offset ++ field ++ bytes.drop (r.offset + 4))
    (hf :
      ∀ bytes reloc out,
        f bytes reloc = some out →
          reloc.offset + 4 ≤ bytes.length →
          out.length = bytes.length ∧
            ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]?) :
    ∀ (relocs : List AsmReloc) (init result : List UInt8),
      relocs.foldlM f init = some result →
        (∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length) →
        r ∈ relocs →
        (∀ reloc ∈ relocs, reloc = r ∨ reloc.offset + 4 ≤ r.offset ∨ r.offset + 4 ≤ reloc.offset) →
        fits ∧ ∀ i, i < 4 → result[r.offset + i]? = field[i]? := by
  intro relocs
  induction relocs with
  | nil =>
    intro _ _ _ _ hmem; cases hmem
  | cons reloc rest ih =>
    intro init result h hfit hmem hapart
    simp only [List.foldlM_cons] at h
    cases hstep : f init reloc <;>
      simp only [hstep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
    rename_i mid
    obtain ⟨hlen, -⟩ := hf init reloc mid hstep (hfit reloc (by simp))
    by_cases inRest : r ∈ rest
    · exact
        ih mid result h (fun x hx => hlen ▸ hfit x (by simp [hx])) inRest
          (fun x hx => hapart x (by simp [hx]))
    obtain rfl : reloc = r := (List.mem_cons.mp hmem).elim Eq.symm (absurd · inRest)
    obtain ⟨ok, hmid⟩ := hr init mid hstep
    refine ⟨ok, fun i hi => ?_⟩
    -- the later patches keep the field
    have hkeep :=
      foldlM_patch f hf rest mid result h (fun x hx => hlen ▸ hfit x (by simp [hx]))
        (reloc.offset + i)
        (fun x hx =>
          (hapart x (by simp [hx])).elim (fun e => absurd (e ▸ hx) inRest) fun e => by omega)
    have := hfit reloc (by simp)
    have hfield : field.length = 4 := by
      have := congrArg List.length hmid; simp at this hlen; omega
    rw [hkeep.2, hmid, List.append_assoc,
      List.getElem?_append_right
        (by
          simp; omega)]
    simp only [List.length_take, Nat.min_eq_left (by omega : reloc.offset ≤ init.length)]
    rw [List.getElem?_append_left (by omega)]
    congr 1; omega

/-- **The machine runs a patched `call` as a call of its symbol's address.** -/
public theorem call_step {instrs : List Instr} {asm : AsmOut} {env : MachEnv} {placement : Placement}
    {bytes : List UInt8} {state : MachState} {index : Nat} {sym : String} {addr : Nat}
    (assembled : assemble instrs = .ok asm) (patched : patchedBytes placement asm = some bytes)
    (placed : CodePlaced env state.mem placement bytes) (hget : instrs[index]? = some (.call sym))
    (hsym : placement.symbolAddr sym = some addr) (hrun : state.exitStatus = none)
    (hrip : state.rip = BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD index 0)) :
    step env state =
      exec env state (BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (index + 1) 0))
        (.callRel ((addr : Int) - (placement.codeBase + asm.offsets.getD index 0))) := by
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm assembled)
  have folded : asm.relocs.foldlM (patchStep placement) asm.bytes = some bytes := patched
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
  have hapart :
    ∀ reloc ∈ asm.relocs, reloc = r ∨ reloc.offset + 4 ≤ off ∨ off + 5 ≤ reloc.offset := by
    intro reloc hmem
    obtain ⟨j, instr, hj, hreloc, hlow, hhigh⟩ := layout.reloc_field reloc hmem
    have hjlt : j < instrs.length := (List.getElem?_eq_some_iff.mp hj).1
    rcases Nat.lt_trichotomy j index with hlt | heq | hgt
    · have := layout.mono (j + 1) index (by omega) (by omega); right; left; omega
    · subst heq; rw [hget] at hj; cases hj
      left; simp [relocAt] at hreloc; rw [← hreloc]; simp [r, ← hoff]
    · have := layout.mono (index + 1) j (by omega) (by omega); right; right; omega
  have hfit := layout.reloc_fit
  -- the patch of this call's field, which fits
  let field : Int := addr + r.addend - (placement.codeBase + r.offset)
  obtain ⟨hfits, hfield⟩ :=
    foldlM_patch_field _ r (Memory.natBytes (field % 2 ^ 32).toNat 4) (fitsSigned 32 field = true)
      (fun current out h => by
        simp only [patchStep, show r.symbol = sym from rfl, hsym, Option.bind_eq_bind,
          Option.bind_some] at h
        split at h <;> cases h; exact ⟨by assumption, rfl⟩)
      (patchStep_keeps placement) asm.relocs asm.bytes bytes folded hfit hrmem
      (fun x hx =>
        (hapart x hx).imp_right fun e => by
          simp [r]; omega)
  -- the patched bytes of the call: the opcode, then the field
  have hop : bytes[off]? = asm.bytes[off]? :=
    (patched_keeps layout patched off
        (fun x hx => by
          rcases hapart x hx with rfl | e | e <;>
            first
            | omega
            | simp [r])).2
  have := (patched_keeps layout patched asm.bytes.length (fun x hx => .inr (hfit x hx))).1
  have henc : encode (.callRel (field + 5)) = some (232 :: leSigned 4 field) := by
    simp [encode, hfits]
  have hslice' :
    (bytes.drop off).take (232 :: leSigned 4 field).length = 232 :: leSigned 4 field := by
    apply List.ext_getElem?
    rintro (_ | i) <;> simp only [List.getElem?_take, List.getElem?_drop]
    · have h0 := congrArg (·[0]?) hslice; simp at h0; simpa [hop] using h0
    · by_cases hi : i < 4
      · rw [show off + (i + 1) = off + 1 + i by omega, hfield i hi]
        simp [leSigned, Memory.natBytes, leBytes, List.range_succ, Nat.div_div_eq_div_mul,
          show i + 1 < 5 by omega]
      · simp [leSigned, leBytes, hi]; omega
  have hfetch :=
    fetch_at env state placement off bytes _ _ placed hrip henc
      (by simp [leSigned, leBytes, maxInstrLength])
      (by
        simp [leSigned, leBytes]; omega)
      hslice'
  simp only [step, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
    Option.bind_eq_bind, Option.bind_some, hrip, hnext]
  congr 1
  · apply BitVec.eq_of_toNat_eq; simp [leSigned, leBytes]; omega
  · congr 1; simp [field, r]; omega

/-! ## The callee's entry -/

/-- The state a `call` leaves: `rsp` lowered by a word and the return address stored there. -/
@[expose] public def calleeEntry (state : MachState) (rsp next : BitVec 64) (addr : Nat) : MachState :=
  { (state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat next with rip := BitVec.ofNat 64 addr }

/-- The word at `[rsp + offset]` of a state is read at `rsp + offset`. -/
public theorem load_at_rsp {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    {offset : Nat} (fits : rsp.toNat + offset < 2 ^ 64) :
    state.load 8 { base := .rsp, disp := (offset : Int) } =
      (state.loadAt 8 (rsp.toNat + offset)).bind id := by
  simp only [MachState.load, MachState.addr_rsp held offset fits, Option.bind_eq_bind,
    Option.bind_some]
  rfl

/-- The callee's entry loads as the state with the return address stored. -/
public theorem calleeEntry_loadAt (state : MachState) (rsp next : BitVec 64) (addr count at_ : Nat) :
    (calleeEntry state rsp next addr).loadAt count at_ =
      ((state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat next).loadAt count at_ :=
  rfl

/-- A push of a defined word at a writable word below `rsp` stores it there. -/
public theorem push_eq {state : MachState} {rsp : BitVec 64} (value : BitVec 64)
    (held : state.regs .rsp = some rsp) (writable : state.mem.writable (rsp - 8).toNat 8 = true) :
    state.push value = some ((state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat value) := by
  simp only [MachState.push, MachState.pushOpt, held, Option.bind_eq_bind, Option.bind_some]
  rw [MachState.storeAt_some value (by simpa [MachState.setReg] using writable)]

/-- `rsp` less a word, when `rsp` is at least a word. -/
public theorem toNat_sub_eight {rsp : BitVec 64} (h : 8 ≤ rsp.toNat) :
    (rsp - 8).toNat = rsp.toNat - 8 := by
  rw [BitVec.toNat_sub]; simp; omega

/-- What the callee's entry keeps of the state before the call, and its `rsp`. -/
public theorem calleeEntry_facts (state : MachState) (rsp next : BitVec 64) (addr : Nat) :
    (calleeEntry state rsp next addr).world = state.world ∧
      (calleeEntry state rsp next addr).exitStatus = state.exitStatus ∧
      (calleeEntry state rsp next addr).mem.regions = state.mem.regions ∧
      ((∀ a, state.undef a = false) → ∀ a, (calleeEntry state rsp next addr).undef a = false) ∧
      (∀ r, r ≠ .rsp → (calleeEntry state rsp next addr).regs r = state.regs r) ∧
      (calleeEntry state rsp next addr).regs .rsp = some (rsp - 8) ∧
      (∀ a,
        a < (rsp - 8).toNat ∨ (rsp - 8).toNat + 8 ≤ a →
          (calleeEntry state rsp next addr).mem.bytes a = state.mem.bytes a) := by
  refine
    ⟨rfl, rfl, rfl, fun h a => by
      simp only [calleeEntry, MachState.stored_undef]; split <;> simp [MachState.setReg, h],
      fun r hr => by simp [calleeEntry, MachState.setReg, hr], by
      simp [calleeEntry, MachState.setReg], fun a ha => ?_⟩
  simp only [calleeEntry, MachState.stored_mem]
  exact Backend.SelTarget.writeNat_bytes_apart _ _ ha

/-- The address a `call` reaches is the symbol's address. -/
public theorem callRel_target (codeBase off addr : Nat) :
    BitVec.ofNat 64 (codeBase + off) + BitVec.ofInt 64 ((addr : Int) - (codeBase + off)) =
      BitVec.ofNat 64 addr := by
  simpa using ofNat_add_ofInt_sub 0 (codeBase + off) addr

end Millipede.X64
