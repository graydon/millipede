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

/-- Specification of a target relocation `reloc`, its replacement 4-byte `field`, and the fitting
predicate `fits` established when `step` patches `reloc`. This is a mix: `step`, `reloc`, and
`field` are data; `fits`, `stepAt`, and `stepKeeps` are proofs. -/
private structure PatchFieldSpec where
  /-- relocation patching step function -/
  step : List UInt8 → AsmReloc → Option (List UInt8)
  /-- distinguished relocation whose patched bytes are tracked -/
  reloc : AsmReloc
  /-- expected 4-byte replacement field -/
  field : List UInt8
  /-- side condition guaranteed when `step` patches `reloc` -/
  fits : Prop
  /-- patching `reloc` guarantees `fits` and splices `field` at `reloc.offset` -/
  stepAt :
    ∀ bytes out,
      step bytes reloc = some out →
        fits ∧ out = bytes.take reloc.offset ++ field ++ bytes.drop (reloc.offset + 4)
  /-- every relocation step preserves total length and bytes outside its 4-byte field -/
  stepKeeps : PatchStepKeeps step

/-- Preconditions for `foldlM_patch_field`, packaging the fold result, relocation bounds,
membership of `spec.reloc`, and disjointness of all other relocations. This is proof-only
evidence. -/
private structure PatchFieldReady (spec : PatchFieldSpec) (relocs : List AsmReloc)
    (init result : List UInt8) : Prop where
  /-- folding `spec.step` across `relocs` from `init` produces `result` -/
  folded : relocs.foldlM spec.step init = some result
  /-- every relocation field fits within `init` -/
  fits : ∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length
  /-- `spec.reloc` occurs in `relocs` -/
  mem : spec.reloc ∈ relocs
  /-- every other relocation is disjoint from `spec.reloc`'s 4-byte field -/
  apart :
    ∀ reloc ∈ relocs,
      reloc = spec.reloc ∨
        reloc.offset + 4 ≤ spec.reloc.offset ∨ spec.reloc.offset + 4 ≤ reloc.offset

/-- A fold of patches whose relocations are `spec.reloc` or apart from it meets `spec.fits` and
leaves in `spec.reloc`'s field the bytes its patch writes. -/
private theorem foldlM_patch_field (spec : PatchFieldSpec) {relocs : List AsmReloc}
    {init result : List UInt8} (ready : PatchFieldReady spec relocs init result) :
    spec.fits ∧ ∀ i, i < 4 → result[spec.reloc.offset + i]? = spec.field[i]? := by
  induction relocs generalizing init with
  | nil => cases ready.mem
  | cons reloc rest ih =>
    have hfold := ready.folded
    simp only [List.foldlM_cons] at hfold
    cases hstep : spec.step init reloc <;>
      simp only [hstep, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
        reduceCtorEq] at hfold
    rename_i mid
    obtain ⟨hlen, -⟩ := spec.stepKeeps.keeps init reloc mid hstep (ready.fits reloc (by simp))
    have restFits : ∀ x ∈ rest, x.offset + 4 ≤ mid.length := by
      intro x hx
      rw [hlen]
      exact ready.fits x (by simp [hx])
    by_cases inRest : spec.reloc ∈ rest
    · exact
        ih {
            folded := hfold
            fits := restFits
            mem := inRest
            apart := fun x hx => ready.apart x (by simp [hx]) }
    obtain rfl : reloc = spec.reloc := (List.mem_cons.mp ready.mem).elim Eq.symm (absurd · inRest)
    obtain ⟨ok, hmid⟩ := spec.stepAt init mid hstep
    refine ⟨ok, fun i hi => ?_⟩
    have hkeep :=
      foldlM_patch (pos := spec.reloc.offset + i)
        { stepKeeps := spec.stepKeeps
          folded := hfold
          fits := restFits
          apart := fun x hx =>
            (ready.apart x (by simp [hx])).elim
              (fun eq => by
                rw [eq] at hx
                exact absurd hx inRest)
              (fun apart => by omega) }
    have hfitReloc := ready.fits spec.reloc (by simp)
    have hfield : spec.field.length = 4 := by
      have hlenMid := congrArg List.length hmid
      simp at hlenMid hlen
      omega
    have hright : (init.take spec.reloc.offset).length ≤ spec.reloc.offset + i := by
      simp
      omega
    rw [hkeep.2, hmid, List.append_assoc, List.getElem?_append_right hright]
    simp only [List.length_take, Nat.min_eq_left (by omega : spec.reloc.offset ≤ init.length)]
    rw [List.getElem?_append_left (by omega)]
    congr 1
    omega

/-- Inputs describing one patched `call sym` instruction step at `index`. This is data. -/
public structure CallStepSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- patched assembled code -/
  code : PatchedCode
  /-- current machine state -/
  state : MachState
  /-- index of the `call sym` instruction -/
  index : Nat
  /-- called symbol name -/
  sym : String
  /-- resolved address of `sym` -/
  addr : Nat

/-- Preconditions for `call_step`, ensuring that `site.code` is assembled and placed, `site.index`
holds `call site.sym`, `site.sym` resolves to `site.addr`, and the machine is running at
`site.index`. This is proof-only evidence. -/
public structure CallStepReady (site : CallStepSite) : Prop where
  /-- `site.code` was assembled by `assemble` -/
  assembled : assemble site.code.instrs = .ok site.code.asm
  /-- `site.code.bytes` were produced by `patchedBytes` -/
  patched : patchedBytes site.code.placement site.code.asm = some site.code.bytes
  /-- `site.code.bytes` are placed in executable memory -/
  placed : CodePlaced site.env site.state.mem site.code.placement site.code.bytes
  /-- `call site.sym` sits at `site.index` -/
  instrAt : site.code.instrs[site.index]? = some (.call site.sym)
  /-- `site.sym` resolves to `site.addr` in `site.code.placement` -/
  symAddr : site.code.placement.symbolAddr site.sym = some site.addr
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `rip` points to the byte offset of `site.index` -/
  rip :
    site.state.rip =
      BitVec.ofNat 64 (site.code.placement.codeBase + site.code.asm.offsets.getD site.index 0)

/-- Evidence characterizing the patched 5-byte `call` instruction slice at `site.index`. This is
proof-only evidence. -/
private structure CallPatchedSlice (site : CallStepSite) (field : Int) : Prop where
  /-- the offset of the next instruction is 5 bytes past `site.index` -/
  nextOff :
    site.code.asm.offsets.getD (site.index + 1) 0 = site.code.asm.offsets.getD site.index 0 + 5
  /-- the 5-byte call fits within `site.code.bytes` -/
  fitsBytes :
    site.code.asm.offsets.getD site.index 0 + (232 :: leSigned 4 field).length ≤
      site.code.bytes.length
  /-- encoding `.callRel (field + 5)` produces the 5-byte sequence -/
  encoded : encode (.callRel (field + 5)) = some (232 :: leSigned 4 field)
  /-- slicing `site.code.bytes` at `site.index`'s offset recovers the 5-byte encoding -/
  slice :
    (site.code.bytes.drop (site.code.asm.offsets.getD site.index 0)).take
        (232 :: leSigned 4 field).length =
      232 :: leSigned 4 field

/-- Every relocation in `site.code.asm.relocs` either is the call's own PC-relative relocation or
lies outside the 5-byte call instruction at `off`. -/
private theorem call_relocs_apart {site : CallStepSite}
    (layout : site.code.asm.Layout site.code.instrs)
    (instrAt : site.code.instrs[site.index]? = some (.call site.sym))
    (nextOff :
      site.code.asm.offsets.getD (site.index + 1) 0 = site.code.asm.offsets.getD site.index 0 + 5) :
    let off := site.code.asm.offsets.getD site.index 0
    let r : AsmReloc := { offset := off + 1, symbol := site.sym, kind := .pc32, addend := -4 }
    ∀ reloc ∈ site.code.asm.relocs,
      reloc = r ∨ reloc.offset + 4 ≤ off ∨ off + 5 ≤ reloc.offset := by
  intro off r reloc hmem
  have hindex : site.index < site.code.instrs.length := (List.getElem?_eq_some_iff.mp instrAt).1
  obtain ⟨j, instr, rf⟩ := layout.reloc_field reloc hmem
  have hjlt : j < site.code.instrs.length := (List.getElem?_eq_some_iff.mp rf.instrAt).1
  have hlow := rf.startLe
  have hhigh := rf.endLe
  rcases Nat.lt_trichotomy j site.index with hlt | rfl | hgt
  · have hmono := layout.mono (j + 1) site.index (by omega) (by omega)
    right
    left
    omega
  · have hfi := rf.instrAt
    rw [instrAt, Option.some.injEq] at hfi
    have hrel := rf.relocEq
    rw [← hfi] at hrel
    left
    simp [relocAt] at hrel
    rw [← hrel]
    simp [r, off, List.getD_eq_getElem?_getD]
  · have hmono := layout.mono (site.index + 1) j (by omega) (by omega)
    right
    right
    omega

/-- Slicing `site.code.bytes` at `off` recovers `232 :: leSigned 4 field` once the opcode byte and
the 4 patched displacement bytes match. -/
private theorem call_slice_eq {site : CallStepSite} {field : Int}
    (hop :
      site.code.bytes[site.code.asm.offsets.getD site.index 0]? =
        site.code.asm.bytes[site.code.asm.offsets.getD site.index 0]?)
    (hslice :
      (site.code.asm.bytes.drop (site.code.asm.offsets.getD site.index 0)).take 5 =
        [232, 0, 0, 0, 0])
    (hfield :
      ∀ i < 4,
        site.code.bytes[site.code.asm.offsets.getD site.index 0 + 1 + i]? =
          (Memory.natBytes (field % 2 ^ 32).toNat 4)[i]?) :
    let off := site.code.asm.offsets.getD site.index 0
    (site.code.bytes.drop off).take (232 :: leSigned 4 field).length = 232 :: leSigned 4 field := by
  intro off
  apply List.ext_getElem?
  rintro (_ | i) <;> simp only [List.getElem?_take, List.getElem?_drop]
  · have h0 := congrArg (·[0]?) hslice
    simp only [List.getElem?_take, List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    have h0' : site.code.asm.bytes[off]? = some 232 := by simpa [off] using h0
    simpa [off] using hop.trans h0'
  · by_cases hi : i < 4
    · rw [show off + (i + 1) = off + 1 + i by omega, hfield i hi]
      simp [leSigned, Memory.natBytes, leBytes, List.range_succ, Nat.div_div_eq_div_mul,
        show i + 1 < 5 by omega]
    · simp [leSigned, leBytes, hi]
      omega

/-- The patched bytes at a `call` instruction encode `.callRel (field + 5)` and fit in
`site.code.bytes`. -/
private theorem call_patched_slice (site : CallStepSite) (ready : CallStepReady site) :
    let off := site.code.asm.offsets.getD site.index 0
    let field : Int := site.addr + (-4 : Int) - (site.code.placement.codeBase + (off + 1))
    CallPatchedSlice site field := by
  intro off field
  have layout :=
    site.code.asm.layout_of_holds site.code.instrs
      (assemble_holds site.code.instrs site.code.asm ready.assembled)
  have valid : site.code.Valid := ⟨layout, ready.patched⟩
  have hindex : site.index < site.code.instrs.length :=
    (List.getElem?_eq_some_iff.mp ready.instrAt).1
  have hok := layout.instrOk site.index _ ready.instrAt
  simp only [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned] at hok
  simp only [show (-(2 : Int) ^ (32 - 1) ≤ 5 - 5 && 5 - 5 < (2 : Int) ^ (32 - 1)) = true by decide,
    ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have hnext : site.code.asm.offsets.getD (site.index + 1) 0 = off + 5 := by
    simpa [leBytes, off] using hok.1.2
  have hslice := hok.2
  simp only [leBytes, List.length_cons, List.length_nil] at hslice
  have hrmem := layout.call_reloc ready.instrAt
  have hend := layout.le_length (site.index + 1) (by omega)
  let r : AsmReloc := { offset := off + 1, symbol := site.sym, kind := .pc32, addend := -4 }
  have hapart := call_relocs_apart layout ready.instrAt hnext
  have hfit := layout.reloc_fit
  let hspec : PatchFieldSpec :=
    { step := patchStep site.code.placement
      reloc := r
      field := Memory.natBytes (field % 2 ^ 32).toNat 4
      fits := fitsSigned 32 field = true
      stepAt := fun current out h => by
        simp only [patchStep, show r.symbol = site.sym from rfl, ready.symAddr, Option.bind_eq_bind,
          Option.bind_some] at h
        split at h <;> cases h
        exact ⟨by assumption, rfl⟩
      stepKeeps := patchStep_keeps site.code.placement }
  obtain ⟨hfits, hfield⟩ :=
    foldlM_patch_field hspec
      { folded := ready.patched
        fits := hfit
        mem := hrmem
        apart := fun x hx =>
          (hapart x hx).imp_right fun e => by
            dsimp only [hspec, r]
            omega }
  have hfits' : fitsSigned 32 field = true := hfits
  have hop : site.code.bytes[off]? = site.code.asm.bytes[off]? :=
    (patched_keeps valid off fun x hx => by
        rcases hapart x hx with rfl | e | e
        · left
          dsimp only [off]
          omega
        · omega
        · omega).2
  have hbytesLen := (patched_keeps valid site.code.asm.bytes.length fun x hx => .inr (hfit x hx)).1
  exact
    { nextOff := hnext
      fitsBytes := by
        simp only [leSigned, leBytes, List.length_cons, List.length_nil]
        change off + (0 + 1 + 1 + 1 + 1 + 1) ≤ site.code.bytes.length
        omega
      encoded := by simp [encode, hfits']
      slice := call_slice_eq hop hslice hfield }

/-- The machine runs a patched `call` as a call of its symbol's address. -/
public theorem call_step (site : CallStepSite) (ready : CallStepReady site) :
    step site.env site.state =
      exec site.env site.state
        (BitVec.ofNat 64
          (site.code.placement.codeBase + site.code.asm.offsets.getD (site.index + 1) 0))
        (.callRel
          ((site.addr : Int) -
            (site.code.placement.codeBase + site.code.asm.offsets.getD site.index 0))) := by
  let off := site.code.asm.offsets.getD site.index 0
  let field : Int := site.addr + (-4 : Int) - (site.code.placement.codeBase + (off + 1))
  have ps := call_patched_slice site ready
  have hfetch :=
    fetch_at
      { env := site.env
        state := site.state
        placement := site.code.placement
        offset := off
        bytes := site.code.bytes
        enc := 232 :: leSigned 4 field
        instr := .callRel (field + 5) }
      { placed := ready.placed
        rip := ready.rip
        encoded := ps.encoded
        lenLe := by simp [leSigned, leBytes, maxInstrLength]
        fits := ps.fitsBytes
        slice := ps.slice }
  simp only [step, ready.running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
    Option.bind_eq_bind, Option.bind_some, ready.rip, ps.nextOff]
  congr 1
  · apply BitVec.eq_of_toNat_eq
    simp [leSigned, leBytes]
    omega
  · congr 1
    simp [field, off]
    omega

/-! ## The callee's entry -/

/-- The state a `call` leaves: `rsp` lowered by a word and the return address stored there. -/
@[expose]
public def calleeEntry (state : MachState) (rsp next : BitVec 64) (addr : Nat) : MachState :=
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
public theorem calleeEntry_loadAt (state : MachState) (rsp next : BitVec 64)
    (addr count at_ : Nat) :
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
  rw [BitVec.toNat_sub]
  simp
  omega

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
      simp only [calleeEntry, MachState.stored_undef]
      split <;> simp [MachState.setReg, h], fun r hr => by simp [calleeEntry, MachState.setReg, hr],
      by simp [calleeEntry, MachState.setReg], fun a ha => ?_⟩
  simp only [calleeEntry, MachState.stored_mem]
  exact Backend.SelTarget.writeNat_bytes_apart _ _ ha

/-- The address a `call` reaches is the symbol's address. -/
public theorem callRel_target (codeBase off addr : Nat) :
    BitVec.ofNat 64 (codeBase + off) + BitVec.ofInt 64 ((addr : Int) - (codeBase + off)) =
      BitVec.ofNat 64 addr := by
  simpa using ofNat_add_ofInt_sub 0 (codeBase + off) addr

end Millipede.X64
