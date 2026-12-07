module

public import Millipede.Target.X64.SelOkPieces

/-!
# x86-64's calls and returns for generic selection

`ret_step`, `call_step` and `ccall_step` prove the fields of `SelTarget.Patterns` of the same
names for x86-64, each one machine step at an assembled instruction. A `ret` asks for no
relocation, so `step_at` runs it. A `call` does, and `callAt_step` reads its patched field with
`foldlM_patch_field`: the machine calls the C function whose entry is at the symbol's address, or
pushes the return address and jumps there. `ccall_step` reads the arguments with `callC_args` and
Lin's view of the buffers with `view_buffers`.
-/

@[expose] public section

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (codeAddr)

/-- **A return pops the return address into `rip`.** The `ret` asks for no relocation, so the
machine fetches and executes it as `step_at` says; its pop reads the word at `rsp`. -/
theorem ret_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (retAddr sp : BitVec 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some .ret →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    state.load 8 (rspMem 0) = some retAddr → state.regs .rsp = some sp →
    ∃ next, step env state = some next ∧ next.rip = retAddr ∧
      next.regs .rsp = some (sp + BitVec.ofNat 64 8) ∧
      (∀ r, r ≠ .rsp → next.regs r = state.regs r) ∧ next.mem = state.mem ∧
      next.undef = state.undef ∧ next.world = state.world ∧ next.exitStatus = none := by
  intro placed hget hrip hrun hret hsp
  obtain ⟨bytes, code⟩ := assembledAt placed
  rw [step_at code hrun hrip hget (by simp) rfl rfl]
  simp [MachState.load, MachState.addr, rspMem, hsp] at hret
  cases hload : state.loadAt 8 sp.toNat <;> simp only [hload, Option.bind_none, Option.bind_some,
    reduceCtorEq] at hret
  simp [exec, execPlain, MachState.pop, hsp, hload, hret, MachState.setReg, hrun]
  grind

/-! ## The bytes of a patched call -/

/-- A patch keeps the length and every byte outside its field. -/
theorem patchStep_keeps (placement : Placement) :
    ∀ bytes reloc out, patchStep placement bytes reloc = some out →
      reloc.offset + 4 ≤ bytes.length → out.length = bytes.length ∧
        ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]? := by
  intro bytes reloc out h hfit
  simp only [patchStep] at h
  cases htarget : placement.symbolAddr reloc.symbol <;>
    simp only [htarget, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  split at h <;> cases h
  exact patch_preserves bytes _ reloc.offset (by simp [Memory.natBytes]) hfit

/-- A fold of patches that succeeds patches the relocation `r`, so the patch's condition `fits`
holds, and leaves in its field the bytes its patch writes, when every relocation of the fold is `r`
or has a field apart from it. -/
theorem foldlM_patch_field (f : List UInt8 → AsmReloc → Option (List UInt8)) (r : AsmReloc)
    (field : List UInt8) (fits : Prop)
    (hr : ∀ bytes out, f bytes r = some out →
      fits ∧ out = bytes.take r.offset ++ field ++ bytes.drop (r.offset + 4))
    (hf : ∀ bytes reloc out, f bytes reloc = some out → reloc.offset + 4 ≤ bytes.length →
      out.length = bytes.length ∧
        ∀ p, p < reloc.offset ∨ reloc.offset + 4 ≤ p → out[p]? = bytes[p]?) :
    ∀ (relocs : List AsmReloc) (init result : List UInt8), relocs.foldlM f init = some result →
      (∀ reloc ∈ relocs, reloc.offset + 4 ≤ init.length) → r ∈ relocs →
      (∀ reloc ∈ relocs, reloc = r ∨ reloc.offset + 4 ≤ r.offset ∨ r.offset + 4 ≤ reloc.offset) →
      fits ∧ ∀ i, i < 4 → result[r.offset + i]? = field[i]? := by
  intro relocs
  induction relocs with
  | nil => intro _ _ _ _ hmem; cases hmem
  | cons reloc rest ih =>
    intro init result h hfit hmem hapart
    simp only [List.foldlM_cons] at h
    cases hstep : f init reloc <;> simp only [hstep, Option.bind_eq_bind, Option.bind_some,
      Option.bind_none, reduceCtorEq] at h
    rename_i mid
    obtain ⟨hlen, -⟩ := hf init reloc mid hstep (hfit reloc (by simp))
    by_cases inRest : r ∈ rest
    · exact ih mid result h (fun x hx => hlen ▸ hfit x (by simp [hx])) inRest
        (fun x hx => hapart x (by simp [hx]))
    obtain rfl : reloc = r := (List.mem_cons.mp hmem).elim Eq.symm (absurd · inRest)
    obtain ⟨ok, hmid⟩ := hr init mid hstep
    refine ⟨ok, fun i hi => ?_⟩
    -- the later patches keep the field
    have hkeep := foldlM_patch f hf rest mid result h
      (fun x hx => hlen ▸ hfit x (by simp [hx])) (reloc.offset + i) (fun x hx =>
        (hapart x (by simp [hx])).elim (fun e => absurd (e ▸ hx) inRest) fun e => by omega)
    have := hfit reloc (by simp)
    have hfield : field.length = 4 := by
      have := congrArg List.length hmid; simp at this hlen; omega
    rw [hkeep.2, hmid, List.append_assoc, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, Nat.min_eq_left (by omega : reloc.offset ≤ init.length)]
    rw [List.getElem?_append_left (by omega)]
    congr 1; omega

/-- A `call` at the state's instruction of a placed function, of a symbol placed at `addr`. This
is proof-only evidence. -/
structure CallAt (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) : Prop where
  /-- the function is placed -/
  placed : target.Placed env placement instrs asm state.mem
  /-- its instruction `i` is a call of the symbol -/
  get : instrs[i]? = some (.call sym)
  /-- the state is at that instruction -/
  rip : state.rip = codeAddr placement asm i
  /-- the process is running -/
  running : state.exitStatus = none
  /-- the symbol is placed at `addr` -/
  symbol : placement.symbolAddr sym = some addr

/-- **The machine runs a patched `call` as a call of its symbol's address.** It calls the C
function whose entry is there, or pushes the return address and jumps there. The proof reads the
patched field of the call's relocation, which no other relocation's field overlaps. -/
theorem callAt_step {env : MachEnv} {placement : Placement} {instrs : List Instr} {asm : AsmOut}
    {state : MachState} {i : Nat} {sym : String} {addr : Nat}
    (call : CallAt env placement instrs asm state i sym addr) :
    step env state = match cEntryAt env addr with
      | some entry => callC env state entry (codeAddr placement asm (i + 1))
      | none => (state.push (codeAddr placement asm (i + 1))).map
          ({ · with rip := BitVec.ofNat 64 addr }) := by
  obtain ⟨bytes, code⟩ := assembledAt call.placed
  have layout := asm.layout_of_holds instrs (assemble_holds instrs asm code.assembled)
  have hindex : i < instrs.length := (List.getElem?_eq_some_iff.mp call.get).1
  -- the assembled bytes of the call: the opcode, then a zero field
  have hok := layout.instrOk i _ call.get
  simp only [AsmOut.instrOk, expectedAt, encode, fitsSigned, leSigned] at hok
  simp only [show (-(2 : Int) ^ (32 - 1) ≤ 5 - 5 && 5 - 5 < (2 : Int) ^ (32 - 1)) = true by decide,
    ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, leBytes, List.length_cons,
    List.length_nil] at hok
  obtain ⟨⟨-, hnext⟩, hslice⟩ := hok
  have hrip := call.rip
  simp only [codeAddr] at hrip ⊢
  generalize hoff : asm.offsets.getD i 0 = off at hrip hnext hslice
  have hend := layout.le_length (i + 1) (by omega)
  -- this call's relocation, and every other relocation lies outside the call's bytes
  let r : AsmReloc := { offset := off + 1, symbol := sym, kind := .pc32, addend := -4 }
  have hrmem : r ∈ asm.relocs := by
    rw [layout.relocs, AsmOut.expectedRelocs, List.mem_filterMap]
    exact ⟨(.call sym, i), List.mem_zipIdx_iff_getElem?.mpr call.get, by simp [relocAt, r, ← hoff]⟩
  have hapart : ∀ reloc ∈ asm.relocs, reloc = r ∨ reloc.offset + 4 ≤ off ∨
      off + 5 ≤ reloc.offset := by
    intro reloc hmem
    obtain ⟨j, instr, hj, hreloc, hlow, hhigh⟩ := layout.reloc_field reloc hmem
    have hjlt : j < instrs.length := (List.getElem?_eq_some_iff.mp hj).1
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · have := layout.mono (j + 1) i (by omega) (by omega); omega
    · subst heq; rw [call.get] at hj; cases hj
      left; simp [relocAt] at hreloc; rw [← hreloc]; simp [r, ← hoff]
    · have := layout.mono (i + 1) j (by omega) (by omega); omega
  -- the patch of this call's field, which fits
  let field : Int := addr + r.addend - (placement.codeBase + r.offset)
  obtain ⟨hfits, hfield⟩ := foldlM_patch_field _ r (Memory.natBytes (field % 2 ^ 32).toNat 4)
    (fitsSigned 32 field = true)
    (fun current out h => by
      simp only [patchStep, show r.symbol = sym from rfl, call.symbol, Option.bind_eq_bind,
        Option.bind_some] at h
      split at h <;> cases h; exact ⟨by assumption, rfl⟩)
    (patchStep_keeps placement) asm.relocs asm.bytes bytes code.patched layout.reloc_fit hrmem
    (fun x hx => (hapart x hx).imp_right fun e => by simp [r]; omega)
  have hop : bytes[off]? = asm.bytes[off]? := (patched_keeps layout code.patched off
    (fun x hx => by rcases hapart x hx with rfl | e | e <;> first | omega | simp [r])).2
  have := (patched_keeps layout code.patched asm.bytes.length
    (fun x hx => .inr (layout.reloc_fit x hx))).1
  -- the patched bytes of the call: the opcode, then the field
  have hslice' : (bytes.drop off).take (232 :: leSigned 4 field).length =
      232 :: leSigned 4 field := by
    apply List.ext_getElem?
    rintro (_ | i) <;> simp only [List.getElem?_take, List.getElem?_drop]
    · have h0 := congrArg (·[0]?) hslice; simp at h0; simpa [hop] using h0
    · by_cases hi : i < 4
      · rw [show off + (i + 1) = off + 1 + i by omega, hfield i hi]
        simp [leSigned, Memory.natBytes, leBytes, List.range_succ, Nat.div_div_eq_div_mul,
          show i + 1 < 5 by omega]
      · simp [leSigned, leBytes, hi]; omega
  have hfetch := fetch_at env state placement.codeBase off bytes _ (.callRel (field + 5))
    code.placed hrip (by simp [encode, hfits]) (by simp [leSigned, leBytes, maxInstrLength])
    (by simp [leSigned, leBytes]; omega) hslice'
  have htarget : BitVec.ofNat 64 (placement.codeBase + off) + BitVec.ofInt 64 (field + 5) =
      BitVec.ofNat 64 addr := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, field, r]
    omega
  simp only [step, call.running, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfetch,
    Option.bind_eq_bind, Option.bind_some, exec, hrip, htarget, cEntryAt]
  rw [show BitVec.ofNat 64 (placement.codeBase + off) +
      BitVec.ofNat 64 (232 :: leSigned 4 field).length =
        BitVec.ofNat 64 (placement.codeBase + asm.offsets.getD (i + 1) 0) by
    apply BitVec.eq_of_toNat_eq; rw [hnext]; simp [leSigned, leBytes, Nat.add_assoc]]
  cases List.find? (fun x => x.addr == (BitVec.ofNat 64 addr).toNat) env.cEntries
  · cases state.push _ <;> rfl
  · rfl

/-- A push of a word at a writable word below `rsp` stores it there. -/
theorem push_eq {state : MachState} {sp : BitVec 64} (value : BitVec 64)
    (held : state.regs .rsp = some sp) (writable : state.mem.writable (sp - 8).toNat 8 = true) :
    state.push value = some (stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat value) := by
  simp only [MachState.push, MachState.pushOpt, held, Option.bind_eq_bind, Option.bind_some]
  rw [storeAt_some value (by simpa [MachState.setReg] using writable)]

/-- `rsp` less a word, when `rsp` is at least a word. -/
theorem toNat_sub_eight {sp : BitVec 64} (h : 8 ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 8).toNat = sp.toNat - 8 := by
  rw [BitVec.toNat_sub]; simp <;> omega

/-- **A call of code pushes the return address and enters the symbol's address.** -/
theorem call_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) (sp : BitVec 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some (.call sym) →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    placement.symbolAddr sym = some addr → target.cCall env addr = none →
    state.regs .rsp = some sp → sp.toNat % 16 = 0 → 8 ≤ sp.toNat →
    state.mem.writable (sp.toNat - 8) 8 = true → (∀ a, state.undef a = false) →
    ∃ next, step env state = some next ∧ next.rip = BitVec.ofNat 64 addr ∧
      next.regs .rsp = some (sp - BitVec.ofNat 64 8) ∧
      next.load 8 (rspMem 0) = some (codeAddr placement asm (i + 1)) ∧
      (∀ r, r ∈ argRegs ∨ r ∈ Reg.rbp :: calleeSaved → next.regs r = state.regs r) ∧
      (∀ a, inRange (sp.toNat - 8) 8 a = false → next.mem.bytes a = state.mem.bytes a) ∧
      next.mem.regions = state.mem.regions ∧ (∀ a, next.undef a = false) ∧
      next.world = state.world ∧ next.exitStatus = none := by
  intro placed hget hrip hrun hsym hc hsp _ room writable defined
  have stepped := callAt_step ⟨placed, hget, hrip, hrun, hsym⟩
  rw [← toNat_sub_eight room] at writable
  rw [show cEntryAt env addr = none by simpa [target] using hc, push_eq _ hsp writable] at stepped
  have held : (stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat
      (codeAddr placement asm (i + 1))).regs .rsp = some (sp - 8) := by
    simp [stored, MachState.markBytes, MachState.setReg]
  refine ⟨_, stepped, rfl, held, ?_, fun r hr => ?_, fun a ha => ?_, rfl, fun a => ?_, rfl, hrun⟩
  · -- the return address is the word at the new `rsp`
    change MachState.load (stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat
      (codeAddr placement asm (i + 1))) 8 (slotMem 0) = _
    simp only [MachState.load, addr_rsp held (offset := 0) (by omega), Nat.add_zero,
      Option.bind_eq_bind, Option.bind_some]
    rw [loadAt_stored_same (state.setReg .rsp (sp - 8)) (addr := (sp - 8).toNat) _ writable,
      ofNat_toNat_mod_eight]; rfl
  · have : r ≠ .rsp := (by decide : ∀ r ∈ argRegs ++ Reg.rbp :: calleeSaved, r ≠ .rsp) r
      (List.mem_append.mpr hr)
    simp [stored, MachState.markBytes, MachState.setReg, this]
  · simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
    exact SelTarget.writeNat_bytes_apart _ _ (by simp; omega)
  · simp [stored, MachState.markBytes, MachState.setReg, defined]

/-! ## A call of C -/

/-- Writing the answer of a call of C keeps the regions and every byte outside its buffers, and
writes a byte alike on two memories that hold it alike. -/
theorem writeBuffers_bytes (args : List Nat) (a : Nat) (bufs : List Buffer) :
    ∀ (mem mem' : Memory) (out : List UInt8),
      (mem.writeBuffers args bufs out).regions = mem.regions ∧
      ((∀ buf ∈ bufs, ¬ (buf.addr args ≤ a ∧ a < buf.addr args + buf.len)) →
        (mem.writeBuffers args bufs out).bytes a = mem.bytes a) ∧
      (mem.bytes a = mem'.bytes a →
        (mem.writeBuffers args bufs out).bytes a = (mem'.writeBuffers args bufs out).bytes a) := by
  induction bufs with
  | nil => simp [Memory.writeBuffers]
  | cons buf bufs ih =>
    intro mem mem' out
    obtain ⟨regions, outside, congr⟩ := ih (mem.writeBytes (buf.addr args) (out.take buf.len))
      (mem'.writeBytes (buf.addr args) (out.take buf.len)) (out.drop buf.len)
    simp only [Memory.writeBuffers, List.mem_cons, forall_eq_or_imp]
    refine ⟨regions, fun ⟨here, rest⟩ => (outside rest).trans ?_, fun same => congr ?_⟩ <;>
      simp only [Memory.writeBytes, List.length_take] <;> split <;> first | rfl | omega | exact same

/-- Writing the answer on the machine writes it on the machine's memory and leaves every defined
byte defined. -/
theorem writeBuffers_eq (args : List Nat) :
    ∀ (bufs : List Buffer) (state : MachState) (out : List UInt8), ∃ undef : Nat → Bool,
      state.writeBuffers args bufs out =
        { state with mem := state.mem.writeBuffers args bufs out, undef } ∧
      ((∀ a, state.undef a = false) → ∀ a, undef a = false)
  | [], state, _ => ⟨state.undef, rfl, fun h => h⟩
  | buf :: bufs, state, out => by
    obtain ⟨undef, eq, defined⟩ := writeBuffers_eq args bufs
      { state.markBytes (buf.addr args) buf.len false with
        mem := state.mem.writeBytes (buf.addr args) (out.take buf.len) } (out.drop buf.len)
    refine ⟨undef, by simp only [MachState.writeBuffers]; rw [eq]; rfl, fun h => defined ?_⟩
    intro a
    simp only [MachState.markBytes]
    split <;> simp [h]

/-- The buffers of a call accessible in Lin's view of memory are accessible on the machine, and
its input buffers hold the machine's bytes. -/
theorem view_buffers {linMem machMem : Memory} {hidden : Nat → Bool}
    (view : MemView linMem machMem hidden) {buffers : SyscallBuffers} {args : List Nat}
    (access : buffers.accessible args linMem = true) :
    buffers.accessible args machMem = true ∧
      (buffers.inputs.flatMap fun buf => machMem.readBytes (buf.addr args) buf.len) =
        buffers.inputs.flatMap fun buf => linMem.readBytes (buf.addr args) buf.len := by
  simp only [SyscallBuffers.accessible, Bool.and_eq_true, List.all_eq_true] at access ⊢
  refine ⟨⟨fun buf hbuf => SelTarget.readable_iff.mpr fun i lt => (view.readable _
      (SelTarget.readable_iff.mp (access.1 buf hbuf) i lt)).1, fun buf hbuf =>
    SelTarget.writable_iff.mpr fun i lt => view.writable _
      (SelTarget.writable_iff.mp (access.2 buf hbuf) i lt)⟩,
    congrArg List.flatten (List.map_congr_left fun buf hbuf => ?_)⟩
  simp only [Memory.readBytes]
  exact List.map_congr_left fun i hi => view.agree _ (view.readable _
    (SelTarget.readable_iff.mp (access.1 buf hbuf) i (by simpa using hi))).2

/-- A `mapM` that gives each element's image gives the list of images. -/
theorem mapM_some {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (∀ i (h : i < xs.length) (h' : i < ys.length), f xs[i] = some ys[i]) → xs.mapM f = some ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, each => by
    have head : f x = some y := each 0 (by simp) (by simp)
    simp only [List.mapM_cons, head, Option.bind_eq_bind, Option.bind_some,
      mapM_some f xs ys (by simpa using len) (fun i h h' => each (i + 1) (by simpa using h)
        (by simpa using h')), Option.pure_def]
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

/-- The machine's `callC` reads the argument words that `ArgsAt` places. -/
theorem callC_args {state : MachState} {sp : BitVec 64} {args : List (BitVec 64)}
    (argsAt : target.ArgsAt state sp args) :
    (cArgRegs.take args.length).mapM state.regs = some (args.take argRegs.length) ∧
      (List.range (args.length - cArgRegs.length)).mapM (fun i =>
          (state.loadAt 8 (sp + BitVec.ofNat 64 (8 * i)).toNat).bind fun word => word) =
        some (args.drop argRegs.length) := by
  have regArgs : ∀ i (h : i < argRegs.length) (h' : i < args.length),
    state.regs argRegs[i] = some args[i] := argsAt.regArgs
  have stackArgs : ∀ i (h : i < args.length), argRegs.length ≤ i →
      target.load8 state (sp + BitVec.ofNat 64 (8 * (i - argRegs.length))).toNat = some args[i] :=
    argsAt.stackArgs
  refine ⟨mapM_some _ _ _ (by simp [cArgRegs, argRegs, Nat.min_comm]) fun i h h' => ?_,
    mapM_some _ _ _ (by simp [cArgRegs, argRegs]) fun i h h' => ?_⟩
  · simp only [List.getElem_take]
    exact regArgs i (by simp [cArgRegs] at h; simp [argRegs]; omega) (by simp at h'; omega)
  · simp only [List.getElem_range, List.getElem_drop]
    have load := stackArgs (argRegs.length + i) (by simp at h'; omega) (by omega)
    rw [show argRegs.length + i - argRegs.length = i by omega] at load
    rw [← load]
    simp only [MachState.loadAt, SelTarget.load8, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc, Option.bind_some]
    rfl

/-- **A call of C makes the call in one step, returning as its meaning says.** The machine's
`callC` reads the arguments where `ArgsAt` puts them and the input buffers as Lin sees them, and
writes the answer over the buffers; a byte Lin hides is not in a buffer Lin may write. -/
theorem ccall_step (env : MachEnv) (placement : Placement) (instrs : List Instr) (asm : AsmOut)
    (state : MachState) (i : Nat) (sym : String) (addr : Nat) (sp : BitVec 64)
    (meaning : World → List (BitVec 64) → Memory → Option (CallOutcome 64))
    (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome 64) :
    target.Placed env placement instrs asm state.mem → instrs[i]? = some (.call sym) →
    state.rip = codeAddr placement asm i → state.exitStatus = none →
    placement.symbolAddr sym = some addr → target.cCall env addr = some meaning →
    state.regs .rsp = some sp → sp.toNat % 16 = 0 → 8 ≤ sp.toNat →
    state.mem.writable (sp.toNat - 8) 8 = true → (∀ a, state.undef a = false) →
    (∀ r ∈ Reg.rbp :: calleeSaved, (state.regs r).isSome) → target.ArgsAt state sp args →
    MemView linMem state.mem (fun a => hidden a || inRange (sp.toNat - 8) 8 a) →
    meaning state.world args linMem = some outcome →
    ∃ next, step env state = some next ∧
      target.ExitOk state (sp - BitVec.ofNat 64 8) (codeAddr placement asm (i + 1)) 8 hidden
        outcome next := by
  intro placed hget hrip hrun hsym hc hsp aligned room writable defined _ argsAt view hmeaning
  obtain ⟨entry, hentry, rfl⟩ : ∃ entry, cEntryAt env addr = some entry ∧
      cCallMeaning env.oracle entry = meaning := by simpa [target] using hc
  rw [callAt_step ⟨placed, hget, hrip, hrun, hsym⟩, hentry]
  simp only [cCallMeaning] at hmeaning
  split at hmeaning <;> simp only [Option.some.injEq, reduceCtorEq] at hmeaning
  rename_i ok; obtain ⟨count, access⟩ := ok; subst hmeaning
  obtain ⟨regs, stack⟩ := callC_args argsAt
  have hsub := toNat_sub_eight room
  rw [← hsub] at writable
  simp only [callC, hsp, ← count, regs, stack, push_eq _ hsp writable, Option.bind_eq_bind,
    Option.bind_some, List.take_append_drop]
  -- the machine's checks pass, and it reads the bytes Lin reads
  obtain ⟨machAccess, inputs⟩ := view_buffers view access
  simp only [show (sp.toNat % 16 != 0) = false by simp [aligned], machAccess, inputs,
    show ∀ words, (entry.buffers words).definedIn words state = true by
      simp [SyscallBuffers.definedIn, MachState.anyUndef, defined],
    Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  -- name the words, the buffers, the extern call's outcome and the state after the push
  generalize args.map (·.toNat) = words at *
  generalize entry.buffers words = buffers at *
  generalize World.callExtern env.oracle state.world _ = extern
  let pushed : MachState :=
    stored (state.setReg .rsp (sp - 8)) 8 (sp - 8).toNat (codeAddr placement asm (i + 1))
  obtain ⟨undef, written, writtenDefined⟩ :=
    writeBuffers_eq words buffers.writes pushed extern.answer.bytesOut
  rw [written]
  let answered : Memory := pushed.mem.writeBuffers words buffers.writes extern.answer.bytesOut
  have linRegions := (writeBuffers_bytes words 0 buffers.writes linMem linMem
    extern.answer.bytesOut).1
  have regions : answered.regions = state.mem.regions :=
    (writeBuffers_bytes words 0 buffers.writes pushed.mem linMem extern.answer.bytesOut).1
  have regsEq : ∀ s : MachState, target.regs s = s.regs := fun _ => rfl
  -- the three ways the result returns, each a state as `ExitOk` asks
  by_cases hres : entry.hiddenResult = true <;> by_cases two : entry.resultWords = 2 <;>
    simp only [hres, two, ite_true, ite_false, Bool.false_eq_true] <;> refine ⟨_, rfl, ?_⟩
  all_goals
    refine { pc := rfl, running := hrun, spKept := ?_, kept := fun r hr => ?_
             results := fun j h h' => ?_, world := rfl, mem := fun a outside => ?_
             regions := regions, defined := fun a => writtenDefined (fun a => by
               simp [pushed, stored, MachState.markBytes, MachState.setReg, defined]) a
             readable := fun a h => ?_, writable := fun a h => ?_ }
    · simp [regsEq, show target.sp = .rsp from rfl, show target.retBytes = 8 from rfl,
        MachState.setReg, BitVec.sub_add_cancel]
    · -- `rbp` and the callee-saved registers are neither caller-saved nor results
      have := (by decide : ∀ r ∈ Reg.rbp :: calleeSaved,
        r ∉ callerSavedRegs ∧ r ≠ .rsp ∧ r ≠ .rax ∧ r ≠ .rdx) r hr
      simp [regsEq, pushed, stored, MachState.markBytes, MachState.setReg, MachState.forgetRegs,
        this]
    · -- the result words are in `rax` and `rdx`
      rcases j with _ | _ | j
      · rw [regsEq, show target.kit.conv.results[0]'h' = Reg.rax from rfl]
        simp_all [cResults, MachState.setReg]
      · rw [regsEq, show target.kit.conv.results[1]'h' = Reg.rdx from rfl]
        simp only [cResults] at h ⊢
        split at h <;> (try split at h) <;> simp_all [MachState.setReg] <;> omega
      · exact absurd h' (Nat.not_lt.mpr (Nat.le_add_left 2 j))
    · -- a byte outside the return address is the outcome's, or as at entry when hidden
      change inRange ((sp - BitVec.ofNat 64 8).toNat + 8 - 8) 8 a = false at outside
      simp only [hsub, inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at outside
      have kept : pushed.mem.bytes a = state.mem.bytes a :=
        SelTarget.writeNat_bytes_apart _ _ (by simp; omega)
      change answered.bytes a = _
      cases hh : hidden a
      · exact (writeBuffers_bytes words a buffers.writes _ linMem _).2.2
          (kept.trans (view.agree a (by simp [hh, inRange]; omega)))
      · exact ((writeBuffers_bytes words a buffers.writes _ linMem _).2.1 fun buf hbuf inside => by
          have := SelTarget.MemView.visibleOfWritable view (writes_writable access buf hbuf)
            inside.1 inside.2
          simp [hh] at this).trans kept
    · rw [Memory.readable, linRegions] at h
      obtain ⟨readable, visible⟩ := view.readable a h
      simp only [Bool.or_eq_false_iff] at visible
      exact ⟨show answered.readable a 1 = true by simpa [Memory.readable, regions] using readable,
        visible.1⟩
    · rw [Memory.writable, linRegions] at h
      change answered.writable a 1 = true
      simpa [Memory.writable, regions] using view.writable a h

end Millipede.X64.Sel
