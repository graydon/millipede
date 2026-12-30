module

public import Millipede.Target.X64.WindowsProofs
public import Millipede.Target.X64.ReactorRun
public import Millipede.Target.X64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Backend.OsProofs
import Millipede.Target.X64.SelOk
import Millipede.Link.Realise

/-!
# Windows target lifting and runtime service stub realisation
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and Windows step laws -/

/-- No loaded PE import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def windowsImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- Loaded PE image and byte range checked to be free of imported thunk entries. This is data. -/
private structure ImportFreeRange where
  /-- loaded PE image providing the import table -/
  loaded : Loader.Loaded
  /-- base address of the code range -/
  addr : Nat
  /-- byte length of the code range -/
  count : Nat

/-- On any import-free code range `[r.addr, r.addr + r.count)`, `windowsStep` equals `X64.step`. -/
private theorem windowsStep_eq_step {env : MachEnv} {state : MachState} {r : ImportFreeRange}
    (hfree : windowsImportFree r.loaded.imports r.addr r.count = true)
    (hlo : r.addr ≤ state.rip.toNat) (hhi : state.rip.toNat < r.addr + r.count) :
    windowsStep env r.loaded state = step env state := by
  unfold windowsStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone :
      r.loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.rip) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange r.addr r.count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]
          simp [Backend.inRange, hlo, hhi]
        simp_all
    simp [hnone]

/-- Selection target for `x86_64-windows` whose execution steps via `windowsStep`. -/
@[expose]
public def windowsTarget : Backend.SelTarget :=
  { X64.target with
    Env := MachEnv × Loader.Loaded
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      executable env.1 addr count && windowsImportFree env.2.imports addr count
    cCall := fun env addr => X64.target.cCall env.1 addr
    cHiddenAt := fun env addr => X64.target.cHiddenAt env.1 addr
    step := fun env state => windowsStep env.1 env.2 state }

/-- Evidence extracted from `windowsTarget.Placed` giving `X64.target.Placed` and an import-free
patched code slice. This is proof-only evidence. -/
private structure PlacedX64Out (env : windowsTarget.Env) (placement : Placement)
    (instrs : List Instr) (asm : AsmOut) (mem : Memory) (bytes : List UInt8) : Prop where
  /-- the function is placed under `X64.target` -/
  x64Placed : X64.target.Placed env.1 placement instrs asm mem
  /-- patching `asm` for `placement` yields `bytes` -/
  patched : X64.target.patch placement asm = some bytes
  /-- the patched code piece belongs to `placement.code` -/
  piece : { base := placement.codeBase, bytes := bytes } ∈ placement.code
  /-- the patched range is disjoint from all PE import thunks -/
  importFree : windowsImportFree env.2.imports placement.codeBase bytes.length = true

/-- Any placed code under `windowsTarget` is placed under `X64.target` on an import-free range. -/
private theorem placed_toX64 {env : windowsTarget.Env} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {mem : Memory} (placed : windowsTarget.Placed env placement instrs asm mem) :
    ∃ bytes, PlacedX64Out env placement instrs asm mem bytes := by
  rcases placed.placed with ⟨bytes, hpatch, hmem⟩
  have hfetch := (placed.codeIn _ hmem).fetchable
  simp only [windowsTarget, Bool.and_eq_true] at hfetch
  exact
    ⟨bytes,
      ⟨placed.assembled, placed.aligned, ⟨bytes, hpatch, hmem⟩, fun piece hp =>
        have hcp := placed.codeIn piece hp
        ⟨hcp.bytesAt, (Bool.and_eq_true _ _ |>.mp hcp.fetchable).1, hcp.readOnly, hcp.noWrap⟩⟩,
      hpatch, hmem, hfetch.2⟩

/-- Every encoded x86-64 machine instruction has positive byte length. -/
private theorem enc_pos' {i : MachInstr} {e : List UInt8} (h : encode i = some e) :
    0 < e.length := by
  have hd := decode_encode i e [] h
  cases e with
  | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
  | cons _ _ => exact Nat.zero_lt_succ _

/-- Inputs identifying a non-label instruction at `pc` inside a placed Windows function. This is
data. -/
private structure PlacedRipSite where
  /-- Windows selection environment -/
  env : windowsTarget.Env
  /-- placement of the function -/
  placement : Placement
  /-- instruction list of the function -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : MachState
  /-- instruction index in `instrs` -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr

/-- Preconditions for `placed_rip_eq_step`. This is proof-only evidence. -/
private structure PlacedRipReady (s : PlacedRipSite) : Prop where
  /-- the function is placed in `s.state.mem` under `windowsTarget` -/
  placed : windowsTarget.Placed s.env s.placement s.instrs s.asm s.state.mem
  /-- `s.instr` sits at `s.pc` -/
  instrAt : s.instrs[s.pc]? = some s.instr
  /-- `s.instr` is not a label pseudo-instruction -/
  notLabel : ∀ l, s.instr ≠ .label l
  /-- `rip` points at instruction `s.pc` -/
  rip : s.state.rip = SelTarget.codeAddr s.placement s.asm s.pc

/-- At any non-label instruction of a placed Windows function, `windowsStep` equals `X64.step`. -/
private theorem placed_rip_eq_step {s : PlacedRipSite} (ready : PlacedRipReady s) :
    windowsStep s.env.1 s.env.2 s.state = step s.env.1 s.state := by
  obtain ⟨bytes, out⟩ := placed_toX64 ready.placed
  have hnoWrap := (ready.placed.codeIn _ out.piece).noWrap
  dsimp only at hnoWrap
  have hasm : assemble s.instrs = .ok s.asm := ready.placed.assembled
  have hlayout := X64.AsmOut.layout_of_holds s.asm s.instrs (X64.assemble_holds s.instrs s.asm hasm)
  have hok := hlayout.instrOk s.pc s.instr ready.instrAt
  unfold AsmOut.instrOk at hok
  have hlt : s.asm.offsets.getD s.pc 0 < bytes.length := by
    cases h : s.instr with
    | label l => exact absurd h (ready.notLabel l)
    | _ =>
      rw [h] at hok
      dsimp only at hok
      split at hok <;> try cases hok
      split at hok <;> try cases hok
      rename_i enc henc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      have hpos := enc_pos' henc
      have hidx := (List.getElem?_eq_some_iff.mp ready.instrAt).1
      have hle := hlayout.le_length (s.pc + 1) (by omega)
      have hlen :=
        (patched_keeps (code := ⟨s.placement, s.instrs, s.asm, bytes⟩) ⟨hlayout, out.patched⟩
            s.asm.bytes.length fun _ hr => .inr (hlayout.reloc_fit _ hr)).1
      change bytes.length = s.asm.bytes.length at hlen
      omega
  have hnw : s.placement.codeBase + bytes.length < 2 ^ 64 := hnoWrap
  have hripNat : s.state.rip.toNat = s.placement.codeBase + s.asm.offsets.getD s.pc 0 := by
    rw [ready.rip, SelTarget.codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact
    windowsStep_eq_step (r := ⟨s.env.2, s.placement.codeBase, bytes.length⟩) out.importFree
      (by
        dsimp only
        rw [hripNat]
        omega)
      (by
        dsimp only
        rw [hripNat]
        omega)

/-- `windowsTarget.labelIndex` agrees pointwise with `X64.target.labelIndex`. -/
public theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    windowsTarget.labelIndex instrs l = X64.target.labelIndex instrs l := by
  simp only [SelTarget.labelIndex]
  congr 1
  funext instr
  cases instr <;> rfl

/-- Mapping `windowsTarget.CodeStep` to `X64.target.CodeStep` turns `windowsTarget.stepCode` into
`X64.target.stepCode`. -/
private theorem stepCode_map (instrs : List Instr) (pc : Nat) (state : MachState) :
    Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
        (windowsTarget.stepCode instrs pc state) =
      X64.target.stepCode instrs pc state := by
  have optJ :
    ∀ {o₁ o₂ : Option Nat},
      o₁ = o₂ →
        Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
            (o₁.map fun pc => ({ pc := pc, state := state } : windowsTarget.CodeStep)) =
          o₂.map fun pc => ({ pc := pc, state := state } : X64.target.CodeStep) := by
    rintro _ _ rfl
    cases ‹Option Nat› <;> rfl
  have optS :
    ∀ {o : Option MachState},
      Option.map (fun s => ({ pc := s.pc, state := s.state } : X64.target.CodeStep))
          (o.map fun next => ({ pc := pc + 1, state := next } : windowsTarget.CodeStep)) =
        o.map fun next => ({ pc := pc + 1, state := next } : X64.target.CodeStep) :=
    fun {o} => by cases o <;> rfl
  unfold SelTarget.stepCode
  cases hget : instrs[pc]? with
  | none =>
    erw [hget]
    rfl
  | some instr =>
    erw [hget]
    cases instr with
    | jmp l => exact optJ (labelIndex_pt instrs l)
    | jcc cond l =>
      simp only [windowsTarget, X64.target, ctlOf]
      cases cond.eval state.flags with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => exact optJ (labelIndex_pt instrs l)
    | _ =>
      first
      | rfl
      | exact optS

/-- A `windowsTarget.stepCode` transition projects to `X64.target.stepCode`. -/
private theorem stepCode_toX64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : windowsTarget.CodeStep} (h : windowsTarget.stepCode instrs pc state = some next) :
    X64.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map, h]
  rfl

/-- An `X64.target.stepCode` transition lifts to `windowsTarget.stepCode`. -/
private theorem stepCode_ofX64 {instrs : List Instr} {pc : Nat} {state : MachState}
    {next : X64.target.CodeStep} (h : X64.target.stepCode instrs pc state = some next) :
    windowsTarget.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← stepCode_map] at h
  cases hm : windowsTarget.stepCode instrs pc state <;> simp_all [Option.map]
  cases ‹windowsTarget.CodeStep›
  cases next
  cases h
  rfl

/-- Each assembled instruction of `windowsTarget` runs as `stepCode` in at most one
`windowsStep`. -/
public theorem windows_codeStep {s : X64.Sel.CodeStepSite windowsTarget}
    (ready : X64.Sel.CodeStepReady s) :
    windowsTarget.RunsToIn s.env s.state
      (windowsTarget.withPc s.next.state (SelTarget.codeAddr s.placement s.asm s.next.pc)) 1 := by
  obtain ⟨_, out⟩ := placed_toX64 ready.placed
  have hcs :=
    X64.Sel.codeStep
      { env := s.env.1
        placement := s.placement
        instrs := s.instrs
        asm := s.asm
        state := s.state
        pc := s.pc
        next := ⟨s.next.pc, s.next.state⟩ }
      { placed := out.x64Placed
        running := ready.running
        rip := ready.rip
        stepped := stepCode_toX64 ready.stepped }
  obtain ⟨steps, hle, hran⟩ := hcs
  cases steps with
  | zero => exact ⟨0, Nat.zero_le _, hran.1, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain rfl : k = 0 := by omega
    have hstep := ready.stepped
    unfold SelTarget.stepCode at hstep
    split at hstep
    · cases hstep
    rename_i instr hget
    by_cases hl : ∃ l, instr = .label l
    · obtain ⟨l, rfl⟩ := hl
      have hStepEq : s.next = { pc := s.pc + 1, state := s.state } := by
        simpa [windowsTarget, X64.target] using (Option.some.inj hstep).symm
      have hasm : assemble s.instrs = .ok s.asm := ready.placed.assembled
      have hlayout :=
        X64.AsmOut.layout_of_holds s.asm s.instrs (X64.assemble_holds s.instrs s.asm hasm)
      have hok := hlayout.instrOk s.pc (.label l) hget
      simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
      have hSucc : SelTarget.codeAddr s.placement s.asm (s.pc + 1) = s.state.rip := by
        simp only [SelTarget.codeAddr, hok.1] at *
        exact ready.rip.symm
      refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
      rw [hStepEq, hSucc]
      exact congrArg some (X64.Sel.laws.withPc_pc s.state)
    · have hnl : ∀ l, instr ≠ .label l := fun l h => hl ⟨l, h⟩
      refine ⟨1, Nat.le_refl _, ?_, fun m _ hm hreach => ?_⟩
      · simp only [SelTarget.stepN] at hran ⊢
        change Option.bind (windowsStep s.env.1 s.env.2 s.state) some = _
        rw [placed_rip_eq_step (s := ⟨s.env, s.placement, s.instrs, s.asm, s.state, s.pc, instr⟩)
            ⟨ready.placed, hget, hnl, ready.rip⟩]
        exact hran.1
      · obtain rfl : m = 0 := by omega
        cases hreach
        rfl

/-- Data witnessing a `ReadFile` or `WriteFile` transition inside `kernel32Call`. This is data. -/
private structure Kernel32TransferData where
  /-- Linux syscall number, `0` for `ReadFile` or `1` for `WriteFile` -/
  num : Nat
  /-- Linux syscall argument words -/
  args : List (BitVec 64)
  /-- state returned by `systemCall` -/
  called : MachState
  /-- address of the 4-byte count output slot -/
  addr : Nat
  /-- word written to the count output slot -/
  val : Option (BitVec 64)
  /-- state after storing the 4-byte count -/
  counted : MachState

/-- Evidence characterizing a `ReadFile` or `WriteFile` step of `kernel32Call`. This is proof-only
evidence. -/
private structure Kernel32Transfer (env : MachEnv) (state next : MachState)
    (d : Kernel32TransferData) : Prop where
  /-- `d.num` is `0` (`read`) or `1` (`write`) -/
  num01 : d.num = 0 ∨ d.num = 1
  /-- `systemCall` transitions `state` to `d.called` -/
  sysEq : systemCall env state d.num d.args = some d.called
  /-- storing the 4-byte count transitions `d.called` to `d.counted` -/
  storeEq : d.called.storeAt 4 d.addr d.val = some d.counted
  /-- final memory matches `d.counted.mem` -/
  memEq : next.mem = d.counted.mem
  /-- final world matches `d.counted.world` -/
  worldEq : next.world = d.counted.world
  /-- final exit status matches `d.counted.exitStatus` -/
  exitEq : next.exitStatus = d.counted.exitStatus

/-- A successful `kernel32Call` ends in a `GetStdHandle`, `ReadFile`/`WriteFile`, or `ExitProcess`
outcome. This is proof-only evidence. -/
private inductive Kernel32Outcome (env : MachEnv) (state next : MachState) : Prop
  |
  getStd (mem : next.mem = state.mem) (world : next.world = state.world)
    (exitStatus : next.exitStatus = state.exitStatus)
  | transfer (d : Kernel32TransferData) (ok : Kernel32Transfer env state next d)
  | exit (args : List (BitVec 64)) (sysEq : systemCall env state 60 args = some next)

/-- Inputs identifying a `kernel32Call` invocation and its popped return frame. This is data. -/
private structure Kernel32CallCtx where
  /-- machine execution environment -/
  env : MachEnv
  /-- standard handles table from the loaded PE image -/
  handles : List Nat
  /-- imported kernel32 function name -/
  sym : String
  /-- machine state on entry to the thunk -/
  state : MachState
  /-- machine state returned by `kernel32Call` -/
  next : MachState
  /-- entry stack pointer word -/
  rsp : BitVec 64
  /-- popped return address -/
  ra : BitVec 64

/-- Executing the `systemCall` and 4-byte count store tail of `ReadFile` or `WriteFile` yields
`Kernel32Outcome.transfer`. -/
private theorem kernel32Call_transfer_tail {k : Kernel32CallCtx}
    (hsym : k.sym = "ReadFile" ∨ k.sym = "WriteFile") {stream length : Nat}
    (h :
      (do
          let called ←
            systemCall k.env k.state (if k.sym = "ReadFile" then 0 else 1)
                [BitVec.ofNat 64 stream, ← k.state.regs .rdx, BitVec.ofNat 64 length]
          let counted ← called.storeAt 4 (← k.state.regs .r9).toNat (called.regs .rax)
          pure
              { ((counted.forgetRegs win64Volatile).setReg .rax 1).setReg .rsp
                  (k.rsp + 8) with
                rip := k.ra
                flags := Flags.undefined
                undef := (counted.markBytes (k.rsp.toNat + 8) 32 true).undef }) =
        some k.next) :
    Kernel32Outcome k.env k.state k.next := by
  simp only [bind, pure] at h
  cases hrdx : k.state.regs .rdx with
  | none => simp [hrdx] at h
  | some rdx =>
    simp only [hrdx, Option.bind_some] at h
    cases hsys :
      systemCall k.env k.state (if k.sym = "ReadFile" then 0 else 1)
        [BitVec.ofNat 64 stream, rdx, BitVec.ofNat 64 length] with
    | none => simp [hsys] at h
    | some called =>
      simp only [hsys, Option.bind_some] at h
      cases hr9 : k.state.regs .r9 with
      | none => simp [hr9] at h
      | some r9 =>
        simp only [hr9, Option.bind_some] at h
        cases hst : called.storeAt 4 r9.toNat (called.regs .rax) with
        | none => simp [hst] at h
        | some counted =>
          simp only [hst, Option.bind_some, Option.some.injEq] at h
          have hnext := h.symm
          exact
            .transfer
              ⟨if k.sym = "ReadFile" then 0 else 1, _, called, r9.toNat, called.regs .rax, counted⟩
              ⟨by rcases hsym with hs | hs <;> rw [hs] <;> simp, hsys, hst, by
                rw [hnext]
                rfl, by
                rw [hnext]
                rfl, by
                rw [hnext]
                rfl⟩

/-- The `"ReadFile"` or `"WriteFile"` branch of `kernel32Call` produces `Kernel32Outcome.transfer`. -/
private theorem kernel32Call_transfer_branch {k : Kernel32CallCtx}
    (hsym : k.sym = "ReadFile" ∨ k.sym = "WriteFile")
    (h :
      (do
          let stream ← k.handles.idxOf? (← k.state.regs .rcx).toNat
          let length : Nat := (← k.state.regs .r8).toNat % 2 ^ 32
          if (← k.state.loadAt 8 (k.rsp.toNat + 40)) ≠ some 0 then
            none
          let called ←
            systemCall k.env k.state (if k.sym = "ReadFile" then 0 else 1)
                [BitVec.ofNat 64 stream, ← k.state.regs .rdx, BitVec.ofNat 64 length]
          let counted ← called.storeAt 4 (← k.state.regs .r9).toNat (called.regs .rax)
          pure
              { ((counted.forgetRegs win64Volatile).setReg .rax 1).setReg .rsp
                  (k.rsp + 8) with
                rip := k.ra
                flags := Flags.undefined
                undef := (counted.markBytes (k.rsp.toNat + 8) 32 true).undef }) =
        some k.next) :
    Kernel32Outcome k.env k.state k.next := by
  simp only [bind, pure] at h
  cases hrcx : k.state.regs .rcx with
  | none => simp [hrcx] at h
  | some rcx =>
    simp only [hrcx, Option.bind_some] at h
    cases hidx : k.handles.idxOf? rcx.toNat with
    | none => simp [hidx] at h
    | some stream =>
      simp only [hidx, Option.bind_some] at h
      cases hr8 : k.state.regs .r8 with
      | none => simp [hr8] at h
      | some r8 =>
        simp only [hr8, Option.bind_some] at h
        cases hld : k.state.loadAt 8 (k.rsp.toNat + 40) with
        | none => simp [hld] at h
        | some ld =>
          simp only [hld, Option.bind_some] at h
          split at h
          · cases h
          exact kernel32Call_transfer_tail hsym h

/-- Every successful `kernel32Call` either leaves memory, world, and exit status unchanged, performs
Linux syscall `0` or `1` and stores the byte count, or performs Linux syscall `60`. -/
private theorem kernel32Call_cases {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (h : kernel32Call env handles sym state = some next) :
    Kernel32Outcome env state next := by
  unfold kernel32Call at h
  cases hrsp : state.regs .rsp with
  | none => simp [hrsp, bind] at h
  | some rsp =>
    simp only [hrsp, bind, Option.bind_some] at h
    by_cases hbad : rsp.toNat % 16 ≠ 8 ∨ state.mem.writable (rsp.toNat + 8) 32 = false
    · simp [hbad] at h
    · have hguard :
        (decide (rsp.toNat % 16 ≠ 8) || !state.mem.writable (rsp.toNat + 8) 32) = false := by
        cases hw : state.mem.writable (rsp.toNat + 8) 32 <;> simp_all
      simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
      cases hpop : state.pop with
      | none => simp [hpop] at h
      | some popRes =>
        rcases popRes with ⟨raOpt, popped⟩
        cases raOpt with
        | none => simp [hpop] at h
        | some ra =>
          simp only [hpop, Option.bind_some] at h
          by_cases h1 : sym = "GetStdHandle"
          · subst h1
            cases hrcx : state.regs .rcx <;> simp [hrcx] at h
            rename_i rcx
            cases hst : stdStream rcx <;> simp [hst] at h
            rename_i stream
            cases hhd : handles[stream]? <;> simp [hhd] at h
            subst h
            exact .getStd rfl rfl rfl
          · by_cases h2 : sym = "ReadFile" ∨ sym = "WriteFile"
            · have hbranch :
                (do
                    let stream ← handles.idxOf? (← state.regs .rcx).toNat
                    let length : Nat := (← state.regs .r8).toNat % 2 ^ 32
                    if (← state.loadAt 8 (rsp.toNat + 40)) ≠ some 0 then
                      none
                    let called ←
                      systemCall env state (if sym = "ReadFile" then 0 else 1)
                          [BitVec.ofNat 64 stream, ← state.regs .rdx, BitVec.ofNat 64 length]
                    let counted ← called.storeAt 4 (← state.regs .r9).toNat (called.regs .rax)
                    pure
                        {
                          ((counted.forgetRegs win64Volatile).setReg .rax 1).setReg .rsp
                            (rsp + 8) with
                          rip := ra
                          flags := Flags.undefined
                          undef := (counted.markBytes (rsp.toNat + 8) 32 true).undef }) =
                  some next := by
                rcases h2 with rfl | rfl <;> exact h
              exact
                kernel32Call_transfer_branch (k := ⟨env, handles, sym, state, next, rsp, ra⟩) h2
                  hbranch
            · by_cases h3 : sym = "ExitProcess"
              · subst h3
                simp only [Option.bind_eq_some_iff] at h
                obtain ⟨_, _, hsys⟩ := h
                exact .exit _ hsys
              · have hne : sym ≠ "ReadFile" ∧ sym ≠ "WriteFile" :=
                  ⟨fun h => h2 (.inl h), fun h => h2 (.inr h)⟩
                simp [hne.1, hne.2] at h

/-- `systemCall` preserves read-only memory and memory regions. -/
private theorem memKept_of_systemCall {env : MachEnv} {s t : MachState} {n : Nat}
    {a : List (BitVec 64)} (h : systemCall env s n a = some t) : SelTarget.MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, he, h⟩ := h
  split at h <;> cases h
  exact MemKept.of_linuxSyscall (inp := ⟨env.syscalls, env.oracle, s.world, s.mem, _⟩) he

/-- `kernel32Call` preserves read-only memory and memory regions. -/
private theorem memKept_of_kernel32Call {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (h : kernel32Call env handles sym state = some next) :
    SelTarget.MemKept state.mem next.mem := by
  cases kernel32Call_cases h with
  | getStd hm _ _ =>
    rw [hm]
    exact SelTarget.MemKept.refl _
  | transfer _ ok =>
    rw [ok.memEq]
    exact (memKept_of_systemCall ok.sysEq).trans (MemKept.of_storeAt ok.storeEq).1
  | exit _ hsys => exact memKept_of_systemCall hsys

/-- Machine laws for `windowsTarget`, lifted directly from `X64.Sel.laws`. -/
public theorem windows_laws : windowsTarget.Laws where
  pc_withPc := X64.Sel.laws.pc_withPc
  regs_withPc := X64.Sel.laws.regs_withPc
  mem_withPc := X64.Sel.laws.mem_withPc
  undef_withPc := X64.Sel.laws.undef_withPc
  world_withPc := X64.Sel.laws.world_withPc
  exitStatus_withPc := X64.Sel.laws.exitStatus_withPc
  withPc_withPc := X64.Sel.laws.withPc_withPc
  withPc_pc := X64.Sel.laws.withPc_pc
  wordBits_kit := X64.Sel.laws.wordBits_kit
  wordBits_eq := X64.Sel.laws.wordBits_eq
  frameConv_wordBytes := X64.Sel.laws.frameConv_wordBytes
  exec_withPc := X64.Sel.laws.exec_withPc
  retAt_withPc := X64.Sel.laws.retAt_withPc
  trapReady_withPc := X64.Sel.laws.trapReady_withPc
  branch_withPc := X64.Sel.laws.branch_withPc
  exec_exitStatus := X64.Sel.laws.exec_exitStatus
  exec_kept := X64.Sel.laws.exec_kept
  step_kept env state next stepped := by
    simp only [windowsTarget, windowsStep] at stepped
    split at stepped
    · cases stepped
    split at stepped
    · exact X64.Sel.laws.step_kept env.1 state next stepped
    · exact memKept_of_kernel32Call stepped
  assembledRuns env placement instrs asm state pc next placed hrun hrip hstep :=
    have ⟨s, hle, r, sp⟩ :=
      windows_codeStep (s := ⟨env, placement, instrs, asm, state, pc, next⟩)
        ⟨placed, hrun, hrip, hstep⟩
    ⟨s, Nat.le_trans hle (by decide), r, sp⟩
  offset_zero := X64.Sel.laws.offset_zero
  call_symbol := X64.Sel.laws.call_symbol
  regNum_inj := X64.Sel.laws.regNum_inj
  regNum_lt := X64.Sel.laws.regNum_lt
  sp_reserved := X64.Sel.laws.sp_reserved
  fp_reserved := X64.Sel.laws.fp_reserved
  fp_ne_sp := X64.Sel.laws.fp_ne_sp
  allocatable_ok := X64.Sel.laws.allocatable_ok
  saved_ok := X64.Sel.laws.saved_ok
  argRegs_ok := X64.Sel.laws.argRegs_ok
  results_ok := X64.Sel.laws.results_ok
  saveOrder_ok := X64.Sel.laws.saveOrder_ok
  saveOrder_nodup := X64.Sel.laws.saveOrder_nodup
  argRegs_nodup := X64.Sel.laws.argRegs_nodup
  results_nodup := X64.Sel.laws.results_nodup
  calleeSaved_ok := X64.Sel.laws.calleeSaved_ok
  temp_scratch := X64.Sel.laws.temp_scratch
  resultScratch_scratch := X64.Sel.laws.resultScratch_scratch
  moveScratch_scratch := X64.Sel.laws.moveScratch_scratch
  temp_ne_moveScratch := X64.Sel.laws.temp_ne_moveScratch
  resultScratch_kept := X64.Sel.laws.resultScratch_kept
  frameConv_calleeSaved := X64.Sel.laws.frameConv_calleeSaved
  frameConv_argRegCount := X64.Sel.laws.frameConv_argRegCount
  argRegs_long := X64.Sel.laws.argRegs_long
  frameConv_saves := X64.Sel.laws.frameConv_saves
  frameConv_syscall := X64.Sel.laws.frameConv_syscall
  ctl_label := X64.Sel.laws.ctl_label
  ctl_jmp := X64.Sel.laws.ctl_jmp
  ctl_call := X64.Sel.laws.ctl_call
  ctl_trap := X64.Sel.laws.ctl_trap
  ctl_ret := X64.Sel.laws.ctl_ret

/-- `X64.target.RegWrites` lifts to `windowsTarget.RegWrites`. -/
private theorem lift_regWrites {regs s next} (h : X64.target.RegWrites regs s next) :
    windowsTarget.RegWrites regs s next :=
  ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩

/-- `X64.target.Writes` lifts to `windowsTarget.Writes`. -/
private theorem lift_writes {regs words s next} (h : X64.target.Writes regs words s next) :
    windowsTarget.Writes regs words s next :=
  ⟨lift_regWrites h.toRegWrites, h.bytes, h.regions, h.defined⟩

/-- `X64.target.Straight` lifts to `windowsTarget.Straight`. -/
private theorem lift_straight :
    ∀ {code : List Instr} {s next : MachState},
      X64.target.Straight code s next → windowsTarget.Straight code s next
  | _, _, _, .nil s => @SelTarget.Straight.nil windowsTarget s
  | _, _, _, .cons instr rest s mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons windowsTarget instr rest s mid final hctl hexec hsp
      (lift_straight hrest)

/-- `X64.target.RunsIn` lifts to `windowsTarget.RunsIn`. -/
public theorem lift_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      X64.target.RunsIn low high code s next → windowsTarget.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil windowsTarget _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons windowsTarget _ _ instr rest s mid final hsp hctl hexec
      (lift_runsIn hrest)

/-- `windowsTarget.RunsIn` lowers to `X64.target.RunsIn`. -/
private theorem lower_runsIn :
    ∀ {low high : Nat} {code : List Instr} {s next : MachState},
      windowsTarget.RunsIn low high code s next → X64.target.RunsIn low high code s next
  | _, _, _, _, _, .nil s hsp => @SelTarget.RunsIn.nil X64.target _ _ s hsp
  | _, _, _, _, _, .cons instr rest s mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons X64.target _ _ instr rest s mid final hsp hctl hexec (lower_runsIn hrest)

/-- `X64.target.CodeStepsIn` lifts to `windowsTarget.CodeStepsIn`. -/
private theorem lift_codeStepsIn :
    ∀ {code : List Instr} {low high steps pc : Nat} {s : MachState} {pc' : Nat} {s' : MachState},
      X64.target.CodeStepsIn code low high steps pc s pc' s' →
        windowsTarget.CodeStepsIn code low high steps pc s pc' s'
  | _, _, _, _, _, _, _, _, .refl pc s => @SelTarget.CodeStepsIn.refl windowsTarget _ _ _ pc s
  | _, _, _, _, _, _, _, _, .step steps pc s next pc' s' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step windowsTarget _ _ _ steps pc s ⟨next.pc, next.state⟩ pc' s' hsp
      (stepCode_ofX64 hstep) (lift_codeStepsIn hrest)

/-- `windowsTarget.LocOk` equals `X64.target.LocOk`. -/
private theorem locOk_eq : windowsTarget.LocOk = X64.target.LocOk := by
  funext f x
  cases x <;> rfl

/-- `windowsTarget.OperandOk` equals `X64.target.OperandOk`. -/
private theorem operandOk_eq : windowsTarget.OperandOk = X64.target.OperandOk := by
  funext f x
  cases x <;> simp [SelTarget.OperandOk, locOk_eq]

/-- `windowsTarget.DstOk` equals `X64.target.DstOk`. -/
private theorem dstOk_eq : windowsTarget.DstOk = X64.target.DstOk := by
  funext s x
  cases x <;> rfl

/-- `windowsTarget.spotValue` agrees pointwise with `X64.target.spotValue`. -/
private theorem spotValue_pt (s : MachState) (x : Spot Reg) :
    windowsTarget.spotValue s x = X64.target.spotValue s x := by cases x <;> rfl

/-- `windowsTarget.spotValue` equals `X64.target.spotValue`. -/
private theorem spotValue_eq : windowsTarget.spotValue = X64.target.spotValue :=
  funext fun s => funext (spotValue_pt s)

/-- `windowsTarget.srcValue` equals `X64.target.srcValue`. -/
private theorem srcValue_eq : windowsTarget.srcValue = X64.target.srcValue := by
  funext s x
  cases x <;> simp [SelTarget.srcValue, spotValue_eq] <;> rfl

/-- `windowsTarget.spotWords` equals `X64.target.spotWords`. -/
private theorem spotWords_eq : windowsTarget.spotWords = X64.target.spotWords := by
  funext b x
  cases x <;> rfl

/-- `windowsTarget.spotRegs` agrees pointwise with `X64.target.spotRegs`. -/
private theorem spotRegs_pt (x : Spot Reg) : windowsTarget.spotRegs x = X64.target.spotRegs x := by
  cases x <;> rfl

/-- `windowsTarget.spotRegs` equals `X64.target.spotRegs`. -/
private theorem spotRegs_eq : windowsTarget.spotRegs = X64.target.spotRegs :=
  funext spotRegs_pt

/-- `windowsTarget.RegOk` equals `X64.target.RegOk`. -/
private theorem regOk_eq : windowsTarget.RegOk = X64.target.RegOk := by
  funext ctx pc dst state next r
  simp only [SelTarget.RegOk, spotRegs_eq]
  rfl

/-- `windowsTarget.WordOk` equals `X64.target.WordOk`. -/
private theorem wordOk_eq : windowsTarget.WordOk = X64.target.WordOk := by
  funext frame base dst w
  simp only [SelTarget.WordOk, spotWords_eq]
  rfl

/-- `X64.target.PatDone` lifts to `windowsTarget.PatDone`. -/
private theorem lift_patDone {ctx pc base dst s next}
    (h : X64.target.PatDone ctx pc base dst s next) :
    windowsTarget.PatDone ctx pc base dst s next :=
  h.imp fun _ =>
    Exists.imp fun _ =>
      And.imp lift_writes <|
        And.imp_right <|
        And.imp (fun hr r' hr' => by simpa [regOk_eq] using hr r' hr')
          (fun hwd w' hw' => by simpa [wordOk_eq] using hwd w' hw')

/-- `X64.target.ExitOk` lifts to `windowsTarget.ExitOk`. -/
private theorem lift_exitOk {entry next sp retAddr need hidden outcome}
    (h : X64.target.ExitOk entry sp retAddr need hidden outcome next) :
    windowsTarget.ExitOk entry sp retAddr need hidden outcome next :=
  ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined, h.readable,
    h.writable⟩

/-- `windowsTarget.InBody` lowers to `X64.target.InBody`. -/
private theorem lift_inBody {b s n} (h : windowsTarget.InBody b s n) : X64.target.InBody b s n :=
  ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩

/-- Placed Windows code at a non-label instruction is placed on `X64.target` and steps identically
under `windowsStep` and `X64.step`. -/
private theorem placed_step_eq {s : PlacedRipSite} (ready : PlacedRipReady s) :
    X64.target.Placed s.env.1 s.placement s.instrs s.asm s.state.mem ∧
      (windowsStep s.env.1 s.env.2 s.state = step s.env.1 s.state) :=
  ⟨(placed_toX64 ready.placed).choose_spec.x64Placed, placed_rip_eq_step ready⟩

/-- A `Straight`, `spotValue`, and `PatDone` postcondition lifts from `X64.target` to
`windowsTarget`. -/
private theorem lift_straight_pat {ctx pc base dst s next code v}
    (h :
      X64.target.Straight code s next ∧
        X64.target.spotValue next dst = some v ∧ X64.target.PatDone ctx pc base dst s next) :
    windowsTarget.Straight code s next ∧
      windowsTarget.spotValue next dst = some v ∧ windowsTarget.PatDone ctx pc base dst s next :=
  And.imp lift_straight (And.imp (spotValue_pt _ _).trans lift_patDone) h

/-- A `Straight` store postcondition lifts from `X64.target` to `windowsTarget`. -/
private theorem lift_straight_store {s next code mem}
    (h :
      X64.target.Straight code s next ∧
        X64.target.mem next = mem ∧
        (∀ a, X64.target.undef next a = false) ∧
        ∃ regs, X64.target.RegWrites regs s next ∧ ∀ r ∈ regs, r ∈ X64.target.kit.conv.scratch) :
    windowsTarget.Straight code s next ∧
      windowsTarget.mem next = mem ∧
      (∀ a, windowsTarget.undef next a = false) ∧
      ∃ regs,
        windowsTarget.RegWrites regs s next ∧ ∀ r ∈ regs, r ∈ windowsTarget.kit.conv.scratch :=
  And.imp lift_straight
    (And.imp_right <| And.imp_right <| Exists.imp fun _ => And.imp_left lift_regWrites) h

/-- A `Straight` branch postcondition lifts from `X64.target` to `windowsTarget`. -/
private theorem lift_straight_branch {s next pre code l cond} {branch : Instr}
    {holds : MachState → Option Bool}
    (h :
      code = pre ++ [branch] ∧
        X64.target.ctl branch = .branch holds l ∧
        X64.target.Straight pre s next ∧
        holds next = some cond ∧
        ∃ regs, X64.target.Writes regs [] s next ∧ ∀ r ∈ regs, r ∈ X64.target.kit.conv.scratch) :
    code = pre ++ [branch] ∧
      windowsTarget.ctl branch = .branch holds l ∧
      windowsTarget.Straight pre s next ∧
      holds next = some cond ∧
      ∃ regs,
        windowsTarget.Writes regs [] s next ∧ ∀ r ∈ regs, r ∈ windowsTarget.kit.conv.scratch :=
  And.imp_right
    (And.imp_right <|
      And.imp lift_straight <| And.imp_right <| Exists.imp fun _ => And.imp_left lift_writes)
    h

/-- `enter_runs` lifts from `X64.Sel.patterns` to `windowsTarget`. -/
private theorem windows_enter_runs : windowsTarget.EnterRuns :=
  fun frame state top retAddr hwb hsp hret hlt hst hal hw hdef hkept hsav =>
  (X64.Sel.patterns.enter_runs frame state top retAddr hwb hsp hret hlt hst hal hw hdef hkept
        hsav).imp
    fun _ => And.imp_left lift_runsIn

/-- `leave_runs` lifts from `X64.Sel.patterns` to `windowsTarget`. -/
private theorem windows_leave_runs : windowsTarget.LeaveRuns :=
  fun frame entry headed state top retAddr hwb hsp hlt hst hal hw hdef hkept hsav hret hruns hsp'
    hmem hreg hdef' =>
  (X64.Sel.patterns.leave_runs frame entry headed state top retAddr hwb hsp hlt hst hal hw hdef
        hkept hsav hret (lower_runsIn hruns) hsp' hmem hreg hdef').imp
    fun _ => And.imp_left lift_runsIn

/-- `moveTo_runs` lifts from `X64.Sel.patterns` to `windowsTarget`. -/
private theorem windows_moveTo_runs : windowsTarget.MoveToRuns := by
  intro base size state dst src v hin hdst hscr hval
  rw [dstOk_eq] at hdst
  rw [srcValue_eq] at hval
  exact
    (X64.Sel.patterns.moveTo_runs base size state dst src v (lift_inBody hin) hdst hscr hval).imp
      fun _ =>
      And.imp lift_straight <|
        And.imp (spotValue_pt _ _).trans <|
        Exists.imp fun _ =>
          And.imp
            (fun hw => by
              rw [spotWords_eq]
              exact lift_writes hw)
            (fun hr => by
              rw [spotRegs_eq]
              exact hr)

/-- `setup_runs` lifts from `X64.Sel.patterns` to `windowsTarget`. -/
private theorem windows_setup_runs : windowsTarget.SetupRunsFor windowsTarget.trapReady := by
  intro ctx base state args code vals hwb hc hin hargs hvals
  rw [srcValue_eq] at hvals
  simp only [operandOk_eq] at hargs
  exact
    (X64.Sel.patterns.setup_runs ctx base state args code vals hwb hc (lift_inBody hin) hargs
          hvals).imp
      fun _ =>
      And.imp lift_straight <| And.imp_right <| Exists.imp fun _ => And.imp_left lift_writes

/-- `windowsTarget.LocOk` lowers to `X64.target.LocOk`. -/
private theorem locOk_toX64 {f x} (h : windowsTarget.LocOk f x) : X64.target.LocOk f x := by
  rw [← locOk_eq]
  exact h

/-- `windowsTarget.OperandOk` lowers to `X64.target.OperandOk`. -/
private theorem operandOk_toX64 {f x} (h : windowsTarget.OperandOk f x) :
    X64.target.OperandOk f x := by
  rw [← operandOk_eq]
  exact h

/-- `windowsTarget.srcValue` equality lowers to `X64.target.srcValue`. -/
private theorem srcValue_toX64 {s x v} (h : windowsTarget.srcValue s x = v) :
    X64.target.srcValue s x = v := by
  rw [← srcValue_eq]
  exact h

/-- `windowsTarget.spotValue` equality lowers to `X64.target.spotValue`. -/
private theorem spotValue_toX64 {s x v} (h : windowsTarget.spotValue s x = v) :
    X64.target.spotValue s x = v := by
  rw [← spotValue_eq]
  exact h

/-- Instruction-selection pattern correctness for `windowsTarget`, lifted from `X64.Sel.patterns`. -/
public theorem windows_patterns : windowsTarget.Patterns where
  moveTo_runs := windows_moveTo_runs
  moveTo_noLabels := X64.Sel.patterns.moveTo_noLabels
  bin_runs ctx pc base state dst op lhs rhs x y hin hdst hlhs hrhs hx hy hkept hneeds hwb :=
    (X64.Sel.patterns.bin_runs ctx pc base state dst op lhs rhs x y (lift_inBody hin)
          (locOk_toX64 hdst) (operandOk_toX64 hlhs) (operandOk_toX64 hrhs) (srcValue_toX64 hx)
          (srcValue_toX64 hy) hkept hneeds hwb).imp
      fun _ =>
      Exists.imp fun _ =>
        And.imp_right <|
          And.imp lift_codeStepsIn <| And.imp_right <| And.imp (spotValue_pt _ _).trans lift_patDone
  bin_labels := X64.Sel.patterns.bin_labels
  frameAddr_runs ctx pc base state dst total code hc hin hdst :=
    (X64.Sel.patterns.frameAddr_runs ctx pc base state dst total code hc (lift_inBody hin)
          (locOk_toX64 hdst)).imp
      fun _ => lift_straight_pat
  load_runs ctx pc base state dst width addr off code a v hc hin hdst hadr ha hv :=
    (X64.Sel.patterns.load_runs ctx pc base state dst width addr off code a v hc (lift_inBody hin)
          (locOk_toX64 hdst) (operandOk_toX64 hadr) (srcValue_toX64 ha) hv).imp
      fun _ => lift_straight_pat
  store_runs ctx base state width addr off src code a v mem hc hin hadr hsrc ha hv hst :=
    (X64.Sel.patterns.store_runs ctx base state width addr off src code a v mem hc (lift_inBody hin)
          (operandOk_toX64 hadr) (operandOk_toX64 hsrc) (srcValue_toX64 ha) (srcValue_toX64 hv)
          hst).imp
      fun _ => lift_straight_store
  loadIdx_runs ctx pc base state dst width b i sc off code x y v hc hin hdst hb hi hx hy hv :=
    (X64.Sel.patterns.loadIdx_runs ctx pc base state dst width b i sc off code x y v hc
          (lift_inBody hin) (locOk_toX64 hdst) (operandOk_toX64 hb) (operandOk_toX64 hi)
          (srcValue_toX64 hx) (srcValue_toX64 hy) hv).imp
      fun _ => lift_straight_pat
  storeIdx_runs ctx base state width b i sc off src code x y v mem hc hin hb hi hsrc hx hy hv hst :=
    (X64.Sel.patterns.storeIdx_runs ctx base state width b i sc off src code x y v mem hc
          (lift_inBody hin) (operandOk_toX64 hb) (operandOk_toX64 hi) (operandOk_toX64 hsrc)
          (srcValue_toX64 hx) (srcValue_toX64 hy) (srcValue_toX64 hv) hst).imp
      fun _ => lift_straight_store
  idx_noLabels := X64.Sel.patterns.idx_noLabels
  jnz_runs ctx base state loc l v hin hloc hv :=
    (X64.Sel.patterns.jnz_runs ctx base state loc l v (lift_inBody hin) (locOk_toX64 hloc)
          (spotValue_toX64 hv)).imp
      fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => lift_straight_branch
  jcmp_runs ctx base state cmp lhs rhs l x y hin hlhs hrhs hx hy :=
    (X64.Sel.patterns.jcmp_runs ctx base state cmp lhs rhs l x y (lift_inBody hin)
          (operandOk_toX64 hlhs) (operandOk_toX64 hrhs) (srcValue_toX64 hx) (srcValue_toX64 hy)).imp
      fun _ => Exists.imp fun _ => Exists.imp fun _ => Exists.imp fun _ => lift_straight_branch
  pieces_noLabels := X64.Sel.patterns.pieces_noLabels
  enter_runs := windows_enter_runs
  leave_runs := windows_leave_runs
  ret_step env pl instrs asm state i retAddr sp hpl hi hpc hex hret hsp :=
    have ⟨x64Pl, hpeq⟩ :=
      placed_step_eq (s := ⟨env, pl, instrs, asm, state, i, .ret⟩)
        ⟨hpl, hi, (fun _ h => by cases h), hpc⟩
    (X64.Sel.patterns.ret_step env.1 pl instrs asm state i retAddr sp x64Pl hi hpc hex hret hsp).imp
      fun _ => And.imp_left fun hs => hpeq.trans hs
  call_step env pl instrs asm state i sym tgt sp hpl hi hpc hex hsym hc hsp hal hr hw hdef :=
    have ⟨x64Pl, hpeq⟩ :=
      placed_step_eq (s := ⟨env, pl, instrs, asm, state, i, .call sym⟩)
        ⟨hpl, hi, (fun _ h => by cases h), hpc⟩
    (X64.Sel.patterns.call_step env.1 pl instrs asm state i sym tgt sp x64Pl hi hpc hex hsym hc hsp
          hal hr hw hdef).imp
      fun _ => And.imp_left fun hs => hpeq.trans hs
  ccall_step env pl instrs asm state i sym tgt sp m args lm hid out hpl hi hpc hex hsym hc hhid hsp
    hal hr hw hdef hkept hargs hview
    hm :=
    have ⟨x64Pl, hpeq⟩ :=
      placed_step_eq (s := ⟨env, pl, instrs, asm, state, i, .call sym⟩)
        ⟨hpl, hi, (fun _ h => by cases h), hpc⟩
    (X64.Sel.patterns.ccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out x64Pl hi
          hpc hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩ hview
          hm).imp
      fun _ => And.imp (fun hs => hpeq.trans hs) lift_exitOk
  hccall_step env pl instrs asm state i sym tgt sp m args lm hid out hha hpl hi hpc hex hsym hc hhid
    hsp hal hr hw hdef hkept hargs hview
    hm :=
    have ⟨x64Pl, hpeq⟩ :=
      placed_step_eq (s := ⟨env, pl, instrs, asm, state, i, .call sym⟩)
        ⟨hpl, hi, (fun _ h => by cases h), hpc⟩
    (X64.Sel.patterns.hccall_step env.1 pl instrs asm state i sym tgt sp m args lm hid out hha x64Pl
          hi hpc hex hsym hc hhid hsp hal hr hw hdef hkept ⟨hargs.regArgs, hargs.stackArgs⟩ hview
          hm).imp
      fun _ => And.imp (fun hs => hpeq.trans hs) lift_exitOk
  setup_runs := windows_setup_runs
  trap_step env pl instrs asm state i vals out hpl hi hpc hex htrap hdef hperf :=
    have ⟨x64Pl, hpeq⟩ :=
      placed_step_eq (s := ⟨env, pl, instrs, asm, state, i, .syscall⟩)
        ⟨hpl, hi, (fun _ h => by cases h), hpc⟩
    (X64.Sel.patterns.trap_step env.1 pl instrs asm state i vals out x64Pl hi hpc hex htrap hdef
          hperf).imp
      fun _ =>
      And.imp (fun hs => hpeq.trans hs) <|
        And.imp_right <|
        And.imp_right <|
        And.imp_right fun hne hf =>
          And.imp_right (And.imp_right <| Exists.imp fun _ => And.imp_left lift_straight) (hne hf)

/-- Instruction selection correctness within a step bound on `windowsTarget`. -/
public theorem windows_select_within : windowsTarget.SelectCorrectWithin :=
  Backend.select_correct_within windowsTarget windows_laws windows_patterns

/-! ## Events and runtime service stub realisation -/

/-- Outcome of a Linux `systemCall` event on `world` and `exitStatus`. This is proof-only
evidence. -/
private structure SyscallEventOut (state called : MachState) (n : Nat) (event : Event) : Prop where
  /-- the event is appended to `state.world` -/
  world : called.world = state.world ++ [event]
  /-- the event names Linux syscall `n` -/
  name : event.call.name = .syscall n
  /-- process exit status matches `linuxSyscallExits n` -/
  exits : called.exitStatus.isSome = linuxSyscallExits n

/-- Inputs identifying a `systemCall` transition checked for event shape. This is data. -/
private structure SyscallEventSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- machine state before the system call -/
  state : MachState
  /-- machine state after the system call -/
  called : MachState
  /-- Linux system call number -/
  num : Nat
  /-- argument words passed to `systemCall` -/
  args : List (BitVec 64)

/-- A Linux `systemCall` appends a single syscall event and exits exactly when
`linuxSyscallExits s.num` holds. -/
private theorem systemCall_events {s : SyscallEventSite} (hs : s.env.syscalls = SyscallSpec.linux)
    (hn64 : s.num < 2 ^ 64) (hsys : systemCall s.env s.state s.num s.args = some s.called) :
    ∃ event, SyscallEventOut s.state s.called s.num event := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at hsys
  obtain ⟨effect, heff, hsys'⟩ := hsys
  have hmem : s.called.world = effect.world ∧ s.called.exitStatus = effect.exitStatus := by
    split at hsys'
    · cases hsys'
    cases hbuf : effect.buffers.output with
    | none =>
      simp only [hbuf] at hsys'
      have hEq := Option.some.inj hsys'
      rw [← hEq]
      exact ⟨rfl, rfl⟩
    | some _ =>
      simp only [hbuf] at hsys'
      have hEq := Option.some.inj hsys'
      rw [← hEq]
      exact ⟨rfl, rfl⟩
  simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at heff
  obtain ⟨num, hnum, h1⟩ := heff
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, _, h3⟩ := h2
  obtain ⟨outcome, hperf, h4⟩ := h3
  obtain ⟨_, _, hEffEq⟩ := h4
  have hnumEq : num = BitVec.ofNat 64 s.num := by simpa using hnum.symm
  rw [hs] at hperf
  obtain ⟨d, hu⟩ :=
    SelTarget.perform_unpacked (c :=
      ⟨SyscallSpec.linux, s.env.oracle, s.state.world, s.state.mem, _⟩) hperf
  have hcons := List.cons.inj hu.callShape.argsEq
  have hdNum : d.number = num := hcons.1.symm
  refine
    ⟨d.call,
      hmem.1.trans
        (by
          rw [← hEffEq]
          exact hu.callShape.worldEq),
      by rw [hu.callShape.nameEq, hdNum, hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64], ?_⟩
  rw [hmem.2, ← hEffEq]
  cases hEx : linuxSyscallExits s.num <;>
    simp [hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hEx]

/-- Every step of `windowsStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
public theorem windowsStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {loaded : Loader.Loaded} {state next : MachState}
    (stepped : windowsStep env loaded state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold windowsStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := X64.step_events stepped
      rw [hrun] at h
      exact h
    · refine ⟨rfl, ?_⟩
      cases kernel32Call_cases stepped with
      | getStd _ hw hex =>
        exact ⟨[], by simp [hw], by simp [Link.StepEvents, Link.Reactor.cutAtExit, hex, hrun]⟩
      | transfer d
        ok =>
        obtain ⟨ev, sev⟩ :=
          systemCall_events (s := ⟨env, state, d.called, d.num, d.args⟩) hs
            (by
              dsimp only
              rcases ok.num01 with h | h <;> rw [h] <;> omega)
            ok.sysEq
        have hmk := MemKept.of_storeAt ok.storeEq
        have hnotEx : linuxSyscallExits d.num = false := by
          rcases ok.num01 with h | h <;> rw [h] <;> rfl
        exact
          ⟨[ev], by rw [ok.worldEq, hmk.2.2, sev.world], by
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, sev.name, ok.exitEq,
              hmk.2.1, sev.exits, hnotEx]⟩
      | exit args
        hsys =>
        obtain ⟨ev, sev⟩ :=
          systemCall_events (s := ⟨env, state, next, 60, args⟩) hs
            (by
              dsimp only
              decide)
            hsys
        exact
          ⟨[ev], sev.world, by
            simp only [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, sev.name,
              sev.exits]
            split <;> simp_all⟩

/-- An ended Windows process takes no step. -/
public theorem windowsStep_ended {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    (halted : state.exitStatus.isSome = true) : windowsStep env loaded state = none := by
  simp [windowsStep, halted]

/-- `windowsServiceNumber` maps `__mp_read`, `__mp_write`, and `__mp_exit` to Linux syscall numbers
`0`, `1`, and `60`. -/
@[expose]
public def windowsService (sym : String) : Option Nat :=
  ((Os.windows.serviceCalls.getD []).find? (·.2 == sym)).map (·.1)

/-- Exhaustive cases for `windowsService sym = some num`. -/
public theorem windowsService_cases {sym : String} {num : Nat} (h : windowsService sym = some num) :
    (num = 0 ∧ sym = "__mp_read") ∨
      (num = 1 ∧ sym = "__mp_write") ∨ (num = 60 ∧ sym = "__mp_exit") := by
  simp only [windowsService, Option.map_eq_some_iff] at h
  obtain ⟨pair, hf, rfl⟩ := h
  have hs : pair.2 = sym := by simpa using List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h0 | h1 | h60
  · rw [h0] at hs ⊢
    exact .inl ⟨rfl, hs.symm⟩
  · rw [h1] at hs ⊢
    exact .inr (.inl ⟨rfl, hs.symm⟩)
  · rw [h60] at hs ⊢
    exact .inr (.inr ⟨rfl, hs.symm⟩)

/-- Membership in `Os.windows`'s service-call symbol list is equivalent to `windowsService`
returning `some`. -/
public theorem windowsService_mem_iff {sym : String} :
    sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd ↔
      ∃ num, windowsService sym = some num := by
  constructor
  · intro h
    simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨num, h⟩
    rcases windowsService_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

/-- The three Windows runtime functions resolve to Linux syscalls on `oracle` when `read` and `write`
use standard streams with `fd < 3` and 32-bit lengths below `2 ^ 32`, while all other symbols defer
to `calls`. -/
@[expose]
public def windowsServiceCalls (oracle : Oracle) (calls : CallEnv 64) (sym : String) (world : World)
    (args : List (BitVec 64)) (mem : Memory) : Option (CallOutcome 64) :=
  match windowsService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      if number = 60 ∨ ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 then
        SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 number :: args)
      else none
    else none
  | none => calls sym world args mem

/-- Data and proofs showing that a Windows runtime function, `__mp_read`, `__mp_write`, or
`__mp_exit`, is placed in `code` at `placement.codeBase` with its kernel32 calls resolved to
`loaded.imports`. This mixes data and proofs. -/
public structure RuntimeStubPlaced (loaded : Loader.Loaded) (code : List CodePiece)
    (placement : Placement) (number : Nat) where
  /-- runtime function symbol name -/
  symbol : String
  /-- instruction list of the runtime function -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- patched machine bytes for `placement` -/
  bytes : List UInt8
  /-- `number` maps to `symbol` in `Os.windows.serviceCalls` -/
  service : (Os.windows.serviceCalls.getD []).lookup number = some symbol
  /-- `symbol` maps to `instrs` in `runtimeFns` -/
  runtimeFn : runtimeFns.lookup symbol = some instrs
  /-- `instrs` assembles to `asm` -/
  assembled : assemble instrs = .ok asm
  /-- patching `asm` for `placement` produces `bytes` -/
  patched : Backend.patchedBytes placement asm = some bytes
  /-- the patched code slice belongs to `code` -/
  piece : { base := placement.codeBase, bytes := bytes } ∈ code
  /-- every imported symbol resolved by `placement` matches an entry of `loaded.imports` -/
  thunks :
    ∀ sym addr,
      placement.symbolAddr sym = some addr →
        loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 addr) =
          some { symbol := sym, entry := addr }

/-- `windowsRun` equals `windowsTarget.stepN`. -/
private theorem windowsRun_eq_stepN (env : MachEnv) (loaded : Loader.Loaded) :
    ∀ (steps : Nat) (state : MachState),
      windowsRun env loaded steps state = windowsTarget.stepN (env, loaded) steps state
  | 0, _ => rfl
  | steps + 1, state => by
    dsimp only [windowsRun, SelTarget.stepN, windowsTarget]
    cases windowsStep env loaded state with
    | none => rfl
    | some nxt => exact windowsRun_eq_stepN env loaded steps nxt

/-- A writable range in `linMem` is writable in `machMem` under `MemView`. -/
private theorem memView_writable_range {linMem machMem : Memory} {mask : Nat → Bool}
    (hview : MemView linMem machMem mask) {addr len : Nat} (hw : linMem.writable addr len = true) :
    machMem.writable addr len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range]
  intro i hi
  have hw1 := hview.writable (addr + i) (SelTarget.writable_sub hw (by omega) (by omega))
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at hw1
  simpa [Nat.add_zero] using hw1 0 (by omega)

/-- A readable range in `linMem` is readable in `machMem` under `MemView`. -/
private theorem memView_readable_range {linMem machMem : Memory} {mask : Nat → Bool}
    (hview : MemView linMem machMem mask) {addr len : Nat} (hr : linMem.readable addr len = true) :
    machMem.readable addr len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
  intro i hi
  have hr1 :=
    (hview.readable (addr + i)
        (by
          simp only [Memory.readable, List.all_eq_true, List.mem_range]
          intro j hj
          rw [Nat.add_assoc]
          exact hr (i + j) (by omega))).1
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr1
  simpa [Nat.add_zero] using hr1 0 (by omega)

/-- A hidden sub-interval `[subLo, subHi)` inside `[lo, lo + n)` tested against a readable buffer
`[addr, addr + len)`. This is data. -/
private structure HiddenSubRange where
  /-- start of the hidden range -/
  lo : Nat
  /-- byte length of the hidden range -/
  n : Nat
  /-- start of the checked buffer -/
  addr : Nat
  /-- byte length of the checked buffer -/
  len : Nat
  /-- lower end of the sub-interval inside `[lo, lo + n)` -/
  subLo : Nat
  /-- upper end of the sub-interval inside `[lo, lo + n)` -/
  subHi : Nat

/-- Bounds proving `r` describes a nonempty buffer and a valid sub-interval of `[r.lo, r.lo + r.n)`.
This is proof-only evidence. -/
private structure HiddenSubRangeValid (r : HiddenSubRange) : Prop where
  /-- the buffer has positive length -/
  lenPos : 0 < r.len
  /-- the sub-interval begins at or above `r.lo` -/
  loLe : r.lo ≤ r.subLo
  /-- the sub-interval ends at or below `r.lo + r.n` -/
  hiLe : r.subHi ≤ r.lo + r.n
  /-- the sub-interval is nonempty -/
  subLt : r.subLo < r.subHi

/-- A nonempty readable buffer in `linMem` is disjoint from every sub-interval of the hidden stack
range. -/
private theorem memView_disjoint_inRange {linMem machMem : Memory} {hidden : Nat → Bool}
    {r : HiddenSubRange} (hview : MemView linMem machMem (fun a => hidden a || inRange r.lo r.n a))
    (hr : linMem.readable r.addr r.len = true) (hbounds : HiddenSubRangeValid r) :
    r.addr + r.len ≤ r.subLo ∨ r.subHi ≤ r.addr :=
  Classical.byContradiction fun hnot => by
    have hlenPos := hbounds.lenPos
    have hloLe := hbounds.loLe
    have hhiLe := hbounds.hiLe
    have hsubLt := hbounds.subLt
    let a := if r.addr ≤ r.subLo then r.subLo else r.addr
    have ha1 : r.addr ≤ a ∧ a < r.addr + r.len := by
      dsimp [a]
      split <;> exact ⟨by omega, by omega⟩
    have ha2 : r.lo ≤ a ∧ a < r.lo + r.n := by
      dsimp [a]
      split <;> omega
    have hlinRead : linMem.readable a 1 = true := by
      simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
      intro j hj
      simpa [show a + j = r.addr + (a - r.addr) by omega] using hr (a - r.addr) (by omega)
    have hnotHid := (hview.readable a hlinRead).2
    simp only [Bool.or_eq_false_iff, Backend.inRange, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hnotHid
    rcases hnotHid.2 with hlt | hge <;> omega

/-- Inputs identifying a placed Windows runtime stub and the calling context for
`callServiceStub_realises`. This mixes data and proofs. -/
public structure ServiceStubSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- loaded PE image -/
  loaded : Loader.Loaded
  /-- code pieces in the linked image -/
  code : List CodePiece
  /-- placement of the runtime stub -/
  rtPlacement : Placement
  /-- Linux syscall number, `0`, `1`, or `60` -/
  number : Nat
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv 64
  /-- stack bytes required by the call -/
  need : Nat
  /-- placement witness for the runtime stub -/
  placed : RuntimeStubPlaced loaded code rtPlacement number

/-- Preconditions for `callServiceStub_realises`. This is proof-only evidence. -/
public structure ServiceStubReady (s : ServiceStubSite) : Prop where
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : s.env.syscalls = SyscallSpec.linux
  /-- the three standard handles are distinct and fit in 64 bits -/
  handles : RuntimeCall.HandlesReady s.loaded
  /-- every imported thunk entry fits in 64 bits -/
  imp64 : ∀ imp ∈ s.loaded.imports, imp.entry < 2 ^ 64
  /-- the oracle returns 32-bit byte counts for `read` and `write` -/
  oracle32 : ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (s.env.oracle w c).result < 2 ^ 32
  /-- no C entry sits at any symbol resolved by `s.rtPlacement` -/
  noC :
    ∀ sym addr,
      s.rtPlacement.symbolAddr sym = some addr →
        s.env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none
  /-- at least 136 bytes of stack room are available -/
  needGe : 136 ≤ s.need

/-- Per-call entry data for a call to a Windows runtime service stub. This is data. -/
private structure ServiceCallData where
  /-- machine state at entry to the stub -/
  entry : MachState
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- return address on the stack -/
  retAddr : BitVec 64
  /-- argument words passed to the stub -/
  args : List (BitVec 64)
  /-- Lin memory view before the call -/
  linMem : Memory
  /-- hidden memory mask -/
  hidden : Nat → Bool
  /-- syscall outcome on `linMem` -/
  outcome : CallOutcome 64

/-- Transfer argument triple unpacked from the `read`/`write` bounds guard. This is data. -/
private structure ServiceTransferTriple where
  /-- stream index word -/
  fd : BitVec 64
  /-- buffer address word -/
  buf : BitVec 64
  /-- transfer length word -/
  len : BitVec 64

/-- Validated transfer arguments for a `read` or `write` service stub call. This is proof-only
evidence. -/
private structure ServiceTransferArgs (args : List (BitVec 64)) (d : ServiceTransferTriple) :
    Prop where
  /-- `args` equals `[d.fd, d.buf, d.len]` -/
  argsEq : args = [d.fd, d.buf, d.len]
  /-- `d.fd` names a standard stream below 3 -/
  fdLt : d.fd.toNat < 3
  /-- `d.len` fits in 32 bits -/
  lenLt : d.len.toNat < 2 ^ 32

/-- The existential transfer-bounds guard unpacks into `ServiceTransferTriple` and
`ServiceTransferArgs`. -/
private theorem serviceTransferArgs_of {args : List (BitVec 64)}
    (h : ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32) :
    ∃ d : ServiceTransferTriple, ServiceTransferArgs args d := by
  match hargs : args with
  | [fd, buf, len] =>
    subst hargs
    refine ⟨⟨fd, buf, len⟩, rfl, ?_, ?_⟩ <;> grind
  | [] | [_a] | [_a, _b] | _a :: _b ::
      _c :: _d :: _rest =>
    subst hargs
    simp at h

/-- Per-call preconditions linking `ServiceStubSite` and `ServiceCallData`. This is proof-only
evidence. -/
private structure ServiceCallReady (s : ServiceStubSite) (c : ServiceCallData) : Prop where
  /-- `s.number` is one of `0`, `1`, or `60` -/
  numSet : s.number = 0 ∨ s.number = 1 ∨ s.number = 60
  /-- `read`/`write` arguments use standard streams and 32-bit lengths -/
  bounds : s.number = 60 ∨ ∃ d : ServiceTransferTriple, ServiceTransferArgs c.args d
  /-- `c.args` matches the Linux syscall arity of `s.number` -/
  arityOk : ∃ arity, linuxSyscallArity s.number = some arity ∧ c.args.length = arity
  /-- the linked code pieces reside in `c.entry.mem` -/
  codeIn : windowsTarget.CodeIn (s.env, s.loaded) c.entry.mem s.code
  /-- `c.entry` satisfies the calling convention entry contract -/
  entryOk : windowsTarget.EntryOk s.rtPlacement.codeBase false c.args c.retAddr s.need c.entry c.sp
  /-- `c.linMem` is a view of `c.entry.mem` outside the call's stack frame -/
  view :
    MemView c.linMem c.entry.mem
      (fun a => c.hidden a || inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a)
  /-- every byte in `c.entry` is defined -/
  undef : ∀ a, c.entry.undef a = false
  /-- `SyscallSpec.linux.perform` succeeds on `c.linMem` with `c.outcome` -/
  call :
    SyscallSpec.linux.perform s.env.oracle c.entry.world c.linMem
        (BitVec.ofNat 64 s.number :: c.args) =
      some c.outcome

/-- `SyscallSpec.linux.perform` implies buffer writability for `read` and readability for `write` on
`c.linMem`. -/
private theorem callServiceStub_bufAccess {s : ServiceStubSite} {c : ServiceCallData}
    {fd buf len : BitVec 64} (hnum01 : s.number = 0 ∨ s.number = 1)
    (hargsEq : c.args = [fd, buf, len])
    (hcall :
      SyscallSpec.linux.perform s.env.oracle c.entry.world c.linMem
          (BitVec.ofNat 64 s.number :: c.args) =
        some c.outcome) :
    (s.number = 0 → c.linMem.writable buf.toNat len.toNat = true) ∧
      (s.number = 1 → c.linMem.readable buf.toNat len.toNat = true) := by
  have hacc :
    (SyscallSpec.linux.buffers s.number [fd.toNat, buf.toNat, len.toNat]).accessible
        [fd.toNat, buf.toNat, len.toNat] c.linMem =
      true := by
    rw [hargsEq] at hcall
    rcases hnum01 with hn0 | hn1
    · rw [hn0] at hcall ⊢
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hcall
      split at hcall
      · assumption
      · cases hcall
    · rw [hn1] at hcall ⊢
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hcall
      split at hcall
      · assumption
      · cases hcall
  constructor <;> intro hn
  · rw [hn] at hacc
    simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
      Buffer.ofSlot, Buffer.addr] using hacc
  · rw [hn] at hacc
    simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
      Buffer.ofSlot, Buffer.addr] using hacc

/-- Buffer address, buffer length, and stack pointer for `callServiceStub_disjoint`. This is data. -/
private structure StubBufRange where
  /-- base address of the transfer buffer -/
  buf : BitVec 64
  /-- byte length of the transfer buffer -/
  len : BitVec 64
  /-- stack pointer at stub entry -/
  rsp : BitVec 64

/-- Preconditions for `callServiceStub_disjoint`. This is proof-only evidence. -/
private structure StubBufDisjointReady (s : ServiceStubSite) (c : ServiceCallData)
    (r : StubBufRange) : Prop where
  /-- stub preconditions hold -/
  sReady : ServiceStubReady s
  /-- per-call entry preconditions hold -/
  cReady : ServiceCallReady s c
  /-- the transfer buffer is readable in `c.linMem` -/
  linR : c.linMem.readable r.buf.toNat r.len.toNat = true
  /-- `rsp` holds `r.rsp` in `c.entry` -/
  rspAt : c.entry.regs .rsp = some r.rsp
  /-- the transfer length is positive -/
  pos : 0 < r.len.toNat

/-- The transfer buffer `[r.buf, r.buf + r.len)` is disjoint from the runtime stub's stack frame
`[r.rsp - 128, r.rsp + 8)`. -/
private theorem callServiceStub_disjoint {s : ServiceStubSite} {c : ServiceCallData}
    {r : StubBufRange} (ready : StubBufDisjointReady s c r) :
    r.buf.toNat + r.len.toNat ≤ r.rsp.toNat - 128 ∨ r.rsp.toNat + 8 ≤ r.buf.toNat := by
  have hneed := ready.sReady.needGe
  have hentry := ready.cReady.entryOk
  have hview := ready.cReady.view
  dsimp only [windowsTarget, X64.target] at hentry hview
  have hrspEq : c.sp = r.rsp := Option.some.inj (hentry.spAt.symm.trans ready.rspAt)
  rw [← hrspEq]
  have hneedLe : s.need ≤ c.sp.toNat := hentry.stackRoom.1
  exact
    memView_disjoint_inRange (r :=
      ⟨c.sp.toNat + 8 - s.need, s.need, r.buf.toNat, r.len.toNat, c.sp.toNat - 128, c.sp.toNat + 8⟩)
      hview ready.linR
      ⟨ready.pos, by
        dsimp only
        omega, by
        dsimp only
        omega, by
        dsimp only
        omega⟩

/-- A call to a Windows runtime service stub satisfies `RuntimeCall.ArgsReady`. -/
private theorem callServiceStub_args {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.ArgsReady
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩ := by
  have hentry := cReady.entryOk
  have hview := cReady.view
  have hundef := cReady.undef
  dsimp only [windowsTarget, X64.target] at hentry hview hundef
  have hargRegs := hentry.args.regArgs
  have hargsPos : 0 < c.args.length := by
    obtain ⟨arity, har, hlen⟩ := cReady.arityOk
    rcases cReady.bounds with h60 | ⟨d, hta⟩
    · rw [h60] at har
      simp [linuxSyscallArity, linuxBufferSlots] at har
      erw [hlen, ← har]
      exact Nat.zero_lt_one
    · rw [hta.argsEq]
      exact Nat.zero_lt_succ 2
  refine
    ⟨by simp [show c.entry.regs .rdi = some c.args[0] from hargRegs 0 (by decide) hargsPos],
      fun hne => ?_⟩
  rcases cReady.bounds with h60 | ⟨d, hta⟩
  · exact absurd h60 hne
  have hbufDef : c.entry.anyUndef d.buf.toNat d.len.toNat = false := by
    simp [MachState.anyUndef, hundef]
  have hnum01 : s.number = 0 ∨ s.number = 1 :=
    cReady.numSet.elim Or.inl fun h => h.elim Or.inr (fun h60 => absurd h60 hne)
  have haccBuf := callServiceStub_bufAccess hnum01 hta.argsEq cReady.call
  have hlen3 : c.args.length = 3 := by simp [hta.argsEq]
  refine
    ⟨⟨d.fd, d.buf, d.len⟩,
      { fdEq := by
          have h : c.entry.regs .rdi = some (c.args[0]'(by omega)) :=
            hargRegs 0 (by decide) (by omega)
          simpa [hta.argsEq] using h
        fdLt := hta.fdLt
        bufEq := by
          have h : c.entry.regs .rsi = some (c.args[1]'(by omega)) :=
            hargRegs 1 (by decide) (by omega)
          simpa [hta.argsEq] using h
        lenEq := by
          have h : c.entry.regs .rdx = some (c.args[2]'(by omega)) :=
            hargRegs 2 (by decide) (by omega)
          simpa [hta.argsEq] using h
        lenLt := hta.lenLt
        readWritable := fun hn0 => memView_writable_range hview (haccBuf.1 hn0)
        writeReadable := fun hn1 =>
          ⟨memView_readable_range hview (haccBuf.2 hn1), by simp [hbufDef]⟩
        disjoint := fun rsp hrsp hpos =>
          callServiceStub_disjoint (r := ⟨d.buf, d.len, rsp⟩)
            ⟨sReady, cReady,
              hnum01.elim (fun h => Memory.readable_of_writable (haccBuf.1 h))
                (fun h => haccBuf.2 h),
              hrsp, hpos⟩ }⟩

/-- Outcome of checking `RuntimeCall.Entered` for a Windows service stub call. This is proof-only
evidence. -/
private structure ServiceEnteredOut (s : ServiceStubSite) (c : ServiceCallData) : Prop where
  /-- `RuntimeCall.Entered` holds for the stub call -/
  entered :
    RuntimeCall.Entered ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩
  /-- the register argument list expected by `RuntimeCall.Realised` equals `c.args` -/
  argsMatch :
    (if s.number = 60 then [(c.entry.regs .rdi).getD 0]
      else [(c.entry.regs .rdi).getD 0, (c.entry.regs .rsi).getD 0, (c.entry.regs .rdx).getD 0]) =
      c.args
  /-- the return address `c.retAddr` sits at `[c.sp]` -/
  retAt : c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr)

/-- `windowsTarget.EntryOk` places the return address at `[c.sp]`. -/
private theorem entryOk_retAt {s : ServiceStubSite} {c : ServiceCallData}
    (hentry :
      windowsTarget.EntryOk s.rtPlacement.codeBase false c.args c.retAddr s.need c.entry c.sp) :
    c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr) := by
  have hspEq : c.entry.regs .rsp = some c.sp := hentry.spAt
  have haddr0 : c.entry.addr (Sel.slotMem 0) = some c.sp.toNat := by
    simp [MachState.addr, hspEq, Sel.slotMem]
  have hr := hentry.retAt
  change
    (c.entry.addr (Sel.slotMem 0)).bind (fun a => (c.entry.loadAt 8 a).bind id) =
      some c.retAddr at hr
  rw [haddr0, Option.bind_some] at hr
  cases hld : c.entry.loadAt 8 c.sp.toNat with
  | none => simp [hld] at hr
  | some v =>
    simp [hld] at hr
    subst hr
    rfl

/-- A placed Windows runtime stub satisfies `RuntimeCall.CodeReady`. -/
private theorem callServiceStub_codeReady {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.CodeReady
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩
      ⟨s.placed.symbol, s.placed.instrs, s.placed.asm, s.placed.bytes⟩ := by
  have hcp := cReady.codeIn _ s.placed.piece
  have hfetch := (Bool.and_eq_true _ _ |>.mp hcp.fetchable)
  refine
    ⟨s.placed.service, s.placed.runtimeFn, s.placed.assembled, s.placed.patched, hcp.bytesAt,
      hfetch.1, cReady.entryOk.pc, hcp.noWrap, hcp.readOnly, fun off hoff => ?_⟩
  have hall := List.all_eq_true.mp hfetch.2
  exact
    List.find?_eq_none.mpr fun imp himp heq => by
      dsimp only at hoff
      have h1 := hall imp himp
      have h2 := sReady.imp64 imp himp
      have hnw : s.rtPlacement.codeBase + s.placed.bytes.length < 2 ^ 64 := hcp.noWrap
      have hb := congrArg BitVec.toNat (beq_iff_eq.mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
        Nat.mod_eq_of_lt (by omega : s.rtPlacement.codeBase + off < 2 ^ 64)] at hb
      simp [Backend.inRange, Nat.mod_eq_of_lt h2] at h1
      omega

/-- The stub argument registers match `c.args`. -/
private theorem callServiceStub_argsMatch {s : ServiceStubSite} {c : ServiceCallData}
    (cReady : ServiceCallReady s c) :
    (if s.number = 60 then [(c.entry.regs .rdi).getD 0]
      else [(c.entry.regs .rdi).getD 0, (c.entry.regs .rsi).getD 0, (c.entry.regs .rdx).getD 0]) =
      c.args := by
  obtain ⟨arity, har, hlen⟩ := cReady.arityOk
  have hargRegs := cReady.entryOk.args.regArgs
  dsimp only [windowsTarget, X64.target] at hargRegs
  rcases cReady.bounds with h60 | ⟨d, hta⟩
  · rw [h60] at har ⊢
    simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at har
    cases hargs : c.args with
    | nil =>
      rw [hargs] at hlen
      simp at hlen
      omega
    | cons a0 tl =>
      cases tl with
      | nil =>
        have hlt0 : 0 < c.args.length := by
          rw [hargs]
          simp
        have hregRdi : c.entry.regs .rdi = some a0 := by
          have h : c.entry.regs .rdi = some (c.args[0]'hlt0) := hargRegs 0 (by decide) hlt0
          simpa [hargs] using h
        simp [hregRdi]
      | cons _ _ =>
        rw [hargs] at hlen
        simp at hlen
        omega
  · have hargsEq := hta.argsEq
    have hne : s.number ≠ 60 := by
      intro h60
      rw [h60] at har
      rw [hargsEq] at hlen
      simp [linuxSyscallArity, linuxBufferSlots] at har
      simp at hlen
      omega
    have hlt0 : 0 < c.args.length := by
      rw [hargsEq]
      simp
    have hlt1 : 1 < c.args.length := by
      rw [hargsEq]
      simp
    have hlt2 : 2 < c.args.length := by
      rw [hargsEq]
      simp
    have h0' : c.entry.regs .rdi = some d.fd := by
      have h : c.entry.regs .rdi = some (c.args[0]'hlt0) := hargRegs 0 (by decide) hlt0
      simpa [hargsEq] using h
    have h1' : c.entry.regs .rsi = some d.buf := by
      have h : c.entry.regs .rsi = some (c.args[1]'hlt1) := hargRegs 1 (by decide) hlt1
      simpa [hargsEq] using h
    have h2' : c.entry.regs .rdx = some d.len := by
      have h : c.entry.regs .rdx = some (c.args[2]'hlt2) := hargRegs 2 (by decide) hlt2
      simpa [hargsEq] using h
    simp [hne, h0', h1', h2', hargsEq]

/-- A call to a Windows runtime service stub establishes `RuntimeCall.Entered`, argument-register
agreement, and the return slot. -/
private theorem callServiceStub_entered {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) : ServiceEnteredOut s c := by
  have hneed := sReady.needGe
  have hentry := cReady.entryOk
  have hsp8 : c.sp.toNat % 16 = 8 := by
    have hal := hentry.aligned
    change (c.sp.toNat + 8) % 16 = 0 at hal
    omega
  have hroom := hentry.stackRoom
  change s.need ≤ c.sp.toNat ∧ c.entry.mem.writable (c.sp.toNat + 8 - s.need) s.need = true at hroom
  have hspMin : 128 ≤ c.sp.toNat := by omega
  have hretAt := entryOk_retAt hentry
  have hargsEntered := callServiceStub_args sReady cReady
  exact
    ⟨{  code := ⟨_, callServiceStub_codeReady sReady cReady⟩
        thunks := s.placed.thunks
        machine := ⟨hentry.running, rfl, sReady.syscalls⟩
        stack :=
          ⟨c.sp, c.retAddr,
            ⟨hentry.spAt, hsp8, hspMin, hentry.noWrap,
              SelTarget.writable_sub hroom.2 (by omega) (by omega), hretAt⟩⟩
        args := hargsEntered
        saved := hentry.keptDefined
        handles := sReady.handles }, callServiceStub_argsMatch cReady, hretAt⟩

/-- Looking up a service symbol in `Os.windows.serviceCalls` yields one of the three runtime
syscalls. -/
private theorem windowsService_of_lookup {n : Nat} {sym : String}
    (h : (Os.windows.serviceCalls.getD []).lookup n = some sym) :
    (n = 0 ∧ sym = "__mp_read") ∨ (n = 1 ∧ sym = "__mp_write") ∨ (n = 60 ∧ sym = "__mp_exit") := by
  obtain ⟨_, _, hsplit⟩ := List.lookup_eq_some_iff.mp h
  have hmem : (n, sym) ∈ Os.windows.serviceCalls.getD [] := by
    rw [hsplit.1]
    exact List.mem_append_right _ List.mem_cons_self
  simpa [Os.windows] using hmem

/-- Preconditions linking a realised non-exit runtime stub call back to `windowsTarget.ExitOk`.
This is proof-only evidence. -/
private structure ServiceRetReady (s : ServiceStubSite) (c : ServiceCallData)
    (out' : CallOutcome 64) (res : RuntimeCall.RealisedOut) : Prop where
  /-- stub preconditions -/
  sReady : ServiceStubReady s
  /-- entry preconditions -/
  cReady : ServiceCallReady s c
  /-- `s.number` is `0` (`read`) or `1` (`write`) -/
  num01 : s.number = 0 ∨ s.number = 1
  /-- return address at `[c.sp]` -/
  retAt : c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr)
  /-- view relationship between `c.outcome` and `out'` -/
  performView :
    SelTarget.PerformView SyscallSpec.linux s.env.oracle c.entry.world c.linMem c.entry.mem
      (fun a => c.hidden a || inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a)
      (BitVec.ofNat 64 s.number :: c.args) c.outcome out'
  /-- `res.outcome` equals `out'` -/
  outEq : res.outcome = out'
  /-- realised postcondition for the stub call -/
  realised :
    RuntimeCall.Realised ⟨s.number, s.env, s.loaded, s.rtPlacement, c.entry⟩ res.steps res.final
      res.outcome res.event

/-- Memory outside the call's stack frame agrees with `c.outcome.mem` on non-hidden addresses and
with `c.entry.mem` on hidden addresses. -/
private theorem callServiceStub_retMem {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    ∀ a,
      inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a = false →
        res.final.mem.bytes a =
          if c.hidden a = true then c.entry.mem.bytes a else c.outcome.mem.bytes a := by
  have hneedGe := ready.sReady.needGe
  have hneedLe : s.need ≤ c.sp.toNat := ready.cReady.entryOk.stackRoom.1
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [show c.entry.regs .rsp = some c.sp from ready.cReady.entryOk.spAt]
    rfl
  have hmemOut := ready.realised.memOutside
  rw [hrsp0, ready.outEq] at hmemOut
  intro a ha
  have hrb8 : windowsTarget.retBytes = 8 := rfl
  rw [hrb8] at ha
  simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
  have hle8 : c.sp.toNat + 8 - s.need + s.need = c.sp.toNat + 8 :=
    Nat.sub_add_cancel (Nat.le_trans hneedLe (Nat.le_add_right _ 8))
  have ha1 : a < c.sp.toNat + 8 - s.need ∨ c.sp.toNat + 8 ≤ a :=
    ha.elim (fun h1 => Or.inl (Nat.lt_of_not_ge h1))
      (fun h2 =>
        Or.inr
          (by
            rw [← hle8]
            exact Nat.le_of_not_lt h2))
  have hm1 := hmemOut a (ha1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  cases hhid : c.hidden a
  · rw [ite_eq_right Bool.false_ne_true]
    refine hm1.trans (ready.performView.view.agree a ?_)
    simp only [hhid, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      hrb8]
    exact
      ha1.elim (fun h1 => Or.inl (Nat.not_le_of_gt h1))
        (fun h2 =>
          Or.inr
            (Nat.not_lt_of_ge
              (by
                rw [hle8]
                exact h2)))
  · rw [ite_eq_left rfl]
    exact hm1.trans (ready.performView.hiddenEq a (by simp [hhid]))

/-- A non-exit service stub call yields a single result word within the 32-bit oracle bound. -/
private theorem callServiceStub_retResult {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    c.outcome.results = [BitVec.ofNat 64 res.event.answer.result] ∧
      res.event.answer.result < 2 ^ 32 := by
  have hperf' := ready.performView.perform
  unfold SyscallSpec.perform at hperf'
  simp only at hperf'
  split at hperf'
  · simp only [Option.some.injEq] at hperf'
    have hwOut := ready.realised.outcomeWorld
    rw [ready.outEq] at hwOut
    have hwEq :
      c.entry.world ++ [res.event] =
        c.entry.world ++ [{ call := _, answer := s.env.oracle c.entry.world _ }] :=
      hwOut.symm.trans (by simpa [World.callExtern] using (congrArg CallOutcome.world hperf').symm)
    have hevEq := (List.cons.inj (List.append_cancel_left hwEq)).1
    refine ⟨?_, ?_⟩
    · rw [← ready.performView.results, ← hperf']
      simp [World.callExtern, hevEq]
    · have hname : res.event.call.name = .syscall 0 ∨ res.event.call.name = .syscall 1 := by
        rw [ready.realised.eventName]
        rcases ready.num01 with h | h <;> rw [h] <;> simp
      have hans : res.event.answer = s.env.oracle c.entry.world res.event.call := by rw [hevEq]
      rw [hans]
      exact ready.sReady.oracle32 c.entry.world res.event.call hname
  · cases hperf'

/-- Non-exit postcondition unpacked from `RuntimeCall.Realised.finish`. This is proof-only
evidence. -/
private structure NonExitFinish (entry final : MachState) (ev : Event) : Prop where
  /-- the machine remains running -/
  running : final.exitStatus = none
  /-- `rip` holds the return word popped from `entry` -/
  ripEq : entry.loadAt 8 (entry.regs .rsp |>.getD 0).toNat = some (some final.rip)
  /-- `rsp` advances by 8 bytes -/
  rspEq : final.regs .rsp = (entry.regs .rsp).map (· + 8)
  /-- `rax` holds the 32-bit syscall result -/
  raxEq : ev.answer.result < 2 ^ 32 → final.regs .rax = some (BitVec.ofNat 64 ev.answer.result)
  /-- callee-saved registers and `rbp` retain their entry values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, final.regs r = entry.regs r

/-- `RuntimeCall.Realised.finish` for a non-exit service number unpacks into `NonExitFinish`. -/
private theorem nonExitFinish_of {c : RuntimeCall} {out : RuntimeCall.RealisedOut}
    (h60 : c.number ≠ 60) (h : c.Realised out.steps out.final out.outcome out.event) :
    NonExitFinish c.state out.final out.event := by
  have hfin := h.finish
  simp only [h60, ↓reduceIte] at hfin
  constructor <;> simp_all

/-- Translating a realised non-exit Windows service stub call yields `windowsTarget.ExitOk`. -/
private theorem callServiceStub_retView {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    windowsTarget.ExitOk c.entry c.sp c.retAddr s.need c.hidden c.outcome res.final := by
  have h60 : s.number ≠ 60 := by rcases ready.num01 with h | h <;> rw [h] <;> decide
  have hfin := nonExitFinish_of h60 ready.realised
  have hspAt : c.entry.regs .rsp = some c.sp := ready.cReady.entryOk.spAt
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [hspAt]
    rfl
  have hripEq : res.final.rip = c.retAddr := by
    have hrip := hfin.ripEq
    rw [hrsp0, ready.retAt] at hrip
    exact (Option.some.inj (Option.some.inj hrip)).symm
  have hwFin := ready.realised.finalWorld
  rw [ready.outEq] at hwFin
  obtain ⟨hres0, hevLt⟩ := callServiceStub_retResult ready
  exact
    { pc := hripEq
      running := hfin.running
      spKept := by
        change res.final.regs .rsp = some (c.sp + 8)
        rw [hfin.rspEq, hspAt]
        rfl
      kept := fun r hr => hfin.kept r hr
      results := fun i hi _ => by
        have hi1 : i < 1 := by
          rw [hres0] at hi
          exact hi
        obtain rfl : i = 0 := by omega
        change res.final.regs .rax = some (c.outcome.results[0]'hi)
        simp only [hfin.raxEq hevLt, hres0]
        rfl
      world := hwFin.trans ready.performView.world
      mem := callServiceStub_retMem ready
      regions := ready.realised.regions
      defined := fun a => ready.realised.undefAll h60 ready.cReady.undef a
      readable := fun a ha => by
        have hr1 := ready.performView.view.readable a ha
        refine
          ⟨by
            change
              ((List.range 1).all fun i => res.final.mem.regions.any fun r => r.contains (a + i)) =
                true
            rw [ready.realised.regions, ← ready.performView.regions]
            exact hr1.1, ?_⟩
        cases hh : c.hidden a <;> simp_all
      writable := fun a ha => by
        change res.final.mem.writable a 1 = true
        simp only [Memory.writable, ready.realised.regions, ← ready.performView.regions]
        exact ready.performView.view.writable a ha }

/-- Widens the runtime stub's 128-byte `SpWithin` bound to the caller's `s.need`-byte stack
window. -/
private theorem callServiceStub_spWithin {s : ServiceStubSite} {c : ServiceCallData}
    {res : RuntimeCall.RealisedOut} (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c)
    (hr :
      RuntimeCall.Realised ⟨s.number, s.env, s.loaded, s.rtPlacement, c.entry⟩ res.steps res.final
        res.outcome res.event) :
    windowsTarget.SpWithin (s.env, s.loaded) c.entry res.steps
      (c.sp.toNat + windowsTarget.retBytes - s.need) (c.sp.toNat + windowsTarget.retBytes) := by
  intro k mid hk hstepMid
  obtain ⟨spMid, hspMid, hspBounds⟩ :=
    hr.spWithin k mid hk ((windowsRun_eq_stepN s.env s.loaded k c.entry).trans hstepMid)
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [show c.entry.regs .rsp = some c.sp from cReady.entryOk.spAt]
    rfl
  rw [hrsp0] at hspBounds
  have hneedLe : s.need ≤ c.sp.toNat := cReady.entryOk.stackRoom.1
  have hneedGe := sReady.needGe
  exact
    ⟨spMid, hspMid,
      Nat.le_trans (show c.sp.toNat + 8 - s.need ≤ c.sp.toNat - 128 by omega) hspBounds.1,
      hspBounds.2⟩

/-- Calling a placed Windows runtime function realises the corresponding Linux syscall within 30
steps on `windowsStep`, provided `oracle` returns 32-bit counts for `read`/`write`, `need ≥ 136`,
and `loaded.stdHandles` are 64-bit. -/
public theorem callServiceStub_realises {s : ServiceStubSite} (ready : ServiceStubReady s) :
    windowsTarget.RealisesWithin (s.env, s.loaded) s.code s.rtPlacement.codeBase s.need false
      (some 30)
      (fun _ _ world args mem outcome =>
        windowsServiceCalls s.env.oracle s.calls s.placed.symbol world args mem =
          some outcome) := by
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentry hview hundef hcall
  dsimp only [windowsTarget, X64.target] at entry hcodeIn hentry hview hundef hcall
  have hsvcCases := windowsService_of_lookup s.placed.service
  have hnumSet : s.number = 0 ∨ s.number = 1 ∨ s.number = 60 := by
    rcases hsvcCases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  have hsvcNum : windowsService s.placed.symbol = some s.number := by
    rcases hsvcCases with ⟨hn, hs'⟩ | ⟨hn, hs'⟩ | ⟨hn, hs'⟩ <;> rw [hs', hn] <;> rfl
  simp only [windowsServiceCalls, hsvcNum] at hcall
  split at hcall
  case isFalse => cases hcall
  split at hcall
  case isFalse => cases hcall
  rename_i harity hbounds
  let c : ServiceCallData := ⟨entry, sp, retAddr, args, linMem, hidden, outcome⟩
  have cReady : ServiceCallReady s c :=
    ⟨hnumSet, hbounds.imp_right serviceTransferArgs_of, harity, hcodeIn, hentry, hview, hundef,
      hcall⟩
  obtain ⟨out', pv⟩ :=
    SelTarget.perform_view (c :=
      ⟨SyscallSpec.linux, s.env.oracle, entry.world, linMem, BitVec.ofNat 64 s.number :: args⟩)
      (target := ⟨entry.mem, fun a => hidden a || inRange (sp.toNat + 8 - s.need) s.need a⟩) hview
      hcall
  have ent := callServiceStub_entered ready cReady
  obtain ⟨res, hrunR, hr⟩ :=
    X64.runtimeCall_realises_c ⟨s.number, s.env, s.loaded, s.rtPlacement, entry⟩ ent.entered
      ready.noC
  have houtEq : res.outcome = out' :=
    Option.some.inj
      (hr.syscall.symm.trans
        (by
          rw [ent.argsMatch]
          exact pv.perform))
  refine
    ⟨res.steps, res.final, (windowsRun_eq_stepN s.env s.loaded res.steps entry).symm.trans hrunR,
      ?_, callServiceStub_spWithin ready cReady hr, fun _ hb => by
      cases hb
      exact hr.stepsBound⟩
  by_cases h60 : s.number = 60
  · have hfin := hr.finish
    simp only [h60, ↓reduceIte] at hfin
    right
    refine ⟨hfin, ?_, 60, ?_, rfl⟩
    · change res.final.world <+: outcome.world
      rw [hr.finalWorld, houtEq, ← pv.world]
      exact List.prefix_refl _
    · change (res.final.world.getLast?.map (·.call.name)) = some (.syscall 60)
      rw [hr.finalWorld, hr.outcomeWorld]
      simp [hr.eventName, h60]
  · left
    exact
      callServiceStub_retView
        ⟨ready, cReady, hnumSet.elim Or.inl fun h => h.elim Or.inr fun h' => absurd h' h60,
          ent.retAt, pv, houtEq, hr⟩

end Millipede.X64
