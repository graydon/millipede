module

public import Millipede.Target.RV.SelPatterns
public import Millipede.Target.RV.RoundTripReloc
public import Millipede.Backend.FixedCCall

/-!
# Shared laws and machine steps of RISC-V selection

This module proves `SelTarget.Laws` (`laws`) and instantiates `Backend.FixedSteps` (`fixedSteps`)
from `FixedAsmRuns` once for any RISC-V `LawsSpec`, together with `plain_step` and `j_step` for
the RISC-V reactor stub.
-/

namespace Millipede.RV

open Millipede.Backend

/-- Assembler and encoding laws for a RISC-V `TargetSpec`. This is a mix of data fields specifying
the assembler parameters and proof fields recording encoder/decoder and relocation round trips. -/
public structure LawsSpec (spec : TargetSpec) where
  /-- target assembler name used in diagnostic messages -/
  name : String
  /-- whether shift amounts use six bits instead of five -/
  shamt6 : Bool
  /-- fixed opcode pattern for each load width -/
  loadPat : spec.W → BitVec 32
  /-- fixed opcode pattern for each store width -/
  storePat : spec.W → BitVec 32
  /-- `spec.assemble` agrees with `assembleWith` for these parameters -/
  asm_eq : spec.assemble = assembleWith name shamt6 loadPat storePat
  /-- decoding encoded bytes followed by trailing bytes recovers the instruction -/
  decode_encodeBytes :
    ∀ {instr : MachInstr spec.W} {bytes : List UInt8},
      encodeBytesWith shamt6 loadPat storePat instr = some bytes →
        ∀ rest, spec.decodeBytes (bytes ++ rest) = some instr
  /-- the linker's `jal` relocation field equals the encoding of `jal ra` to the relative offset -/
  jal_field :
    ∀ {callee site : Nat} {field : List UInt8},
      Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
          .ok field →
        encodeBytesWith shamt6 loadPat storePat (.jalRel .ra ((callee : Int) - site)) = some field

/-- The fixed-width assembler of a `LawsSpec`. -/
@[expose]
public def LawsSpec.fixedAsm {spec : TargetSpec} (ls : LawsSpec spec) (long : Bool) :
    FixedAsm (Instr spec.W) (MachInstr spec.W) :=
  fixedAsmWith ls.name ls.shamt6 ls.loadPat ls.storePat long

/-- Whether a function's branches are long, chosen by the assembler when the function reaches
4 KiB. -/
@[expose]
public def asmLong {spec : TargetSpec} (ls : LawsSpec spec) (instrs : List (Instr spec.W)) : Bool :=
  4096 ≤ ((ls.fixedAsm false).offsets instrs 0).getLastD 0

/-- An instruction other than `ret` runs alike from any address and sets the next address to the
one given. -/
private theorem execBasic_next {spec : TargetSpec} (state : MachState spec.xlen)
    (pc next next' : BitVec spec.xlen) (instr : Instr spec.W) (hret : instr ≠ .ret) :
    execBasic spec.xlen spec.wBytes { state with pc } next instr =
      (execBasic spec.xlen spec.wBytes state next' instr).map ({ · with pc := next }) := by
  cases instr <;>
    first
    | exact absurd rfl hret
    | rfl
    |
      simp only [execBasic, Option.bind_eq_bind, Option.pure_def, Option.map_bind,
        Option.bind_assoc, Option.map_some, Option.bind_some, Function.comp_def,
        MachState.setReg_withPc', MachState.store, MachState.addr, MachState.load, MachState.get]

/-- The RISC-V assembler satisfies `FixedAsm.Sound` for both short and long branches. -/
public theorem fixedAsm_sound {spec : TargetSpec} (ls : LawsSpec spec) (long : Bool) :
    (ls.fixedAsm long).Sound
    where
  encode_length machInstr word h := by
    simp only [LawsSpec.fixedAsm, fixedAsmWith, encodeBytesWith, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr with
    | j label =>
      dsimp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, bind, Except.bind] at h
      split at h <;> cases h <;> rfl
    | branch cond lhs rhs label =>
      cases long <;>
        ( dsimp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, bind, Except.bind] at h
          split at h <;> cases h <;> rfl)
    | _ =>
      cases h
      rfl
  size_mod instr := by
    cases instr <;> simp only [LawsSpec.fixedAsm, fixedAsmWith, instrLength] <;>
      first
      | (cases long <;> rfl)
      | rfl
  reloc instr offset reloc h := by
    cases instr <;> cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Placement context of an assembled RISC-V function in a machine environment. -/
public abbrev PlacedFn (spec : TargetSpec) :=
  FixedIsa.Code spec.target

/-- Byte address of instruction `pc` of `fn` as an `xlen`-bit word. -/
@[expose]
public def PlacedFn.addr {spec : TargetSpec} (fn : PlacedFn spec) (pc : Nat) : BitVec spec.xlen :=
  SelTarget.codeAddr fn.placement fn.asm pc (wordBits := spec.xlen)

/-- `fn` is placed in `mem` according to `spec.target.Placed`. -/
@[expose]
public def PlacedFn.IsPlaced {spec : TargetSpec} (fn : PlacedFn spec) (mem : Memory) : Prop :=
  spec.target.Placed fn.env fn.placement fn.instrs fn.asm mem

/-- The shared fixed-width ISA view of a RISC-V `LawsSpec`. -/
public abbrev fixedIsa {spec : TargetSpec} (ls : LawsSpec spec) :
    FixedIsa spec.target (MachInstr spec.W)
    where
  asmOf instrs := ls.fixedAsm (asmLong ls instrs)
  machEnv := id
  exec := exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes
  encode := encodeBytesWith ls.shamt6 ls.loadPat ls.storePat
  asm_encode _ := rfl
  asm_sound instrs := fixedAsm_sound ls (asmLong ls instrs)
  asm_eq instrs := by
    simp only [TargetSpec.target, ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong]
    rfl
  wordBits_eq := spec.xlen_eq
  placed_bytes {env placement instrs asm mem} placed := by
    obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
    have hcode := placed.codeIn _ hpiece
    have hpow : 2 ^ spec.xlen ≤ 2 ^ 64 := by rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> decide
    have hnoWrap : placement.codeBase + bytes.length < 2 ^ spec.xlen := by
      simpa [TargetSpec.target_wordBits] using hcode.noWrap
    exact
      ⟨bytes, hpatch,
        ⟨hcode.bytesAt, hcode.fetchable, Nat.lt_of_lt_of_le hnoWrap hpow, placed.aligned⟩, by
        simpa [TargetSpec.target_wordBits] using hnoWrap⟩
  step_of_fetch env state word machInstr hrun hfetch henc := by
    have hrun' : state.exitStatus = none := hrun
    have hfetch' : env.fetchBytes state.mem state.pc = some word := hfetch
    have hdec : spec.decodeBytes word = some machInstr := by
      simpa [List.append_nil] using ls.decode_encodeBytes henc []
    simp [TargetSpec.target, step, hrun', fetch, hfetch', hdec, instrLength]
  label_of_ctl _ instr label hctl := by
    cases instr <;> simp [TargetSpec.target] at hctl
    simpa [LawsSpec.fixedAsm, fixedAsmWith] using hctl

/-- An assembled function placed for the target is placed for `FixedAsm`. -/
public theorem placedFixed {spec : TargetSpec} (ls : LawsSpec spec) {fn : PlacedFn spec}
    {mem : Memory} (placed : fn.IsPlaced mem) :
    (ls.fixedAsm (asmLong ls fn.instrs)).Placed fn.env mem fn.placement fn.instrs fn.asm :=
  (fixedIsa ls).placedFixed (code := fn) placed

/-- A site inside a placed function. -/
public abbrev AtSite (spec : TargetSpec) :=
  FixedIsa.SubSite spec.target

/-- An inverted condition holds exactly when the condition does not. -/
private theorem Cond.eval_invert (xlen : Nat) (cond : Cond) (lhs rhs : BitVec xlen) :
    Cond.eval xlen cond.invert lhs rhs = !Cond.eval xlen cond lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- Preconditions for stepping a plain selector instruction at `site`. This is proof-only
evidence. -/
public structure PlainStepReady {spec : TargetSpec} (site : AtSite spec)
    (after : MachState spec.xlen) : Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : PlacedFn.IsPlaced site.code site.state.mem
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = PlacedFn.addr site.code site.pc
  /-- `site.code.instrs[site.pc]` is `site.instr` -/
  get : site.code.instrs[site.pc]? = some site.instr
  /-- `site.instr` is a plain instruction -/
  plain : spec.target.ctl site.instr = .plain
  /-- `spec.target.exec` produces `after` -/
  execEq : spec.target.exec site.state site.instr = some after

/-- Helper constructing `FixedIsa.At` at `sub = 0` from `PlacedFn.IsPlaced` and `PlacedFn.addr`. -/
private theorem mkIsaAt {spec : TargetSpec} {fn : PlacedFn spec} {state : MachState spec.xlen}
    {pc : Nat} {instr : Instr spec.W} (placed : fn.IsPlaced state.mem) :
    state.exitStatus = none →
      state.pc = fn.addr pc →
      fn.instrs[pc]? = some instr → FixedIsa.At (t := spec.target) ⟨fn, state, pc, 0, instr⟩ :=
  fun running pcAt get =>
  ⟨placed, running, by simpa [FixedIsa.Code.addrAt, PlacedFn.addr, SelTarget.codeAddr] using pcAt,
    get⟩

/-- A plain instruction takes one machine step to `after` at `site.code.addr (site.pc + 1)`. -/
public theorem plain_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {after : MachState spec.xlen} (ready : PlainStepReady site after) :
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.code.env
        site.state =
      some { after with pc := PlacedFn.addr site.code (site.pc + 1) } := by
  have hafter := ready.execEq
  have hplain := ready.plain
  have hget := ready.get
  rw [TargetSpec.target_exec] at hafter
  cases hinstr : site.instr
  case label | j | branch | call | ret |
    ecall =>
    rw [hinstr] at hplain
    exact absurd hplain (by simp [TargetSpec.target])
  all_goals
    rw [hinstr] at hget hafter
    have hstep :=
      (fixedIsa ls).step_single (mkIsaAt ready.placed ready.running ready.pcAt hget) rfl rfl rfl
    change
      step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.code.env
          site.state =
        _ at hstep
    rw [hstep]
    simp only [exec, execPlain, FixedIsa.Code.addr]
    rw [execBasic_next (spec := spec) site.state site.state.pc _ site.state.pc _ (by nofun), hafter]
    rfl

/-- Preconditions for stepping a `j` instruction at `site` to label `label` at index `targetPc`.
This is proof-only evidence. -/
public structure JStepReady {spec : TargetSpec} (site : AtSite spec) (label targetPc : Nat) :
    Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : PlacedFn.IsPlaced site.code site.state.mem
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = PlacedFn.addr site.code site.pc
  /-- `site.code.instrs[site.pc]` is `.j label` -/
  get : site.code.instrs[site.pc]? = some (.j label)
  /-- `labelIndex` resolves `label` to `targetPc` -/
  labelIdx : spec.target.labelIndex site.code.instrs label = some targetPc

/-- A jump instruction takes one machine step to `site.code.addr targetPc`. -/
public theorem j_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {label targetPc : Nat} (ready : JStepReady site label targetPc) :
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.code.env
        site.state =
      some { site.state with pc := PlacedFn.addr site.code targetPc } := by
  have hoffset := (fixedIsa ls).label_offset ready.placed.assembled ready.labelIdx
  have hmach :
    (ls.fixedAsm (asmLong ls site.code.instrs)).machInstrsAt site.code.asm.labels (.j label)
        (site.code.asm.offsets.getD site.pc 0) =
      .ok
        [.jalRel .zero
            ((site.code.asm.offsets.getD targetPc 0 : Int) -
              site.code.asm.offsets.getD site.pc 0)] := by
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hoffset]
    rfl
  have hstep :=
    (fixedIsa ls).step_single (mkIsaAt ready.placed ready.running ready.pcAt ready.get) rfl hmach
      rfl
  exact
    hstep.trans
      (by
        simp [exec, ready.pcAt, PlacedFn.addr, SelTarget.codeAddr, ofNat_add_ofInt_sub_w,
          MachState.setReg])

/-- Data inputs for a taken long conditional branch step in `RV.SelLaws`. This is data. -/
private structure BranchLongSite (spec : TargetSpec) where
  /-- placed function containing the branch -/
  fn : PlacedFn spec
  /-- machine state before the branch -/
  state : MachState spec.xlen
  /-- instruction index of the branch -/
  pc : Nat
  /-- branch comparison condition -/
  cond : Cond
  /-- left operand register -/
  lhs : Reg
  /-- right operand register -/
  rhs : Reg
  /-- branch target label -/
  label : Nat
  /-- assembled byte offset of `label` -/
  found : Nat
  /-- instruction index of the branch target -/
  targetPc : Nat
  /-- value held in `lhs` -/
  lhsVal : BitVec spec.xlen
  /-- value held in `rhs` -/
  rhsVal : BitVec spec.xlen

/-- Preconditions for stepping a taken long conditional branch at `b`. This is proof-only
evidence. -/
private structure BranchLongReady {spec : TargetSpec} (ls : LawsSpec spec)
    (b : BranchLongSite spec) : Prop where
  /-- the function is placed in `b.state.mem` -/
  placed : b.fn.IsPlaced b.state.mem
  /-- the machine is still running -/
  running : b.state.exitStatus = none
  /-- `b.state.pc` points to instruction `b.pc` -/
  pcAt : b.state.pc = b.fn.addr b.pc
  /-- instruction `b.pc` is `.branch b.cond b.lhs b.rhs b.label` -/
  get : b.fn.instrs[b.pc]? = some (.branch b.cond b.lhs b.rhs b.label)
  /-- the function uses long branches -/
  isLong : asmLong ls b.fn.instrs = true
  /-- `b.lhs` holds `b.lhsVal` -/
  lhsHeld : b.state.get b.lhs = some b.lhsVal
  /-- `b.rhs` holds `b.rhsVal` -/
  rhsHeld : b.state.get b.rhs = some b.rhsVal
  /-- `b.cond` evaluates to `true` on `b.lhsVal` and `b.rhsVal` -/
  condTrue : Cond.eval spec.xlen b.cond b.lhsVal b.rhsVal = true
  /-- `b.label` resolves to offset `b.found` -/
  labelFound : findLabelOffset b.fn.asm.labels b.label = .ok b.found
  /-- `b.found` matches `b.targetPc`'s offset -/
  offsetEq : b.found = b.fn.asm.offsets.getD b.targetPc 0

/-- A taken long branch executes in two steps, inverting the condition to fall through into
`jal zero` to the target label `b.targetPc`. -/
private theorem branch_taken_long_runs {spec : TargetSpec} {ls : LawsSpec spec}
    {b : BranchLongSite spec} (ready : BranchLongReady ls b) :
    spec.target.RunsTo b.fn.env b.state (spec.target.withPc b.state (b.fn.addr b.targetPc)) := by
  let instr : Instr spec.W := .branch b.cond b.lhs b.rhs b.label
  let machs : List (MachInstr spec.W) :=
    [.branchRel b.cond.invert b.lhs b.rhs (2 * instrLength),
      .jalRel .zero ((b.found : Int) - (b.fn.asm.offsets.getD b.pc 0 + instrLength))]
  have hmach :
    (ls.fixedAsm (asmLong ls b.fn.instrs)).machInstrsAt b.fn.asm.labels instr
        (b.fn.asm.offsets.getD b.pc 0) =
      .ok machs := by
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, ready.isLong, ready.labelFound, machs,
      instr]
    rfl
  let mid := { b.state with pc := b.state.pc + BitVec.ofNat spec.xlen instrLength }
  have hstep0 :=
    (fixedIsa ls).step_sub (site := ⟨b.fn, b.state, b.pc, 0, instr⟩) (machs := machs)
      (mkIsaAt ready.placed ready.running ready.pcAt ready.get) hmach rfl (by simp [machs])
  have hmidPc :
    mid.pc =
      BitVec.ofNat spec.xlen
        (b.fn.placement.codeBase + (b.fn.asm.offsets.getD b.pc 0 + 4 * 1)) := by
    dsimp only [mid]
    rw [ready.pcAt]
    simp [PlacedFn.addr, SelTarget.codeAddr, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc,
      Nat.mul_one]
  have hstep1 :=
    (fixedIsa ls).step_sub (site := ⟨b.fn, mid, b.pc, 1, instr⟩) (machs := machs)
      ⟨ready.placed, ready.running, hmidPc, ready.get⟩ hmach rfl (by simp [machs])
  refine SelTarget.runs_two (middle := mid) ?_ rfl ?_
  · rw [hstep0]
    simp [machs, exec, ready.lhsHeld, ready.rhsHeld, ready.condTrue, Cond.eval_invert, mid]
    rfl
  · rw [hstep1]
    simp only [machs, List.getElem_cons_succ, List.getElem_cons_zero, exec, mid, PlacedFn.addr,
      SelTarget.codeAddr, instrLength, ready.offsetEq, MachState.setReg]
    rw [show
        b.state.pc + BitVec.ofNat spec.xlen 4 =
          BitVec.ofNat spec.xlen (b.fn.placement.codeBase + (b.fn.asm.offsets.getD b.pc 0 + 4))
        by simpa [mid, Nat.mul_one, instrLength] using hmidPc]
    simpa [Int.natCast_add] using
      ofNat_add_ofInt_sub_w spec.xlen b.fn.placement.codeBase (b.fn.asm.offsets.getD b.pc 0 + 4)
        (b.fn.asm.offsets.getD b.targetPc 0)

/-- Placed function, machine state, instruction index, and `stepCode` outcome for `assembledRuns`.
This is data. -/
private structure StepCodeSite (spec : TargetSpec) where
  /-- placed function being executed -/
  fn : PlacedFn spec
  /-- machine state before the step -/
  state : MachState spec.xlen
  /-- instruction index being stepped -/
  pc : Nat
  /-- `stepCode` successor state and index -/
  next : spec.target.CodeStep

/-- Preconditions for stepping a placed RISC-V function according to `stepCode`. This is
proof-only evidence. -/
private structure StepCodeReady {spec : TargetSpec} (s : StepCodeSite spec) : Prop where
  /-- the function is placed in `s.state.mem` -/
  placed : s.fn.IsPlaced s.state.mem
  /-- the machine is still running -/
  running : s.state.exitStatus = none
  /-- `s.state.pc` points to instruction `s.pc` -/
  pcAt : s.state.pc = s.fn.addr s.pc
  /-- `stepCode` takes `s.pc` and `s.state` to `s.next` -/
  stepped : spec.target.stepCode s.fn.instrs s.pc s.state = some s.next

/-- Operands of a RISC-V conditional branch instruction. This is data. -/
private structure BranchSpec where
  /-- branch comparison condition -/
  cond : Cond
  /-- left operand register -/
  lhs : Reg
  /-- right operand register -/
  rhs : Reg
  /-- branch target label -/
  label : Nat

/-- Conditional branches execute in one step when short, and in two steps when long and taken by
inverting the condition and falling through into `jal zero`. -/
private theorem branch_runs {spec : TargetSpec} (ls : LawsSpec spec) {s : StepCodeSite spec}
    {br : BranchSpec} (ready : StepCodeReady s)
    (hget : s.fn.instrs[s.pc]? = some (.branch br.cond br.lhs br.rhs br.label)) :
    spec.target.RunsTo s.fn.env s.state
      (spec.target.withPc s.next.state (s.fn.addr s.next.pc)) := by
  have fixed := placedFixed ls ready.placed
  have hstep := ready.stepped
  unfold SelTarget.stepCode at hstep
  rw [hget] at hstep
  dsimp only [TargetSpec.target] at hstep
  cases hf : findLabelOffset s.fn.asm.labels br.label with
  | error =>
    obtain ⟨_, h, -⟩ :=
      fixed.fetch_plain (ctx := ⟨s.fn.env, s.state.mem, s.fn.placement, s.fn.instrs, s.fn.asm⟩)
        (fixedAsm_sound ls _) ⟨s.pc, _, hget, rfl⟩
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hf, bind, Except.bind] at h
  | ok found =>
    obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    cases hl : s.state.get br.lhs <;> cases hr : s.state.get br.rhs <;>
      simp only [hl, hr, bind, Option.bind_none, Option.bind_some, pure, Option.some.injEq,
        reduceCtorEq] at hholds
    rename_i lv rv
    subst hholds
    have hmach :
      (ls.fixedAsm (asmLong ls s.fn.instrs)).machInstrsAt s.fn.asm.labels
          (.branch br.cond br.lhs br.rhs br.label) (s.fn.asm.offsets.getD s.pc 0) =
        .ok
          (if asmLong ls s.fn.instrs then
            [.branchRel br.cond.invert br.lhs br.rhs (2 * instrLength),
              .jalRel .zero ((found : Int) - (s.fn.asm.offsets.getD s.pc 0 + instrLength))]
          else
            [.branchRel br.cond br.lhs br.rhs ((found : Int) - s.fn.asm.offsets.getD s.pc 0)]) := by
      cases asmLong ls s.fn.instrs <;> simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hf]
      all_goals rfl
    have hstep0 :=
      (fixedIsa ls).step_sub (mkIsaAt ready.placed ready.running ready.pcAt hget) hmach rfl
        (by cases asmLong ls s.fn.instrs <;> simp)
    cases hcond : Cond.eval spec.xlen br.cond lv rv <;> simp only [hcond] at hstep
    · have hnext := Option.some.inj hstep
      rw [← hnext]
      refine SelTarget.runs_one ?_
      have hsucc :=
        FixedAsm.codeAddr_succ_w (wordBits := spec.xlen) ⟨_, _, fixed.assembled⟩ ⟨_, _, hget⟩
          s.fn.placement
      cases hlong : asmLong ls s.fn.instrs <;>
        ( rw [hstep0]
          simp [hlong, exec, hl, hr, hcond, Cond.eval_invert, PlacedFn.addr, hsucc,
            LawsSpec.fixedAsm, fixedAsmWith, instrLength, TargetSpec.target, ready.pcAt])
    · obtain ⟨k, hk, hnext⟩ := Option.map_eq_some_iff.mp hstep
      rw [← hnext]
      have hoffset := (fixedIsa ls).label_offset ready.placed.assembled hk
      rw [hf] at hoffset
      injection hoffset with hoffset
      cases hlong : asmLong ls s.fn.instrs
      · refine SelTarget.runs_one ?_
        rw [hstep0]
        simp [hlong, exec, hl, hr, hcond, ready.pcAt, PlacedFn.addr, SelTarget.codeAddr,
          ofNat_add_ofInt_sub_w, hoffset]
      · exact
          branch_taken_long_runs (b :=
            ⟨s.fn, s.state, s.pc, br.cond, br.lhs, br.rhs, br.label, found, k, lv, rv⟩)
            ⟨ready.placed, ready.running, ready.pcAt, hget, hlong, hl, hr, hcond, hf, hoffset⟩

/-- RISC-V's assembled bytes run as its instructions in at most two steps per `stepCode` step. -/
private theorem assembledRuns_aux {spec : TargetSpec} (ls : LawsSpec spec) {s : StepCodeSite spec}
    (ready : StepCodeReady s) :
    spec.target.RunsTo s.fn.env s.state
      (spec.target.withPc s.next.state (s.fn.addr s.next.pc)) := by
  have hstep := ready.stepped
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  cases instr with
  | label l =>
    have hnext := Option.some.inj hstep
    rw [← hnext]
    have hpc := (fixedIsa ls).step_label_addr ⟨ready.placed, ready.pcAt, hget, rfl⟩
    exact
      ⟨0, by omega, by
        change some s.state = some { s.state with pc := FixedIsa.Code.addr s.fn (s.pc + 1) }
        rw [hpc], fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | j l =>
    obtain ⟨k, hk, hnext⟩ := Option.map_eq_some_iff.mp hstep
    rw [← hnext]
    exact
      SelTarget.runs_one
        (j_step ls (site := ⟨s.fn, s.state, s.pc, 0, .j l⟩)
          ⟨ready.placed, ready.running, ready.pcAt, hget, hk⟩)
  | branch cond lhs rhs label => exact branch_runs ls (br := ⟨cond, lhs, rhs, label⟩) ready hget
  | call
  | ret
  | ecall => simp [TargetSpec.target] at hstep
  | _ =>
    obtain ⟨after, hafter, hnext⟩ := Option.map_eq_some_iff.mp hstep
    rw [← hnext]
    exact
      SelTarget.runs_one
        (plain_step ls (site := ⟨s.fn, s.state, s.pc, 0, _⟩)
          ⟨ready.placed, ready.running, ready.pcAt, hget, rfl, hafter⟩)

/-- Invariants preserved by a plain RISC-V instruction. This is proof-only evidence. -/
public structure BasicKept {spec : TargetSpec} (state after : MachState spec.xlen) : Prop where
  /-- world events are unchanged -/
  world : after.world = state.world
  /-- exit status is unchanged -/
  exitStatus : after.exitStatus = state.exitStatus
  /-- memory regions and read-only bytes are unchanged -/
  mem : SelTarget.MemKept state.mem after.mem

/-- A plain instruction keeps the world, the exit status, the regions, and every read-only byte.
-/
public theorem execBasic_kept {spec : TargetSpec} {state after : MachState spec.xlen}
    {next : BitVec spec.xlen} {instr : Instr spec.W}
    (h : execBasic spec.xlen spec.wBytes state next instr = some after) :
    BasicKept state after := by
  cases instr with
  | label
  | j
  | branch
  | call
  | ecall => cases h
  | store =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hs, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hs⟩
  | reg =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨by simp, by simp, ⟨by simp, fun _ _ => by simp⟩⟩
  | imm
  | slli
  | load
  | ret =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨by simp, by simp, ⟨by simp, fun _ _ => by simp⟩⟩
  | lui =>
    cases Option.some.inj h
    exact ⟨by simp, by simp, ⟨by simp, fun _ _ => by simp⟩⟩

/-- Enumeration of RISC-V's 32 architectural registers. -/
private def regEnum : RegEnum Reg where
  count := 32
  num := Reg.num
  ofNum := Reg.ofNum
  ofNum_num r := by cases r <;> rfl
  num_lt r := by cases r <;> decide

/-- Parameters of a single C-call step in `callC`. This is data. -/
public structure CallCParams (spec : TargetSpec) where
  /-- machine environment holding the oracle -/
  env : MachEnv
  /-- C entry descriptor being invoked -/
  entry : CEntry
  /-- return address installed after the C call -/
  nextPc : BitVec spec.xlen

/-- A call of C runs the entry's meaning on the machine memory and returns to `params.nextPc`. -/
public theorem callC_outcome {spec : TargetSpec} {params : CallCParams spec}
    {state final : MachState spec.xlen}
    (h :
      callC spec.xlen spec.wBytes spec.wordWidth spec.wordBytes params.env state params.entry
          params.nextPc =
        some final) :
    ∃ args outcome,
      cCallMeaning params.env.oracle params.entry state.world args state.mem = some outcome ∧
        final =
          state.returned
            (if params.entry.hiddenResult then { outcome with results := [] } else outcome)
            params.nextPc := by
  simp only [callC, Option.bind_eq_bind, Option.pure_def] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  obtain ⟨regArgs, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨stackArgs, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨outcome, hcall, hfin⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨regArgs ++ stackArgs, outcome, hcall, (Option.some.inj hfin).symm⟩

/-- One step of the RISC-V machine keeps memory regions and every read-only byte. -/
private theorem step_kept_law {spec : TargetSpec} (env : MachEnv) (state next : MachState spec.xlen)
    (h : spec.target.step env state = some next) : SelTarget.MemKept state.mem next.mem := by
  simp only [TargetSpec.target, step, Option.bind_eq_bind] at h
  split at h
  · cases h
  obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h
  cases machInstr with
  | plain instr =>
    cases instr <;> simp only [exec, execPlain] at hexec
    case ecall =>
      obtain ⟨_, hp, ⟨⟩⟩ := Option.bind_eq_some_iff.mp hexec
      exact
        SelTarget.MemKept.of_perform (call :=
          ⟨syscallAbi, env.syscalls, env.oracle,
            { regs := state.get, mem := state.mem, world := state.world }⟩)
          hp
    all_goals exact (execBasic_kept hexec).mem
  | jalRel _ _ =>
    simp only [exec] at hexec
    split at hexec
    · obtain ⟨_, outcome, hPair⟩ := callC_outcome (params := ⟨env, _, _⟩) hexec
      have hc := hPair.1
      rw [hPair.2]
      split <;>
        exact SelTarget.MemKept.of_cCallMeaning (c := ⟨env.oracle, _, state.world, _, state.mem⟩) hc
    · cases hexec
      exact ⟨by simp, fun _ _ => by simp⟩
  | branchRel =>
    simp only [exec, Option.bind_eq_bind, Option.pure_def] at hexec
    obtain ⟨_, -, hexec⟩ := Option.bind_eq_some_iff.mp hexec
    obtain ⟨_, -, hEq⟩ := Option.bind_eq_some_iff.mp hexec
    cases Option.some.inj hEq
    exact .refl _

/-- RISC-V's machine and registers obey `SelTarget.Laws`. -/
public theorem laws {spec : TargetSpec} (ls : LawsSpec spec) : spec.target.Laws := by
  constructor
  case exec_withPc =>
    exact fun state addr instr h =>
      execBasic_next state addr addr state.pc instr
        (by
          rintro rfl
          simp [TargetSpec.target] at h)
  case branch_withPc =>
    intro instr holds l state addr h
    cases instr <;> simp [TargetSpec.target] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).exitStatus
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).mem
  case step_kept => exact step_kept_law
  case assembledRuns =>
    exact fun env placement instrs asm state pc next placed running pcAt stepped =>
      assembledRuns_aux ls (s := ⟨⟨env, placement, instrs, asm⟩, state, pc, next⟩)
        ⟨placed, running, pcAt, stepped⟩
  case resultScratch_kept => exact .inl rfl
  case offset_zero => exact fun _ _ h => (fixedIsa ls).offset_zero h
  case call_symbol =>
    exact (fixedIsa ls).call_symbol fun _ sym offset => ⟨⟨offset, sym, .jal, 0⟩, rfl, rfl⟩
  case regNum_inj => exact fun _ _ h => regEnum.inj h
  case regNum_lt => exact regEnum.num_lt
  case saved_ok =>
    exact fun r =>
      of_decide_eq_true <|
        regEnum.all (pred := fun r =>
          decide
            (r ∉ regConv.reserved →
              r ∉ regConv.scratch →
              (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
                ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved)))
          (by decide) r
  case wordBits_eq => exact spec.xlen_eq
  case frameConv_wordBytes => exact (TargetSpec.target_wordBytes (spec := spec)).symm
  all_goals
    first
    | (intros <;> rfl)
    | ( simp only [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, saveOrder,
          frameConvWith, targetWith, regConv]
        exact of_decide_eq_true rfl)

/-! ## Shared return, call, C-call, and syscall step instances -/

/-- An even address keeps its value when bit 0 is cleared. -/
private theorem and_not_one {xlen : Nat} (_hx : 0 < xlen) (addr : BitVec xlen)
    (even : addr.toNat % 2 = 0) : addr &&& ~~~1#xlen = addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit, even]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, BitVec.getLsbD_one]
    simp

/-- Registers outside `callerSavedRegs` keep their values across `MachState.returned`. -/
private theorem returned_get {xlen : Nat} (state : MachState xlen) (outcome : CallOutcome xlen)
    (next : BitVec xlen) {r : Reg} (kept : r ∉ callerSavedRegs) :
    (state.returned outcome next).get r = state.get r := by
  have hne0 : r ≠ .a0 := by
    rintro rfl
    exact kept (by decide)
  have hne1 : r ≠ .a1 := by
    rintro rfl
    exact kept (by decide)
  unfold MachState.returned
  split <;> simp [MachState.get, MachState.setReg, MachState.forgetRegs, kept, hne0, hne1]

/-- A call of C leaves the exit status as it was. -/
public theorem returned_exitStatus {xlen : Nat} (state : MachState xlen)
    (outcome : CallOutcome xlen) (next : BitVec xlen) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned
  split <;> simp [MachState.setReg, MachState.forgetRegs]

/-- `MachState.returned` places the first two result words in `a0` and `a1`. -/
private theorem returned_results {xlen : Nat} {state : MachState xlen} {outcome : CallOutcome xlen}
    {next : BitVec xlen} (i : Nat) (h : i < min outcome.results.length 2) :
    (state.returned outcome next).get
        ([Reg.a0, .a1][i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))) =
      some (outcome.results[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))) := by
  have hlen : i < outcome.results.length := Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
  unfold MachState.returned
  split <;> simp [MachState.get, MachState.setReg] at hlen ⊢ <;>
    (rcases i with _ | _ | _ <;> simp_all <;> omega)

/-- Shared C-call model for a RISC-V `TargetSpec`. -/
private abbrev fixedCCall (spec : TargetSpec) : FixedCCall spec.target where
  noRet := rfl
  cEntryAt env addr := env.cEntryAt addr (wordBits := spec.xlen)
  cCall_eq _ _ := rfl
  cHiddenAt_eq env addr := by
    dsimp only [TargetSpec.target, targetWith]
    cases env.cEntryAt addr (wordBits := spec.xlen) <;> rfl
  returned := MachState.returned
  returned_pc _ _ _ := rfl
  returned_exitStatus := returned_exitStatus
  returned_sp state outcome nextPc :=
    returned_get state outcome nextPc (by decide : Reg.sp ∉ callerSavedRegs)
  returned_kept state outcome nextPc r hr :=
    returned_get state outcome nextPc
      ((by decide : ∀ r ∈ Reg.s0 :: regConv.calleeSaved, r ∉ callerSavedRegs) r hr)
  returned_world _ _ _ := rfl
  returned_mem _ _ _ := rfl
  returned_undef _ _ _ _ := rfl
  returned_results state outcome nextPc i h h' := by
    have hi : i < 2 := by
      simpa [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] using h'
    simpa [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, regConv] using
      returned_results (state := state) (outcome := outcome) (next := nextPc) i (by omega)

/-- Non-C relative jump-and-link execution helper for `fixedSteps`. -/
private theorem fixedSteps_exec_nonC {spec : TargetSpec} (ls : LawsSpec spec)
    (site : CallExecSite spec.target) (ready : NonCExecReady (fixedCCall spec) site) :
    ∃ next,
      (fixedIsa ls).exec site.env site.state site.nextPc (.jalRel .ra site.delta) = some next ∧
        CallStepOut spec.target site.state site.callee site.sp site.nextPc next := by
  have hnoC' : site.env.cEntryAt site.callee (wordBits := spec.xlen) = none := ready.noC
  have htarget' :
    site.state.pc + BitVec.ofInt spec.xlen site.delta = BitVec.ofNat spec.xlen site.callee :=
    ready.target
  have hmod4 := ready.nextAligned
  refine
    ⟨{ site.state.setReg .ra site.nextPc with pc := BitVec.ofNat spec.xlen site.callee }, ?_,
      { pc := rfl
        spAt := by simpa [TargetSpec.target, MachState.get, MachState.setReg] using ready.spAt
        retAt := ⟨by simp [MachState.get, MachState.setReg], and_not_one spec.xlen_pos _ (by omega)⟩
        keptRegs := fun b r hr => by
          have hne : r ≠ .ra := by
            rintro rfl
            change _ ∈ regConv.argRegs b ∨ _ ∈ Reg.s0 :: regConv.calleeSaved at hr
            cases b <;> simp [regConv, RegConv.argRegs] at hr
          simp [TargetSpec.target, MachState.get, MachState.setReg, hne]
        memBytes := fun _ _ => rfl
        memRegions := rfl
        defined := fun _ => rfl
        world := rfl
        running := ready.running }⟩
  change
    exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes site.env site.state site.nextPc
        (.jalRel .ra site.delta) =
      _
  simp only [exec, htarget', MachEnv.cEntryAt_ofNat, hnoC', ite_true]
  rfl

/-- C-call relative jump-and-link execution helper for `fixedSteps`. -/
private theorem fixedSteps_exec_c {spec : TargetSpec} (ls : LawsSpec spec)
    (site : CallExecSite spec.target) (c : CExecArgs spec.target)
    (ready : CExecReady (fixedCCall spec) site c) :
    (fixedIsa ls).exec site.env site.state site.nextPc (.jalRel .ra site.delta) =
      some
        ((fixedCCall spec).returned site.state
          (if c.isHidden then { c.machOut with results := [] } else c.machOut) site.nextPc) := by
  obtain ⟨regs, stack⟩ :=
    callC_args_at ready.argsAt (argRegs := cArgRegs) (readStack := fun j =>
      site.state.load spec.wBytes spec.wordWidth .sp (spec.wordBytes * (j : Nat) : Int))
      (by cases c.isHidden <;> rfl)
      (fun j => by
        have offset :
          (spec.wordBytes * (j : Int) % 2 ^ spec.xlen).toNat =
            spec.wordBytes * j % 2 ^ spec.xlen := by
          rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> omega
        simp [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr,
          show site.state.get .sp = some site.sp from ready.spAt, spec.wBytes_word,
          TargetSpec.target_wordBytes, offset, Nat.add_mod_mod])
  rw [ready.arity] at regs stack
  change
    exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes site.env site.state site.nextPc
        (.jalRel .ra site.delta) =
      _
  simp only [exec,
    show site.state.pc + BitVec.ofInt spec.xlen site.delta = BitVec.ofNat spec.xlen site.callee from
        ready.target,
    MachEnv.cEntryAt_ofNat,
    show site.env.cEntryAt site.callee (wordBits := spec.xlen) = some c.entry from ready.entryAt]
  simp [callC, show site.state.get .sp = some site.sp from ready.spAt, ready.aligned,
    ready.hiddenEq, regs, stack, List.take_append_drop]
  have hm :
    Millipede.cCallMeaning site.env.oracle c.entry site.state.world c.args site.state.mem =
      some c.machOut := by
    simpa [TargetSpec.target_wordBits] using ready.meaning
  rw [hm]
  rfl

/-- Post-`ecall` result-move execution helper for `fixedSteps`. -/
private theorem fixedSteps_trapPost_exec {spec : TargetSpec} (state : MachState spec.xlen)
    (outcome : CallOutcome spec.xlen) (nextPc : BitVec spec.xlen)
    (hres : outcome.results = [outcome.results.headD 0]) :
    let after : MachState spec.xlen :=
      { state.setReg .a0 (outcome.results.headD 0) with
        pc := nextPc, mem := outcome.mem, world := outcome.world, exitStatus := none }
    ∃ final,
      spec.target.exec after (.imm .addi .t5 .a0 0) = some final ∧
        spec.target.regs final spec.target.sp = spec.target.regs after spec.target.sp ∧
        TrapContOut spec.target state outcome final := by
  let after : MachState spec.xlen :=
    { state.setReg .a0 (outcome.results.headD 0) with
      pc := nextPc, mem := outcome.mem, world := outcome.world, exitStatus := none }
  refine
    ⟨after.setReg .t5 (outcome.results.headD 0), by
      simp [TargetSpec.target, execBasic, after, MachState.get, MachState.setReg, ImmOp.eval], by
      simp [TargetSpec.target, after, MachState.get, MachState.setReg],
      { result := by
          rw [hres]
          simp [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, after, MachState.get,
            MachState.setReg]
        keptRegs := fun r h1 h2 => by
          have hnea : r ≠ .a0 := by
            rintro rfl
            exact h1 (by simp [TargetSpec.target, TargetSpec.kit, kitWith, saveOrder])
          have hne5 : r ≠ .t5 := by
            rintro rfl
            exact
              h2
                (by simp [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, regConv])
          simp [TargetSpec.target, after, MachState.get, MachState.setReg, hne5, hnea]
        definedRegs := fun r hr => by
          simp only [after, TargetSpec.target, MachState.get, MachState.setReg] at hr ⊢
          by_cases h0 : r = .zero <;> by_cases h5 : r = .t5 <;> by_cases ha : r = .a0 <;>
            simp [h0, h5, ha] at hr ⊢ <;>
            exact hr
        mem := rfl
        defined := fun _ => rfl
        world := rfl
        running := rfl }⟩

/-- Unified return, call, C-call, and Linux syscall stepping instance for any RISC-V `LawsSpec`. -/
public def fixedSteps {spec : TargetSpec} (ls : LawsSpec spec) : FixedSteps (fixedIsa ls) where
  laws := laws ls
  cc := fixedCCall spec
  hasHiddenArgs := rfl
  retMach := .plain .ret
  ret_asm _ _ _ := ⟨rfl, rfl⟩
  exec_ret env state nextPc retAddr hret := by
    obtain ⟨hra, heven⟩ : state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := hret
    change
      exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes env state nextPc (.plain .ret) = _
    simp only [exec, execPlain, execBasic, hra, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def]
    rw [show (1 : BitVec spec.xlen) = BitVec.ofNat spec.xlen 1 from rfl] at heven ⊢
    rw [heven]
  relocKind := .jal
  callMach := .jalRel .ra
  call_reloc _ _ _ := rfl
  reloc_field _ _ _ hok := ls.jal_field hok
  exec_nonC := fixedSteps_exec_nonC ls
  exec_c := fixedSteps_exec_c ls
  abi := syscallAbi
  isGeneric :=
    ⟨rfl, rfl, by
      rw [TargetSpec.target_wordBits]
      rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> decide⟩
  trapMach := .plain .ecall
  afterTrap state effect nextPc :=
    { state.setReg .a0 effect.result with
      pc := nextPc, mem := effect.mem, world := effect.world, exitStatus := effect.exitStatus }
  trap_asm _ _ _ := ⟨rfl, rfl⟩
  trapReady_eq _ _ h := h
  exec_trap env state nextPc effect hsys := by
    change
      exec spec.xlen spec.wBytes spec.wordWidth spec.wordBytes env state nextPc (.plain .ecall) = _
    simp [exec, execPlain, hsys]
  afterTrap_fields _ _ _ :=
    ⟨by simp [TargetSpec.target, MachState.get, MachState.setReg], rfl, rfl, rfl⟩
  trapPostInstr := .imm .addi .t5 .a0 0
  trapPost_ok := ⟨rfl, rfl⟩
  trapPost_exec := fixedSteps_trapPost_exec

/-- Compatibility alias exposing direct C-call stepping for RV32 and RV64 wrapper modules. -/
public abbrev ccall_step_aux {spec : TargetSpec} (ls : LawsSpec spec) :=
  (fixedSteps ls).ccall_step_for

end Millipede.RV
