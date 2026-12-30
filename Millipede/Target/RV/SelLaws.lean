module

public import Millipede.Target.RV.SelPatterns
public import Millipede.Target.RV.RoundTripReloc
public import Millipede.Backend.FixedCCall

/-!
# Shared laws and machine steps of RISC-V selection

This module proves `SelTarget.Laws` and the machine-level control-transfer steps (`ret_step`,
`call_step`, `ccall_step_aux`, and `trap_step`) once for any RISC-V `LawsSpec`, instantiating
`Backend.FixedIsa` and `Backend.FixedCCall` from `FixedAsmRuns`.

## Theorem map

- `fixedAsm_sound` and `placedFixed` connect RISC-V assembly to `Backend.FixedAsm`.
- `plain_step`, `j_step`, `branch_runs`, and `assembledRuns_aux` show that placed machine bytes
  step identically to `SelTarget.stepCode`.
- `execBasic_kept`, `callC_outcome`, `step_kept_law`, and `laws` establish `SelTarget.Laws`.
- `ret_step`, `call_step`, `ccall_step_aux`, and `trap_step` prove the control-flow and syscall
  machine steps consumed by `SelProof.patternsOf`.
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

/-- Placement context of an assembled RISC-V function in a machine environment. This is data. -/
public structure PlacedFn (spec : TargetSpec) where
  /-- machine environment providing executable regions, C entries, and syscalls -/
  env : MachEnv
  /-- linker placement assigning code base and symbol addresses -/
  placement : Placement
  /-- selector instruction list of the function -/
  instrs : List (Instr spec.W)
  /-- assembler output for `instrs` -/
  asm : AsmOut

/-- Byte address of instruction `pc` of `fn` as an `xlen`-bit word. -/
@[expose]
public def PlacedFn.addr {spec : TargetSpec} (fn : PlacedFn spec) (pc : Nat) : BitVec spec.xlen :=
  SelTarget.codeAddr fn.placement fn.asm pc (wordBits := spec.xlen)

/-- `fn` is placed in `mem` according to `spec.target.Placed`. -/
@[expose]
public def PlacedFn.IsPlaced {spec : TargetSpec} (fn : PlacedFn spec) (mem : Memory) : Prop :=
  spec.target.Placed fn.env fn.placement fn.instrs fn.asm mem

/-- The shared fixed-width ISA view of a RISC-V `LawsSpec`. -/
private abbrev fixedIsa {spec : TargetSpec} (ls : LawsSpec spec) :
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
  (fixedIsa ls).placedFixed (code := ⟨fn.env, fn.placement, fn.instrs, fn.asm⟩) placed

/-- A site inside a placed function stores the placed function, current state, selector instruction
index `pc`, machine sub-instruction index `sub`, and selector instruction `instr`. This is
data. -/
public structure AtSite (spec : TargetSpec) where
  /-- placed function containing the instruction -/
  fn : PlacedFn spec
  /-- current machine state -/
  state : MachState spec.xlen
  /-- index of the selector instruction in `fn.instrs` -/
  pc : Nat
  /-- index of the machine instruction within `instr`'s expansion -/
  sub : Nat
  /-- selector instruction at index `pc` -/
  instr : Instr spec.W

/-- Convert a RISC-V `AtSite` to a `FixedIsa.SubSite`. -/
private abbrev AtSite.toIsa {spec : TargetSpec} (site : AtSite spec) :
    FixedIsa.SubSite spec.target :=
  ⟨⟨site.fn.env, site.fn.placement, site.fn.instrs, site.fn.asm⟩, site.state, site.pc, site.sub,
    site.instr⟩

/-- Evidence that the machine is running at sub-instruction `site.sub` of instruction `site.pc`
of a placed function. This is proof-only evidence. -/
public structure At {spec : TargetSpec} (ls : LawsSpec spec) (site : AtSite spec) : Prop where
  /-- the function is placed for `FixedAsm` in `site.state.mem` -/
  placed :
    (ls.fixedAsm (asmLong ls site.fn.instrs)).Placed site.fn.env site.state.mem site.fn.placement
      site.fn.instrs site.fn.asm
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `pc` points to sub-instruction `site.sub` of `site.pc` -/
  pcAt :
    site.state.pc =
      BitVec.ofNat spec.xlen
        (site.fn.placement.codeBase + (site.fn.asm.offsets.getD site.pc 0 + 4 * site.sub))
  /-- `site.fn.instrs[site.pc]` is `site.instr` -/
  get : site.fn.instrs[site.pc]? = some site.instr
  /-- the address of the sub-instruction does not wrap `spec.xlen` bits -/
  addrLt :
    site.fn.placement.codeBase + (site.fn.asm.offsets.getD site.pc 0 + 4 * site.sub) < 2 ^ spec.xlen

/-- An inverted condition holds exactly when the condition does not. -/
private theorem Cond.eval_invert (xlen : Nat) (cond : Cond) (lhs rhs : BitVec xlen) :
    Cond.eval xlen cond.invert lhs rhs = !Cond.eval xlen cond lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- Preconditions for stepping a plain selector instruction at `site`. This is proof-only
evidence. -/
public structure PlainStepReady {spec : TargetSpec} (site : AtSite spec)
    (after : MachState spec.xlen) : Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : site.fn.IsPlaced site.state.mem
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = site.fn.addr site.pc
  /-- `site.fn.instrs[site.pc]` is `site.instr` -/
  get : site.fn.instrs[site.pc]? = some site.instr
  /-- `site.instr` is a plain instruction -/
  plain : spec.target.ctl site.instr = .plain
  /-- `spec.target.exec` produces `after` -/
  execEq : spec.target.exec site.state site.instr = some after

/-- Helper constructing `FixedIsa.At` at `sub = 0` from `PlacedFn.IsPlaced` and `PlacedFn.addr`. -/
private theorem mkIsaAt {spec : TargetSpec} {fn : PlacedFn spec} {state : MachState spec.xlen}
    {pc : Nat} {instr : Instr spec.W} (placed : fn.IsPlaced state.mem) :
    state.exitStatus = none →
      state.pc = fn.addr pc →
      fn.instrs[pc]? = some instr →
      FixedIsa.At (t := spec.target)
        ⟨⟨fn.env, fn.placement, fn.instrs, fn.asm⟩, state, pc, 0, instr⟩ :=
  fun running pcAt get =>
  ⟨placed, running, by simpa [FixedIsa.Code.addrAt, PlacedFn.addr, SelTarget.codeAddr] using pcAt,
    get⟩

/-- A plain instruction takes one machine step to `after` at `site.fn.addr (site.pc + 1)`. -/
public theorem plain_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {after : MachState spec.xlen} (ready : PlainStepReady site after) :
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.fn.env
        site.state =
      some { after with pc := site.fn.addr (site.pc + 1) } := by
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
      step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.fn.env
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
  placed : site.fn.IsPlaced site.state.mem
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = site.fn.addr site.pc
  /-- `site.fn.instrs[site.pc]` is `.j label` -/
  get : site.fn.instrs[site.pc]? = some (.j label)
  /-- `labelIndex` resolves `label` to `targetPc` -/
  labelIdx : spec.target.labelIndex site.fn.instrs label = some targetPc

/-- A jump instruction takes one machine step to `site.fn.addr targetPc`. -/
public theorem j_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {label targetPc : Nat} (ready : JStepReady site label targetPc) :
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.fn.env
        site.state =
      some { site.state with pc := site.fn.addr targetPc } := by
  have hoffset := (fixedIsa ls).label_offset ready.placed.assembled ready.labelIdx
  have hmach :
    (ls.fixedAsm (asmLong ls site.fn.instrs)).machInstrsAt site.fn.asm.labels (.j label)
        (site.fn.asm.offsets.getD site.pc 0) =
      .ok
        [.jalRel .zero
            ((site.fn.asm.offsets.getD targetPc 0 : Int) -
              site.fn.asm.offsets.getD site.pc 0)] := by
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

/-- Preconditions for stepping an assembled function via `SelTarget.stepCode`. This is proof-only
evidence. -/
private structure AssembledReq {spec : TargetSpec} (fn : PlacedFn spec)
    (state : MachState spec.xlen) (pc : Nat) (next : spec.target.CodeStep) : Prop where
  /-- the function is placed in `state.mem` -/
  placed : fn.IsPlaced state.mem
  /-- the machine is still running -/
  running : state.exitStatus = none
  /-- `pc` points to instruction `pc` -/
  pcAt : state.pc = fn.addr pc
  /-- `stepCode` takes one step from `(pc, state)` to `next` -/
  stepped : spec.target.stepCode fn.instrs pc state = some next

/-- Site data for a placed conditional branch instruction. This is data. -/
private structure BranchSite (spec : TargetSpec) where
  /-- placed function containing the branch -/
  fn : PlacedFn spec
  /-- current machine state -/
  state : MachState spec.xlen
  /-- instruction index of the branch -/
  pc : Nat
  /-- branch comparison condition -/
  cond : Cond
  /-- left operand register -/
  lhs : Reg
  /-- right operand register -/
  rhs : Reg
  /-- target label number -/
  label : Nat

/-- Data and preconditions for a taken long branch step. This mixes data parameters with proof-only
obligations. -/
private structure LongBranch {spec : TargetSpec} (ls : LawsSpec spec) where
  /-- branch site information -/
  branch : BranchSite spec
  /-- word held in `branch.lhs` -/
  lhsVal : BitVec spec.xlen
  /-- word held in `branch.rhs` -/
  rhsVal : BitVec spec.xlen
  /-- byte offset of `branch.label` in `asm.labels` -/
  found : Nat
  /-- selector instruction index of `branch.label` -/
  targetPc : Nat
  /-- the function is placed in `branch.state.mem` -/
  placed : branch.fn.IsPlaced branch.state.mem
  /-- the machine is still running -/
  running : branch.state.exitStatus = none
  /-- `pc` points to `branch.pc` -/
  pcAt : branch.state.pc = branch.fn.addr branch.pc
  /-- `branch.fn.instrs[branch.pc]` is the branch instruction -/
  get : branch.fn.instrs[branch.pc]? = some (.branch branch.cond branch.lhs branch.rhs branch.label)
  /-- the function is assembled with long branches -/
  isLong : asmLong ls branch.fn.instrs = true
  /-- `branch.lhs` holds `lhsVal` -/
  lhsHeld : branch.state.get branch.lhs = some lhsVal
  /-- `branch.rhs` holds `rhsVal` -/
  rhsHeld : branch.state.get branch.rhs = some rhsVal
  /-- the branch condition evaluates to `true` -/
  condTrue : Cond.eval spec.xlen branch.cond lhsVal rhsVal = true
  /-- `branch.label` resolves to `found` in `asm.labels` -/
  labelFound : findLabelOffset branch.fn.asm.labels branch.label = .ok found
  /-- `found` equals the offset of instruction `targetPc` -/
  offsetEq : found = branch.fn.asm.offsets.getD targetPc 0

/-- A taken long branch executes in two steps, inverting the condition to fall through into
`jal zero` to the target label `d.targetPc`. -/
private theorem branch_taken_long_runs {spec : TargetSpec} (ls : LawsSpec spec)
    (d : LongBranch ls) :
    spec.target.RunsTo d.branch.fn.env d.branch.state
      (spec.target.withPc d.branch.state (d.branch.fn.addr d.targetPc)) := by
  let b := d.branch
  let instr : Instr spec.W := .branch b.cond b.lhs b.rhs b.label
  let machs : List (MachInstr spec.W) :=
    [.branchRel b.cond.invert b.lhs b.rhs (2 * instrLength),
      .jalRel .zero ((d.found : Int) - (b.fn.asm.offsets.getD b.pc 0 + instrLength))]
  have hmach :
    (ls.fixedAsm (asmLong ls b.fn.instrs)).machInstrsAt b.fn.asm.labels instr
        (b.fn.asm.offsets.getD b.pc 0) =
      .ok machs := by
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, d.isLong, d.labelFound, machs, instr, b]
    rfl
  let mid := { b.state with pc := b.state.pc + BitVec.ofNat spec.xlen instrLength }
  have hstep0 :=
    (fixedIsa ls).step_sub (site := (⟨b.fn, b.state, b.pc, 0, instr⟩ : AtSite spec).toIsa) (machs :=
      machs)
      ⟨d.placed, d.running, by
        simpa [FixedIsa.Code.addrAt, PlacedFn.addr, SelTarget.codeAddr] using d.pcAt, d.get⟩
      hmach rfl (by simp [machs])
  have hmidPc :
    mid.pc =
      BitVec.ofNat spec.xlen
        (b.fn.placement.codeBase + (b.fn.asm.offsets.getD b.pc 0 + 4 * 1)) := by
    dsimp only [mid, b]
    rw [d.pcAt]
    simp [PlacedFn.addr, SelTarget.codeAddr, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc,
      Nat.mul_one]
  have hstep1 :=
    (fixedIsa ls).step_sub (site := (⟨b.fn, mid, b.pc, 1, instr⟩ : AtSite spec).toIsa) (machs :=
      machs) ⟨d.placed, d.running, hmidPc, d.get⟩ hmach rfl (by simp [machs])
  refine SelTarget.runs_two (middle := mid) ?_ rfl ?_
  · rw [hstep0]
    simp [machs, exec, d.lhsHeld, d.rhsHeld, d.condTrue, Cond.eval_invert, mid, b]
    rfl
  · rw [hstep1]
    simp only [machs, List.getElem_cons_succ, List.getElem_cons_zero, exec, mid, PlacedFn.addr,
      SelTarget.codeAddr, instrLength, d.offsetEq, MachState.setReg, b]
    rw [show
        b.state.pc + BitVec.ofNat spec.xlen 4 =
          BitVec.ofNat spec.xlen (b.fn.placement.codeBase + (b.fn.asm.offsets.getD b.pc 0 + 4))
        by simpa [mid, Nat.mul_one, instrLength] using hmidPc]
    simpa [Int.natCast_add] using
      ofNat_add_ofInt_sub_w spec.xlen b.fn.placement.codeBase (b.fn.asm.offsets.getD b.pc 0 + 4)
        (b.fn.asm.offsets.getD d.targetPc 0)

/-- Conditional branches execute in one step when short, and in two steps when long and taken by
inverting the condition and falling through into `jal zero`. -/
private theorem branch_runs {spec : TargetSpec} (ls : LawsSpec spec) (b : BranchSite spec)
    {next : spec.target.CodeStep} (req : AssembledReq b.fn b.state b.pc next)
    (hget : b.fn.instrs[b.pc]? = some (.branch b.cond b.lhs b.rhs b.label)) :
    spec.target.RunsTo b.fn.env b.state (spec.target.withPc next.state (b.fn.addr next.pc)) := by
  have fixed := placedFixed ls req.placed
  have hstep := req.stepped
  unfold SelTarget.stepCode at hstep
  rw [hget] at hstep
  dsimp only [TargetSpec.target] at hstep
  cases hf : findLabelOffset b.fn.asm.labels b.label with
  | error =>
    obtain ⟨_, h, -⟩ :=
      fixed.fetch_plain (ctx := ⟨b.fn.env, b.state.mem, b.fn.placement, b.fn.instrs, b.fn.asm⟩)
        (fixedAsm_sound ls _) ⟨b.pc, _, hget, rfl⟩
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hf, bind, Except.bind] at h
  | ok found =>
    obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
    cases hl : b.state.get b.lhs <;> cases hr : b.state.get b.rhs <;>
      simp only [hl, hr, bind, Option.bind_none, Option.bind_some, pure, Option.some.injEq,
        reduceCtorEq] at hholds
    rename_i lv rv
    subst hholds
    have hmach :
      (ls.fixedAsm (asmLong ls b.fn.instrs)).machInstrsAt b.fn.asm.labels
          (.branch b.cond b.lhs b.rhs b.label) (b.fn.asm.offsets.getD b.pc 0) =
        .ok
          (if asmLong ls b.fn.instrs then
            [.branchRel b.cond.invert b.lhs b.rhs (2 * instrLength),
              .jalRel .zero ((found : Int) - (b.fn.asm.offsets.getD b.pc 0 + instrLength))]
          else [.branchRel b.cond b.lhs b.rhs ((found : Int) - b.fn.asm.offsets.getD b.pc 0)]) := by
      cases asmLong ls b.fn.instrs <;> simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hf]
      all_goals rfl
    have hstep0 :=
      (fixedIsa ls).step_sub (mkIsaAt req.placed req.running req.pcAt hget) hmach rfl
        (by cases asmLong ls b.fn.instrs <;> simp)
    cases hcond : Cond.eval spec.xlen b.cond lv rv <;> simp only [hcond] at hstep
    · cases hstep
      refine SelTarget.runs_one ?_
      have hsucc :=
        FixedAsm.codeAddr_succ_w (wordBits := spec.xlen) ⟨_, _, fixed.assembled⟩ ⟨_, _, hget⟩
          b.fn.placement
      cases hlong : asmLong ls b.fn.instrs <;>
        ( rw [hstep0]
          simp [hlong, exec, hl, hr, hcond, Cond.eval_invert, PlacedFn.addr, hsucc,
            LawsSpec.fixedAsm, fixedAsmWith, instrLength, TargetSpec.target, req.pcAt])
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
      have hoffset := (fixedIsa ls).label_offset req.placed.assembled hk
      rw [hf] at hoffset
      injection hoffset with hoffset
      cases hlong : asmLong ls b.fn.instrs
      · refine SelTarget.runs_one ?_
        rw [hstep0]
        simp [hlong, exec, hl, hr, hcond, req.pcAt, PlacedFn.addr, SelTarget.codeAddr,
          ofNat_add_ofInt_sub_w, hoffset]
      · exact
          branch_taken_long_runs ls
            ⟨b, lv, rv, found, k, req.placed, req.running, req.pcAt, hget, hlong, hl, hr, hcond, hf,
              hoffset⟩

/-- Site data for `assembledRuns_aux` bundles the placed function, current state, instruction index,
and `stepCode` target. This is data. -/
private structure AssembledSite (spec : TargetSpec) where
  /-- placed function being executed -/
  fn : PlacedFn spec
  /-- current machine state -/
  state : MachState spec.xlen
  /-- current instruction index -/
  pc : Nat
  /-- next code step produced by `stepCode` -/
  next : spec.target.CodeStep

/-- RISC-V's assembled bytes run as its instructions in at most two steps per `stepCode` step. -/
private theorem assembledRuns_aux {spec : TargetSpec} (ls : LawsSpec spec) (a : AssembledSite spec)
    (req : AssembledReq a.fn a.state a.pc a.next) :
    spec.target.RunsTo a.fn.env a.state
      (spec.target.withPc a.next.state (a.fn.addr a.next.pc)) := by
  have hstep := req.stepped
  unfold SelTarget.stepCode at hstep
  split at hstep
  · cases hstep
  rename_i instr hget
  have fixed := placedFixed ls req.placed
  cases instr with
  | label l =>
    have hnext := Option.some.inj hstep
    rw [← hnext]
    refine ⟨0, by omega, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
    have hsucc :=
      FixedAsm.codeAddr_succ_w (wordBits := spec.xlen) ⟨_, _, fixed.assembled⟩ ⟨_, _, hget⟩
        a.fn.placement
    have hpc : a.fn.addr (a.pc + 1) = a.state.pc := by
      rw [PlacedFn.addr, hsucc,
        show (ls.fixedAsm (asmLong ls a.fn.instrs)).size (.label l) = 0 from rfl, BitVec.add_zero]
      exact req.pcAt.symm
    change some a.state = some { a.state with pc := a.fn.addr (a.pc + 1) }
    rw [hpc]
  | j l =>
    obtain ⟨k, hk, hnext⟩ := Option.map_eq_some_iff.mp hstep
    rw [← hnext]
    exact
      SelTarget.runs_one
        (j_step ls (site := ⟨a.fn, a.state, a.pc, 0, .j l⟩)
          ⟨req.placed, req.running, req.pcAt, hget, hk⟩)
  | branch cond lhs rhs l => exact branch_runs ls ⟨a.fn, a.state, a.pc, cond, lhs, rhs, l⟩ req hget
  | call
  | ret
  | ecall => simp [TargetSpec.target] at hstep
  | _ =>
    obtain ⟨after, hafter, hnext⟩ := Option.map_eq_some_iff.mp hstep
    rw [← hnext]
    exact
      SelTarget.runs_one
        (plain_step ls (site := ⟨a.fn, a.state, a.pc, 0, _⟩)
          ⟨req.placed, req.running, req.pcAt, hget, rfl, hafter⟩)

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
  | store width src base
    off =>
    simp only [execBasic, MachState.store, Option.bind_eq_bind, Option.pure_def,
      Option.bind_assoc] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hs, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hs⟩
  | reg op dst lhs
    rhs =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, -, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨by simp, by simp, ⟨by simp, fun _ _ => by simp⟩⟩
  | imm op dst src imm
  | slli dst src shamt
  | load width dst base off
  | ret =>
    simp only [execBasic, Option.bind_eq_bind, Option.pure_def] at h
    obtain ⟨_, -, hEq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hEq
    exact ⟨by simp, by simp, ⟨by simp, fun _ _ => by simp⟩⟩
  | lui dst imm =>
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
  | branchRel cond lhs rhs
    offset =>
    simp only [exec, Option.bind_eq_bind, Option.pure_def] at hexec
    cases hl : state.get lhs with
    | none => simp [hl] at hexec
    | some _ =>
      simp only [hl, Option.bind_some] at hexec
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
      assembledRuns_aux ls ⟨⟨env, placement, instrs, asm⟩, state, pc, next⟩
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

/-! ## The machine steps of selection's patterns -/

/-- An even address keeps its value when bit 0 is cleared. -/
private theorem and_not_one {xlen : Nat} (_hx : 0 < xlen) (addr : BitVec xlen)
    (even : addr.toNat % 2 = 0) : addr &&& ~~~1#xlen = addr := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit, even]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, BitVec.getLsbD_one]
    simp

/-- Preconditions for stepping a `ret` instruction at `site`. This is proof-only evidence. -/
public structure RetStepReq {spec : TargetSpec} (site : AtSite spec)
    (retAddr sp : BitVec spec.xlen) : Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : site.fn.IsPlaced site.state.mem
  /-- `site.fn.instrs[site.pc]` is `ret` -/
  get : site.fn.instrs[site.pc]? = some spec.target.kit.ret
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = site.fn.addr site.pc
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `ra` holds the aligned return address `retAddr` -/
  retAt : spec.target.retAt site.state retAddr
  /-- `sp` holds `sp` -/
  spAt : spec.target.regs site.state spec.target.sp = some sp

/-- Postcondition of stepping a `ret` instruction at `site`. This is proof-only evidence. -/
public structure RetStepOut {spec : TargetSpec} (site : AtSite spec) (retAddr sp : BitVec spec.xlen)
    (next : MachState spec.xlen) : Prop where
  /-- the machine steps from `site.state` to `next` -/
  stepped : spec.target.step site.fn.env site.state = some next
  /-- `pc` lands at `retAddr` -/
  pc : spec.target.pc next = retAddr
  /-- `sp` advances by `retBytes`, which is zero on RISC-V -/
  sp :
    spec.target.regs next spec.target.sp = some (sp + BitVec.ofNat spec.xlen spec.target.retBytes)
  /-- every register other than `sp` is unchanged -/
  otherRegs : ∀ r, r ≠ spec.target.sp → spec.target.regs next r = spec.target.regs site.state r
  /-- memory is unchanged -/
  mem : spec.target.mem next = spec.target.mem site.state
  /-- undefined byte marks are unchanged -/
  undef : spec.target.undef next = spec.target.undef site.state
  /-- world events are unchanged -/
  world : spec.target.world next = spec.target.world site.state
  /-- the machine remains running -/
  running : spec.target.exitStatus next = none

/-- `RetStepOut` unpacks into the conjunction required by `SelTarget.Patterns.ret_step`. -/
public theorem RetStepOut.toPost {spec : TargetSpec} {site : AtSite spec}
    {retAddr sp : BitVec spec.xlen} {next : MachState spec.xlen}
    (out : RetStepOut site retAddr sp next) :
    spec.target.step site.fn.env site.state = some next ∧
      spec.target.pc next = retAddr ∧
      spec.target.regs next spec.target.sp =
        some (sp + BitVec.ofNat spec.xlen spec.target.retBytes) ∧
      (∀ r, r ≠ spec.target.sp → spec.target.regs next r = spec.target.regs site.state r) ∧
      spec.target.mem next = spec.target.mem site.state ∧
      spec.target.undef next = spec.target.undef site.state ∧
      spec.target.world next = spec.target.world site.state ∧ spec.target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.otherRegs, out.mem, out.undef, out.world, out.running⟩

/-- At `ret`, the machine branches to the even address in `ra` and changes nothing else. -/
public theorem ret_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {retAddr sp : BitVec spec.xlen} (req : RetStepReq site retAddr sp) :
    ∃ next, RetStepOut site retAddr sp next := by
  obtain ⟨hra, heven⟩ : site.state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := req.retAt
  have hstep :=
    (fixedIsa ls).step_single (mkIsaAt (instr := .ret) req.placed req.running req.pcAt req.get) rfl
      rfl rfl
  refine
    ⟨{ site.state with pc := retAddr },
      { stepped := by
          rw [hstep]
          simp only [exec, execPlain, execBasic, hra, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def]
          rw [show (1 : BitVec spec.xlen) = BitVec.ofNat spec.xlen 1 from rfl] at heven ⊢
          rw [heven]
        pc := rfl
        sp := by simpa [TargetSpec.target, MachState.get] using req.spAt
        otherRegs := fun _ _ => rfl
        mem := rfl
        undef := rfl
        world := rfl
        running := req.running }⟩

/-- Preconditions for fetching and decoding a `call sym` instruction at `site`. This is proof-only
evidence. -/
private structure CallFetchReq {spec : TargetSpec} (site : AtSite spec) (sym : String)
    (callee : Nat) : Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : site.fn.IsPlaced site.state.mem
  /-- `site.fn.instrs[site.pc]` is `call sym` -/
  get : site.fn.instrs[site.pc]? = some (spec.target.kit.call sym)
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = site.fn.addr site.pc
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `sym` resolves to address `callee` in `site.fn.placement` -/
  symAddr : site.fn.placement.symbolAddr sym = some callee

/-- Fetching a `call sym` instruction dispatches to `callC` at a C entry or jumps to `callee` with
the return address in `ra`. -/
private theorem call_stepped {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {sym : String} {callee : Nat} (req : CallFetchReq site sym callee) :
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.fn.env
        site.state =
      match site.fn.env.cEntryAt callee (wordBits := spec.xlen) with
      | some entry =>
        callC spec.xlen spec.wBytes spec.wordWidth spec.wordBytes site.fn.env site.state entry
          (site.fn.addr (site.pc + 1))
      | none =>
        some
          { site.state.setReg .ra (site.fn.addr (site.pc + 1)) with
            pc := BitVec.ofNat spec.xlen callee } := by
  have hstep :=
    (fixedIsa ls).step_reloc (reloc := ⟨site.fn.asm.offsets.getD site.pc 0, sym, .jal, 0⟩)
      (callee := callee) (machInstr :=
      .jalRel .ra
        ((callee : Int) -
          ((site.fn.placement.codeBase + site.fn.asm.offsets.getD site.pc 0 : Nat) : Int)))
      (mkIsaAt req.placed req.running req.pcAt req.get) rfl rfl req.symAddr fun _ hok =>
      ls.jal_field hok
  have htarget :
    site.state.pc +
        BitVec.ofInt spec.xlen
          ((callee : Int) - ↑(site.fn.placement.codeBase + site.fn.asm.offsets.getD site.pc 0)) =
      BitVec.ofNat spec.xlen callee := by
    simpa [req.pcAt, PlacedFn.addr, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub_w spec.xlen 0
        (site.fn.placement.codeBase + site.fn.asm.offsets.getD site.pc 0) callee
  change
    step spec.xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes site.fn.env
        site.state =
      _ at hstep
  rw [hstep]
  simp only [FixedIsa.Code.addr, PlacedFn.addr, exec, htarget, MachEnv.cEntryAt_ofNat, ite_true]
  cases site.fn.env.cEntryAt callee (wordBits := spec.xlen) <;> rfl

/-- Target parameters of a non-C call site bundle the instruction site, symbol name, resolved
address, and stack pointer. This is data. -/
public structure CallTarget (spec : TargetSpec) where
  /-- instruction site of the call -/
  site : AtSite spec
  /-- symbol name being called -/
  sym : String
  /-- resolved target code address -/
  callee : Nat
  /-- stack pointer at the call site -/
  sp : BitVec spec.xlen

/-- Preconditions for stepping a non-C `call` instruction described by `ct`. This is proof-only
evidence. -/
public structure CallStepReq {spec : TargetSpec} (ct : CallTarget spec) : Prop where
  /-- the function is placed in `ct.site.state.mem` -/
  placed : ct.site.fn.IsPlaced ct.site.state.mem
  /-- `ct.site.fn.instrs[ct.site.pc]` is `call ct.sym` -/
  get : ct.site.fn.instrs[ct.site.pc]? = some (spec.target.kit.call ct.sym)
  /-- `pc` points to `ct.site.pc` -/
  pcAt : ct.site.state.pc = ct.site.fn.addr ct.site.pc
  /-- the machine is still running -/
  running : ct.site.state.exitStatus = none
  /-- `ct.sym` resolves to `ct.callee` -/
  symAddr : ct.site.fn.placement.symbolAddr ct.sym = some ct.callee
  /-- `ct.callee` is not a C entry -/
  noC : spec.target.cCall ct.site.fn.env ct.callee = none
  /-- `sp` holds `ct.sp` -/
  spAt : spec.target.regs ct.site.state spec.target.sp = some ct.sp

/-- Postcondition of stepping a non-C `call` instruction described by `ct`. This is proof-only
evidence. -/
public structure CallStepOut {spec : TargetSpec} (ct : CallTarget spec)
    (next : MachState spec.xlen) : Prop where
  /-- the machine steps from `ct.site.state` to `next` -/
  stepped : spec.target.step ct.site.fn.env ct.site.state = some next
  /-- `pc` jumps to `ct.callee` -/
  pc : spec.target.pc next = BitVec.ofNat spec.xlen ct.callee
  /-- `sp` is decremented by `retBytes` -/
  sp :
    spec.target.regs next spec.target.sp =
      some (ct.sp - BitVec.ofNat spec.xlen spec.target.retBytes)
  /-- `ra` holds the return address `ct.site.fn.addr (ct.site.pc + 1)` -/
  retAt : spec.target.retAt next (ct.site.fn.addr (ct.site.pc + 1))
  /-- every argument and kept register keeps its value -/
  keptRegs :
    ∀ hiddenResult r,
      r ∈ spec.target.kit.conv.argRegs hiddenResult ∨ r ∈ spec.target.keptRegs →
        spec.target.regs next r = spec.target.regs ct.site.state r
  /-- every byte outside the call's return-address bytes is unchanged -/
  memBytes :
    ∀ a,
      inRange (ct.sp.toNat - spec.target.retBytes) spec.target.retBytes a = false →
        (spec.target.mem next).bytes a = (spec.target.mem ct.site.state).bytes a
  /-- memory regions are unchanged -/
  regions : (spec.target.mem next).regions = (spec.target.mem ct.site.state).regions
  /-- no byte is undefined -/
  defined : ∀ a, spec.target.undef next a = false
  /-- world events are unchanged -/
  world : spec.target.world next = spec.target.world ct.site.state
  /-- the machine remains running -/
  running : spec.target.exitStatus next = none

/-- `CallStepOut` unpacks into the conjunction required by `SelTarget.Patterns.call_step`. -/
public theorem CallStepOut.toPost {spec : TargetSpec} {ct : CallTarget spec}
    {next : MachState spec.xlen} (out : CallStepOut ct next) :
    spec.target.step ct.site.fn.env ct.site.state = some next ∧
      spec.target.pc next = BitVec.ofNat spec.xlen ct.callee ∧
      spec.target.regs next spec.target.sp =
        some (ct.sp - BitVec.ofNat spec.xlen spec.target.retBytes) ∧
      spec.target.retAt next (ct.site.fn.addr (ct.site.pc + 1)) ∧
      (∀ hiddenResult r,
        r ∈ spec.target.kit.conv.argRegs hiddenResult ∨ r ∈ spec.target.keptRegs →
          spec.target.regs next r = spec.target.regs ct.site.state r) ∧
      (∀ a,
        inRange (ct.sp.toNat - spec.target.retBytes) spec.target.retBytes a = false →
          (spec.target.mem next).bytes a = (spec.target.mem ct.site.state).bytes a) ∧
      (spec.target.mem next).regions = (spec.target.mem ct.site.state).regions ∧
      (∀ a, spec.target.undef next a = false) ∧
      spec.target.world next = spec.target.world ct.site.state ∧
      spec.target.exitStatus next = none :=
  ⟨out.stepped, out.pc, out.sp, out.retAt, out.keptRegs, out.memBytes, out.regions, out.defined,
    out.world, out.running⟩

/-- At a call to a non-C symbol, `jal ra` jumps to `ct.callee` with the return address in `ra`. -/
public theorem call_step {spec : TargetSpec} (ls : LawsSpec spec) {ct : CallTarget spec}
    (req : CallStepReq ct) : ∃ next, CallStepOut ct next := by
  have hstep := call_stepped ls ⟨req.placed, req.get, req.pcAt, req.running, req.symAddr⟩
  have hce : ct.site.fn.env.cEntryAt ct.callee (wordBits := spec.xlen) = none := by
    simpa [TargetSpec.target, Option.map_eq_none_iff] using req.noC
  rw [hce] at hstep
  have hcodeAlign : ct.site.fn.placement.codeBase % 4 = 0 := req.placed.aligned
  have hoffMod : ct.site.fn.asm.offsets.getD (ct.site.pc + 1) 0 % 4 = 0 :=
    FixedAsm.offset_mod (fixedAsm_sound ls _) ⟨_, _, (placedFixed ls req.placed).assembled⟩
      (ct.site.pc + 1)
  have heven : (ct.site.fn.addr (ct.site.pc + 1)).toNat % 2 = 0 := by
    simp only [PlacedFn.addr, SelTarget.codeAddr, BitVec.toNat_ofNat]
    rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> omega
  refine
    ⟨{ ct.site.state.setReg .ra (ct.site.fn.addr (ct.site.pc + 1)) with
        pc := BitVec.ofNat spec.xlen ct.callee },
      { stepped := hstep
        pc := rfl
        sp := by simpa [TargetSpec.target, MachState.get, MachState.setReg] using req.spAt
        retAt := ⟨by simp [MachState.get, MachState.setReg], and_not_one spec.xlen_pos _ heven⟩
        keptRegs := fun b (r : Reg) hr => by
          have hne : r ≠ .ra := by
            rintro rfl
            change _ ∈ regConv.argRegs b ∨ _ ∈ Reg.s0 :: regConv.calleeSaved at hr
            cases b <;> simp [regConv, RegConv.argRegs] at hr
          simp [TargetSpec.target, MachState.get, MachState.setReg, hne]
        memBytes := fun _ _ => rfl
        regions := rfl
        defined := fun _ => rfl
        world := rfl
        running := req.running }⟩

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
  split <;> simp [MachState.get, MachState.setReg]
  · rename_i empty
    simp [empty] at hlen
  · rename_i low empty
    obtain rfl : i = 0 := by
      simp [empty] at hlen
      omega
    simp [empty]
  · rename_i low high rest same
    rcases i with _ | _ | i <;> simp [same] <;> omega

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

/-- Data inputs for a C-entry call step at `site`. This is data. -/
public structure CCallStepData (spec : TargetSpec) where
  /-- site of the `call sym` instruction -/
  site : AtSite spec
  /-- called symbol name -/
  sym : String
  /-- resolved target address -/
  callee : Nat
  /-- stack pointer at the call site -/
  sp : BitVec spec.xlen
  /-- whether the C entry returns through a hidden pointer -/
  isHidden : Bool
  /-- C entry semantic function -/
  meaning : World → List (BitVec spec.xlen) → Memory → Option (CallOutcome spec.xlen)
  /-- argument words passed to the C entry -/
  args : List (BitVec spec.xlen)
  /-- Lin memory view before the call -/
  linMem : Memory
  /-- addresses hidden from Lin -/
  hidden : Nat → Bool
  /-- outcome produced by `meaning` -/
  outcome : CallOutcome spec.xlen

/-- Preconditions for stepping a C-entry call described by `d`. This is proof-only evidence. -/
public structure CCallStepReq {spec : TargetSpec} (d : CCallStepData spec) : Prop where
  /-- the function is placed in `d.site.state.mem` -/
  placed : d.site.fn.IsPlaced d.site.state.mem
  /-- `d.site.fn.instrs[d.site.pc]` is `call d.sym` -/
  get : d.site.fn.instrs[d.site.pc]? = some (spec.target.kit.call d.sym)
  /-- `pc` points to `d.site.pc` -/
  pcAt : d.site.state.pc = d.site.fn.addr d.site.pc
  /-- the machine is still running -/
  running : d.site.state.exitStatus = none
  /-- `d.sym` resolves to `d.callee` -/
  symAddr : d.site.fn.placement.symbolAddr d.sym = some d.callee
  /-- `d.callee` is a C entry with meaning `d.meaning` -/
  isC : spec.target.cCall d.site.fn.env d.callee = some d.meaning
  /-- the hidden-result flag of `d.callee` matches `d.isHidden` -/
  hiddenFlag : spec.target.cHiddenAt d.site.fn.env d.callee = d.isHidden
  /-- `sp` holds `d.sp` -/
  spAt : spec.target.regs d.site.state spec.target.sp = some d.sp
  /-- `d.sp` is 16-byte aligned -/
  aligned : d.sp.toNat % 16 = 0
  /-- arguments are placed according to the calling convention -/
  argsAt : spec.target.ArgsAt d.isHidden d.site.state d.sp d.args
  /-- `d.linMem` views `d.site.state.mem` modulo hidden addresses and return bytes -/
  view :
    MemView d.linMem (spec.target.mem d.site.state)
      (fun a => d.hidden a || inRange (d.sp.toNat - spec.target.retBytes) spec.target.retBytes a)
  /-- `d.meaning` succeeds with `d.outcome` -/
  meaningOk : d.meaning (spec.target.world d.site.state) d.args d.linMem = some d.outcome

/-- A call to a C entry takes one step and returns according to `ExitOk`, dropping register results
when `d.isHidden` is `true`. -/
public theorem ccall_step_aux {spec : TargetSpec} (ls : LawsSpec spec) {d : CCallStepData spec}
    (req : CCallStepReq d) :
    ∃ next,
      spec.target.step d.site.fn.env d.site.state = some next ∧
        spec.target.ExitOk d.site.state (d.sp - BitVec.ofNat spec.xlen spec.target.retBytes)
          (d.site.fn.addr (d.site.pc + 1)) spec.target.retBytes d.hidden
          (if d.isHidden then { d.outcome with results := [] } else d.outcome) next := by
  have argRegsEq : spec.target.kit.conv.argRegs d.isHidden = cArgRegs := by cases d.isHidden <;> rfl
  obtain ⟨regs, stack⟩ :=
    callC_args_of (reader :=
      ⟨cArgRegs, d.site.state.get, fun j =>
        d.site.state.load spec.wBytes spec.wordWidth .sp (spec.wordBytes * (j : Nat) : Int)⟩)
      (args := d.args)
      (fun i hi h' => by
        have hr := req.argsAt.regArgs i (by rwa [argRegsEq]) h'
        simpa [argRegsEq] using hr)
      (fun j hj => by
        have hs :=
          req.argsAt.stackArgs (cArgRegs.length + j) hj
            (by
              rw [argRegsEq]
              omega)
        rw [argRegsEq, TargetSpec.target_wordBytes, Nat.add_sub_cancel_left] at hs
        have offset :
          (spec.wordBytes * (j : Int) % 2 ^ spec.xlen).toNat =
            spec.wordBytes * j % 2 ^ spec.xlen := by
          rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> omega
        have hsp : d.site.state.get .sp = some d.sp := req.spAt
        simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load,
          MachState.addr, hsp, spec.wBytes_word, TargetSpec.target_wordBytes, offset,
          Nat.add_mod_mod] using hs)
  refine
    (fixedCCall spec).step_of
      ⟨d.site.fn.env, d.site.state, d.callee, d.sp, d.site.fn.addr (d.site.pc + 1), d.isHidden,
        d.meaning, d.args, d.linMem, d.hidden, d.outcome, req.running, req.isC, req.hiddenFlag,
        req.spAt, req.aligned, req.argsAt, req.view, req.meaningOk,
        fun entry machOut hentry hiddenEq count machine => ?_⟩
  have hstepCall := call_stepped ls ⟨req.placed, req.get, req.pcAt, req.running, req.symAddr⟩
  have hentry' : d.site.fn.env.cEntryAt d.callee (wordBits := spec.xlen) = some entry := hentry
  rw [hentry'] at hstepCall
  rw [count] at regs stack
  refine hstepCall.trans ?_
  simp [callC, show d.site.state.get .sp = some d.sp from req.spAt, req.aligned, hiddenEq, regs,
    stack, List.take_append_drop]
  have hm :
    Millipede.cCallMeaning d.site.fn.env.oracle entry d.site.state.world d.args d.site.state.mem =
      some machOut := by
    simpa [TargetSpec.target_wordBits] using machine
  rw [hm]
  rfl

/-- Preconditions for stepping an `ecall` instruction at `site`. This is proof-only evidence. -/
public structure TrapStepReq {spec : TargetSpec} (site : AtSite spec)
    (vals : List (BitVec spec.xlen)) (outcome : CallOutcome spec.xlen) : Prop where
  /-- the function is placed in `site.state.mem` -/
  placed : site.fn.IsPlaced site.state.mem
  /-- `site.fn.instrs[site.pc]` is `ecall` -/
  get : site.fn.instrs[site.pc]? = some spec.target.kit.trap
  /-- `pc` points to `site.pc` -/
  pcAt : site.state.pc = site.fn.addr site.pc
  /-- the machine is still running -/
  running : site.state.exitStatus = none
  /-- `a7` and `a0..a5` hold `vals` as `trapReady` specifies -/
  ready : spec.target.trapReady site.state vals
  /-- the syscall specification produces `outcome` -/
  performed :
    (spec.target.syscalls site.fn.env).perform (spec.target.oracle site.fn.env)
        (spec.target.world site.state) (spec.target.mem site.state) vals =
      some outcome

/-- Non-exiting continuation postcondition of `trap_step` after running `trapPost`. This is
proof-only evidence. -/
public structure TrapContinueOut {spec : TargetSpec} (site : AtSite spec)
    (outcome : CallOutcome spec.xlen) (next final : MachState spec.xlen) : Prop where
  /-- the post-syscall state remains running -/
  nextRunning : spec.target.exitStatus next = none
  /-- `pc` advances to `site.fn.addr (site.pc + 1)` -/
  nextPc : spec.target.pc next = site.fn.addr (site.pc + 1)
  /-- `trapPost` runs straight from `next` to `final` -/
  straight : spec.target.Straight spec.target.kit.trapPost next final
  /-- `resultScratch` holds the syscall result word -/
  result : spec.target.regs final spec.target.kit.resultScratch = outcome.results.head?
  /-- every register outside `saveOrder` and `scratch` keeps its value -/
  kept :
    ∀ r,
      r ∉ spec.target.kit.saveOrder →
        r ∉ spec.target.kit.conv.scratch → spec.target.regs final r = spec.target.regs site.state r
  /-- every defined register stays defined -/
  defRegs : ∀ r, (spec.target.regs site.state r).isSome → (spec.target.regs final r).isSome
  /-- memory equals `outcome.mem` -/
  mem : spec.target.mem final = outcome.mem
  /-- no byte is undefined -/
  defined : ∀ a, spec.target.undef final a = false
  /-- world events equal `outcome.world` -/
  world : spec.target.world final = outcome.world
  /-- the process remains running -/
  running : spec.target.exitStatus final = none

/-- Postcondition of stepping an `ecall` instruction at `site`. This is proof-only evidence. -/
public structure TrapStepOut {spec : TargetSpec} (site : AtSite spec)
    (vals : List (BitVec spec.xlen)) (outcome : CallOutcome spec.xlen)
    (next : MachState spec.xlen) : Prop where
  /-- the machine steps from `site.state` to `next` -/
  stepped : spec.target.step site.fn.env site.state = some next
  /-- `sp` is unchanged -/
  sp : spec.target.regs next spec.target.sp = spec.target.regs site.state spec.target.sp
  /-- world events equal `outcome.world` -/
  world : spec.target.world next = outcome.world
  /-- an exiting syscall ends the process -/
  exits : linuxSyscallExits (vals.headD 0).toNat = true → (spec.target.exitStatus next).isSome
  /-- a non-exiting syscall advances `pc` and runs `trapPost` with `TrapContinueOut` -/
  continues :
    linuxSyscallExits (vals.headD 0).toNat = false →
      ∃ final, TrapContinueOut site outcome next final

/-- `TrapContinueOut` unpacks into the post-`trapPost` conjunction required by
`SelTarget.Patterns.trap_step`. -/
public theorem TrapContinueOut.toPost {spec : TargetSpec} {site : AtSite spec}
    {outcome : CallOutcome spec.xlen} {next final : MachState spec.xlen}
    (cont : TrapContinueOut site outcome next final) :
    spec.target.Straight spec.target.kit.trapPost next final ∧
      spec.target.regs final spec.target.kit.resultScratch = outcome.results.head? ∧
      (∀ r,
        r ∉ spec.target.kit.saveOrder →
          r ∉ spec.target.kit.conv.scratch →
          spec.target.regs final r = spec.target.regs site.state r) ∧
      (∀ r, (spec.target.regs site.state r).isSome → (spec.target.regs final r).isSome) ∧
      spec.target.mem final = outcome.mem ∧
      (∀ a, spec.target.undef final a = false) ∧
      spec.target.world final = outcome.world ∧ spec.target.exitStatus final = none :=
  ⟨cont.straight, cont.result, cont.kept, cont.defRegs, cont.mem, cont.defined, cont.world,
    cont.running⟩

/-- Helper proving `TrapContinueOut` for the `addi t5, a0, 0` instruction in `trapPost` after a
non-exiting system call. -/
private theorem trap_continue_out {spec : TargetSpec} {site : AtSite spec}
    {outcome : CallOutcome spec.xlen} {exitStatus : Option Nat}
    (hres : outcome.results = [outcome.results.headD 0]) (hexit : exitStatus = none) :
    ∃ final,
      TrapContinueOut site outcome
        { site.state.setReg .a0
            (outcome.results.headD 0) with
          pc := site.fn.addr (site.pc + 1)
          mem := outcome.mem
          world := outcome.world
          exitStatus }
        final := by
  let next : MachState spec.xlen :=
    { site.state.setReg .a0
        (outcome.results.headD 0) with
      pc := site.fn.addr (site.pc + 1)
      mem := outcome.mem
      world := outcome.world
      exitStatus }
  refine ⟨next.setReg scratch0 (outcome.results.headD 0), ?_⟩
  refine
    { nextRunning := hexit
      nextPc := rfl
      straight :=
        SelTarget.Straight.cons (t := spec.target) (.imm .addi scratch0 .a0 0) [] next
          (next.setReg scratch0 (outcome.results.headD 0))
          (next.setReg scratch0 (outcome.results.headD 0)) rfl
          (by simp [next, execBasic, MachState.get, MachState.setReg, ImmOp.eval, scratch0])
          (by simp [TargetSpec.target, scratch0, MachState.get, MachState.setReg]) (.nil _)
      result := by
        rw [hres]
        simp [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get, MachState.setReg,
          List.headD]
      kept := fun (r : Reg) hsave hscratch => by
        have hneT5 : r ≠ .t5 := by
          rintro rfl
          exact hscratch (by decide : Reg.t5 ∈ regConv.scratch)
        have hneA0 : r ≠ .a0 := by
          rintro rfl
          exact hsave (by decide : Reg.a0 ∈ saveOrder)
        simp [next, TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get,
          MachState.setReg, hneT5, hneA0]
      defRegs := fun (r : Reg) hr => by
        simp only [next, TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get,
          MachState.setReg] at hr ⊢
        by_cases h0 : r = .zero <;> by_cases h1 : r = .t5 <;> by_cases h2 : r = .a0 <;>
          simp [h0, h1, h2] at hr ⊢ <;>
          exact hr
      mem := by simp [next]
      defined := fun _ => rfl
      world := by simp [next]
      running := by simp [next, hexit] }

/-- At `ecall`, the machine performs the Linux system call and runs `trapPost` when the call does
not exit. -/
public theorem trap_step {spec : TargetSpec} (ls : LawsSpec spec) {site : AtSite spec}
    {vals : List (BitVec spec.xlen)} {outcome : CallOutcome spec.xlen}
    (req : TrapStepReq site vals outcome) : ∃ next, TrapStepOut site vals outcome next := by
  have hxEq : spec.xlen = 32 ∨ spec.xlen = 64 := spec.xlen_eq
  obtain ⟨number, rest, hTail⟩ :=
    SyscallAbi.ready_of ⟨syscallAbi, site.state.get, vals⟩
      ⟨rfl, rfl, by rcases hxEq with hx | hx <;> rw [hx] <;> decide⟩ req.ready
  cases hTail.1
  have hsys :=
    SyscallAbi.perform_ready (call :=
      ⟨syscallAbi, site.fn.env.syscalls, site.fn.env.oracle,
        { regs := site.state.get, mem := site.state.mem, world := site.state.world }⟩)
      (inv := ⟨number, rest, outcome⟩) hTail.2 req.performed
  have hstep :=
    (fixedIsa ls).step_single (mkIsaAt (instr := .ecall) req.placed req.running req.pcAt req.get)
      rfl rfl rfl
  simp only [exec, execPlain, hsys, FixedIsa.Code.addr, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def] at hstep
  refine
    ⟨_, {
        stepped := hstep
        sp := by simp [TargetSpec.target, MachState.get, MachState.setReg]
        world := rfl
        exits := fun hexit => by
          simp at *
          simp [hexit]
        continues := fun hexit => by
          have hexitNone :
            (if linuxSyscallExits number.toNat = true then some ((rest.headD 0).toNat % 256)
              else none) =
              none := by
            simp at hexit
            simp [hexit]
          exact
            trap_continue_out
              (perform_results (c :=
                ⟨spec.target.syscalls site.fn.env, spec.target.oracle site.fn.env,
                  spec.target.world site.state, spec.target.mem site.state, number :: rest⟩)
                req.performed)
              hexitNone }⟩

end Millipede.RV
