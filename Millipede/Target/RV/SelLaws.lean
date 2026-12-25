module

public import Millipede.Target.RV.SelPatterns
public import Millipede.Target.RV.RoundTripReloc
public import Millipede.Backend.FixedCCall

/-!
# Shared laws and machine steps of RISC-V selection

`LawsSpec` packages the assembler, encoder/decoder round-trip, and `jal` relocation lemma for a
`TargetSpec W xlen`. `SelLaws` proves `laws`, `ret_step`, `call_step`, `ccall_step`,
`hccall_step`, and `trap_step` once for any `LawsSpec`.
-/

namespace Millipede.RV

open Millipede.Backend

/-- Assembler and encoding laws for a `TargetSpec W xlen`. -/
public structure LawsSpec {W : Type} [Repr W] {xlen : Nat} (spec : TargetSpec W xlen) where
  name : String
  shamt6 : Bool
  loadPat : W → BitVec 32
  storePat : W → BitVec 32
  asm_eq : spec.assemble = assembleWith name shamt6 loadPat storePat
  decode_encodeBytes : ∀ {instr : MachInstr W} {bytes : List UInt8},
    encodeBytesWith shamt6 loadPat storePat instr = some bytes → ∀ rest,
      spec.decodeBytes (bytes ++ rest) = some instr
  jal_field : ∀ {callee site : Nat} {field : List UInt8},
    Linker.relocField { kind := .jal, target := callee, place := site, addend := 0 } true =
      .ok field →
    encodeBytesWith shamt6 loadPat storePat (.jalRel .ra ((callee : Int) - site)) = some field

/-- The fixed-width assembler of a `LawsSpec`. -/
@[expose] public def LawsSpec.fixedAsm {W : Type} [Repr W] {xlen : Nat}
    {spec : TargetSpec W xlen} (ls : LawsSpec spec) (long : Bool) :
    FixedAsm (Instr W) (MachInstr W) :=
  fixedAsmWith ls.name ls.shamt6 ls.loadPat ls.storePat long

/-- Whether a function's branches are long: the assembler's choice for a function of 4 KiB or
more. -/
@[expose] public def asmLong {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) (instrs : List (Instr W)) : Bool :=
  4096 ≤ ((ls.fixedAsm false).offsets instrs 0).getLastD 0

private theorem setReg_withPc {xlen : Nat} (state : MachState xlen) (pc : BitVec xlen) (r : Reg)
    (v : BitVec xlen) :
    ({ state with pc }.setReg r v) = { state.setReg r v with pc } := by
  unfold MachState.setReg; split <;> rfl

/-- An instruction other than `ret` runs alike from any address, and sets the next address to the
one it is given. -/
private theorem execBasic_next {W : Type} (xlen : Nat) (wBytes : W → Nat) (state : MachState xlen)
    (pc next next' : BitVec xlen) (instr : Instr W) (hret : instr ≠ .ret) :
    execBasic xlen wBytes { state with pc } next instr =
      (execBasic xlen wBytes state next' instr).map ({ · with pc := next }) := by
  cases instr <;>
    first
    | exact absurd rfl hret
    | rfl
    | simp only [execBasic, Option.bind_eq_bind, Option.pure_def, Option.map_bind,
        Option.bind_assoc, Option.map_some, Option.bind_some, Function.comp_def, setReg_withPc,
        MachState.store, MachState.addr, MachState.load, MachState.get]

/-- The RISC-V assembler keeps the facts the shared proof of fetching needs, with short branches
or long. -/
public theorem fixedAsm_sound {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) (long : Bool) : (ls.fixedAsm long).Sound where
  encode_length machInstr word h := by
    simp only [LawsSpec.fixedAsm, fixedAsmWith, encodeBytesWith, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; rfl
  machInstrs_size labels instr offset machInstrs h := by
    cases instr <;>
      first
      | (cases h; rfl)
      | cases long <;>
        { dsimp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, bind, Except.bind] at h
          split at h <;> cases h <;> rfl }
  size_mod instr := by
    cases instr <;> simp only [LawsSpec.fixedAsm, fixedAsmWith, instrLength] <;>
      first
      | (cases long <;> rfl)
      | rfl
  reloc instr offset reloc h := by
    cases instr <;> cases h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- An assembled function placed for the target is placed for the shared proof of fetching. -/
public theorem placedFixed {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {env : MachEnv} {placement : Placement} {instrs : List (Instr W)}
    {asm : AsmOut} {mem : Memory}
    (placed : spec.target.Placed env placement instrs asm mem) :
    (ls.fixedAsm (asmLong ls instrs)).Placed env mem placement instrs asm := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed; have hcode := placed.codeIn _ hpiece
  have hasm : (ls.fixedAsm (asmLong ls instrs)).assemble instrs = .ok asm := by
    simpa [TargetSpec.target, ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong] using
      placed.assembled
  exact ⟨hasm, bytes, hpatch, hcode.bytesAt, hcode.fetchable,
    Nat.lt_of_lt_of_le (by simpa [TargetSpec.target_wordBits] using hcode.noWrap)
      (by rcases spec.xlen_eq with rfl | rfl <;> decide),
    placed.aligned⟩

private theorem ofNat_add_ofInt_sub_xlen (xlen base addr tgt : Nat) :
    BitVec.ofNat xlen (base + addr) + BitVec.ofInt xlen ((tgt : Int) - addr) =
      BitVec.ofNat xlen (base + tgt) := by
  have hm : (0 : Int) < (2 ^ xlen : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat.inj
  simp only [Int.ofNat_eq_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
    Int.natCast_add, Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hm))]
  rw [← Int.add_emod]
  congr 1
  omega

private theorem codeAddr_succ_xlen {W : Type} [Repr W] {xlen : Nat}
    {fixed : FixedAsm (Instr W) (MachInstr W)} {instrs : List (Instr W)} {asm : AsmOut}
    (hasm : fixed.assemble instrs = .ok asm) {i : Nat} {instr : Instr W}
    (hget : instrs[i]? = some instr) (placement : Placement) :
    SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen) =
      SelTarget.codeAddr placement asm i (wordBits := xlen) +
        BitVec.ofNat xlen (fixed.size instr) := by
  simp only [SelTarget.codeAddr, FixedAsm.offset_succ hasm hget, BitVec.ofNat_add_ofNat, Nat.add_assoc]

private theorem fetchBytes_ofNat_xlen_eq_64 {xlen : Nat} (hx : xlen = 32 ∨ xlen = 64)
    {env : MachEnv} {mem : Memory} {addr : Nat} (hlt : addr < 2 ^ xlen) :
    env.fetchBytes mem (BitVec.ofNat xlen addr) = env.fetchBytes mem (BitVec.ofNat 64 addr) := by
  rcases hx with rfl | rfl
  · simp [MachEnv.fetchBytes, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64)]
  · rfl

private theorem placed_offset_lt_xlen {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {env : MachEnv} {placement : Placement} {instrs : List (Instr W)}
    {asm : AsmOut} {mem : Memory} (placed : spec.target.Placed env placement instrs asm mem)
    {i : Nat} {instr : Instr W} (hget : instrs[i]? = some instr) :
    placement.codeBase +
        (asm.offsets.getD i 0 + (ls.fixedAsm (asmLong ls instrs)).size instr) < 2 ^ xlen := by
  obtain ⟨bytes, hpatch, hpiece⟩ := placed.placed
  have hcode := placed.codeIn _ hpiece
  have hnoWrap : placement.codeBase + bytes.length < 2 ^ xlen := by simpa using hcode.noWrap
  have hsound := fixedAsm_sound ls (asmLong ls instrs)
  have hasm0 : (ls.fixedAsm (asmLong ls instrs)).assemble instrs = .ok asm :=
    (placedFixed ls placed).assembled
  have hplen := (FixedAsm.patched_of_ok hsound hasm0 hpatch).1
  obtain ⟨hoff, -, -, hasm⟩ := FixedAsm.assembled_of_ok hasm0
  obtain ⟨hlen, -⟩ := hasm hsound
  obtain ⟨hi, hget'⟩ := List.getElem?_eq_some_iff.mp hget
  have htake :
      asm.offsets.getD i 0 + (ls.fixedAsm (asmLong ls instrs)).size instr ≤ asm.bytes.length := by
    rw [hoff, FixedAsm.offsets_getD _ instrs 0 i (Nat.le_of_lt hi), Nat.zero_add, hlen]
    have hsplit := List.take_append_drop (i + 1) instrs
    have hsum :
        ((instrs.take (i + 1)).map (ls.fixedAsm (asmLong ls instrs)).size).sum ≤
          (instrs.map (ls.fixedAsm (asmLong ls instrs)).size).sum := by
      have heq := congrArg (fun l => (l.map (ls.fixedAsm (asmLong ls instrs)).size).sum) hsplit
      simp only [List.map_append, List.sum_append] at heq
      omega
    rw [List.take_add_one, hget] at hsum
    simpa using hsum
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (hplen ▸ htake) _) hnoWrap

private theorem placed_lt_xlen {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {env : MachEnv} {placement : Placement} {instrs : List (Instr W)}
    {asm : AsmOut} {mem : Memory} (placed : spec.target.Placed env placement instrs asm mem)
    {i j : Nat} {instr : Instr W} (hget : instrs[i]? = some instr)
    {machInstrs : List (MachInstr W)}
    (hmach :
      (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok machInstrs)
    (hj : j < machInstrs.length) :
    placement.codeBase + (asm.offsets.getD i 0 + 4 * j) < 2 ^ xlen := by
  have hlt := placed_offset_lt_xlen ls placed hget
  have hsize := (fixedAsm_sound ls (asmLong ls instrs)).machInstrs_size
    asm.labels instr (asm.offsets.getD i 0) machInstrs hmach
  have h4 : 4 * (j + 1) ≤ (ls.fixedAsm (asmLong ls instrs)).size instr := by
    rw [← hsize]
    exact Nat.mul_le_mul_left 4 hj
  omega

/-- The machine steps by executing a machine instruction whose encoding it fetches. -/
private theorem step_fetched {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {env : MachEnv} {state : MachState xlen} {word : List UInt8}
    {machInstr : MachInstr W}
    (hrun : state.exitStatus = none) (hfetch : env.fetchBytes state.mem state.pc = some word)
    (henc : encodeBytesWith ls.shamt6 ls.loadPat ls.storePat machInstr = some word) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      exec xlen spec.wBytes spec.wordWidth spec.wordBytes env state
        (state.pc + BitVec.ofNat xlen instrLength) machInstr := by
  simp [step, hrun, fetch, hfetch, List.append_nil _ ▸ ls.decode_encodeBytes henc []]

/-- The index `labelIndex` finds holds the label. -/
private theorem labelIndex_label {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {code : List (Instr W)} {l k : Nat} (h : spec.target.labelIndex code l = some k) :
    code[k]? = some (.label l) := by
  obtain ⟨i, hget, hctl⟩ := SelTarget.labelIndex_ctl h; cases i <;> simp [TargetSpec.target] at hctl
  rwa [hctl] at hget

/-- The machine running at the `j`th machine instruction of instruction `i`, which is `instr`, of a
placed function. This is proof-only evidence. -/
public structure At {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec)
    (env : MachEnv) (placement : Placement) (instrs : List (Instr W)) (asm : AsmOut)
    (state : MachState xlen) (i j : Nat) (instr : Instr W) : Prop where
  placed : (ls.fixedAsm (asmLong ls instrs)).Placed env state.mem placement instrs asm
  running : state.exitStatus = none
  pcAt : state.pc = BitVec.ofNat xlen (placement.codeBase + (asm.offsets.getD i 0 + 4 * j))
  get : instrs[i]? = some instr
  addrLt : placement.codeBase + (asm.offsets.getD i 0 + 4 * j) < 2 ^ xlen

/-- At the `j`th machine instruction of an instruction without a relocation, the machine executes
that machine instruction. -/
public theorem At.step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} {ls : LawsSpec spec}
    {env : MachEnv} {placement : Placement} {instrs : List (Instr W)} {asm : AsmOut}
    {state : MachState xlen} {i j : Nat} {instr : Instr W} {machInstrs : List (MachInstr W)}
    (at_ : At ls env placement instrs asm state i j instr)
    (hmach :
      (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok machInstrs)
    (noReloc : (ls.fixedAsm (asmLong ls instrs)).relocAt instr (asm.offsets.getD i 0) = none)
    (hj : j < machInstrs.length) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      exec xlen spec.wBytes spec.wordWidth spec.wordBytes env state
        (state.pc + BitVec.ofNat xlen instrLength) machInstrs[j] := by
  obtain ⟨_, hmach', hfetch⟩ := at_.placed.fetch_plain (fixedAsm_sound ls _) at_.get noReloc
  cases hmach.symm.trans hmach'; obtain ⟨word, henc, hf⟩ := hfetch j hj
  have hf' : env.fetchBytes state.mem state.pc = some word := by
    rw [at_.pcAt, fetchBytes_ofNat_xlen_eq_64 spec.xlen_eq at_.addrLt]; exact hf
  exact step_fetched ls at_.running hf' henc

private theorem step0 {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec)
    {env placement instrs asm state i instr machInstr}
    (placed : spec.target.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none)
    (hpc : state.pc = SelTarget.codeAddr placement asm i (wordBits := xlen))
    (hget : instrs[i]? = some instr)
    (hmach :
      (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels instr (asm.offsets.getD i 0) =
        .ok [machInstr])
    (noReloc : (ls.fixedAsm (asmLong ls instrs)).relocAt instr (asm.offsets.getD i 0) = none)
    (hsize : (ls.fixedAsm (asmLong ls instrs)).size instr = instrLength) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      exec xlen spec.wBytes spec.wordWidth spec.wordBytes env state
        (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) machInstr := by
  have fixed := placedFixed ls placed
  have hlt := placed_lt_xlen ls placed hget hmach (j := 0) (by simp)
  have at0 : At ls env placement instrs asm state i 0 instr :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget, hlt⟩
  rw [at0.step hmach noReloc (by simp), codeAddr_succ_xlen fixed.assembled hget placement, ← hpc,
    hsize]
  rfl

/-- An inverted condition holds exactly when the condition does not. -/
private theorem Cond.eval_invert (xlen : Nat) (cond : Cond) (lhs rhs : BitVec xlen) :
    Cond.eval xlen cond.invert lhs rhs = !Cond.eval xlen cond lhs rhs := by
  cases cond <;> simp [Cond.invert, Cond.eval, bne, ← decide_not, Nat.not_lt, Nat.not_le]

/-- **A plain instruction takes one step.** -/
public theorem plain_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec)
    {env : MachEnv} {placement : Placement} {instrs : List (Instr W)} {asm : AsmOut}
    {state after : MachState xlen} {pc : Nat} {instr : Instr W}
    (placed : spec.target.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := xlen))
    (hget : instrs[pc]? = some instr) (plain : spec.target.ctl instr = .plain)
    (hafter : spec.target.exec state instr = some after) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      some { after with pc := SelTarget.codeAddr placement asm (pc + 1) (wordBits := xlen) } := by
  rw [TargetSpec.target_exec] at hafter; cases instr
  case label | j | branch | call | ret | ecall =>
    exact absurd plain (by simp [TargetSpec.target])
  all_goals
    rw [step0 ls placed hrun hpc hget rfl rfl (by simp only [LawsSpec.fixedAsm, fixedAsmWith, instrLength])]
    simp only [exec, execPlain]
    rw [execBasic_next xlen spec.wBytes state state.pc _ state.pc _ (by nofun), hafter]
    rfl

/-- **A jump takes one step.** -/
public theorem j_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec)
    {env : MachEnv} {placement : Placement} {instrs : List (Instr W)} {asm : AsmOut}
    {state : MachState xlen} {pc l k : Nat}
    (placed : spec.target.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := xlen))
    (hget : instrs[pc]? = some (.j l)) (hk : spec.target.labelIndex instrs l = some k) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      some { state with pc := SelTarget.codeAddr placement asm k (wordBits := xlen) } := by
  have fixed := placedFixed ls placed
  have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
  have hmach :
      (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels (.j l) (asm.offsets.getD pc 0) =
        .ok [.jalRel .zero ((asm.offsets.getD k 0 : Int) - asm.offsets.getD pc 0)] := by
    simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hoffset]; rfl
  have hlt := placed_lt_xlen ls placed hget hmach (j := 0) (by simp)
  have at0 : At ls env placement instrs asm state pc 0 (.j l) :=
    ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget, hlt⟩
  rw [at0.step hmach rfl (by simp)]
  simp [exec, hpc, SelTarget.codeAddr, ofNat_add_ofInt_sub_xlen, MachState.setReg]

/-- **RISC-V's assembled bytes run as its instructions.** -/
public theorem assembledRuns {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) (env : MachEnv) (placement : Placement) (instrs : List (Instr W))
    (asm : AsmOut) (state : MachState xlen) (pc : Nat) (next : spec.target.CodeStep)
    (placed : spec.target.Placed env placement instrs asm state.mem)
    (hrun : state.exitStatus = none) (hpc : state.pc = SelTarget.codeAddr placement asm pc (wordBits := xlen))
    (hstep : spec.target.stepCode instrs pc state = some next) :
    spec.target.RunsTo env state
      (spec.target.withPc next.state (SelTarget.codeAddr placement asm next.pc (wordBits := xlen))) := by
  unfold SelTarget.stepCode at hstep; split at hstep; · cases hstep
  rename_i instr hget; have fixed := placedFixed ls placed
  cases instr with
  | label l =>
    cases hstep; refine ⟨0, by omega, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
    change some state = some { state with pc := SelTarget.codeAddr placement asm (pc + 1) (wordBits := xlen) }
    simp [codeAddr_succ_xlen fixed.assembled hget, ← hpc, LawsSpec.fixedAsm, fixedAsmWith]
  | j l =>
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (j_step ls placed hrun hpc hget hk)
  | branch cond lhs rhs l =>
    cases hf : findLabelOffset asm.labels l with
    | error =>
      obtain ⟨_, h, -⟩ := fixed.fetch_plain (fixedAsm_sound ls _) hget rfl
      simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hf, bind, Except.bind] at h
    | ok found =>
      obtain ⟨taken, hholds, hstep⟩ := Option.bind_eq_some_iff.mp hstep
      obtain ⟨lv, hl, rv, hr, rfl⟩ :
        ∃ x, state.get lhs = some x ∧ ∃ y, state.get rhs = some y ∧
          Cond.eval xlen cond x y = taken := by
        simpa only [TargetSpec.target, Option.bind_eq_bind, Option.pure_def,
          Option.bind_eq_some_iff, Option.some.injEq] using hholds
      cases htaken : Cond.eval xlen cond lv rv <;> simp only [htaken] at hstep
      · cases hstep; refine SelTarget.runs_one ?_
        cases hlong : asmLong ls instrs <;>
          ( dsimp [TargetSpec.target, SelTarget.withPc]
            have hmach :
                (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels
                    (.branch cond lhs rhs l) (asm.offsets.getD pc 0) =
                  .ok (if asmLong ls instrs then
                    [.branchRel cond.invert lhs rhs (2 * instrLength),
                      .jalRel .zero ((found : Int) - (asm.offsets.getD pc 0 + instrLength))]
                  else
                    [.branchRel cond lhs rhs ((found : Int) - asm.offsets.getD pc 0)]) := by
              simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hlong, hf]; rfl
            have at_ : At ls env placement instrs asm state pc 0 (.branch cond lhs rhs l) :=
              ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget,
                placed_lt_xlen ls placed hget hmach (by simp [hlong])⟩
            rw [at_.step hmach rfl (by simp [hlong]),
              codeAddr_succ_xlen fixed.assembled hget, ← hpc]
            simp [exec, hl, hr, htaken, Cond.eval_invert, hlong, LawsSpec.fixedAsm, fixedAsmWith,
              instrLength])
      · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hstep
        have hoffset := FixedAsm.label_offset fixed.assembled (labelIndex_label hk) rfl
        rw [hf] at hoffset; injection hoffset with hoffset; cases hlong : asmLong ls instrs
        · refine SelTarget.runs_one ?_; dsimp [TargetSpec.target, SelTarget.withPc]
          have hmach :
              (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels
                  (.branch cond lhs rhs l) (asm.offsets.getD pc 0) =
                .ok [.branchRel cond lhs rhs ((found : Int) - asm.offsets.getD pc 0)] := by
            simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hlong, hf]; rfl
          have at_ : At ls env placement instrs asm state pc 0 (.branch cond lhs rhs l) :=
            ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget,
              placed_lt_xlen ls placed hget hmach (by simp)⟩
          rw [at_.step hmach rfl (by simp)]
          simp [exec, hl, hr, htaken, at_.pcAt, SelTarget.codeAddr, ofNat_add_ofInt_sub_xlen,
            hoffset]
        · have hmach :
              (ls.fixedAsm (asmLong ls instrs)).machInstrsAt asm.labels
                  (.branch cond lhs rhs l) (asm.offsets.getD pc 0) =
                .ok [.branchRel cond.invert lhs rhs (2 * instrLength),
                  .jalRel .zero ((found : Int) - (asm.offsets.getD pc 0 + instrLength))] := by
            simp [LawsSpec.fixedAsm, fixedAsmWith, machInstrsAt, hlong, hf]; rfl
          have at_ : At ls env placement instrs asm state pc 0 (.branch cond lhs rhs l) :=
            ⟨fixed, hrun, by simpa [SelTarget.codeAddr] using hpc, hget,
              placed_lt_xlen ls placed hget hmach (by simp)⟩
          let mid := { state with pc := state.pc + BitVec.ofNat xlen instrLength }
          have at1 : At ls env placement instrs asm mid pc 1 _ :=
            ⟨fixed, hrun, by
              simp [mid, at_.pcAt, instrLength, BitVec.ofNat_add_ofNat, Nat.add_assoc], hget,
              placed_lt_xlen ls placed hget hmach (by simp)⟩
          refine SelTarget.runs_two (middle := mid) ?_ rfl ?_
          · change step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state = _
            rw [at_.step hmach rfl (by simp)]
            simp [exec, hl, hr, htaken, Cond.eval_invert]; rfl
          · change step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env mid =
              some { state with pc := SelTarget.codeAddr placement asm k (wordBits := xlen) }
            rw [at1.step hmach rfl (by simp), List.getElem_cons_succ, List.getElem_cons_zero]
            simp only [exec]; rw [at1.pcAt]
            simp only [mid, SelTarget.codeAddr, instrLength, hoffset, MachState.setReg,
              Nat.mul_one, List.getD_eq_getElem?_getD]
            simpa [Int.natCast_add] using
              ofNat_add_ofInt_sub_xlen xlen placement.codeBase (asm.offsets[pc]?.getD 0 + 4)
                (asm.offsets[k]?.getD 0)
  | call | ret | ecall => simp [TargetSpec.target] at hstep
  | _ =>
    obtain ⟨after, hafter, rfl⟩ := Option.map_eq_some_iff.mp hstep
    exact SelTarget.runs_one (plain_step ls placed hrun hpc hget rfl hafter)

/-- A plain instruction keeps the world, the exit status, the regions and every byte that may not
be written. -/
public theorem execBasic_kept {W : Type} {xlen : Nat} {wBytes : W → Nat}
    {state after : MachState xlen} {next : BitVec xlen} {instr : Instr W}
    (h : execBasic xlen wBytes state next instr = some after) :
    after.world = state.world ∧
      after.exitStatus = state.exitStatus ∧ SelTarget.MemKept state.mem after.mem := by
  cases instr with
  | label | j | branch | call | ecall => cases h
  | store =>
    simp [execBasic, MachState.store, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, ⟨_, -, _, hs, rfl⟩, rfl⟩ := h
    exact ⟨rfl, rfl, SelTarget.MemKept.of_storeWord hs⟩
  | _ =>
    simp only [execBasic, MachState.load, Option.bind_eq_bind, Option.pure_def] at h
    (repeat (rw [Option.bind_eq_some_iff] at h; obtain ⟨_, -, h⟩ := h))
    cases h
    try (simp only [MachState.setReg]; split)
    all_goals exact ⟨rfl, rfl, ⟨rfl, fun _ _ => rfl⟩⟩

private theorem Reg.ofNum_num (r : Reg) : Reg.ofNum r.num = r := by cases r <;> rfl

private theorem regNum_lt_32 (r : Reg) : r.num < 32 := by cases r <;> decide

private theorem reg_all {p : Reg → Bool} (h : (List.range 32).all (fun i => p (Reg.ofNum i)) = true)
    (r : Reg) : p r = true := by
  rw [← Reg.ofNum_num r]; exact List.all_eq_true.mp h r.num (List.mem_range.mpr (regNum_lt_32 r))

/-- A register outside the reserved and scratch registers is caller-saved or callee-saved, and not
both. -/
private theorem regConv_saved (r : Reg) :
    r ∉ regConv.reserved →
      r ∉ regConv.scratch →
      (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
        ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved) :=
  of_decide_eq_true <|
    reg_all (p := fun r =>
      decide
        (r ∉ regConv.reserved →
          r ∉ regConv.scratch →
          (r ∈ regConv.callerSaved ∨ r ∈ regConv.calleeSaved) ∧
            ¬(r ∈ regConv.callerSaved ∧ r ∈ regConv.calleeSaved)))
      (by decide) r

/-- A call of C is the entry's meaning on the memory, followed by the return. -/
public theorem callC_outcome {W : Type} {xlen : Nat} (wBytes : W → Nat) (wordWidth : W)
    (wordBytes : Nat) {env : MachEnv} {state final : MachState xlen} {entry : CEntry}
    {next : BitVec xlen} (h : callC xlen wBytes wordWidth wordBytes env state entry next = some final) :
    ∃ args outcome,
      cCallMeaning env.oracle entry state.world args state.mem = some outcome ∧
        final =
          state.returned (if entry.hiddenResult then { outcome with results := [] } else outcome)
            next := by
  simp only [callC, bind, Option.bind_eq_some_iff, pure] at h; obtain ⟨_, _, h⟩ := h
  split at h; · cases h
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, _, _, outcome, hcall, rfl⟩ := h; exact ⟨_, outcome, hcall, rfl⟩

/-- **RISC-V's machine and registers obey the laws selection needs.** -/
public theorem laws {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    spec.target.Laws := by
  constructor
  case exec_withPc =>
    exact fun _ _ _ h =>
      execBasic_next xlen spec.wBytes _ _ _ _ _ (by rintro rfl; simp [TargetSpec.target] at h)
  case branch_withPc =>
    intro instr _ _ _ _ h; cases instr <;> simp [TargetSpec.target] at h; rcases h with ⟨rfl, rfl⟩; rfl
  case exec_exitStatus => exact fun _ _ _ h => (execBasic_kept h).2.1
  case exec_kept => exact fun _ _ _ h => (execBasic_kept h).2.2
  case step_kept =>
    intro env (state : MachState xlen) (next : MachState xlen) h
    simp only [TargetSpec.target, step, Option.bind_eq_bind] at h; split at h; · cases h
    obtain ⟨machInstr, -, hexec⟩ := Option.bind_eq_some_iff.mp h
    cases machInstr with
    | plain instr =>
      cases instr <;> simp only [exec, execPlain] at hexec
      case ecall =>
        cases hp :
            syscallAbi.perform env.syscalls env.oracle
              { regs := state.get, mem := state.mem, world := state.world } <;>
          simp [hp] at hexec
        cases hexec; exact SelTarget.MemKept.of_perform hp
      all_goals exact (execBasic_kept hexec).2.2
    | jalRel _ _ =>
      simp only [exec] at hexec; split at hexec
      · obtain ⟨_, _, hc, rfl⟩ := callC_outcome spec.wBytes spec.wordWidth spec.wordBytes hexec
        split <;> exact SelTarget.MemKept.of_cCallMeaning hc
      · cases hexec; exact ⟨by simp, fun _ _ => by simp⟩
    | branchRel =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hexec; obtain ⟨_, -, _, -, rfl⟩ := hexec
      exact SelTarget.MemKept.refl _
  case assembledRuns => exact assembledRuns ls
  case resultScratch_kept => exact .inl rfl
  case offset_zero =>
    exact fun instrs _ h =>
      FixedAsm.offset_zero (by simpa [TargetSpec.target, ls.asm_eq, assembleWith] using h)
  case call_symbol =>
    intro placement instrs asm bytes i sym h hpatch hget
    have hasm : (ls.fixedAsm (asmLong ls instrs)).assemble instrs = .ok asm := by
      simpa [TargetSpec.target, ls.asm_eq, assembleWith, LawsSpec.fixedAsm, asmLong] using h
    exact FixedAsm.reloc_symbol (fixedAsm_sound ls (asmLong ls instrs)) hasm hpatch hget
      (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩) rfl
  case regNum_inj =>
    exact fun r r' h =>
      (Reg.ofNum_num r).symm.trans ((congrArg Reg.ofNum h).trans (Reg.ofNum_num r'))
  case regNum_lt => exact regNum_lt_32
  case saved_ok => exact regConv_saved
  case wordBits_eq => exact spec.xlen_eq
  case frameConv_wordBytes => exact (TargetSpec.target_wordBytes (spec := spec)).symm
  all_goals
    first
    | (intros; rfl)
    | (simp only [TargetSpec.target, TargetSpec.kit, kitWith, movesWith, scratch0, saveOrder,
        frameConvWith, targetWith, regConv]
       exact of_decide_eq_true rfl)

/-! ## The machine steps of selection's patterns -/

/-- An even address keeps its value when bit 0 is cleared. -/
private theorem and_not_one {xlen : Nat} (_hx : 0 < xlen) (addr : BitVec xlen)
    (even : addr.toNat % 2 = 0) : addr &&& ~~~1#xlen = addr := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; rcases i with _ | i
  · simp [BitVec.getLsbD, Nat.testBit, even]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, BitVec.getLsbD_one]; simp

/-- **`ret` returns.** At `ret`, the machine goes to the address in `ra`, which is even, and
changes nothing else. -/
public theorem ret_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    ∀ env placement instrs asm state i retAddr (sp : BitVec xlen),
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[i]? = some spec.target.kit.ret →
        spec.target.pc state = SelTarget.codeAddr placement asm i (wordBits := xlen) →
        spec.target.exitStatus state = none →
        spec.target.retAt state retAddr →
        spec.target.regs state spec.target.sp = some sp →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.pc next = retAddr ∧
            spec.target.regs next spec.target.sp =
              some (sp + BitVec.ofNat xlen spec.target.retBytes) ∧
            (∀ r, r ≠ spec.target.sp → spec.target.regs next r = spec.target.regs state r) ∧
            spec.target.mem next = spec.target.mem state ∧
            spec.target.undef next = spec.target.undef state ∧
            spec.target.world next = spec.target.world state ∧
            spec.target.exitStatus next = none := by
  intro env placement instrs asm state i retAddr sp placed hget hpc hrun hret hsp
  obtain ⟨hra, heven⟩ : state.get .ra = some retAddr ∧ retAddr &&& ~~~1 = retAddr := hret
  refine
    ⟨{ state with pc := retAddr }, ?_, rfl, by simpa [TargetSpec.target, MachState.get] using hsp,
      fun _ _ => rfl, rfl, rfl, rfl, hrun⟩
  change step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state = _
  rw [step0 ls placed hrun hpc hget rfl rfl (by rfl)]
  simp only [exec, execPlain, execBasic, hra, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  rw [show (1 : BitVec xlen) = BitVec.ofNat xlen 1 from rfl] at heven ⊢
  rw [heven]
  rfl

private theorem call_stepped {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec) {env : MachEnv} {placement : Placement} {instrs : List (Instr W)}
    {asm : AsmOut} {state : MachState xlen} {i : Nat} {sym : String} {callee : Nat}
    (placed : spec.target.Placed env placement instrs asm state.mem)
    (hget : instrs[i]? = some (spec.target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i (wordBits := xlen)) (hrun : state.exitStatus = none)
    (hsym : placement.symbolAddr sym = some callee) :
    step xlen spec.wBytes spec.wordWidth spec.wordBytes spec.decodeBytes env state =
      match env.cEntryAt callee (wordBits := xlen) with
      | some entry =>
        callC xlen spec.wBytes spec.wordWidth spec.wordBytes env state entry
          (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen))
      | none =>
        some
          { state.setReg .ra (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) with
            pc := BitVec.ofNat xlen callee } := by
  have fixed := placedFixed ls placed
  obtain ⟨field, ⟨_, haddress, hok⟩, _, hfetch⟩ :=
    fixed.fetch_reloc (fixedAsm_sound ls _) hget (reloc := ⟨asm.offsets.getD i 0, sym, .jal, 0⟩)
      rfl
  rw [hsym, Option.some.injEq] at haddress; subst haddress
  have hnext :
    state.pc + BitVec.ofNat xlen instrLength = SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen) := by
    simp [codeAddr_succ_xlen fixed.assembled hget placement, ← hpc, LawsSpec.fixedAsm,
      fixedAsmWith, TargetSpec.kit, kitWith, instrLength, TargetSpec.target]
  have htarget :
    state.pc + BitVec.ofInt xlen ((callee : Int) - ↑(placement.codeBase + asm.offsets.getD i 0)) =
      BitVec.ofNat xlen callee := by
    simpa [hpc, SelTarget.codeAddr] using
      ofNat_add_ofInt_sub_xlen xlen 0 (placement.codeBase + asm.offsets.getD i 0) callee
  have hlt := placed_offset_lt_xlen ls placed hget
  have hlt_site : placement.codeBase + asm.offsets.getD i 0 < 2 ^ xlen := by
    have hsize : (ls.fixedAsm (asmLong ls instrs)).size (.call sym) = instrLength := rfl
    omega
  have hfetch' : env.fetchBytes state.mem state.pc = some field := by
    rw [hpc]
    dsimp only [SelTarget.codeAddr]
    exact (fetchBytes_ofNat_xlen_eq_64 spec.xlen_eq hlt_site).trans hfetch
  rw [step_fetched ls hrun hfetch' (ls.jal_field hok)]
  simp only [exec, htarget, hnext, MachEnv.cEntryAt_ofNat, ite_true]
  cases env.cEntryAt callee (wordBits := xlen) <;> rfl

/-- **`jal ra` calls.** At a call to an address that is no entry of a C function, the machine
jumps to the symbol's address with the return address in `ra`. -/
public theorem call_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    ∀ env placement instrs asm state i sym callee (sp : BitVec xlen),
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[i]? = some (spec.target.kit.call sym) →
        spec.target.pc state = SelTarget.codeAddr placement asm i (wordBits := xlen) →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = none →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes)
            spec.target.retBytes = true →
        (∀ a, spec.target.undef state a = false) →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.pc next = BitVec.ofNat xlen callee ∧
            spec.target.regs next spec.target.sp =
              some (sp - BitVec.ofNat xlen spec.target.retBytes) ∧
            spec.target.retAt next (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) ∧
            (∀ hiddenResult r,
              r ∈ spec.target.kit.conv.argRegs hiddenResult ∨ r ∈ spec.target.keptRegs →
                spec.target.regs next r = spec.target.regs state r) ∧
            (∀ a,
              inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a = false →
                (spec.target.mem next).bytes a = (spec.target.mem state).bytes a) ∧
            (spec.target.mem next).regions = (spec.target.mem state).regions ∧
            (∀ a, spec.target.undef next a = false) ∧
            spec.target.world next = spec.target.world state ∧
            spec.target.exitStatus next = none := by
  intro env placement instrs asm (state : MachState xlen) i sym callee sp placed hget hpc hrun hsym
    hc hsp _ _ _ _
  have hstep := call_stepped ls placed hget hpc hrun hsym
  have hce : env.cEntryAt callee (wordBits := xlen) = none := by
    simpa [TargetSpec.target, Option.map_eq_none_iff] using hc
  rw [hce] at hstep
  have : placement.codeBase % 4 = 0 := placed.aligned
  have := FixedAsm.offset_mod (fixedAsm_sound ls _) (placedFixed ls placed).assembled (i + 1)
  have hxpos : 0 < xlen := by rcases spec.xlen_eq with rfl | rfl <;> decide
  refine
    ⟨_, hstep, rfl, by simpa [TargetSpec.target, MachState.get, MachState.setReg] using hsp,
      ⟨by simp [MachState.get, MachState.setReg],
        and_not_one hxpos _
          (by
            simp only [SelTarget.codeAddr, BitVec.toNat_ofNat]
            rcases spec.xlen_eq with rfl | rfl <;> omega)⟩,
      fun b (r : Reg) hr => by
      have hne : r ≠ .ra := by
        rintro rfl; change _ ∈ regConv.argRegs b ∨ _ ∈ Reg.s0 :: regConv.calleeSaved at hr
        cases b <;> simp [regConv, RegConv.argRegs] at hr
      simp [TargetSpec.target, MachState.get, MachState.setReg, hne],
      fun _ _ => rfl, rfl, fun _ => rfl, rfl, hrun⟩

private theorem returned_get {xlen : Nat} (state : MachState xlen) (outcome : CallOutcome xlen)
    (next : BitVec xlen) {r : Reg} (kept : r ∉ callerSavedRegs) :
    (state.returned outcome next).get r = state.get r := by
  unfold MachState.returned
  split <;>
    simp [MachState.get, MachState.setReg, MachState.forgetRegs, kept,
      show r ≠ .a0 from fun h => kept (h ▸ by decide),
      show r ≠ .a1 from fun h => kept (h ▸ by decide)]

/-- A call of C leaves the exit status as it was. -/
public theorem returned_exitStatus {xlen : Nat} (state : MachState xlen)
    (outcome : CallOutcome xlen) (next : BitVec xlen) :
    (state.returned outcome next).exitStatus = state.exitStatus := by
  unfold MachState.returned; split <;> simp [MachState.setReg, MachState.forgetRegs]

private theorem returned_results {xlen : Nat} (state : MachState xlen) (outcome : CallOutcome xlen)
    (next : BitVec xlen) (i : Nat) (h : i < outcome.results.length) (h' : i < 2) :
    (state.returned outcome next).get [Reg.a0, .a1][i] = some outcome.results[i] := by
  unfold MachState.returned; split <;> simp [MachState.get, MachState.setReg]
  · rename_i empty; simp [empty] at h
  · rename_i low empty
    obtain rfl : i = 0 := by simp [empty] at h; omega
    simp [empty]
  · rename_i low high rest same; rcases i with _ | _ | i <;> simp [same] <;> omega

private theorem callC_args {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {sp : BitVec xlen} {args : List (BitVec xlen)} {regs : List Reg}
    (hsp : state.get .sp = some sp)
    (regArgs : ∀ i (h : i < regs.length) (h' : i < args.length), state.get regs[i] = some args[i])
    (stackArgs :
      ∀ i (h : i < args.length),
        regs.length ≤ i →
          spec.target.wordAt state sp (spec.wordBytes * (i - regs.length)) = some args[i]) :
    (regs.take args.length).mapM state.get = some (args.take regs.length) ∧
      (List.range (args.length - regs.length)).mapM
          (fun j => state.load spec.wBytes spec.wordWidth .sp (spec.wordBytes * (j : Nat) : Int)) =
        some (args.drop regs.length) := by
  refine
    ⟨mapM_some_iff.mpr
        ⟨by simp [Nat.min_comm], fun j h h' => by
          simpa only [List.getElem_take] using
            regArgs j (by simp at h; omega) (by simp at h'; omega)⟩,
      mapM_some_iff.mpr ⟨by simp, fun j _ h' => ?_⟩⟩
  simp only [List.getElem_range, List.getElem_drop]
  have offset : (spec.wordBytes * (j : Int) % 2 ^ xlen).toNat = spec.wordBytes * j % 2 ^ xlen := by
    rcases spec.xlen_eq with rfl | rfl <;> omega
  simpa [SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef, MachState.load, MachState.addr, hsp,
    spec.wBytes_word, TargetSpec.target_wordBytes, offset, Nat.add_mod_mod] using
    stackArgs (regs.length + j) (by simp at h'; omega) (by omega)

private theorem ccall_step_aux {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen}
    (ls : LawsSpec spec)
    {env placement instrs asm state i sym callee sp meaning args linMem hidden outcome}
    (isHidden : Bool) (placed : spec.target.Placed env placement instrs asm (spec.target.mem state))
    (hget : instrs[i]? = some (spec.target.kit.call sym))
    (hpc : state.pc = SelTarget.codeAddr placement asm i (wordBits := xlen))
    (hrun : state.exitStatus = none) (hsym : placement.symbolAddr sym = some callee)
    (hc : spec.target.cCall env callee = some meaning)
    (hres : spec.target.cHiddenAt env callee = isHidden)
    (hsp : spec.target.regs state spec.target.sp = some sp) (aligned : sp.toNat % 16 = 0)
    (argsAt : spec.target.ArgsAt isHidden state sp args)
    (view :
      MemView linMem (spec.target.mem state)
        (fun a => hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a))
    (hmeaning : meaning (spec.target.world state) args linMem = some outcome) :
    ∃ next,
      spec.target.step env state = some next ∧
        spec.target.ExitOk state (sp - BitVec.ofNat xlen spec.target.retBytes)
          (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) spec.target.retBytes hidden
          (if isHidden then { outcome with results := [] } else outcome) next := by
  obtain ⟨entry, hentry, rfl⟩ :
    ∃ entry, env.cEntryAt callee (wordBits := xlen) = some entry ∧
      cCallMeaning env.oracle entry = meaning := by
    simpa [TargetSpec.target] using hc
  obtain ⟨count, -⟩ := cCallMeaning_arity hmeaning
  obtain ⟨machOut, machine, -⟩ :=
    SelTarget.cCallMeaning_view (hidden := fun a =>
      hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a) view hmeaning
  have regArgsEq : spec.target.kit.conv.argRegs isHidden = cArgRegs := by
    cases isHidden <;> rfl
  obtain ⟨regs, stack⟩ :=
    callC_args (spec := spec) (regs := cArgRegs) hsp (regArgsEq ▸ argsAt.regArgs)
      (fun i h h' => by
        have h'' : (spec.target.kit.conv.argRegs isHidden).length ≤ i := regArgsEq ▸ h'
        have hs := argsAt.stackArgs i h h''
        rw [regArgsEq, TargetSpec.target_wordBytes] at hs
        exact hs)
  let res := if isHidden then { machOut with results := [] } else machOut
  let pc' := SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)
  rw [count] at regs stack
  refine ⟨state.returned res pc', (call_stepped ls placed hget hpc hrun hsym).trans ?_, ?_⟩
  · rw [hentry]
    simp [callC, show (state : MachState xlen).get .sp = some sp from hsp, aligned,
      show entry.hiddenResult = isHidden by simpa [TargetSpec.target, hentry] using hres, res,
      regs, stack, List.take_append_drop]
    have hm :
        Millipede.cCallMeaning env.oracle entry state.world args state.mem = some machOut := by
      simpa [TargetSpec.target_wordBits] using machine
    rw [hm]
    rfl
  · have exitOk := (returned_exitStatus state res pc').trans hrun
    have spOk := (returned_get state res pc' (by decide : Reg.sp ∉ callerSavedRegs)).trans hsp
    have savedOk := fun r hr =>
      returned_get state res pc'
        ((by decide : ∀ r ∈ Reg.s0 :: regConv.calleeSaved, r ∉ callerSavedRegs) r hr)
    cases isHidden
    · exact
        SelTarget.ExitOk.of_cCall spec.target rfl view hmeaning machine rfl exitOk spOk savedOk
          (fun j h h' => returned_results state machOut pc' j h h') rfl rfl fun _ => rfl
    · exact
        SelTarget.ExitOk.of_cCallHidden spec.target rfl view hmeaning machine rfl exitOk spOk
          savedOk rfl rfl fun _ => rfl

/-- **A call of C makes the call in one step, returning as its meaning says.** -/
public theorem ccall_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    ∀ env placement instrs asm state i sym callee (sp : BitVec xlen) meaning args linMem hidden
      outcome,
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[i]? = some (spec.target.kit.call sym) →
        spec.target.pc state = SelTarget.codeAddr placement asm i (wordBits := xlen) →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = some meaning →
        (spec.target.kit.conv.hiddenArgs.isSome → spec.target.cHiddenAt env callee = false) →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes)
            spec.target.retBytes = true →
        (∀ a, spec.target.undef state a = false) →
        (∀ r ∈ spec.target.keptRegs, (spec.target.regs state r).isSome) →
        spec.target.ArgsAt false state sp args →
        MemView linMem (spec.target.mem state)
          (fun a => hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a) →
        meaning (spec.target.world state) args linMem = some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.ExitOk state (sp - BitVec.ofNat xlen spec.target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) spec.target.retBytes hidden outcome next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc hnot hsp aligned _ _ _ _ argsAt
    view hmeaning =>
  ccall_step_aux ls false placed hget hpc hrun hsym hc (hnot rfl) hsp aligned argsAt view hmeaning

/-- **A call of C that returns through a hidden pointer makes the call in one step.** -/
public theorem hccall_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    ∀ env placement instrs asm state i sym callee (sp : BitVec xlen) meaning args linMem hidden
      outcome,
      spec.target.kit.conv.hiddenArgs.isSome →
        spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[i]? = some (spec.target.kit.call sym) →
        spec.target.pc state = SelTarget.codeAddr placement asm i (wordBits := xlen) →
        spec.target.exitStatus state = none →
        placement.symbolAddr sym = some callee →
        spec.target.cCall env callee = some meaning →
        spec.target.cHiddenAt env callee = true →
        spec.target.regs state spec.target.sp = some sp →
        sp.toNat % 16 = 0 →
        spec.target.retBytes ≤ sp.toNat →
        (spec.target.mem state).writable (sp.toNat - spec.target.retBytes)
            spec.target.retBytes = true →
        (∀ a, spec.target.undef state a = false) →
        (∀ r ∈ spec.target.keptRegs, (spec.target.regs state r).isSome) →
        spec.target.ArgsAt true state sp args →
        MemView linMem (spec.target.mem state)
          (fun a => hidden a || inRange (sp.toNat - spec.target.retBytes) spec.target.retBytes a) →
        meaning (spec.target.world state) args linMem = some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.ExitOk state (sp - BitVec.ofNat xlen spec.target.retBytes)
              (SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen)) spec.target.retBytes hidden
              { outcome with results := [] } next :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ placed hget hpc hrun hsym hc isHidden hsp aligned _ _ _ _
    argsAt view hmeaning =>
  ccall_step_aux ls true placed hget hpc hrun hsym hc isHidden hsp aligned argsAt view hmeaning

/-- **`ecall` makes the system call.** -/
public theorem trap_step {W : Type} [Repr W] {xlen : Nat} {spec : TargetSpec W xlen} (ls : LawsSpec spec) :
    ∀ env placement instrs asm state i vals outcome,
      spec.target.Placed env placement instrs asm (spec.target.mem state) →
        instrs[i]? = some spec.target.kit.trap →
        spec.target.pc state = SelTarget.codeAddr placement asm i (wordBits := xlen) →
        spec.target.exitStatus state = none →
        spec.target.trapReady state vals →
        (∀ a, spec.target.undef state a = false) →
        (spec.target.syscalls env).perform (spec.target.oracle env) (spec.target.world state)
            (spec.target.mem state) vals = some outcome →
        ∃ next,
          spec.target.step env state = some next ∧
            spec.target.regs next spec.target.sp = spec.target.regs state spec.target.sp ∧
            spec.target.world next = outcome.world ∧
            (linuxSyscallExits (vals.headD 0).toNat = true → (spec.target.exitStatus next).isSome) ∧
            (linuxSyscallExits (vals.headD 0).toNat = false →
              spec.target.exitStatus next = none ∧
                spec.target.pc next = SelTarget.codeAddr placement asm (i + 1) (wordBits := xlen) ∧
                ∃ final,
                  spec.target.Straight spec.target.kit.trapPost next final ∧
                    spec.target.regs final spec.target.kit.resultScratch = outcome.results.head? ∧
                    (∀ r,
                      r ∉ spec.target.kit.saveOrder →
                        r ∉ spec.target.kit.conv.scratch →
                          spec.target.regs final r = spec.target.regs state r) ∧
                    (∀ r, (spec.target.regs state r).isSome → (spec.target.regs final r).isSome) ∧
                    spec.target.mem final = outcome.mem ∧
                    (∀ a, spec.target.undef final a = false) ∧
                    spec.target.world final = outcome.world ∧
                    spec.target.exitStatus final = none) := by
  intro env placement instrs asm (state : MachState xlen) i vals outcome placed hget hpc hrun
    hready _ hperform
  obtain ⟨number, rest, rfl, ready⟩ :=
    SyscallAbi.ready_of (abi := syscallAbi) (regs := state.get) rfl rfl hready
      (by rcases spec.xlen_eq with rfl | rfl <;> decide)
  have hsys :
    syscallAbi.perform env.syscalls env.oracle
        { regs := state.get, mem := state.mem, world := state.world } =
      _ :=
    SyscallAbi.perform_ready ready hperform
  have hstep :=
    step0 ls placed hrun hpc hget rfl rfl
      (by simp [LawsSpec.fixedAsm, fixedAsmWith, instrLength, TargetSpec.kit, kitWith])
  simp only [exec, execPlain, TargetSpec.kit, kitWith, hsys, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] at hstep
  refine
    ⟨_, hstep, by simp [TargetSpec.target, MachState.get, MachState.setReg], rfl,
      fun hexit => by simp at *; simp [hexit],
      fun hexit =>
        ⟨by simp at hexit; simp [hexit], rfl, _,
          .cons _ _ _ _ _ rfl rfl
            (by simp [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get,
              MachState.setReg])
            (.nil _),
          ?_, fun (r : Reg) hsave hscratch => ?_, fun (r : Reg) hr => ?_, by simp, fun _ => rfl,
          by simp, by simp at hexit; simp [hexit]⟩⟩
  · rw [perform_results hperform]
    simp [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get, MachState.setReg,
      ImmOp.eval, List.headD]
  · simp [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get, MachState.setReg,
      show r ≠ .t5 from fun h => hscratch (h ▸ (by decide : Reg.t5 ∈ regConv.scratch)),
      show r ≠ .a0 from fun h => hsave (h ▸ (by decide : Reg.a0 ∈ saveOrder))]
  · simp only [TargetSpec.target, TargetSpec.kit, kitWith, scratch0, MachState.get, MachState.setReg] at hr ⊢
    by_cases h0 : r = .zero <;> by_cases h1 : r = .t5 <;> by_cases h2 : r = .a0 <;>
      simp [h0, h1, h2] at hr ⊢ <;> exact hr

end Millipede.RV
