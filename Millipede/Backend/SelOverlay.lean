module

public import Millipede.Backend.SelCompose
public import Millipede.Backend.SelCount

/-!
# Target overlays for instruction selection

`SelTarget.Overlay` builds a derived `SelTarget` that pairs a base target's environment with extra
state, restricts `executable` by an additional guard predicate, and overrides `step` with a
transition that agrees with the base machine on every guarded code range.

The module proves the target-lifting equivalences once for every overlay: `placed_toBase`,
`placed_step_eq`, `labelIndex_eq`, `stepCode_map`, `writes_iff`, `straight_iff`, `runsIn_iff`,
`codeStepsIn_iff`, `inBody_eq`, `locOk_eq`, `operandOk_eq`, `dstOk_eq`, `spotValue_eq`,
`srcValue_eq`, `patDone_eq`, `codeStep`, `oneStep`, `laws`, `patterns`, and `selectCorrectWithin`.
-/

namespace Millipede.Backend

namespace SelTarget

/-- Step-overriding overlay on a base selection target `base`, pairing `base.Env` with extra
environment data, restricting `executable` by an additional guard, and overriding `step` while
agreeing with `base.step` on guarded code ranges. This is a mix of data and proof-only evidence. -/
public structure Overlay (base : SelTarget) where
  /-- extra environment state paired with `base.Env` -/
  Extra : Type
  /-- additional fetchability predicate required on every executable code range -/
  guard : Extra → Nat → Nat → Bool
  /-- overlaid machine step function -/
  step : base.Env → Extra → base.State → Option base.State
  /-- `step` agrees with `base.step` whenever `pc` lies inside a guarded code range -/
  step_eq_on_guard :
    ∀ env extra state addr count,
      guard extra addr count = true →
        addr ≤ (base.pc state).toNat →
        (base.pc state).toNat < addr + count → step env extra state = base.step env state
  /-- every overlaid step preserves memory regions and read-only bytes -/
  step_kept :
    ∀ env extra state next,
      step env extra state = some next → MemKept (base.mem state) (base.mem next)
  /-- every non-label instruction in assembled and patched code starts before `bytes.length` -/
  nonLabel_offset_lt :
    ∀ placement instrs asm bytes pc instr,
      base.assemble instrs = .ok asm →
        base.patch placement asm = some bytes →
        instrs[pc]? = some instr →
        (∀ l, base.ctl instr ≠ .label l) → asm.offsets.getD pc 0 < bytes.length
  /-- every label instruction occupies zero bytes in the assembled offset table -/
  label_offset_eq :
    ∀ instrs asm pc instr l,
      base.assemble instrs = .ok asm →
        instrs[pc]? = some instr →
        base.ctl instr = .label l → asm.offsets.getD (pc + 1) 0 = asm.offsets.getD pc 0
  /-- every `stepCode` transition of `base` runs in at most one machine step on placed code -/
  base_codeStep :
    ∀ env placement instrs asm state pc (next : base.CodeStep),
      base.Placed env placement instrs asm (base.mem state) →
        base.exitStatus state = none →
        base.pc state = codeAddr placement asm pc base.wordBits →
        base.stepCode instrs pc state = some next →
        base.RunsToIn env state
          (base.withPc next.state (codeAddr placement asm next.pc base.wordBits)) 1

namespace Overlay

-- The base selection target shared by every overlay theorem.
variable {base : SelTarget}

/-- Selection target obtained by applying overlay `ov` to `base`. -/
@[expose]
public def target (ov : Overlay base) : SelTarget :=
  { base with
    Env := base.Env × ov.Extra
    oracle := fun env => base.oracle env.1
    syscalls := fun env => base.syscalls env.1
    executable := fun env addr count =>
      base.executable env.1 addr count && ov.guard env.2 addr count
    cCall := fun env addr => base.cCall env.1 addr
    cHiddenAt := fun env addr => base.cHiddenAt env.1 addr
    step := fun env state => ov.step env.1 env.2 state }

-- The overlay shared by every lifting theorem in this namespace.
variable (ov : Overlay base)

/-! ## Placed code and step agreement -/

/-- Assembled code placement paired with an overlaid execution environment. This is data. -/
public structure PlacedCode where
  /-- overlaid execution environment -/
  env : ov.target.Env
  /-- placement of the code in memory -/
  placement : Placement
  /-- instruction list of the placed code -/
  instrs : List base.Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut

/-- Evidence extracted from `ov.target.Placed` giving `base.Placed` and a guarded patched code
slice. This is proof-only evidence. -/
public structure PlacedBase (code : ov.PlacedCode) (mem : Memory) (bytes : List UInt8) : Prop where
  /-- the code is placed under `base` -/
  basePlaced : base.Placed code.env.1 code.placement code.instrs code.asm mem
  /-- patching `asm` for `placement` yields `bytes` -/
  patched : base.patch code.placement code.asm = some bytes
  /-- the patched code slice belongs to `placement.code` -/
  piece : { base := code.placement.codeBase, bytes := bytes } ∈ code.placement.code
  /-- the patched code range satisfies the overlay guard -/
  guarded : ov.guard code.env.2 code.placement.codeBase bytes.length = true

/-- Placed code on `ov.target` projects to placed code on `base` over a guarded byte range. -/
public theorem placed_toBase {code : ov.PlacedCode} {mem : Memory}
    (placed : ov.target.Placed code.env code.placement code.instrs code.asm mem) :
    ∃ bytes, ov.PlacedBase code mem bytes := by
  rcases placed.placed with ⟨bytes, hpatch, hmem⟩
  have hfetch := (placed.codeIn _ hmem).fetchable
  simp only [target, Bool.and_eq_true] at hfetch
  refine ⟨bytes, ?_, hpatch, hmem, hfetch.2⟩
  refine ⟨placed.assembled, placed.aligned, ⟨bytes, hpatch, hmem⟩, fun piece hp => ?_⟩
  have hcp := placed.codeIn piece hp
  exact ⟨hcp.bytesAt, (Bool.and_eq_true _ _ |>.mp hcp.fetchable).1, hcp.readOnly, hcp.noWrap⟩

/-- Placed-code instruction site for comparing `ov.step` with `base.step`. This is data. -/
public structure StepSite where
  /-- overlaid execution environment -/
  env : ov.target.Env
  /-- placement of the code in memory -/
  placement : Placement
  /-- instruction list of the placed code -/
  instrs : List base.Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : base.State
  /-- instruction index in `instrs` -/
  pc : Nat
  /-- instruction at index `pc` -/
  instr : base.Instr

/-- Preconditions for `placed_step_eq` at a non-label instruction in placed code. This is
proof-only evidence. -/
public structure NonLabelAt (site : ov.StepSite) : Prop where
  /-- the code is placed in `site.state`'s memory under `ov.target` -/
  placed : ov.target.Placed site.env site.placement site.instrs site.asm (base.mem site.state)
  /-- `site.instr` sits at index `site.pc` -/
  instrAt : site.instrs[site.pc]? = some site.instr
  /-- `site.instr` is not a label pseudo-instruction -/
  notLabel : ∀ l, base.ctl site.instr ≠ .label l
  /-- the program counter points at instruction `site.pc` -/
  pcAt : base.pc site.state = codeAddr site.placement site.asm site.pc base.wordBits

/-- Witness that `site`'s code is placed on `base` and `ov.step` equals `base.step` at
`site.state`. This is proof-only evidence. -/
public structure StepEq (site : ov.StepSite) : Prop where
  /-- the code is placed in `site.state`'s memory under `base` -/
  basePlaced : base.Placed site.env.1 site.placement site.instrs site.asm (base.mem site.state)
  /-- overlaid and base single-step transitions agree at `site.state` -/
  stepEq : ov.step site.env.1 site.env.2 site.state = base.step site.env.1 site.state

/-- At any non-label instruction in placed `ov.target` code, the code is placed on `base` and
`ov.step` agrees with `base.step`. -/
public theorem placed_step_eq {site : ov.StepSite} (at_ : ov.NonLabelAt site) : ov.StepEq site := by
  obtain ⟨bytes, baseOut⟩ :=
    ov.placed_toBase (code := ⟨site.env, site.placement, site.instrs, site.asm⟩) at_.placed
  have hnoWrap : site.placement.codeBase + bytes.length < 2 ^ base.wordBits :=
    (at_.placed.codeIn _ baseOut.piece).noWrap
  have hlt :=
    ov.nonLabel_offset_lt site.placement site.instrs site.asm bytes site.pc site.instr
      at_.placed.assembled baseOut.patched at_.instrAt at_.notLabel
  have hpcNat :
    (base.pc site.state).toNat = site.placement.codeBase + site.asm.offsets.getD site.pc 0 := by
    rw [at_.pcAt, codeAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨baseOut.basePlaced, ?_⟩
  exact
    ov.step_eq_on_guard site.env.1 site.env.2 site.state site.placement.codeBase bytes.length
      baseOut.guarded
      (by
        rw [hpcNat]
        omega)
      (by
        rw [hpcNat]
        omega)

/-! ## Target predicate equalities and lifting -/

/-- `ov.target.labelIndex` agrees with `base.labelIndex`. -/
public theorem labelIndex_eq : ov.target.labelIndex = base.labelIndex := by
  funext code l
  simp only [SelTarget.labelIndex]
  congr 1
  funext instr
  dsimp only [target]
  cases base.ctl instr <;> rfl

/-- Mapping `ov.target.CodeStep` to `base.CodeStep` turns `ov.target.stepCode` into
`base.stepCode`. -/
public theorem stepCode_map (instrs : List base.Instr) (pc : Nat) (state : base.State) :
    Option.map (fun step => ({ pc := step.pc, state := step.state } : base.CodeStep))
        (ov.target.stepCode instrs pc state) =
      base.stepCode instrs pc state := by
  unfold SelTarget.stepCode
  cases hget : instrs[pc]? with
  | none =>
    erw [hget]
    rfl
  | some instr =>
    erw [hget]
    rw [ov.labelIndex_eq]
    dsimp only [target]
    cases base.ctl instr with
    | plain =>
      dsimp only
      cases base.exec state instr <;> rfl
    | label l => rfl
    | jump l =>
      dsimp only
      cases base.labelIndex instrs l <;> rfl
    | branch holds l =>
      dsimp only
      cases holds state with
      | none => rfl
      | some taken =>
        cases taken with
        | false => rfl
        | true => cases base.labelIndex instrs l <;> rfl
    | stop => rfl

/-- An `ov.target.stepCode` transition projects to a `base.stepCode` transition. -/
public theorem stepCode_toBase {instrs : List base.Instr} {pc : Nat} {state : base.State}
    {next : ov.target.CodeStep} (stepped : ov.target.stepCode instrs pc state = some next) :
    base.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← ov.stepCode_map, stepped]
  rfl

/-- A `base.stepCode` transition lifts to an `ov.target.stepCode` transition. -/
public theorem stepCode_ofBase {instrs : List base.Instr} {pc : Nat} {state : base.State}
    {next : base.CodeStep} (stepped : base.stepCode instrs pc state = some next) :
    ov.target.stepCode instrs pc state = some ⟨next.pc, next.state⟩ := by
  rw [← ov.stepCode_map] at stepped
  cases hstep : ov.target.stepCode instrs pc state with
  | none => simp [hstep] at stepped
  | some stepRes =>
    rw [hstep] at stepped
    simp only [Option.map_some, Option.some.injEq] at stepped
    cases stepRes
    cases next
    cases stepped
    rfl

/-- `ov.target.RegWrites` equals `base.RegWrites`. -/
public theorem regWrites_eq : ov.target.RegWrites = base.RegWrites := by
  funext regs state next
  exact
    propext
      ⟨fun h => ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, fun h =>
        ⟨h.regs, h.defRegs, h.world, h.exitStatus⟩⟩

/-- `ov.target.Writes` equals `base.Writes`. -/
public theorem writes_eq : ov.target.Writes = base.Writes := by
  funext regs words state next
  exact
    propext
      ⟨fun h => ⟨⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, h.bytes, h.regions, h.defined⟩,
        fun h => ⟨⟨h.regs, h.defRegs, h.world, h.exitStatus⟩, h.bytes, h.regions, h.defined⟩⟩

/-- `ov.target.Writes` holds if and only if `base.Writes` holds. -/
public theorem writes_iff {regs : List base.Reg} {words : List Nat} {state next : base.State} :
    ov.target.Writes regs words state next ↔ base.Writes regs words state next := by
  rw [ov.writes_eq]

/-- Straight-line runs lift from `base` to `ov.target`. -/
public theorem straight_lift :
    ∀ {code : List base.Instr} {state next : base.State},
      base.Straight code state next → ov.target.Straight code state next
  | _, _, _, .nil state => @SelTarget.Straight.nil ov.target state
  | _, _, _, .cons instr rest state mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons ov.target instr rest state mid final hctl hexec hsp
      (straight_lift hrest)

/-- Straight-line runs lower from `ov.target` to `base`. -/
public theorem straight_lower :
    ∀ {code : List base.Instr} {state next : base.State},
      ov.target.Straight code state next → base.Straight code state next
  | _, _, _, .nil state => @SelTarget.Straight.nil base state
  | _, _, _, .cons instr rest state mid final hctl hexec hsp hrest =>
    @SelTarget.Straight.cons base instr rest state mid final hctl hexec hsp (straight_lower hrest)

/-- `ov.target.Straight` equals `base.Straight`. -/
public theorem straight_eq : ov.target.Straight = base.Straight := by
  funext code state next
  exact propext ⟨ov.straight_lower, ov.straight_lift⟩

/-- `ov.target.Straight` holds if and only if `base.Straight` holds. -/
public theorem straight_iff {code : List base.Instr} {state next : base.State} :
    ov.target.Straight code state next ↔ base.Straight code state next := by rw [ov.straight_eq]

/-- Bounded-stack non-jumping runs lift from `base` to `ov.target`. -/
public theorem runsIn_lift :
    ∀ {low high : Nat} {code : List base.Instr} {state next : base.State},
      base.RunsIn low high code state next → ov.target.RunsIn low high code state next
  | _, _, _, _, _, .nil state hsp => @SelTarget.RunsIn.nil ov.target _ _ state hsp
  | _, _, _, _, _, .cons instr rest state mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons ov.target _ _ instr rest state mid final hsp hctl hexec
      (runsIn_lift hrest)

/-- Bounded-stack non-jumping runs lower from `ov.target` to `base`. -/
public theorem runsIn_lower :
    ∀ {low high : Nat} {code : List base.Instr} {state next : base.State},
      ov.target.RunsIn low high code state next → base.RunsIn low high code state next
  | _, _, _, _, _, .nil state hsp => @SelTarget.RunsIn.nil base _ _ state hsp
  | _, _, _, _, _, .cons instr rest state mid final hsp hctl hexec hrest =>
    @SelTarget.RunsIn.cons base _ _ instr rest state mid final hsp hctl hexec (runsIn_lower hrest)

/-- `ov.target.RunsIn` equals `base.RunsIn`. -/
public theorem runsIn_eq : ov.target.RunsIn = base.RunsIn := by
  funext low high code state next
  exact propext ⟨ov.runsIn_lower, ov.runsIn_lift⟩

/-- `ov.target.RunsIn` holds if and only if `base.RunsIn` holds. -/
public theorem runsIn_iff {low high : Nat} {code : List base.Instr} {state next : base.State} :
    ov.target.RunsIn low high code state next ↔ base.RunsIn low high code state next := by
  rw [ov.runsIn_eq]

/-- Bounded-stack `CodeStepsIn` runs lift from `base` to `ov.target`. -/
public theorem codeStepsIn_lift :
    ∀ {code : List base.Instr} {low high steps pc : Nat} {state : base.State} {pc' : Nat}
      {state' : base.State},
      base.CodeStepsIn code low high steps pc state pc' state' →
        ov.target.CodeStepsIn code low high steps pc state pc' state'
  | _, _, _, _, _, _, _, _, .refl pc state => @SelTarget.CodeStepsIn.refl ov.target _ _ _ pc state
  | _, _, _, _, _, _, _, _, .step steps pc state next pc' state' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step ov.target _ _ _ steps pc state ⟨next.pc, next.state⟩ pc' state' hsp
      (ov.stepCode_ofBase hstep) (codeStepsIn_lift hrest)

/-- Bounded-stack `CodeStepsIn` runs lower from `ov.target` to `base`. -/
public theorem codeStepsIn_lower :
    ∀ {code : List base.Instr} {low high steps pc : Nat} {state : base.State} {pc' : Nat}
      {state' : base.State},
      ov.target.CodeStepsIn code low high steps pc state pc' state' →
        base.CodeStepsIn code low high steps pc state pc' state'
  | _, _, _, _, _, _, _, _, .refl pc state => @SelTarget.CodeStepsIn.refl base _ _ _ pc state
  | _, _, _, _, _, _, _, _, .step steps pc state next pc' state' hsp hstep hrest =>
    @SelTarget.CodeStepsIn.step base _ _ _ steps pc state ⟨next.pc, next.state⟩ pc' state' hsp
      (ov.stepCode_toBase hstep) (codeStepsIn_lower hrest)

/-- `ov.target.CodeStepsIn` equals `base.CodeStepsIn`. -/
public theorem codeStepsIn_eq : ov.target.CodeStepsIn = base.CodeStepsIn := by
  funext code low high steps pc state pc' state'
  exact propext ⟨ov.codeStepsIn_lower, ov.codeStepsIn_lift⟩

/-- `ov.target.InBody` equals `base.InBody`. -/
public theorem inBody_eq : ov.target.InBody = base.InBody := by
  funext baseSp size state
  exact
    propext
      ⟨fun h => ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩, fun h =>
        ⟨h.sp, h.aligned, h.writable, h.noWrap, h.defined⟩⟩

/-- `ov.target.LocOk` equals `base.LocOk`. -/
public theorem locOk_eq : ov.target.LocOk = base.LocOk := by
  funext frame loc
  cases loc <;> rfl

/-- `ov.target.OperandOk` equals `base.OperandOk`. -/
public theorem operandOk_eq : ov.target.OperandOk = base.OperandOk := by
  funext frame op
  cases op <;> simp [SelTarget.OperandOk, ov.locOk_eq]

/-- `ov.target.DstOk` equals `base.DstOk`. -/
public theorem dstOk_eq : ov.target.DstOk = base.DstOk := by
  funext size dst
  cases dst <;> rfl

/-- `ov.target.spotValue` equals `base.spotValue`. -/
public theorem spotValue_eq : ov.target.spotValue = base.spotValue := by
  funext state spot
  cases spot <;> rfl

/-- `ov.target.srcValue` equals `base.srcValue`. -/
public theorem srcValue_eq : ov.target.srcValue = base.srcValue := by
  funext state src
  cases src <;> simp [SelTarget.srcValue, ov.spotValue_eq] <;> rfl

/-- `ov.target.spotWords` equals `base.spotWords`. -/
public theorem spotWords_eq : ov.target.spotWords = base.spotWords := by
  funext baseSp spot
  cases spot <;> rfl

/-- `ov.target.spotRegs` equals `base.spotRegs`. -/
public theorem spotRegs_eq : ov.target.spotRegs = base.spotRegs := by
  funext spot
  cases spot <;> rfl

/-- `ov.target.PatDone` equals `base.PatDone`. -/
public theorem patDone_eq : ov.target.PatDone = base.PatDone := by
  have hRegOk : ov.target.RegOk = base.RegOk := by
    funext ctx pc dst state next reg
    simp only [SelTarget.RegOk, ov.spotRegs_eq]
    rfl
  have hWordOk : ov.target.WordOk = base.WordOk := by
    funext frame baseSp dst word
    simp only [SelTarget.WordOk, ov.spotWords_eq]
    rfl
  funext ctx pc baseSp dst state next
  simp only [SelTarget.PatDone, ov.writes_eq, hRegOk, hWordOk]
  rfl

/-- `ov.target.KeptHeld` equals `base.KeptHeld`. -/
public theorem keptHeld_eq : ov.target.KeptHeld = base.KeptHeld :=
  rfl

/-- `ov.target.ArgsAt` equals `base.ArgsAt`. -/
public theorem argsAt_eq : ov.target.ArgsAt = base.ArgsAt := by
  funext hiddenResult state top args
  exact propext ⟨fun h => ⟨h.regArgs, h.stackArgs⟩, fun h => ⟨h.regArgs, h.stackArgs⟩⟩

/-- `ov.target.ExitOk` equals `base.ExitOk`. -/
public theorem exitOk_eq : ov.target.ExitOk = base.ExitOk := by
  funext entry sp retAddr need hidden outcome final
  exact
    propext
      ⟨fun h =>
        ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined,
          h.readable, h.writable⟩,
        fun h =>
        ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined,
          h.readable, h.writable⟩⟩

/-! ## Code-step lifting, laws, patterns, and selection correctness -/

/-- Bundled site for lifting one `stepCode` transition across an overlay. This is data. -/
public structure CodeStepSite where
  /-- overlaid execution environment -/
  env : ov.target.Env
  /-- placement of the code in memory -/
  placement : Placement
  /-- instruction list of the placed code -/
  instrs : List base.Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- current machine state -/
  state : base.State
  /-- current instruction index -/
  pc : Nat
  /-- next `stepCode` index and state -/
  next : ov.target.CodeStep

/-- Preconditions for lifting one `stepCode` transition on `ov.target`. This is proof-only
evidence. -/
public structure CodeStepReady (site : ov.CodeStepSite) : Prop where
  /-- the code is placed in `site.state`'s memory under `ov.target` -/
  placed : ov.target.Placed site.env site.placement site.instrs site.asm (base.mem site.state)
  /-- the machine has not exited -/
  running : base.exitStatus site.state = none
  /-- the program counter points at instruction `site.pc` -/
  pcAt : base.pc site.state = codeAddr site.placement site.asm site.pc base.wordBits
  /-- `stepCode` steps from `site.pc` and `site.state` to `site.next` -/
  stepped : ov.target.stepCode site.instrs site.pc site.state = some site.next

/-- Every `stepCode` transition of `ov.target` executes in at most one overlaid machine step. -/
public theorem codeStep (baseLaws : base.Laws) {site : ov.CodeStepSite}
    (ready : ov.CodeStepReady site) :
    ov.target.RunsToIn site.env site.state
      (ov.target.withPc site.next.state
        (codeAddr site.placement site.asm site.next.pc ov.target.wordBits))
      1 := by
  obtain ⟨_, baseOut⟩ :=
    ov.placed_toBase (code := ⟨site.env, site.placement, site.instrs, site.asm⟩) ready.placed
  obtain ⟨steps, hle, hranSp⟩ :=
    ov.base_codeStep site.env.1 site.placement site.instrs site.asm site.state site.pc
      ⟨site.next.pc, site.next.state⟩ baseOut.basePlaced ready.running ready.pcAt
      (ov.stepCode_toBase ready.stepped)
  cases steps with
  | zero => exact ⟨0, Nat.zero_le _, hranSp.1, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ k =>
    obtain rfl : k = 0 := by omega
    have hstep := ready.stepped
    unfold SelTarget.stepCode at hstep
    split at hstep
    · cases hstep
    · rename_i instr hget
      by_cases hl : ∃ l, base.ctl instr = .label l
      · obtain ⟨l, hlabel⟩ := hl
        have hStepEq : site.next = { pc := site.pc + 1, state := site.state } := by
          dsimp only [target] at hstep
          rw [hlabel] at hstep
          exact (Option.some.inj hstep).symm
        have hOffEq :=
          ov.label_offset_eq site.instrs site.asm site.pc instr l ready.placed.assembled hget hlabel
        have hSucc :
          codeAddr site.placement site.asm (site.pc + 1) base.wordBits = base.pc site.state := by
          rw [ready.pcAt]
          simp only [codeAddr, hOffEq]
        refine ⟨0, Nat.zero_le _, ?_, fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
        rw [hStepEq]
        dsimp only [SelTarget.stepN, target]
        rw [hSucc]
        exact congrArg some (baseLaws.withPc_pc site.state).symm
      · have hnotLabel : ∀ l, base.ctl instr ≠ .label l := fun l h => hl ⟨l, h⟩
        have hStepEq :=
          ov.placed_step_eq (site :=
            ⟨site.env, site.placement, site.instrs, site.asm, site.state, site.pc, instr⟩)
            ⟨ready.placed, hget, hnotLabel, ready.pcAt⟩
        refine ⟨1, Nat.le_refl _, ?_, fun m _ hm hreach => ?_⟩
        · simp only [SelTarget.stepN, target] at hranSp ⊢
          change Option.bind (ov.step site.env.1 site.env.2 site.state) some = _
          rw [hStepEq.stepEq]
          exact hranSp.1
        · obtain rfl : m = 0 := by omega
          cases hreach
          rfl

/-- Every plain instruction of `ov.target` advances `pc` by one in at most one overlaid step. -/
public theorem oneStep (baseLaws : base.Laws) : ov.target.OneStep :=
  fun env placement instrs asm state pc instr after placed running pcAt atInstr plain ran =>
  ov.codeStep baseLaws (site := ⟨env, placement, instrs, asm, state, pc, ⟨pc + 1, after⟩⟩)
    { placed
      running
      pcAt
      stepped := SelTarget.stepCode_plain ⟨instr, atInstr, plain, ran⟩ }

/-- Target machine laws lift from `base.Laws` to `ov.target.Laws`. -/
public theorem laws (baseLaws : base.Laws) : ov.target.Laws := by
  have baseCopy := baseLaws
  cases baseCopy
  constructor
  all_goals try assumption
  case step_kept => exact fun env state next stepped => ov.step_kept env.1 env.2 state next stepped
  case assembledRuns =>
    exact fun env placement instrs asm state pc next placed hrun hpc hstep =>
      (ov.codeStep baseLaws (site := ⟨env, placement, instrs, asm, state, pc, next⟩)
            ⟨placed, hrun, hpc, hstep⟩).runsTo
        (by decide)

/-- A stop instruction in placed code lifts a `base.step` postcondition to `ov.target.step`. -/
private theorem lift_stop {post : base.State → Prop} {site : ov.StepSite}
    (hstop : base.ctl site.instr = .stop)
    (at_ :
      ov.target.Placed site.env site.placement site.instrs site.asm (base.mem site.state) ∧
        site.instrs[site.pc]? = some site.instr ∧
        base.pc site.state = codeAddr site.placement site.asm site.pc base.wordBits)
    (baseStep :
      base.Placed site.env.1 site.placement site.instrs site.asm (base.mem site.state) →
        ∃ next, base.step site.env.1 site.state = some next ∧ post next) :
    ∃ next, ov.target.step site.env site.state = some next ∧ post next := by
  have notLabel : ∀ l, base.ctl site.instr ≠ .label l := by
    intro l h
    rw [hstop] at h
    cases h
  have stepEq := ov.placed_step_eq ⟨at_.1, at_.2.1, notLabel, at_.2.2⟩
  obtain ⟨next, stepped, hpost⟩ := baseStep stepEq.basePlaced
  exact ⟨next, stepEq.stepEq.trans stepped, hpost⟩

/-- Pattern soundness lifts from `base.Patterns` to `ov.target.Patterns`. -/
public theorem patterns (baseLaws : base.Laws) (basePatterns : base.Patterns) :
    ov.target.Patterns := by
  have baseCopy := basePatterns
  cases baseCopy
  constructor
  all_goals
    try
      simp only [SelTarget.MoveToRuns, SelTarget.EnterRuns, SelTarget.LeaveRuns,
        SelTarget.SetupRunsFor, ov.inBody_eq, ov.locOk_eq, ov.operandOk_eq, ov.dstOk_eq,
        ov.srcValue_eq, ov.spotValue_eq, ov.spotWords_eq, ov.spotRegs_eq, ov.keptHeld_eq,
        ov.regWrites_eq, ov.writes_eq, ov.straight_eq, ov.runsIn_eq, ov.codeStepsIn_eq,
        ov.patDone_eq, ov.argsAt_eq, ov.exitOk_eq]
    try assumption
  case
    ret_step =>
    intro env place code asm state idx retAddr sp placed atPc pcOk running retOk spOk
    exact
      ov.lift_stop (site := ⟨env, place, code, asm, state, idx, base.kit.ret⟩) baseLaws.ctl_ret
        ⟨placed, atPc, pcOk⟩ fun basePlaced =>
        basePatterns.ret_step env.1 place code asm state idx retAddr sp basePlaced atPc pcOk running
          retOk spOk
  case
    call_step =>
    intro env place code asm state idx sym callee sp placed atPc pcOk running symOk noC spOk aligned
      room writable defined
    exact
      ov.lift_stop (site := ⟨env, place, code, asm, state, idx, base.kit.call sym⟩)
        (baseLaws.ctl_call sym) ⟨placed, atPc, pcOk⟩ fun basePlaced =>
        basePatterns.call_step env.1 place code asm state idx sym callee sp basePlaced atPc pcOk
          running symOk noC spOk aligned room writable defined
  case
    ccall_step =>
    intro env place code asm state idx sym callee sp meaning args linMem hidden out placed atPc pcOk
      running symOk cAt notHid spOk aligned room writable defined kept argsAt view hmeaning
    exact
      ov.lift_stop (site := ⟨env, place, code, asm, state, idx, base.kit.call sym⟩)
        (baseLaws.ctl_call sym) ⟨placed, atPc, pcOk⟩ fun basePlaced =>
        basePatterns.ccall_step env.1 place code asm state idx sym callee sp meaning args linMem
          hidden out basePlaced atPc pcOk running symOk cAt notHid spOk aligned room writable
          defined kept argsAt view hmeaning
  case
    hccall_step =>
    intro env place code asm state idx sym callee sp meaning args linMem hidden out hiddenSome
      placed atPc pcOk running symOk cAt isHid spOk aligned room writable defined kept argsAt view
      hmeaning
    exact
      ov.lift_stop (site := ⟨env, place, code, asm, state, idx, base.kit.call sym⟩)
        (baseLaws.ctl_call sym) ⟨placed, atPc, pcOk⟩ fun basePlaced =>
        basePatterns.hccall_step env.1 place code asm state idx sym callee sp meaning args linMem
          hidden out hiddenSome basePlaced atPc pcOk running symOk cAt isHid spOk aligned room
          writable defined kept argsAt view hmeaning
  case
    trap_step =>
    intro env place code asm state idx vals out placed atPc pcOk running ready defined performed
    exact
      ov.lift_stop (site := ⟨env, place, code, asm, state, idx, base.kit.trap⟩) baseLaws.ctl_trap
        ⟨placed, atPc, pcOk⟩ fun basePlaced =>
        basePatterns.trap_step env.1 place code asm state idx vals out basePlaced atPc pcOk running
          ready defined performed

/-- Instruction selection is correct within step bounds on `ov.target`. -/
public theorem selectCorrectWithin (baseLaws : base.Laws) (basePatterns : base.Patterns) :
    ov.target.SelectCorrectWithin :=
  Backend.select_correct_within ov.target (ov.laws baseLaws) (ov.patterns baseLaws basePatterns)

end Overlay

end SelTarget

end Millipede.Backend
