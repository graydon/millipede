module

public import Millipede.Link.CoreChain
public import Millipede.Compile.LinTicks

/-!
# The machine steps of a function

`flat_realises_within` bounds the machine steps of the code of a compiled Flat function: when Lin
runs the allocated function in a number of steps that `TickBounded` bounds by the units of cost it
charges, selected code takes at most twice the selected instructions for each of them, and the
steps of the callees it calls, which the potential that `Lin.callBound` checks bounds by the units
of cost, by `Backend.select_correct_within`. `core_realises_within` joins it with
`Lower.statement`, which bounds the units of cost of the Flat run by `Lower.tickBoundAt` at the
call's arguments, so the machine steps of a Core function are bounded by `machineBound` of those.
`Driver.declare_bound` and `Driver.declare_sized` relate the declared cost and the cost in the
sizes of the arguments to `machineBound`.

`TickBounded` is proved from the build's check that every cycle of the allocated code charges
cost, `Lin.tickSpan`, by `tickBounded_of_span`.
-/

namespace Millipede.Link

open Millipede.Lin (Loc)

/-- A Lin function takes few steps for each unit of cost it charges: whenever it returns, it
returns after at most `span` steps before the first unit of cost, between two units, and after the
last. This is a `Prop`. -/
@[expose]
public def TickBounded {R : Type} [DecidableEq R] {wordBits : Nat} (allocated : Lin.Fn R)
    (span : Nat) : Prop :=
  ∀ (setting : Lin.Setting R wordBits) (args : List (Word wordBits)) (mem : Memory) (world : World)
    (out : Lin.Returned wordBits),
    allocated.Runs setting args mem world out →
      ∃ steps,
        steps ≤ (out.cost + 1) * span ∧
          allocated.run setting args mem world steps = some (.returned out)

/-- **The check of the build bounds the steps of a function**: when every cycle of the allocated
code charges cost, a function that returns does so in at most `cost + 1` spans of steps. -/
public theorem tickBounded_of_span {R : Type} [DecidableEq R] {wordBits : Nat}
    {allocated : Lin.Fn R} {span : Nat} (checked : Lin.tickSpan allocated.code = some span) :
    TickBounded (wordBits := wordBits) allocated span :=
  let ⟨_, ranked⟩ := Lin.tickSpan_ranked checked
  fun setting args mem world _out runs =>
  Lin.Fn.runs_bounded ⟨allocated, setting, args, mem, world⟩ ranked runs

/-- The machine steps that a function whose Flat run charges at most `ticks` units of cost may
take: twice the `length` instructions of the selected code for the prologue, plus `(ticks + 1) *
span` steps of Lin each taking at most twice `maxInstrLen` machine steps, and its callees take at
most `calls.entry` and `calls.perTick` for each unit of cost. This is data. -/
@[expose]
public def machineBound (ticks span length maxInstrLen : Nat) (calls : Lin.CallBound) : Nat :=
  2 * length + (ticks + 1) * span * (2 * maxInstrLen) + calls.entry + calls.perTick * ticks

/-- Step counts and bounds of one compiled function execution used to derive `machineBound`. This
is a mix: the numeric fields and `callBound` are data, and the last three fields are proof-only
evidence. -/
public structure MachineStepInputs where
  /-- actual machine steps executed -/
  steps : Nat
  /-- Lin execution steps -/
  linSteps : Nat
  /-- ticks charged during execution -/
  outCost : Nat
  /-- upper bound on ticks charged -/
  ticks : Nat
  /-- maximum Lin steps per tick span -/
  span : Nat
  /-- selected code instruction count -/
  instrLen : Nat
  /-- maximum machine instructions per Lin instruction -/
  maxInstrLen : Nat
  /-- entry potential and per-tick callee budget -/
  callBound : Lin.CallBound
  /-- machine steps bounded by `SelectCorrectWithin` -/
  selBound :
    steps ≤
      2 * instrLen + linSteps * (2 * maxInstrLen) + callBound.entry + callBound.perTick * outCost +
        0 * linSteps
  /-- Lin steps bounded by `Lin.tickSpan` -/
  linBound : linSteps ≤ (outCost + 1) * span
  /-- charged ticks bounded by `ticks` -/
  costBound : outCost ≤ ticks

/-- From `SelectCorrectWithin`'s step bound, `Lin.tickSpan`'s step-per-tick bound, and
`Lin.callBound`'s entry potential, `input.steps` is at most
`machineBound input.ticks input.span input.instrLen input.maxInstrLen input.callBound`. -/
public theorem steps_le_machineBound (input : MachineStepInputs) :
    input.steps ≤
      machineBound input.ticks input.span input.instrLen input.maxInstrLen input.callBound := by
  have hSel := input.selBound
  have hLin := input.linBound
  have hCost := input.costBound
  have hTicks : (input.outCost + 1) * input.span ≤ (input.ticks + 1) * input.span :=
    Nat.mul_le_mul_right _ (by omega)
  have hSteps :
    input.linSteps * (2 * input.maxInstrLen) ≤
      (input.ticks + 1) * input.span * (2 * input.maxInstrLen) :=
    Nat.mul_le_mul_right _ (Nat.le_trans hLin hTicks)
  have hPer : input.callBound.perTick * input.outCost ≤ input.callBound.perTick * input.ticks :=
    Nat.mul_le_mul_left _ hCost
  unfold machineBound
  omega

/-- `machineBound` grows with the selected code's length. -/
public theorem machineBound_mono_length (ticks span : Nat) {length length' : Nat}
    (maxInstrLen : Nat) (calls : Lin.CallBound) (le : length ≤ length') :
    machineBound ticks span length maxInstrLen calls ≤
      machineBound ticks span length' maxInstrLen calls := by
  unfold machineBound
  omega

/-- The meaning a Flat function gives a call as `flatMeaning` says, with the cost the run charges at
most `ticks`. -/
@[expose]
public def flatMeaningWithin (L : LinkTarget) (ctx : Flat.Ctx L.wordBits) (flatFn : Flat.Fn)
    (allocated : Lin.Fn (Lin.Loc L.Reg)) (ticks : Nat) (sp : BitVec L.wordBits) (machMem : Memory)
    (world : World) (args : List (BitVec L.wordBits)) (linMem : Memory)
    (outcome : CallOutcome L.wordBits) : Prop :=
  let frame : Backend.Frame L.Reg := L.frameOf allocated
  let dataAddr : Nat := L.dataAddrAt frame sp
  ∃ (fuel : Nat) (out : Flat.Returned L.wordBits),
    flatFn.run ctx fuel dataAddr world args
          (Backend.withMachineBlock linMem machMem dataAddr frame.dataBytes) =
        .returned out ∧
      out.cost ≤ ticks ∧ outcome = out.outcome

/-- Cost-bounding inputs for a compiled Flat function on a target. It bundles the function,
placement, callee cost table, tick span, and call bound. This is data. -/
private structure FlatCostInput (L : LinkTarget) where
  /-- the Flat function -/
  flatFn : Flat.Fn
  /-- the register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the machine environment -/
  env : L.Env
  /-- the placement of the compiled code -/
  placement : Backend.Placement
  /-- the call environment -/
  calls : CallEnv L.wordBits
  /-- the declared cost of each callee -/
  cost : String → Option Nat
  /-- the tick span checked by `Lin.tickSpan` -/
  span : Nat
  /-- the upper bound on Flat ticks -/
  ticks : Nat
  /-- the upper bound charged to each callee by `Lin.callBound` -/
  callCost : String → Nat
  /-- the call-cost potential bound -/
  callBound : Lin.CallBound
  /-- the resulting instruction bound -/
  bound : Nat

/-- Proof-only premises for `flat_realises_within`. They bundle compilation, callee bounds, tick
span, callee cost dominance, `Lin.callBound`, and the `machineBound` inequality. -/
private structure FlatCostPremises {L : LinkTarget} (input : FlatCostInput L) : Prop where
  /-- the Flat function compiles and is placed -/
  compiled : FlatCompiled input.flatFn input.allocated input.env input.placement
  /-- `input.calls` implements `L.os.serviceCalls` against `input.env`'s syscalls and oracle -/
  impl : ImplementsServices L (L.syscalls input.env) (L.oracle input.env) input.calls
  /-- every callee realises its meaning within `input.cost` -/
  callees :
    L.CalleesWithin input.env input.placement input.calls input.cost
      (Backend.callSyms input.allocated.code) input.allocated.hiddenCalls
  /-- every cycle of the allocated code charges cost within `input.span` -/
  checked : Lin.tickSpan input.allocated.code = some input.span
  /-- each callee's cost is bounded by `input.callCost` -/
  costsLe :
    ∀ sym ∈ Backend.callSyms input.allocated.code,
      ∃ bound, input.cost sym = some bound ∧ bound ≤ input.callCost sym
  /-- `Lin.callBound` succeeds with `input.callBound` -/
  callsChecked : Lin.callBound input.allocated.code input.callCost = some input.callBound
  /-- `machineBound` for any selected instruction list fits in `input.bound` -/
  boundHolds :
    ∀ instrs,
      L.kit.select input.allocated = .ok instrs →
        machineBound input.ticks input.span instrs.length (L.kit.maxInstrLen input.allocated)
            input.callBound ≤
          input.bound

/-- **The machine code of a compiled Flat function realises its Flat meaning in few steps**, when
Lin runs the allocated function in steps bounded by its units of cost and the symbols it calls
realise their meanings each within a cost at most `callCost`. The steps are at most
`machineBound` of the units of cost the Flat run charges, which `Lower.statement` bounds, and of
the bound `Lin.callBound` finds for the callees. -/
private theorem flat_realises_within {L : LinkTarget} (proved : L.Facts) (input : FlatCostInput L)
    (premises : FlatCostPremises input) :
    L.RealisesWithin input.env input.placement.code input.placement.codeBase
      (L.stackNeed input.placement input.allocated) input.allocated.hiddenResult (some input.bound)
      (flatMeaningWithin L
        { env := input.calls, oracle := L.oracle input.env, syscalls := L.syscalls input.env }
        input.flatFn input.allocated input.ticks) := by
  obtain ⟨em⟩ := emittedCode_of premises.compiled
  rintro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined
    ⟨fuel, out, ran, costLe, rfl⟩
  -- Lin returns what Flat returns, under the setting `linMeaning` uses with zero junk words
  let setting : Lin.Setting (Lin.Loc L.Reg) L.wordBits :=
    { oracle := L.oracle input.env, syscalls := L.syscalls input.env, calls := input.calls,
      dataAddr := L.dataAddrAt (L.frameOf input.allocated) sp, junk := fun _ _ => 0,
      clobbered := L.kit.conv.callClobbers }
  have runs :
    Lin.Fn.Runs setting input.allocated args
      (Backend.withMachineBlock linMem (L.mem entry) (L.dataAddrAt (L.frameOf input.allocated) sp)
        (L.frameOf input.allocated).dataBytes)
      (L.world entry) out :=
    flat_allocated_runs proved
      ⟨input.env, input.calls, input.flatFn, input.allocated, sp, L.mem entry, linMem,
        L.world entry, args, fuel, out, premises.impl⟩
      premises.compiled.backend ran
  obtain ⟨linSteps, linLe, linRun⟩ :=
    tickBounded_of_span premises.checked setting args
      (Backend.withMachineBlock linMem (L.mem entry) (L.dataAddrAt (L.frameOf input.allocated) sp)
        (L.frameOf input.allocated).dataBytes)
      (L.world entry) out runs
  have selRun :=
    proved.selectWithin input.allocated em.instrs em.asm input.env input.placement em.bytes
      input.calls input.cost linSteps out.cost em.selected em.assembled em.aligned em.patched
      em.placed premises.callees entry sp retAddr args linMem hidden out.outcome codeIn entryOk view
      defined ⟨fun _ _ => 0, out, linRun, runs.2, rfl, Nat.le_refl _⟩
  obtain ⟨steps, final, selFacts⟩ := selRun
  refine ⟨steps, final, selFacts.1, selFacts.2.1, selFacts.2.2.1, fun b hb => ?_⟩
  obtain rfl : input.bound = b := Option.some.inj hb
  -- the callees cost at most the potential at the entry and `perTick` for each unit of cost
  obtain ⟨potential, bounded, entryIs⟩ := Lin.callBound_bounded premises.callsChecked
  have hSel :=
    selFacts.2.2.2 input.callCost potential input.callBound.perTick 0 premises.costsLe bounded
  rw [entryIs] at hSel
  exact
    Nat.le_trans
      (steps_le_machineBound
        ⟨steps, linSteps, out.cost, input.ticks, input.span, em.instrs.length,
          L.kit.maxInstrLen input.allocated, input.callBound, hSel, linLe, costLe⟩)
      (premises.boundHolds em.instrs em.selected)

/-- Inputs for `core_realises_within`. It bundles the Core function, its lowered and allocated
forms, placement, call environment, and cost-bounding parameters. This is data. -/
public structure CoreCostInput (L : LinkTarget) where
  /-- the Core evaluation context -/
  core : Core.Ctx
  /-- the Core function -/
  f : Core.Fn
  /-- the lowered Flat function -/
  flatFn : Flat.Fn
  /-- the register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the machine environment -/
  env : L.Env
  /-- the code placement -/
  placement : Backend.Placement
  /-- the call environment -/
  calls : CallEnv L.wordBits
  /-- the declared cost of each callee -/
  cost : String → Option Nat
  /-- the tick span checked by `Lin.tickSpan` -/
  span : Nat
  /-- the instruction bound as a function of Core arguments -/
  bound : List Core.Val → Nat
  /-- the upper bound charged to each callee by `Lin.callBound` -/
  callCost : String → Nat
  /-- the call-cost potential bound -/
  callBound : Lin.CallBound

/-- Proof-only premises for `core_realises_within`. -/
public structure CoreCostPremises {L : LinkTarget} (proved : L.Facts) (input : CoreCostInput L) :
    Prop where
  /-- the Core function compiles and meets `Lower.Premises` -/
  compiled :
    CoreCompiled (L.width_bits proved.wordBits_eq) input.core input.f input.flatFn input.allocated
      input.env input.placement input.calls
  /-- `input.calls` implements `L.os.serviceCalls` against `input.env`'s syscalls and oracle -/
  impl : ImplementsServices L (L.syscalls input.env) (L.oracle input.env) input.calls
  /-- every callee realises its meaning within `input.cost` -/
  callees :
    L.CalleesWithin input.env input.placement input.calls input.cost
      (Backend.callSyms input.allocated.code) input.allocated.hiddenCalls
  /-- every cycle of the allocated code charges cost within `input.span` -/
  checked : Lin.tickSpan input.allocated.code = some input.span
  /-- each callee's cost is bounded by `input.callCost` -/
  costsLe :
    ∀ sym ∈ Backend.callSyms input.allocated.code,
      ∃ bound, input.cost sym = some bound ∧ bound ≤ input.callCost sym
  /-- `Lin.callBound` succeeds with `input.callBound` -/
  callsChecked : Lin.callBound input.allocated.code input.callCost = some input.callBound
  /-- `machineBound` at `Lower.tickBoundAt` fits in `input.bound vals` -/
  boundHolds :
    ∀ vals instrs,
      L.kit.select input.allocated = .ok instrs →
        machineBound (Lower.tickBoundAt L.width input.f input.flatFn vals) input.span instrs.length
            (L.kit.maxInstrLen input.allocated) input.callBound ≤
          input.bound vals

/-- **The machine code of a compiled Core function realises its Core meaning in few steps**, when
the symbols it calls realise theirs each within a cost and Lin runs the allocated function in steps
bounded by its units of cost. The steps of a call are at most `machineBound` of
`Lower.tickBoundAt` at its arguments, by `core_realises_of_flat` with the machine run
`flat_realises_within` gives. -/
public theorem core_realises_within {L : LinkTarget} (proved : L.Facts) (lower : Lower.Statement)
    (input : CoreCostInput L) (premises : CoreCostPremises proved input) :
    RealisesCoreAt
      { env := input.env, code := input.placement.code, addr := input.placement.codeBase,
        need := L.stackNeed input.placement input.allocated, sig := input.f.sig,
        hbits := L.width_bits proved.wordBits_eq }
      (fun vals => some (input.bound vals)) (input.f.meaning input.core) :=
  core_realises_of_flat lower
    ⟨input.core, input.f, input.flatFn, input.allocated, input.env, input.placement, input.calls,
      fun vals => some (input.bound vals)⟩
    premises.compiled
    fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran
      costLe =>
    by
    obtain ⟨steps, final, hWithin⟩ :=
      flat_realises_within proved
        { flatFn := input.flatFn, allocated := input.allocated, env := input.env,
          placement := input.placement, calls := input.calls, cost := input.cost,
          span := input.span, ticks := Lower.tickBoundAt L.width input.f input.flatFn vals,
          callCost := input.callCost, callBound := input.callBound, bound := input.bound vals }
        { compiled := premises.compiled.compiled, impl := premises.impl,
          callees := premises.callees, checked := premises.checked, costsLe := premises.costsLe,
          callsChecked := premises.callsChecked, boundHolds := premises.boundHolds vals }
        entry sp retAddr args linMem hidden out codeIn entryOk view defined
        ⟨fuel, ⟨out, flatCost⟩, ran, costLe, rfl⟩
    exact ⟨steps, final, ⟨hWithin.1, hWithin.2.1, hWithin.2.2.1, hWithin.2.2.2⟩⟩

/-- `machineBound` grows with the units of cost. -/
public theorem machineBound_mono {ticks ticks' : Nat} (span length maxInstrLen : Nat)
    (calls : Lin.CallBound) (le : ticks ≤ ticks') :
    machineBound ticks span length maxInstrLen calls ≤
      machineBound ticks' span length maxInstrLen calls := by
  unfold machineBound
  have spans : (ticks + 1) * span ≤ (ticks' + 1) * span := Nat.mul_le_mul_right span (by omega)
  have steps : (ticks + 1) * span * (2 * maxInstrLen) ≤ (ticks' + 1) * span * (2 * maxInstrLen) :=
    Nat.mul_le_mul_right _ spans
  have perTick : calls.perTick * ticks ≤ calls.perTick * ticks' := Nat.mul_le_mul_left _ le
  omega

/-- The code length, lowered Flat function, and call bound computed inside `Driver.bounds`. This
is data. -/
public structure DriverBoundsWitness where
  /-- the checked length of the selected instruction list -/
  length : Nat
  /-- the lowered Flat function -/
  flatFn : Flat.Fn
  /-- the call-cost potential bound -/
  calls : Lin.CallBound

/-- Proof-only evidence that `Driver.bounds` produced `bounds` from `w`. -/
public structure DriverBoundsFacts (toolchain : Toolchain) (known : List Core.Decl)
    (fn : Driver.CompiledFn toolchain) (bounds : Driver.Bounds) (w : DriverBoundsWitness) :
    Prop where
  /-- the selected code length check succeeded -/
  lengthOk : toolchain.codeLength fn.allocated = .ok w.length
  /-- lowering succeeded -/
  lowered : Lower.lowerFn toolchain.width fn.core = .ok w.flatFn
  /-- `Lin.callBound` succeeded -/
  callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some w.calls
  /-- `bounds` equals the computed record -/
  boundsEq :
    let ticks := Lower.tickBound toolchain.width fn.core w.flatFn
    let maxLen := toolchain.maxInstrLen fn.allocated
    let callees := (Backend.callSyms fn.allocated.code).map (Core.Decl.find? known)
    let calleeTerms := callees.map fun callee => (callee.map (·.cost)).getD ⟨0, []⟩
    bounds =
      {
        cost :=
          {
            const :=
              2 * w.length +
                (ticks + 1) * ((Lin.tickSpan fn.allocated.code).getD 0) * (2 * maxLen) +
                w.calls.entry +
                w.calls.perTick * ticks,
            terms := calleeTerms.flatMap fun c => c.terms.map fun t => (t.1, (ticks + 1) * t.2) },
        stack :=
          toolchain.frameBytes fn.allocated +
            (callees.map fun callee => (callee.map (·.stack)).getD Driver.cStack).foldr max 0,
        bounded := callees.all fun callee => callee.any (·.bounded),
        sizeCost :=
          Driver.sizedCost (Lower.tickSized fn.core w.flatFn)
            ((Lin.tickSpan fn.allocated.code).getD 0) w.length maxLen w.calls }

/-- What the bounds of a compiled function are when the driver computes them: from the length of
its selected code, its lowered form, the bound `Lin.callBound` finds for its calls and the
declarations of the functions its code calls. -/
public theorem _root_.Millipede.Driver.bounds_ok {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {bounds : Driver.Bounds}
    (ok : Driver.bounds toolchain known fn = .ok bounds) :
    ∃ w : DriverBoundsWitness, DriverBoundsFacts toolchain known fn bounds w := by
  unfold Driver.bounds at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw] at ok
  · split at ok
    · cases ok
    rename_i length lengthOk
    split at ok
    · cases ok
    rename_i flatFn lowered
    split at ok
    · rename_i calls callsOk
      exact ⟨⟨length, flatFn, calls⟩, ⟨lengthOk, lowered, callsOk, (Except.ok.inj ok).symm⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at ok

/-- The allocated code of a function the driver accepts charges cost on every cycle. -/
public theorem _root_.Millipede.Driver.checkCodeLength_span {toolchain : Toolchain}
    {model : Core.CostModel} {core : Core.Fn} {allocated : Lin.Fn (Lin.Loc toolchain.Reg)}
    (checked : Driver.checkCodeLength toolchain model core allocated = .ok ()) :
    ∃ span, Lin.tickSpan allocated.code = some span := by
  unfold Driver.checkCodeLength at checked
  cases spanIs : Lin.tickSpan allocated.code with
  | none => simp [spanIs, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  | some span => exact ⟨span, rfl⟩

/-- The instructions a declaration bounds a call by, when it bounds them by a number. -/
@[expose]
public def _root_.Millipede.Core.Decl.bound (decl : Core.Decl) : Option Nat :=
  if decl.bounded && decl.cost.terms.isEmpty then some decl.cost.const else none

/-- A bound rounded up to a power of two is at least the bound. -/
public theorem le_powerOfTwoAbove (n : Nat) : n ≤ Driver.powerOfTwoAbove n := by
  have := Nat.lt_log2_self (n := 2 * n - 1)
  rw [Nat.pow_succ] at this
  unfold Driver.powerOfTwoAbove
  omega

/-- A successful `Driver.declare` produces the declaration record from `Driver.bounds`. -/
private theorem declare_bounds_ok {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {decl : Core.Decl}
    (declared : Driver.declare toolchain known fn = .ok decl) :
    ∃ bounds,
      Driver.bounds toolchain known fn = .ok bounds ∧
        decl =
          { name := fn.core.name, sig := fn.core.sig, cost := Driver.roundLin bounds.cost,
            stack := bounds.stack, bounded := bounds.bounded,
            inlineBody := if fn.published.inline then some fn.published else none,
            labels := fn.published.labels.map (·.own),
            sizeCost :=
              if bounds.bounded && bounds.cost.terms.isEmpty then
                some (Driver.roundSized bounds.sizeCost)
              else none } := by
  simp only [Driver.declare, bind, Except.bind, pure, Except.pure] at declared
  split at declared
  · cases declared
  cases declared
  exact ⟨_, ‹_›, rfl⟩

/-- Proof-only evidence from a declaration with a constant instruction bound `bound`. -/
public structure DeclareBoundFacts (toolchain : Toolchain) (known : List Core.Decl)
    (fn : Driver.CompiledFn toolchain) (bound length : Nat) (flatFn : Flat.Fn)
    (calls : Lin.CallBound) : Prop where
  /-- the selected code length check succeeded -/
  lengthOk : toolchain.codeLength fn.allocated = .ok length
  /-- lowering `fn.core` produced `flatFn` -/
  lowered : Lower.lowerFn toolchain.width fn.core = .ok flatFn
  /-- every callee in the allocated code has a constant bound in `known` -/
  calleesBounded :
    ∀ sym ∈ Backend.callSyms fn.allocated.code,
      ∃ callee, Core.Decl.find? known sym = some callee ∧ callee.bound = some callee.cost.const
  /-- `Lin.callBound` succeeded against `Driver.chargedCost` -/
  callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some calls
  /-- `machineBound` at `Lower.tickBound` fits within `bound` -/
  leBound :
    machineBound (Lower.tickBound toolchain.width fn.core flatFn)
        ((Lin.tickSpan fn.allocated.code).getD 0) length (toolchain.maxInstrLen fn.allocated)
        calls ≤
      bound

/-- A compiled function together with its accepted declaration against `known`. This is a mix: the
first three fields are data, and `declared` is proof-only evidence. -/
public structure _root_.Millipede.Driver.DeclaredFn (toolchain : Toolchain) where
  /-- declarations visible when declaring `fn` -/
  known : List Core.Decl
  /-- the compiled function -/
  fn : Driver.CompiledFn toolchain
  /-- the accepted declaration -/
  decl : Core.Decl
  /-- proof that `Driver.declare` accepted `fn` with `decl` -/
  declared : Driver.declare toolchain known fn = .ok decl

/-- What a declaration that bounds a call by a number says of the driver's bounds: every function
the code calls has a declaration that bounds a call by a number, and the cost of a call is at least
`machineBound` of the selected code's length and the bound `Lin.callBound` finds for the calls
against those numbers. -/
public theorem _root_.Millipede.Driver.declare_bound {toolchain : Toolchain}
    (declaredFn : Driver.DeclaredFn toolchain) {bound : Nat}
    (isBound : declaredFn.decl.bound = some bound) :
    ∃ length flatFn calls,
      DeclareBoundFacts toolchain declaredFn.known declaredFn.fn bound length flatFn calls := by
  obtain ⟨bounds, boundsOk, declEq⟩ := declare_bounds_ok declaredFn.declared
  obtain ⟨w, hw⟩ := Driver.bounds_ok boundsOk
  have boundsEq := hw.boundsEq
  dsimp only at boundsEq
  subst boundsEq
  rw [declEq] at isBound
  simp only [Core.Decl.bound, Driver.roundLin, List.map_eq_nil_iff, List.isEmpty_iff,
    Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, List.mem_map, List.flatMap_eq_nil_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at isBound
  split at isBound
  rotate_left
  · cases isBound
  rename_i isBounded
  obtain ⟨allBounded, noTerms⟩ := isBounded
  cases isBound
  refine
    ⟨w.length, w.flatFn, w.calls, ⟨hw.lengthOk, hw.lowered, fun sym member => ?_, hw.callsOk, ?_⟩⟩
  · obtain ⟨callee, found, calleeBounded⟩ := allBounded sym member
    have calleeTerms := noTerms sym member
    simp only [found, Option.map_some, Option.getD_some] at calleeTerms
    exact ⟨callee, found, by simp [Core.Decl.bound, calleeBounded, calleeTerms]⟩
  · exact le_powerOfTwoAbove _

/-- `Driver.sizedCost` bounds `machineBound` for units of cost within `ticks`. -/
theorem machineBound_le_sized {n span length maxInstrLen : Nat} {calls : Lin.CallBound}
    {ticks : Core.SizeLin} {sizes : List Nat} (le : n ≤ ticks.eval sizes) :
    machineBound n span length maxInstrLen calls ≤
      (Driver.sizedCost ticks span length maxInstrLen calls).eval sizes := by
  simp only [machineBound, Driver.sizedCost, Core.SizeLin.eval_plus, Core.SizeLin.eval_scale]
  have grows := Nat.mul_le_mul_left (span * (2 * maxInstrLen) + calls.perTick) le
  have expand :
    (n + 1) * span * (2 * maxInstrLen) =
      n * (span * (2 * maxInstrLen)) + span * (2 * maxInstrLen) := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have split :
    (span * (2 * maxInstrLen) + calls.perTick) * n =
      n * (span * (2 * maxInstrLen)) + calls.perTick * n := by
    rw [Nat.add_mul, Nat.mul_comm _ n]
  omega

/-- Mapping a pointwise non-decreasing function over coefficients increases `Core.dotNat`. -/
theorem dotNat_le_map {f : Nat → Nat} (grows : ∀ x, x ≤ f x) :
    ∀ (a s : List Nat), Core.dotNat a s ≤ Core.dotNat (a.map f) s
  | a :: as, x :: xs => by
    have := dotNat_le_map grows as xs
    have := Nat.mul_le_mul_right x (grows a)
    simp only [List.map_cons, Core.dotNat]
    omega
  | [], _ => by simp [Core.dotNat]
  | _ :: _, [] => by simp [Core.dotNat]

/-- A linear function in the sizes rounded up is at least the function. -/
theorem le_roundSized (b : Core.SizeLin) (sizes : List Nat) :
    b.eval sizes ≤ (Driver.roundSized b).eval sizes := by
  have := le_powerOfTwoAbove b.const
  have :=
    dotNat_le_map (f := fun c => if c = 0 then 0 else Driver.powerOfTwoAbove c)
      (fun c => by
        split <;>
          first
          | omega
          | exact le_powerOfTwoAbove c)
      b.perArg sizes
  simp only [Core.SizeLin.eval, Driver.roundSized]
  omega

/-- Proof-only evidence from a declaration with a size-dependent cost bound `sized`. -/
public structure DeclareSizedFacts (toolchain : Toolchain) (known : List Core.Decl)
    (fn : Driver.CompiledFn toolchain) (sized : Core.SizeLin) (length : Nat) (flatFn : Flat.Fn)
    (calls : Lin.CallBound) : Prop where
  /-- the selected code length check succeeded -/
  lengthOk : toolchain.codeLength fn.allocated = .ok length
  /-- lowering `fn.core` produced `flatFn` -/
  lowered : Lower.lowerFn toolchain.width fn.core = .ok flatFn
  /-- every callee in the allocated code has a constant bound in `known` -/
  calleesBounded :
    ∀ sym ∈ Backend.callSyms fn.allocated.code,
      ∃ callee, Core.Decl.find? known sym = some callee ∧ callee.bound = some callee.cost.const
  /-- `Lin.callBound` succeeded against `Driver.chargedCost` -/
  callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some calls
  /-- `machineBound` at `Lower.tickBoundAt` fits within `sized.eval` -/
  leSized :
    ∀ vals,
      machineBound (Lower.tickBoundAt toolchain.width fn.core flatFn vals)
          ((Lin.tickSpan fn.allocated.code).getD 0) length (toolchain.maxInstrLen fn.allocated)
          calls ≤
        sized.eval (vals.map Core.Val.size)

/-- What a declaration with a bound in the sizes of the arguments says of the driver's bounds:
it bounds a call by a number, and the cost of a call at arguments `vals` is at least
`machineBound` of the selected code's length, the bound `Lin.callBound` finds for the calls and
the units of cost `Lower.tickBoundAt` allows at `vals`. -/
public theorem _root_.Millipede.Driver.declare_sized {toolchain : Toolchain}
    (declaredFn : Driver.DeclaredFn toolchain) {sized : Core.SizeLin}
    (isSized : declaredFn.decl.sizeCost = some sized) :
    ∃ length flatFn calls,
      DeclareSizedFacts toolchain declaredFn.known declaredFn.fn sized length flatFn calls := by
  obtain ⟨bounds, boundsOk, declIs⟩ := declare_bounds_ok declaredFn.declared
  have isSized' := isSized
  rw [declIs] at isSized'
  simp only at isSized'
  split at isSized'
  rotate_left
  · cases isSized'
  rename_i isBounded
  cases isSized'
  simp only [Bool.and_eq_true, List.isEmpty_iff] at isBounded
  have isBound : declaredFn.decl.bound = some declaredFn.decl.cost.const := by
    rw [declIs]
    simp [Core.Decl.bound, Driver.roundLin, isBounded.1, isBounded.2]
  obtain ⟨_, hBound⟩ := Driver.declare_bound declaredFn isBound
  obtain ⟨_, _, boundFacts⟩ := hBound
  have found := boundFacts.calleesBounded
  obtain ⟨w, hw⟩ := Driver.bounds_ok boundsOk
  have boundsEq := hw.boundsEq
  dsimp only at boundsEq
  subst boundsEq
  exact
    ⟨w.length, w.flatFn, w.calls,
      ⟨hw.lengthOk, hw.lowered, found, hw.callsOk, fun vals =>
        Nat.le_trans (machineBound_le_sized (Lower.tickBoundAt_le_sized _ _ _ vals))
          (le_roundSized _ _)⟩⟩

end Millipede.Link
