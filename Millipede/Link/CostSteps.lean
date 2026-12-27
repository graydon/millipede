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
@[expose] public def TickBounded {R : Type} [DecidableEq R] {wordBits : Nat} (allocated : Lin.Fn R) (span : Nat) :
    Prop :=
  ∀ (setting : Lin.Setting R wordBits) (args : List (Word wordBits)) (mem : Memory) (world : World)
    (out : Lin.Returned wordBits),
    allocated.Runs setting args mem world out →
      ∃ steps,
        steps ≤ (out.cost + 1) * span ∧
          allocated.run setting args mem world steps = some (.returned out)

/-- **The check of the build bounds the steps of a function**: when every cycle of the allocated
code charges cost, a function that returns does so in at most `cost + 1` spans of steps. -/
public theorem tickBounded_of_span {R : Type} [DecidableEq R] {wordBits : Nat} {allocated : Lin.Fn R}
    {span : Nat} (checked : Lin.tickSpan allocated.code = some span) :
    TickBounded (wordBits := wordBits) allocated span :=
  let ⟨_, ranked⟩ := Lin.tickSpan_ranked checked
  fun _ _ _ _ _ runs => Lin.Fn.runs_bounded ranked runs

/-- The machine steps that a function whose Flat run charges at most `ticks` units of cost may
take: twice the `length` instructions of the selected code for the prologue, plus `(ticks + 1) *
span` steps of Lin each taking at most twice `maxInstrLen` machine steps, and its callees take at
most `calls.entry` and `calls.perTick` for each unit of cost. This is data. -/
@[expose] public def machineBound (ticks span length maxInstrLen : Nat) (calls : Lin.CallBound) :
    Nat :=
  2 * length + (ticks + 1) * span * (2 * maxInstrLen) + calls.entry + calls.perTick * ticks

/-- **Shared step-bound arithmetic**: from `SelectCorrectWithin`'s step bound, `Lin.tickSpan`'s
step-per-tick bound, and `Lin.callBound`'s entry potential, `steps` is at most
`machineBound ticks span instrLen maxInstrLen callBound`. -/
public theorem steps_le_machineBound {steps linSteps outCost ticks span instrLen maxInstrLen
    pot0 perTick : Nat} {callBound : Lin.CallBound}
    (hSel :
      steps ≤
        2 * instrLen + linSteps * (2 * maxInstrLen) + pot0 + perTick * outCost + 0 * linSteps)
    (hLin : linSteps ≤ (outCost + 1) * span) (hCost : outCost ≤ ticks)
    (hPot : pot0 = callBound.entry) (hPerTick : perTick = callBound.perTick) :
    steps ≤ machineBound ticks span instrLen maxInstrLen callBound := by
  have hTicks : (outCost + 1) * span ≤ (ticks + 1) * span := Nat.mul_le_mul_right _ (by omega)
  have hSteps : linSteps * (2 * maxInstrLen) ≤ (ticks + 1) * span * (2 * maxInstrLen) :=
    Nat.mul_le_mul_right _ (Nat.le_trans hLin hTicks)
  have hPer : callBound.perTick * outCost ≤ callBound.perTick * ticks :=
    Nat.mul_le_mul_left _ hCost
  subst hPot hPerTick
  unfold machineBound
  omega

/-- `machineBound` grows with the selected code's length. -/
public theorem machineBound_mono_length (ticks span : Nat) {length length' : Nat}
    (maxInstrLen : Nat) (calls : Lin.CallBound) (le : length ≤ length') :
    machineBound ticks span length maxInstrLen calls ≤
      machineBound ticks span length' maxInstrLen calls := by
  unfold machineBound; omega

/-- The meaning a Flat function gives a call as `flatMeaning` says, with the cost the run charges at
most `ticks`. -/
@[expose] public def flatMeaningWithin (L : LinkTarget) (ctx : Flat.Ctx L.wordBits) (flatFn : Flat.Fn)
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

/-- **The machine code of a compiled Flat function realises its Flat meaning in few steps**, when
Lin runs the allocated function in steps bounded by its units of cost and the symbols it calls
realise their meanings each within a cost at most `callCost`. The steps are at most
`machineBound` of the units of cost the Flat run charges, which `Lower.statement` bounds, and of
the bound `Lin.callBound` finds for the callees. -/
theorem flat_realises_within {L : LinkTarget} (proved : L.Facts) {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {env : L.Env} {placement : Backend.Placement}
    {calls : CallEnv L.wordBits} {cost : String → Option Nat} {span ticks : Nat}
    {callCost : String → Nat} {callBound : Lin.CallBound}
    (compiled : FlatCompiled flatFn allocated env placement)
    (callees :
      L.CalleesWithin env placement calls cost (Backend.callSyms allocated.code)
        allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe :
      ∀ sym ∈ Backend.callSyms allocated.code,
        ∃ bound, cost sym = some bound ∧ bound ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound) {bound : Nat}
    (boundHolds :
      ∀ instrs,
        L.kit.select allocated = .ok instrs →
          machineBound ticks span instrs.length (L.kit.maxInstrLen allocated) callBound ≤ bound) :
    L.RealisesWithin env placement.code placement.codeBase (L.stackNeed placement allocated)
      allocated.hiddenResult (some bound)
      (flatMeaningWithin L { env := calls, oracle := L.oracle env, syscalls := L.syscalls env }
        flatFn allocated ticks) := by
  obtain ⟨instrs, asm, bytes, selected, assembled, aligned, patched, placed⟩ := compiled.emitted
  rintro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined
    ⟨fuel, out, ran, costLe, rfl⟩
  -- Lin returns what Flat returns, under the setting `linMeaning` uses with zero junk words
  let setting : Lin.Setting (Lin.Loc L.Reg) L.wordBits :=
    { oracle := L.oracle env, syscalls := L.syscalls env, calls := calls,
      dataAddr := L.dataAddrAt (L.frameOf allocated) sp, junk := fun _ _ => 0,
      clobbered := L.kit.conv.callClobbers }
  have runs :
    Lin.Fn.Runs setting allocated args
      (Backend.withMachineBlock linMem (L.mem entry) (L.dataAddrAt (L.frameOf allocated) sp)
        (L.frameOf allocated).dataBytes)
      (L.world entry) out :=
    Backend.runFn_sound (by rcases proved.wordBits_eq with h | h <;> omega) ⟨_, _, compiled.backend⟩
      ⟨_, _,
        { oracle := rfl, syscalls := rfl, calls := rfl, dataAddr := rfl, srcKeeps := fun _ => rfl,
          dstClobbers := fun _ clobbers => clobbers }⟩
      ⟨args, _, L.world entry⟩ out
      (Linearize.correct L.wordBits ⟨_, _, ⟨args, _, L.world entry⟩⟩ flatFn fuel out ran)
  obtain ⟨linSteps, linLe, linRun⟩ := tickBounded_of_span checked _ _ _ _ _ runs
  obtain ⟨steps, final, stepped, exit, inside, stepsLe⟩ :=
    proved.selectWithin allocated instrs asm env placement bytes calls cost linSteps out.cost
      selected assembled aligned patched placed callees entry sp retAddr args linMem hidden
      out.outcome codeIn entryOk view defined
      ⟨fun _ _ => 0, out, linRun, runs.2, rfl, Nat.le_refl _⟩
  refine ⟨steps, final, stepped, exit, inside, fun b hb => ?_⟩
  obtain rfl : bound = b := Option.some.inj hb
  -- the callees cost at most the potential at the entry and `perTick` for each unit of cost
  obtain ⟨potential, bounded, entryIs⟩ := Lin.callBound_bounded callsChecked
  exact
    Nat.le_trans
      (steps_le_machineBound (stepsLe callCost potential callBound.perTick 0 costsLe bounded) linLe
        costLe entryIs rfl)
      (boundHolds instrs selected)

/-- **The machine code of a compiled Core function realises its Core meaning in few steps**, when
the symbols it calls realise theirs each within a cost and Lin runs the allocated function in steps
bounded by its units of cost. The steps of a call are at most `machineBound` of
`Lower.tickBoundAt` at its arguments, by `core_realises_of_flat` with the machine run `flat_realises_within` gives. -/
public theorem core_realises_within {L : LinkTarget} (proved : L.Facts) (lower : Lower.Statement)
    {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn} {allocated : Lin.Fn (Lin.Loc L.Reg)}
    {env : L.Env} {placement : Backend.Placement} {calls : CallEnv L.wordBits}
    {cost : String → Option Nat} {span : Nat} {bound : List Core.Val → Nat}
    {callCost : String → Nat} {callBound : Lin.CallBound}
    (compiled :
      CoreCompiled (L.width_bits proved.wordBits_eq) core f flatFn allocated env placement calls)
    (callees :
      L.CalleesWithin env placement calls cost (Backend.callSyms allocated.code)
        allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe :
      ∀ sym ∈ Backend.callSyms allocated.code,
        ∃ bound, cost sym = some bound ∧ bound ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound)
    (boundHolds :
      ∀ vals instrs,
        L.kit.select allocated = .ok instrs →
          machineBound (Lower.tickBoundAt L.width f flatFn vals) span instrs.length
              (L.kit.maxInstrLen allocated) callBound ≤
            bound vals) :
    RealisesCoreAt L (L.width_bits proved.wordBits_eq) env placement.code placement.codeBase
      (L.stackNeed placement allocated) (fun vals => some (bound vals)) f.sig (f.meaning core) :=
  core_realises_of_flat lower (L.width_bits proved.wordBits_eq) compiled
    fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined ran
      costLe =>
    flat_realises_within proved compiled.compiled callees checked costsLe callsChecked
      (boundHolds vals) entry sp retAddr args linMem hidden out codeIn entryOk view defined
      ⟨fuel, ⟨out, flatCost⟩, ran, costLe, rfl⟩

/-- `machineBound` grows with the units of cost. -/
public theorem machineBound_mono {ticks ticks' : Nat} (span length maxInstrLen : Nat)
    (calls : Lin.CallBound) (le : ticks ≤ ticks') :
    machineBound ticks span length maxInstrLen calls ≤
      machineBound ticks' span length maxInstrLen calls := by
  unfold machineBound
  have spans : (ticks + 1) * span ≤ (ticks' + 1) * span := Nat.mul_le_mul_right span (by omega)
  have steps :
    (ticks + 1) * span * (2 * maxInstrLen) ≤ (ticks' + 1) * span * (2 * maxInstrLen) :=
    Nat.mul_le_mul_right _ spans
  have perTick : calls.perTick * ticks ≤ calls.perTick * ticks' := Nat.mul_le_mul_left _ le
  omega

/-- What the bounds of a compiled function are when the driver computes them: from the length of
its selected code, its lowered form, the bound `Lin.callBound` finds for its calls and the
declarations of the functions its code calls. -/
public theorem _root_.Millipede.Driver.bounds_ok {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {bounds : Driver.Bounds}
    (ok : Driver.bounds toolchain known fn = .ok bounds) :
    ∃ length flatFn calls,
      toolchain.codeLength fn.allocated = .ok length ∧
        Lower.lowerFn toolchain.width fn.core = .ok flatFn ∧
          Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some calls ∧
            let ticks := Lower.tickBound toolchain.width fn.core flatFn
            let maxLen := toolchain.maxInstrLen fn.allocated
            let callees := (Backend.callSyms fn.allocated.code).map (Core.Decl.find? known)
            let calleeTerms := callees.map fun callee => (callee.map (·.cost)).getD ⟨0, []⟩
            bounds =
              {
                cost :=
                  { const :=
                      2 * length + (ticks + 1) * ((Lin.tickSpan fn.allocated.code).getD 0) *
                        (2 * maxLen) + calls.entry + calls.perTick * ticks,
                    terms :=
                      calleeTerms.flatMap fun c => c.terms.map fun t => (t.1, (ticks + 1) * t.2) },
                stack :=
                  toolchain.frameBytes fn.allocated +
                    (callees.map fun callee => (callee.map (·.stack)).getD Driver.cStack).foldr max
                      0,
                bounded := callees.all fun callee => callee.any (·.bounded),
                sizeCost :=
                  Driver.sizedCost (Lower.tickSized fn.core flatFn)
                    ((Lin.tickSpan fn.allocated.code).getD 0) length maxLen calls } := by
  unfold Driver.bounds at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp [throw, throwThe, MonadExceptOf.throw] at ok
  · split at ok; · cases ok
    rename_i length lengthOk
    split at ok; · cases ok
    rename_i flatFn lowered
    split at ok
    · rename_i calls callsOk
      exact ⟨length, flatFn, calls, lengthOk, lowered, callsOk, (Except.ok.inj ok).symm⟩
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
@[expose] public def _root_.Millipede.Core.Decl.bound (decl : Core.Decl) : Option Nat :=
  if decl.bounded && decl.cost.terms.isEmpty then some decl.cost.const else none

/-- A bound rounded up to a power of two is at least the bound. -/
public theorem le_powerOfTwoAbove (n : Nat) : n ≤ Driver.powerOfTwoAbove n := by
  have := Nat.lt_log2_self (n := 2 * n - 1)
  rw [Nat.pow_succ] at this
  unfold Driver.powerOfTwoAbove
  omega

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
  split at declared; · cases declared
  cases declared; exact ⟨_, ‹_›, rfl⟩

/-- What a declaration that bounds a call by a number says of the driver's bounds: every function
the code calls has a declaration that bounds a call by a number, and the cost of a call is at least
`machineBound` of the selected code's length and the bound `Lin.callBound` finds for the calls
against those numbers. -/
public theorem _root_.Millipede.Driver.declare_bound {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {decl : Core.Decl} {bound : Nat}
    (declared : Driver.declare toolchain known fn = .ok decl) (isBound : decl.bound = some bound) :
    ∃ length flatFn calls,
      toolchain.codeLength fn.allocated = .ok length ∧
        Lower.lowerFn toolchain.width fn.core = .ok flatFn ∧
        (∀ sym ∈ Backend.callSyms fn.allocated.code,
          ∃ callee,
            Core.Decl.find? known sym = some callee ∧ callee.bound = some callee.cost.const) ∧
        Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some calls ∧
        machineBound (Lower.tickBound toolchain.width fn.core flatFn)
            ((Lin.tickSpan fn.allocated.code).getD 0) length (toolchain.maxInstrLen fn.allocated)
            calls ≤
          bound := by
  obtain ⟨bounds, boundsOk, rfl⟩ := declare_bounds_ok declared
  obtain ⟨length, flatFn, calls, lengthOk, lowered, callsOk, rfl⟩ := Driver.bounds_ok boundsOk
  simp only [Core.Decl.bound, Driver.roundLin, List.map_eq_nil_iff, List.isEmpty_iff,
    Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, List.mem_map, List.flatMap_eq_nil_iff,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at isBound
  split at isBound
  rotate_left; · cases isBound
  rename_i isBounded
  obtain ⟨allBounded, noTerms⟩ := isBounded
  cases isBound
  refine ⟨length, flatFn, calls, lengthOk, lowered, fun sym member => ?_, callsOk, ?_⟩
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

theorem dotNat_le_map {f : Nat → Nat} (grows : ∀ x, x ≤ f x) :
    ∀ (a s : List Nat), Core.dotNat a s ≤ Core.dotNat (a.map f) s
  | a :: as, x :: xs => by
    have := dotNat_le_map grows as xs
    have := Nat.mul_le_mul_right x (grows a)
    simp only [List.map_cons, Core.dotNat]; omega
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
  simp only [Core.SizeLin.eval, Driver.roundSized]; omega

/-- What a declaration with a bound in the sizes of the arguments says of the driver's bounds:
it bounds a call by a number, and the cost of a call at arguments `vals` is at least
`machineBound` of the selected code's length, the bound `Lin.callBound` finds for the calls and
the units of cost `Lower.tickBoundAt` allows at `vals`. -/
public theorem _root_.Millipede.Driver.declare_sized {toolchain : Toolchain} {known : List Core.Decl}
    {fn : Driver.CompiledFn toolchain} {decl : Core.Decl} {sized : Core.SizeLin}
    (declared : Driver.declare toolchain known fn = .ok decl)
    (isSized : decl.sizeCost = some sized) :
    ∃ length flatFn calls,
      toolchain.codeLength fn.allocated = .ok length ∧
        Lower.lowerFn toolchain.width fn.core = .ok flatFn ∧
        (∀ sym ∈ Backend.callSyms fn.allocated.code,
          ∃ callee,
            Core.Decl.find? known sym = some callee ∧ callee.bound = some callee.cost.const) ∧
        Lin.callBound fn.allocated.code (Driver.chargedCost known fn.core) = some calls ∧
        ∀ vals,
          machineBound (Lower.tickBoundAt toolchain.width fn.core flatFn vals)
              ((Lin.tickSpan fn.allocated.code).getD 0) length (toolchain.maxInstrLen fn.allocated)
              calls ≤
            sized.eval (vals.map Core.Val.size) := by
  obtain ⟨bounds, boundsOk, declIs⟩ := declare_bounds_ok declared
  have isSized' := declIs ▸ isSized
  simp only at isSized'
  split at isSized'
  rotate_left; · cases isSized'
  rename_i isBounded
  cases isSized'
  simp only [Bool.and_eq_true, List.isEmpty_iff] at isBounded
  have isBound : decl.bound = some decl.cost.const := by
    rw [declIs]; simp [Core.Decl.bound, Driver.roundLin, isBounded.1, isBounded.2]
  obtain ⟨-, -, -, -, -, found, -⟩ := Driver.declare_bound declared isBound
  obtain ⟨length, flatFn, calls, lengthOk, lowered, callsOk, rfl⟩ := Driver.bounds_ok boundsOk
  exact
    ⟨length, flatFn, calls, lengthOk, lowered, found, callsOk, fun vals =>
      Nat.le_trans (machineBound_le_sized (Lower.tickBoundAt_le_sized _ _ _ vals))
        (le_roundSized _ _)⟩

end Millipede.Link
