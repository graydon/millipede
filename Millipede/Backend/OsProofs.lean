module

public import Millipede.Backend.Os
public import Millipede.Backend.Realise
public import Millipede.Backend.LinStep
public import Millipede.Compile.LinTicks
import Millipede.Object.LinkProofs

/-!
# Soundness of lowering system calls to service calls

Targets without a stable trap interface lower each Lin `syscall` instruction into a `call` of a
symbol listed in `os.serviceCalls` before register allocation. The correctness proof for such a
target composes `Linearize.correct` with `Backend.runFn_sound`, so it needs per-function
preservation and simulation across that rewrite.

`callServiceFn` lowers one Lin function, and `callServices_some` relates `Backend.callServices` on
a system with a service table to mapping `callServiceFn` over the module's functions. Structural
lemmas show that `callServiceFn` keeps every header field, instruction count, label position and
cycle-cost rank. `callServiceFn_sound` shows that under `ServiceSettingsAgree`, every
`Lin.Fn.run` of the source function whose syscalls satisfy `Allowed` has a run of the lowered
function with the same step count and returned outcome, by the one-step simulation `step_callService`.
-/

namespace Millipede.Backend

open Millipede.Lin
open Bytes (bind_eq_ok)

/-! ## Lowering one function -/

/-- Lower every system call in a Lin function through `table`, matching the per-function step of
`Backend.callServices`. -/
public def callServiceFn (table : List (Nat × String)) (fn : Lin.Fn Nat) : Except String (Lin.Fn Nat) := do
  pure { fn with code := ← fn.code.mapM (callService table) }

/-- When `os.serviceCalls` holds `table`, `callServices` maps `callServiceFn table` over `mod.fns`
and appends any newly referenced service symbols to `mod.externs`. -/
private theorem callServices_some {os : Os} {table : List (Nat × String)}
    (services : os.serviceCalls = some table) (mod : Lin.Module Nat) :
    callServices os mod =
      (mod.fns.mapM (callServiceFn table)).map fun fns =>
        let called : List String :=
          (table.map Prod.snd).eraseDups.filter fun symbol =>
            !mod.externs.contains symbol &&
              fns.any fun fn =>
                fn.code.any fun
                  | .call callee _ _ _ => callee == symbol
                  | _ => false
        { mod with
          fns, externs := mod.externs ++ called } := by
  simp only [callServices, services]
  change (mod.fns.mapM (callServiceFn table) >>= fun fns => pure _) = _
  cases mod.fns.mapM (callServiceFn table) <;> rfl

/-! ## Structural preservation -/

private theorem mapM_length_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {items : List α} {results : List β},
      items.mapM f = .ok results → results.length = items.length
  | [], _, ok => by
    simp [pure, Except.pure] at ok; subst ok; rfl
  | _ :: _, _, ok => by
    simp only [List.mapM_cons, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, restOk, rfl⟩ := ok
    simp [mapM_length_ok restOk]

/-- Mapping `callServiceFn table` over a list of functions keeps its length. -/
private theorem callServiceFn_mapM_length {table : List (Nat × String)} {fns fns' : List (Lin.Fn Nat)}
    (ok : fns.mapM (callServiceFn table) = .ok fns') : fns'.length = fns.length :=
  mapM_length_ok ok

/-- Mapping `callServiceFn table` over a list of functions keeps each index and relates the
functions at corresponding positions by `callServiceFn`. -/
private theorem callServiceFn_mapM_getElem? {table : List (Nat × String)} {fns fns' : List (Lin.Fn Nat)}
    (ok : fns.mapM (callServiceFn table) = .ok fns') {index : Nat} {fn : Lin.Fn Nat}
    (found : fns[index]? = some fn) :
    ∃ fn', fns'[index]? = some fn' ∧ callServiceFn table fn = .ok fn' :=
  Linker.mapM_ok_getElem? ok found

/-- When `callServices` succeeds with `os.serviceCalls` equal to `some table`, it keeps the
module name, maps `callServiceFn table` over `mod.fns`, keeps the function count and relates each
index by `callServiceFn`. -/
public theorem callServices_ok {os : Os} {table : List (Nat × String)}
    (services : os.serviceCalls = some table) {mod mod' : Lin.Module Nat}
    (ok : callServices os mod = .ok mod') :
    mod'.name = mod.name ∧
      mod.fns.mapM (callServiceFn table) = .ok mod'.fns ∧
      mod'.fns.length = mod.fns.length ∧
      ∀ (index : Nat) (fn : Lin.Fn Nat),
        mod.fns[index]? = some fn →
          ∃ fn', mod'.fns[index]? = some fn' ∧ callServiceFn table fn = .ok fn' := by
  rw [callServices_some services] at ok
  cases mapped : mod.fns.mapM (callServiceFn table) with
  | error message => simp [mapped, Except.map] at ok
  | ok fns =>
    simp only [mapped, Except.map, Except.ok.injEq] at ok
    cases ok
    exact ⟨rfl, rfl, mapM_length_ok mapped, fun _ _ found => Linker.mapM_ok_getElem? mapped found⟩

/-- When `callServiceFn` succeeds, `fn'` keeps `fn` except for its rewritten instruction list. -/
private theorem callServiceFn_code {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') :
    ∃ code', fn.code.mapM (callService table) = .ok code' ∧ fn' = { fn with code := code' } := by
  simp only [callServiceFn, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨code', mapped, rfl⟩ := ok
  exact ⟨code', mapped, rfl⟩

/-- `callServiceFn` keeps the function's symbol name. -/
public theorem callServiceFn_name {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.name = fn.name := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the function's parameter slots. -/
public theorem callServiceFn_params {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.params = fn.params := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the function's result word count. -/
public theorem callServiceFn_results {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.results = fn.results := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the byte size of the function's data block. -/
public theorem callServiceFn_dataBytes {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.dataBytes = fn.dataBytes := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the function's stack slot count. -/
private theorem callServiceFn_stackSlots {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.stackSlots = fn.stackSlots := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps whether the function's result goes through a hidden pointer. -/
public theorem callServiceFn_hiddenResult {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.hiddenResult = fn.hiddenResult := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the function's hidden-result callees. -/
public theorem callServiceFn_hiddenCalls {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.hiddenCalls = fn.hiddenCalls := by
  obtain ⟨_, _, rfl⟩ := callServiceFn_code ok; rfl

/-- `callServiceFn` keeps the length of the instruction list. -/
private theorem callServiceFn_code_length {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn'.code.length = fn.code.length := by
  obtain ⟨_, mapped, rfl⟩ := callServiceFn_code ok
  exact mapM_length_ok mapped

/-- Each instruction of `fn` corresponds at the same index to the instruction `callService` gives
in `fn'`. -/
public theorem callServiceFn_code_getElem? {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {pc : Nat} {instr : Instr Nat}
    (found : fn.code[pc]? = some instr) :
    ∃ instr', fn'.code[pc]? = some instr' ∧ callService table instr = .ok instr' := by
  obtain ⟨_, mapped, rfl⟩ := callServiceFn_code ok
  exact Linker.mapM_ok_getElem? mapped found

/-- Each instruction of `fn'` comes from an instruction at the same index of `fn` through
`callService`. -/
private theorem callServiceFn_code_getElem?_rev {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {pc : Nat} {instr' : Instr Nat}
    (found : fn'.code[pc]? = some instr') :
    ∃ instr, fn.code[pc]? = some instr ∧ callService table instr = .ok instr' := by
  have lt : pc < fn.code.length :=
    callServiceFn_code_length ok ▸ (List.getElem?_eq_some_iff.mp found).1
  obtain ⟨instr'', found'', stepOk⟩ := callServiceFn_code_getElem? ok (List.getElem?_eq_getElem lt)
  rw [found] at found''; cases found''
  exact ⟨fn.code[pc], List.getElem?_eq_getElem lt, stepOk⟩

/-- Any instruction accepted by `callService` is either a constant-number `syscall` of the
expected arity turned into a `call` of the symbol in `table`, or a non-`syscall` instruction
kept unchanged. -/
public theorem callService_ok {table : List (Nat × String)} {instr instr' : Instr Nat}
    (ok : callService table instr = .ok instr') :
    (∃ number symbol args dst,
        instr = .syscall (.imm number :: args) dst ∧
          table.lookup number = some symbol ∧
          linuxSyscallArity number = some args.length ∧ instr' = .call symbol args [dst]) ∨
      ((∀ args dst, instr ≠ .syscall args dst) ∧ instr' = instr) := by
  cases instr with
  | syscall args dst =>
    cases args with
    | nil => simp [callService] at ok
    | cons head rest =>
      cases head with
      | loc _ => simp [callService] at ok
      | imm number =>
        simp only [callService] at ok
        cases found : table.lookup number with
        | none => simp [found] at ok
        | some symbol =>
          simp only [found] at ok
          split at ok
          · simp only [pure, Except.pure, Except.ok.injEq] at ok
            exact Or.inl ⟨number, symbol, rest, dst, rfl, found, by assumption, ok.symm⟩
          · cases ok
  | mov
  | bin
  | frameAddr
  | load
  | store
  | loadIdx
  | storeIdx
  | call
  | label
  | jmp
  | jnz
  | jcmp
  | ret
  | tick =>
    simp only [callService, pure, Except.pure, Except.ok.injEq] at ok
    exact Or.inr ⟨(fun _ _ h => by cases h), ok.symm⟩

/-- `callServiceFn` keeps the label sequence of the function's code. -/
private theorem callServiceFn_labels {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') : fn.code.map labelOf = fn'.code.map labelOf := by
  refine List.ext_getElem? fun pc => ?_
  simp only [List.getElem?_map]
  cases found : fn.code[pc]? with
  | none =>
    simp [List.getElem?_eq_none (callServiceFn_code_length ok ▸ List.getElem?_eq_none_iff.mp found)]
  | some instr =>
    obtain ⟨instr', found', stepOk⟩ := callServiceFn_code_getElem? ok found
    rcases callService_ok stepOk with ⟨_, _, _, _, rfl, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [found', labelOf]

/-- `callServiceFn` resolves every label at the same index. -/
public theorem callServiceFn_findLabel {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') (label : Nat) :
    findLabel fn'.code label = findLabel fn.code label :=
  (findLabel_congr (callServiceFn_labels ok) label).symm

/-- `callServiceFn` preserves any valid cycle-cost ranking `Lin.Ranked`. -/
private theorem callServiceFn_ranked {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {rank : Nat → Nat} {span : Nat}
    (ranked : Ranked fn.code rank span) : Ranked fn'.code rank span
    where
  below pc instr' found' := by
    obtain ⟨instr, found, _⟩ := callServiceFn_code_getElem?_rev ok found'
    exact ranked.below pc instr found
  falls pc instr' found' free target succ valid := by
    obtain ⟨instr, found, stepOk⟩ := callServiceFn_code_getElem?_rev ok found'
    have chargeEq : instr'.charge = instr.charge := by
      rcases callService_ok stepOk with ⟨_, _, _, _, rfl, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    have succEq : instr'.succs fn'.code pc = instr.succs fn.code pc := by
      rcases callService_ok stepOk with ⟨_, _, _, _, rfl, _, _, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · cases instr' <;> simp [Instr.succs, callServiceFn_findLabel ok]
    have validSrc : (fn.code[target]?).isSome := by
      rw [Option.isSome_iff_exists] at valid ⊢
      obtain ⟨_, htarget⟩ := valid
      exact
        ⟨_,
          List.getElem?_eq_getElem
            (callServiceFn_code_length ok ▸ (List.getElem?_eq_some_iff.mp htarget).1)⟩
    exact ranked.falls pc instr found (chargeEq ▸ free) target (succEq ▸ succ) validSrc

/-! ## Soundness of system call lowering -/

/-- What a run of a Lin function before and after `callServiceFn` requires of the source and target
settings. This is proof-only evidence. -/
private structure ServiceSettingsAgree {wordBits : Nat} (table : List (Nat × String))
    (Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop)
    (src dst : Setting Nat wordBits) : Prop where
  /-- both settings place the frame's data block at the same address -/
  dataAddr : dst.dataAddr = src.dataAddr
  /-- both settings initialize non-parameter slots with the same words at entry -/
  junkZero : dst.junk 0 = src.junk 0
  /-- no call destroys a frame slot in the source setting -/
  srcKeeps : ∀ slot, src.clobbered slot = false
  /-- no call destroys a frame slot in the target setting -/
  dstKeeps : ∀ slot, dst.clobbered slot = false
  /-- the target call environment agrees with the source on non-service symbols -/
  nonService : ∀ sym, sym ∉ table.map Prod.snd → dst.calls sym = src.calls sym
  /-- each `(num, sym)` in `table` implements `src`'s system call `num` when `Allowed` holds -/
  implements :
    ∀ num sym,
      (num, sym) ∈ table →
        ∀ world args mem out,
          src.syscalls.perform src.oracle world mem (BitVec.ofNat wordBits num :: args) = some out →
            Allowed num args out → dst.calls sym world args mem = some out

/-- Two settings differing only in `calls` agree whenever the source destroys no frame slot,
`calls'` agrees with `src.calls` on non-service symbols, and `calls'` implements every table entry
under `Allowed`. -/
private theorem ServiceSettingsAgree.withCalls {wordBits : Nat} {table : List (Nat × String)}
    {Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop}
    {src : Setting Nat wordBits} {calls' : CallEnv wordBits}
    (srcKeeps : ∀ slot, src.clobbered slot = false)
    (nonService : ∀ sym, sym ∉ table.map Prod.snd → calls' sym = src.calls sym)
    (implements :
      ∀ num sym,
        (num, sym) ∈ table →
          ∀ world args mem out,
            src.syscalls.perform src.oracle world mem (BitVec.ofNat wordBits num :: args) =
                some out →
              Allowed num args out → calls' sym world args mem = some out) :
    ServiceSettingsAgree table Allowed src { src with calls := calls' } :=
  ⟨rfl, rfl, srcKeeps, srcKeeps, nonService, implements⟩

/-- Every system call executed during the first `steps` steps of running `fn` on `call` under
`setting` satisfies `Allowed`. This is proof-only evidence. -/
private def SyscallsAllowed {wordBits : Nat}
    (Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop)
    (setting : Setting Nat wordBits) (fn : Fn Nat) (call : CallInputs wordBits) (steps : Nat) :
    Prop :=
  ∀ entryState,
    fn.entry setting call.args call.mem call.world = some entryState →
      ∀ stepIdx mid,
        stepIdx < steps →
          runSteps setting fn.code stepIdx (.running entryState) = some (.running mid) →
          ∀ num rest dst out,
            fn.code[mid.pc]? = some (.syscall (.imm num :: rest) dst) →
              setting.syscalls.perform setting.oracle mid.world mid.mem
                  (BitVec.ofNat wordBits num :: Operand.evalList mid.vals rest) =
                some out →
              Allowed num (Operand.evalList mid.vals rest) out

private theorem noClobber_vals {wordBits : Nat} {st : Setting Nat wordBits}
    (keeps : ∀ slot, st.clobbered slot = false) (count : Nat) (vals : Nat → Word wordBits) :
    (fun slot => if st.clobbered slot then st.junk count slot else vals slot) = vals := by
  funext slot; simp [keeps slot]

private theorem step_callService {wordBits : Nat} {table : List (Nat × String)}
    {Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop} {fn fn' : Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {src dst : Setting Nat wordBits}
    (agree : ServiceSettingsAgree table Allowed src dst)
    (agreeCode : ∀ sym ∈ callSyms fn.code, dst.calls sym = src.calls sym)
    {state : State Nat wordBits} {config : Config Nat wordBits}
    (stepAllowed :
      ∀ num rest dstLoc out,
        fn.code[state.pc]? = some (.syscall (.imm num :: rest) dstLoc) →
          src.syscalls.perform src.oracle state.world state.mem
              (BitVec.ofNat wordBits num :: Operand.evalList state.vals rest) =
            some out →
          Allowed num (Operand.evalList state.vals rest) out)
    (hstep : step src fn.code state = some config) : step dst fn'.code state = some config := by
  cases found : fn.code[state.pc]? with
  | none =>
    rw [step_none src found] at hstep; cases hstep
  | some instr =>
    obtain ⟨instr', found', stepOk⟩ := callServiceFn_code_getElem? ok found
    rcases callService_ok stepOk with ⟨number, symbol, args, dstLoc, rfl, looked, _, rfl⟩ |
      ⟨notSyscall, rfl⟩
    · -- a system call lowered to a call of `symbol`
      rw [step_syscall src found] at hstep
      obtain ⟨outcome, perf, rest⟩ := Option.bind_eq_some_iff.mp hstep
      have perf' :
        src.syscalls.perform src.oracle state.world state.mem
            (BitVec.ofNat wordBits number :: Operand.evalList state.vals args) =
          some outcome := by
        simpa [Operand.evalList, Operand.eval] using perf
      obtain ⟨_, _, memTable, _⟩ := List.lookup_eq_some_iff.mp looked
      have callEq :=
        agree.implements number symbol (by simp [memTable]) state.world
          (Operand.evalList state.vals args) state.mem outcome perf'
          (stepAllowed number args dstLoc outcome found perf')
      rw [step_call dst found', callEq, noClobber_vals agree.dstKeeps]
      simpa using rest
    · -- any non-syscall instruction keeps its behaviour
      cases instr' with
      | call sym args dsts
        cCall =>
        rw [step_call src found, noClobber_vals agree.srcKeeps] at hstep
        rw [step_call dst found', agreeCode sym (mem_callSyms found), noClobber_vals agree.dstKeeps]
        exact hstep
      | syscall _ _ => exact absurd rfl (notSyscall _ _)
      | frameAddr dstLoc offset =>
        rw [step_frameAddr src found] at hstep
        rw [step_frameAddr dst found', agree.dataAddr]
        exact hstep
      | jmp _
      | jnz _ _
      | jcmp _ _ _ _
      | mov _ _
      | bin _ _ _ _
      | load _ _ _ _
      | store _ _ _ _
      | loadIdx _ _ _ _ _ _
      | storeIdx _ _ _ _ _ _
      | label _
      | tick _
      | ret _ => simpa [step, found, found', State.jump, callServiceFn_findLabel ok] using hstep

private theorem runSteps_callService {wordBits : Nat} {table : List (Nat × String)}
    {Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop} {fn fn' : Fn Nat}
    (ok : callServiceFn table fn = .ok fn') {src dst : Setting Nat wordBits}
    (agree : ServiceSettingsAgree table Allowed src dst)
    (agreeCode : ∀ sym ∈ callSyms fn.code, dst.calls sym = src.calls sym) :
    ∀ (steps : Nat) (state : State Nat wordBits) (config : Config Nat wordBits),
      (∀ stepIdx mid,
          stepIdx < steps →
            runSteps src fn.code stepIdx (.running state) = some (.running mid) →
            ∀ num rest dstLoc out,
              fn.code[mid.pc]? = some (.syscall (.imm num :: rest) dstLoc) →
                src.syscalls.perform src.oracle mid.world mid.mem
                    (BitVec.ofNat wordBits num :: Operand.evalList mid.vals rest) =
                  some out →
                Allowed num (Operand.evalList mid.vals rest) out) →
        runSteps src fn.code steps (.running state) = some config →
        runSteps dst fn'.code steps (.running state) = some config
  | 0, _, _, _, hrun => by simpa [runSteps] using hrun
  | steps + 1, state, config, allowed, hrun => by
    simp only [runSteps] at hrun ⊢
    cases hstep : step src fn.code state with
    | none =>
      rw [hstep] at hrun; cases hrun
    | some next =>
      rw [hstep] at hrun
      rw [step_callService ok agree agreeCode
          (fun num rest dstLoc out hinstr hperf =>
            allowed 0 state (Nat.zero_lt_succ steps) rfl num rest dstLoc out hinstr hperf)
          hstep]
      cases next with
      | returned _ => simpa using hrun
      | running
        nextState =>
        refine
          runSteps_callService ok agree agreeCode steps nextState config
            (fun stepIdx mid lt hmid => ?_) hrun
        exact
          allowed (stepIdx + 1) mid (Nat.succ_lt_succ lt) (by simpa [runSteps, hstep] using hmid)

/-- When `callServiceFn table fn = .ok fn'`, `dst` agrees with `src` on non-service symbols and
implements each `(num, sym)` in `table` under `Allowed`, and `fn` calls no service symbol directly,
every terminating `Lin.Fn.run` of `fn` whose executed syscalls satisfy `Allowed` is matched by
`Lin.Fn.run` of `fn'` with the same outcome, cost and step count. -/
private theorem callServiceFn_sound {wordBits : Nat}
    (Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop)
    {table : List (Nat × String)} {fn fn' : Fn Nat} (ok : callServiceFn table fn = .ok fn')
    {src dst : Setting Nat wordBits} (agree : ServiceSettingsAgree table Allowed src dst)
    (noServiceCalls : ∀ sym ∈ callSyms fn.code, sym ∉ table.map Prod.snd)
    (call : CallInputs wordBits) {steps : Nat} {out : Returned wordBits}
    (ran : fn.run src call.args call.mem call.world steps = some (.returned out))
    (syscallsOk : SyscallsAllowed Allowed src fn call steps) :
    fn'.run dst call.args call.mem call.world steps = some (.returned out) := by
  simp only [Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ran ⊢
  obtain ⟨entryState, hentry, inner, hrun, hleave⟩ := ran
  have hentry' : fn'.entry dst call.args call.mem call.world = some entryState := by
    simpa [Fn.entry, callServiceFn_dataBytes ok, callServiceFn_params ok, agree.dataAddr,
      agree.junkZero] using hentry
  have agreeCode : ∀ sym ∈ callSyms fn.code, dst.calls sym = src.calls sym := fun sym mem =>
    agree.nonService sym (noServiceCalls sym mem)
  exact
    ⟨entryState, hentry', inner,
      runSteps_callService ok agree agreeCode steps entryState inner (syscallsOk entryState hentry)
        hrun,
      by simpa [agree.dataAddr, callServiceFn_dataBytes ok] using hleave⟩

/-- When `fn` returns `out` under `src` and every step-bounded execution returning `out` satisfies
`Allowed`, `fn'` returns `out` under `dst` as well. -/
private theorem callServiceFn_runs {wordBits : Nat}
    (Allowed : Nat → List (BitVec wordBits) → CallOutcome wordBits → Prop)
    {table : List (Nat × String)} {fn fn' : Fn Nat} (ok : callServiceFn table fn = .ok fn')
    {src dst : Setting Nat wordBits} (agree : ServiceSettingsAgree table Allowed src dst)
    (noServiceCalls : ∀ sym ∈ callSyms fn.code, sym ∉ table.map Prod.snd)
    (call : CallInputs wordBits) {out : Returned wordBits}
    (runs : fn.Runs src call.args call.mem call.world out)
    (syscallsOk :
      ∀ steps,
        fn.run src call.args call.mem call.world steps = some (.returned out) →
          SyscallsAllowed Allowed src fn call steps) :
    fn'.Runs dst call.args call.mem call.world out := by
  obtain ⟨⟨steps, hrun⟩, hres⟩ := runs
  exact
    ⟨⟨steps, callServiceFn_sound Allowed ok agree noServiceCalls call hrun (syscallsOk steps hrun)⟩,
      callServiceFn_results ok ▸ hres⟩

end Millipede.Backend
