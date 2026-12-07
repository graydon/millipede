module

public import Millipede.Target.X64.SelOk
public import Millipede.Backend.SelCompose

/-!
# x86-64 selection is correct

`select_correct` proves `SelectCorrect`, the statement of `SelectCorrect.lean` that the linker's
proofs use, from `Backend.select_correct` for `target`. The two statements say the same thing in
two spellings: x86-64's names `rsp` at the return address and reads stack words through `rspMem`,
and the generic one names the stack pointer and reads words with `SelTarget.wordAt`.
`realises_iff` and `calleesRealise_iff` translate between them, from `stepN_eq`, `codeIn_iff`,
`entryOk_iff` and `exitOk_iff`.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend

/-- x86-64's machine runs are the target's. -/
theorem stepN_eq (env : MachEnv) : ∀ steps state, stepN env steps state = target.stepN env steps state
  | 0, _ => rfl
  | steps + 1, state => by
    show (step env state).bind (stepN env steps) = (step env state).bind (target.stepN env steps)
    congr 1
    exact funext (stepN_eq env steps)

/-- x86-64's placed code is the target's. -/
theorem codeIn_iff {env : MachEnv} {mem : Memory} {code : List CodePiece} :
    CodeIn env mem code ↔ target.CodeIn env mem code :=
  ⟨fun h piece hp => let c := h piece hp; ⟨c.1, c.2, c.3, c.4⟩,
    fun h piece hp => let c := h piece hp; ⟨c.1, c.2, c.3, c.4⟩⟩

/-- The stack word at `8 * (k + 1)` from `rsp` is the word at `8 * k` from the caller's `rsp`. -/
theorem load_stackArg {state : MachState} {rsp : BitVec 64} (held : state.regs .rsp = some rsp)
    (k : Nat) :
    state.load 8 (rspMem (8 * (k + 1))) = target.wordAt state (rsp + BitVec.ofNat 64 8) (8 * k) := by
  have sum : rsp + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * k) =
      rsp + BitVec.ofNat 64 (8 * (k + 1)) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 8 + 8 * k = 8 * (k + 1) by omega]
  have held' : target.regs state target.sp = some rsp := held
  rw [show rspMem (8 * (k + 1)) = Sel.slotMem (8 * (k + 1)) from rfl, ← Sel.spotValue_slot]
  simp only [SelTarget.spotValue, held', Option.bind_some, SelTarget.wordAt, sum]

/-- x86-64's entry under the C convention is the target's. -/
theorem entryOk_iff {addr : Nat} {args : List (BitVec 64)} {retAddr : BitVec 64} {need : Nat}
    {state : MachState} {rsp : BitVec 64} :
    EntryOk addr args retAddr need state rsp ↔ target.EntryOk addr args retAddr need state rsp := by
  constructor
  · intro h
    exact ⟨h.rip, h.running, h.rspAt, h.aligned, h.retAt, ⟨h.regArgs, fun i hi le => by
        have := h.stackArgs i hi le
        rwa [show i - argRegs.length + 1 = (i - argRegs.length) + 1 from rfl,
          load_stackArg h.rspAt] at this⟩, h.savedDefined, h.stackRoom, h.noWrap⟩
  · intro h
    exact ⟨h.pc, h.running, h.spAt, h.aligned, h.retAt, h.args.regArgs, fun i hi le => by
        rw [load_stackArg h.spAt]; exact h.args.stackArgs i hi le,
      h.keptDefined, h.stackRoom, h.noWrap⟩

/-- x86-64's return from a call is the target's. -/
theorem exitOk_iff {entry : MachState} {rsp retAddr : BitVec 64} {need : Nat} {hidden : Nat → Bool}
    {outcome : CallOutcome 64} {final : MachState} :
    ExitOk entry rsp retAddr need hidden outcome final ↔
      target.ExitOk entry rsp retAddr need hidden outcome final :=
  ⟨fun h => ⟨h.rip, h.running, h.rspPopped, h.saved, h.results, h.world, h.mem, h.regions,
      h.defined, h.readable, h.writable⟩,
    fun h => ⟨h.pc, h.running, h.spKept, h.kept, h.results, h.world, h.mem, h.regions, h.defined,
      h.readable, h.writable⟩⟩

/-- x86-64's `Realises` is the target's. -/
theorem realises_iff {env : MachEnv} {code : List CodePiece} {addr need : Nat}
    {meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop} :
    Realises env code addr need meaning ↔ target.Realises env code addr need meaning := by
  have within : ∀ entry steps low high,
      RspWithin env entry steps low high ↔ target.SpWithin env entry steps low high := by
    intro entry steps low high
    unfold RspWithin SelTarget.SpWithin SelTarget.SpIn
    simp only [stepN_eq]
    rfl
  constructor
  · intro h entry rsp retAddr args linMem hidden outcome codeIn ok view defined holds
    obtain ⟨steps, final, ran, done, bound⟩ :=
      h entry rsp retAddr args linMem hidden outcome (codeIn_iff.mpr codeIn) (entryOk_iff.mpr ok)
        view defined holds
    exact ⟨steps, final, (stepN_eq env steps entry) ▸ ran,
      done.imp exitOk_iff.mp fun e => ⟨e.1, e.2, e.3⟩, (within _ _ _ _).mp bound⟩
  · intro h entry rsp retAddr args linMem hidden outcome codeIn ok view defined holds
    obtain ⟨steps, final, ran, done, bound⟩ :=
      h entry rsp retAddr args linMem hidden outcome (codeIn_iff.mp codeIn) (entryOk_iff.mp ok)
        view defined holds
    exact ⟨steps, final, (stepN_eq env steps entry).symm ▸ ran,
      done.imp exitOk_iff.mpr fun e => ⟨e.1, e.2, e.3⟩, (within _ _ _ _).mpr bound⟩

/-- x86-64's callees meet Lin's call environment as the target's do. -/
theorem calleesRealise_iff {env : MachEnv} {placement : Placement} {calls : CallEnv 64}
    {syms : List String} :
    CalleesRealise env placement calls syms ↔ target.CalleesRealise env placement calls syms := by
  constructor
  · intro h
    refine ⟨fun sym hs addr ha hc => realises_iff.mp (h.realise sym hs addr ha ?_),
      fun sym hs addr meaning ha hc => ?_, h.appends, h.keepsRegions, h.stackRoom⟩
    · simpa [target] using hc
    · simp only [target, Option.map_eq_some_iff] at hc
      obtain ⟨entry, he, rfl⟩ := hc
      exact h.realiseC sym hs addr entry ha he
  · intro h
    refine ⟨fun sym hs addr ha hc => realises_iff.mpr (h.realise sym hs addr ha (by simp [target, hc])),
      fun sym hs addr entry ha he => h.realiseC sym hs addr _ ha (by simp [target, he]),
      h.appends, h.keepsRegions, h.stackRoom⟩

/-- **Selection is correct**: when `select` accepts a Lin function and the assembler assembles its
instructions, the patched bytes placed in executable memory realise the function's Lin meaning,
with the stack `stackNeed` gives, provided the symbols its `call` instructions name realise theirs.
It is `Backend.select_correct` for `target`, read through `realises_iff` and
`calleesRealise_iff`. -/
theorem select_correct : SelectCorrect := by
  intro fn instrs asm env placement bytes calls selected assembled patched placed callees
  have need : stackNeed placement fn = target.stackNeed placement fn := by
    unfold stackNeed SelTarget.stackNeed SelTarget.frameOf Frame.ofFn
    congr 3
    funext instr
    cases instr <;> rfl
  have meaning : linMeaning env.oracle env.syscalls calls fn =
      target.linMeaning (target.oracle env) (target.syscalls env) calls fn := rfl
  rw [need, meaning]
  exact realises_iff.mpr (Backend.select_correct target Sel.laws Sel.patterns fn instrs asm env
    placement bytes calls selected assembled (Nat.mod_one _) patched placed
    (calleesRealise_iff.mp callees))

end Millipede.X64
