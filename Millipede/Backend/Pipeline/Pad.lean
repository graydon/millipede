module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Padding code with `tick 0`

A pass that inserts instructions is checked in two parts: the code with a `tick 0` where each new
instruction will go, which runs as the old code does, and then the new code against that padded
code, index by index. This module gives the first part, for any pass.

`Padded code padded` says that `padded` is `code` with some `tick 0` inserted. `unpad` finds the
padded code of a new code: it lines the new code up with the old and puts a `tick 0` where a new
instruction matches none. `padded_keeps` says that the padded function returns what the function
returns: a run of the padded code takes the same steps with the inserted `tick 0` among them, which
charge nothing and only move on. Its step delegates to `Opt.LiveIdCtx.step_kept`.
-/

namespace Millipede.Backend

open Millipede.Lin

/-- The code `padded` is the code `code` with some `tick 0` inserted. This is a `Prop`. -/
public inductive Padded : List (Instr Nat) → List (Instr Nat) → Prop where
  /-- the empty code -/
  | nil : Padded [] []
  /-- an instruction of both codes -/
  |
  keep {code padded : List (Instr Nat)} (instr : Instr Nat) :
    Padded code padded → Padded (instr :: code) (instr :: padded)
  /-- an inserted `tick 0` -/
  | pad {code padded : List (Instr Nat)} : Padded code padded → Padded code (.tick 0 :: padded)

/-- The code `code` with a `tick 0` at each place of `code'` whose instruction does not match the
next one of `code` by `fits`, or `none` when `code'` runs out first. -/
public def unpad (fits : Instr Nat → Instr Nat → Bool) :
    List (Instr Nat) → List (Instr Nat) → Option (List (Instr Nat))
  | [], rest' => some (rest'.map fun _ => .tick 0)
  | _ :: _, [] => none
  | instr :: rest, instr' :: rest' =>
    if fits instr instr' then (unpad fits rest rest').map (instr :: ·)
    else (unpad fits (instr :: rest) rest').map (.tick 0 :: ·)

/-- What `unpad` gives is the old code padded, as long as the new code. -/
public theorem unpad_padded {fits : Instr Nat → Instr Nat → Bool} :
    ∀ {code code' padded : List (Instr Nat)},
      unpad fits code code' = some padded → Padded code padded ∧ padded.length = code'.length
  | [], code', padded, h => by
    simp only [unpad, Option.some.injEq] at h
    subst h
    refine ⟨?_, by simp⟩
    induction code' with
    | nil => exact .nil
    | cons _ _ ih => exact .pad ih
  | _ :: _, [], _, h => by simp [unpad] at h
  | instr :: rest, instr' :: rest', padded, h => by
    simp only [unpad] at h
    split at h <;> obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h <;>
      obtain ⟨pad, len⟩ := unpad_padded hp
    · exact ⟨.keep instr pad, by simp [len]⟩
    · exact ⟨.pad pad, by simp [len]⟩

/-- Result of inverting `Padded (instr :: rest) padded`. This is proof-only evidence. -/
private structure ConsInvOut (padded : List (Instr Nat)) (instr : Instr Nat)
    (rest : List (Instr Nat)) (n : Nat) (rest' : List (Instr Nat)) : Prop where
  /-- `padded` consists of `n` leading `tick 0` instructions followed by `instr :: rest'` -/
  paddedEq : padded = List.replicate n (.tick 0) ++ instr :: rest'
  /-- the tails `rest` and `rest'` remain padded -/
  restPad : Padded rest rest'

/-- An instruction of the old code is the next one of the padded code after some `tick 0`. -/
private theorem Padded.cons_inv {code padded : List (Instr Nat)} (pad : Padded code padded) :
    ∀ {instr : Instr Nat} {rest : List (Instr Nat)},
      code = instr :: rest →
        ∃ (n : Nat) (rest' : List (Instr Nat)), ConsInvOut padded instr rest n rest' := by
  induction pad with
  | nil =>
    intro _ _ h
    cases h
  | keep instr pad _ =>
    intro _ _ h
    cases h
    exact ⟨0, _, ⟨rfl, pad⟩⟩
  | pad _ ih =>
    intro _ _ h
    obtain ⟨n, rest', out⟩ := ih h
    exact ⟨n + 1, rest', ⟨by simp [List.replicate_succ, out.paddedEq], out.restPad⟩⟩

/-- A label the old code finds is found in the padded code where the rest of the codes are padded
alike. -/
public theorem Padded.findLabel {code padded : List (Instr Nat)} (pad : Padded code padded)
    {l p : Nat} (found : findLabel code l = some p) :
    ∃ j, Lin.findLabel padded l = some j ∧ Padded (code.drop p) (padded.drop j) := by
  induction pad generalizing p with
  | nil => simp [Lin.findLabel] at found
  | keep instr pad ih =>
    rw [findLabel_cons] at found ⊢
    split at found
    · rename_i isLabel
      cases found
      exact ⟨0, by simp [isLabel], .keep instr pad⟩
    · rename_i notLabel
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨j, hj, rest⟩ := ih hq
      exact ⟨j + 1, by simp [notLabel, hj], by simpa using rest⟩
  | pad _ ih =>
    obtain ⟨j, hj, rest⟩ := ih found
    exact ⟨j + 1, by simp [findLabel_cons, labelOf, hj], by simpa using rest⟩

/-! ## Keeping what a function returns -/

section Keeps

variable {width : Nat}

/-- Running `n` instructions `tick 0` only moves on. -/
private theorem runSteps_ticks (setting : Setting Nat width) {code : List (Instr Nat)} :
    ∀ (n : Nat) (state : State Nat width),
      (∀ i < n, code[state.pc + i]? = some (.tick 0)) →
        runSteps setting code n (.running state) = some (.running { state with pc := state.pc + n })
  | 0, state, _ => by simp [runSteps]
  | n + 1, state, ticks => by
    simp only [runSteps, step_tick setting (by simpa using ticks 0 (by omega)), Nat.add_zero]
    have rest :=
      runSteps_ticks setting n { state with pc := state.pc + 1 } fun i lt => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using ticks (i + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using rest

/-- The instruction at an index of a code, past some inserted `tick 0` in the padded code. This is
proof-only evidence. -/
public structure PadsBefore (padded : List (Instr Nat)) (j n : Nat) (instr : Instr Nat) : Prop where
  /-- the inserted instructions -/
  ticks : ∀ i < n, padded[j + i]? = some (.tick 0)
  /-- the instruction after them -/
  at_ : padded[j + n]? = some instr

/-- Where the old code is at an instruction, the padded code reaches it past some `tick 0`, and
the rest of the codes after it are padded alike. -/
public theorem Padded.at_ {code padded : List (Instr Nat)} {p j : Nat} {instr : Instr Nat}
    (pad : Padded (code.drop p) (padded.drop j)) (h : code[p]? = some instr) :
    ∃ n, PadsBefore padded j n instr ∧ Padded (code.drop (p + 1)) (padded.drop (j + n + 1)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have split : code.drop p = instr :: code.drop (p + 1) := by rw [List.drop_eq_getElem_cons lt, eq]
  obtain ⟨n, rest', out⟩ := pad.cons_inv split
  have get : ∀ i, padded[j + i]? = (List.replicate n (Instr.tick 0) ++ instr :: rest')[i]? := by
    intro i
    rw [← out.paddedEq, List.getElem?_drop]
  refine ⟨n, ⟨fun i lt => ?_, ?_⟩, ?_⟩
  · have hLt : i < (List.replicate n (Instr.tick 0 : Instr Nat)).length := by
      rw [List.length_replicate]
      exact lt
    rw [get, List.getElem?_append_left hLt, List.getElem?_replicate, ite_eq_left (by omega)]
  · have hLe : (List.replicate n (Instr.tick 0 : Instr Nat)).length ≤ n := by
      rw [List.length_replicate]
      exact Nat.le_refl _
    rw [get, List.getElem?_append_right hLe, List.length_replicate, Nat.sub_self]
    rfl
  · have dropN : (padded.drop j).drop (n + 1) = rest' := by
      rw [out.paddedEq, ← List.drop_drop, List.drop_left' (List.length_replicate ..)]
      rfl
    rw [Nat.add_assoc j n 1, ← List.drop_drop (l := padded), dropN]
    exact out.restPad

/-- Padding a function's code keeps what it returns. -/
public theorem padded_keeps (fn : Fn Nat) {padded : List (Instr Nat)}
    (pad : Padded fn.code padded) : Opt.Keeps width fn (Opt.withCode fn padded) :=
  Opt.keeps_of_runSteps fun setting state steps _ pc h => by
    let sim : Opt.CfgSim Nat Nat width :=
      { srcSetting := setting, dstSetting := setting, srcCode := fn.code, dstCode := padded,
        Inv := fun s s' =>
          s' = { s with pc := s'.pc } ∧ Padded (fn.code.drop s.pc) (padded.drop s'.pc),
        stepSim := fun s s' config ⟨hEq, rest⟩ hstep => by
          cases hc : fn.code[s.pc]? with
          | none => simp [step_none setting hc] at hstep
          | some instr =>
            obtain ⟨n, pads, rest'⟩ := rest.at_ hc
            have ticks := runSteps_ticks setting n s' pads.ticks
            let lc : Opt.LiveIdCtx width :=
              { flab := id, setting, code := fn.code, code' := padded, old := s,
                new := { s' with pc := s'.pc + n }, instr, outVals := fun _ => True }
            have pre : Opt.LiveIdPre lc :=
              { mem := by
                  dsimp only [lc]
                  rw [hEq]
                world := by
                  dsimp only [lc]
                  rw [hEq]
                cost := by
                  dsimp only [lc]
                  rw [hEq]
                calls := by
                  dsimp only [lc]
                  rw [hEq]
                atOld := hc
                atNew := by simpa [lc] using pads.at_
                reads := fun _ _ => by
                  dsimp only [lc]
                  rw [hEq]
                labels := fun _ _ _ hp => (pad.findLabel hp).imp fun _ found => found.1
                closed := fun _ _ =>
                  .inr
                    (by
                      dsimp only [lc]
                      rw [hEq]) }
            have hOut := lc.step_kept pre hstep
            cases config with
            | returned out =>
              dsimp only [Opt.LiveKeptOut, Opt.LiveIdCtx.toRel, lc] at hOut
              exact
                ⟨n + 1, .returned out, by
                  rw [runSteps_add, ticks]
                  simp [runSteps, hOut], rfl⟩
            | running next =>
              obtain ⟨next', out⟩ := hOut
              have hstep' :
                step setting padded { s' with pc := s'.pc + n } = some (.running next') :=
                out.stepped
              refine
                ⟨n + 1, .running next', by
                  rw [runSteps_add, ticks]
                  simp [runSteps, hstep'], ?_, ?_⟩
              · have hvals : next'.vals = next.vals := funext fun x => out.vals x trivial
                have heq := out.eq_with_pc_vals
                rw [hvals] at heq
                exact heq
              · cases out.pcMode with
                | fallthrough fall fall'
                  _ =>
                  dsimp only [lc, Opt.LiveIdCtx.toRel] at fall fall'
                  rw [fall, fall']
                  exact rest'
                | jumped l _ found
                  found' =>
                  dsimp only [lc, Opt.LiveIdCtx.toRel, id_eq] at found found'
                  obtain ⟨j', hj', padded'⟩ := pad.findLabel found
                  rw [found'] at hj'
                  cases hj'
                  exact padded' }
    exact sim.runSteps_returned ⟨rfl, by simpa [pc] using pad⟩ h

end Keeps

end Millipede.Backend
