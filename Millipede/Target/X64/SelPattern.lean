module

public import Millipede.Target.X64.SelSim

/-!
# Where the pattern of a Lin instruction is

`pattern_at` finds the pattern of a Lin instruction among the selected instructions, at
`patternStart`, and says that the next pattern starts right after it. `select_ok` lists what
`select` checked of a function it accepts.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Lin (Loc)

/-- The code selected for two pieces of Lin code one after the other is the code of the first
and then the code of the second. -/
theorem selectCode_append_ok (ctx : SelCtx) :
    ∀ (first second : List (Lin.Instr (Loc Reg))) (pc : Nat) (code : List Instr),
      selectCode ctx pc (first ++ second) = .ok code →
      ∃ firstCode secondCode, selectCode ctx pc first = .ok firstCode ∧
        selectCode ctx (pc + first.length) second = .ok secondCode ∧
        code = firstCode ++ secondCode := by
  intro first second
  induction first with
  | nil => intro pc code h; exact ⟨[], code, rfl, by simpa using h, rfl⟩
  | cons instr rest ih =>
    intro pc code h
    simp only [List.cons_append, selectCode] at h
    cases hinstr : selectInstr ctx pc instr with
    | error e => simp [hinstr, bind, Except.bind] at h
    | ok instrCode =>
      cases hrest : selectCode ctx (pc + 1) (rest ++ second) with
      | error e => simp [hinstr, hrest, bind, Except.bind] at h
      | ok restCode =>
        simp only [hinstr, hrest, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨c1, c2, h1, h2, rfl⟩ := ih (pc + 1) restCode hrest
        refine ⟨instrCode ++ c1, c2, ?_, ?_, by rw [← h, List.append_assoc]⟩
        · simp [selectCode, hinstr, h1, bind, Except.bind, pure, Except.pure]
        · rw [← h2]; congr 1; simp; omega

/-- What `select` checked of a function it accepts, and the prologue and the patterns its
instructions are made of. This is proof-only evidence. -/
structure SelectOk (fn : Lin.Fn (Loc Reg)) (instrs : List Instr) : Prop where
  /-- every location is one selection accepts -/
  locs : ∀ loc ∈ usedLocsOf fn, locOk fn loc = true
  /-- at most two result words -/
  results : fn.results ≤ resultRegs.length
  /-- the liveness passed its check -/
  live : (SelCtx.ofFn fn).live.check fn.params = none
  /-- the instructions are the prologue and then the patterns -/
  code : ∃ pro body, prologue (SelCtx.ofFn fn) (fn.params.map (SelCtx.ofFn fn).spot) = .ok pro ∧
    selectCode (SelCtx.ofFn fn) 0 fn.code = .ok body ∧ instrs = pro ++ body

theorem select_ok {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (h : select fn = .ok instrs) :
    SelectOk fn instrs := by
  unfold select at h
  simp only [bind, Except.bind, pure, Except.pure, SelCtx.refuse] at h
  split at h
  · cases h
  rename_i noBad
  split at h
  · cases h
  rename_i fewResults
  split at h
  · cases h
  split at h
  · cases h
  rename_i noFault
  split at h
  · cases h
  rename_i pro hpro
  split at h
  · cases h
  rename_i body hbody
  cases h
  refine ⟨fun loc mem => ?_, by simpa using fewResults, ?_, pro, body, hpro, hbody, rfl⟩
  · cases hok : locOk fn loc
    · exact absurd (List.find?_eq_none.mp (by
        cases hf : List.find? (fun x => !locOk fn x) (usedLocsOf fn) with
        | none => rfl
        | some l => exact absurd hf (noBad l)) loc mem) (by simp [hok])
    · rfl
  · cases hc : (SelCtx.ofFn fn).live.check fn.params with
    | none => rfl
    | some fault => exact absurd hc (noFault fault)

/-- The code selected for one instruction is its pattern. -/
theorem selectCode_single (ctx : SelCtx) (pc : Nat) (instr : Lin.Instr (Loc Reg))
    (code : List Instr) (h : selectCode ctx pc [instr] = .ok code) :
    selectInstr ctx pc instr = .ok code := by
  simp only [selectCode, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · cases h; simp_all

/-- **The pattern of a Lin instruction sits at `patternStart`.** The instructions `select` gives
are the code before `patternStart fn pc`, the pattern of the Lin instruction at `pc`, and the code
after it, and the pattern of the next instruction starts right after this one. -/
theorem pattern_at {fn : Lin.Fn (Loc Reg)} {instrs : List Instr} (h : select fn = .ok instrs)
    {pc : Nat} {instr : Lin.Instr (Loc Reg)} (hget : fn.code[pc]? = some instr) :
    ∃ pat, selectInstr (SelCtx.ofFn fn) pc instr = .ok pat ∧
      (∃ before after, instrs = before ++ pat ++ after ∧ before.length = patternStart fn pc) ∧
      (∀ i (hi : i < pat.length), instrs[patternStart fn pc + i]? = some pat[i]) ∧
      patternStart fn (pc + 1) = patternStart fn pc + pat.length := by
  obtain ⟨-, -, -, pro, body, hpro, hbody, rfl⟩ := select_ok h
  have hpc : pc < fn.code.length := (List.getElem?_eq_some_iff.mp hget).1
  -- the code before the instruction and up to it are selected
  obtain ⟨upTo, after, hupTo, -, hbodyEq⟩ :=
    selectCode_append_ok _ (fn.code.take (pc + 1)) (fn.code.drop (pc + 1)) 0 body
      (by rw [List.take_append_drop]; exact hbody)
  have hsplit : fn.code.take (pc + 1) = fn.code.take pc ++ [instr] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hpc] at *
    simp_all
  rw [hsplit] at hupTo
  obtain ⟨before, pat, hbefore, hpat, rfl⟩ := selectCode_append_ok _ _ _ 0 upTo hupTo
  have hlen : (fn.code.take pc).length = pc := by simp; omega
  rw [hlen, Nat.zero_add] at hpat
  have hstart : patternStart fn pc = pro.length + before.length := by
    simp only [patternStart, hpro, hbefore, Except.toOption, Option.getD_some]
  refine ⟨pat, selectCode_single _ _ _ _ hpat, ⟨pro ++ before, after, ?_, ?_⟩, ?_, ?_⟩
  · simp [hbodyEq]
  · simp [hstart]
  · intro i hi
    rw [hstart, hbodyEq, show pro ++ (before ++ pat ++ after) = (pro ++ before) ++ (pat ++ after) by
      simp, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
    simp
  · simp only [patternStart, hpro, hbefore, hupTo, hsplit, Except.toOption, Option.getD_some,
      List.length_append]
    omega

end Millipede.X64
