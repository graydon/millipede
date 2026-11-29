module

public import Millipede.Compile.Lin

@[expose] public section

/-!
# Refinements of Lin programs

A refinement `Lock P P' k c` is a relation of Lin states under which `P'` takes some steps for
each step of `P`, with the same world, and the steps of `P'` advance its clock no more than the
step of `P` advances `P`'s. The relation carries an index, which must decrease on a step of `P`
that `P'` matches with none, so `P'` cannot fall behind forever; a lock-step refinement
(`LockStep`), in which `P'` always takes one step with an equal clock, has the index `Unit`. A
refinement also preserves the reactor boundary, makes the stack bound no larger when `P'`'s frames
are counted in the words of a selection with `k` preserved and `c` caller-saved register locations
(`Sel.frameW`, a caller-saved location has no word), and keeps well-formedness. The Lin-to-Lin
passes before selection are refinements, and the shared proof of selection takes one as a
parameter.
-/

namespace Millipede.Sel

/-! ## Frame words -/

/-- The stack words of a frame of `F` locations with `k` preserved and `c` caller-saved register
locations. Location `x < k` has the save word `x`, a caller-saved location `k ≤ x < k + c` has
none, and a slot `x ≥ k + c` is word `x - c`. -/
def frameW (k c F : Nat) : Nat := min F k + (F - (k + c))

theorem frameW_zero (k F : Nat) : frameW k 0 F = F := by unfold frameW; omega

theorem frameW_le (k c F : Nat) : frameW k c F ≤ F := by unfold frameW; omega

/-- A slot's word lies in its frame. -/
theorem slot_lt_frameW {k c F x : Nat} (hx : x < F) (hk : k + c ≤ x) : x - c < frameW k c F := by
  unfold frameW; omega

/-- A save word lies in its frame. -/
theorem save_lt_frameW {k c F x : Nat} (hx : x < min k F) : x < frameW k c F := by
  unfold frameW; omega

theorem frameW_mono (k c : Nat) {a b : Nat} (h : a ≤ b) : frameW k c a ≤ frameW k c b := by
  unfold frameW; omega

/-- A frame model composed with the frame words: a frame of `F` locations takes `φ` of its words. -/
def _root_.Millipede.FrameModel.words (φ : FrameModel) (k c : Nat) : FrameModel :=
  ⟨fun F => φ.frame (frameW k c F), fun h => φ.mono (frameW_mono k c h)⟩

theorem _root_.Millipede.FrameModel.words_le (φ : FrameModel) (k c F : Nat) : (φ.words k c).frame F ≤ φ.frame F :=
  φ.mono (frameW_le k c F)

@[simp] theorem _root_.Millipede.FrameModel.words_zero (φ : FrameModel) (k : Nat) : φ.words k 0 = φ := by
  cases φ; simp [FrameModel.words, frameW_zero]

/-- `callMax` is monotone in the callees' needs. -/
theorem callMax_mono {acc₁ acc₂ : List Nat} (h : ∀ i, acc₁.getD i 0 ≤ acc₂.getD i 0) :
    ∀ code, Lin.callMax acc₁ code ≤ Lin.callMax acc₂ code := by
  intro code; induction code with
  | nil => simp [Lin.callMax]
  | cons i is ih =>
    cases i with
    | call g _ _ => have := h g; simp only [Lin.callMax]; omega
    | ext => simp only [Lin.callMax]; omega
    | _ => simpa only [Lin.callMax] using ih

/-- `needsFrom` is monotone in the frame model and the needs before it. -/
theorem needsFrom_mono {φ₁ φ₂ : FrameModel} (h : ∀ F, φ₁.frame F ≤ φ₂.frame F) :
    ∀ (fs : List Lin.Fn) (acc₁ acc₂ : List Nat), acc₁.length = acc₂.length →
      (∀ i, acc₁.getD i 0 ≤ acc₂.getD i 0) →
      ∀ i, (Lin.needsFrom φ₁ acc₁ fs).getD i 0 ≤ (Lin.needsFrom φ₂ acc₂ fs).getD i 0 := by
  intro fs; induction fs with
  | nil => intro _ _ _ h; exact h
  | cons f fs ih =>
    intro acc₁ acc₂ hl ha
    apply ih
    · simp [hl]
    · intro i
      have h1 := h f.frame
      have h2 := callMax_mono ha f.code
      clear h ih
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
      split <;> split <;> simp_all [Lin.fnNeed, List.getElem?_singleton]
      · have := ha i; simp_all
      · split <;> simp; omega


/-- A frame model that charges no frame more makes the stack bound no larger. -/
theorem stackBytes_mono {φ₁ φ₂ : FrameModel} (h : ∀ F, φ₁.frame F ≤ φ₂.frame F) (P : Lin.Prog) :
    P.stackBytes φ₁ ≤ P.stackBytes φ₂ :=
  needsFrom_mono h P.funs [] [] rfl (fun _ => Nat.le_refl _) P.main

theorem stackBytes_words_le (φ : FrameModel) (k c : Nat) (P : Lin.Prog) :
    P.stackBytes (φ.words k c) ≤ P.stackBytes φ :=
  stackBytes_mono (FrameModel.words_le φ k c) P

end Millipede.Sel

namespace Millipede.RegAlloc

open Lin (Prog)

/-- The number of words function `g` returns, which is `0` for a missing function. -/
def retLen (P : Prog) (g : Nat) : Nat := ((P.funs[g]?).map fun f => f.ret.length).getD 0

theorem natAt_retLens_eq (P : Prog) : Lin.natAt P.retLens = retLen P := by
  funext g; simp [retLen]

/-! ## The stack bound of a rewritten program -/

theorem callMax_le (acc : List Nat) (B : Nat) :
    ∀ (code : List Lin.Instr), (∀ g args d, Lin.Instr.call g args d ∈ code → acc.getD g 0 ≤ B) →
      (∀ ins ∈ code, ins.cStack ≤ B) → Lin.callMax acc code ≤ B
  | [], _, _ => Nat.zero_le _
  | i :: is, h, hc => by
    have ih := callMax_le acc B is (fun g a d hm => h g a d (List.mem_cons_of_mem _ hm))
      (fun ins hm => hc ins (List.mem_cons_of_mem _ hm))
    cases i <;> simp only [Lin.callMax] <;> try exact ih
    · exact Nat.max_le.2 ⟨h _ _ _ List.mem_cons_self, ih⟩
    · exact Nat.max_le.2 ⟨hc _ List.mem_cons_self, ih⟩

/-- Rewriting a program's functions makes its stack bound no larger when every function's frame
costs no more under `φ'` than the original's under `φ`, every call in the rewritten code calls
a function that the original code calls, and every C call in it declares no more stack than some
C call of the original. -/
theorem stackBytes_le_of {φ φ' : FrameModel} {P P' : Prog} (hmain : P'.main = P.main)
    (hlen : P'.funs.length = P.funs.length)
    (hfn : ∀ (i : Nat) (fn fn' : Lin.Fn), P.funs[i]? = some fn → P'.funs[i]? = some fn' →
      φ'.frame fn'.frame ≤ φ.frame fn.frame ∧
      (∀ g args' d', Lin.Instr.call g args' d' ∈ fn'.code → ∃ args d, Lin.Instr.call g args d ∈ fn.code) ∧
      ∀ ins' ∈ fn'.code, 0 < ins'.cStack → ∃ ins ∈ fn.code, ins'.cStack ≤ ins.cStack) :
    P'.stackBytes φ' ≤ P.stackBytes φ := by
  have key : ∀ i, (Lin.needs φ' P'.funs).getD i 0 ≤ (Lin.needs φ P.funs).getD i 0 := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
    cases hf : P.funs[i]? with
    | none =>
      have hn : (Lin.needs φ' P'.funs)[i]? = none := by
        rw [List.getElem?_eq_none_iff, Lin.needs_length, hlen]; exact List.getElem?_eq_none_iff.1 hf
      simp [List.getD_eq_getElem?_getD, hn]
    | some fn =>
      obtain ⟨fn', hf'⟩ : ∃ fn', P'.funs[i]? = some fn' := by
        have : i < P.funs.length := (List.getElem?_eq_some_iff.1 hf).1
        exact ⟨_, List.getElem?_eq_getElem (hlen ▸ this)⟩
      obtain ⟨h1, hc, hx⟩ := hfn i fn fn' hf hf'
      simp only [List.getD_eq_getElem?_getD, Lin.needs_get φ _ _ _ hf, Lin.needs_get φ' _ _ _ hf',
        Option.getD_some, Lin.fnNeed]
      have h2 : Lin.callMax ((Lin.needs φ' P'.funs).take i) fn'.code ≤
          Lin.callMax ((Lin.needs φ P.funs).take i) fn.code := by
        refine callMax_le _ _ _ (fun g args' d' hm => ?_) fun ins' hm => ?_
        · obtain ⟨args, d, hm'⟩ := hc g args' d' hm
          refine Nat.le_trans ?_ (Lin.callMax_ge _ _ g args d hm')
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
          split
          · simpa [List.getD_eq_getElem?_getD] using ih g (by omega)
          · simp
        · rcases Nat.eq_zero_or_pos ins'.cStack with h0 | hpos
          · rw [h0]; exact Nat.zero_le _
          · obtain ⟨ins, hm', hle⟩ := hx ins' hm hpos
            exact Nat.le_trans hle (Lin.cStack_le_callMax _ _ _ hm')
      omega
  unfold Lin.Prog.stackBytes; rw [hmain]; exact key _

/-! ## Refinements -/

/-- A refinement of Lin program `P` by `P'`. It is an indexed relation of states that holds
initially and is preserved by every step, which `P'` matches with one or more steps that advance
its clock no more than the step of `P` advances `P`'s, or, when the index decreases, with none. Related states
have equal worlds. It maps a reactor-step boundary, which is the
reactor loop's `jz` on a non-zero constant with an empty stack, to one, and keeps
well-formedness. It makes the stack bound no larger when `P'`'s frames are counted in the words of
a selection with `k` preserved and `c` caller-saved register locations (`Sel.frameW`). -/
structure Lock (P P' : Prog) (k c : Nat) where
  Idx : Type
  lt : Idx → Idx → Prop
  ltWf : WellFounded lt
  R : Idx → Lin.State → Lin.State → Prop
  init : ∃ i, R i P.init P'.init
  step : ∀ {κ D ω i s t s'}, R i s t → Lin.step κ D P ω s = some s' →
    (∃ j t' n, 0 < n ∧ (Lin.sem κ D P').run ω t n = some t' ∧ R j s' t' ∧
      t'.clock + s.clock ≤ t.clock + s'.clock) ∨
      (∃ j, lt j i ∧ R j s' t)
  world : ∀ {i s t}, R i s t → t.world = s.world
  boundary : ∀ {i s t}, R i s t → s.stack = [] →
    (∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)) →
    t.stack = [] ∧ ∃ fn l, P'.funs[t.fn]? = some fn ∧ fn.code[t.pc]? = some (.jz (.imm 1) l)
  stackBytes : ∀ φ, P'.stackBytes (φ.words k c) ≤ P.stackBytes φ
  wf : P.Wf → P'.Wf

/-- A lock-step refinement: a relation under which `P'` takes one step for each step of `P`, with
the other laws of `Lock`. -/
structure LockStep (P P' : Prog) (k c : Nat) where
  R : Lin.State → Lin.State → Prop
  init : R P.init P'.init
  step : ∀ {κ D ω s t s'}, R s t → Lin.step κ D P ω s = some s' →
    ∃ t', Lin.step κ D P' ω t = some t' ∧ R s' t'
  world : ∀ {s t}, R s t → t.world = s.world
  clock : ∀ {s t}, R s t → t.clock = s.clock
  boundary : ∀ {s t}, R s t → s.stack = [] →
    (∃ fn l, P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some (.jz (.imm 1) l)) →
    t.stack = [] ∧ ∃ fn l, P'.funs[t.fn]? = some fn ∧ fn.code[t.pc]? = some (.jz (.imm 1) l)
  stackBytes : ∀ φ, P'.stackBytes (φ.words k c) ≤ P.stackBytes φ
  wf : P.Wf → P'.Wf

/-- A lock-step refinement is a refinement with the index `Unit`. -/
def LockStep.lock {P P' : Prog} {k c : Nat} (L : LockStep P P' k c) : Lock P P' k c where
  Idx := Unit
  lt _ _ := False
  ltWf := ⟨fun _ => ⟨_, fun _ h => h.elim⟩⟩
  R _ := L.R
  init := ⟨(), L.init⟩
  step h hs := let ⟨t', ht, hR⟩ := L.step h hs
    .inl ⟨(), t', 1, Nat.one_pos, Sem.run_one ht, hR, by rw [L.clock hR, L.clock h]; omega⟩
  world := L.world
  boundary := L.boundary
  stackBytes := L.stackBytes
  wf := L.wf

/-- A lock-step refinement follows a run of `P` with a run of `P'` of the same length. -/
theorem LockStep.run {P P' : Prog} {k c : Nat} (L : LockStep P P' k c) {κ : CostModel} {D : UInt64}
    {ω : Oracle} : ∀ (n : Nat) {s t s' : Lin.State}, L.R s t → (Lin.sem κ D P).run ω s n = some s' →
      ∃ t', (Lin.sem κ D P').run ω t n = some t' ∧ L.R s' t'
  | 0, _, _, _, h, hs => by cases hs; exact ⟨_, rfl, h⟩
  | n + 1, s, t, s', h, hs => by
    rw [Sem.run_succ] at hs
    cases h₁ : Lin.step κ D P ω s with
    | none => simp [h₁] at hs
    | some s₁ =>
      simp only [h₁, Option.bind_some] at hs
      obtain ⟨t₁, ht₁, hR₁⟩ := L.step h h₁
      obtain ⟨t', ht', hR'⟩ := L.run n hR₁ hs
      refine ⟨t', ?_, hR'⟩
      rw [Sem.run_succ]; show (Lin.step κ D P' ω t).bind _ = _; rw [ht₁]; exact ht'

/-- A self-simulation of `P` up to dead locations, which is a reflexive and transitive relation of
the states of `P` under which `P` steps in lock-step and which keeps the function, position and
world. Selection relates the machine to some state so related to the Lin state, so the machine
may leave a location that is dead at that point unsaved or destroyed. -/
structure Flex (P : Prog) where
  R : Lin.State → Lin.State → Prop
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c
  step : ∀ {κ D ω s t s'}, R s t → Lin.step κ D P ω s = some s' →
    ∃ t', Lin.step κ D P ω t = some t' ∧ R s' t'
  same : ∀ {s t}, R s t → t.fn = s.fn ∧ t.pc = s.pc ∧ t.world = s.world

namespace Lock

variable {Q Q' : Prog} {k c : Nat} (L : Lock Q Q' k c)

/-- The identity refinement. -/
def id (Q : Prog) (k c : Nat) : Lock Q Q k c := LockStep.lock
  { R := Eq
    init := rfl
    step := fun h hs => ⟨_, h ▸ hs, rfl⟩
    world := fun h => h ▸ rfl
    clock := fun h => h ▸ rfl
    boundary := fun h h1 h2 => h ▸ ⟨h1, h2⟩
    stackBytes := fun φ => Sel.stackBytes_words_le φ k c Q
    wf := fun h => h }

/-- A refinement whose frames fit in the words of `(k, c)` fits in those of any `(k', c')` that
give no frame more words. -/
def weaken (L : Lock Q Q' k c) {k' c' : Nat} (h : ∀ F, Sel.frameW k' c' F ≤ Sel.frameW k c F) :
    Lock Q Q' k' c' where
  Idx := L.Idx
  lt := L.lt
  ltWf := L.ltWf
  R := L.R
  init := L.init
  step := L.step
  world := L.world
  boundary := L.boundary
  stackBytes φ := Nat.le_trans (Sel.stackBytes_mono (φ₁ := φ.words k' c') (φ₂ := φ.words k c)
    (fun F => φ.mono (h F)) Q') (L.stackBytes φ)
  wf := L.wf

/-- The refinement as a forward simulation with factor `1`: some target steps for each step, or
none while the index decreases. -/
def sim (L : Lock Q Q' k c) (κ : CostModel) (D : UInt64) (ω : Oracle) : FwdSim (Lin.sem κ D Q) (Lin.sem κ D Q') ω where
  Idx := L.Idx
  lt := L.lt
  wf := L.ltWf
  R := L.R
  factor := 1
  events_eq {_ s t} h := by show s.world.events = t.world.events; rw [L.world h]
  step {_ s t s'} hR hs := by
    rcases L.step hR hs with ⟨j, t', n, hn, ht, hR', hc⟩ | ⟨j, hlt, hR'⟩
    · refine ⟨j, t', n, ht, hR', Or.inl hn, ?_⟩
      show t'.clock + 1 * s.clock ≤ t.clock + 1 * s'.clock
      omega
    · refine ⟨j, t, 0, rfl, hR', Or.inr hlt, ?_⟩
      show t.clock + 1 * s.clock ≤ t.clock + 1 * s'.clock
      have := (Lin.step_mono κ D Q ω s s' hs).2; omega

/-- Two refinements in sequence are one whose stack bound in the words of `(k, c)` is `hs`.
The index is the second's index, then the first's: when the first's target steps and the second
matches it with none, the second's index decreases, and when the first's target does not step,
the second does not either and the first's index decreases. -/
def transWith {Q'' : Prog} {k₁ c₁ k₂ c₂ : Nat} (L₁ : Lock Q Q' k₁ c₁) (L₂ : Lock Q' Q'' k₂ c₂)
    (hs : ∀ φ : FrameModel, Q''.stackBytes (φ.words k c) ≤ Q.stackBytes φ) : Lock Q Q'' k c where
  Idx := L₂.Idx × L₁.Idx
  lt := Prod.Lex (Relation.TransGen L₂.lt) L₁.lt
  ltWf := (Prod.lex ⟨_, L₂.ltWf.transGen⟩ ⟨_, L₁.ltWf⟩).wf
  R i s u := ∃ t, L₁.R i.2 s t ∧ L₂.R i.1 t u
  init := let ⟨i₁, h₁⟩ := L₁.init; let ⟨i₂, h₂⟩ := L₂.init; ⟨(i₂, i₁), _, h₁, h₂⟩
  step {κ D ω _ _ _ _} h hs := by
    obtain ⟨j, u', n, hu, hR, hn, hc⟩ := ((L₁.sim κ D ω).comp (L₂.sim κ D ω)).step h hs
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; cases hu
      exact .inr ⟨j, hn.resolve_left (Nat.lt_irrefl 0), hR⟩
    · exact .inl ⟨j, u', n, h0, hu, hR, by simpa [FwdSim.comp, sim] using hc⟩
  world h := by obtain ⟨t, h₁, h₂⟩ := h; rw [L₂.world h₂, L₁.world h₁]
  boundary h h1 h2 := by
    obtain ⟨t, h₁, h₂⟩ := h
    obtain ⟨ht1, ht2⟩ := L₁.boundary h₁ h1 h2
    exact L₂.boundary h₂ ht1 ht2
  stackBytes := hs
  wf h := L₂.wf (L₁.wf h)

/-- A refinement counted in whole frames (`(0, 0)`), followed by another, is one: the first pass
changes no frame, so the second's stack bound in the words of `(k, c)` bounds the composition's. -/
def trans {Q'' : Prog} (L₁ : Lock Q Q' 0 0) (L₂ : Lock Q' Q'' k c) : Lock Q Q'' k c :=
  L₁.transWith L₂ fun φ => by
    have h := L₁.stackBytes φ
    rw [show φ.words 0 0 = φ from FrameModel.words_zero φ 0] at h
    exact Nat.le_trans (L₂.stackBytes φ) h

/-- A refinement followed by one counted in whole frames is one: the second pass changes no
frame, so the first's stack bound in the words of `(k, c)` bounds the composition's. -/
def transZero {Q'' : Prog} (L₁ : Lock Q Q' k c) (L₂ : Lock Q' Q'' 0 0) : Lock Q Q'' k c :=
  L₁.transWith L₂ fun φ => by
    have h := L₂.stackBytes (φ.words k c)
    rw [show (φ.words k c).words 0 0 = φ.words k c from FrameModel.words_zero _ 0] at h
    exact Nat.le_trans h (L₁.stackBytes φ)

theorem neverStuck (L : Lock Q Q' k c) (κ : CostModel) (D : UInt64) (ω : Oracle) (hs : (Lin.sem κ D Q).NeverStuck ω Q.init) :
    (Lin.sem κ D Q').NeverStuck ω Q'.init :=
  (L.sim κ D ω).neverStuck (i := L.init.choose) L.init.choose_spec hs

theorem traceEq (L : Lock Q Q' k c) (κ : CostModel) (D : UInt64) (ω : Oracle) (hs : (Lin.sem κ D Q).NeverStuck ω Q.init) :
    TraceEq ((Lin.sem κ D Q).traceAt ω Q.init) ((Lin.sem κ D Q').traceAt ω Q'.init) :=
  (L.sim κ D ω).traceEq (Lin.sem_mono κ D Q') (i := L.init.choose) L.init.choose_spec hs

end Lock

end Millipede.RegAlloc
