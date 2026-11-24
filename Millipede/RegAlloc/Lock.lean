module

public import Millipede.Compile.Lin

@[expose] public section

/-!
# Refinements of Lin programs

A refinement `Lock P P' k c` is a relation of Lin states under which `P'` takes at most one step
for each step of `P`, with the same world and clock. The relation carries an index, which must
decrease on a step of `P` that `P'` matches with none, so `P'` cannot fall behind forever; a
lock-step refinement (`LockStep`), in which `P'` always takes one step, has the index `Unit`. A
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

/-! ## Refinements -/

/-- A refinement of Lin program `P` by `P'`. It is an indexed relation of states that holds
initially and is preserved by every step, which `P'` matches with one step or, when the index
decreases, with none, with equal worlds and clocks. It maps a reactor-step boundary, which is the
reactor loop's `jz` on a non-zero constant with an empty stack, to one, and keeps
well-formedness. It makes the stack bound no larger when `P'`'s frames are counted in the words of
a selection with `k` preserved and `c` caller-saved register locations (`Sel.frameW`). -/
structure Lock (P P' : Prog) (k c : Nat) where
  Idx : Type
  lt : Idx → Idx → Prop
  ltWf : WellFounded lt
  R : Idx → Lin.State → Lin.State → Prop
  init : ∃ i, R i P.init P'.init
  step : ∀ {κ ω i s t s'}, R i s t → Lin.step κ P ω s = some s' →
    (∃ j t', Lin.step κ P' ω t = some t' ∧ R j s' t') ∨ (∃ j, lt j i ∧ R j s' t)
  world : ∀ {i s t}, R i s t → t.world = s.world
  clock : ∀ {i s t}, R i s t → t.clock = s.clock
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
  step : ∀ {κ ω s t s'}, R s t → Lin.step κ P ω s = some s' →
    ∃ t', Lin.step κ P' ω t = some t' ∧ R s' t'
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
  step h hs := let ⟨t', ht, hR⟩ := L.step h hs; .inl ⟨(), t', ht, hR⟩
  world := L.world
  clock := L.clock
  boundary := L.boundary
  stackBytes := L.stackBytes
  wf := L.wf

/-- A self-simulation of `P` up to dead locations, which is a reflexive and transitive relation of
the states of `P` under which `P` steps in lock-step and which keeps the function, position and
world. Selection relates the machine to some state so related to the Lin state, so the machine
may leave a location that is dead at that point unsaved or destroyed. -/
structure Flex (P : Prog) where
  R : Lin.State → Lin.State → Prop
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c
  step : ∀ {κ ω s t s'}, R s t → Lin.step κ P ω s = some s' →
    ∃ t', Lin.step κ P ω t = some t' ∧ R s' t'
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
  clock := L.clock
  boundary := L.boundary
  stackBytes φ := Nat.le_trans (Sel.stackBytes_mono (φ₁ := φ.words k' c') (φ₂ := φ.words k c)
    (fun F => φ.mono (h F)) Q') (L.stackBytes φ)
  wf := L.wf

/-- A refinement counted in whole frames (`(k, 0)`: every location a word) fits every selection. -/
def anyKC {k₀ : Nat} (L : Lock Q Q' k₀ 0) (k c : Nat) : Lock Q Q' k c :=
  weaken L fun F => by simp only [Sel.frameW_zero]; exact Sel.frameW_le k c F

/-- A refinement counted in whole frames (`(0, 0)`), followed by another, is one: the first pass
changes no frame, so the second's stack bound in the words of `(k, c)` bounds the composition's.
The index is the second's index, then the first's: when the first's target steps and the second
matches it with none, the second's index decreases, and when the first's target does not step,
the second does not either and the first's index decreases. -/
def trans {Q'' : Prog} (L₁ : Lock Q Q' 0 0) (L₂ : Lock Q' Q'' k c) : Lock Q Q'' k c where
  Idx := L₂.Idx × L₁.Idx
  lt := Prod.Lex L₂.lt L₁.lt
  ltWf := (Prod.lex ⟨_, L₂.ltWf⟩ ⟨_, L₁.ltWf⟩).wf
  R i s u := ∃ t, L₁.R i.2 s t ∧ L₂.R i.1 t u
  init := let ⟨i₁, h₁⟩ := L₁.init; let ⟨i₂, h₂⟩ := L₂.init; ⟨(i₂, i₁), _, h₁, h₂⟩
  step {_ _ i _ _ _} h hs := by
    obtain ⟨t, h₁, h₂⟩ := h
    rcases L₁.step h₁ hs with ⟨j₁, t', ht, h₁'⟩ | ⟨j₁, hlt, h₁'⟩
    · rcases L₂.step h₂ ht with ⟨j₂, u', hu, h₂'⟩ | ⟨j₂, hlt, h₂'⟩
      · exact .inl ⟨(j₂, j₁), u', hu, t', h₁', h₂'⟩
      · exact .inr ⟨(j₂, j₁), Prod.Lex.left _ _ hlt, t', h₁', h₂'⟩
    · exact .inr ⟨(i.1, j₁), Prod.Lex.right _ hlt, t, h₁', h₂⟩
  world h := by obtain ⟨t, h₁, h₂⟩ := h; rw [L₂.world h₂, L₁.world h₁]
  clock h := by obtain ⟨t, h₁, h₂⟩ := h; rw [L₂.clock h₂, L₁.clock h₁]
  boundary h h1 h2 := by
    obtain ⟨t, h₁, h₂⟩ := h
    obtain ⟨ht1, ht2⟩ := L₁.boundary h₁ h1 h2
    exact L₂.boundary h₂ ht1 ht2
  stackBytes φ := by
    have h := L₁.stackBytes φ
    rw [show φ.words 0 0 = φ from FrameModel.words_zero φ 0] at h
    exact Nat.le_trans (L₂.stackBytes φ) h
  wf h := L₂.wf (L₁.wf h)

/-- The refinement as a forward simulation with factor `1`: one target step for each step, or
none while the index decreases. -/
def sim (κ : CostModel) (ω : Oracle) : FwdSim (Lin.sem κ Q) (Lin.sem κ Q') ω where
  Idx := L.Idx
  lt := L.lt
  wf := L.ltWf
  R := L.R
  factor := 1
  events_eq {_ s t} h := by show s.world.events = t.world.events; rw [L.world h]
  step {_ s t s'} hR hs := by
    rcases L.step hR hs with ⟨j, t', ht, hR'⟩ | ⟨j, hlt, hR'⟩
    · refine ⟨j, t', 1, Sem.run_one ht, hR', Or.inl Nat.one_pos, ?_⟩
      show t'.clock + 1 * s.clock ≤ t.clock + 1 * s'.clock
      rw [L.clock hR', L.clock hR]; omega
    · refine ⟨j, t, 0, rfl, hR', Or.inr hlt, ?_⟩
      show t.clock + 1 * s.clock ≤ t.clock + 1 * s'.clock
      rw [← L.clock hR', ← L.clock hR]; omega

theorem neverStuck (L : Lock Q Q' k c) (κ : CostModel) (ω : Oracle) (hs : (Lin.sem κ Q).NeverStuck ω Q.init) :
    (Lin.sem κ Q').NeverStuck ω Q'.init :=
  (L.sim κ ω).neverStuck (i := L.init.choose) L.init.choose_spec hs

theorem traceEq (L : Lock Q Q' k c) (κ : CostModel) (ω : Oracle) (hs : (Lin.sem κ Q).NeverStuck ω Q.init) :
    TraceEq ((Lin.sem κ Q).traceAt ω Q.init) ((Lin.sem κ Q').traceAt ω Q'.init) :=
  (L.sim κ ω).traceEq (Lin.sem_mono κ Q') (i := L.init.choose) L.init.choose_spec hs

end Lock

end Millipede.RegAlloc
