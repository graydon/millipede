module

public import Millipede.Meta.Reach
public import Millipede.Top.Trace

@[expose] public section

/-!
# Abstract machines and their refinement by programs

An abstract machine says what a reactor may do, as a Lean value that mentions neither the
compiler nor the program's code. In a state it may make a call that the peer answers, and the
reply decides the next state, or it may end with a call that does not return, such as `exit`. A
run of the machine under a peer, given as an oracle, is a sequence of answered calls whose
replies are the oracle's answers, perhaps followed by a final call, and its trace is the events of
those calls.

A program refines a machine (`Program.Refines`) when, for every oracle and every number of steps,
its trace is the trace of a run of the machine under that oracle, a trace that ends with `exit`
is the whole trace of a run that ends with a final call, and a program that has not exited has
made at least one call per step. The last condition rules out a program that does nothing, which
would otherwise refine every machine.

`Program.Simulation.refines` derives the refinement once for every program and machine. It needs
a simulation, which is a relation between the program's root and the machine's state that the
contract of `init` establishes and the contract of `step` preserves for every oracle, where the
events of each step are a run of the machine from the related state. The contracts enter through
`p.reach`, which `mp program` derives from them. `SoundFor.refines` carries the
refinement to any bytes sound for the program. A deterministic machine has one run under each
oracle, so the trace of a program that refines it is a prefix of the machine's whole trace
(`AbsMachine.Det.prefix`).
-/

namespace Millipede

/-- The events of a list of answered calls. -/
def callEvents (as : List (Call × Reply)) : List Event := as.map fun a => a.1.event a.2

/-- The event of a call that does not return, which `World.call` records with the reply
`⟨0, [], 0⟩`. -/
def stopEvent (c : Call) : Event := c.event ⟨0, [], 0⟩

@[simp] theorem callEvents_nil : callEvents [] = [] := rfl

@[simp] theorem callEvents_cons (c : Call) (r : Reply) (as : List (Call × Reply)) :
    callEvents ((c, r) :: as) = c.event r :: callEvents as := rfl

@[simp] theorem callEvents_append (as bs : List (Call × Reply)) :
    callEvents (as ++ bs) = callEvents as ++ callEvents bs := List.map_append

@[simp] theorem callEvents_length (as : List (Call × Reply)) :
    (callEvents as).length = as.length := List.length_map _

/-- The answered calls `as` agree with the peer `oracle` after the history `h`: the reply to each
call is the oracle's answer to it, given the history and the events of the calls before it. -/
def Oracle.Agrees (oracle : Oracle) : List Event → List (Call × Reply) → Prop
  | _, [] => True
  | h, (c, r) :: as => r = oracle.answer h c ∧ oracle.Agrees (h ++ [c.event r]) as

theorem Oracle.agrees_append (oracle : Oracle) (h : List Event) (as bs : List (Call × Reply)) :
    oracle.Agrees h (as ++ bs) ↔ oracle.Agrees h as ∧ oracle.Agrees (h ++ callEvents as) bs := by
  induction as generalizing h with
  | nil => simp [Oracle.Agrees]
  | cons a as ih => obtain ⟨c, r⟩ := a; simp [Oracle.Agrees, ih, and_assoc]

/-- An abstract machine. `call σ c r σ'` says that in the state `σ` the machine may make the call
`c`, and that on the reply `r` it moves to `σ'`; `stop σ c` says that in `σ` it may end with the
call `c`, which does not return. -/
structure AbsMachine where
  State : Type
  init : State
  call : State → Call → Reply → State → Prop
  stop : State → Call → Prop

namespace AbsMachine

variable {M : AbsMachine}

/-- `M.Runs machState as machState'`: from `machState` the machine makes the answered calls `as` and
reaches `machState'`. -/
inductive Runs (M : AbsMachine) : M.State → List (Call × Reply) → M.State → Prop
  | nil (machState : M.State) : Runs M machState [] machState
  | cons {machState machState' machState'' : M.State} {c : Call} {r : Reply} {as : List (Call × Reply)} :
      M.call machState c r machState' → Runs M machState' as machState'' → Runs M machState ((c, r) :: as) machState''

theorem Runs.append {machState machState' machState'' : M.State} {as bs : List (Call × Reply)} (h₁ : M.Runs machState as machState')
    (h₂ : M.Runs machState' bs machState'') : M.Runs machState (as ++ bs) machState'' := by
  induction h₁ with
  | nil => exact h₂
  | cons hc _ ih => exact .cons hc (ih h₂)

theorem Runs.split {machState machState'' : M.State} {as bs : List (Call × Reply)} (h : M.Runs machState (as ++ bs) machState'') :
    ∃ machState', M.Runs machState as machState' ∧ M.Runs machState' bs machState'' := by
  induction as generalizing machState with
  | nil => exact ⟨machState, .nil machState, h⟩
  | cons a as ih =>
    cases h with
    | cons hc hr =>
      obtain ⟨machState', h1, h2⟩ := ih hr
      exact ⟨machState', .cons hc h1, h2⟩

/-- `M.Moves oracle h machState evs e Q`: from `machState`, after the history `h`, the machine makes
a run under the peer `oracle` whose events are `evs`. When `e` is false the run is answered calls to
a state where `Q` holds; when `e` is true it is answered calls and then a final call. -/
def Moves (M : AbsMachine) (oracle : Oracle) (h : List Event) (machState : M.State) (evs : List Event)
    (e : Bool) (Q : M.State → Prop) : Prop :=
  ∃ as machState', M.Runs machState as machState' ∧ oracle.Agrees h as ∧
    (e = false → evs = callEvents as ∧ Q machState') ∧
    (e = true → ∃ c, M.stop machState' c ∧ evs = callEvents as ++ [stopEvent c])

/-- `M.Accepts oracle t`: the events `t` are the trace of a run of the machine from its initial
state under the peer `oracle`, answered calls perhaps followed by a final call. -/
def Accepts (M : AbsMachine) (oracle : Oracle) (t : List Event) : Prop :=
  ∃ as symTab, M.Runs M.init as symTab ∧ oracle.Agrees [] as ∧
    (t = callEvents as ∨ ∃ c, M.stop symTab c ∧ t = callEvents as ++ [stopEvent c])

/-- `M.Complete oracle t`: the events `t` are the whole trace of a run of the machine from its
initial state under the peer `oracle` that ends with a final call. -/
def Complete (M : AbsMachine) (oracle : Oracle) (t : List Event) : Prop :=
  ∃ as symTab c, M.Runs M.init as symTab ∧ oracle.Agrees [] as ∧ M.stop symTab c ∧
    t = callEvents as ++ [stopEvent c]

theorem Complete.accepts {oracle : Oracle} {t : List Event} (h : M.Complete oracle t) : M.Accepts oracle t :=
  let ⟨as, symTab, c, hr, ha, hs, ht⟩ := h
  ⟨as, symTab, hr, ha, .inr ⟨c, hs, ht⟩⟩

/-- A prefix of an accepted trace is accepted: the machine's traces are closed under prefixes. -/
theorem Accepts.prefix {oracle : Oracle} {t t' : List Event} (h : M.Accepts oracle t) (hp : t' <+: t) :
    M.Accepts oracle t' := by
  obtain ⟨as, symTab, hr, ha, ht⟩ := h
  have hsub : ∀ k, M.Accepts oracle (callEvents (as.take k)) := fun k => by
    rw [← List.take_append_drop k as] at hr ha
    obtain ⟨symTab', h1, -⟩ := hr.split
    exact ⟨_, symTab', h1, ((oracle.agrees_append _ _ _).mp ha).1, .inl rfl⟩
  have hpre : ∀ {u : List Event}, u <+: callEvents as → M.Accepts oracle u := fun hu => by
    rw [List.prefix_iff_eq_take.mp hu, callEvents, ← List.map_take]; exact hsub _
  rcases ht with rfl | ⟨c, hs, rfl⟩
  · exact hpre hp
  · by_cases hl : t'.length ≤ (callEvents as).length
    · exact hpre (List.prefix_of_prefix_length_le hp (List.prefix_append _ _) hl)
    · have : t' = callEvents as ++ [stopEvent c] := hp.eq_of_length (by
        have := hp.length_le; simp at this hl ⊢; omega)
      exact this ▸ ⟨as, symTab, hr, ha, .inr ⟨c, hs, rfl⟩⟩

/-- A deterministic machine: in each state it makes at most one call, the state after an
answered call is determined by the reply, and a state that may end makes no answered call. -/
structure Det (M : AbsMachine) : Prop where
  call : ∀ {machState machState₁ machState₂ : M.State} {c c' : Call} {r r' : Reply}, M.call machState c r machState₁ →
    M.call machState c' r' machState₂ → c = c' ∧ (r = r' → machState₁ = machState₂)
  stop : ∀ {machState : M.State} {c c' : Call}, M.stop machState c → M.stop machState c' → c = c'
  stop_call : ∀ {machState machState' : M.State} {c c' : Call} {r : Reply}, M.stop machState c → ¬ M.call machState c' r machState'

/-- The deterministic machine that in the state `symTab` makes the call `next symTab`, a final call
when its flag is true, and moves to `after symTab r` on the reply `r`; with `next symTab = none` it
does nothing. -/
def ofFn {S : Type} (init : S) (next : S → Option (Call × Bool)) (after : S → Reply → S) :
    AbsMachine where
  State := S
  init := init
  call symTab c r symTab' := next symTab = some (c, false) ∧ symTab' = after symTab r
  stop symTab c := next symTab = some (c, true)

theorem ofFn_det {S : Type} (init : S) (next : S → Option (Call × Bool)) (after : S → Reply → S) :
    (ofFn init next after).Det where
  call h₁ h₂ := by
    obtain ⟨e₁, rfl⟩ := h₁; obtain ⟨e₂, rfl⟩ := h₂
    rw [e₁] at e₂; cases e₂; exact ⟨rfl, fun e => e ▸ rfl⟩
  stop h₁ h₂ := by
    change _ = _ at h₁ h₂; rw [h₁] at h₂; cases h₂; rfl
  stop_call h₁ h₂ := by
    obtain ⟨e₂, -⟩ := h₂; change _ = _ at h₁; rw [h₁] at e₂; cases e₂

/-- Under one peer a deterministic machine has one run: the trace of any run from `machState` after
the history `h` is a prefix of the whole trace of a run from `machState` that ends with a final
call. -/
theorem Det.prefix_run (hd : M.Det) {oracle : Oracle} {machState machState₁ machState₂ : M.State} {c₂ : Call}
    {as bs : List (Call × Reply)} {h t : List Event} (hr : M.Runs machState as machState₁) (ha : oracle.Agrees h as)
    (ht : t = callEvents as ∨ ∃ c, M.stop machState₁ c ∧ t = callEvents as ++ [stopEvent c])
    (hr' : M.Runs machState bs machState₂) (ha' : oracle.Agrees h bs) (hs : M.stop machState₂ c₂) :
    t <+: callEvents bs ++ [stopEvent c₂] := by
  induction hr generalizing h t bs with
  | nil machState =>
    rcases ht with rfl | ⟨c, hc, rfl⟩
    · exact List.nil_prefix
    · cases hr' with
      | nil => rw [hd.stop hc hs]; exact List.prefix_refl _
      | cons hc' _ => exact absurd hc' (hd.stop_call hc)
  | cons hc _ ih =>
    cases hr' with
    | nil => exact absurd hc (hd.stop_call hs)
    | cons hc' hr' =>
      obtain ⟨rfl, hσ⟩ := hd.call hc hc'
      obtain ⟨rfl, ha⟩ := ha
      obtain ⟨rfl, ha'⟩ := ha'
      cases hσ rfl
      rcases ht with rfl | ⟨c, hc'', rfl⟩
      · simpa using ih ha (.inl rfl) hr' ha'
      · simpa using ih ha (.inr ⟨c, hc'', rfl⟩) hr' ha'

/-- Every trace that a deterministic machine accepts under a peer is a prefix of its whole trace
under that peer. -/
theorem Det.prefix (hd : M.Det) {oracle : Oracle} {t T : List Event} (ht : M.Accepts oracle t)
    (hT : M.Complete oracle T) : t <+: T := by
  obtain ⟨as, symTab, hr, ha, ht⟩ := ht
  obtain ⟨bs, symTab', c, hr', ha', hs, rfl⟩ := hT
  exact hd.prefix_run hr ha ht hr' ha' hs

/-- A deterministic machine has at most one whole trace under each peer. -/
theorem Det.complete_eq (hd : M.Det) {oracle : Oracle} {t T : List Event} (ht : M.Complete oracle t)
    (hT : M.Complete oracle T) : t = T :=
  (hd.prefix ht.accepts hT).eq_of_length (Nat.le_antisymm (hd.prefix ht.accepts hT).length_le
    (hd.prefix hT.accepts ht).length_le)

end AbsMachine

/-- A simulation of the machine `M` by the program `p`, for relations `Ei` and `Es` that the
contracts of `init` and `step` satisfy under each oracle, as `p.initRel` and `p.stepRel` of
`mp program`. The relation `R` relates a root to a machine state. The events of `init` are a run of
the machine from its initial state to a state related to the root, or to a final call. The events of
a step from a root related to `symTab` are a run from `symTab` after the step's history, to a state
related to the root after the step or to a final call. `init` appends at most `pace0` events, and a
step at least one and at most `pace`. -/
structure Program.Simulation (p : Program) (M : AbsMachine)
    (Ei : Oracle → p.State.carrier → List Event → Bool → Prop)
    (Es : Oracle → p.State.carrier → List Event → List Event → Bool → p.State.carrier → Prop) where
  R : p.State.carrier → M.State → Prop
  pace0 : Nat
  pace : Nat
  init : ∀ oracle r evs e, Ei oracle r evs e → evs.length ≤ pace0 ∧ M.Moves oracle [] M.init evs e (R r)
  step : ∀ oracle r symTab h evs e r', R r symTab → Es oracle r h evs e r' →
    0 < evs.length ∧ evs.length ≤ pace ∧ M.Moves oracle h symTab evs e (R r')

/-- The program `p` refines the machine `M`: for every oracle `oracle` and number of steps `n`, the
trace is the trace of a run of `M` under `oracle`, the whole trace of a run that ends with a final
call once the program has exited, and before that at least `n` events long. -/
def Program.Refines (p : Program) (M : AbsMachine) : Prop :=
  ∀ oracle n, M.Accepts oracle (p.events oracle n) ∧ (p.halted oracle n = true → M.Complete oracle (p.events oracle n)) ∧
    (p.halted oracle n = false → n ≤ (p.events oracle n).length)

namespace Program.Simulation

variable {p : Program} {M : AbsMachine}
  {Ei : Oracle → p.State.carrier → List Event → Bool → Prop}
  {Es : Oracle → p.State.carrier → List Event → List Event → Bool → p.State.carrier → Prop}

/-- What a simulation says of a state that the contracts allow after `n` steps: before `exit` its
trace is a run of the machine to a state related to the root, at least `n` events long; after
`exit` it is the whole trace of a run that ends with a final call. The trace is at most
`pace0 + pace * n` events long. -/
theorem reach (S : p.Simulation M Ei Es) (oracle : Oracle) {n : Nat} {s : RunState p.State}
    (h : p.Reach (Ei oracle) (Es oracle) n s) :
    (s.world.halted = false → ∃ as symTab, M.Runs M.init as symTab ∧ oracle.Agrees [] as ∧
      s.world.events = callEvents as ∧ S.R s.root symTab ∧ n ≤ s.world.events.length) ∧
    (s.world.halted = true → M.Complete oracle s.world.events) ∧
    s.world.events.length ≤ S.pace0 + S.pace * n := by
  induction h with
  | init r evs e hi =>
    obtain ⟨hl, as, symTab, hr, ha, h1, h2⟩ := S.init oracle r evs e hi
    refine ⟨fun he => ?_, fun he => ?_, by simpa using hl⟩
    · obtain ⟨rfl, hR⟩ := h1 he
      exact ⟨as, symTab, hr, ha, rfl, hR, Nat.zero_le _⟩
    · obtain ⟨c, hs, rfl⟩ := h2 he
      exact ⟨as, symTab, c, hr, ha, hs, rfl⟩
  | step n r r' h evs e _ hE ih =>
    obtain ⟨as, symTab, hr, ha, rfl, hR, hn⟩ := ih.1 rfl
    obtain ⟨hpos, hle, bs, symTab', hr', ha', h1, h2⟩ := S.step oracle r symTab _ evs e r' hR hE
    have hra := hr.append hr'
    have haa := (oracle.agrees_append _ _ _).mpr ⟨ha, by simpa using ha'⟩
    refine ⟨fun he => ?_, fun he => ?_, ?_⟩
    · obtain ⟨rfl, hR'⟩ := h1 he
      exact ⟨_, symTab', hra, haa, by simp, hR', by simp at hn hpos ⊢; omega⟩
    · obtain ⟨c, hs, rfl⟩ := h2 he
      exact ⟨_, symTab', c, hra, haa, hs, by simp⟩
    · have := ih.2.2
      simp only [List.length_append, Nat.mul_succ] at this ⊢
      omega
  | halted n r r' w _ hw ih =>
    refine ⟨fun he => by simp_all, fun _ => ih.2.1 hw, ?_⟩
    have := ih.2.2
    simp only at this ⊢
    rw [Nat.mul_succ]
    omega

/-- A simulation gives the refinement, for every program whose states are those its contracts
allow, which `p.reach` of `mp program` states. -/
theorem refines (S : p.Simulation M Ei Es) (hr : ∀ oracle n, p.Reach (Ei oracle) (Es oracle) n (p.run oracle n)) :
    p.Refines M := by
  intro oracle n
  have h := S.reach oracle (hr oracle n)
  cases hx : p.halted oracle n
  · obtain ⟨as, symTab, hr, ha, he, -, hn⟩ := h.1 hx
    exact ⟨⟨as, symTab, hr, ha, .inl he⟩, ⟨fun h => (nomatch h), fun _ => hn⟩⟩
  · have hc := h.2.1 hx
    exact ⟨hc.accepts, ⟨fun _ => hc, fun h => nomatch h⟩⟩

/-- A simulation bounds the trace after `n` steps by `pace0 + pace * n` events. -/
theorem events_length_le (S : p.Simulation M Ei Es) (hr : ∀ oracle n, p.Reach (Ei oracle) (Es oracle) n (p.run oracle n))
    (oracle : Oracle) (n : Nat) : (p.events oracle n).length ≤ S.pace0 + S.pace * n :=
  (S.reach oracle (hr oracle n)).2.2

end Program.Simulation

/-- The trace after `m` steps is a prefix of the trace after `n ≥ m` steps. -/
theorem Program.events_prefix (p : Program) (oracle : Oracle) {m n : Nat} (h : m ≤ n) :
    p.events oracle m <+: p.events oracle n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    refine ih.trans ?_
    obtain ⟨new, he, -⟩ := Exp.denote_syms oracle FEnv.silent_nil p.step (.cons (p.run oracle _).root .nil) (p.run oracle _).world
    exact ⟨new, he.symm⟩

/-- A refinement carried to the bytes. When `bs` is sound for a program that refines `M`, the bytes
load, and for every oracle `oracle` the machine never gets stuck, every trace it shows is accepted
by `M` under `oracle`, and for every `n` it shows a trace of at least `n` events or the whole trace
of a run of `M` that ends with a final call. -/
theorem SoundFor.refines {t : Target} {p : Program} {bs : List UInt8} (hsound : SoundFor t p bs)
    {M : AbsMachine} (h : p.Refines M) :
    ∃ s₀, t.fmt.load bs = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run t s₀ oracle
        m.NeverStuck ∧ (∀ k, M.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ M.Complete oracle (m.trace k) := by
  obtain ⟨s₀, hl, hb⟩ := hsound.behaviour_of_events (fun oracle n => p.events oracle n)
    (fun _ _ => rfl)
  refine ⟨s₀, hl, fun oracle => ⟨(hb oracle).1, fun k => ?_, fun n => ?_⟩⟩
  · obtain ⟨m, hm⟩ := (hb oracle).2.1 k
    exact (h oracle m).1.prefix hm
  · obtain ⟨k, hk⟩ := (hb oracle).2.2 n
    refine ⟨k, ?_⟩
    cases hx : p.halted oracle n
    · exact .inl (Nat.le_trans ((h oracle n).2.2 hx) hk.length_le)
    · refine .inr ?_
      obtain ⟨m, hm⟩ := (hb oracle).2.1 k
      -- the trace after `n` steps is final, so the machine's trace is squeezed onto it
      have hfin : p.events oracle m <+: p.events oracle n := by
        by_cases hmn : m ≤ n
        · exact p.events_prefix oracle hmn
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hmn)
          simp only [Program.events, p.events_halted oracle n hx j]
          exact List.prefix_refl _
      have he := hk.eq_of_length (Nat.le_antisymm hk.length_le (hm.trans hfin).length_le)
      exact he ▸ (h oracle n).2.1 hx

/-- `SoundFor.refines` for the bytes `b` that a compiler `cc` satisfying the soundness statement for
`t` produced for the `Safe` program `p`. -/
theorem Program.Refines.behaviour {cc : Program → Target → Except String ByteArray} {t : Target}
    (hcc : CompileSound.Statement cc t) {p : Program} (hp : p.Safe) {M : AbsMachine}
    (h : p.Refines M) {b : ByteArray} (hc : cc p t = .ok b) :
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, let m := Machine.run t s₀ oracle
        m.NeverStuck ∧ (∀ k, M.Accepts oracle (m.trace k)) ∧
        ∀ n, ∃ k, n ≤ (m.trace k).length ∨ M.Complete oracle (m.trace k) :=
  SoundFor.refines (hcc p b hc hp) h

end Millipede
