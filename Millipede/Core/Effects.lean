module

public import Millipede.Core.Program

@[expose] public section

/-!
# The extern symbols a term can call

`Exp.syms e` lists the symbols of the extern calls written in `e`, the bodies of its callees
included, since a Core call carries its callee's body. `Exp.denote_syms` says that a run of `e`,
under any oracle and from any world, only appends events whose symbol is in that list.

`e.NoCalls S` says that no run of `e` appends an event whose symbol is in `S`, and
`Program.NoCalls p S` says the same of every trace of a program. Both follow from `syms` by
kernel evaluation, through `Exp.noCalls_of_syms` and `Program.noCalls_of`. `mp def` and
`mp program` state them for the extern symbols of the capability classes a function or program
does not hold, which is what a capability token buys.

## Theorem map

The headline theorem is `Exp.denote_syms`, which rests on `World.call_adds` for an extern call,
`loopDenote_adds` for loops and `FEnv.Silent.get` for calls. `Exp.noCalls_of_syms` turns it into
`NoCalls` for a term, and `Program.noCalls_of` lifts `NoCalls` from `init` and `step` to every
trace of a program.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs}

/-- The extern symbols that `e` calls, callees included, with repeats. -/
def Exp.syms : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → List String
  | _, _, .atom _ => []
  | _, _, .let_ e₁ e₂ => e₁.syms ++ e₂.syms
  | _, _, .ite _ e₁ e₂ => e₁.syms ++ e₂.syms
  | _, _, .prim _ _ => []
  | _, _, .callB _ body _ => body.syms
  | _, _, .call _ _ => []
  | _, _, .ok _ => []
  | _, _, .err _ => []
  | _, _, .match_ _ eE eO => eE.syms ++ eO.syms
  | _, _, .ext sig _ => [sig.sym]
  | _, _, .extMut sig _ k => sig.sym :: k.syms
  | _, _, .mk _ _ => []
  | _, _, .read _ => []
  | _, _, .assign _ _ k => k.syms
  | _, _, .case _ _ eP eQ => eP.syms ++ eQ.syms
  | _, _, .put _ _ _ k => k.syms
  | _, _, .take (dflt := _) _ _ k => k.syms
  | _, _, .borrowShr _ body k => body.syms ++ k.syms
  | _, _, .borrowMut _ body k => body.syms ++ k.syms
  | _, _, .borrowMut2 _ body k => body.syms ++ k.syms
  | _, _, .callRefB _ _ body _ k => body.syms ++ k.syms
  | _, _, .callRef _ _ k => k.syms
  | _, _, .guard _ => []
  | _, _, .loop _ _ _ c body k => c.syms ++ body.syms ++ k.syms

/-- A function environment whose members append no events, so a call that names a member adds
no extern symbol. -/
def FEnv.Silent : {fnSigs : List FSig} → FEnv fnSigs → Prop
  | _, .nil => True
  | _, .cons f calleeSems => (∀ env w, (f env w).2.events = w.events) ∧ calleeSems.Silent

@[simp] theorem FEnv.silent_nil : FEnv.nil.Silent := trivial

theorem FEnv.Silent.get {s : FSig} : {fnSigs : List FSig} → {calleeSems : FEnv fnSigs} → calleeSems.Silent →
    (m : FMem s fnSigs) → ∀ env w, (calleeSems.get m env w).2.events = w.events
  | _, .cons _ _, h, .here, env, w => h.1 env w
  | _, .cons _ _, h, .there m, env, w => FEnv.Silent.get h.2 m env w

/-- The world `w'` is `w` with events appended, each of whose symbols satisfies `P`. -/
def World.Adds (P : String → Prop) (w w' : World) : Prop :=
  ∃ new, w'.events = w.events ++ new ∧ ∀ ev ∈ new, P ev.sym

theorem World.Adds.refl (P : String → Prop) (w : World) : World.Adds P w w :=
  ⟨[], by simp, by simp⟩

theorem World.Adds.trans {P : String → Prop} {w₁ w₂ w₃ : World} (h₁ : World.Adds P w₁ w₂)
    (h₂ : World.Adds P w₂ w₃) : World.Adds P w₁ w₃ := by
  obtain ⟨n₁, e₁, p₁⟩ := h₁
  obtain ⟨n₂, e₂, p₂⟩ := h₂
  exact ⟨n₁ ++ n₂, by simp [e₂, e₁], by grind⟩

theorem World.Adds.mono {P Q : String → Prop} {w w' : World} (h : World.Adds P w w')
    (hPQ : ∀ s, P s → Q s) : World.Adds Q w w' := by
  obtain ⟨n, e, p⟩ := h
  exact ⟨n, e, fun ev hm => hPQ _ (p ev hm)⟩

/-- An extern call appends at most its own event. -/
theorem World.call_adds (oracle : Oracle) (c : Call) (nr : Bool) (w : World) :
    World.Adds (· = c.sym) w (w.call oracle c nr).2 := by
  unfold World.call
  split
  · exact World.Adds.refl _ _
  · split <;> exact ⟨[_], rfl, by simp [Call.event]⟩

theorem loopDenote_adds {σ : Type} {P : String → Prop} (cond : UInt64 → σ → World → Bool × World)
    (body : UInt64 → σ → World → σ × World)
    (hc : ∀ i a w, World.Adds P w (cond i a w).2)
    (hb : ∀ i a w, World.Adds P w (body i a w).2) :
    ∀ n i acc w, World.Adds P w (loopDenote cond body n i acc w).2 := by
  intro n
  induction n with
  | zero => intro i acc w; exact World.Adds.refl _ _
  | succ n ih =>
    intro i acc w
    simp only [loopDenote]
    split
    · exact hc _ _ _
    · exact (hc _ _ _).trans ((hb _ _ _).trans (ih _ _ _))

/-- A run of `e` appends only events whose symbol is in `e.syms`, for every oracle. -/
theorem Exp.denote_syms (oracle : Oracle) (hS : calleeSems.Silent) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), World.Adds (· ∈ e.syms) w (e.denote oracle calleeSems env w).2 := by
  have l {P Q : String → Prop} {w w' : World} (h : World.Adds P w w') (hPQ : ∀ s, P s → Q s) :=
    h.mono hPQ
  induction e <;> intro env w
  case match_ s _ _ ihE ihO =>
    cases h : (s.denote env : Except _ _) <;>
      simp only [Exp.denote, h, Except.elim_error, Except.elim_ok, Exp.syms]
    · exact l (ihE _ _) (by simp_all)
    · exact l (ihO _ _) (by simp_all)
  case case s sp _ _ ihP ihQ =>
    cases h : sp.split (s.denote env) <;>
      simp only [Exp.denote, h, Sum.elim_inl, Sum.elim_inr, Exp.syms]
    · exact l (ihP _ _) (by simp_all)
    · exact l (ihQ _ _) (by simp_all)
  case ite c _ _ ih₁ ih₂ =>
    simp only [Exp.denote, Exp.syms]
    split
    · exact l (ih₁ _ _) (by simp_all)
    · exact l (ih₂ _ _) (by simp_all)
  case ext sig args =>
    exact l (World.call_adds _ _ _ _) (by simp [ExtSig.call, Exp.syms])
  case extMut sig args k ih =>
    simp only [Exp.denote, Exp.syms]
    refine World.Adds.trans (l (P := (· = sig.sym)) ?_ (by simp_all)) (l (ih _ _) (by simp_all))
    rw [World.ask_snd]; exact World.call_adds _ _ _ _
  case loop n cs init c body k ihc ihb ihk =>
    simp only [Exp.denote, Exp.syms]
    exact World.Adds.trans
      (l (loopDenote_adds (P := (· ∈ c.syms ++ body.syms))
        _ _ (fun _ _ _ => l (ihc _ _) (by simp_all)) (fun _ _ _ => l (ihb _ _) (by simp_all))
        _ _ _ _) (by grind))
      (l (ihk _ _) (by simp_all))
  case let_ ih₁ ih₂ =>
    exact (l (ih₁ _ _) (by simp_all [Exp.syms])).trans (l (ih₂ _ _) (by simp_all [Exp.syms]))
  case callB ih => exact l (ih _ _) (by simp [Exp.syms])
  case call m args =>
    exact ⟨[], by simp [Exp.denote, hS.get m], by simp⟩
  case callRef m args k ih =>
    simp only [Exp.denote, Exp.syms]
    refine World.Adds.trans (P := (· ∈ k.syms)) ⟨[], by simp [hS.get m], by simp⟩ (ih _ _)
  case assign ih => exact l (ih _ _) (by simp [Exp.syms])
  case put ih => exact l (ih _ _) (by simp [Exp.syms])
  case take ih => exact l (ih _ _) (by simp [Exp.syms])
  case borrowShr ih₁ ih₂ =>
    exact (l (ih₁ _ _) (by simp_all [Exp.syms])).trans (l (ih₂ _ _) (by simp_all [Exp.syms]))
  case borrowMut ih₁ ih₂ =>
    exact (l (ih₁ _ _) (by simp_all [Exp.syms])).trans (l (ih₂ _ _) (by simp_all [Exp.syms]))
  case borrowMut2 ih₁ ih₂ =>
    exact (l (ih₁ _ _) (by simp_all [Exp.syms])).trans (l (ih₂ _ _) (by simp_all [Exp.syms]))
  case callRefB ih₁ ih₂ =>
    exact (l (ih₁ _ _) (by simp_all [Exp.syms])).trans (l (ih₂ _ _) (by simp_all [Exp.syms]))
  all_goals exact World.Adds.refl _ _

/-- No run of `e`, under any oracle, from any world and environment, appends an event whose
symbol is in `calleeSems`. -/
def Exp.NoCalls {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (calleeSems : FEnv fnSigs) (ns : List String) : Prop :=
  ∀ (oracle : Oracle) (env : Env varTypes) (w : World), World.Adds (· ∉ ns) w (e.denote oracle calleeSems env w).2

/-- `e.NoCalls calleeSems ns` when no symbol of `e` is in `ns`, which the kernel decides. -/
theorem Exp.noCalls_of_syms (hS : calleeSems.Silent) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (ns : List String)
    (h : (e.syms.all fun s => !ns.contains s) = true) : e.NoCalls calleeSems ns := by
  intro oracle env w
  refine (e.denote_syms oracle hS env w).mono fun s hs => ?_
  have := List.all_eq_true.mp h s hs
  simpa using this

/-- No trace of `p`, under any oracle and after any number of steps, has an event whose symbol
is in `S`. -/
def Program.NoCalls (p : Program) (S : List String) : Prop :=
  ∀ (oracle : Oracle) (n : Nat), ∀ ev ∈ p.events oracle n, ev.sym ∉ S

/-- A program calls no symbol of `S` when neither `init` nor `step` does. -/
theorem Program.noCalls_of (p : Program) (S : List String) (hi : p.init.NoCalls .nil S)
    (hs : p.step.NoCalls .nil S) : p.NoCalls S := by
  intro oracle n
  induction n with
  | zero =>
    obtain ⟨new, he, hn⟩ := hi oracle .nil World.init
    intro ev hm
    simp only [Program.events, Program.run] at hm
    rw [he] at hm
    exact hn ev (by simpa [World.init] using hm)
  | succ n ih =>
    obtain ⟨new, he, hn⟩ := hs oracle (.cons (p.run oracle n).root .nil) (p.run oracle n).world
    intro ev hm
    simp only [Program.events, Program.run] at hm ih
    rw [he, List.mem_append] at hm
    rcases hm with hm | hm
    · exact ih ev hm
    · exact hn ev hm

/-- `true` if no extern call occurs in `e`, including inside the bodies of called functions. A call
by signature counts as pure, so a pure term is pure when its callees are. -/
def Exp.isPure : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.isPure && e₂.isPure
  | _, _, .ite _ e₁ e₂ => e₁.isPure && e₂.isPure
  | _, _, .prim _ _ => true
  | _, _, .callB _ body _ => body.isPure
  | _, _, .call _ _ => true
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.isPure && eO.isPure
  | _, _, .ext _ _ => false
  | _, _, .extMut _ _ _ => false
  | _, _, .mk _ _ => true
  | _, _, .read _ => true
  | _, _, .assign _ _ k => k.isPure
  | _, _, .case _ _ eP eQ => eP.isPure && eQ.isPure
  | _, _, .put _ _ _ k => k.isPure
  | _, _, .take (dflt := _) _ _ k => k.isPure
  | _, _, .borrowShr _ body k => body.isPure && k.isPure
  | _, _, .borrowMut _ body k => body.isPure && k.isPure
  | _, _, .borrowMut2 _ body k => body.isPure && k.isPure
  | _, _, .callRefB _ _ body _ k => body.isPure && k.isPure
  | _, _, .callRef _ _ k => k.isPure
  | _, _, .guard _ => true
  | _, _, .loop _ _ _ c body k => c.isPure && body.isPure && k.isPure

end Millipede
