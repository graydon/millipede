module

public import Millipede.Core.Effects

@[expose] public section

/-!
# Meanings that only append events

A function environment extends the events when each of its members, from every world and on every
argument, returns a world whose events start with the events it was given (`FEnv.Extends`). A run
of a Core term under such an environment only appends events, because an extern call appends at
most its own event and every other construct passes the world along, so a library's meaning
extends the events when its imports' meanings do.

## Theorem map

- `Exp.denote_extends`: a run of a term appends events, by induction over the term from
  `World.call_adds` and `loopDenote_adds`.
- `FEnv.Extends.pull` and `FLib.sem_extends`: a library's meaning extends the events when its
  imports' meanings do, from `Exp.denote_extends` member by member.
-/

namespace Millipede

/-- Every member of the environment, on every argument and from every world, returns a world whose
events start with the given world's. This is proof-only. -/
def FEnv.Extends : {fnSigs : List FSig} → FEnv fnSigs → Prop
  | _, .nil => True
  | _, .cons f calleeSems => (∀ env w, w.events <+: (f env w).2.events) ∧ calleeSems.Extends

@[simp] theorem FEnv.extends_nil : FEnv.nil.Extends := trivial

theorem FEnv.Extends.get {s : FSig} : {fnSigs : List FSig} → {calleeSems : FEnv fnSigs} → calleeSems.Extends →
    (m : FMem s fnSigs) → ∀ env w, w.events <+: (calleeSems.get m env w).2.events
  | _, .cons _ _, h, .here => h.1
  | _, .cons _ _, h, .there m => h.2.get m

/-- A world that appends events with any symbols is one whose events start with the first's. -/
theorem World.adds_true_iff {w w' : World} : World.Adds (fun _ => True) w w' ↔ w.events <+: w'.events :=
  ⟨fun ⟨new, h, _⟩ => ⟨new, h.symm⟩, fun ⟨new, h⟩ => ⟨new, h.symm, fun _ _ => trivial⟩⟩

/-- A run of `e` under an environment that extends the events only appends events, for every
oracle. The proof follows `Exp.denote_syms` with every symbol allowed. -/
theorem Exp.denote_extends {fnSigs : List FSig} {calleeSems : FEnv fnSigs} (oracle : Oracle)
    (hS : calleeSems.Extends) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), w.events <+: (e.denote oracle calleeSems env w).2.events := by
  suffices h : ∀ (env : Env varTypes) (w : World),
      World.Adds (fun _ => True) w (e.denote oracle calleeSems env w).2 from
    fun env w => World.adds_true_iff.1 (h env w)
  have hc : ∀ {s : FSig} (m : FMem s fnSigs) env w, World.Adds (fun _ => True) w (calleeSems.get m env w).2 :=
    fun m env w => World.adds_true_iff.2 (hS.get m env w)
  have l {w w' : World} {P : String → Prop} (h : World.Adds P w w') : World.Adds (fun _ => True) w w' :=
    h.mono fun _ _ => trivial
  induction e <;> intro env w
  case match_ s _ _ ihE ihO =>
    cases h : (s.denote env : Except _ _) <;>
      simp only [Exp.denote, h, Except.elim_error, Except.elim_ok]
    · exact ihE _ _
    · exact ihO _ _
  case case s sp _ _ ihP ihQ =>
    cases h : sp.split (s.denote env) <;> simp only [Exp.denote, h, Sum.elim_inl, Sum.elim_inr]
    · exact ihP _ _
    · exact ihQ _ _
  case ite ih₁ ih₂ =>
    simp only [Exp.denote]
    split
    · exact ih₁ _ _
    · exact ih₂ _ _
  case ext => exact l (World.call_adds _ _ _ _)
  case extMut sig _ _ ih =>
    simp only [Exp.denote]
    refine World.Adds.trans (l (P := (· = sig.sym)) ?_) (ih _ _)
    rw [World.ask_snd]; exact World.call_adds _ _ _ _
  case loop ihc ihb ihk =>
    simp only [Exp.denote]
    exact World.Adds.trans (loopDenote_adds _ _ (fun _ _ _ => ihc _ _) (fun _ _ _ => ihb _ _) _ _ _ _) (ihk _ _)
  case let_ ih₁ ih₂ => exact (ih₁ _ _).trans (ih₂ _ _)
  case callB ih => exact ih _ _
  case call m args => exact hc m _ _
  case callRef m args k ih =>
    simp only [Exp.denote]
    exact (hc m _ _).trans (ih _ _)
  case assign ih => exact ih _ _
  case put ih => exact ih _ _
  case take ih => exact ih _ _
  case borrowShr ih₁ ih₂ => exact (ih₁ _ _).trans (ih₂ _ _)
  case borrowMut ih₁ ih₂ => exact (ih₁ _ _).trans (ih₂ _ _)
  case borrowMut2 ih₁ ih₂ => exact (ih₁ _ _).trans (ih₂ _ _)
  case callRefB ih₁ ih₂ => exact (ih₁ _ _).trans (ih₂ _ _)
  all_goals exact World.Adds.refl _ _

/-- The members that a renaming picks out of an environment that extends the events extend them. -/
theorem FEnv.Extends.pull {fnSigs' : List FSig} {calleeSems : FEnv fnSigs'} (h : calleeSems.Extends) :
    {fnSigs : List FSig} → (fnRen : FRen fnSigs fnSigs') → (calleeSems.pull fnRen).Extends
  | _, .nil => trivial
  | _, .cons m fnRen => ⟨h.get m, FEnv.Extends.pull h fnRen⟩

/-- A library's meaning extends the events when its imports' meanings do, because each member is
the run of its body under the members before it (`Exp.denote_extends`). -/
theorem FLib.sem_extends (oracle : Oracle) {importSigs : List FSig} {calleeSems : FEnv importSigs}
    (h : calleeSems.Extends) : {fnSigs : List FSig} → (L : FLib importSigs fnSigs) → (L.sem oracle calleeSems).Extends
  | _, .nil => h
  | _, .cons L _ _ ρ b =>
    ⟨fun env w => Exp.denote_extends oracle ((FLib.sem_extends oracle h L).pull ρ) b env w,
      FLib.sem_extends oracle h L⟩

end Millipede
