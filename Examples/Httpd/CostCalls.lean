module

public import Examples.Httpd.CostLib
public import Millipede.Core.Safe
meta import Examples.Httpd.CostLib
meta import Millipede.Core.Safe

@[expose] public section

/-!
# Charging the calls of one function by a bound on its runs

`Exp.CallsWithin ω κ n c e` says that every run of a call in `e` of an instance of the definition
`n`, from arguments that meet the callee's precondition, takes at most `c` steps. A run of `e` that
meets its obligations `Exp.safe` then takes at most `e.costOv κ (ovAt n c)` steps, by
`Exp.exec_steps_le_costOv`, so a function's bound with the calls of a search or a loop charged by
their contracts follows from the contracts and the program's safety.
-/

namespace Millipede

/-- Every call in `e` of an instance of `n` takes at most `c` steps from arguments that meet its
precondition. -/
def Exp.CallsWithin (ω : Oracle) (κ : CostModel) (n : String) (c : Nat) :
    {Γ : List Ty} → {t : Ty} → Exp Γ t → Prop
  | _, _, .let_ e₁ e₂ => e₁.CallsWithin ω κ n c ∧ e₂.CallsWithin ω κ n c
  | _, _, .ite _ e₁ e₂ => e₁.CallsWithin ω κ n c ∧ e₂.CallsWithin ω κ n c
  | _, _, .call name body _ =>
    if siteBase name = n then ∀ env w, (body.exec ω κ .copy env w).steps ≤ c
    else body.CallsWithin ω κ n c
  | _, _, .match_ _ eE eO => eE.CallsWithin ω κ n c ∧ eO.CallsWithin ω κ n c
  | _, _, .extMut _ _ k => k.CallsWithin ω κ n c
  | _, _, .assign _ _ k => k.CallsWithin ω κ n c
  | _, _, .case _ _ eP eQ => eP.CallsWithin ω κ n c ∧ eQ.CallsWithin ω κ n c
  | _, _, .put _ _ _ k => k.CallsWithin ω κ n c
  | _, _, .take (dflt := _) _ _ k => k.CallsWithin ω κ n c
  | _, _, .borrowShr _ body k => body.CallsWithin ω κ n c ∧ k.CallsWithin ω κ n c
  | _, _, .borrowMut _ body k => body.CallsWithin ω κ n c ∧ k.CallsWithin ω κ n c
  | _, _, .callRef (os := os) name req body _ k =>
    (if siteBase name = n then ∀ env w, req env → (body.exec ω κ (Hb.of !os.isEmpty) env w).steps ≤ c
      else body.CallsWithin ω κ n c) ∧ k.CallsWithin ω κ n c
  | _, _, .loop _ _ _ cd body k =>
    cd.CallsWithin ω κ n c ∧ body.CallsWithin ω κ n c ∧ k.CallsWithin ω κ n c
  | _, _, _ => True

/-- A term that makes no call of `n` meets `CallsWithin` for every bound. -/
theorem Exp.callsWithin_of_mentions (ω : Oracle) (κ : CostModel) (n : String) (c : Nat)
    {Γ : List Ty} {t : Ty} (e : Exp Γ t) (h : e.mentions n = false) : e.CallsWithin ω κ n c := by
  induction e <;> simp_all [Exp.mentions, Exp.CallsWithin]

/-- The steps of a loop whose iterations meet their obligations, each iteration bounded by the
bounds `kc` and `kb` on the runs of its condition and body that meet theirs. -/
theorem loopExec_steps_safe {σ : Type} (κ : CostModel)
    (condE : UInt64 → σ → World → Out Bool) (bodyE : UInt64 → σ → World → Out σ)
    (condD : UInt64 → σ → World → Bool × World) (bodyD : UInt64 → σ → World → σ × World)
    (condS bodyS : UInt64 → σ → World → Prop) (kc kb : Nat)
    (hcv : ∀ i a w, (condE i a w).val = (condD i a w).1 ∧ (condE i a w).world = (condD i a w).2)
    (hbv : ∀ i a w, (bodyE i a w).val = (bodyD i a w).1 ∧ (bodyE i a w).world = (bodyD i a w).2)
    (hc : ∀ i a w, condS i a w → (condE i a w).steps ≤ kc)
    (hb : ∀ i a w, bodyS i a w → (bodyE i a w).steps ≤ kb) :
    ∀ n i acc w, loopSafe condS bodyS condD bodyD n i acc w →
      (loopExec κ condE bodyE n i acc w).steps ≤ n * (κ.iter + kc + kb) := by
  intro n
  induction n with
  | zero => intro i acc w _; simp [loopExec]
  | succ n ih =>
    intro i acc w hs
    simp only [loopSafe] at hs
    simp only [loopExec]
    have hci := hc _ _ _ hs.1
    obtain ⟨hv, hw⟩ := hcv (UInt64.ofNat i) acc w
    cases hcd : (condE (UInt64.ofNat i) acc w).val with
    | false => simp only [Nat.succ_mul]; omega
    | true =>
      simp only
      rw [hv] at hcd
      obtain ⟨hbs, hrest⟩ := hs.2 hcd
      rw [← hw] at hbs
      have hbi := hb _ _ _ hbs
      obtain ⟨hbv1, hbv2⟩ := hbv (UInt64.ofNat i) acc (condE (UInt64.ofNat i) acc w).world
      rw [← hw, ← hbv1, ← hbv2] at hrest
      have := ih _ _ _ hrest
      simp only [Nat.succ_mul]; omega

/-- A run that meets its obligations takes at most the static cost with the calls of `n` charged
`c`, when every call of `n` that meets its precondition takes at most `c` steps. -/
theorem Exp.exec_steps_le_costOv (ω : Oracle) (κ : CostModel) (n : String) (c : Nat)
    {Γ : List Ty} {t : Ty} (e : Exp Γ t) (hcw : e.CallsWithin ω κ n c) :
    ∀ (hb : Hb) (env : Env Γ) (w : World), e.safe ω env w →
      (e.exec ω κ hb env w).steps ≤ e.costOv κ (ovAt n c) hb := by
  induction e with
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv, Exp.exec_val, Exp.exec_world]
    have := ih₁ hcw.1 .copy env w hs.1
    have := ih₂ hcw.2 hb.up _ _ hs.2
    omega
  | ite a e₁ e₂ ih₁ ih₂ =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    cases hd : (a.denote env : Bool)
    · have := ih₂ hcw.2 hb env w (hs.2 hd); simp only; omega
    · have := ih₁ hcw.1 hb env w (hs.1 hd); simp only; omega
  | call name body args ih =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv, ovAt]
    split
    · rename_i h; simp only [h, ite_true] at hcw; have := hcw (args.denote env) w
      simp only [Option.getD_some]; omega
    · rename_i h; simp only [h, ite_false] at hcw; have := ih hcw .copy _ w hs
      simp only [Option.getD_none]; omega
  | @match_ _ ε α _ sc eE eO ihE ihO =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    cases hd : (sc.denote env : Except ε.carrier α.carrier) with
    | error x => have := ihE hcw.1 hb.up _ w (hs.1 x hd); simp only; omega
    | ok x => have := ihO hcw.2 hb.up _ w (hs.2 x hd); simp only; omega
  | extMut sig args k ih =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    have := ih hcw hb.up _ _ hs.2
    omega
  | assign p a k ih =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    have := ih hcw hb _ _ hs.2
    omega
  | case sc sp eP eQ ihP ihQ =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    cases hd : sp.split (sc.denote env) with
    | inl x => have := ihP hcw.1 hb.up _ w (hs.1 x hd); simp only; omega
    | inr x => have := ihQ hcw.2 hb.up _ w (hs.2 x hd); simp only; omega
  | put p i a k ih =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    have := ih hcw hb _ _ hs.2
    omega
  | take p i k ih =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    have := ih hcw hb.up _ _ hs.2
    omega
  | borrowShr p body k ihb ihk =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv, Exp.exec_val, Exp.exec_world]
    have := ihb hcw.1 .copy _ w hs.2.1
    have := ihk hcw.2 hb.up _ _ hs.2.2
    omega
  | borrowMut p body k ihb ihk =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv, Exp.exec_val, Exp.exec_world]
    have := ihb hcw.1 .split _ w hs.2.1
    have := ihk hcw.2 hb.up _ _ hs.2.2
    omega
  | @callRef _ _ os _ _ name req body args k ihb ihk =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv, Exp.exec_val, Exp.exec_world, ovAt]
    have := ihk hcw.2 hb.up _ _ hs.2.2.2
    split
    · rename_i h; simp only [h, ite_true] at hcw; have := hcw.1 (args.denote env) w hs.2.1
      simp only [Option.getD_some]; omega
    · rename_i h; simp only [h, ite_false] at hcw
      have := ihb hcw.1 (Hb.of !os.isEmpty) _ w (hs.2.2.1 _ w hs.2.1)
      simp only [Option.getD_none]; omega
  | @loop _ ts s _ m cs init cd body k ihc ihb ihk =>
    intro hb env w hs
    simp only [Exp.CallsWithin, Exp.safe] at hcw hs
    simp only [Exp.exec, Exp.costOv]
    have hl := loopExec_steps_safe { κ with iter := κ.iter + s.words * κ.word }
      (fun i st w => cd.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.exec ω κ (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.safe ω (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.safe ω (.cons i (.cons st.1 (cs.set env st.2))) w)
      (cd.costOv κ (ovAt n c) .copy) (body.costOv κ (ovAt n c) (Hb.of !ts.isEmpty))
      (fun _ _ _ => ⟨Exp.exec_val _ _ _ _ _, Exp.exec_world _ _ _ _ _⟩)
      (fun _ _ _ => ⟨Exp.exec_val _ _ _ _ _, Exp.exec_world _ _ _ _ _⟩)
      (fun _ _ _ h => ihc hcw.1 _ _ _ h) (fun _ _ _ h => ihb hcw.2.1 _ _ _ h) m 0
      (init.denote env, cs.get env) w hs.1
    obtain ⟨hv, hw, -⟩ := loopExec_sound { κ with iter := κ.iter + s.words * κ.word }
      (fun i st w => cd.exec ω κ .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.exec ω κ (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => cd.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w) (cd.cost κ .copy)
      (body.cost κ (Hb.of !ts.isEmpty))
      (fun _ _ _ => (Exp.exec_sound _ _ _ _ _ _))
      (fun _ _ _ => (Exp.exec_sound _ _ _ _ _ _)) m 0 (init.denote env, cs.get env) w
    simp only at hl hv hw ⊢
    generalize loopExec _ _ _ m 0 _ w = r at hl hv hw ⊢
    have := ihk hcw.2.2 hb.up (.cons r.val.1 (cs.set env r.val.2)) r.world (by rw [hv, hw]; exact hs.2)
    omega
  | _ => intro hb env w _; simp [Exp.exec, Exp.costOv]

end Millipede
