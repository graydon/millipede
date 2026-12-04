module

public import Millipede.Compile.LowerLoop
public import Millipede.Compile.LowerBorrow2
public import Millipede.Compile.LowerCallRefHook

@[expose] public section

/-!
# The memory refinement theorem for `lower`

`lowerM_sound` states that, for every run setting whose call hooks fit the term (`Exp.HookOk`),
which fixes the cost model, the oracle, the span of memory the run may touch and the callees that
an open run executes in one step, the memory lowering of every term it accepts simulates the
instrumented semantics `Exp.exec`, in every tail mode the term conforms to. It starts from a state
whose memory represents the environment at each variable's address, which is the variable's own
storage or the storage a reference binder points to. The Flat run then either halts after `exit` in
`exec`'s world, or reaches a state with the following properties:

* the world is exactly `exec`'s, so the events are the same for every oracle;
* the clock has advanced by exactly `exec`'s step count, so by at most `e.cost` under the setting's cost model;
* the destination holds bytes that represent `exec`'s value, or in a tail mode the handed-back
  references are in place;
* every address the term may not touch is unchanged, which is everything below the watermark
  except the destination and the storage of the variables the term may write.

The hypotheses are the block rule, the borrow discipline that `Exp.wf` gives, lawful building
blocks, the obligations, and memory that fits below `2^64`.

A borrow or a reference argument passes an address, and the body or the callee works on the
lender's storage in place, so nothing is copied when the borrow begins or ends. While a `&mut`
borrow is live, the refinement relates the lender to its stale source value through a hole, and
the borrow checker's loans make every access avoid that hole and keep the arguments of a call
apart.

The proof is compositional, with one case lemma per construct and one lemma per primitive. Every
construct that `lower` accepts is covered, so the proved fragment is the lowered fragment. The
method is described in doc/design/compiler.md.
-/

namespace Millipede.Flat

/-- The calls of the term fit the run setting `run`'s hooks. A by-value call whose Flat callee
`run` hooks has a hook that answers for the callee's body (`CalleeHook`), and a call whose callee
runs as code has a body whose calls fit in turn. No callee of a call with reference arguments is
hooked. A closed run, which hooks nothing, fits every term (`Exp.hookOk_of_unhooked`). -/
def _root_.Millipede.Exp.HookOk (run : RunSetting) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.HookOk run ∧ e₂.HookOk run
  | _, _, .ite _ e₁ e₂ => e₁.HookOk run ∧ e₂.HookOk run
  | _, _, .match_ _ eE eO => eE.HookOk run ∧ eO.HookOk run
  | _, _, .extMut _ _ k => k.HookOk run
  | _, _, .callB name body _ =>
    CalleeOk run (calleeOf name body) (body.HookOk run) (CalleeHook run body)
  | _, _, .put _ _ _ k => k.HookOk run
  | _, _, .take (dflt := _) _ _ k => k.HookOk run
  | _, _, .borrowShr _ body k => body.HookOk run ∧ k.HookOk run
  | _, _, .borrowMut _ body k => body.HookOk run ∧ k.HookOk run
  | _, _, .borrowMut2 _ body k => body.HookOk run ∧ k.HookOk run
  | _, _, .assign _ _ k => k.HookOk run
  | _, _, .case _ _ eP eQ => eP.HookOk run ∧ eQ.HookOk run
  | _, _, .callRefB name _ body _ k =>
    (∀ c : Callee, c.name = name → run.callHook c = none) ∧ body.HookOk run ∧ k.HookOk run
  | _, _, .loop _ _ _ c body k => c.HookOk run ∧ body.HookOk run ∧ k.HookOk run
  | _, _, _ => True

/-- The calls of the term fit the run setting `run`'s hooks, where a call with reference arguments
may also be hooked. A by-value call fits as in `Exp.HookOk`. A reference call whose result is one or
two words has a callee that runs as code whose body's calls fit in turn, or a hook that answers for
the callee at the call's arguments (`RefHookSoundAt`). Any other reference call has an unhooked callee. Every term whose calls
fit `Exp.HookOk` fits this too (`Exp.HookOk.toR`). -/
def _root_.Millipede.Exp.HookOkR (run : RunSetting) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.HookOkR run ∧ e₂.HookOkR run
  | _, _, .ite _ e₁ e₂ => e₁.HookOkR run ∧ e₂.HookOkR run
  | _, _, .match_ _ eE eO => eE.HookOkR run ∧ eO.HookOkR run
  | _, _, .extMut _ _ k => k.HookOkR run
  | _, _, .callB name body _ =>
    CalleeOk run (calleeOf name body) (body.HookOkR run) (CalleeHook run body)
  | _, _, .put _ _ _ k => k.HookOkR run
  | _, _, .take (dflt := _) _ _ k => k.HookOkR run
  | _, _, .borrowShr _ body k => body.HookOkR run ∧ k.HookOkR run
  | _, _, .borrowMut _ body k => body.HookOkR run ∧ k.HookOkR run
  | _, _, .borrowMut2 _ body k => body.HookOkR run ∧ k.HookOkR run
  | _, _, .assign _ _ k => k.HookOkR run
  | _, _, .case _ _ eP eQ => eP.HookOkR run ∧ eQ.HookOkR run
  | _, _, .callRefB (r := r) name _ body args k =>
    (if refWordRet r = true then
      CalleeOk run (refCalleeOf name body args) (body.HookOkR run) (RefHookSoundAt run body args)
    else (∀ c : Callee, c.name = name → run.callHook c = none) ∧ body.HookOkR run) ∧ k.HookOkR run
  | _, _, .loop _ _ _ c body k => c.HookOkR run ∧ body.HookOkR run ∧ k.HookOkR run
  | _, _, _ => True

/-- A term whose calls fit the run's hooks with every reference callee unhooked fits them with
reference callees allowed to be hooked. -/
theorem _root_.Millipede.Exp.HookOk.toR {run : RunSetting} {varTypes : List Ty} {t : Ty}
    {e : Exp [] varTypes t} (h : e.HookOk run) : e.HookOkR run := by
  induction e <;> simp_all [Exp.HookOk, Exp.HookOkR]
  all_goals first
    | exact h.map ‹_›
    | (intro _ _; unfold CalleeOk; rw [h.1 _ rfl]; trivial)

/-- A run setting that hooks no callee fits every term. -/
theorem _root_.Millipede.Exp.hookOk_of_unhooked {run : RunSetting} (hun : run.Unhooked) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.HookOk run := by
  have hnone : ∀ c, run.callHook c = none := hun
  induction e <;> simp_all [Exp.HookOk, CalleeOk]

/-- The memory refinement theorem, for every term that the memory lowering accepts, in every run
setting whose hooks fit the term's calls, a call with reference arguments included. -/
theorem lowerM_soundR (run : RunSetting) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hp : e.memOk = true) (hk : e.HookOkR run) : MSoundAt run e := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | atom a => exact msound_atom a
  | let_ e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_let e₁ e₂ (ih₁ hp.1 hk.1) (ih₂ hp.2 hk.2)
  | ite c e₁ e₂ ih₁ ih₂ =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_ite c e₁ e₂ (ih₁ hp.1 hk.1) (ih₂ hp.2 hk.2)
  | prim p args => exact msound_prim p args
  | ok a => exact msound_ok a
  | err a => exact msound_err a
  | match_ s eE eO ihE ihO =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_match s eE eO (ihE hp.1 hk.1) (ihO hp.2 hk.2)
  | ext sig args =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact msound_ext sig args hp.1.1 hp.1.2 hp.2
  | extMut sig args k ih =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    -- the outputs are one mutable slice, or one U64 place for a C function's second word
    rcases Bool.or_eq_true _ _ ▸ hp.1.1.1 with hs | hh
    · exact msound_extMut sig args k hs hp.1.1.2 hp.1.2 (ih hp.2 hk)
    · exact msound_extHi sig args k (Bool.and_eq_true _ _ ▸ hh).1 hp.1.1.2 hp.1.2 (ih hp.2 hk)
  | callB name body args ih =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact msound_call name body args (hk.map (ih hp.1)) hp.2
  | mk c args => exact msound_mk c args
  | read p => exact msound_read _ hp
  | put p i a k ih =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_put p i a k hp.1 (ih hp.2 hk)
  | take p i k ih =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_take p i k hp.1 (ih hp.2 hk)
  | borrowShr p body k ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hpo, hpr⟩, hb⟩, hk'⟩ := hp
    cases p
    case range q lo len =>
      simp only [Place.borrowOk, Place.contig, Bool.false_or] at hpo hpr
      exact msound_borrowShr_range q lo len body k hpo hpr (ihb hb hk.1) (ihk hk' hk.2)
    case rangeS m lo len =>
      simp only [Place.contig, Bool.false_or] at hpr
      exact msound_borrowShr_rangeS m lo len body k hpr (ihb hb hk.1) (ihk hk' hk.2)
    case pair2 | pair2S => simp [Place.borrowOk, Place.contig] at hpo
    all_goals exact msound_borrowShr _ body k hpo (ihb hb hk.1) (ihk hk' hk.2)
  | borrowMut p body k ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨hpo, hpr⟩, hCb⟩, hb⟩, hk'⟩ := hp
    cases p
    case range q lo len =>
      simp only [Place.borrowOk, Place.contig, Place.isRange, Bool.not_true,
        Bool.false_or, Bool.and_eq_true] at hpo hpr
      exact msound_borrowMut_range q lo len body k hpo hCb hpr.1 hpr.2 (ihb hb hk.1) (ihk hk' hk.2)
    case rangeS m lo len =>
      simp only [Place.contig, Place.isRange, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hpr
      exact msound_borrowMut_rangeS m lo len body k hCb hpr.1 hpr.2 (ihb hb hk.1) (ihk hk' hk.2)
    case pair2 | pair2S => simp [Place.borrowOk, Place.contig] at hpo
    all_goals exact msound_borrowMut _ body k hpo hCb (ihb hb hk.1) (ihk hk' hk.2)
  | borrowMut2 p body k ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hpo, hCb⟩, hb⟩, hk'⟩ := hp
    exact msound_borrowMut2 p body k hpo hCb (ihb hb hk.1) (ihk hk' hk.2)
  | assign p a k ih =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_assign _ a k hp.1 (ih hp.2 hk)
  | case s sp eP eQ ihP ihQ =>
    simp only [Exp.memOk, Bool.and_eq_true] at hp
    exact msound_case s sp eP eQ (ihP hp.1.2 hk.1) (ihQ hp.2 hk.2)
  | @callRefB _ ps os r u name req body args k ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    cases hwr : refWordRet r
    · simp only [Exp.HookOkR, hwr, Bool.false_eq_true, ↓reduceIte] at hk
      exact msound_callRef name req body args k hp.1.1.1.1.1.1 hp.1.1.1.1.1.2 hp.1.1.1.1.2 hp.1.1.1.2
        (ihb hp.1.1.2 hk.1.2) (ihk hp.2 hk.2) hk.1.1 (by simpa [resPtr] using hp.1.2)
    · -- a callee that returns words may be hooked
      simp only [Exp.HookOkR, hwr, ↓reduceIte] at hk
      exact callRefHook run name req body args k hp.1.1.1.1.1.1 hp.1.1.1.1.1.2 hp.1.1.1.1.2 hp.1.1.1.2
        hwr (by simpa [resPtr, hwr] using hp.1.2) (ihk hp.2 hk.2) (hk.1.map (ihb hp.1.1.2))
  | guard g =>
    cases g with
    | valid p hck => exact msound_guard p hck hp
  | loop N cs init c body k ihc ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact msound_loop N cs init c body k hp.1.1.1.1.1 hp.1.1.1.1.2 hp.1.1.1.2 (ihc hp.1.1.2 hk.1)
      (ihb hp.1.2 hk.2.1) (ihk hp.2 hk.2.2)

/-- The memory refinement theorem, for every term that the memory lowering accepts, in every run
setting whose hooks fit the term's calls. -/
theorem lowerM_sound (run : RunSetting) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hp : e.memOk = true) (hk : e.HookOk run) : MSoundAt run e :=
  lowerM_soundR run e hp hk.toR

end Millipede.Flat
