module

public import Millipede.Compile.LowerLoop
public import Millipede.Compile.LowerBorrow2
public import Millipede.Compile.LowerCallRefHook
public import Millipede.Compile.LowerSigSim
public import Millipede.Compile.LowerCallRefSig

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

variable {fnSigs : List FSig} {cs : Callees fnSigs}

/-- The run setting `run` hooks the callee of a call by signature of member `m`, at the member's
target in `cs`, with a hook that realizes the member's meaning within its charge
(`SigHookSound`), and the target's convention fits the member's types. This is proof-only
evidence. -/
def CallSigOk (run : RunSetting) (cs : Callees fnSigs) {ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) : Prop :=
  (cs.targets.getD m.idx default).conv.Fits ps r ∧
    ∃ hk, run.callHook (importCallee (cs.targets.getD m.idx default) ps r) = some hk ∧
      SigHookSound (cs.targets.getD m.idx default).conv req (cs.sems.get m) (cs.costs.get m) hk

/-- No term over no callee signatures calls by signature, so `CallSigOk` holds there. -/
@[simp] theorem callSigOk_nil {run : RunSetting} {cs : Callees []} {ps : List Ty} {r : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, r, req⟩ []) : CallSigOk run cs m = True := nomatch m

/-- The calls of the term fit the run setting `run`'s hooks. A by-value call whose Flat callee
`run` hooks has a hook that answers for the callee's body (`CalleeHook`), and a call whose callee
runs as code has a body whose calls fit in turn. No callee of a call with reference arguments and
a body is hooked. A call with reference arguments by signature has a hook that realizes the
member's meaning (`CallRefSigOk`), and its conjunct `LowerCallRefSig.Statement` is the open claim
that such a call simulates, which a proof of the claim drops. A closed run, which hooks nothing, fits every term (`Exp.hookOk_of_unhooked`). -/
def _root_.Millipede.Exp.HookOk (run : RunSetting) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t →
    (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) → Prop
  | _, _, .let_ e₁ e₂, cs => e₁.HookOk run cs ∧ e₂.HookOk run cs
  | _, _, .ite _ e₁ e₂, cs => e₁.HookOk run cs ∧ e₂.HookOk run cs
  | _, _, .match_ _ eE eO, cs => eE.HookOk run cs ∧ eO.HookOk run cs
  | _, _, .extMut _ _ k, cs => k.HookOk run cs
  | _, _, .callB name body _, cs =>
    CalleeOk run (calleeOf name body cs) (body.HookOk run cs) (CalleeHook run body · cs)
  | _, _, .put _ _ _ k, cs => k.HookOk run cs
  | _, _, .take (dflt := _) _ _ k, cs => k.HookOk run cs
  | _, _, .borrowShr _ body k, cs => body.HookOk run cs ∧ k.HookOk run cs
  | _, _, .borrowMut _ body k, cs => body.HookOk run cs ∧ k.HookOk run cs
  | _, _, .borrowMut2 _ body k, cs => body.HookOk run cs ∧ k.HookOk run cs
  | _, _, .assign _ _ k, cs => k.HookOk run cs
  | _, _, .case _ _ eP eQ, cs => eP.HookOk run cs ∧ eQ.HookOk run cs
  | _, _, .callRefB name _ body _ k, cs =>
    (∀ c : Callee, c.name = name → run.callHook c = none) ∧ body.HookOk run cs ∧ k.HookOk run cs
  | _, _, .loop _ _ _ c body k, cs => c.HookOk run cs ∧ body.HookOk run cs ∧ k.HookOk run cs
  | _, _, .call m _, cs => CallSigOk run cs m
  | _, _, .callRef m args k, cs =>
    LowerCallRefSig.Statement ∧ CallRefSigOk run cs m args.rmodes ∧ k.HookOk run cs
  | _, _, _, _ => True

/-- The calls of the term fit the run setting `run`'s hooks, where a call with reference arguments
may also be hooked. A by-value call fits as in `Exp.HookOk`. A reference call whose result is one or
two words has a callee that runs as code whose body's calls fit in turn, or a hook that answers for
the callee at the call's arguments (`RefHookSoundAt`). Any other reference call with a body has an
unhooked callee, and a reference call by signature fits as in `Exp.HookOk`. Every term whose calls
fit `Exp.HookOk` fits this too (`Exp.HookOk.toR`). -/
def _root_.Millipede.Exp.HookOkR (run : RunSetting) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t →
    (cs : Callees fnSigs := by exact Millipede.Flat.Callees.nil) → Prop
  | _, _, .let_ e₁ e₂, cs => e₁.HookOkR run cs ∧ e₂.HookOkR run cs
  | _, _, .ite _ e₁ e₂, cs => e₁.HookOkR run cs ∧ e₂.HookOkR run cs
  | _, _, .match_ _ eE eO, cs => eE.HookOkR run cs ∧ eO.HookOkR run cs
  | _, _, .extMut _ _ k, cs => k.HookOkR run cs
  | _, _, .callB name body _, cs =>
    CalleeOk run (calleeOf name body cs) (body.HookOkR run cs) (CalleeHook run body · cs)
  | _, _, .put _ _ _ k, cs => k.HookOkR run cs
  | _, _, .take (dflt := _) _ _ k, cs => k.HookOkR run cs
  | _, _, .borrowShr _ body k, cs => body.HookOkR run cs ∧ k.HookOkR run cs
  | _, _, .borrowMut _ body k, cs => body.HookOkR run cs ∧ k.HookOkR run cs
  | _, _, .borrowMut2 _ body k, cs => body.HookOkR run cs ∧ k.HookOkR run cs
  | _, _, .assign _ _ k, cs => k.HookOkR run cs
  | _, _, .case _ _ eP eQ, cs => eP.HookOkR run cs ∧ eQ.HookOkR run cs
  | _, _, .callRefB (r := r) name _ body args k, cs =>
    (if refWordRet r = true then
      CalleeOk run (refCalleeOf name body args cs) (body.HookOkR run cs) (RefHookSoundAt run body args · cs)
    else (∀ c : Callee, c.name = name → run.callHook c = none) ∧ body.HookOkR run cs) ∧ k.HookOkR run cs
  | _, _, .loop _ _ _ c body k, cs => c.HookOkR run cs ∧ body.HookOkR run cs ∧ k.HookOkR run cs
  | _, _, .call m _, cs => CallSigOk run cs m
  | _, _, .callRef m args k, cs =>
    LowerCallRefSig.Statement ∧ CallRefSigOk run cs m args.rmodes ∧ k.HookOkR run cs
  | _, _, _, _ => True

/-- A term whose calls fit the run's hooks with every reference callee unhooked fits them with
reference callees allowed to be hooked. -/
theorem _root_.Millipede.Exp.HookOk.toR {run : RunSetting} {varTypes : List Ty} {t : Ty}
    {e : Exp fnSigs varTypes t} (h : e.HookOk run cs) : e.HookOkR run cs := by
  induction e <;> simp_all [Exp.HookOk, Exp.HookOkR]
  all_goals first
    | exact h.map ‹_›
    | (intro _ _; unfold CalleeOk; rw [h.1 _ rfl]; trivial)

/-- A run setting that hooks no callee fits every term without calls by signature, since such a
call runs as its hook. -/
theorem _root_.Millipede.Exp.hookOk_of_unhooked {run : RunSetting} (hun : run.Unhooked) {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : e.HookOk run := by
  have hnone : ∀ c, run.callHook c = none := hun
  induction e <;> first | exact nomatch ‹FMem _ []› | simp_all [Exp.HookOk, CalleeOk]

/-- A call by signature whose run setting hooks its callee with a hook that realizes the callee's
meaning (`CallSigOk`) simulates the Core call. The call delivers its value at the destination, since
it conforms only to the tail mode `none`, and the facts of `MHyp` give the call site's facts
(`CallSiteHyp`), from which `lowerCallSig_sound` runs the call as its hook. -/
theorem msound_callSig {run : RunSetting} {varTypes ps : List Ty} {r : Ty} {req : Env ps → Prop}
    (m : FMem ⟨ps, r, req⟩ fnSigs) (args : Args varTypes ps) (hc : CallSigOk run cs m) :
    MSoundAt run (.call m args) cs := by
  intro tm shape d env k f h w c bl H
  obtain ⟨hF, hk, hkh, hS⟩ := hc
  cases hrh : run.hooks with
  | none => simp [RunSetting.callHook, hrh] at hkh
  | some hooks =>
    simp only [RunSetting.callHook, hrh] at hkh
    -- a call conforms only to the tail mode `none`
    have htm : tm = .none := by
      have hC := H.conf
      cases tm <;> first | rfl | simp [Exp.Conf] at hC
    subst htm
    have hroom := H.room
    simp only [Exp.ownData] at hroom
    exact lowerCallSig_sound run hooks hrh cs.sems cs.costs m args _ hk hF hkh hS .none shape d env k f h w c bl
      { layout := H.layout, tail := .inl rfl, tmOk := H.tmOk, dn := H.dn, away := H.away, bpOk := H.bpOk,
        envRel := H.envRel, slots := H.sl.ok, frameRel := H.sl.rel,
        noHole := Args.noHole args fun i H' h' => H.hole i H' h',
        noExt := Args.noExt H.vs args fun i h => by simpa [Exp.VSafe] using h,
        req := H.safe, notHalted := H.notHalted, room := by omega }

/-- The memory refinement theorem, for every term that the memory lowering accepts, in every run
setting whose hooks fit the term's calls, a call with reference arguments included. -/
theorem lowerM_soundR (run : RunSetting) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hp : e.memOk = true) (hk : e.HookOkR run cs) : MSoundAt run e cs := by
  induction e with
  | call m args => exact msound_callSig m args hk
  | callRef m args k ihk =>
    have hp' := hp
    simp only [Exp.memOk, Bool.and_eq_true] at hp'
    exact hk.1 run cs m args k hp hk.2.1 (ihk hp'.2 hk.2.2)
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
  | loop N carry init c body k ihc ihb ihk =>
    simp only [Exp.memOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact msound_loop N carry init c body k hp.1.1.1.1.1 hp.1.1.1.1.2 hp.1.1.1.2 (ihc hp.1.1.2 hk.1)
      (ihb hp.1.2 hk.2.1) (ihk hp.2 hk.2.2)

/-- The memory refinement theorem, for every term that the memory lowering accepts, in every run
setting whose hooks fit the term's calls. -/
theorem lowerM_sound (run : RunSetting) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hp : e.memOk = true) (hk : e.HookOk run cs) : MSoundAt run e cs :=
  lowerM_soundR run e hp hk.toR

end Millipede.Flat
