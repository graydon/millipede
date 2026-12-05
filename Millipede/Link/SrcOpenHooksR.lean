module

public import Millipede.Link.SrcOpenLower
public import Millipede.Link.SrcConvHook

@[expose] public section

/-!
# Hooked reference calls of imports in an open run

A module calls an import whose exporter takes references with a reference call (`callRefB`), and
in the module's open run the import runs as a hook. This file states when the calls of a term fit
the open run's callee map with such calls hooked (`Exp.OpenHooksR`) and shows that the lowering's
hypothesis on hooks then holds (`Exp.HookOkR`), so the memory refinement theorem
(`Flat.lowerM_soundR`) applies to the module's code.

Theorem map:
- `Exp.hookOkR_open`: a term whose calls fit the callee map fits the open run setting. A hooked
  by-value call is answered by `ImpSrc.hookSound`, and a hooked reference call by
  `importRefHook` at the call's arguments, which view the whole of their types
  (`RefHookSoundW.at`, `RArgs.whole_of_views`).
- `Exp.OpenHooks.toR`: a term whose reference calls are all unhooked fits in this sense too.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- Every call of a term whose callee the callee map `imps` hooks runs an import with a source
contract, and every other call's body fits in the same way, in a module whose frames start at slot
`k`. A hooked by-value call is as in `Exp.OpenHooks`. A hooked reference call `callRefB name _
body args` runs `im.before E`, where `im` meets the contract (`ImpSrcC`) of the reference function
`name` with that body, whose declared result comes back in words, under the parameter kinds of the
call's modes; `im` reads its argument words at the locations of the entry map `E`, which pins them,
the function has at most six parameters, and the call's arguments view the whole of their types.
An unhooked reference call has no hooked callee of its name. This is proof-only evidence. -/
def _root_.Millipede.Exp.OpenHooksR (k : Nat) (imps : Flat.Callee → Option Imp) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Prop
  | _, _, .let_ e₁ e₂ => e₁.OpenHooksR k imps ∧ e₂.OpenHooksR k imps
  | _, _, .ite _ e₁ e₂ => e₁.OpenHooksR k imps ∧ e₂.OpenHooksR k imps
  | _, _, .match_ _ eE eO => eE.OpenHooksR k imps ∧ eO.OpenHooksR k imps
  | _, _, .extMut _ _ kont => kont.OpenHooksR k imps
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    match imps (calleeOf name body) with
    | some im' => ∃ (src : ExportSrc) (im : Imp) (E : RegAlloc.LocMap) (n : Nat),
        src.fn = ⟨name, ps, r, body⟩ ∧ ImpSrc k src im ∧ im.ReadsAt E n ∧
        (∀ p ∈ E, EntryPin k ps.length p) ∧ ps.length ≤ 6 ∧ im' = im.before E
    | none => body.OpenHooksR k imps
  | _, _, .put _ _ _ kont => kont.OpenHooksR k imps
  | _, _, .take (dflt := _) _ _ kont => kont.OpenHooksR k imps
  | _, _, .borrowShr _ body kont => body.OpenHooksR k imps ∧ kont.OpenHooksR k imps
  | _, _, .borrowMut _ body kont => body.OpenHooksR k imps ∧ kont.OpenHooksR k imps
  | _, _, .borrowMut2 _ body kont => body.OpenHooksR k imps ∧ kont.OpenHooksR k imps
  | _, _, .assign _ _ kont => kont.OpenHooksR k imps
  | _, _, .case _ _ eP eQ => eP.OpenHooksR k imps ∧ eQ.OpenHooksR k imps
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name _ body args kont =>
    (match imps (refCalleeOf name body args) with
     | some im' => ∃ (src : ExportSrc) (hfn : src.fn = ⟨name, ps, .pair r (.tup os), body⟩) (im : Imp)
         (E : RegAlloc.LocMap) (n : Nat), args.rmodes.paramKinds = src.kinds ∧
         ImpSrcC k (.ofRef src (show src.fn.ret = .pair r (.tup os) by rw [hfn]) .words) im ∧
         im.ReadsAt E n ∧ (∀ p ∈ E, EntryPin k ps.length p) ∧ ps.length ≤ 6 ∧
         refWordRet r = true ∧ args.wholeViews = true ∧ im' = im.before E
     | none => (∀ c : Flat.Callee, c.name = name → imps c = none) ∧ body.OpenHooksR k imps) ∧
      kont.OpenHooksR k imps
  | _, _, .loop _ _ _ c body kont =>
    c.OpenHooksR k imps ∧ body.OpenHooksR k imps ∧ kont.OpenHooksR k imps
  | _, _, _ => True

/-- A term whose calls fit the callee map `imps` (`Exp.OpenHooksR`) fits the open run setting of
that map, hooked reference calls included (`Exp.HookOkR`). `ImpSrc.hookSound` answers each hooked
by-value call; `importRefHook` answers each hooked reference call at the call's arguments, which
view the whole of their types; each unhooked callee's body fits by induction. -/
theorem Exp.hookOkR_open {k : Nat} {imps : Flat.Callee → Option Imp}
    {oracle : Oracle} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (hr : e.OpenHooksR k imps) : e.HookOkR (openRun Millipede.X64.costModel oracle imps) := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.HookOkR, Exp.OpenHooksR, CalleeOk] at hr ⊢
    cases hc : imps (calleeOf name body) with
    | none =>
      simp only [hc] at hr
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_none]
      exact ih hr
    | some im' =>
      simp only [hc] at hr
      simp only [RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_some]
      obtain ⟨⟨fn, kinds, req⟩, im, E, n, hf, hI, hrd, hpin, h6, rfl⟩ := hr
      subst hf
      -- a by-value import returns words, so its hook is the word-return case of `CalleeHook`
      have hw : body.wordRet = true := hI.slot.wordRet
      have H := ImpSrc.hookSound hI hrd hpin h6 (run := openRun Millipede.X64.costModel oracle imps) rfl
      simp only [calleeTm, calleeRetOps, hw, ite_true] at H
      simp only [CalleeHook, hw, ite_true]
      exact H
  | callRefB name _ body args kont ihb ihk =>
    simp only [Exp.HookOkR, Exp.OpenHooksR] at hr ⊢
    refine ⟨?_, ihk hr.2⟩
    have hr := hr.1
    cases hc : imps (refCalleeOf name body args) with
    | none =>
      -- an unhooked reference call runs its callee's code
      simp only [hc] at hr
      split
      · simp only [CalleeOk, RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_none]
        exact ihb hr.2
      · exact ⟨fun c hcn => by simp [RunSetting.callHook, openRun, Imp.hooks, hr.1 c hcn], ihb hr.2⟩
    | some im' =>
      -- a hooked reference call runs an import that answers at whole-view call sites
      simp only [hc] at hr
      obtain ⟨src, hfn, im, E, n, hkinds, hI, hrd, hpin, h6, hwr, hwv, rfl⟩ := hr
      simp only [hwr, ite_true, CalleeOk, RunSetting.callHook, openRun, Imp.hooks, hc, Option.map_some]
      exact RefHookSoundW.at (importRefHook k src name body hfn args.rmodes im E n
        (openRun Millipede.X64.costModel oracle imps) hkinds hI hrd hpin h6 hwr rfl) rfl
        fun S env => args.whole_of_views S env hwv
  | callRef m => exact nomatch m
  | _ => simp_all [Exp.HookOkR, Exp.OpenHooksR]

/-- A term whose calls fit the callee map with every reference callee unhooked (`Exp.OpenHooks`)
fits it with hooked reference calls allowed. -/
theorem Exp.OpenHooks.toR {k : Nat} {imps : Flat.Callee → Option Imp} {varTypes : List Ty} {t : Ty}
    {e : Exp [] varTypes t} (h : e.OpenHooks k imps) : e.OpenHooksR k imps := by
  induction e with
  | callB name body args ih =>
    simp only [Exp.OpenHooks, Exp.OpenHooksR] at h ⊢
    split at h <;> simp_all
  | callRefB name _ body args kont ihb ihk =>
    simp only [Exp.OpenHooks, Exp.OpenHooksR] at h ⊢
    refine ⟨?_, ihk h.2.2⟩
    rw [h.1 _ rfl]
    exact ⟨h.1, ihb h.2.1⟩
  | _ => simp_all [Exp.OpenHooks, Exp.OpenHooksR]

end Millipede.Comp.X64
