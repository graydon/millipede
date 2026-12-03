module

public import Millipede.Compile.LowerTabFold

@[expose] public section

/-!
# The borrow checker with each callee of the table visited once

The checker `Exp.check` checks a callee's body at every call site. The fast checker `Exp.chk`
checks a term without entering callee bodies, and `Exp.okAll` asks it of every callee's body, with
the binders of its call site, and of the bodies those call, so that it implies that every call site
passes the checker. `Exp.okAllT` computes it with a memo keyed by the callee's name and the modes
and view flags of the call site's arguments, and `Program.wfT` is `Program.wf` computed through
the fast checker when it accepts the program, which is proved equal for a program whose call sites
agree with the table.
-/

namespace Millipede

deriving instance Hashable for Mode

/-- The fast checker accepts the body of every call site of the term with the binders of the call
site, and the call sites of each body in turn. -/
def Exp.okAll : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List Bool → Bool
  | _, _, .let_ e₁ e₂, vw => e₁.okAll vw && e₂.okAll (false :: vw)
  | _, _, .ite _ e₁ e₂, vw => e₁.okAll vw && e₂.okAll vw
  | _, _, @Exp.callB _ _ ps _ _ body _, _ =>
    body.chkBody (St.ofCtx ps) && body.okAll (ps.map fun _ => false)
  | _, _, .match_ _ eE eO, vw => eE.okAll (false :: vw) && eO.okAll (false :: vw)
  | _, _, .extMut _ _ k, vw => k.okAll (false :: vw)
  | _, _, .assign _ _ k, vw => k.okAll vw
  | _, _, .case _ _ eP eQ, vw => eP.okAll (false :: vw) && eQ.okAll (false :: vw)
  | _, _, .put _ _ _ k, vw => k.okAll vw
  | _, _, .take (dflt := _) _ _ k, vw => k.okAll (false :: vw)
  | _, _, .borrowShr p body k, vw => body.okAll (p.wholeViewV vw :: vw) && k.okAll (false :: vw)
  | _, _, .borrowMut p body k, vw => body.okAll (p.wholeViewV vw :: vw) && k.okAll (false :: vw)
  | _, _, .borrowMut2 _ body k, vw => body.okAll (false :: false :: vw) && k.okAll (false :: vw)
  | _, _, @Exp.callRefB _ _ ps _ _ _ _ _ body args k, vw =>
    body.chkBody (fRef ps args.modes (args.viewFlags vw)) &&
      body.okAll ((fRefL ps args.modes (args.viewFlags vw)).map FB.view) && k.okAll (false :: vw)
  | _, _, .loop _ _ _ c body k, vw =>
    c.okAll (false :: false :: vw) && body.okAll (false :: false :: vw) && k.okAll (false :: vw)
  | _, _, _, _ => true

theorem Exp.okAll_sound {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ vw, e.okAll vw = true → Sites.All Site.Ok (e.sites vw) := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB n body args ih =>
    intro vw h
    simp only [Exp.okAll, Bool.and_eq_true] at h
    exact ⟨Fn.wf_of_chk ⟨n, body, fun _ => True⟩ h.1 (ih _ h.2), trivial⟩
  | callRefB n req body args k ihb ihk =>
    intro vw h
    simp only [Exp.okAll, Bool.and_eq_true] at h
    exact ⟨FnRef.wf_of_chk ⟨n, body, req⟩ _ _ h.1.1 (ihb _ h.1.2), ihk _ h.2⟩
  | _ =>
    intro vw h
    simp only [Exp.okAll, Exp.sites, Bool.and_eq_true, Sites.All.append] at h ⊢
    first | trivial | grind

/-- What the memo of `Exp.okAllT` is keyed by: the callee's name and, for a call with references,
the modes and view flags of its arguments. -/
structure WfKey where
  name : String
  mv : Option (List Mode × List Bool)
deriving DecidableEq, Hashable

/-- The fast checker's verdict on a callee's body with the binders of key `k`, and on the call
sites of the body in turn. -/
def WfKey.val (k : WfKey) (f : FnDef) : Bool :=
  match k.mv with
  | none => f.body.chkBody (St.ofCtx f.params) && f.body.okAll (f.params.map fun _ => false)
  | some (ms, vs) =>
    f.body.chkBody (fRef f.params ms vs) && f.body.okAll ((fRefL f.params ms vs).map FB.view)

/-- `Exp.okAll` with each callee of the table visited once per key. -/
def Exp.okAllT (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List Bool → FM WfKey Bool
  | _, _, .let_ e₁ e₂, vw => FM.bind2 (· && ·) (e₁.okAllT T vw) (e₂.okAllT T (false :: vw))
  | _, _, .ite _ e₁ e₂, vw => FM.bind2 (· && ·) (e₁.okAllT T vw) (e₂.okAllT T vw)
  | _, _, @Exp.callB _ _ ps _ name body _, _ =>
    FM.callee T name ⟨name, none⟩
      (FM.map (body.chkBody (St.ofCtx ps) && ·) (body.okAllT T (ps.map fun _ => false)))
  | _, _, .match_ _ eE eO, vw =>
    FM.bind2 (· && ·) (eE.okAllT T (false :: vw)) (eO.okAllT T (false :: vw))
  | _, _, .extMut _ _ k, vw => k.okAllT T (false :: vw)
  | _, _, .assign _ _ k, vw => k.okAllT T vw
  | _, _, .case _ _ eP eQ, vw =>
    FM.bind2 (· && ·) (eP.okAllT T (false :: vw)) (eQ.okAllT T (false :: vw))
  | _, _, .put _ _ _ k, vw => k.okAllT T vw
  | _, _, .take (dflt := _) _ _ k, vw => k.okAllT T (false :: vw)
  | _, _, .borrowShr p body k, vw =>
    FM.bind2 (· && ·) (body.okAllT T (p.wholeViewV vw :: vw)) (k.okAllT T (false :: vw))
  | _, _, .borrowMut p body k, vw =>
    FM.bind2 (· && ·) (body.okAllT T (p.wholeViewV vw :: vw)) (k.okAllT T (false :: vw))
  | _, _, .borrowMut2 _ body k, vw =>
    FM.bind2 (· && ·) (body.okAllT T (false :: false :: vw)) (k.okAllT T (false :: vw))
  | _, _, @Exp.callRefB _ _ ps _ _ _ name _ body args k, vw =>
    FM.bind2 (· && ·)
      (FM.callee T name ⟨name, some (args.modes, args.viewFlags vw)⟩
        (FM.map (body.chkBody (fRef ps args.modes (args.viewFlags vw)) && ·)
          (body.okAllT T ((fRefL ps args.modes (args.viewFlags vw)).map FB.view))))
      (k.okAllT T (false :: vw))
  | _, _, .loop _ _ _ c body k, vw =>
    FM.bind3 (fun x y z => x && y && z) (c.okAllT T (false :: false :: vw))
      (body.okAllT T (false :: false :: vw)) (k.okAllT T (false :: vw))
  | _, _, _, _ => FM.pure true

/-- The memo of `Exp.okAllT` holds the verdict on the table's function of the key's name. -/
abbrev WfKey.R (T : FnTable) : WfKey → Bool → Prop := FM.KeyR T WfKey.name fun k f => k.val f

theorem Exp.okAllT_spec (T : FnTable) (hT : T.Coh) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ vw, e.Coh T → FM.Spec (WfKey.R T) (e.okAllT T vw) (e.okAll vw) := by
  induction e with
  | call m _ => nomatch m
  | callRef m _ _ _ => nomatch m
  | callB name body args ih =>
    intro vw h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h
    simp only [Exp.okAllT, Exp.okAll]
    exact FM.callee_key_spec name ⟨name, none⟩ rfl
      (FM.map_spec (body.chkBody (St.ofCtx _) && ·) (ih _ hc)) (fun f hf' => by rw [hf f hf']; rfl)
  | callRefB name req body args k ihb ihk =>
    intro vw h
    obtain ⟨hc, hf⟩ := Flat.coh_body hT h.1
    simp only [Exp.okAllT, Exp.okAll]
    exact FM.bind2_spec _ (FM.callee_key_spec name _ rfl
      (FM.map_spec (body.chkBody (fRef _ args.modes (args.viewFlags vw)) && ·) (ihb _ hc))
      (fun f hf' => by rw [hf f hf']; rfl)) (ihk _ h.2)
  | loop N cs init c body k ihc ihb ihk =>
    intro vw h
    simp only [Exp.okAllT, Exp.okAll]
    exact FM.bind3_spec _ (ihc _ h.1) (ihb _ h.2.1) (ihk _ h.2.2)
  | let_ _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | match_ _ _ _ ih₁ ih₂ | case _ _ _ _ ih₁ ih₂
  | borrowShr _ _ _ ih₁ ih₂ | borrowMut _ _ _ ih₁ ih₂ | borrowMut2 _ _ _ ih₁ ih₂ =>
    intro vw h
    simp only [Exp.okAllT, Exp.okAll]
    exact FM.bind2_spec _ (ih₁ _ h.1) (ih₂ _ h.2)
  | extMut _ _ _ ih | assign _ _ _ ih | put _ _ _ _ ih | take _ _ _ ih =>
    intro vw h
    simp only [Exp.okAllT, Exp.okAll]
    exact ih _ h
  | atom | prim | ok | err | ext | mk | read | guard =>
    intro _ _; simp only [Exp.okAllT]; exact FM.pure_spec _

/-- `Program.wf` through the fast checker with each callee of the table visited once, and through
the checker when the fast checker does not accept the program. -/
def Program.wfT (T : FnTable) (p : Program) : Bool :=
  (p.init.chkWf && p.stepChk &&
    FM.run (FM.bind2 (· && ·) (p.init.okAllT T []) (p.step.okAllT T [false]))) || p.wf

theorem Program.wfT_eq {T : FnTable} {p : Program} (h : p.Coh T) : p.wfT T = p.wf := by
  unfold Program.wfT
  rw [FM.run_eq (FM.bind2_spec _ (Exp.okAllT_spec T h.1 _ _ h.2.1) (Exp.okAllT_spec T h.1 _ _ h.2.2))]
  cases hf : (p.init.chkWf && p.stepChk && (p.init.okAll [] && p.step.okAll [false]))
  · simp
  · simp only [Bool.and_eq_true] at hf
    have hi := Exp.wf_of_chk p.init hf.1.1 (Exp.okAll_sound _ _ hf.2.1)
    simp [Program.wf_of_chk p hi hf.1.2 (Exp.okAll_sound _ _ hf.2.2)]

/-- Every term agrees with the empty table, since no call site's name is in it. -/
theorem Exp.coh_nil {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : e.Coh [] := by
  induction e
  fmem_nil
  all_goals simp_all [Exp.Coh, FnTable.get?]

theorem Program.coh_nil (p : Program) : p.Coh [] :=
  ⟨fun _ _ h => by simp [FnTable.get?] at h, Exp.coh_nil _, Exp.coh_nil _⟩

/-- `Program.wf` through the fast checker, and through the checker when the fast checker does not
accept the program. -/
def Program.wfFast (p : Program) : Bool :=
  (p.init.chkWf && p.stepChk &&
    FM.run (FM.bind2 (· && ·) (p.init.okAllT [] []) (p.step.okAllT [] [false]))) ||
    (p.init.wf && checkBody p.step.check [BS.fresh .mut p.State.linear])

@[csimp] theorem Program.wf_eq_fast : @Program.wf = @Program.wfFast := by
  funext p; exact (Program.wfT_eq (Program.coh_nil p)).symm

end Millipede
