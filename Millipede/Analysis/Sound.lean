module

public import Millipede.Analysis.Loop

@[expose] public section

/-!
# Soundness of the analyser

The main theorem is `Exp.an_sound`. It says that, from an abstract environment that holds of the
environment, the analysis of `e` describes its value and the components of a loop body's
hand-back tuple, and that `e.safe` holds when the analysis certifies the obligations. It assumes
`e.LoopsOk`, which says that the hand-back constructors of loop bodies are tuple constructors.

## Theorem map

`Exp.an_sound` concludes `SoundAt`, the four guarantees of an analysis. Its loop case uses
`loopAn_sound`, which rests on `loopAttempt_inv` and the lemmas of Loop.lean, and
`loopRelax_safe` for the relaxed loop. `Exp.safe_of_safeBy` and `Exp.safe_of_relax` apply it to
the decision procedure `Exp.safeBy` from input intervals that hold (`ItvsHold`), and `mp def`
cites these two to prove a function's obligations. `Exp.loopsOk_of_hasLoop` proves `LoopsOk` for
a term without loops.
-/

namespace Millipede.Analysis

open Millipede

variable {fnSigs : List FSig} {varTypes : List Ty} {deep : Bool} {F : FEnv fnSigs}

/-! ## The environment of a continuation after a write and a binder -/

/-- The environment after a write to the variables `ks` and a new binder, which top describes. -/
theorem AEnv.sat_killPush {s : Ty} {ks : List Nat} {A : AEnv varTypes} {env env' : Env varTypes} (hA : A.sat env)
    (he : AgreeOff ks env env') (x : s.carrier) : ((A.kill ks).push {}).sat (.cons x env') :=
  AEnv.sat_push (AEnv.sat_kill hA he) (AVal.sat_top _ _)

/-- The continuation's value, described again as before the write. -/
theorem AVal.sat_forgetUnshift {s t : Ty} {ks : List Nat} {a : AVal (s :: varTypes)} {env env' : Env varTypes}
    (he : AgreeOff ks env env') {x : s.carrier} {v : t.carrier} (h : a.sat (.cons x env') v) :
    (a.unshift.forget ks).sat env v :=
  AVal.sat_forget (AgreeOff.symm he) (AVal.sat_unshift h)


/-- The candidates describe the state of a loop at iteration `j`. -/
def LoopInv {s : Ty} {ts : List Ty} (ca : Cand) (cc : List Cand) (j : Nat)
    (st : s.carrier × (Ty.tup ts).carrier) : Prop :=
  (ca.atJ j : AVal []).sat .nil st.1 ∧ CandsSat j cc ts st.2

/-- The chosen attempt is one of the attempts. -/
theorem loopPick_eq {s : Ty} {ts : List Ty} (n : Nat) (cs : Carry varTypes ts) (A : AEnv varTypes) (a0 : AVal varTypes)
    (fc fb : AEnv (.usize :: s :: varTypes) → Res (.usize :: s :: varTypes)) :
    ∃ ca cc, loopPick n cs A a0 fc fb = loopAttempt n cs A a0 fc fb ca cc := by
  dsimp only [loopPick]
  split
  · exact ⟨_, _, rfl⟩
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩

/-- What a valid attempt of the loop analysis guarantees about the loop's run. The candidates `ca`
and `cc` describe the initial state, and an iteration that runs from a described state, with its
counter `j` below `n`, satisfies the body's environment, satisfies it again under the facts of the
condition when the condition holds, and then hands back a state described at iteration `j + 1`.
This is proof-only evidence. -/
structure LoopAttemptInv (oracle : Oracle) (F : FEnv fnSigs) {s : Ty} {ts : List Ty} (n : Nat) (cs : Carry varTypes ts)
    (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (A : AEnv varTypes)
    (env : Env varTypes) (ca : Cand) (cc : List Cand) : Prop where
  /-- the candidates describe the initial state -/
  initInv : LoopInv ca cc 0 (init.denote env, cs.get env)
  /-- an iteration from a described state satisfies the body's environment -/
  bodySat : ∀ j (st : s.carrier × (Ty.tup ts).carrier), j < n → LoopInv ca cc j st →
    (bodyA n A cs ca cc).sat (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2)))
  /-- when the condition holds, the iteration satisfies the environment under its facts -/
  condSat : ∀ j (st : s.carrier × (Ty.tup ts).carrier) w', j < n → LoopInv ca cc j st →
    (c.denote oracle F (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) w').1 = true →
    ((bodyA n A cs ca cc).assumeAll (c.an deep (bodyA n A cs ca cc)).v.t).sat
      (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2)))
  /-- when the condition holds, the body hands back a state described at the next iteration -/
  nextInv : ∀ j (st : s.carrier × (Ty.tup ts).carrier) w', j < n → LoopInv ca cc j st →
    (c.denote oracle F (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) w').1 = true →
    LoopInv ca cc (j + 1) (body.denote oracle F (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2)))
      (c.denote oracle F (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) w').2).1

/-- A valid attempt of the loop analysis meets `LoopAttemptInv`: its candidates describe the
initial state and every iteration that runs. The proof reads the validity check field by field
and steps the candidates with `candsOk_step`. -/
theorem loopAttempt_inv (oracle : Oracle) {s : Ty} {ts : List Ty} (n : Nat) (cs : Carry varTypes ts)
    (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts)))
    (hc : ∀ B env' w', AEnv.sat B env' → (c.an deep B).v.sat env' (c.denote oracle F env' w').1)
    (hb : ∀ B env' w', AEnv.sat B env' →
      TupSat env' (body.an deep B).cs (s :: ts) (body.denote oracle F env' w').1)
    {A : AEnv varTypes} {env : Env varTypes} (hA : A.sat env) (hn : n < 2 ^ 64) (hd : cs.distinct = true)
    {ca : Cand} {cc : List Cand}
    (hv : (loopAttempt n cs A (A.atomV init) (fun B => c.an deep B) (fun B => body.an deep B) ca
      cc).valid = true) :
    LoopAttemptInv (deep := deep) oracle F n cs init c body A env ca cc := by
  simp only [loopAttempt, Bool.and_eq_true] at hv
  obtain ⟨⟨hi, hci⟩, hok⟩ := hv
  -- The body's environment holds at every described state; the condition's facts add to it.
  have hB : ∀ j (st : s.carrier × (Ty.tup ts).carrier), j < n → LoopInv ca cc j st →
      (bodyA n A cs ca cc).sat (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) :=
    fun j st hj hP => sat_bodyA hA cs hd hj hn hP.1 hP.2
  have hB' : ∀ j (st : s.carrier × (Ty.tup ts).carrier) w', j < n → LoopInv ca cc j st →
      (c.denote oracle F (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) w').1 = true →
      ((bodyA n A cs ca cc).assumeAll (c.an deep (bodyA n A cs ca cc)).v.t).sat
        (.cons (UInt64.ofNat j) (.cons st.1 (cs.set env st.2))) :=
    fun j st w' hj hP hct => AEnv.sat_assumeAll (hB j st hj hP) ((AVal.sat_bool (hc _ _ w' (hB j st hj hP))).1 hct)
  exact ⟨⟨Cand.init_sat hi (A.atomV_sat hA init), candsInit_sat hA cs cc hci⟩, hB, hB',
    fun j st w' hj hP hct => candsOk_step (by omega) hok (hb _ _ _ (hB' j st w' hj hP hct))⟩

/-- The analysis of a loop is sound, given that of its condition, body and continuation. -/
theorem loopAn_sound (oracle : Oracle) {s u : Ty} {ts : List Ty} (n : Nat) (cs : Carry varTypes ts)
    (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u)
    (hc : ∀ B env' w', AEnv.sat B env' → (c.an deep B).v.sat env' (c.denote oracle F env' w').1 ∧
      ((c.an deep B).ok = true → c.safe oracle F env' w'))
    (hb : ∀ B env' w', AEnv.sat B env' →
      TupSat env' (body.an deep B).cs (s :: ts) (body.denote oracle F env' w').1 ∧
      ((body.an deep B).ok = true → body.safe oracle F env' w'))
    (hk : ∀ B env' w', AEnv.sat B env' → (k.an deep B).v.sat env' (k.denote oracle F env' w').1 ∧
      ((k.an deep B).ok = true → k.safe oracle F env' w'))
    (A : AEnv varTypes) (env : Env varTypes) (w : World) (hA : A.sat env) :
    (loopAn n cs (A.atomV init) (fun B => c.an deep B) (fun B => body.an deep B) (fun B => k.an deep B) A).v.sat
        env ((Exp.loop n cs init c body k).denote oracle F env w).1 ∧
      ((loopAn n cs (A.atomV init) (fun B => c.an deep B) (fun B => body.an deep B) (fun B => k.an deep B)
        A).ok = true → (Exp.loop n cs init c body k).safe oracle F env w) := by
  -- The loop's semantics.
  let cond := fun (i : UInt64) (st : s.carrier × (Ty.tup ts).carrier) (w : World) =>
    c.denote oracle F (.cons i (.cons st.1 (cs.set env st.2))) w
  let bodyF := fun (i : UInt64) (st : s.carrier × (Ty.tup ts).carrier) (w : World) =>
    body.denote oracle F (.cons i (.cons st.1 (cs.set env st.2))) w
  let r := loopDenote cond bodyF n 0 (init.denote env, cs.get env) w
  have hden : (Exp.loop n cs init c body k).denote oracle F env w =
      k.denote oracle F (.cons r.1.1 (cs.set env r.1.2)) r.2 := rfl
  have hsafe : (Exp.loop n cs init c body k).safe oracle F env w ↔
      loopSafe (fun i st w => c.safe oracle F (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.safe oracle F (.cons i (.cons st.1 (cs.set env st.2))) w) cond bodyF n 0
        (init.denote env, cs.get env) w ∧ k.safe oracle F (.cons r.1.1 (cs.set env r.1.2)) r.2 := Iff.rfl
  rw [hden, hsafe]
  have hagr : AgreeOff cs.idxs env (cs.set env r.1.2) := Carry.set_agree cs env r.1.2
  -- The continuation, with no information on the state.
  have htop := AEnv.sat_killPush hA hagr r.1.1
  have hdflt := AVal.sat_forgetUnshift hagr (hk _ _ r.2 htop).1
  by_cases hnd : (decide (n < 2 ^ 64) && cs.distinct) = true
  · simp only [loopAn, hnd, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨hn, hd⟩ := hnd
    obtain ⟨ca, cc, hpick⟩ := loopPick_eq n cs A (A.atomV init) (fun B => c.an deep B)
      (fun B => body.an deep B)
    simp only [hpick]
    by_cases hv : (loopAttempt n cs A (A.atomV init) (fun B => c.an deep B) (fun B => body.an deep B) ca
      cc).valid = true
    · simp only [hv, ↓reduceIte, Bool.true_and]
      have hinv := loopAttempt_inv oracle n cs init c body (fun B e w hB => (hc B e w hB).1)
        (fun B e w hB => (hb B e w hB).1) hA hn hd hv
      obtain ⟨j, hj, hPj⟩ := loopDenote_invJ (LoopInv ca cc) cond bodyF n 0 _ w hinv.initInv
        (fun j a w' _ hj hP hct => hinv.nextInv j a w' (by omega) hP hct)
      have hK := sat_stateA hA cs hd (j := n) (Cand.atJ_mono (by omega) hPj.1)
        (CandsSat.mono (by omega) hPj.2)
      refine ⟨AVal.sat_forgetUnshift hagr (hk _ _ _ hK).1, fun hok' => ?_⟩
      simp only [loopAttempt, Bool.and_eq_true] at hok'
      obtain ⟨⟨hokc, hokb⟩, hokk⟩ := hok'
      refine ⟨loopSafe_invJ (LoopInv ca cc) _ _ cond bodyF n 0 _ w hinv.initInv fun j a w' _ hj hP => ?_,
        (hk _ _ _ hK).2 hokk⟩
      exact ⟨(hc _ _ w' (hinv.bodySat j a (by omega) hP)).2 hokc, fun hct =>
        ⟨(hb _ _ _ (hinv.condSat j a w' (by omega) hP hct)).2 hokb, hinv.nextInv j a w' (by omega) hP hct⟩⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      exact ⟨hdflt, fun h => by simp at h⟩
  · simp only [loopAn, hnd, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hdflt, fun h => by simp at h⟩

end Millipede.Analysis

namespace Millipede.Analysis

open Millipede

/-! ## The relaxed term -/

theorem _root_.Millipede.Prim.denote_wrap {ps : List Ty} {r : Ty} (p : Prim ps r)
    (env : Env ps) : p.wrap.denote env = p.denote env := by
  cases p <;> try rfl
  all_goals rcases env with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> rfl

/-- The relaxed term has the same denotation. -/
theorem _root_.Millipede.Exp.relax_denote (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (A : AEnv varTypes) (env : Env varTypes) (w : World), (e.relax deep A).1.denote oracle F env w = e.denote oracle F env w := by
  induction e <;> intro A env w
  case ite c e₁ e₂ ih₁ ih₂ =>
    rcases c with m | b
    · simp only [Exp.relax, Exp.anR, Exp.denote] at ih₁ ih₂ ⊢; simp only [ih₁, ih₂]
    · cases b <;> rfl
  case prim p args =>
    simp only [Exp.relax, Exp.anR]
    split
    · split <;> simp [Exp.denote, Prim.denote_wrap]
    · rfl
  case loop n cs init c body k ihc ihb ihk =>
    simp only [Exp.relax, Exp.anR] at ihc ihb ihk ⊢
    split <;> simp only [Exp.denote, ihc, ihb, ihk]
  case callB => cases deep <;> rfl
  all_goals simp_all [Exp.relax, Exp.anR, Exp.denote, keep]

/-- The obligations of a loop transfer iteration by iteration along an invariant. -/
theorem loopSafe_mono {σ : Type} (P : Nat → σ → Prop) (cS bS cS' bS' : UInt64 → σ → World → Prop)
    (cond : UInt64 → σ → World → Bool × World) (body : UInt64 → σ → World → σ × World) :
    ∀ (n i : Nat) (acc : σ) (w : World), P i acc →
      (∀ j a w, i ≤ j → j < i + n → P j a → (cS' (UInt64.ofNat j) a w → cS (UInt64.ofNat j) a w) ∧
        ((cond (UInt64.ofNat j) a w).1 = true →
          (bS' (UInt64.ofNat j) a (cond (UInt64.ofNat j) a w).2 →
            bS (UInt64.ofNat j) a (cond (UInt64.ofNat j) a w).2) ∧
          P (j + 1) (body (UInt64.ofNat j) a (cond (UInt64.ofNat j) a w).2).1)) →
      loopSafe cS' bS' cond body n i acc w → loopSafe cS bS cond body n i acc w := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; trivial
  | succ n ih =>
    intro i acc w hP h hs
    have hi := h i acc w (Nat.le_refl _) (by omega) hP
    exact ⟨hi.1 hs.1, fun hc => ⟨(hi.2 hc).1 (hs.2 hc).1,
      ih _ _ _ (hi.2 hc).2 (fun j a w h1 h2 => h j a w (by omega) (by omega)) (hs.2 hc).2⟩⟩

/-- The relaxed loop's obligations imply the loop's, given that the relaxed condition's, body's
and continuation's do. -/
theorem loopRelax_safe (oracle : Oracle) {s u : Ty} {ts : List Ty} (n : Nat) (cs : Carry varTypes ts)
    (init : Atom varTypes s) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u)
    (hc : ∀ B env' w', AEnv.sat B env' → (c.an deep B).v.sat env' (c.denote oracle F env' w').1 ∧
      ((c.relax deep B).1.safe oracle F env' w' → c.safe oracle F env' w'))
    (hb : ∀ B env' w', AEnv.sat B env' →
      TupSat env' (body.an deep B).cs (s :: ts) (body.denote oracle F env' w').1 ∧
      ((body.relax deep B).1.safe oracle F env' w' → body.safe oracle F env' w'))
    (hk : ∀ B env' w', AEnv.sat B env' → (k.relax deep B).1.safe oracle F env' w' → k.safe oracle F env' w')
    (A : AEnv varTypes) (env : Env varTypes) (w : World) (hA : A.sat env)
    (h : ((Exp.loop n cs init c body k).relax deep A).1.safe oracle F env w) :
    (Exp.loop n cs init c body k).safe oracle F env w := by
  let cond := fun (i : UInt64) (st : _ × (Ty.tup _).carrier) (w : World) =>
    c.denote oracle F (.cons i (.cons st.1 (cs.set env st.2))) w
  let bodyF := fun (i : UInt64) (st : _ × (Ty.tup _).carrier) (w : World) =>
    body.denote oracle F (.cons i (.cons st.1 (cs.set env st.2))) w
  let r := loopDenote cond bodyF n 0 (init.denote env, cs.get env) w
  simp only [Exp.relax, Exp.anR] at h
  split at h
  · next hnd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnd
    obtain ⟨⟨hn, hd⟩, hv⟩ := hnd
    obtain ⟨ca, cc, hpick⟩ := loopPick_eq n cs A (A.atomV init) (fun B => c.an deep B)
      (fun B => body.an deep B)
    simp only [hpick] at h hv
    simp only [Exp.safe, Exp.relax_denote] at h
    have hinv := loopAttempt_inv oracle n cs init c body
      (fun B e w hB => (hc B e w hB).1) (fun B e w hB => (hb B e w hB).1) hA hn hd hv
    obtain ⟨j, hj, hPj⟩ := loopDenote_invJ (LoopInv ca cc) cond bodyF n 0 _ w hinv.initInv
      (fun j a w' _ hj hP hct => hinv.nextInv j a w' (by omega) hP hct)
    have hK := sat_stateA hA cs hd (j := n) (Cand.atJ_mono (by omega) hPj.1)
      (CandsSat.mono (by omega) hPj.2)
    refine ⟨loopSafe_mono (LoopInv ca cc) _ _ _ _ cond bodyF n 0 _ w hinv.initInv
      (fun j a w' _ hj hP => ?_) h.1, hk _ _ _ hK h.2⟩
    exact ⟨(hc _ _ _ (hinv.bodySat j a (by omega) hP)).2, fun hct =>
      ⟨(hb _ _ _ (hinv.condSat j a w' (by omega) hP hct)).2, hinv.nextInv j a w' (by omega) hP hct⟩⟩
  · simp only [Exp.safe] at h
    exact ⟨h.1, hk _ _ _ (AEnv.sat_killPush hA (Carry.set_agree cs env r.1.2) _) h.2⟩

/-! ## Soundness -/

/-- What the analysis of `e` from `A` guarantees in an environment `env` that `A` describes, for a
run from the world `w`. This is proof-only evidence. -/
structure SoundAt (deep : Bool) (oracle : Oracle) (F : FEnv fnSigs) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (A : AEnv varTypes)
    (env : Env varTypes) (w : World) : Prop where
  /-- the analysis describes the term's value -/
  value : (e.an deep A).v.sat env (e.denote oracle F env w).1
  /-- for a loop body whose tail builds its hand-back tuple, the analysis describes the tuple's
  components -/
  tuple : ∀ {s : Ty} {ts : List Ty} (ht : t = .pair s (.tup ts)), e.TailsOk ht →
    TupSat env (e.an deep A).cs (s :: ts)
      (cast (congrArg Ty.carrier ht) (e.denote oracle F env w).1 : (Ty.pair s (Ty.tup ts)).carrier)
  /-- the obligations hold when the analysis certifies them -/
  safe : (e.an deep A).ok = true → e.safe oracle F env w
  /-- the obligations of the relaxed term imply those of the term -/
  relaxSafe : (e.relax deep A).1.safe oracle F env w → e.safe oracle F env w

/-- A term that is not relaxed and whose analysis returns top, no components and `ok = false`, or
`true` with no obligation, is trivially sound. -/
theorem SoundAt.top {oracle : Oracle} {varTypes : List Ty} {t : Ty} {e : Exp fnSigs varTypes t} {A : AEnv varTypes} {env : Env varTypes}
    {w : World} (hv : (e.an deep A).v = {}) (hc : (e.an deep A).cs = []) (hr : (e.relax deep A).1 = e)
    (hs : (e.an deep A).ok = true → e.safe oracle F env w) : SoundAt deep oracle F e A env w :=
  ⟨by rw [hv]; exact AVal.sat_top _ _, fun _ _ => by rw [hc]; trivial, hs, by rw [hr]; exact id⟩

/-- Two arms whose results are joined. -/
theorem Res.join_v {varTypes : List Ty} {r₁ r₂ : Res varTypes} {env : Env varTypes} {t : Ty} {v : t.carrier}
    (h : r₁.v.sat env v ∨ r₂.v.sat env v) : (r₁.join r₂).v.sat env v :=
  h.elim AVal.sat_join_l AVal.sat_join_r

/-- The analysis of `e` is sound under `oracle`: from an abstract environment that holds, it
describes the value of `e`, in the sense of `SoundAt`, whenever the loops of `e` build their
hand-back tuples with tuple constructors. -/
def _root_.Millipede.Exp.AnSound (deep : Bool) (oracle : Oracle) (F : FEnv fnSigs) {t : Ty} (e : Exp fnSigs varTypes t) : Prop :=
  ∀ (A : AEnv varTypes) (env : Env varTypes) (w : World), e.LoopsOk deep → A.sat env →
    SoundAt deep oracle F e A env w

/-- The analysis is sound on a `let`, given that it is sound on the subterms. -/
theorem Exp.anSound_let_ (oracle : Oracle) {varTypes : List Ty} {s t : Ty} (e₁ : Exp fnSigs varTypes s) (e₂ : Exp fnSigs (s :: varTypes) t)
    (ih₁ : e₁.AnSound deep oracle F) (ih₂ : e₂.AnSound deep oracle F) : (Exp.let_ e₁ e₂).AnSound deep oracle F := by
  intro A env w hL hA
  have h₁ := ih₁ A env w hL.1 hA
  have h₂ := ih₂ _ _ (e₁.denote oracle F env w).2 hL.2 (AEnv.sat_push hA (AVal.sat_shift.mpr h₁.value))
  refine ⟨AVal.sat_unshift h₂.value, fun ht hT => TupSat.unshift (h₂.tuple ht hT), fun hok => ?_,
    fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨h₁.safe hok.1, h₂.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    rw [← Exp.relax, Exp.relax_denote] at hr
    exact ⟨h₁.relaxSafe hr.1, h₂.relaxSafe hr.2⟩

/-- The analysis is sound on a conditional, given that it is sound on the subterms. -/
theorem Exp.anSound_ite (oracle : Oracle) {varTypes : List Ty} {t : Ty} (c : Atom varTypes .bool) (e₁ e₂ : Exp fnSigs varTypes t)
    (ih₁ : e₁.AnSound deep oracle F) (ih₂ : e₂.AnSound deep oracle F) : (Exp.ite c e₁ e₂).AnSound deep oracle F := by
  intro A env w hL hA
  rcases c with m | b
  · have hb := AVal.sat_bool (hA.1 m)
    have h₁ := fun hc => ih₁ _ env w hL.1 (AEnv.sat_assumeAll hA (hb.1 hc))
    have h₂ := fun hc => ih₂ _ env w hL.2 (AEnv.sat_assumeAll hA (hb.2 hc))
    cases hc : (env.get m : Bool)
    · refine ⟨?_, fun ht hT => ?_, fun hok => ⟨fun h' => ?_, fun _ => (h₂ hc).safe ?_⟩,
        fun hr => ⟨fun h' => ?_, fun _ => (h₂ hc).relaxSafe ?_⟩⟩
      · simp only [Exp.an, Exp.anR, Exp.denote, Atom.denote, hc]
        exact Res.join_v (.inr (h₂ hc).value)
      · simp only [Exp.an, Exp.anR, Exp.denote, Atom.denote, hc, Res.join]
        exact TupSat.join_r ((h₂ hc).tuple ht hT.2)
      all_goals simp_all [Atom.denote, Exp.an, Exp.relax, Exp.anR, Res.join, Exp.safe]
    · refine ⟨?_, fun ht hT => ?_, fun hok => ⟨fun _ => (h₁ hc).safe ?_, fun h' => ?_⟩,
        fun hr => ⟨fun _ => (h₁ hc).relaxSafe ?_, fun h' => ?_⟩⟩
      · simp only [Exp.an, Exp.anR, Exp.denote, Atom.denote, hc]
        exact Res.join_v (.inl (h₁ hc).value)
      · simp only [Exp.an, Exp.anR, Exp.denote, Atom.denote, hc, Res.join]
        exact TupSat.join_l ((h₁ hc).tuple ht hT.1)
      all_goals simp_all [Atom.denote, Exp.an, Exp.relax, Exp.anR, Res.join, Exp.safe]
  · cases b
    · have h := ih₂ A env w hL.2 hA
      exact ⟨h.value, fun ht hT => h.tuple ht hT.2,
        fun hok => ⟨fun h' => by simp [Atom.denote] at h', fun _ => h.safe hok⟩, id⟩
    · have h := ih₁ A env w hL.1 hA
      exact ⟨h.value, fun ht hT => h.tuple ht hT.1,
        fun hok => ⟨fun _ => h.safe hok, fun h' => by simp [Atom.denote] at h'⟩, id⟩

/-- The analysis is sound on a match on a result, given that it is sound on the subterms. -/
theorem Exp.anSound_match_ (oracle : Oracle) {varTypes : List Ty} {ε α t : Ty} (s : Atom varTypes (.result ε α))
    (eE : Exp fnSigs (ε :: varTypes) t) (eO : Exp fnSigs (α :: varTypes) t) (ihE : eE.AnSound deep oracle F)
    (ihO : eO.AnSound deep oracle F) : (Exp.match_ s eE eO).AnSound deep oracle F := by
  intro A env w hL hA
  have hE := fun e => ihE (A.push {}) (.cons e env) w hL.1 (AEnv.sat_push hA (AVal.sat_top _ _))
  have hO := fun a => ihO (A.push {}) (.cons a env) w hL.2 (AEnv.sat_push hA (AVal.sat_top _ _))
  refine ⟨?_, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Exp.denote]
    cases hs : (s.denote env : Except _ _) with
    | error e => exact Res.join_v (.inl (AVal.sat_unshift (hE e).value))
    | ok a => exact Res.join_v (.inr (AVal.sat_unshift (hO a).value))
  · simp only [Exp.an, Exp.anR, Res.join, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨fun e _ => (hE e).safe hok.1, fun a _ => (hO a).safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    exact ⟨fun e he => (hE e).relaxSafe (hr.1 e he), fun a ha => (hO a).relaxSafe (hr.2 a ha)⟩

/-- The analysis is sound on an extern call that writes memory, given that it is sound on the subterms. -/
theorem Exp.anSound_extMut (oracle : Oracle) {varTypes : List Ty} {u : Ty} (sig : ExtSig) (args : EArgs varTypes sig.params)
    (k : Exp fnSigs (.u64 :: varTypes) u) (ih : k.AnSound deep oracle F) : (Exp.extMut sig args k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff (EArgs.outRoots args) env (args.fill env env
      (fitOut (sig.call args env).outCaps (w.ask oracle (sig.call args env) sig.noreturn).1.bytesOut)
      (w.ask oracle (sig.call args env) sig.noreturn).1.result2) :=
    EArgs.fill_agree args env env _ _
  have h := ih _ _ (w.ask oracle (sig.call args env) sig.noreturn).2 hL
    (AEnv.sat_killPush hA hag (w.ask oracle (sig.call args env) sig.noreturn).1.result)
  refine ⟨AVal.sat_forgetUnshift hag h.value, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨EArgs.okA_sound hA args hok.1, h.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    exact ⟨hr.1, h.relaxSafe hr.2⟩

/-- The analysis is sound on a constructor, given that it is sound on the subterms. -/
theorem Exp.anSound_mk (oracle : Oracle) {varTypes : List Ty} {ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) :
    (Exp.mk c args : Exp fnSigs varTypes t).AnSound deep oracle F := by
  intro A env w _ hA
  refine ⟨AVal.sat_top _ _, fun {s ts} ht hT => ?_, fun _ => trivial, id⟩
  by_cases hk : c.kind = .tuple
  · obtain ⟨hps, hb⟩ := hT hk
    have hcs : ((Exp.mk c args : Exp fnSigs varTypes t).an deep A).cs = Exp.anR.argsAVals' A args := by
      simp [Exp.an, Exp.anR, hk]
    rw [hcs]
    have e : (cast (congrArg Ty.carrier ht) ((Exp.mk c args).denote oracle F env w).1 :
        (Ty.pair s (Ty.tup ts)).carrier) = Flat.tupBuild (s :: ts) (hps ▸ args.denote env) := hb _
    rw [e]
    subst hps; exact TupSat.args hA args
  · have hcs : ((Exp.mk c args : Exp fnSigs varTypes t).an deep A).cs = [] := by simp [Exp.an, Exp.anR, hk]
    rw [hcs]; trivial

/-- The analysis is sound on an assignment, given that it is sound on the subterms. -/
theorem Exp.anSound_assign (oracle : Oracle) {varTypes : List Ty} {t u : Ty} (p : Place varTypes t) (a : Atom varTypes t) (k : Exp fnSigs varTypes u)
    (ih : k.AnSound deep oracle F) : (Exp.assign p a k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff [p.root] (p.set env (a.denote env)) env :=
    AgreeOff.symm (agree_set p env _)
  have h := ih _ _ w hL (AEnv.sat_write hA p (A.atomV_sat hA a))
  refine ⟨AVal.sat_forget hag h.value, fun ht hT => TupSat.forget hag (h.tuple ht hT), fun hok => ?_,
    fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Bool.and_eq_true] at hok
    exact ⟨Place.okA_sound hA p hok.1, h.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    exact ⟨hr.1, h.relaxSafe hr.2⟩

/-- The analysis is sound on a case split, given that it is sound on the subterms. -/
theorem Exp.anSound_case (oracle : Oracle) {varTypes : List Ty} {t p q u : Ty} (s : Atom varTypes t) (sp : Split t p q)
    (eP : Exp fnSigs (p :: varTypes) u) (eQ : Exp fnSigs (q :: varTypes) u) (ihP : eP.AnSound deep oracle F)
    (ihQ : eQ.AnSound deep oracle F) : (Exp.case s sp eP eQ).AnSound deep oracle F := by
  intro A env w hL hA
  have hP := fun x => ihP (A.push {}) (.cons x env) w hL.1 (AEnv.sat_push hA (AVal.sat_top _ _))
  have hQ := fun y => ihQ (A.push {}) (.cons y env) w hL.2 (AEnv.sat_push hA (AVal.sat_top _ _))
  refine ⟨?_, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Exp.denote]
    cases hs : sp.split (s.denote env) with
    | inl x => exact Res.join_v (.inl (AVal.sat_unshift (hP x).value))
    | inr y => exact Res.join_v (.inr (AVal.sat_unshift (hQ y).value))
  · simp only [Exp.an, Exp.anR, Res.join, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨fun x _ => (hP x).safe hok.1, fun y _ => (hQ y).safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    exact ⟨fun x hx => (hP x).relaxSafe (hr.1 x hx), fun y hy => (hQ y).relaxSafe (hr.2 y hy)⟩

/-- The analysis is sound on a `put` into a slot array, given that it is sound on the subterms. -/
theorem Exp.anSound_put (oracle : Oracle) {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} (p : Place varTypes (.slots t n))
    (i : Atom varTypes .usize) (a : Atom varTypes t) (k : Exp fnSigs varTypes u) (ih : k.AnSound deep oracle F) :
    (Exp.put p i a k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff [p.root] env (p.set env (Slots.setCell (p.get env) (i.denote env).toNat
      (some (a.denote env)))) := agree_set p env _
  have h := ih _ _ w hL (AEnv.sat_kill hA hag)
  refine ⟨AVal.sat_forget (AgreeOff.symm hag) h.value, fun _ _ => trivial,
    fun h => by simp [Exp.an, Exp.anR] at h, fun hr => ?_⟩
  simp only [Exp.relax, Exp.anR, Exp.safe] at hr
  exact ⟨hr.1, h.relaxSafe hr.2⟩

/-- The analysis is sound on a `take` from a slot array, given that it is sound on the subterms. -/
theorem Exp.anSound_take (oracle : Oracle) {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} [Inhabited t.carrier]
    (p : Place varTypes (.slots t n)) (i : Atom varTypes .usize) (k : Exp fnSigs (t :: varTypes) u)
    (ih : k.AnSound deep oracle F) : (Exp.take p i k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff [p.root] env (p.set env (Slots.setCell (p.get env) (i.denote env).toNat
      none)) := agree_set p env _
  have h := ih _ _ w hL (AEnv.sat_killPush hA hag
    (((p.get env : Slots _ _).cell (i.denote env).toNat).getD default))
  refine ⟨AVal.sat_forgetUnshift hag h.value, fun _ _ => trivial,
    fun h => by simp [Exp.an, Exp.anR] at h, fun hr => ?_⟩
  simp only [Exp.relax, Exp.anR, Exp.safe] at hr
  exact ⟨hr.1, h.relaxSafe hr.2⟩

/-- The analysis is sound on a shared borrow, given that it is sound on the subterms. -/
theorem Exp.anSound_borrowShr (oracle : Oracle) {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t) (body : Exp fnSigs (t :: varTypes) u)
    (k : Exp fnSigs (u :: varTypes) v) (ihb : body.AnSound deep oracle F) (ihk : k.AnSound deep oracle F) :
    (Exp.borrowShr p body k).AnSound deep oracle F := by
  intro A env w hL hA
  have hb := ihb _ _ w hL.1 (AEnv.sat_push hA (AVal.sat_shift.mpr (Place.readV_sat hA p)))
  have hk := ihk _ _ (body.denote oracle F (.cons (p.get env) env) w).2 hL.2
    (AEnv.sat_push hA (AVal.sat_shift.mpr (AVal.sat_unshift hb.value)))
  refine ⟨AVal.sat_unshift hk.value, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨Place.okA_sound hA p hok.1.1, hb.safe hok.1.2, hk.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    rw [← Exp.relax, Exp.relax_denote] at hr
    exact ⟨hr.1, hb.relaxSafe hr.2.1, hk.relaxSafe hr.2.2⟩

/-- The analysis is sound on a mutable borrow, given that it is sound on the subterms. -/
theorem Exp.anSound_borrowMut (oracle : Oracle) {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t)
    (body : Exp fnSigs (t :: varTypes) (.pair u t)) (k : Exp fnSigs (u :: varTypes) v)
    (ihb : body.AnSound deep oracle F) (ihk : k.AnSound deep oracle F) : (Exp.borrowMut p body k).AnSound deep oracle F := by
  intro A env w hL hA
  have hb := ihb _ _ w hL.1 (AEnv.sat_push hA (AVal.sat_shift.mpr (Place.readV_sat hA p)))
  have hag : AgreeOff [p.root] env (p.set env (body.denote oracle F (.cons (p.get env) env) w).1.2) :=
    agree_set p env _
  have hk := ihk _ _ (body.denote oracle F (.cons (p.get env) env) w).2 hL.2
    (AEnv.sat_killPush hA hag (body.denote oracle F (.cons (p.get env) env) w).1.1)
  refine ⟨AVal.sat_forgetUnshift hag hk.value, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨Place.okA_sound hA p hok.1.1, hb.safe hok.1.2, hk.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    rw [← Exp.relax, Exp.relax_denote] at hr
    exact ⟨hr.1, hb.relaxSafe hr.2.1, hk.relaxSafe hr.2.2⟩

/-- The analysis is sound on a borrow of the two components of a pair place, given that it is sound
on the subterms. The two binders are described by nothing. -/
theorem Exp.anSound_borrowMut2 (oracle : Oracle) {varTypes : List Ty} {t u v : Ty}
    (p : Place varTypes (.pair t t)) (body : Exp fnSigs (t :: t :: varTypes) (.pair u (.pair t t)))
    (k : Exp fnSigs (u :: varTypes) v) (ihb : body.AnSound deep oracle F) (ihk : k.AnSound deep oracle F) :
    (Exp.borrowMut2 p body k).AnSound deep oracle F := by
  intro A env w hL hA
  have hb := ihb _ _ w hL.1 (AEnv.sat_push (AEnv.sat_push hA (AVal.sat_top _ (p.get env).1))
    (AVal.sat_top _ (p.get env).2))
  have hag : AgreeOff [p.root] env (p.set env (body.denote oracle F
      (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.2) := agree_set p env _
  have hk := ihk _ _ (body.denote oracle F (.cons (p.get env).2 (.cons (p.get env).1 env)) w).2
    hL.2 (AEnv.sat_killPush hA hag
      (body.denote oracle F (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.1)
  refine ⟨AVal.sat_forgetUnshift hag hk.value, fun _ _ => trivial, fun hok => ?_, fun hr => ?_⟩
  · simp only [Exp.an, Exp.anR, Res.unshift, Bool.and_eq_true] at hok
    exact ⟨Place.okA_sound hA p hok.1.1, hb.safe hok.1.2, hk.safe hok.2⟩
  · simp only [Exp.relax, Exp.anR, Exp.safe] at hr
    rw [← Exp.relax, Exp.relax_denote] at hr
    exact ⟨hr.1, hb.relaxSafe hr.2.1, hk.relaxSafe hr.2.2⟩

/-- The analysis is sound on a call with reference arguments, given that it is sound on the subterms. -/
theorem Exp.anSound_callRefB (oracle : Oracle) {varTypes : List Ty} {ps os : List Ty} {r u : Ty} (name : String) (req : Env ps → Prop)
    (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (ihk : k.AnSound deep oracle F) : (Exp.callRefB name req body args k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff (RArgs.mutRoots args) env
      (args.writeBack env (body.denote oracle F (args.denote env) w).1.2) :=
    RArgs.writeBack_agree args env _
  have h := ihk _ _ (body.denote oracle F (args.denote env) w).2 hL
    (AEnv.sat_killPush hA hag (body.denote oracle F (args.denote env) w).1.1)
  refine ⟨AVal.sat_forgetUnshift hag h.value, fun _ _ => trivial,
    fun h => by simp [Exp.an, Exp.anR] at h, fun hr => ?_⟩
  simp only [Exp.relax, Exp.anR, Exp.safe] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, h.relaxSafe hr.2.2.2⟩

/-- The analysis is sound on a call by signature with reference arguments, given that it is
sound on the continuation. -/
theorem Exp.anSound_callRef (oracle : Oracle) {varTypes : List Ty} {ps os : List Ty} {r u : Ty}
    {req : Env ps → Prop} (m : FMem ⟨ps, .pair r (.tup os), req⟩ fnSigs) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) (ihk : k.AnSound deep oracle F) :
    (Exp.callRef m args k).AnSound deep oracle F := by
  intro A env w hL hA
  have hag : AgreeOff (RArgs.mutRoots args) env
      (args.writeBack env (F.get m (args.denote env) w).1.2) :=
    RArgs.writeBack_agree args env _
  have h := ihk _ _ (F.get m (args.denote env) w).2 hL
    (AEnv.sat_killPush hA hag (F.get m (args.denote env) w).1.1)
  refine ⟨AVal.sat_forgetUnshift hag h.value, fun _ _ => trivial,
    fun h => by simp [Exp.an, Exp.anR] at h, fun hr => ?_⟩
  simp only [Exp.relax, Exp.anR, Exp.safe] at hr
  exact ⟨hr.1, hr.2.1, h.relaxSafe hr.2.2⟩

/-- The analysis is sound on a loop, given that it is sound on the subterms. -/
theorem Exp.anSound_loop (oracle : Oracle) {varTypes : List Ty} {ts : List Ty} {s u : Ty} (n : Nat) (cs : Carry varTypes ts) (init : Atom varTypes s)
    (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u)
    (ihc : c.AnSound deep oracle F) (ihb : body.AnSound deep oracle F) (ihk : k.AnSound deep oracle F) :
    (Exp.loop n cs init c body k).AnSound deep oracle F := by
  intro A env w hL hA
  have h := loopAn_sound oracle n cs init c body k
    (fun B env' w' hB => ⟨(ihc B env' w' hL.1 hB).value, (ihc B env' w' hL.1 hB).safe⟩)
    (fun B env' w' hB => ⟨(ihb B env' w' hL.2.1 hB).tuple rfl hL.2.2.1,
      (ihb B env' w' hL.2.1 hB).safe⟩)
    (fun B env' w' hB => ⟨(ihk B env' w' hL.2.2.2 hB).value, (ihk B env' w' hL.2.2.2 hB).safe⟩)
    A env w hA
  have hcs : ((Exp.loop n cs init c body k).an deep A).cs = [] := by
    simp only [Exp.an, Exp.anR]; unfold loopAn; split <;> rfl
  refine ⟨h.1, fun _ _ => by rw [hcs]; trivial, h.2, loopRelax_safe oracle n cs init c body k
    (fun B env' w' hB => ⟨(ihc B env' w' hL.1 hB).value, (ihc B env' w' hL.1 hB).relaxSafe⟩)
    (fun B env' w' hB => ⟨(ihb B env' w' hL.2.1 hB).tuple rfl hL.2.2.1,
      (ihb B env' w' hL.2.1 hB).relaxSafe⟩)
    (fun B env' w' hB => (ihk B env' w' hL.2.2.2 hB).relaxSafe) A env w hA⟩

/-- The analyser and the relaxation are sound: from an abstract environment that holds, the
analysis of `e` describes its value and a loop body's hand-back tuple, the obligations it
certifies hold, and the relaxed term's obligations imply those of `e` (`SoundAt`). The term's
loop bodies must build their hand-back tuples with tuple constructors (`e.LoopsOk deep`). The proof
is by induction on `e`, with the transfer lemmas of Transfer.lean for each operation and
`loopAn_sound` and `loopRelax_safe` for a loop. -/
theorem Exp.an_sound (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (A : AEnv varTypes) (env : Env varTypes) (w : World), e.LoopsOk deep → A.sat env → SoundAt deep oracle F e A env w := by
  induction e with
  | atom a =>
    intro A env w _ hA
    exact ⟨A.atomV_sat hA a, fun _ _ => trivial, fun _ => trivial, fun _ => trivial⟩
  | let_ e₁ e₂ ih₁ ih₂ => exact Exp.anSound_let_ oracle e₁ e₂ ih₁ ih₂
  | ite c e₁ e₂ ih₁ ih₂ => exact Exp.anSound_ite oracle c e₁ e₂ ih₁ ih₂
  | prim p args =>
    intro A env w _ hA
    have h := anPrim_sound hA p args
    refine ⟨h.1, fun _ _ => trivial, h.2, fun hr => ?_⟩
    simp only [Exp.relax, Exp.anR] at hr
    split at hr
    · split at hr
      · next hc => exact h.2 hc
      · exact hr
    · exact hr
  | call m args => intro A env w _ _; exact SoundAt.top rfl rfl rfl fun h => nomatch h
  | callRef m args k ihk => exact Exp.anSound_callRef oracle m args k ihk
  | callB _ body args ih =>
    intro A env w hL hA
    cases deep with
    | false => exact SoundAt.top rfl rfl rfl fun h => nomatch h
    | true =>
      have h := ih _ (args.denote env) w hL (argsAVals_sat hA args)
      exact ⟨AVal.sat_plain h.value, fun _ _ => trivial, h.safe, id⟩
  | ok a => intro A env w _ _; exact SoundAt.top rfl rfl rfl fun _ => trivial
  | err a => intro A env w _ _; exact SoundAt.top rfl rfl rfl fun _ => trivial
  | match_ s eE eO ihE ihO => exact Exp.anSound_match_ oracle s eE eO ihE ihO
  | ext sig args =>
    intro A env w _ hA
    exact SoundAt.top rfl rfl rfl fun hok => EArgs.okA_sound hA args hok
  | extMut sig args k ih => exact Exp.anSound_extMut oracle sig args k ih
  | mk c args => exact Exp.anSound_mk oracle c args
  | read p =>
    intro A env w _ hA
    exact ⟨Place.readV_sat hA p, fun _ _ => trivial, fun hok => Place.okA_sound hA p hok, id⟩
  | assign p a k ih => exact Exp.anSound_assign oracle p a k ih
  | case s sp eP eQ ihP ihQ => exact Exp.anSound_case oracle s sp eP eQ ihP ihQ
  | put p i a k ih => exact Exp.anSound_put oracle p i a k ih
  | take p i k ih => exact Exp.anSound_take oracle p i k ih
  | borrowShr p body k ihb ihk => exact Exp.anSound_borrowShr oracle p body k ihb ihk
  | borrowMut p body k ihb ihk => exact Exp.anSound_borrowMut oracle p body k ihb ihk
  | borrowMut2 p body k ihb ihk => exact Exp.anSound_borrowMut2 oracle p body k ihb ihk
  | callRefB _ _ body args k _ ihk => exact Exp.anSound_callRefB oracle _ _ body args k ihk
  | guard => intro A env w _ _; exact SoundAt.top rfl rfl rfl fun _ => trivial
  | loop n cs init c body k ihc ihb ihk => exact Exp.anSound_loop oracle n cs init c body k ihc ihb ihk

end Millipede.Analysis

namespace Millipede.Analysis

open Millipede

/-! ## The decision procedure -/

/-- Input descriptions, one word interval per variable by index, with missing ones top. This is
the entry point for preconditions, whose bounds on parameters become these intervals. -/
def AEnv.ofItvs {varTypes : List Ty} (is : List Itv) : AEnv varTypes := ⟨is.map AVal.ofW, []⟩

/-- The intervals hold of an environment's word variables. -/
def ItvsHold : {varTypes : List Ty} → List Itv → Env varTypes → Prop
  | _, i :: is, .cons (t := t) v env =>
    (∀ h : t = .u64 ∨ t = .usize, i.mem (cast (Ty.wordCarrier h) v : UInt64).toNat) ∧ ItvsHold is env
  | _, _, _ => True

theorem ofItvs_get {varTypes : List Ty} : ∀ {is : List Itv} {env : Env varTypes}, ItvsHold is env →
    ∀ {t : Ty} (m : Mem t varTypes) {scopeTypes : List Ty} (e : Env scopeTypes),
      ((is[m.idx]?.map (AVal.ofW · [])).getD {} : AVal scopeTypes).sat e (env.get m)
  | [], _, _, _, _, _, e => by simpa using AVal.sat_top e _
  | _ :: _, .nil, _, _, m, _, _ => by cases m
  | i :: is, .cons v env, hh, _, m, _, e => by
    obtain ⟨h, hs⟩ := hh
    cases m with
    | here =>
      refine ⟨fun h' => ⟨by simpa [Mem.idx, AVal.ofW] using h h', by simp [Mem.idx, AVal.ofW]⟩,
        fun _ => by simpa [Mem.idx, AVal.ofW] using Itv.mem_top8 (UInt8.toNat_lt _),
        fun _ => by simp [Mem.idx, AVal.ofW]⟩
    | there m => simpa [Mem.idx] using ofItvs_get hs m e

theorem AEnv.sat_ofItvs {varTypes : List Ty} {is : List Itv} {env : Env varTypes} (h : ItvsHold is env) :
    (AEnv.ofItvs is : AEnv varTypes).sat env :=
  ⟨fun m => by simpa [AEnv.get, AEnv.ofItvs] using ofItvs_get h m env, by simp [AEnv.ofItvs]⟩

/-- The analyser's decision procedure, which says that every obligation of `e` is certified from
the input intervals `is`. -/
def _root_.Millipede.Exp.safeBy (deep : Bool) {varTypes : List Ty} {t : Ty} (is : List Itv) (e : Exp fnSigs varTypes t) : Bool :=
  (e.an deep (AEnv.ofItvs is)).ok

/-- If the analyser certifies `e` from input intervals that hold, the obligations of `e` hold. The
hypothesis `e.LoopsOk deep` says that the hand-back constructors of its loop bodies are tuple
constructors, which `rfl` proves for the terms of `mp def`. -/
theorem _root_.Millipede.Exp.safe_of_safeBy {varTypes : List Ty} {t : Ty} {is : List Itv} {e : Exp fnSigs varTypes t}
    (hL : e.LoopsOk deep) (h : e.safeBy deep is = true) (oracle : Oracle) (env : Env varTypes) (w : World)
    (hI : ItvsHold is env) : e.safe oracle F env w :=
  (Exp.an_sound oracle e _ env w hL (AEnv.sat_ofItvs hI)).safe h

/-- Partial certification. From input intervals that hold, the obligations of the relaxed term, in
which the overflow obligations the analyser certifies are dropped, imply those of the term. -/
theorem _root_.Millipede.Exp.safe_of_relax {varTypes : List Ty} {t : Ty} {is : List Itv} {e e' : Exp fnSigs varTypes t}
    (hL : e.LoopsOk deep) (he : (e.relax deep (AEnv.ofItvs is)).1 = e') (oracle : Oracle) (env : Env varTypes)
    (w : World) (hI : ItvsHold is env) (h : e'.safe oracle F env w) : e.safe oracle F env w :=
  (Exp.an_sound oracle e _ env w hL (AEnv.sat_ofItvs hI)).relaxSafe (he ▸ h)

end Millipede.Analysis

namespace Millipede.Analysis

open Millipede

theorem ItvsHold.nil {varTypes : List Ty} (env : Env varTypes) : ItvsHold [] env := by cases env <;> trivial

/-- A word parameter with an interval. -/
theorem ItvsHold.word {varTypes : List Ty} {i : Itv} {is : List Itv} {v : UInt64} {env : Env varTypes}
    (h : i.mem v.toNat) (hs : ItvsHold is env) : ItvsHold (i :: is) (Env.cons (t := .u64) v env) :=
  ⟨fun _ => by simpa using h, hs⟩

/-- A size parameter with an interval. -/
theorem ItvsHold.size {varTypes : List Ty} {i : Itv} {is : List Itv} {v : Word} {env : Env varTypes}
    (h : i.mem v.toNat) (hs : ItvsHold is env) : ItvsHold (i :: is) (Env.cons (t := .usize) v env) :=
  ⟨fun _ => by simpa using h, hs⟩

/-- A parameter without an interval. -/
theorem ItvsHold.top {varTypes : List Ty} {t : Ty} {is : List Itv} {v : t.carrier} {env : Env varTypes}
    (hs : ItvsHold is env) : ItvsHold (Itv.top :: is) (Env.cons v env) :=
  ⟨fun _ => Itv.mem_top (UInt64.toNat_lt _), hs⟩

/-- Componentwise sum of counts. -/
def addC (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

local infixl:65 " ⊕ₙ " => addC

/-- The number of overflow obligations, from `…Nuw` primitives, and of other partial operations of
a term, for reports. -/
def _root_.Millipede.Exp.oblCount (deep : Bool) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat × Nat
  | _, _, .let_ e₁ e₂ => e₁.oblCount deep ⊕ₙ e₂.oblCount deep
  | _, _, .ite _ e₁ e₂ => e₁.oblCount deep ⊕ₙ e₂.oblCount deep
  | _, _, .prim p _ => (if p.total then 0 else 1, 0)
  | _, _, .callB _ body _ => if deep then body.oblCount deep else (0, 0)
  | _, _, .match_ _ eE eO => eE.oblCount deep ⊕ₙ eO.oblCount deep
  | _, _, .ext _ args => (0, if args.total then 0 else 1)
  | _, _, .extMut _ _ k => k.oblCount deep ⊕ₙ (0, 1)
  | _, _, .read p => (0, if p.total then 0 else 1)
  | _, _, .assign p _ k => k.oblCount deep ⊕ₙ (0, if p.total then 0 else 1)
  | _, _, .case _ _ eP eQ => eP.oblCount deep ⊕ₙ eQ.oblCount deep
  | _, _, .put _ _ _ k => k.oblCount deep ⊕ₙ (0, 1)
  | _, _, .take (dflt := _) _ _ k => k.oblCount deep ⊕ₙ (0, 1)
  | _, _, .borrowShr p body k => body.oblCount deep ⊕ₙ k.oblCount deep ⊕ₙ (0, if p.total then 0 else 1)
  | _, _, .borrowMut p body k => body.oblCount deep ⊕ₙ k.oblCount deep ⊕ₙ (0, if p.total then 0 else 1)
  | _, _, .borrowMut2 p body k => body.oblCount deep ⊕ₙ k.oblCount deep ⊕ₙ (0, if p.total then 0 else 1)
  | _, _, .callRefB _ _ _ _ k => k.oblCount deep ⊕ₙ (0, 1)
  | _, _, .call _ _ => (0, 1)
  | _, _, .callRef _ _ k => k.oblCount deep ⊕ₙ (0, 1)
  | _, _, .loop _ _ _ c body k => c.oblCount deep ⊕ₙ body.oblCount deep ⊕ₙ k.oblCount deep
  | _, _, _ => (0, 0)

end Millipede.Analysis

namespace Millipede.Analysis

open Millipede

variable {fnSigs : List FSig}

/-- Whether a term has a loop, in its callees' bodies too when `deep` is set. -/
def _root_.Millipede.Exp.hasLoop (deep : Bool) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.hasLoop deep || e₂.hasLoop deep
  | _, _, .ite _ e₁ e₂ => e₁.hasLoop deep || e₂.hasLoop deep
  | _, _, .callB _ body _ => deep && body.hasLoop deep
  | _, _, .match_ _ eE eO => eE.hasLoop deep || eO.hasLoop deep
  | _, _, .extMut _ _ k => k.hasLoop deep
  | _, _, .assign _ _ k => k.hasLoop deep
  | _, _, .case _ _ eP eQ => eP.hasLoop deep || eQ.hasLoop deep
  | _, _, .put _ _ _ k => k.hasLoop deep
  | _, _, .take (dflt := _) _ _ k => k.hasLoop deep
  | _, _, .borrowShr _ body k => body.hasLoop deep || k.hasLoop deep
  | _, _, .borrowMut _ body k => body.hasLoop deep || k.hasLoop deep
  | _, _, .borrowMut2 _ body k => body.hasLoop deep || k.hasLoop deep
  | _, _, .callRefB _ _ _ _ k => k.hasLoop deep
  | _, _, .callRef _ _ k => k.hasLoop deep
  | _, _, .loop _ _ _ _ _ _ => true
  | _, _, _ => false

/-- A term without loops satisfies `LoopsOk`, which the kernel decides for such terms. -/
theorem _root_.Millipede.Exp.loopsOk_of_hasLoop {deep : Bool} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (h : e.hasLoop deep = false) : e.LoopsOk deep := by
  induction e <;> cases deep <;> simp_all [Exp.hasLoop, Exp.LoopsOk]

/-- Whether a place has a `Slots` selector, whose obligation the analyser never certifies. -/
def _root_.Millipede.Place.opaque {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => false
  | _, .field p _ => p.opaque
  | _, .index (dflt := _) p _ => p.opaque
  | _, .range p _ _ => p.opaque
  | _, .pair2 (dflt := _) p _ _ => p.opaque
  | _, _ => true

/-- Whether a term has an operation whose obligation the analyser never certifies, which is a
`put`, a `take`, a call by signature, a call with references, a `Slots` place or, without
`deep`, a call of a body. -/
def _root_.Millipede.Exp.hasOpaque (deep : Bool) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.hasOpaque deep || e₂.hasOpaque deep
  | _, _, .ite _ e₁ e₂ => e₁.hasOpaque deep || e₂.hasOpaque deep
  | _, _, .callB _ body _ => !deep || body.hasOpaque deep
  | _, _, .match_ _ eE eO => eE.hasOpaque deep || eO.hasOpaque deep
  | _, _, .extMut _ _ k => k.hasOpaque deep
  | _, _, .read p => p.opaque
  | _, _, .assign p _ k => p.opaque || k.hasOpaque deep
  | _, _, .case _ _ eP eQ => eP.hasOpaque deep || eQ.hasOpaque deep
  | _, _, .borrowShr p body k => p.opaque || body.hasOpaque deep || k.hasOpaque deep
  | _, _, .borrowMut p body k => p.opaque || body.hasOpaque deep || k.hasOpaque deep
  | _, _, .borrowMut2 p body k => p.opaque || body.hasOpaque deep || k.hasOpaque deep
  | _, _, .loop _ _ _ c body k => c.hasOpaque deep || body.hasOpaque deep || k.hasOpaque deep
  | _, _, .put _ _ _ _ | _, _, .take (dflt := _) _ _ _ | _, _, .callRefB _ _ _ _ _ => true
  | _, _, .call _ _ | _, _, .callRef _ _ _ => true
  | _, _, _ => false

/-- Whether the analyser can help with a term, by a cheap syntactic test that `mp def` uses to
skip it. The term must have overflow obligations, which the analyser may certify or relax, or no
operation that it never certifies. -/
def _root_.Millipede.Exp.anWorth (deep : Bool) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Bool :=
  e.nuwCount != 0 || !e.hasOpaque deep

end Millipede.Analysis
