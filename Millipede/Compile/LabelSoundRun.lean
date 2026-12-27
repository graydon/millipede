module

public import Millipede.Compile.LabelSoundState
public import Millipede.Compile.BorrowSoundCall

/-!
# One run of a term the label check accepts

A run of a term that Core's label check accepts keeps what `Holds` says of its store and gives
back values without references. Under a secret program counter it also changes no public cell,
no cell holding a reference or slice, and no event, and it leaves its block early only where the
check's outcome says that it may. `run` proves this by structural induction over the term, with
one lemma per constructor.

Each constructor's lemma reads what the check gave the term's parts from an inversion lemma such
as `check_letIn`. `Holds.set` and `Holds.writeBack` cover the writes of assignments and calls,
`refBound_run` covers the reference or slice a `let` binds, and `call_run` covers calls, whose
callees meet `EnvLabelled`. `check_bounded` proves that the check gives a value at least the
program counter's label, which `assign_run` uses, and `exit_result`, that the check allows an
early exit under a secret program counter only when the function's result is secret.
-/

namespace Millipede.LabelSound

open Millipede.Core
open Millipede.LabelCheck
open Millipede.Borrow.NoAlias (bind_eq_ok refFree pointsBelow allPointBelow allPointBelow_iff
  get_refFree held_set_sublist held_of_refFree pointsBelow_of_held mapM_getElem? passArgs_getElem?
  callExtern_refFree)

/-! ## What the check gives

Each lemma below reads, from a check of a term that succeeded, the checks of its parts and the
outcome built from them. -/

/-! ## Labels of reads -/

private theorem unbind_ok {α : Type} {r : Result α} {a : α} (h : unbind r = .ok a) : r = .ok a := by
  unfold unbind at h; split at h <;> simp_all [refuse]

@[expose] public def checkMode (scope : Scope) (cells : List Cell) :
    Option (List Bool) → Bool → Exp → Result Out
  | none, pc, e => check scope cells pc e
  | some lens, pc, e => checkLens scope cells lens pc e

@[expose] public def checkArmsMode (scope : Scope) (cells : List Cell) :
    Option (List Bool) → Bool → ExpList → Result Out
  | none, pc, arms => checkArms scope cells pc arms
  | some lens, pc, arms => checkArmsLens scope cells lens pc arms

@[expose] public def pushMode : Option (List Bool) → Bool → Option (List Bool)
  | none, _ => none
  | some lens, b => some (b :: lens)

@[expose] public def refBoundMode (cells : List Cell) : Option (List Bool) → Exp → Bool
  | none, _ => false
  | some lens, bound => refBoundFixedLen cells lens bound

public theorem checkMode_seq {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {first second : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.seq first second) = .ok out) :
    ∃ a b,
      checkMode scope cells mode pc first = .ok a ∧
        checkMode scope cells mode (pc || a.exit) second = .ok b ∧
        out = .at pc b.tree (a.exit || b.exit) := by
  cases mode <;> simp only [checkMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨a, ha, h⟩ := bind_eq_ok h; obtain ⟨b, hb, h⟩ := bind_eq_ok h;
     exact ⟨a, b, ha, hb, (Except.ok.inj h).symm⟩)

public theorem check_seq {scope : Scope} {cells : List Cell} {pc : Bool} {first second : Exp} {out : Out}
    (h : check scope cells pc (.seq first second) = .ok out) :
    ∃ a b,
      check scope cells pc first = .ok a ∧
        check scope cells (pc || a.exit) second = .ok b ∧
        out = .at pc b.tree (a.exit || b.exit) :=
  checkMode_seq (mode := none) h

public theorem checkLens_seq {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {first second : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.seq first second) = .ok out) :
    ∃ a b,
      checkLens scope cells lens pc first = .ok a ∧
        checkLens scope cells lens (pc || a.exit) second = .ok b ∧
        out = .at pc b.tree (a.exit || b.exit) :=
  checkMode_seq (mode := some lens) h

private theorem checkMode_letIn_retry {scope : Scope} {cells : List Cell}
    {mode : Option (List Bool)} {pc : Bool} {body : Exp} :
    ∀ {n : Nat} {t : LabelTree} {o : Out},
      retryBody (fun t => checkMode scope (⟨t, false⟩ :: cells) mode pc body) n t = .ok o →
        ∃ t', (∀ v₁ v₂, Noninterference.ValAgree t v₁ v₂ → Noninterference.ValAgree t' v₁ v₂) ∧
          checkMode scope (⟨t', false⟩ :: cells) mode pc body = .ok o
  | 0, t, o, h => by
    simp only [retryBody] at h
    exact ⟨t, fun _ _ h => h, unbind_ok h⟩
  | n + 1, t, o, h => by
    simp only [retryBody] at h
    rcases hbody : checkMode scope (⟨t, false⟩ :: cells) mode pc body with err | out' <;>
      simp only [hbody] at h
    · cases err with
      | raise idx sel need =>
        cases idx with
        | zero =>
          simp only at h
          split at h
          · cases h
          · obtain ⟨t', hmono, hres⟩ := checkMode_letIn_retry h
            exact ⟨t', fun v₁ v₂ hv =>
              hmono v₁ v₂ (ValAgree.mono (LabelTree.le_raiseAt t sel need) hv), hres⟩
        | succ _ => simp [unbind] at h
      | refuse _ => simp [unbind] at h
    · cases h; exact ⟨t, fun _ _ h => h, hbody⟩

public theorem checkMode_letIn {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {ty : Ty} {bound body : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.letIn ty bound body) = .ok out) :
    (∃ cell direct,
        refBound cells bound = some (.ok (cell, direct)) ∧
          checkMode scope (cell :: cells) (pushMode mode (refBoundMode cells mode bound)) pc body =
            .ok out) ∨
      (refBound cells bound = none ∧
        ∃ b t o,
          checkMode scope cells mode pc bound = .ok b ∧
            (∀ v₁ v₂, Noninterference.ValAgree b.tree v₁ v₂ → Noninterference.ValAgree t v₁ v₂) ∧
            checkMode scope (⟨t, false⟩ :: cells) (pushMode mode ty.isArr) (pc || b.exit) body =
              .ok o ∧
            out = .at pc o.tree (b.exit || o.exit)) := by
  cases mode with
  | none =>
    simp only [checkMode, check] at h
    split at h
    · rename_i label hl; obtain ⟨⟨cell, direct⟩, hlabel, h⟩ := bind_eq_ok h
      refine .inl ⟨cell, direct, by rw [hl, hlabel], ?_⟩
      split at h <;> first | cases h | exact unbind_ok h
    · rename_i hl; obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨t, hmono, hbody⟩ := checkMode_letIn_retry (mode := none) ho
      exact .inr ⟨hl, b, t, o, hb, hmono, hbody, (Except.ok.inj h).symm⟩
  | some lens =>
    simp only [checkMode, checkLens] at h
    split at h
    · rename_i label hl; obtain ⟨⟨cell, direct⟩, hlabel, h⟩ := bind_eq_ok h
      refine .inl ⟨cell, direct, by rw [hl, hlabel], ?_⟩
      split at h <;> first | cases h | exact unbind_ok h
    · rename_i hl; obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨o, ho, h⟩ := bind_eq_ok h
      obtain ⟨t, hmono, hbody⟩ := checkMode_letIn_retry (mode := some (ty.isArr :: lens)) ho
      exact .inr ⟨hl, b, t, o, hb, hmono, hbody, (Except.ok.inj h).symm⟩

public theorem check_letIn {scope : Scope} {cells : List Cell} {pc : Bool} {ty : Ty} {bound body : Exp}
    {out : Out} (h : check scope cells pc (.letIn ty bound body) = .ok out) :
    (∃ cell direct,
        refBound cells bound = some (.ok (cell, direct)) ∧
          check scope (cell :: cells) pc body = .ok out) ∨
      (refBound cells bound = none ∧
        ∃ b t o,
          check scope cells pc bound = .ok b ∧
            (∀ v₁ v₂, Noninterference.ValAgree b.tree v₁ v₂ → Noninterference.ValAgree t v₁ v₂) ∧
            check scope (⟨t, false⟩ :: cells) (pc || b.exit) body = .ok o ∧
            out = .at pc o.tree (b.exit || o.exit)) :=
  checkMode_letIn (mode := none) h

public theorem checkLens_letIn {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {ty : Ty} {bound body : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.letIn ty bound body) = .ok out) :
    (∃ cell direct,
        refBound cells bound = some (.ok (cell, direct)) ∧
          checkLens scope (cell :: cells) (refBoundFixedLen cells lens bound :: lens) pc body =
            .ok out) ∨
      (refBound cells bound = none ∧
        ∃ b t o,
          checkLens scope cells lens pc bound = .ok b ∧
            (∀ v₁ v₂, Noninterference.ValAgree b.tree v₁ v₂ → Noninterference.ValAgree t v₁ v₂) ∧
            checkLens scope (⟨t, false⟩ :: cells) (ty.isArr :: lens) (pc || b.exit) body = .ok o ∧
            out = .at pc o.tree (b.exit || o.exit)) :=
  checkMode_letIn (mode := some lens) h

public theorem checkMode_assign {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {p : Place} {rhs : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.assign p rhs) = .ok out) :
    ∃ r l,
      checkMode scope cells mode pc rhs = .ok r ∧
        placeLabel cells p = .ok l ∧
        LabelTree.le (r.tree.raise l.index) l.tree = true ∧ out = .at pc (.leaf false) r.exit := by
  cases mode <;> simp only [checkMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨r, hr, h⟩ := bind_eq_ok h; obtain ⟨l, hl, h⟩ := bind_eq_ok h;
     split at h
     · split at h <;> cases h
     · simp only [pure, Except.pure, Except.ok.injEq] at h
       exact ⟨r, l, hr, hl, by simp_all, h.symm⟩)

public theorem check_assign {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place} {rhs : Exp}
    {out : Out} (h : check scope cells pc (.assign p rhs) = .ok out) :
    ∃ r l,
      check scope cells pc rhs = .ok r ∧
        placeLabel cells p = .ok l ∧
        LabelTree.le (r.tree.raise l.index) l.tree = true ∧ out = .at pc (.leaf false) r.exit :=
  checkMode_assign (mode := none) h

public theorem checkLens_assign {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {p : Place} {rhs : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.assign p rhs) = .ok out) :
    ∃ r l,
      checkLens scope cells lens pc rhs = .ok r ∧
        placeLabel cells p = .ok l ∧
        LabelTree.le (r.tree.raise l.index) l.tree = true ∧ out = .at pc (.leaf false) r.exit :=
  checkMode_assign (mode := some lens) h

public theorem checkMode_ite {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {c : Atom} {t e : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.ite c t e) = .ok out) :
    ∃ lct ot oe,
      atomLabel cells c = .ok lct ∧
        checkMode scope cells mode (pc || lct.isSecret) t = .ok ot ∧
        checkMode scope cells mode (pc || lct.isSecret) e = .ok oe ∧
        out = .at pc ((ot.tree.join oe.tree).raise lct.isSecret) (ot.exit || oe.exit) := by
  cases mode <;> simp only [checkMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨lct, hc, h⟩ := bind_eq_ok h; obtain ⟨ot, ht, h⟩ := bind_eq_ok h;
     obtain ⟨oe, he, h⟩ := bind_eq_ok h; exact ⟨lct, ot, oe, hc, ht, he, (Except.ok.inj h).symm⟩)

public theorem check_ite {scope : Scope} {cells : List Cell} {pc : Bool} {c : Atom} {t e : Exp} {out : Out}
    (h : check scope cells pc (.ite c t e) = .ok out) :
    ∃ lct ot oe,
      atomLabel cells c = .ok lct ∧
        check scope cells (pc || lct.isSecret) t = .ok ot ∧
        check scope cells (pc || lct.isSecret) e = .ok oe ∧
        out = .at pc ((ot.tree.join oe.tree).raise lct.isSecret) (ot.exit || oe.exit) :=
  checkMode_ite (mode := none) h

public theorem checkLens_ite {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {c : Atom} {t e : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.ite c t e) = .ok out) :
    ∃ lct ot oe,
      atomLabel cells c = .ok lct ∧
        checkLens scope cells lens (pc || lct.isSecret) t = .ok ot ∧
        checkLens scope cells lens (pc || lct.isSecret) e = .ok oe ∧
        out = .at pc ((ot.tree.join oe.tree).raise lct.isSecret) (ot.exit || oe.exit) :=
  checkMode_ite (mode := some lens) h

public theorem checkMode_matchEnum {scope : Scope} {cells : List Cell}
    {mode : Option (List Bool)} {pc : Bool} {p : Place} {arms : ExpList} {out : Out}
    (h : checkMode scope cells mode pc (.matchEnum p arms) = .ok out) :
    ∃ l o,
      placeLabel cells p = .ok l ∧
        checkArmsMode scope (⟨.leaf (pc || l.tree.isSecret || l.index), false⟩ :: cells)
          (pushMode mode false) (pc || l.tree.isSecret || l.index) arms = .ok o ∧
        out = .at pc (o.tree.raise (pc || l.tree.isSecret || l.index)) o.exit := by
  cases mode <;> simp only [checkMode, checkArmsMode, check, checkLens, pushMode] at h ⊢ <;>
    (obtain ⟨l, hl, h⟩ := bind_eq_ok h; obtain ⟨o, ho, h⟩ := bind_eq_ok h;
     exact ⟨l, o, hl, unbind_ok ho, (Except.ok.inj h).symm⟩)

public theorem check_matchEnum {scope : Scope} {cells : List Cell} {pc : Bool} {p : Place} {arms : ExpList}
    {out : Out} (h : check scope cells pc (.matchEnum p arms) = .ok out) :
    ∃ l o,
      placeLabel cells p = .ok l ∧
        checkArms scope (⟨.leaf (pc || l.tree.isSecret || l.index), false⟩ :: cells)
          (pc || l.tree.isSecret || l.index) arms = .ok o ∧
        out = .at pc (o.tree.raise (pc || l.tree.isSecret || l.index)) o.exit :=
  checkMode_matchEnum (mode := none) h

public theorem checkLens_matchEnum {scope : Scope} {cells : List Cell} {lens : List Bool}
    {pc : Bool} {p : Place} {arms : ExpList} {out : Out}
    (h : checkLens scope cells lens pc (.matchEnum p arms) = .ok out) :
    ∃ l o,
      placeLabel cells p = .ok l ∧
        checkArmsLens scope (⟨.leaf (pc || l.tree.isSecret || l.index), false⟩ :: cells)
          (false :: lens) (pc || l.tree.isSecret || l.index) arms = .ok o ∧
        out = .at pc (o.tree.raise (pc || l.tree.isSecret || l.index)) o.exit :=
  checkMode_matchEnum (mode := some lens) h

public theorem checkMode_switch {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {a : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.switch a cases arms dflt) = .ok out) :
    ∃ lat oa od,
      atomLabel cells a = .ok lat ∧
        checkArmsMode scope cells mode (pc || lat.isSecret) arms = .ok oa ∧
        checkMode scope cells mode (pc || lat.isSecret) dflt = .ok od ∧
        out = .at pc ((oa.tree.join od.tree).raise lat.isSecret) (oa.exit || od.exit) := by
  cases mode <;> simp only [checkMode, checkArmsMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨lat, ha, h⟩ := bind_eq_ok h; obtain ⟨oa, hoa, h⟩ := bind_eq_ok h;
     obtain ⟨od, hod, h⟩ := bind_eq_ok h; exact ⟨lat, oa, od, ha, hoa, hod, (Except.ok.inj h).symm⟩)

public theorem check_switch {scope : Scope} {cells : List Cell} {pc : Bool} {a : Atom} {cases : List Nat}
    {arms : ExpList} {dflt : Exp} {out : Out}
    (h : check scope cells pc (.switch a cases arms dflt) = .ok out) :
    ∃ lat oa od,
      atomLabel cells a = .ok lat ∧
        checkArms scope cells (pc || lat.isSecret) arms = .ok oa ∧
        check scope cells (pc || lat.isSecret) dflt = .ok od ∧
        out = .at pc ((oa.tree.join od.tree).raise lat.isSecret) (oa.exit || od.exit) :=
  checkMode_switch (mode := none) (cases := cases) h

public theorem checkLens_switch {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {a : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.switch a cases arms dflt) = .ok out) :
    ∃ lat oa od,
      atomLabel cells a = .ok lat ∧
        checkArmsLens scope cells lens (pc || lat.isSecret) arms = .ok oa ∧
        checkLens scope cells lens (pc || lat.isSecret) dflt = .ok od ∧
        out = .at pc ((oa.tree.join od.tree).raise lat.isSecret) (oa.exit || od.exit) :=
  checkMode_switch (mode := some lens) (cases := cases) h

public theorem checkMode_loop {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {out : Out}
    (h : checkMode scope cells mode pc (.loop ty lo hi limit body) = .ok out) :
    ∃ llo lhi o,
      atomLabel cells lo = .ok llo ∧
        atomLabel cells hi = .ok lhi ∧
        checkMode scope (⟨.leaf (pc || llo.isSecret || lhi.isSecret), false⟩ :: cells)
          (pushMode mode false) (pc || llo.isSecret || lhi.isSecret) body = .ok o ∧
        (out = .at pc (.leaf false) o.exit ∧ ((pc || llo.isSecret || lhi.isSecret) = false → o.exit = false) ∨
          (pc || llo.isSecret || lhi.isSecret) = false ∧
            ∃ o',
              checkMode scope (⟨.leaf true, false⟩ :: cells) (pushMode mode false) true body = .ok o' ∧
                out = .at pc (.leaf false) o'.exit) := by
  cases mode <;> simp only [checkMode, check, checkLens, pushMode] at h ⊢ <;>
    (obtain ⟨llo, hll, h⟩ := bind_eq_ok h; obtain ⟨lhi, hlh, h⟩ := bind_eq_ok h;
     obtain ⟨o, ho, h⟩ := bind_eq_ok h;
     split at h;
     · obtain ⟨o', ho', h⟩ := bind_eq_ok h;
       exact ⟨llo, lhi, o, hll, hlh, unbind_ok ho,
         .inr ⟨by simp_all, o', unbind_ok ho', (Except.ok.inj h).symm⟩⟩;
     · exact ⟨llo, lhi, o, hll, hlh, unbind_ok ho,
         .inl ⟨(Except.ok.inj h).symm, fun hin => by cases hx : o.exit <;> simp_all⟩⟩)

public theorem check_loop {scope : Scope} {cells : List Cell} {pc : Bool} {ty : Scalar} {lo hi : Atom}
    {limit : Nat} {body : Exp} {out : Out}
    (h : check scope cells pc (.loop ty lo hi limit body) = .ok out) :
    ∃ llo lhi o,
      atomLabel cells lo = .ok llo ∧
        atomLabel cells hi = .ok lhi ∧
        check scope (⟨.leaf (pc || llo.isSecret || lhi.isSecret), false⟩ :: cells)
          (pc || llo.isSecret || lhi.isSecret) body = .ok o ∧
        (out = .at pc (.leaf false) o.exit ∧ ((pc || llo.isSecret || lhi.isSecret) = false → o.exit = false) ∨
          (pc || llo.isSecret || lhi.isSecret) = false ∧
            ∃ o',
              check scope (⟨.leaf true, false⟩ :: cells) true body = .ok o' ∧
                out = .at pc (.leaf false) o'.exit) :=
  checkMode_loop (mode := none) (ty := ty) (limit := limit) h

public theorem checkLens_loop {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp} {out : Out}
    (h : checkLens scope cells lens pc (.loop ty lo hi limit body) = .ok out) :
    ∃ llo lhi o,
      atomLabel cells lo = .ok llo ∧
        atomLabel cells hi = .ok lhi ∧
        checkLens scope (⟨.leaf (pc || llo.isSecret || lhi.isSecret), false⟩ :: cells)
          (false :: lens) (pc || llo.isSecret || lhi.isSecret) body = .ok o ∧
        (out = .at pc (.leaf false) o.exit ∧ ((pc || llo.isSecret || lhi.isSecret) = false → o.exit = false) ∨
          (pc || llo.isSecret || lhi.isSecret) = false ∧
            ∃ o',
              checkLens scope (⟨.leaf true, false⟩ :: cells) (false :: lens) true body = .ok o' ∧
                out = .at pc (.leaf false) o'.exit) :=
  checkMode_loop (mode := some lens) (ty := ty) (limit := limit) h

public theorem checkMode_call {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {callee : Callee} {sig : Sig} {args : List Atom} {out : Out}
    (h : checkMode scope cells mode pc (.call callee sig args) = .ok out) :
    ∃ value,
      callLabel scope.labels cells pc callee sig args = .ok value ∧ out = .at pc value false := by
  cases mode <;> simp only [checkMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨value, hv, h⟩ := bind_eq_ok h; exact ⟨value, hv, (Except.ok.inj h).symm⟩)

public theorem check_call {scope : Scope} {cells : List Cell} {pc : Bool} {callee : Callee} {sig : Sig}
    {args : List Atom} {out : Out} (h : check scope cells pc (.call callee sig args) = .ok out) :
    ∃ value,
      callLabel scope.labels cells pc callee sig args = .ok value ∧ out = .at pc value false :=
  checkMode_call (mode := none) h

public theorem checkLens_call {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {callee : Callee} {sig : Sig} {args : List Atom} {out : Out}
    (h : checkLens scope cells lens pc (.call callee sig args) = .ok out) :
    ∃ value,
      callLabel scope.labels cells pc callee sig args = .ok value ∧ out = .at pc value false :=
  checkMode_call (mode := some lens) h

public theorem checkMode_ret {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {a : Atom} {out : Out}
    (h : checkMode scope cells mode pc (.ret a) = .ok out) :
    ∃ la,
      atomLabel cells a = .ok la ∧
        LabelTree.le (la.raise pc) scope.result = true ∧ out = .at pc (.leaf false) pc := by
  cases mode <;> simp only [checkMode, check, checkLens] at h ⊢ <;>
    (obtain ⟨la, ha, h⟩ := bind_eq_ok h;
     split at h <;> first | (cases h; done) | exact ⟨la, ha, by simp_all, (Except.ok.inj h).symm⟩)

public theorem check_ret {scope : Scope} {cells : List Cell} {pc : Bool} {a : Atom} {out : Out}
    (h : check scope cells pc (.ret a) = .ok out) :
    ∃ la,
      atomLabel cells a = .ok la ∧
        LabelTree.le (la.raise pc) scope.result = true ∧ out = .at pc (.leaf false) pc :=
  checkMode_ret (mode := none) h

public theorem checkLens_ret {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {a : Atom} {out : Out} (h : checkLens scope cells lens pc (.ret a) = .ok out) :
    ∃ la,
      atomLabel cells a = .ok la ∧
        LabelTree.le (la.raise pc) scope.result = true ∧ out = .at pc (.leaf false) pc :=
  checkMode_ret (mode := some lens) h

public theorem checkMode_exit {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {e : Exp} {out : Out} (leaves : e = .brk ∨ e = .cont)
    (h : checkMode scope cells mode pc e = .ok out) :
    (pc = true → scope.result.allSecret = true) ∧ out = .at pc (.leaf false) pc := by
  cases mode <;> rcases leaves with rfl | rfl <;>
    simp only [checkMode, check, checkLens] at h <;>
    obtain ⟨u, hu, h⟩ := bind_eq_ok h <;>
    simp only [exitOk] at hu <;>
    split at hu <;>
    first | cases hu; done | exact ⟨fun e => by simp_all, (Except.ok.inj h).symm⟩

public theorem check_exit {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {out : Out}
    (leaves : e = .brk ∨ e = .cont) (h : check scope cells pc e = .ok out) :
    (pc = true → scope.result.allSecret = true) ∧ out = .at pc (.leaf false) pc :=
  checkMode_exit leaves (mode := none) h

public theorem checkLens_exit {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {e : Exp} {out : Out} (leaves : e = .brk ∨ e = .cont)
    (h : checkLens scope cells lens pc e = .ok out) :
    (pc = true → scope.result.allSecret = true) ∧ out = .at pc (.leaf false) pc :=
  checkMode_exit leaves (mode := some lens) h

public theorem checkArmsMode_cons {scope : Scope} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {e : Exp} {es : ExpList} {out : Out}
    (h : checkArmsMode scope cells mode pc (.cons e es) = .ok out) :
    ∃ o os,
      checkMode scope cells mode pc e = .ok o ∧
        checkArmsMode scope cells mode pc es = .ok os ∧
        out = ⟨o.tree.join os.tree, o.exit || os.exit⟩ := by
  cases mode <;> simp only [checkMode, checkArmsMode, checkArms, checkArmsLens] at h ⊢ <;>
    (obtain ⟨o, ho, h⟩ := bind_eq_ok h; obtain ⟨os, hos, h⟩ := bind_eq_ok h;
     exact ⟨o, os, ho, hos, (Except.ok.inj h).symm⟩)

public theorem checkArms_cons {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {es : ExpList}
    {out : Out} (h : checkArms scope cells pc (.cons e es) = .ok out) :
    ∃ o os,
      check scope cells pc e = .ok o ∧
        checkArms scope cells pc es = .ok os ∧
        out = ⟨o.tree.join os.tree, o.exit || os.exit⟩ :=
  checkArmsMode_cons (mode := none) h

public theorem checkArmsLens_cons {scope : Scope} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {e : Exp} {es : ExpList} {out : Out}
    (h : checkArmsLens scope cells lens pc (.cons e es) = .ok out) :
    ∃ o os,
      checkLens scope cells lens pc e = .ok o ∧
        checkArmsLens scope cells lens pc es = .ok os ∧
        out = ⟨o.tree.join os.tree, o.exit || os.exit⟩ :=
  checkArmsMode_cons (mode := some lens) h

/-! ## Labels the check gives -/

/-- What the check gives any term it accepts: a value label at least the program counter, and an
early exit under a secret program counter only when the result is secret. This is a `Prop`. -/
public structure Bounded (scope : Scope) (pc : Bool) (out : Out) : Prop where
  /-- the value is secret under a secret program counter -/
  value : pc = true → out.tree.allSecret = true
  /-- an early exit under a secret program counter needs a secret result -/
  exit : out.exit = true → scope.result.allSecret = true
  /-- a term that may leave early under a secret program counter has a secret value -/
  exitValue : out.exit = true → out.tree.allSecret = true

public theorem Bounded.at {scope : Scope} {pc : Bool} {tree : LabelTree} {exit : Bool}
    (ok : exit = true → scope.result.allSecret = true) :
    Bounded scope pc (.at pc tree exit) :=
  ⟨fun e => LabelTree.allSecret_raise tree (by simp [e]), ok,
   fun e => LabelTree.allSecret_raise tree (by simp [Out.at] at e; simp [e])⟩

/-- Two early exits joined need a secret result when each does. -/
private theorem exit_or {a b result : Bool} (ha : a = true → result = true)
    (hb : b = true → result = true) : (a || b) = true → result = true := by cases a <;> simp_all

mutual
public theorem checkMode_bounded (scope : Scope) :
    ∀ (e : Exp) (cells : List Cell) (mode : Option (List Bool)) (pc : Bool) (out : Out),
      checkMode scope cells mode pc e = .ok out → Bounded scope pc out
  | .borrow .., _, mode, _, _, h | .borrow2 .., _, mode, _, _, h | .slice .., _, mode, _, _, h => by
    cases mode <;> simp only [checkMode, check, checkLens] at h <;> cases h
  | .atom _, _, mode, _, _, h | .bin .., _, mode, _, _, h | .checked .., _, mode, _, _, h |
    .un .., _, mode, _, _, h | .read _, _, mode, _, _, h | .len _, _, mode, _, _, h |
    .mk .., _, mode, _, _, h | .ctor .., _, mode, _, _, h => by
    cases mode <;> simp only [checkMode, check, checkLens] at h <;>
      (repeat obtain ⟨_, -, h⟩ := bind_eq_ok h) <;> cases h <;> exact Bounded.at nofun
  | .call .., _, _, _, _, h => by
    obtain ⟨_, -, rfl⟩ := checkMode_call h; exact Bounded.at nofun
  | .letIn _ _ body, _, _, _, _, h => by
    rcases checkMode_letIn h with ⟨_, -, -, hb⟩ | ⟨-, _, _, _, hb, -, ho, rfl⟩
    · exact checkMode_bounded scope body _ _ _ _ hb
    · exact
        Bounded.at
          (exit_or (checkMode_bounded scope _ _ _ _ _ hb).exit
            (checkMode_bounded scope body _ _ _ _ ho).exit)
  | .assign _ rhs, _, _, _, _, h => by
    obtain ⟨_, -, hr, -, -, rfl⟩ := checkMode_assign h
    exact Bounded.at (checkMode_bounded scope rhs _ _ _ _ hr).exit
  | .seq first second, _, _, _, _, h => by
    obtain ⟨_, _, ha, hb, rfl⟩ := checkMode_seq h
    exact
      Bounded.at
        (exit_or (checkMode_bounded scope first _ _ _ _ ha).exit
          (checkMode_bounded scope second _ _ _ _ hb).exit)
  | .ite _ t f, _, _, _, _, h => by
    obtain ⟨_, _, _, -, ht, hf, rfl⟩ := checkMode_ite h
    exact
      Bounded.at
        (exit_or (checkMode_bounded scope t _ _ _ _ ht).exit
          (checkMode_bounded scope f _ _ _ _ hf).exit)
  | .matchEnum _ arms, _, _, _, _, h => by
    obtain ⟨_, _, -, ho, rfl⟩ := checkMode_matchEnum h
    exact Bounded.at (checkArmsMode_bounded scope arms _ _ _ _ ho).exit
  | .switch _ _ arms dflt, _, _, _, _, h => by
    obtain ⟨_, _, _, -, ha, hd, rfl⟩ := checkMode_switch h
    exact
      Bounded.at
        (exit_or (checkArmsMode_bounded scope arms _ _ _ _ ha).exit
          (checkMode_bounded scope dflt _ _ _ _ hd).exit)
  | .loop _ _ _ _ body, _, _, _, _, h => by
    obtain ⟨_, _, _, -, -, ho, ⟨rfl, -⟩ | ⟨-, _, ho', rfl⟩⟩ := checkMode_loop h
    · exact Bounded.at (checkMode_bounded scope body _ _ _ _ ho).exit
    · exact Bounded.at (checkMode_bounded scope body _ _ _ _ ho').exit
  | .brk, _, _, _, _, h | .cont, _, _, _, _, h => by
    obtain ⟨ok, rfl⟩ := checkMode_exit (by simp) h; exact Bounded.at ok
  | .ret _, _, _, _, _, h => by
    obtain ⟨la, -, ok, rfl⟩ := checkMode_ret h
    exact Bounded.at fun e => LabelTree.allSecret_of_le (LabelTree.allSecret_raise la e) ok

private theorem checkArmsMode_bounded (scope : Scope) :
    ∀ (arms : ExpList) (cells : List Cell) (mode : Option (List Bool)) (pc : Bool) (out : Out),
      checkArmsMode scope cells mode pc arms = .ok out → Bounded scope pc out
  | .nil, _, mode, _, _, h => by
    cases mode <;> simp only [checkArmsMode, checkArms, checkArmsLens] at h <;> cases h <;>
      exact Bounded.at nofun
  | .cons e es, _, _, _, _, h => by
    obtain ⟨o, os, ho, hos, rfl⟩ := checkArmsMode_cons h
    have one := checkMode_bounded scope e _ _ _ _ ho
    have rest := checkArmsMode_bounded scope es _ _ _ _ hos
    exact
      ⟨fun e => LabelTree.allSecret_join_left (one.value e), exit_or one.exit rest.exit,
        fun e => by
          simp only [Bool.or_eq_true] at e ⊢
          rcases e with h1 | h2
          · exact LabelTree.allSecret_join_left (one.exitValue h1)
          · exact LabelTree.allSecret_join_right (rest.exitValue h2)⟩
end

public theorem check_bounded (scope : Scope) (e : Exp) (cells : List Cell) (pc : Bool)
    (out : Out) (h : check scope cells pc e = .ok out) : Bounded scope pc out :=
  checkMode_bounded scope e cells none pc out h

public theorem checkLens_bounded (scope : Scope) (e : Exp) (cells : List Cell) (lens : List Bool)
    (pc : Bool) (out : Out) (h : checkLens scope cells lens pc e = .ok out) : Bounded scope pc out :=
  checkMode_bounded scope e cells (some lens) pc out h

/-- **An early exit needs a secret result**: a term the check accepts leaves early under a secret
program counter only when the function's result is secret. -/
public theorem exit_result {scope : Scope} {cells : List Cell} {pc : Bool} {e : Exp} {out : Out}
    (h : check scope cells pc e = .ok out) (exit : out.exit = true) :
    scope.result.allSecret = true :=
  (check_bounded scope e cells pc out h).exit exit

public theorem exit_result_lens {scope : Scope} {cells : List Cell} {lens : List Bool}
    {pc : Bool} {e : Exp} {out : Out} (h : checkLens scope cells lens pc e = .ok out)
    (exit : out.exit = true) : scope.result.allSecret = true :=
  (checkLens_bounded scope e cells lens pc out h).exit exit

/-! ## What a run keeps -/

/-- Whether the value a signal carries, when it carries one, holds no reference. -/
@[expose] public def _root_.Millipede.Core.Signal.free : Signal → Bool
  | .normal v | .ret v => refFree v
  | .brk | .cont => true

/-- Whether a signal leaves its block early, by `break`, `continue` or `return`. -/
@[expose] public def _root_.Millipede.Core.Signal.early : Signal → Bool
  | .normal _ => false
  | .brk | .cont | .ret _ => true

/-- What a run from `st` to the outcome `r` of a term the check accepts under the program counter
`pc`, with outcome `out`, keeps: the store still holds what the labels `cells` say, the value the
term finishes or returns with holds no reference, and under a secret program counter the run
changes no public cell and no event and leaves early only where `out` says it may. This is a
`Prop`. -/
public structure Ran (cells : List Cell) (pc : Bool) (out : Out) (st : State) (r : Outcome) : Prop where
  /-- the store after the run holds what the labels say -/
  holds : Holds cells r.state
  /-- the value the run finishes or returns with holds no reference -/
  free : r.signal.free = true
  /-- under a secret program counter, no public cell and no event changed -/
  keeps : pc = true → Keeps cells st r.state
  /-- under a secret program counter, an early exit is one the check allowed -/
  exit : pc = true → r.signal.early = true → out.exit = true

public theorem Keeps.tick (cells : List Cell) (st : State) : Keeps cells st st.tick :=
  ⟨rfl, fun _ c _ => ⟨fun _ => rfl, fun _ _ _ h₁ h₂ => by
    dsimp [State.tick] at h₂; rw [h₁] at h₂; cases h₂; exact ValAgree.refl c.label _⟩, rfl⟩

/-- A run that finishes at once with a value without references keeps the store. -/
public theorem Ran.value {cells : List Cell} {pc : Bool} {out : Out} {st : State} {v : Val}
    (h : Holds cells st) (free : refFree v = true) : Ran cells pc out st (.value v st.tick) :=
  ⟨h.tick, free, fun _ => Keeps.tick cells st, nofun⟩

/-- A run of a part of a term, from a state the run of the whole reached under a program counter
at most the part's, is a run of the whole when the part's early exits are the whole's. -/
public theorem Ran.sub {cells : List Cell} {pc pc' : Bool} {out out' : Out} {st st' : State} {r : Outcome}
    (ran : Ran cells pc' out' st' r) (keeps : pc = true → Keeps cells st st')
    (raised : pc = true → pc' = true) (exit : pc = true → out'.exit = true → out.exit = true) :
    Ran cells pc out st r :=
  ⟨ran.holds, ran.free, fun e => (keeps e).trans (ran.keeps (raised e)), fun e early =>
    exit e (ran.exit (raised e) early)⟩

private theorem Ran.subTick {cells : List Cell} {pc pc' : Bool} {out out' : Out} {st : State}
    {r : Outcome} (ran : Ran cells pc' out' st.tick r) (raised : pc = true → pc' = true)
    (exit : pc = true → out'.exit = true → out.exit = true) : Ran cells pc out st r :=
  ran.sub (fun _ => Keeps.tick cells st) raised exit

/-- A run in the scope of one more cell is a run outside it once the cell is gone. -/
public theorem Ran.pop {cells : List Cell} {c : Cell} {pc : Bool} {out : Out} {st : State} {v : Val}
    {r : Outcome} (ran : Ran (c :: cells) pc out (st.push v) r) : Ran cells pc out st r.pop :=
  ⟨ran.holds.pop, ran.free, fun e => (ran.keeps e).push, ran.exit⟩

/-- Every run of a term the check accepts keeps what the store's labels say. This is a `Prop`. -/
private def RunOk (scope : Scope) (ctx : Ctx) (e : Exp) : Prop :=
  ∀ (cells : List Cell) (mode : Option (List Bool)) (pc : Bool) (out : Out) (st : State)
    (r : Outcome),
    checkMode scope cells mode pc e = .ok out →
      Holds cells st → e.eval ctx st = some r → Ran cells pc out st r

/-- Every run of an arm of a list the check accepts keeps what the store's labels say. This is a
`Prop`. -/
private def ArmsRunOk (scope : Scope) (ctx : Ctx) (arms : ExpList) : Prop :=
  ∀ (cells : List Cell) (mode : Option (List Bool)) (pc : Bool) (out : Out) (k : Nat) (st : State)
    (r : Outcome),
    checkArmsMode scope cells mode pc arms = .ok out →
      Holds cells st → arms.evalArm ctx k st = some r → Ran cells pc out st r

/-! ## Terms that only compute a value -/

private theorem atom_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.atom a) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨_, hl, -⟩ :=
    bind_eq_ok
      (by
        cases mode <;> simp only [checkMode, check, checkLens] at h <;> exact h)
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.atom_free hl hv)

/-- An operation on scalars gives a scalar or a `Result` of one, which holds no reference. -/
private theorem arith_run (scope : Scope) (ctx : Ctx) (e : Exp)
    (arith :
      (∃ op ty a b, e = .bin op ty a b) ∨
        (∃ op ty a b, e = .checked op ty a b) ∨ ∃ op ty a, e = .un op ty a) :
    RunOk scope ctx e := by
  intro cells _ pc out st r _ holds ev
  rcases arith with ⟨op, _, _, _, rfl⟩ | ⟨op, _, _, _, rfl⟩ | ⟨op, _, _, rfl⟩ <;>
    simp only [Exp.eval] at ev <;>
    split at ev <;>
    (try cases ev) <;>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev <;>
    refine Ran.value holds ?_
  · cases op <;> simp only [BinOp.apply, BinOp.applyNat, BinOp.applySigned, Scalar.result] at hv <;>
      (repeat' split at hv) <;>
      cases hv <;>
      rfl
  · simp only [CheckedOp.apply] at hv
    split at hv <;> cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
      split <;>
      rfl
  · cases op <;> simp only [UnOp.apply] at hv <;> (try split at hv) <;> cases hv <;> rfl

private theorem read_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.read p) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨_, hl, -⟩ :=
    bind_eq_ok
      (by
        cases mode <;> simp only [checkMode, check, checkLens] at h <;> exact h)
  dsimp only [Exp.eval] at ev; split at ev <;> try cases ev
  rename_i _ hpath; obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (holds.get_free (holds.resolve hl hpath) hv)

private theorem len_run (scope : Scope) (ctx : Ctx) (p : Place) : RunOk scope ctx (.len p) := by
  intro cells _ pc out st r _ holds ev
  dsimp only [Exp.eval] at ev; repeat' split at ev
  all_goals
    first
    | cases ev; done
    | (cases ev; exact Ran.value holds rfl)

private theorem mapM_ok {α β ε : Type} {f : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ∀ x ∈ xs, ∃ y, f x = .ok y
  | [], _, _, _, hx => by simp at hx
  | _ :: xs, _, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h; obtain ⟨_, hbs, -⟩ := bind_eq_ok h
    exact (List.mem_cons.mp hy).elim (· ▸ ⟨b, hb⟩) (mapM_ok hbs y)

private theorem mk_run (scope : Scope) (ctx : Ctx) (ty : Ty) (args : List Atom) :
    RunOk scope ctx (.mk ty args) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨_, hls, -⟩ :=
    bind_eq_ok
      (by
        cases mode <;> simp only [checkMode, check, checkLens] at h <;> exact h)
  obtain ⟨_, hvs, rfl⟩ := Option.map_eq_some_iff.mp ev
  refine Ran.value holds (allPointBelow_iff.mpr fun v hv => ?_)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvs i v hi
  obtain ⟨l, hl⟩ := mapM_ok hls a (List.mem_of_getElem? ha)
  exact holds.atom_free hl hav

private theorem ctor_run (scope : Scope) (ctx : Ctx) (ty : Ty) (tag : Nat) (a : Atom) :
    RunOk scope ctx (.ctor ty tag a) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨_, hl, -⟩ :=
    bind_eq_ok
      (by
        cases mode <;> simp only [checkMode, check, checkLens] at h <;> exact h)
  obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact Ran.value holds (by simpa [pointsBelow] using holds.atom_free hl hv)

/-- A reference made outside a `let` is refused. -/
private theorem ref_run (scope : Scope) (ctx : Ctx) (e : Exp)
    (ref :
      (∃ x p, e = .borrow x p) ∨ (∃ p q, e = .borrow2 p q) ∨ ∃ x p lo hi, e = .slice x p lo hi) :
    RunOk scope ctx e := by
  intro _ mode _ _ _ _ h
  rcases ref with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
    (cases mode <;> simp only [checkMode, check, checkLens] at h <;> cases h)

private theorem exit_run (scope : Scope) (ctx : Ctx) (e : Exp) (leaves : e = .brk ∨ e = .cont) :
    RunOk scope ctx e := by
  intro cells _ pc out st r h holds ev
  obtain ⟨-, rfl⟩ := checkMode_exit leaves h
  rcases leaves with rfl | rfl <;> cases ev <;>
    exact ⟨holds.tick, rfl, fun _ => Keeps.tick cells st, fun e _ => e⟩

private theorem ret_run (scope : Scope) (ctx : Ctx) (a : Atom) : RunOk scope ctx (.ret a) := by
  intro cells _ pc out st r h holds ev
  obtain ⟨_, hl, -, rfl⟩ := checkMode_ret h; obtain ⟨_, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
  exact ⟨holds.tick, holds.atom_free hl hv, fun _ => Keeps.tick cells st, fun e _ => e⟩

/-! ## Terms that run others -/

private theorem seq_run {scope : Scope} {ctx : Ctx} {first second : Exp} (okFirst : RunOk scope ctx first)
    (okSecond : RunOk scope ctx second) : RunOk scope ctx (.seq first second) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨a, b, ha, hb, rfl⟩ := checkMode_seq h
  simp only [Exp.eval] at ev; split at ev
  · rename_i hf; have one := okFirst _ mode _ _ _ _ ha holds.tick hf
    exact
      (okSecond _ mode _ _ _ _ hb one.holds ev).sub
        (fun e => (Keeps.tick cells st).trans (one.keeps e))
        (by simp_all) (by simp_all [Out.at])
  · rename_i hf; cases ev
    exact (okFirst _ mode _ _ _ _ ha holds.tick hf).subTick id (by simp_all [Out.at])
  · cases ev

private theorem ite_run {scope : Scope} {ctx : Ctx} {c : Atom} {t f : Exp} (okThen : RunOk scope ctx t)
    (okElse : RunOk scope ctx f) : RunOk scope ctx (.ite c t f) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨lc, ot, of, -, ht, hf, rfl⟩ := checkMode_ite h
  simp only [Exp.eval] at ev; split at ev
  · exact (okThen _ mode _ _ _ _ ht holds.tick ev).subTick (by simp_all) (by simp_all [Out.at])
  · exact (okElse _ mode _ _ _ _ hf holds.tick ev).subTick (by simp_all) (by simp_all [Out.at])
  · cases ev

private theorem switch_run {scope : Scope} {ctx : Ctx} {a : Atom} {cases : List Nat} {arms : ExpList}
    {dflt : Exp} (okArms : ArmsRunOk scope ctx arms) (okDflt : RunOk scope ctx dflt) :
    RunOk scope ctx (.switch a cases arms dflt) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨la, oa, od, -, ha, hd, rfl⟩ := checkMode_switch h
  simp only [Exp.eval] at ev; split at ev <;> try cases ev
  split at ev
  · exact (okArms _ mode _ _ _ _ _ ha holds.tick ev).subTick (by simp_all) (by simp_all [Out.at])
  · exact (okDflt _ mode _ _ _ _ hd holds.tick ev).subTick (by simp_all) (by simp_all [Out.at])

private theorem cons_run {scope : Scope} {ctx : Ctx} {e : Exp} {es : ExpList} (okArm : RunOk scope ctx e)
    (okRest : ArmsRunOk scope ctx es) : ArmsRunOk scope ctx (.cons e es) := by
  intro cells mode pc out k st r h holds ev
  obtain ⟨o, os, ho, hos, rfl⟩ := checkArmsMode_cons h
  cases k with
  | zero =>
    exact (okArm _ mode _ _ _ _ ho holds ev).sub (fun _ => Keeps.refl cells st) id (by simp_all)
  | succ k =>
    exact (okRest _ mode _ _ _ _ _ hos holds ev).sub (fun _ => Keeps.refl cells st) id (by simp_all)

/-! ## Writes -/

/-- **A write keeps the store**: writing a value without references into a cell that holds no
reference keeps what the store holds, and changes only that cell, so a write into a secret cell
keeps the public cells, the reference cells, and the world. The written cell held no reference, and
a part of it replaced by a value without one leaves it without one. -/
public theorem Holds.set {cells : List Cell} {st st' : State} {path : Path} {tree : LabelTree}
    {v : Val} (h : Holds cells st) (lies : LiesIn cells path tree) (free : refFree v = true)
    (set : st.set path v = some st') :
    Holds cells st' ∧ (tree.allSecret = true → Keeps cells st st') := by
  unfold State.set at set
  split at set <;> try cases set
  rename_i cell hcell
  split at set <;> cases set
  rename_i cell' hset
  obtain ⟨targetCell, rootLt, label, tref, rfl⟩ := lies
  have lt : path.root < st.cells.length := h.length ▸ rootLt
  have label' : cells[st.cells.length - 1 - path.root]? = some targetCell := h.length ▸ label
  rw [cellAt_eq lt] at hcell
  have new : refFree cell' = true :=
    pointsBelow_of_held fun x hx => by
      simpa [held_of_refFree _ ((h.cell _ _ _ label' hcell).1 tref)] using
        (held_set_sublist free hset).subset hx
  refine
      ⟨⟨by simp [h.length], fun idx c w hc hw => ?_⟩, fun s =>
        ⟨by simp [h.length], fun idx c hc => ⟨fun _ => ?_, fun nr v₁ v₂ h₁ h₂ => ?_⟩, rfl⟩⟩
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same; rw [label'] at hc; cases hc
      simp only [List.getElem?_set_self
            (show st.cells.length - 1 - path.root < st.cells.length by omega),
        Option.some.injEq] at hw
      subst hw; exact ⟨fun _ => new, fun r => absurd tref (by simp [r])⟩
    · exact h.cell idx c w hc (by simpa [List.getElem?_set_ne same] using hw)
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same; rw [label'] at hc; cases hc; exact absurd tref (by simp [‹_›])
    · exact List.getElem?_set_ne same
  · by_cases same : st.cells.length - 1 - path.root = idx
    · subst same; rw [label'] at hc; cases hc
      simp only [List.getElem?_set_self
            (show st.cells.length - 1 - path.root < st.cells.length by omega),
        Option.some.injEq] at h₂
      rw [hcell] at h₁; cases h₁; subst h₂
      exact ValAgree.set_secret s hset
    · rw [List.getElem?_set_ne same] at h₂; rw [h₁] at h₂; cases h₂; exact ValAgree.refl c.label _

/-! ## References bound by `let` -/

/-- A cell bound to a reference or slice into an older cell that holds no reference and has the
new cell's label holds what its label says. -/
public theorem CellOk.top {cells : List Cell} {cell : Cell} {v : Val} (ref : cell.ref = true)
    (ok :
      ∃ path,
        v.target = some path ∧ LiesIn cells path cell.label) :
    CellOk (cell :: cells) 0 cell v := by
  obtain ⟨path, points, targetCell, lt, label, tref, tlab⟩ := ok
  exact
    ⟨fun e => by simp_all, fun _ =>
      ⟨path, targetCell, points, by
        simp; omega, by
        rw [level_push lt]; exact label, tref, tlab⟩⟩

/-- A cell that holds a reference or slice points into an older cell of its label. -/
private theorem Holds.copy {cells : List Cell} {st : State} {idx : Nat} {c : Cell} {v : Val}
    (h : Holds cells st) (hc : cells[idx]? = some c) (ref : c.ref = true)
    (got : st.cells[idx]? = some v) :
    ∃ path targetCell,
      v.target = some path ∧
        path.root < cells.length ∧
        cells[cells.length - 1 - path.root]? = some targetCell ∧
        targetCell.ref = false ∧
        targetCell.label.atPath path.sel = c.label := by
  obtain ⟨path, targetCell, points, lt, label, tref, tlab⟩ := (h.cell idx c v hc got).2 ref
  exact ⟨path, targetCell, points, by omega, label, tref, tlab⟩

/-- A place the check accepts as an array or slice resolves into a cell of the label it gives,
or holds a slice into one. -/
public theorem Holds.view {cells : List Cell} {st : State} {width : Width} {p : Place} {l : PlaceLabel}
    {path : Path} {v : Val} (h : Holds cells st) (hl : viewPlace cells p = .ok l)
    (hr : p.resolve width st = some path) (got : st.get path = some v) :
    (∀ elems, v = .agg elems → LiesIn cells path l.tree) ∧
      (∀ array start len, v = .slice array start len → LiesIn cells array l.tree) := by
  cases p with
  | var _ =>
    simp only [Place.resolve] at hr; split at hr <;> cases hr; exact h.resolve_view hl ‹_› got
  | _ =>
    have lies := h.resolve hl hr
    exact
      ⟨fun _ _ => lies, fun _ _ _ hv => absurd (hv ▸ h.get_free lies got) (by simp [pointsBelow])⟩

private theorem refBound_var {cells : List Cell} {st : State} {cell : Cell}
    {direct : Option (Nat × List Nat)} {idx : Nat} {v : Val}
    (h : refBound cells (.atom (.var idx)) = some (.ok (cell, direct)))
    (holds : Holds cells st) (hv : st.cells[idx]? = some v) : CellOk (cell :: cells) 0 cell v := by
  dsimp only [refBound] at h; split at h <;> try cases h
  rename_i c hc; split at h <;> cases h
  obtain ⟨path, targetCell, points, lt, label, tref, tlab⟩ := holds.copy hc ‹_› hv
  exact
    ⟨fun e => by simp_all, fun _ =>
      ⟨path, targetCell, points, by simp; omega,
        by rw [level_push lt]; exact label, tref, tlab⟩⟩

/-- **A bound reference points where its label says**: a term that `refBound` recognises gives,
without changing the store, a reference or slice into a cell that holds no reference and has the
label `refBound` gives. A borrow resolves its place into such a cell, a slice views one, and a
copy of a reference variable points where the variable's own cell does. -/
public theorem refBound_run {cells : List Cell} {bound : Exp} {cell : Cell}
    {direct : Option (Nat × List Nat)} {ctx : Ctx} {st : State} {r : Outcome}
    (h : refBound cells bound = some (.ok (cell, direct)))
    (holds : Holds cells st) (ev : bound.eval ctx st = some r) :
    ∃ v, r = .value v st.tick ∧ CellOk (cell :: cells) 0 cell v := by
  match bound with
  | .borrow x p =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h); split at h <;> cases h
    obtain ⟨path, hpath, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨_, rfl, CellOk.top rfl ⟨path, rfl, holds.resolve hl hpath⟩⟩
  | .slice x p lo hi =>
    obtain ⟨l, hl, h⟩ := bind_eq_ok (Option.some.inj h)
    obtain ⟨_, -, h⟩ := bind_eq_ok h; obtain ⟨_, -, h⟩ := bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    cases ht : l.tree with
    | node _ _ => simp [ht, refuse] at h
    | leaf _ =>
      simp only [ht] at h
      split at h <;> cases h
      simp only [Exp.eval] at ev; split at ev <;> try cases ev
      rename_i path _ _ hpath _ _
      split at ev <;> try cases ev
      · rename_i elems got; split at ev <;> cases ev
        exact ⟨_, rfl, CellOk.top rfl ⟨path, rfl, ht ▸ (holds.view hl hpath got).1 elems rfl⟩⟩
      · rename_i array start len got; split at ev <;> cases ev
        exact ⟨_, rfl, CellOk.top rfl ⟨array, rfl, ht ▸ (holds.view hl hpath got).2 array start len rfl⟩⟩
  | .atom (.var idx) =>
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev
    exact ⟨v, rfl, refBound_var h holds hv⟩
  | .read (.var idx) =>
    dsimp only [Exp.eval] at ev; split at ev <;> try cases ev
    rename_i _ hpath; simp only [Place.resolve] at hpath; split at hpath <;> cases hpath
    rename_i lt; obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp ev; rw [get_var lt] at hv
    exact ⟨v, rfl, refBound_var h holds hv⟩
  -- every other term binds no reference; listing them spares the match a search for them
  | .atom (.lit ..) | .atom .unit | .bin .. | .checked .. | .un .. | .read (.field ..) |
    .read (.index ..) | .read (.deref ..) | .borrow2 .. | .len .. | .mk .. | .ctor .. | .call .. |
    .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. | .loop .. | .brk |
    .cont | .ret .. => cases h

/-! ## Terms that bind or write -/

private theorem letIn_run {scope : Scope} {ctx : Ctx} {ty : Ty} {bound body : Exp}
    (okBound : RunOk scope ctx bound) (okBody : RunOk scope ctx body) :
    RunOk scope ctx (.letIn ty bound body) := by
  intro cells mode pc out st r h holds ev
  simp only [Exp.eval] at ev
  rcases checkMode_letIn h with ⟨cell, direct, hl, hb⟩ | ⟨-, b, secret, o, hb, -, ho, rfl⟩
  · -- a reference or slice, which points into a cell of the label `cell` gives
    split at ev
    · rename_i v st' hv; obtain ⟨_, hw, top⟩ := refBound_run hl holds.tick hv; cases hw
      obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      exact
        (okBody _ _ _ _ _ _ hb (holds.tick.tick.push top) ran).pop.sub
          (fun _ => (Keeps.tick cells st).trans (Keeps.tick cells _)) id (fun _ e => e)
    · rename_i hne hv; obtain ⟨_, hw, -⟩ := refBound_run hl holds.tick hv
      cases hw; exact (hne _ rfl).elim
    · cases ev
  · -- any other value, which holds no reference
    split at ev
    · rename_i v st' hv; have one := okBound _ mode _ _ _ _ hb holds.tick hv
      obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp ev
      exact
        (okBody _ _ _ _ _ _ ho (one.holds.push ⟨fun _ => one.free, nofun⟩) ran).pop.sub
          (fun e => (Keeps.tick cells st).trans (one.keeps e)) (by simp_all) (by simp_all [Out.at])
    · rename_i hv; cases ev
      exact (okBound _ mode _ _ _ _ hb holds.tick hv).subTick id (by simp_all [Out.at])
    · cases ev

private theorem assign_run {scope : Scope} {ctx : Ctx} {p : Place} {rhs : Exp}
    (okRhs : RunOk scope ctx rhs) : RunOk scope ctx (.assign p rhs) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨o, l, ho, hl, fits, rfl⟩ := checkMode_assign h
  simp only [Exp.eval] at ev; split at ev
  · -- the place lies in a cell that holds no reference, secret under a secret program counter
    rename_i v st' hv; have one := okRhs _ mode _ _ _ _ ho holds.tick hv
    split at ev <;> try cases ev
    rename_i path hpath; obtain ⟨st'', hset, rfl⟩ := Option.map_eq_some_iff.mp ev
    have written := one.holds.set (one.holds.resolve hl hpath) one.free hset
    exact
      ⟨written.1, rfl, fun e =>
        (Keeps.tick cells st).trans
          ((one.keeps e).trans
            (written.2 (LabelTree.allSecret_of_le
              (LabelTree.allSecret_raise_tree _ _ ((checkMode_bounded scope rhs _ mode _ _ ho).value e))
              fits))),
        nofun⟩
  · rename_i hv; cases ev
    exact (okRhs _ mode _ _ _ _ ho holds.tick hv).subTick id (by simp_all [Out.at])
  · cases ev

private theorem matchEnum_run {scope : Scope} {ctx : Ctx} {p : Place} {arms : ExpList}
    (okArms : ArmsRunOk scope ctx arms) : RunOk scope ctx (.matchEnum p arms) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨l, o, hl, ho, rfl⟩ := checkMode_matchEnum h
  simp only [Exp.eval] at ev; split at ev <;> try cases ev
  rename_i path hpath; split at ev <;> try cases ev
  rename_i tag payload got; obtain ⟨r', ran, rfl⟩ := Option.map_eq_some_iff.mp ev
  have free : refFree payload = true := by
    simpa [pointsBelow] using holds.get_free (holds.resolve hl hpath) got
  exact
    (okArms _ _ _ _ _ _ _ ho (holds.tick.push ⟨fun _ => free, nofun⟩) ran).pop.subTick (by simp_all)
      (by simp_all [Out.at])

/-- Iterations of a loop body that each keep the store keep it. -/
public theorem iterate_ran {cells : List Cell} {pc : Bool} {out : Out}
    {body : Nat → State → Option Outcome}
    (step : ∀ i st r, Holds cells st → body i st = some r → Ran cells pc out st r) :
    ∀ (count counter : Nat) (st : State) (r : Outcome),
      Holds cells st → Exp.iterate body count counter st = some r → Ran cells pc out st r
  | 0, _, st, r, holds, ev => by
    cases ev; exact ⟨holds, rfl, fun _ => Keeps.refl cells st, nofun⟩
  | count + 1, counter, st, r, holds, ev => by
    simp only [Exp.iterate] at ev; split at ev
    case' h_1 | h_2 =>
      rename_i hb; have one := step _ _ _ holds hb
      exact (iterate_ran step count (counter + 1) _ r one.holds ev).sub one.keeps id (fun _ e => e)
    · rename_i hb; cases ev; have one := step _ _ _ holds hb;
      exact ⟨one.holds, rfl, one.keeps, nofun⟩
    · rename_i hb; cases ev; exact step _ _ _ holds hb
    · cases ev

private theorem loop_run {scope : Scope} {ctx : Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : RunOk scope ctx body) : RunOk scope ctx (.loop ty lo hi limit body) := by
  intro cells mode pc out st r h holds ev
  obtain ⟨llo, lhi, o, -, -, ho, alt⟩ := checkMode_loop h
  simp only [Exp.eval] at ev
  split at ev <;> try cases ev
  split at ev <;> try cases ev
  have ran :=
    iterate_ran (cells := cells) (pc := pc || llo.isSecret || lhi.isSecret) (out := o)
      (fun i s r' held step => by
        obtain ⟨r'', ran, rfl⟩ := Option.map_eq_some_iff.mp step
        exact (okBody _ _ _ _ _ _ ho (held.push ⟨fun _ => rfl, nofun⟩) ran).pop)
      _ _ _ _ holds.tick ev
  refine ran.subTick (fun e => by simp [e]) fun e x => ?_
  rcases alt with ⟨rfl, -⟩ | ⟨off, -⟩ <;> simp_all [Out.at]

/-! ## Calls -/

/-- Labels that fit the parameters mark exactly the slices. -/
public theorem slicesFit_iff {slices : List Bool} {tys : List Ty} (h : slicesFit slices tys = true)
    (k : Nat) : slices[k]? = some true ↔ (tys.map Inline.isSlice)[k]? = some true := by
  simp only [slicesFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← h.2, List.getElem?_append]
  split
  · rfl
  · rename_i ge; simp only [List.getElem?_replicate]; constructor
    · intro e; rw [List.getElem?_eq_none (by omega)] at e; cases e
    · intro e; split at e <;> simp_all

/-- Two lists of values that agree in shape at the slices one list of marks gives agree at the
slices another gives, when both mark the same. -/
public theorem _root_.Millipede.Core.Noninterference.ShapeAgree.congr {a b : List Bool}
    {vs₁ vs₂ : List Val} (same : ∀ k : Nat, a[k]? = some true ↔ b[k]? = some true)
    (h : Noninterference.ShapeAgree a vs₁ vs₂) : Noninterference.ShapeAgree b vs₁ vs₂ :=
  fun k e₁ e₂ hk => h k e₁ e₂ ((same k).mpr hk)

public theorem callLabel_ok {labels : Callee → Option FnLabels} {cells : List Cell} {pc : Bool}
    {callee : Callee} {sig : Sig} {args : List Atom} {value : LabelTree}
    (h : callLabel labels cells pc callee sig args = .ok value) :
    ∃ own ls,
      labels callee = some own ∧
        argLabels cells sig.params args = .ok ls ∧
        ((∀ sym, callee = .fn sym → False) →
          (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
            (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
            (own.resTree == .leaf own.result)) = true) ∧
        slicesFit own.slices sig.params = true ∧
        flowsAll ls (own.paramTreesList.map (·.at (instOf own.paramTreesList ls))) = true ∧
        (pc = true → reachesWorld callee own = false) ∧
        writesOk pc sig.params args ls
            (finalLabels callee own sig.params (instOf own.paramTreesList ls)) =
          .ok () ∧
        value = own.resTree.at (instOf own.paramTreesList ls) := by
  simp only [callLabel] at h
  rcases hown : labels callee with _ | own <;> simp only [hown] at h
  · cases h
  obtain ⟨ls, hls, h⟩ := bind_eq_ok h
  repeat' split at h
  all_goals
    first
    | cases h; done
    | obtain ⟨_, hw, h⟩ := bind_eq_ok h
      exact
        ⟨own, ls, rfl, hls, fun ne => by
          first
          | exact (ne _ rfl).elim
          | (cases hfix : (own.paramTreesList.all (·.fixed) && own.resTree.fixed &&
              (own.paramTreesList == own.params.map SigLabelTree.leaf) &&
              (own.resTree == .leaf own.result)) <;> simp_all),
          by simp_all, by simp_all, fun _ => by simp_all, hw, (Except.ok.inj h).symm⟩

private theorem argLabels_getElem {cells : List Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls →
        ∀ (i : Nat) (ty : Ty) (a : Atom),
          tys[i]? = some ty → args[i]? = some a →
            ∃ l, ls[i]? = some l ∧ argLabel cells ty a = .ok l
  | [], [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, _ :: _, _, h, i, t, b, ht, hb => by
    simp only [argLabels] at h
    obtain ⟨l, hl, h⟩ := bind_eq_ok h; obtain ⟨_, hrest, h⟩ := bind_eq_ok h; cases h
    cases i with
    | zero =>
      simp at ht hb; subst ht hb; exact ⟨l, rfl, hl⟩
    | succ i => simpa using argLabels_getElem hrest i t b (by simpa using ht) (by simpa using hb)
  | [], _ :: _, _, h, _, _, _, _, _ | _ :: _, [], _, h, _, _, _, _, _ => by cases h

public theorem isByRef_of_isExclusive {ty : Ty} (h : ty.isExclusive = true) : ty.isByRef = true := by
  cases ty <;> simp_all [Ty.isExclusive, Ty.isByRef]

/-- Under a secret program counter, the check lets a call write back only into secret cells. -/
private theorem writesOk_secret :
    ∀ {tys : List Ty} {args : List Atom} {ls finals : List LabelTree},
      writesOk true tys args ls finals = .ok () →
        ∀ (i : Nat) (ty : Ty) (l : LabelTree),
          tys[i]? = some ty → ty.isExclusive = true → ls[i]? = some l → l.allSecret = true
  | [], _, _, _, _, _, _, _, ht, _, _ => by simp at ht
  | ty :: tys, a :: as, l :: ls, finals, h, i, t, l', ht, ex, hl => by
    dsimp only [writesOk] at h
    have later {finals} (h : writesOk true tys as ls finals = .ok ()) j (ht' : tys[j]? = some t)
      (hl' : ls[j]? = some l') := writesOk_secret h j t l' ht' ex hl'
    split at h
    · cases finals with
      | nil => cases h
      | cons f rest =>
        simp only at h
        split at h
        · split at h <;> cases h
        · cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ht hl
            subst ht hl
            exact LabelTree.allSecret_of_le (LabelTree.allSecret_raise f rfl) (by simp_all)
          | succ j => exact later h j ht hl
    · cases i <;>
        first
        | exact later h _ ht hl
        | simp_all
  | _ :: _, [], _, _, h, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _, _, _, _ => by cases h

/-- The label `argLabel` gives a reference or slice variable is its cell's. -/
public theorem argLabel_var {cells : List Cell} {ty : Ty} {idx : Nat} {l : LabelTree}
    (byRef : ty.isByRef = true) (hl : argLabel cells ty (.var idx) = .ok l) :
    ∃ c, cells[idx]? = some c ∧ c.ref = true ∧ c.label = l := by
  simp only [argLabel, byRef, ite_true, refLabel] at hl
  rcases hc : cells[idx]? with _ | c <;> rw [hc] at hl
  · cases hl
  cases hr : c.ref
  · simp only [hr, Bool.false_eq_true, ite_false] at hl
    obtain ⟨_, hl₀, _⟩ := bind_eq_ok hl; cases hl₀
  · simp only [hr, ite_true] at hl
    obtain ⟨l₀, hl₀, hl'⟩ := bind_eq_ok hl; cases hl₀
    split at hl' <;> cases hl'
    exact ⟨c, rfl, hr, rfl⟩

/-- An argument the check accepts for a parameter passed by reference holds a reference or slice
into a cell of the label it gives, and any other argument holds no reference. -/
private theorem Holds.arg {cells : List Cell} {st : State} {width : Width} {ty : Ty} {a : Atom}
    {l : LabelTree} {v : Val} (h : Holds cells st) (hl : argLabel cells ty a = .ok l)
    (hv : a.eval width st.cells = some v) :
    (ty.isByRef = true → ∃ path targetCell, v.target = some path ∧
      path.root < cells.length ∧ cells[cells.length - 1 - path.root]? = some targetCell ∧
      targetCell.ref = false ∧ targetCell.label.atPath path.sel = l) ∧
      (ty.isByRef = false → refFree v = true) := by
  by_cases byRef : ty.isByRef = true
  · refine ⟨fun _ => ?_, fun e => by simp_all⟩
    cases a with
    | var idx =>
      obtain ⟨c, hc, ref, rfl⟩ := argLabel_var byRef hl
      exact h.copy hc ref hv
    | _ => simp [argLabel, byRef, refuse] at hl
  · simp only [argLabel, byRef, Bool.false_eq_true, ite_false] at hl
    exact ⟨fun e => absurd e byRef, fun _ => h.atom_free hl hv⟩

/-- Each argument of a call the check accepts has a label, and points into a cell of that label
when its parameter is passed by reference, or holds no reference when it is not. -/
public theorem Holds.args {cells : List Cell} {st : State} {width : Width} {tys : List Ty}
    {args : List Atom} {vals : List Val} {ls : List LabelTree} (h : Holds cells st)
    (hvals : args.mapM (Atom.eval width st.cells) = some vals)
    (hls : argLabels cells tys args = .ok ls) (i : Nat) (ty : Ty) (v : Val)
    (hty : tys[i]? = some ty) (hv : vals[i]? = some v) :
    ∃ a l,
      args[i]? = some a ∧
        a.eval width st.cells = some v ∧
        ls[i]? = some l ∧
        argLabel cells ty a = .ok l ∧
        (ty.isByRef = true → ∃ path targetCell, v.target = some path ∧
          path.root < cells.length ∧ cells[cells.length - 1 - path.root]? = some targetCell ∧
          targetCell.ref = false ∧ targetCell.label.atPath path.sel = l) ∧
        (ty.isByRef = false → refFree v = true) := by
  obtain ⟨a, ha, hav⟩ := mapM_getElem? hvals i v hv
  obtain ⟨l, hl, hal⟩ := argLabels_getElem hls i ty a hty ha
  exact ⟨a, l, ha, hav, hl, hal, h.arg hal hav⟩

/-- The values a call passes hold no reference: a reference or slice argument points into a cell
that holds none, and any other argument holds none. -/
public theorem Holds.passArgs {cells : List Cell} {st : State} {tys : List Ty} {vals passed : List Val}
    (h : Holds cells st)
    (args :
      ∀ (i : Nat) (ty : Ty) (v : Val),
        tys[i]? = some ty →
          vals[i]? = some v →
          (ty.isByRef = true → ∃ path tree, v.target = some path ∧ LiesIn cells path tree) ∧
            (ty.isByRef = false → refFree v = true))
    (pass : st.passArgs tys vals = some passed) : ∀ w ∈ passed, refFree w = true := by
  intro w hw
  obtain ⟨i, ty, v, hty, hv, hpass⟩ := passArgs_getElem? pass w hw
  obtain ⟨byRef, byVal⟩ := args i ty v hty hv
  unfold State.passArg at hpass; split at hpass
  · obtain ⟨_, _, points, lies⟩ := byRef ‹_›; cases points; exact h.get_free lies hpass
  · obtain ⟨_, _, points, lies⟩ := byRef ‹_›; cases points; split at hpass <;> cases hpass
    have old := h.get_free lies ‹_›; simp only [pointsBelow, allPointBelow_iff] at old ⊢
    exact fun x hx => old x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · cases hpass
  · cases hpass; exact byVal ‹_›

/-- Writing back the final value of an exclusive argument that points into a cell that holds no
reference keeps the store, and keeps the public cells when the cell is secret. -/
public theorem Holds.writeArg {cells : List Cell} {st st' : State} {v final : Val} {path : Path}
    {tree : LabelTree} (h : Holds cells st) (points : v.target = some path)
    (lies : LiesIn cells path tree) (free : refFree final = true)
    (w : st.writeArg v final = some st') :
    Holds cells st' ∧ (tree.allSecret = true → Keeps cells st st') := by
  unfold State.writeArg at w; split at w
  · cases points; exact h.set lies free w
  · cases points; split at w <;> try cases w
    rename_i got; split at w <;> try cases w
    refine h.set lies ?_ w
    have old := h.get_free lies got
    simp only [pointsBelow, allPointBelow_iff, List.mem_append] at old free ⊢
    rintro x ((hx | hx) | hx)
    · exact old x (List.mem_of_mem_take hx)
    · exact free x hx
    · exact old x (List.mem_of_mem_drop hx)
  · cases w

/-- **A write-back keeps the store**: writing back final values without references through
exclusive arguments that point into cells that hold none keeps the store, and keeps the public
cells when, under a secret program counter, every such cell is secret. -/
public theorem Holds.writeBack {cells : List Cell} {pc : Bool} :
    ∀ {tys : List Ty} {vals finals : List Val} {st st' : State},
      Holds cells st →
        (∀ (i : Nat) (ty : Ty) (v : Val),
          tys[i]? = some ty →
            ty.isExclusive = true →
            vals[i]? = some v →
            ∃ path tree,
              v.target = some path ∧ LiesIn cells path tree ∧ (pc = true → tree.allSecret = true)) →
        (∀ f ∈ finals, refFree f = true) →
        st.writeBack tys vals finals = some st' → Holds cells st' ∧ (pc = true → Keeps cells st st')
  | [], [], [], st, _, h, _, _, w => by
    cases w; exact ⟨h, fun _ => Keeps.refl cells st⟩
  | ty :: tys, v :: vs, finals, st, st', h, args, free, w => by
    simp only [State.writeBack] at w
    have later := fun i t u (ht : tys[i]? = some t) => args (i + 1) t u (by simpa using ht)
    split at w
    · split at w <;> try cases w
      split at w <;> try cases w
      rename_i final _ _ _ hw
      obtain ⟨path, tree, points, lies, sec⟩ := args 0 ty v rfl ‹_› rfl
      have one := h.writeArg points lies (free final (List.mem_cons_self ..)) hw
      have two :=
        Holds.writeBack one.1 (fun i t u ht ex hu => later i t u ht ex (by simpa using hu))
          (fun f hf => free f (List.mem_cons_of_mem _ hf)) w
      exact ⟨two.1, fun e => (one.2 (sec e)).trans (two.2 e)⟩
    · exact Holds.writeBack h (fun i t u ht ex hu => later i t u ht ex (by simpa using hu)) free w
  | [], [], _ :: _, _, _, _, _, _, w | [], _ :: _, _, _, _, _, _, _, w | _ :: _, [], _, _, _, _, _,
    _, w => by cases w

/-- **A call keeps the store**: a call the check accepts passes values without references, gets
back values without references, and writes them only into cells that hold none. Under a secret
program counter the check lets it write back only into secret cells and refuses a callee that may
reach the world, so the callee is a function whose labels say that it keeps the world. -/
private theorem call_run {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) (callee : Callee) (sig : Sig) (args : List Atom) :
    RunOk scope ⟨width, env o, o⟩ (.call callee sig args) := by
  intro cells _ pc out st r h holds ev
  obtain ⟨value, hl, rfl⟩ := checkMode_call h
  obtain ⟨own, ls, hown, hls, -, -, -, reach, writes, -⟩ := callLabel_ok hl
  simp only [Exp.eval] at ev; split at ev <;> try cases ev
  rename_i _ hvals; split at ev <;> try cases ev
  rename_i _ hpassed; split at ev <;> try cases ev
  rename_i result hcall; obtain ⟨st', hw, rfl⟩ := Option.map_eq_some_iff.mp ev
  have each := holds.args hvals hls
  have passedFree :=
    holds.passArgs
      (fun i ty v hty hv => by
        obtain ⟨-, l, -, -, -, -, byRef, byVal⟩ := each i ty v hty hv
        exact
          ⟨fun e => by
            obtain ⟨path, tc, points, lt, label, tref, -⟩ := byRef e
            exact ⟨path, tc.label.atPath path.sel, points, tc, lt, label, tref, rfl⟩, byVal⟩)
      hpassed
  have back : refFree result.result = true ∧ ∀ f ∈ result.finals, refFree f = true := by
    cases callee with
    | fn sym => exact envOk.refFree sym o _ st.world result passedFree hcall
    | externC _
    | syscall _ => exact callExtern_refFree (by simpa only [Ctx.call] using hcall)
  have written :=
    holds.writeBack (pc := pc)
      (fun i ty v hty ex hv => by
        obtain ⟨-, l, -, -, hl, -, byRef, -⟩ := each i ty v hty hv
        obtain ⟨path, tc, points, lt, label, tref, tlab⟩ := byRef (isByRef_of_isExclusive ex)
        exact ⟨path, tc.label.atPath path.sel, points, ⟨tc, lt, label, tref, rfl⟩,
          fun e => tlab ▸ writesOk_secret (e ▸ writes) i ty l hty ex hl⟩)
      back.2 hw
  refine ⟨⟨written.1.length, written.1.cell⟩, back.1,
    fun e => ⟨(written.2 e).length, (written.2 e).same, ?_⟩, nofun⟩
  have quiet := reach e
  cases callee with
  | fn sym => exact envOk.keeps sym own o _ st.world result hown quiet hcall
  | externC _
  | syscall _ => cases quiet

/-! ## Every term -/

mutual
/-- Every run of a term the check accepts keeps the store's labels, by structural induction on the
term. -/
private theorem runs {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (e : Exp) → RunOk scope ⟨width, env o, o⟩ e
  | .atom a => atom_run _ _ a
  | .bin op ty a b => arith_run _ _ _ (.inl ⟨op, ty, a, b, rfl⟩)
  | .checked op ty a b => arith_run _ _ _ (.inr (.inl ⟨op, ty, a, b, rfl⟩))
  | .un op ty a => arith_run _ _ _ (.inr (.inr ⟨op, ty, a, rfl⟩))
  | .read p => read_run _ _ p
  | .borrow x p => ref_run _ _ _ (.inl ⟨x, p, rfl⟩)
  | .borrow2 p q => ref_run _ _ _ (.inr (.inl ⟨p, q, rfl⟩))
  | .slice x p lo hi => ref_run _ _ _ (.inr (.inr ⟨x, p, lo, hi, rfl⟩))
  | .len p => len_run _ _ p
  | .mk ty args => mk_run _ _ ty args
  | .ctor ty tag a => ctor_run _ _ ty tag a
  | .call callee sig args => call_run envOk width o callee sig args
  | .letIn _ bound body => letIn_run (runs envOk width o bound) (runs envOk width o body)
  | .assign _ rhs => assign_run (runs envOk width o rhs)
  | .seq first second => seq_run (runs envOk width o first) (runs envOk width o second)
  | .ite _ t f => ite_run (runs envOk width o t) (runs envOk width o f)
  | .matchEnum _ arms => matchEnum_run (armsRuns envOk width o arms)
  | .switch _ _ arms dflt => switch_run (armsRuns envOk width o arms) (runs envOk width o dflt)
  | .loop _ _ _ _ body => loop_run (runs envOk width o body)
  | .brk => exit_run _ _ _ (.inl rfl)
  | .cont => exit_run _ _ _ (.inr rfl)
  | .ret a => ret_run _ _ a
/-- Every run of an arm of a list the check accepts keeps the store's labels. -/
private theorem armsRuns {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    (width : Width) (o : Oracle) : (arms : ExpList) → ArmsRunOk scope ⟨width, env o, o⟩ arms
  | .nil => fun _ _ _ _ _ _ _ _ _ ev => by cases ev
  | .cons e es => cons_run (runs envOk width o e) (armsRuns envOk width o es)
end

/-- **A run of a checked term keeps the store's labels**: in an environment whose functions meet
`EnvLabelled`, a run of a term that Core's label check accepts, from a store that holds what the
labels `cells` say, ends in a store that holds what they say and with a value without references.
Under a secret program counter it changes no public cell and no event, and it leaves its block
early only when the check's outcome says that it may. -/
public theorem runMode {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    {width : Width} {o : Oracle} {e : Exp} {cells : List Cell} {mode : Option (List Bool)}
    {pc : Bool} {out : Out} {st : State} {r : Outcome}
    (h : checkMode scope cells mode pc e = .ok out) (holds : Holds cells st)
    (ev : e.eval ⟨width, env o, o⟩ st = some r) : Ran cells pc out st r :=
  runs envOk width o e cells mode pc out st r h holds ev

public theorem run {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    {width : Width} {o : Oracle} {e : Exp} {cells : List Cell} {pc : Bool} {out : Out} {st : State}
    {r : Outcome} (h : check scope cells pc e = .ok out) (holds : Holds cells st)
    (ev : e.eval ⟨width, env o, o⟩ st = some r) : Ran cells pc out st r :=
  runs envOk width o e cells none pc out st r h holds ev

public theorem runLens {scope : Scope} {env : Oracle → Env} (envOk : EnvLabelled scope.labels env)
    {width : Width} {o : Oracle} {e : Exp} {cells : List Cell} {lens : List Bool} {pc : Bool}
    {out : Out} {st : State} {r : Outcome} (h : checkLens scope cells lens pc e = .ok out)
    (holds : Holds cells st) (ev : e.eval ⟨width, env o, o⟩ st = some r) : Ran cells pc out st r :=
  runs envOk width o e cells (some lens) pc out st r h holds ev

end Millipede.LabelSound
