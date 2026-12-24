module

public import Millipede.Core.CostSizedProofs

/-!
# The sizes a function passes its callees

A caller pays for each call of a callee by the callee's declared cost, which holds of every call.
A callee that also declares a cost in the sizes of its arguments, `Decl.sizeCost`, costs less when
the caller passes small values, and the caller knows a static bound on some of what it passes: a
literal, or a variable whose fact in `Facts` is a constant, such as a slice of an array up to a
literal end.

`Exp.sites` lists the calls of a term, each with the static bound it knows of the size of each
value the call passes. A reference passes the value it names, of which nothing is known. The facts
are those of `Exp.sized`, read as `PassOk`, which also says that a known cell holds no reference,
because a slice parameter passed a reference would pass what it names.

`Env.restrict` narrows the meanings of some callees to calls whose passed values are within one
of a list of bounds. `Fn.meaning_restrict` proves that a function's meaning is the same in an
environment narrowed to the bounds of its own calls, `Fn.allowed`, since each call it makes passes
values within its site's bound. A callee then needs to keep its cost only for calls within those
bounds, which `SizeLin.evalWithin` bounds from its cost in the sizes of its arguments.
-/

namespace Millipede.Core

/-! ## Static bounds on the sizes passed -/

/-- Whether a value is a reference. -/
@[expose] public def Val.isRef : Val → Bool
  | .ref _ => true
  | _ => false

/-- A value is no reference and no larger than a bound at the sizes `sizes`. This is a `Prop`. -/
abbrev PassOk (sizes : List Nat) (b : SizeLin) (v : Val) : Prop :=
  v.isRef = false ∧ v.size ≤ b.eval sizes

/-- Whether sizes are within static bounds: each size with a bound is at most the bound, and a
missing bound or size allows any. -/
@[expose] public def Within : List (Option Nat) → List Nat → Bool
  | some n :: bs, s :: ss => decide (s ≤ n) && Within bs ss
  | none :: bs, _ :: ss => Within bs ss
  | _, _ => true

/-- The static bound on the size of the value a call passes for an argument `a` of parameter type
`ty`: a constant fact of the atom, except for a reference, which passes the value it names. -/
@[expose] public def argBound (facts : Facts) (ty : Ty) (a : Atom) : Option Nat :=
  match ty with
  | .ref .. => none
  | _ => (atomFact facts a).bind fun b => if b.isConst then some b.const else none

/-- The static bounds on the sizes of the values a call passes, parameter by parameter. -/
@[expose] public def argBounds (facts : Facts) : List Ty → List Atom → List (Option Nat)
  | ty :: tys, a :: as => argBound facts ty a :: argBounds facts tys as
  | _, _ => []

mutual
/-- The calls of Millipede functions a run of a term from a store of which `facts` holds may make,
each with the static bounds on the sizes of the values it passes. -/
@[expose] public def Exp.sites (facts : Facts) : Exp → List (String × List (Option Nat))
  | .call (.fn sym) sig args => [(sym, argBounds facts sig.params args)]
  | .letIn _ bound body =>
    bound.sites facts ++ body.sites (letFact facts bound body :: Facts.after facts bound)
  | .assign _ rhs => rhs.sites facts
  | .seq first second => first.sites facts ++ second.sites (Facts.after facts first)
  | .ite _ thenBranch elseBranch => thenBranch.sites facts ++ elseBranch.sites facts
  | .matchEnum _ arms => arms.sites (none :: facts)
  | .switch _ _ arms dflt => arms.sites facts ++ dflt.sites facts
  | .loop _ _ _ _ body => body.sites (Facts.after (none :: facts) body)
  | .call .. | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. |
    .slice .. | .len _ | .mk .. | .ctor .. | .brk | .cont | .ret _ => []
/-- The calls of the arms of a list. -/
@[expose] public def ExpList.sites (facts : Facts) : ExpList → List (String × List (Option Nat))
  | .nil => []
  | .cons arm rest => arm.sites facts ++ rest.sites facts
end

/-- The facts at a function's entry that `PassOk` reads: a parameter that is not a reference is no
larger than its argument. -/
@[expose] public def passFacts (tys : List Ty) : Facts :=
  (List.range tys.length).reverse.map fun k =>
    match tys[k]? with
    | some (Ty.ref ..) => none
    | _ => some (SizeLin.single k 1)

/-- The calls of a function's body, from its entry. -/
@[expose] public def Fn.sites (f : Fn) : List (String × List (Option Nat)) :=
  f.body.sites (passFacts f.sig.params)

/-- The bounds of the calls of `sym` that a function's body makes. -/
@[expose] public def Fn.allowed (f : Fn) (sym : String) : List (List (Option Nat)) :=
  (f.sites.filter (·.1 == sym)).map (·.2)

/-- A meaning narrowed to calls whose passed values are within one of the bounds `allowed`. -/
@[expose] public def FnMeaning.restrict (allowed : List (List (Option Nat))) (m : FnMeaning) : FnMeaning :=
  fun vals world => if allowed.any (Within · (vals.map Val.size)) then m vals world else none

/-- An environment with the meaning of each symbol `narrow` gives bounds for narrowed to them. -/
@[expose] public def Env.restrict (env : Env) (narrow : String → Option (List (List (Option Nat)))) : Env :=
  fun sym =>
  match narrow sym with
  | some allowed => (env sym).restrict allowed
  | none => env sym

/-- A narrowed meaning gives only what the meaning gives. -/
public theorem FnMeaning.restrict_some {allowed : List (List (Option Nat))} {m : FnMeaning}
    {vals : List Val} {world : World} {r : CallResult}
    (h : m.restrict allowed vals world = some r) :
    m vals world = some r ∧ allowed.any (Within · (vals.map Val.size)) = true := by
  unfold FnMeaning.restrict at h
  split at h
  · exact ⟨h, ‹_›⟩
  · cases h

/-! ## The bound of a cost in the sizes at static bounds -/

/-- A function's value at the largest sizes within static bounds, when every argument it grows with
has a bound: none otherwise. -/
@[expose] public def SizeLin.evalWithin (b : SizeLin) (bounds : List (Option Nat)) : Option Nat :=
  let rec go : List Nat → List (Option Nat) → Option Nat
    | c :: cs, some n :: bs => (go cs bs).map (c * n + ·)
    | c :: cs, none :: bs => if c = 0 then go cs bs else none
    | c :: cs, [] => if c = 0 then go cs [] else none
    | [], _ => some 0
  (go b.perArg bounds).map (b.const + ·)

private theorem SizeLin.evalWithin_go_le :
    ∀ (cs : List Nat) (bs : List (Option Nat)) (ss : List Nat) (n : Nat),
      Within bs ss = true → SizeLin.evalWithin.go cs bs = some n → dotNat cs ss ≤ n
  | [], _, _, n, _, _ => by simp [dotNat]
  | c :: cs, some m :: bs, s :: ss, n, within, h => by
    simp only [Within, Bool.and_eq_true, decide_eq_true_eq] at within
    simp only [SizeLin.evalWithin.go, Option.map_eq_some_iff] at h
    obtain ⟨n', h', rfl⟩ := h
    have := SizeLin.evalWithin_go_le cs bs ss n' within.2 h'
    have := Nat.mul_le_mul_left c within.1
    simp only [dotNat]; omega
  | c :: cs, none :: bs, s :: ss, n, within, h => by
    simp only [Within] at within
    simp only [SizeLin.evalWithin.go] at h
    split at h <;> try cases h
    subst c
    have := SizeLin.evalWithin_go_le cs bs ss n within h
    simp only [dotNat]; omega
  | c :: cs, [], s :: ss, n, _, h => by
    simp only [SizeLin.evalWithin.go] at h
    split at h <;> try cases h
    subst c
    have := SizeLin.evalWithin_go_le cs [] ss n (by cases ss <;> rfl) h
    simp only [dotNat]; omega
  | _ :: _, _ :: _, [], n, _, _ => by simp [dotNat]
  | _ :: _, [], [], n, _, _ => by simp [dotNat]

/-- Sizes within static bounds give a function at most its value at the bounds. -/
public theorem SizeLin.eval_le_evalWithin {b : SizeLin} {bounds : List (Option Nat)} {sizes : List Nat}
    {n : Nat} (within : Within bounds sizes = true) (h : b.evalWithin bounds = some n) :
    b.eval sizes ≤ n := by
  simp only [SizeLin.evalWithin, Option.map_eq_some_iff] at h
  obtain ⟨m, go, rfl⟩ := h
  have := SizeLin.evalWithin_go_le b.perArg bounds sizes m within go
  simp only [SizeLin.eval]; omega

/-! ## The run passes values within its sites' bounds -/

/-- Writing a part of a value that is no reference gives a value that is no reference, of the
same size. -/
private theorem passOk_set {sizes : List Nat} : PartsKeep (PassOk sizes) := fun _ v _ _ _ _ changed ok => by
  refine
    ⟨?_, by
      rw [Val.set_cons_size changed]; exact ok.2⟩
  cases v <;> simp only [Val.set, reduceCtorEq] at changed
  (repeat' split at changed) <;> try contradiction
  cases changed; rfl

/-- `PassOk` facts are `SizeOk` facts. -/
private theorem FactsHold.sizeOk {sizes : List Nat} {facts : Facts} {cells : List Val}
    (holds : FactsHold (PassOk sizes) facts cells) : FactsHold (SizeOk sizes) facts cells :=
  fun i b v known found => (holds i b v known found).2

/-- An atom's value is no reference and no larger than what `atomFact` says of it. -/
private theorem atomFact_passOk {width : Width} {sizes : List Nat} {facts : Facts} {cells : List Val}
    {a : Atom} {v : Val} {b : SizeLin} (holds : FactsHold (PassOk sizes) facts cells)
    (known : atomFact facts a = some b) (found : a.eval width cells = some v) :
    PassOk sizes b v := by
  refine ⟨?_, atomFact_sound holds.sizeOk known found⟩
  cases a with
  | var j => exact (holds j b v (Facts.getD_some known) found).1
  | lit ty n =>
    simp only [Atom.eval] at found
    split at found <;> cases found
    rfl
  | unit => cases known

/-- The value a variable is bound to is no reference when `factOf` knows it. -/
private theorem factOf_passOk {ctx : Ctx} {sizes : List Nat} {facts : Facts} {bound : Exp} {st st' : State}
    {v : Val} {k : SizeLin} (holds : FactsHold (PassOk sizes) facts st.cells)
    (known : factOf facts bound = some k) (ran : bound.eval ctx st = some ⟨.normal v, st'⟩) :
    PassOk sizes k v := by
  refine ⟨?_, factOf_sound holds.sizeOk known ran⟩
  cases bound with
  | atom a =>
    simp only [factOf] at known
    simp only [Exp.eval, Option.map_eq_some_iff] at ran
    obtain ⟨w, found, same⟩ := ran
    cases same
    exact (atomFact_passOk holds known found).1
  | len p =>
    cases p with
    | var j =>
      simp only [Exp.eval] at ran
      (repeat' split at ran) <;> (try cases ran) <;> rfl
    | _ => simp [factOf] at known
  | slice _ _ _ _ =>
    simp only [Exp.eval] at ran
    (repeat' split at ran) <;> (try cases ran) <;> rfl
  | mk ty args =>
    cases ty with
    | arr _ _ =>
      simp only [Exp.eval, Option.map_eq_some_iff] at ran
      obtain ⟨_, _, same⟩ := ran
      cases same; rfl
    | _ => simp [factOf] at known
  | letIn _ b inner =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    cases hb : b.eval ctx st.tick with
    | none => simp [hb] at ran
    | some o1 =>
      obtain ⟨sig, st1⟩ := o1
      cases sig <;>
        simp only [hb, Option.map_eq_some_iff, Option.some.injEq, Outcome.mk.injEq, false_and,
          reduceCtorEq] at ran
      obtain ⟨o2, ranInner, popEq⟩ := ran
      obtain ⟨sig2, st2⟩ := o2
      simp only [Outcome.pop, Outcome.mk.injEq] at popEq
      cases popEq.1
      have after : FactsHold (PassOk sizes) (Facts.after facts b) st1.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx passOk_set b facts st.tick _ ‹_› holds hb
        · exact FactsHold.nil _ _
      have holds' :
        FactsHold (PassOk sizes)
          ((if inner.keeps [factOf facts b] then factOf facts b else none) :: Facts.after facts b)
          (st1.push _).cells :=
        after.push fun b' hbFact => by
          split at hbFact <;> try cases hbFact
          exact factOf_passOk (st := st.tick) holds ‹_› hb
      exact (factOf_passOk holds' known ranInner).1
  | seq first second =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    cases hf : first.eval ctx st.tick with
    | none => simp [hf] at ran
    | some o1 =>
      obtain ⟨sig, st1⟩ := o1
      cases sig <;>
        simp only [hf, Option.some.injEq, Outcome.mk.injEq, false_and, reduceCtorEq] at ran
      have after : FactsHold (PassOk sizes) (Facts.after facts first) st1.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx passOk_set first facts st.tick _ ‹_› holds hf
        · exact FactsHold.nil _ _
      exact (factOf_passOk after known ran).1
  | ite c th el =>
    simp only [factOf] at known
    cases hth : factOf facts th <;> cases hel : factOf facts el <;>
      simp only [hth, hel, reduceCtorEq] at known
    simp only [Exp.eval] at ran
    split at ran <;> try cases ran
    · exact (factOf_passOk (st := st.tick) holds hth ran).1
    · exact (factOf_passOk (st := st.tick) holds hel ran).1
  | _ => simp [factOf] at known

/-- The value a call passes for an argument that is no reference, of a parameter that is not a
reference, is no larger than the argument. -/
private theorem passArg_size {st : State} {ty : Ty} {v w : Val} (notRef : v.isRef = false)
    (h : st.passArg ty v = some w) : w.size ≤ v.size := by
  unfold State.passArg at h
  split at h
  · cases notRef
  · split at h <;> try cases h
    simp [Val.size, Nat.min_le_left]
  · cases h
  · cases h; exact Nat.le_refl _

/-- The values a call passes are within the static bounds its site knows. -/
private theorem passArgs_within {width : Width} {sizes : List Nat} {facts : Facts} {st : State} :
    ∀ (tys : List Ty) (args : List Atom) (vals passed : List Val),
      FactsHold (PassOk sizes) facts st.cells →
        args.mapM (Atom.eval width st.cells) = some vals →
        st.passArgs tys vals = some passed →
        Within (argBounds facts tys args) (passed.map Val.size) = true
  | [], _, _, _, _, _, _ => by simp [argBounds, Within]
  | _ :: _, [], _, _, _, _, _ => by simp [argBounds, Within]
  | ty :: tys, a :: as, vals, passed, holds, evaluated, h => by
    cases found : a.eval width st.cells with
    | none => simp [List.mapM_cons, found] at evaluated
    | some v =>
      cases rest : as.mapM (Atom.eval width st.cells) with
      | none => simp [List.mapM_cons, found, rest] at evaluated
      | some
        vs =>
        obtain rfl : v :: vs = vals := by simpa [List.mapM_cons, found, rest] using evaluated
        simp only [State.passArgs] at h
        split at h <;> try cases h
        rename_i w ws passedHere passedRest
        have later := passArgs_within tys as vs ws holds rest passedRest
        simp only [argBounds, List.map_cons]
        cases bound : argBound facts ty a with
        | none => simpa [Within] using later
        | some n =>
          simp only [Within, later, Bool.and_true, decide_eq_true_eq]
          unfold argBound at bound
          split at bound
          · cases bound
          · simp only [Option.bind_eq_some_iff] at bound
            obtain ⟨b, known, isN⟩ := bound
            split at isN <;> cases isN
            rename_i isConst
            have ok := atomFact_passOk holds known found
            have := passArg_size ok.1 passedHere
            have := ok.2
            rw [SizeLin.eval_isConst isConst] at this
            omega

/-- A loop body that runs alike in two settings from states of which an invariant holds, and
keeps it, runs its iterations alike. -/
private theorem Exp.iterate_congr {body body' : Nat → State → Option Outcome} {P : State → Prop}
    (same : ∀ i st out, P st → body i st = some out → body' i st = some out)
    (keeps : ∀ i st out, P st → body i st = some out → P out.state) :
    ∀ (count counter : Nat) (st : State) (out : Outcome),
      P st →
        Exp.iterate body count counter st = some out → Exp.iterate body' count counter st = some out
  | 0, _, _, _, _, h => h
  | count + 1, counter, st, out, holds, h => by
    simp only [Exp.iterate] at h ⊢
    split at h <;> try contradiction
    all_goals rename_i ran; rw [same _ _ _ holds ran]
    all_goals
      first
      | exact Exp.iterate_congr same keeps count (counter + 1) _ out (keeps _ _ _ holds ran) h
      | exact h

/-- The settings of a run in which some callees' meanings agree with the context's on calls
within their sites' bounds. This is a `Prop`. -/
@[expose] public def SitesAgree (ctx : Ctx) (env' : Env) (sites : List (String × List (Option Nat))) : Prop :=
  ∀ sym bounds,
    (sym, bounds) ∈ sites →
      ∀ passed world,
        Within bounds (passed.map Val.size) = true →
          env' sym passed world = ctx.env sym passed world

mutual
/-- **A run makes only calls within its sites' bounds**: in an environment that agrees with the
context's on such calls, a term runs as it does in the context. -/
private theorem Exp.eval_restrict (ctx : Ctx) (env' : Env) (sizes : List Nat) :
    ∀ (e : Exp) (facts : Facts) (st : State) (out : Outcome),
      FactsHold (PassOk sizes) facts st.cells →
        SitesAgree ctx env' (e.sites facts) →
        e.eval ctx st = some out → e.eval { ctx with env := env' } st = some out
  | .letIn ty bound body, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    · rename_i v st' ran
      rw [Exp.eval_restrict ctx env' sizes bound facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) ran]
      obtain ⟨o, ranBody, rfl⟩ := Option.map_eq_some_iff.mp h
      have after : FactsHold (PassOk sizes) (Facts.after facts bound) st'.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx passOk_set bound facts st.tick _ ‹_› holds ran
        · exact FactsHold.nil _ _
      simp only [Exp.eval_restrict ctx env' sizes body _ (st'.push v) o
            (after.push fun k (known : letFact facts bound body = some k) =>
              factOf_passOk (st := st.tick) holds
                (by
                  unfold letFact at known;
                  split at known <;>
                    first
                    | exact known
                    | cases known)
                ran)
            (fun s b m => agree s b (List.mem_append_right _ m)) ranBody,
        Option.map_some]
    · rename_i signal st' notNormal ran
      rw [Exp.eval_restrict ctx env' sizes bound facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) ran]
      cases signal <;>
        first
        | exact absurd rfl (notNormal _)
        | exact h
  | .assign p rhs, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    · rename_i v st' ran
      rw [Exp.eval_restrict ctx env' sizes rhs facts st.tick _ holds agree ran]
      exact h
    · rename_i signal st' notNormal ran
      rw [Exp.eval_restrict ctx env' sizes rhs facts st.tick _ holds agree ran]
      cases signal <;>
        first
        | exact absurd rfl (notNormal _)
        | exact h
  | .seq first second, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    · rename_i v st' ran
      rw [Exp.eval_restrict ctx env' sizes first facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) ran]
      have after : FactsHold (PassOk sizes) (Facts.after facts first) st'.cells := by
        unfold Facts.after; split
        · exact Exp.eval_keeps_facts ctx passOk_set first facts st.tick _ ‹_› holds ran
        · exact FactsHold.nil _ _
      exact
        Exp.eval_restrict ctx env' sizes second _ st' out after
          (fun s b m => agree s b (List.mem_append_right _ m)) h
    · rename_i signal st' notNormal ran
      rw [Exp.eval_restrict ctx env' sizes first facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) ran]
      cases signal <;>
        first
        | exact absurd rfl (notNormal _)
        | exact h
  | .ite cond a b, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    · rename_i isOne
      try rw [isOne]
      exact
        Exp.eval_restrict ctx env' sizes a facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) h
    · rename_i isZero
      try rw [isZero]
      exact
        Exp.eval_restrict ctx env' sizes b facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_right _ m)) h
  | .matchEnum scrut arms, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    rename_i path resolved
    try rw [resolved]
    split at h <;> try contradiction
    rename_i tag payload got
    try simp only [got]
    obtain ⟨o, ran, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [ExpList.evalArm_restrict ctx env' sizes arms _ _ _ _ (holds.push_none _) agree ran,
      Option.map_some]
  | .switch scrut cases arms dflt, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    rename_i n isN
    try rw [isN]
    split at h
    · rename_i k found
      try simp only [found]
      exact
        ExpList.evalArm_restrict ctx env' sizes arms facts _ st.tick _ holds
          (fun s b m => agree s b (List.mem_append_left _ m)) h
    · rename_i found
      try simp only [found]
      exact
        Exp.eval_restrict ctx env' sizes dflt facts st.tick _ holds
          (fun s b m => agree s b (List.mem_append_right _ m)) h
  | .loop ty lo hi limit body, facts, st, out, holds, agree, h => by
    simp only [Exp.sites] at agree
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    rename_i l hval loIs hiIs
    try rw [loIs, hiIs]
    split at h <;> try contradiction
    rename_i fits
    try simp only [fits, ↓reduceIte]
    -- each iteration from a store of which the facts hold runs alike and keeps them
    refine
      Exp.iterate_congr (P := fun s =>
        body.keeps (none :: facts) = true → FactsHold (PassOk sizes) facts s.cells)
        (fun i s o inv ran => ?_) (fun i s o inv ran => ?_) _ _ st.tick out (fun _ => holds) h
    · have bodyFacts :
        FactsHold (PassOk sizes) (Facts.after (none :: facts) body)
          (s.push (.scalar ty i)).cells := by
        unfold Facts.after; split
        · exact (inv ‹_›).push_none _
        · exact FactsHold.nil _ _
      obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
      rw [Exp.eval_restrict ctx env' sizes body _ _ o' bodyFacts agree ranBody, Option.map_some]
    · intro keeps
      obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact
        (Exp.eval_keeps_facts ctx passOk_set body _ _ _ keeps ((inv keeps).push_none _)
            ranBody).tail
  | .call callee sig args, facts, st, out, holds, agree, h => by
    simp only [Exp.eval] at h ⊢
    split at h <;> try contradiction
    rename_i vals valsOk
    split at h <;> try contradiction
    rename_i passed passedOk
    split at h <;> try contradiction
    rename_i r called
    have same : ({ ctx with env := env' } : Ctx).call callee sig passed st.world = some r := by
      cases callee with
      | fn sym =>
        simp only [Ctx.call] at called ⊢
        rw [agree sym _ (by simp [Exp.sites]) passed st.world
            (passArgs_within sig.params args vals passed holds valsOk passedOk)]
        exact called
      | externC _ => exact called
      | syscall _ => exact called
    simp only [same]
    exact h
  | .atom _, _, _, _, _, _, h | .bin .., _, _, _, _, _, h | .checked .., _, _, _, _, _, h | .un ..,
    _, _, _, _, _, h | .read _, _, _, _, _, _, h | .borrow .., _, _, _, _, _, h | .borrow2 .., _, _,
    _, _, _, h | .slice .., _, _, _, _, _, h | .len _, _, _, _, _, _, h | .mk .., _, _, _, _, _, h |
    .ctor .., _, _, _, _, _, h | .brk, _, _, _, _, _, h | .cont, _, _, _, _, _, h | .ret _, _, _, _,
    _, _, h => h
/-- An arm runs alike, as `Exp.eval_restrict` says of a term. -/
private theorem ExpList.evalArm_restrict (ctx : Ctx) (env' : Env) (sizes : List Nat) :
    ∀ (arms : ExpList) (facts : Facts) (k : Nat) (st : State) (out : Outcome),
      FactsHold (PassOk sizes) facts st.cells →
        SitesAgree ctx env' (arms.sites facts) →
        arms.evalArm ctx k st = some out → arms.evalArm { ctx with env := env' } k st = some out
  | .nil, _, _, _, _, _, _, h => by simp [ExpList.evalArm] at h
  | .cons arm rest, facts, 0, st, out, holds, agree, h => by
    simp only [ExpList.sites] at agree
    simp only [ExpList.evalArm] at h ⊢
    exact
      Exp.eval_restrict ctx env' sizes arm facts st out holds
        (fun s b m => agree s b (List.mem_append_left _ m)) h
  | .cons arm rest, facts, k + 1, st, out, holds, agree, h => by
    simp only [ExpList.sites] at agree
    simp only [ExpList.evalArm] at h ⊢
    exact
      ExpList.evalArm_restrict ctx env' sizes rest facts k st out holds
        (fun s b m => agree s b (List.mem_append_right _ m)) h
end

/-! ## A function's meaning -/

/-- The cell of each parameter that is not a reference is no reference and no larger than its
argument, when no argument is a reference. -/
private theorem entryCells_passOk :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat) (en : EntryCells),
      entryCells tys vals next = some en →
        (∀ v ∈ vals, v.isRef = false) →
        ∀ (k : Nat) (ty : Ty) (p v : Val),
          tys[k]? = some ty →
            (∀ e x, ty ≠ .ref e x) →
            en.params[k]? = some p → vals[k]? = some v → p.isRef = false ∧ p.size ≤ v.size
  | [], [], _, _, _, _, _, _, _, _, atTy, _, _, _ => by simp at atTy
  | [], _ :: _, _, _, h, _, _, _, _, _, _, _, _, _ | _ :: _, [], _, _, h, _, _, _, _, _, _, _, _,
    _ => by simp [entryCells] at h
  | ty :: tys, v :: vals, next, en, h, free, k, ty', p, v', atTy, notRef, atP, atV => by
    simp only [entryCells] at h
    have tail (n : Nat) (rest : EntryCells) (found : entryCells tys vals n = some rest) :=
      entryCells_passOk tys vals n rest found (fun x m => free x (List.mem_cons_of_mem _ m))
    split at h
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        simp at atTy; subst atTy; exact absurd rfl (notRef _ _)
      | succ k =>
        exact
          tail _ rest found k ty' p v' (by simpa using atTy) notRef (by simpa using atP)
            (by simpa using atV)
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        simp at atP atV; subst atP atV; simp [Val.isRef, Val.size]
      | succ k =>
        exact
          tail _ rest found k ty' p v' (by simpa using atTy) notRef (by simpa using atP)
            (by simpa using atV)
    · cases h
    · obtain ⟨rest, found, rfl⟩ := Option.map_eq_some_iff.mp h
      cases k with
      | zero =>
        simp at atP atV; subst atP atV; exact ⟨free _ (List.mem_cons_self ..), Nat.le_refl _⟩
      | succ k =>
        exact
          tail _ rest found k ty' p v' (by simpa using atTy) notRef (by simpa using atP)
            (by simpa using atV)

/-- The facts of `passFacts` hold of a call's entry cells, when no argument is a reference. -/
private theorem passFacts_hold {tys : List Ty} {vals : List Val} {en : EntryCells}
    (entry : entryCells tys vals 0 = some en) (free : ∀ v ∈ vals, v.isRef = false) :
    FactsHold (PassOk (vals.map Val.size)) (passFacts tys)
      (en.params.reverse ++ en.targets.reverse) := by
  obtain ⟨len, -⟩ := entryCells_params tys vals 0 en entry
  have tysLen := entryCells_length tys vals 0 en entry
  intro i b w known found
  obtain ⟨inRange, isB⟩ := List.getElem?_eq_some_iff.mp known
  simp only [passFacts, List.length_map, List.length_reverse, List.length_range] at inRange
  simp only [passFacts, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range] at isB
  split at isB
  · cases isB
  rename_i notRef
  simp only [Option.some.injEq] at isB
  subst isB
  rw [List.getElem?_append_left
      (by
        simp [len]; omega),
    List.getElem?_reverse
      (by
        simp [len]; omega),
    len] at found
  obtain ⟨ty, atTy⟩ : ∃ ty, tys[tys.length - 1 - i]? = some ty :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have notRef' : ∀ e x, ty ≠ .ref e x := fun e x isRef => by
    subst isRef; exact notRef _ _ atTy
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [tysLen] at atTy
  have := entryCells_passOk tys vals 0 en entry free _ ty w v atTy notRef' found atV
  refine ⟨this.1, ?_⟩
  simp only [SizeLin.eval_single, Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_map,
    tysLen, atV, Option.map_some, Option.getD_some]
  exact this.2

/-- **A function's meaning is the same in an environment narrowed to its calls' bounds**, for
arguments none of which is a reference: every call its body makes passes values within its site's
bounds, where the narrowed environment agrees with the context's. -/
public theorem Fn.meaning_restrict (ctx : Ctx) (f : Fn) (env' : Env) (agree : SitesAgree ctx env' f.sites)
    {vals : List Val} {world : World} {r : CallResult} (free : ∀ v ∈ vals, v.isRef = false)
    (h : f.meaning ctx vals world = some r) :
    f.meaning { ctx with env := env' } vals world = some r := by
  simp only [Fn.meaning] at h ⊢
  split at h <;> try (cases h; done)
  rename_i en entry
  split at h <;> try (cases h; done)
  rename_i out ran
  rw [Exp.eval_restrict ctx env' (vals.map Val.size) f.body _ _ out (passFacts_hold entry free)
      agree ran]
  exact h

/-- The environment narrowed to a function's calls' bounds, for some of its callees, agrees with
the context's on those calls. -/
public theorem Fn.sitesAgree (ctx : Ctx) (f : Fn) (narrow : String → Option (List (List (Option Nat))))
    (only : ∀ sym allowed, narrow sym = some allowed → allowed = f.allowed sym) :
    SitesAgree ctx (ctx.env.restrict narrow) f.sites := by
  intro sym bounds member passed world within
  simp only [Env.restrict]
  cases isSome : narrow sym with
  | none => rfl
  | some allowed =>
    simp only
    rw [only sym allowed isSome]
    simp only [FnMeaning.restrict]
    have : (f.allowed sym).any (Within · (passed.map Val.size)) = true :=
      List.any_eq_true.mpr
        ⟨bounds, by
          simp [Fn.allowed]; exact member, within⟩
    simp [this]

end Millipede.Core
