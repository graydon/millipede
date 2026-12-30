module

public import Millipede.Core.CostSizedProofs
public import Millipede.Core.SemProofs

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
@[expose]
public def Val.isRef : Val → Bool
  | .ref _ => true
  | _ => false

/-- A value is no reference and no larger than a bound at the sizes `sizes`. This is a `Prop`. -/
abbrev PassOk (sizes : List Nat) (b : SizeLin) (v : Val) : Prop :=
  v.isRef = false ∧ v.size ≤ b.eval sizes

/-- Whether sizes are within static bounds: each size with a bound is at most the bound, and a
missing bound or size allows any. -/
@[expose]
public def Within : List (Option Nat) → List Nat → Bool
  | some n :: bs, s :: ss => decide (s ≤ n) && Within bs ss
  | none :: bs, _ :: ss => Within bs ss
  | _, _ => true

/-- The static bound on the size of the value a call passes for an argument `a` of parameter type
`ty`: a constant fact of the atom, except for a reference, which passes the value it names. -/
@[expose]
public def argBound (facts : Facts) (ty : Ty) (a : Atom) : Option Nat :=
  match ty with
  | .ref .. => none
  | _ => (atomFact facts a).bind fun b => if b.isConst then some b.const else none

/-- The static bounds on the sizes of the values a call passes, parameter by parameter. -/
@[expose]
public def argBounds (facts : Facts) : List Ty → List Atom → List (Option Nat)
  | ty :: tys, a :: as => argBound facts ty a :: argBounds facts tys as
  | _, _ => []

mutual
/-- The calls of Millipede functions a run of a term from a store of which `facts` holds may make,
each with the static bounds on the sizes of the values it passes. -/
@[expose]
public def Exp.sites (facts : Facts) : Exp → List (String × List (Option Nat))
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
@[expose]
public def ExpList.sites (facts : Facts) : ExpList → List (String × List (Option Nat))
  | .nil => []
  | .cons arm rest => arm.sites facts ++ rest.sites facts
end

/-- The facts at a function's entry that `PassOk` reads: a parameter that is not a reference is no
larger than its argument. -/
@[expose]
public def passFacts (tys : List Ty) : Facts :=
  (List.range tys.length).reverse.map fun k =>
    match tys[k]? with
    | some (Ty.ref ..) => none
    | _ => some (SizeLin.single k 1)

/-- The calls of a function's body, from its entry. -/
@[expose]
public def Fn.sites (f : Fn) : List (String × List (Option Nat)) :=
  f.body.sites (passFacts f.sig.params)

/-- The bounds of the calls of `sym` that a function's body makes. -/
@[expose]
public def Fn.allowed (f : Fn) (sym : String) : List (List (Option Nat)) :=
  (f.sites.filter (·.1 == sym)).map (·.2)

/-- A meaning narrowed to calls whose passed values are within one of the bounds `allowed`. -/
@[expose]
public def FnMeaning.restrict (allowed : List (List (Option Nat))) (m : FnMeaning) : FnMeaning :=
  fun vals world => if allowed.any (Within · (vals.map Val.size)) then m vals world else none

/-- An environment with the meaning of each symbol `narrow` gives bounds for narrowed to them. -/
@[expose]
public def Env.restrict (env : Env) (narrow : String → Option (List (List (Option Nat)))) : Env :=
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
@[expose]
public def SizeLin.evalWithin (b : SizeLin) (bounds : List (Option Nat)) : Option Nat :=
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
    simp only [dotNat]
    omega
  | c :: cs, none :: bs, s :: ss, n, within, h => by
    simp only [Within] at within
    simp only [SizeLin.evalWithin.go] at h
    split at h <;> try cases h
    subst c
    have := SizeLin.evalWithin_go_le cs bs ss n within h
    simp only [dotNat]
    omega
  | c :: cs, [], s :: ss, n, _, h => by
    simp only [SizeLin.evalWithin.go] at h
    split at h <;> try cases h
    subst c
    have := SizeLin.evalWithin_go_le cs [] ss n (by cases ss <;> rfl) h
    simp only [dotNat]
    omega
  | _ :: _, _ :: _, [], n, _, _ => by simp [dotNat]
  | _ :: _, [], [], n, _, _ => by simp [dotNat]

/-- Sizes within static bounds give a function at most its value at the bounds. -/
public theorem SizeLin.eval_le_evalWithin {b : SizeLin} {bounds : List (Option Nat)}
    {sizes : List Nat} {n : Nat} (within : Within bounds sizes = true)
    (h : b.evalWithin bounds = some n) : b.eval sizes ≤ n := by
  simp only [SizeLin.evalWithin, Option.map_eq_some_iff] at h
  obtain ⟨m, go, rfl⟩ := h
  have := SizeLin.evalWithin_go_le b.perArg bounds sizes m within go
  simp only [SizeLin.eval]
  omega

/-! ## The run passes values within its sites' bounds -/

/-- Writing a part of a value that is no reference gives a value that is no reference, of the
same size. -/
private theorem passOk_set {sizes : List Nat} : PartsKeep (PassOk sizes) :=
  fun _ v _ _ sel _ changed ok => by
  refine
    ⟨?_, by
      rw [Val.set_cons_size changed]
      exact ok.2⟩
  cases v <;> simp only [Val.set, reduceCtorEq] at changed
  (repeat' split at changed) <;> try contradiction
  cases changed
  rfl

/-- `PassOk` facts are `SizeOk` facts. -/
private theorem FactsHold.sizeOk {sizes : List Nat} {facts : Facts} {cells : List Val}
    (holds : FactsHold (PassOk sizes) facts cells) : FactsHold (SizeOk sizes) facts cells :=
  fun i b v known found => (holds i b v known found).2

/-- A store and its facts when `PassOk` holds of every cell. This is a mix: `width`, `sizes`,
`facts`, and `cells` are data, and `holds` is proof. -/
private structure PassCells where
  /-- target word width for atom evaluation -/
  width : Width
  /-- argument sizes for evaluating linear bounds -/
  sizes : List Nat
  /-- static facts tracked for each cell -/
  facts : Facts
  /-- current store cells -/
  cells : List Val
  /-- every known fact holds under `PassOk` -/
  holds : FactsHold (PassOk sizes) facts cells

/-- An atom's value is no reference and no larger than what `atomFact` says of it. -/
private theorem atomFact_passOk (pc : PassCells) {a : Atom} {v : Val} {b : SizeLin}
    (known : atomFact pc.facts a = some b) (found : a.eval pc.width pc.cells = some v) :
    PassOk pc.sizes b v := by
  refine ⟨?_, atomFact_sound ⟨pc.width, pc.sizes, pc.facts, pc.cells, pc.holds.sizeOk⟩ known found⟩
  cases a with
  | var j => exact (pc.holds j b v (Facts.getD_some known) found).1
  | lit ty n =>
    simp only [Atom.eval] at found
    split at found <;> cases found
    rfl
  | unit => cases known

/-- An evaluation state and its facts when `PassOk` holds of every cell. This is a mix: `ctx`,
`sizes`, `facts`, and `state` are data, and `holds` is proof. -/
private structure PassRun where
  /-- evaluation context -/
  ctx : Ctx
  /-- argument sizes for evaluating linear bounds -/
  sizes : List Nat
  /-- static facts tracked for each cell -/
  facts : Facts
  /-- current evaluation state -/
  state : State
  /-- every known fact holds under `PassOk` -/
  holds : FactsHold (PassOk sizes) facts state.cells

/-- Pushing a normally evaluated `bound` value whose `factOf` bound holds preserves `PassOk`
facts for the body of a `letIn`. -/
private theorem PassRun.push_letFact (run : PassRun) {bound body : Exp} {res : NormalResult}
    (ran : bound.eval run.ctx run.state.tick = some ⟨.normal res.val, res.after⟩)
    (hok : ∀ b, factOf run.facts bound = some b → PassOk run.sizes b res.val) :
    FactsHold (PassOk run.sizes) (letFact run.facts bound body :: Facts.after run.facts bound)
      (res.after.push res.val).cells :=
  (FactsHold.after_eval
        ⟨run.ctx, PassOk run.sizes, passOk_set, run.facts, run.state.tick, run.holds⟩ ran).push
    (cell := ⟨letFact run.facts bound body, res.val⟩) fun _ hb =>
    hok _
      (by
        unfold letFact at hb
        split at hb <;>
          first
          | exact hb
          | cases hb)

/-- Non-compound cases of `factOf_passOk`: a non-compound term with a `factOf` bound never
produces a reference. -/
private theorem factOf_passOk_leaf (run : PassRun) :
    ∀ {bound : Exp} {res : NormalResult} {k : SizeLin},
      (match bound with
        | .letIn .. | .seq .. | .ite .. => False
        | _ => True) →
        factOf run.facts bound = some k →
        bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩ →
        res.val.isRef = false := by
  intro bound res k notComp known ran
  obtain ⟨v, st'⟩ := res
  cases bound with
  | atom =>
    obtain ⟨_, found, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    exact
      (atomFact_passOk ⟨run.ctx.width, run.sizes, run.facts, run.state.cells, run.holds⟩ known
          found).1
  | len p =>
    cases p <;> try simp [factOf] at known
    simp only [Exp.eval] at ran
    (repeat' split at ran) <;> (try cases ran) <;> rfl
  | slice =>
    simp only [Exp.eval] at ran
    (repeat' split at ran) <;> (try cases ran) <;> rfl
  | mk ty _ =>
    cases ty <;> try simp [factOf] at known
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp ran
    cases same
    rfl
  | letIn => exact False.elim notComp
  | seq => exact False.elim notComp
  | ite => exact False.elim notComp
  | _ => simp [factOf] at known

/-- The value a variable is bound to is no reference when `factOf` knows it. -/
private theorem factOf_passOk (run : PassRun) {bound : Exp} {res : NormalResult} {k : SizeLin}
    (known : factOf run.facts bound = some k)
    (ran : bound.eval run.ctx run.state = some ⟨.normal res.val, res.after⟩) :
    PassOk run.sizes k res.val := by
  refine ⟨?_, factOf_sound ⟨run.ctx, run.sizes, run.facts, run.state, run.holds.sizeOk⟩ known ran⟩
  obtain ⟨v, st'⟩ := res
  cases bound with
  | letIn _ b inner =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · rename_i v₁ st1 hb
      obtain ⟨o2, ranInner, popEq⟩ := Option.map_eq_some_iff.mp ran
      cases o2 with
      | mk sig2 st2 =>
        simp only [Outcome.pop, Outcome.mk.injEq] at popEq
        cases popEq.1
        have holds' :=
          run.push_letFact (body := inner) (res := ⟨v₁, st1⟩) hb fun _ hf =>
            factOf_passOk { run with state := run.state.tick } hf hb
        exact
          (factOf_passOk ⟨run.ctx, run.sizes, _, st1.push v₁, holds'⟩ (res := ⟨v, st2⟩) known
              ranInner).1
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | seq first second =>
    simp only [factOf] at known
    simp only [Exp.eval] at ran
    split at ran <;> try contradiction
    · have hAfter :=
        FactsHold.after_eval
          ⟨run.ctx, PassOk run.sizes, passOk_set, run.facts, run.state.tick, run.holds⟩ ‹_›
      exact (factOf_passOk ⟨run.ctx, run.sizes, _, _, hAfter⟩ (res := ⟨v, st'⟩) known ran).1
    · rename_i notNorm _
      cases ran
      exact absurd rfl (notNorm _)
  | ite _ th el =>
    simp only [factOf] at known
    cases hth : factOf run.facts th <;> cases hel : factOf run.facts el <;>
      simp only [hth, hel, reduceCtorEq] at known
    simp only [Exp.eval] at ran
    split at ran <;>
      first
      | cases ran
      | exact (factOf_passOk { run with state := run.state.tick } (res := ⟨v, st'⟩) ‹_› ran).1
  | _ => exact factOf_passOk_leaf run trivial known ran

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
  · cases h
    exact Nat.le_refl _

/-- The values a call passes are within the static bounds its site knows. -/
private theorem passArgs_within {width : Width} {sizes : List Nat} {facts : Facts} {st : State} :
    ∀ (tys : List Ty) (args : List Atom) (vals passed : List Val),
      FactsHold (PassOk sizes) facts st.cells →
        args.mapM (Atom.eval width st.cells) = some vals →
        st.passArgs tys vals = some passed →
        Within (argBounds facts tys args) (passed.map Val.size) = true
  | [], _, _, _, _, _, _ => by simp [argBounds, Within]
  | _ :: _, [], _, _, _, _, _ => by simp [argBounds, Within]
  | ty :: tys, a :: as, [], _, _, hmap, _ => by
    have hlen := mapM_option_length hmap
    simp at hlen
  | ty :: tys, a :: as, v :: vs, passed, holds, evaluated, h => by
    obtain ⟨found, rest⟩ := mapM_option_cons_inv.mp evaluated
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
        have ok := atomFact_passOk ⟨width, sizes, facts, st.cells, holds⟩ known found
        have := passArg_size ok.1 passedHere
        have := ok.2
        rw [SizeLin.eval_isConst isConst] at this
        omega

/-- The settings of a run in which some callees' meanings agree with the context's on calls
within their sites' bounds. This is a `Prop`. -/
@[expose]
public def SitesAgree (ctx : Ctx) (env' : Env) (sites : List (String × List (Option Nat))) : Prop :=
  ∀ sym bounds,
    (sym, bounds) ∈ sites →
      ∀ passed world,
        Within bounds (passed.map Val.size) = true →
          env' sym passed world = ctx.env sym passed world

private theorem SitesAgree.left {ctx : Ctx} {env' : Env} {a b : List (String × List (Option Nat))}
    (h : SitesAgree ctx env' (a ++ b)) : SitesAgree ctx env' a := fun s bs m =>
  h s bs (List.mem_append_left _ m)

private theorem SitesAgree.right {ctx : Ctx} {env' : Env} {a b : List (String × List (Option Nat))}
    (h : SitesAgree ctx env' (a ++ b)) : SitesAgree ctx env' b := fun s bs m =>
  h s bs (List.mem_append_right _ m)

/-- A loop iteration preserves agreement in a narrowed environment when its body does. -/
private theorem eval_restrict_loop (run : PassRun) (env' : Env) {ty : Scalar} {body : Exp} :
    ∀ {count counter : Nat} {out : Outcome},
      (∀ {s o},
          body.eval run.ctx s = some o →
            ∀ facts',
              FactsHold (PassOk run.sizes) facts' s.cells →
                SitesAgree run.ctx env' (body.sites facts') →
                body.eval { run.ctx with env := env' } s = some o) →
        SitesAgree run.ctx env' (body.sites (Facts.after (none :: run.facts) body)) →
        Exp.iterate (fun i s => (body.eval run.ctx (s.push (.scalar ty i))).map Outcome.pop) count
            counter run.state.tick =
          some out →
        Exp.iterate
            (fun i s =>
              (body.eval { run.ctx with env := env' } (s.push (.scalar ty i))).map Outcome.pop)
            count counter run.state.tick =
          some out := by
  intro count counter out ih agree hIter
  refine
    Exp.iterate_congr (P := fun s =>
      body.keeps (none :: run.facts) = true → FactsHold (PassOk run.sizes) run.facts s.cells)
      (fun i s o inv ranOnce => by
        have bodyFacts :
          FactsHold (PassOk run.sizes) (Facts.after (none :: run.facts) body)
            (s.push (.scalar ty i)).cells := by
          unfold Facts.after
          split
          · exact (inv ‹_›).push_none _
          · exact FactsHold.nil _ _
        obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
        rw [ih ranBody _ bodyFacts agree, Option.map_some])
      (fun i s o inv ranOnce keeps => by
        obtain ⟨o', ranBody, rfl⟩ := Option.map_eq_some_iff.mp ranOnce
        exact
          (Exp.eval_keeps_facts
              ⟨run.ctx, PassOk run.sizes, passOk_set, none :: run.facts, s.push (.scalar ty i),
                (inv keeps).push_none _⟩
              keeps ranBody).tail)
      (fun _ => run.holds) hIter

/-- A call agrees in the narrowed environment when its site agrees with the context. -/
private theorem eval_restrict_call (run : PassRun) (env' : Env) {call : CallArgs} :
    ∀ {vals passed : List Val} {r : CallResult},
      call.args.mapM (Atom.eval run.ctx.width run.state.cells) = some vals →
        run.state.passArgs call.sig.params vals = some passed →
        run.ctx.call call.callee call.sig passed run.state.world = some r →
        SitesAgree run.ctx env' ((Exp.call call.callee call.sig call.args).sites run.facts) →
        ({ run.ctx with env := env' } : Ctx).call call.callee call.sig passed run.state.world =
          some r := by
  intro vals passed r hv hp hc agree
  cases hcal : call.callee with
  | fn sym =>
    rw [hcal] at hc
    simp only [Ctx.call] at hc ⊢
    rw [agree sym _ (by simp [hcal, Exp.sites]) passed run.state.world
        (passArgs_within call.sig.params call.args vals passed run.holds hv hp)]
    exact hc
  | externC _
  | syscall _ =>
    rw [hcal] at hc
    exact hc

/-- An early-exit outcome propagates unchanged through `letIn`, `assign`, or `seq`. -/
private theorem eval_early_step {out : Outcome} (notNorm : ∀ v, out.signal ≠ .normal v)
    {k : Val → State → Option Outcome} :
    (match some out with
      | some ⟨.normal v, st'⟩ => k v st'
      | some ⟨signal, st'⟩ => some ⟨signal, st'⟩
      | none => none) =
      some out := by
  obtain ⟨sig, st1⟩ := out
  cases sig with
  | normal v => exact absurd rfl (notNorm v)
  | brk
  | cont
  | ret _ => rfl

/-- Lift `SitesAgree` from an `ExpList` to any indexed arm. -/
private theorem SitesAgree.atArm {ctx : Ctx} {env' : Env} {facts : Facts} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      SitesAgree ctx env' (arms.sites facts) →
        arms.armAt k = some arm → SitesAgree ctx env' (arm.sites facts) :=
  fun agree hat s b m =>
  agree s b (ExpList.mem_of_armAt (fs := ExpList.sites facts) (fun _ _ => rfl) hat m)

/-- A run makes only calls within its sites' bounds, so in an environment that agrees with the
context's on such calls a term runs as it does in the context. -/
private theorem Exp.eval_restrict (ctx : Ctx) (env' : Env) (sizes : List Nat) :
    ∀ (e : Exp) (facts : Facts) (st : State) (out : Outcome),
      FactsHold (PassOk sizes) facts st.cells →
        SitesAgree ctx env' (e.sites facts) →
        e.eval ctx st = some out → e.eval { ctx with env := env' } st = some out := by
  intro e facts st out holds agree ran
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ facts,
        FactsHold (PassOk sizes) facts st.cells →
          SitesAgree ctx env' (e.sites facts) → e.eval { ctx with env := env' } st = some out)
      { leaf := by
          intro e st out hLeaf h facts holds agree
          cases e <;>
            first
            | exact False.elim hLeaf
            | exact h
        call := by
          intro callee sig args st vals passed r st' hv hp hc hw facts holds agree
          have hc' :=
            eval_restrict_call ⟨ctx, sizes, facts, st, holds⟩ env' (call := ⟨callee, sig, args⟩) hv
              hp hc agree
          simp [Exp.eval, hv, hp, hc', hw]
        letIn := by
          intro ty bound body st v st1 o ihB ihBody hB hBody facts holds agree
          have hPush :=
            (PassRun.mk ctx sizes facts st holds).push_letFact (body := body) (res := ⟨v, st1⟩) hB
              fun _ hf => factOf_passOk ⟨ctx, sizes, facts, st.tick, holds⟩ hf hB
          simp [Exp.eval, ihB hB facts holds agree.left, ihBody hBody _ hPush agree.right]
        letInEarly := fun ihB hB notNorm facts holds agree => by
          rw [Exp.eval, ihB hB facts holds agree.left]
          exact eval_early_step notNorm
        assign := fun ihR hR hRes hSet facts holds agree => by
          simp [Exp.eval, ihR hR facts holds agree, hRes, hSet]
        assignEarly := fun ihR hR notNorm facts holds agree => by
          rw [Exp.eval, ihR hR facts holds agree]
          exact eval_early_step notNorm
        seq := by
          intro first second st v st1 out ih1 ih2 h1 h2 facts holds agree
          have hAfter :=
            FactsHold.after_eval ⟨ctx, PassOk sizes, passOk_set, facts, st.tick, holds⟩ h1
          simp [Exp.eval, ih1 h1 facts holds agree.left, ih2 h2 _ hAfter agree.right]
        seqEarly := fun ih1 h1 notNorm facts holds agree => by
          rw [Exp.eval, ih1 h1 facts holds agree.left]
          exact eval_early_step notNorm
        iteTrue := fun ih hC hA facts holds agree => by
          simp [Exp.eval, hC, ih hA facts holds agree.left]
        iteFalse := fun ih hC hB facts holds agree => by
          simp [Exp.eval, hC, ih hB facts holds agree.right]
        matchEnum := fun ih hRes hGet hat hArm facts holds agree => by
          simp [Exp.eval, hRes, hGet, ExpList.evalArm_of_armAt hat,
            ih hArm _ (holds.push_none _) (agree.atArm hat)]
        switchCase := fun ih hS hC hat hArm facts holds agree => by
          simp [Exp.eval, hS, hC, ExpList.evalArm_of_armAt hat,
            ih hArm facts holds (agree.left.atArm hat)]
        switchDefault := fun ih hS hC hD facts holds agree => by
          simp [Exp.eval, hS, hC, ih hD facts holds agree.right]
        loop := by
          intro ty lo hi limit body st loVal hiVal out ih hLo hHi hFits hIter facts holds agree
          simp only [Exp.eval, hLo, hHi, hFits, ↓reduceIte]
          exact eval_restrict_loop ⟨ctx, sizes, facts, st, holds⟩ env' ih agree hIter }
      e st out ran facts holds agree

/-! ## A function's meaning -/

/-- The cell of each parameter that is not a reference is no reference and no larger than its
argument, when no argument is a reference. -/
private theorem entryCells_passOk {tys : List Ty} {vals : List Val} {next : Nat} {en : EntryCells}
    (h : entryCells tys vals next = some en) (free : ∀ v ∈ vals, v.isRef = false) :
    ∀ (k : Nat) (ty : Ty) (p v : Val),
      tys[k]? = some ty →
        (∀ e x, ty ≠ .ref e x) →
        en.params[k]? = some p → vals[k]? = some v → p.isRef = false ∧ p.size ≤ v.size := by
  have spec := entryCells_spec h
  intro k ty p v atTy notRef atP atV
  cases ty with
  | ref e x => exact absurd rfl (notRef e x)
  | slice e elem =>
    obtain ⟨_, hs⟩ := spec.atSlice atTy atV atP
    obtain ⟨_, rfl, rfl⟩ := hs.shape
    simp [Val.isRef, Val.size]
  | _ =>
    rw [spec.atVal atTy rfl atV atP]
    exact ⟨free v (List.mem_of_getElem? atV), Nat.le_refl _⟩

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
        simp [len]
        omega),
    List.getElem?_reverse
      (by
        simp [len]
        omega),
    len] at found
  obtain ⟨ty, atTy⟩ : ∃ ty, tys[tys.length - 1 - i]? = some ty :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have notRef' : ∀ e x, ty ≠ .ref e x := fun e x isRef => by
    subst isRef
    exact notRef _ _ atTy
  obtain ⟨v, atV⟩ : ∃ v, vals[vals.length - 1 - i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [tysLen] at atTy
  have := entryCells_passOk entry free _ ty w v atTy notRef' found atV
  refine ⟨this.1, ?_⟩
  simp only [SizeLin.eval_single, Nat.one_mul, List.getD_eq_getElem?_getD, List.getElem?_map,
    tysLen, atV, Option.map_some, Option.getD_some]
  exact this.2

/-- A function's meaning is the same in an environment narrowed to its calls' bounds for arguments
none of which is a reference, because every call its body makes passes values within its site's
bounds where the narrowed environment agrees with the context's. -/
public theorem Fn.meaning_restrict (site : FnCallSite) {env' : Env} {result : CallResult}
    (agree : SitesAgree site.ctx env' site.fn.sites) (free : ∀ v ∈ site.args, v.isRef = false)
    (called : site.fn.meaning site.ctx site.args site.world = some result) :
    site.fn.meaning { site.ctx with env := env' } site.args site.world = some result := by
  simp only [Fn.meaning] at called ⊢
  split at called <;> try cases called
  rename_i en entry
  split at called <;> try cases called
  rename_i out ran
  rw [Exp.eval_restrict site.ctx env' (site.args.map Val.size) site.fn.body _ _ out
      (passFacts_hold entry free) agree ran]
  exact called

/-- The environment narrowed to a function's calls' bounds, for some of its callees, agrees with
the context's on those calls. -/
public theorem Fn.sitesAgree (ctx : Ctx) (f : Fn)
    (narrow : String → Option (List (List (Option Nat))))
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
          simp [Fn.allowed]
          exact member, within⟩
    simp [this]

end Millipede.Core
