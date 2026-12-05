module

public import Millipede.Flow.Label

@[expose] public section

/-!
# Calls checked from the callee's declared labels

A derivation of the flow judgment for a function's body, at the labels its signature declares,
serves every call of the function whose arguments have labels at most the declared ones. The
caller's derivation then cites the callee's derivation instead of containing a second one, so a
call costs the checker as much as its arguments, whatever the size of the callee.

The context label `pc` only bounds what a term may do: the extern rules ask that it be at most the
extern's sink, and the endorser rules that it be least. A derivation at `pc` therefore also holds
at any lower context label, and under any ceiling on tests that the derivation's own ceiling
respects, which is `Flows.mono`. `Flows.callAt` and `Flows.callRefAt` are the call rules with the
callee's derivation at its own context label and ceiling, and `Flows.callEAt` and
`Flows.callRefEAt` the same for an endorser. All four are derived from the rules of the judgment,
so `Flows.sound` covers them unchanged.

## Theorem map

`Flows.mono` rests on `capOk_of_capLe` and `le_join_mono`, and the four call rules
`Flows.callAt`, `Flows.callRefAt`, `Flows.callEAt` and `Flows.callRefEAt` each apply it to the
callee's derivation. The checker of Millipede/Meta/Label.lean uses the call rules.
-/

namespace Millipede.Flow

variable {L : Type} [Lat L]

/-- `capLe c' c`: every label that the ceiling `c` admits, the ceiling `c'` admits too. -/
def capLe : Option L → Option L → Bool
  | none, _ => true
  | some b', some b => Lat.le b b'
  | some _, none => false

theorem capOk_of_capLe {c' c : Option L} (h : capLe c' c = true) {ℓ : L}
    (hc : capOk c ℓ = true) : capOk c' ℓ = true := by
  cases c' with
  | none => rfl
  | some b' =>
    cases c with
    | none => simp [capLe] at h
    | some b => exact Lat.le_trans _ _ _ hc h

theorem le_join_mono {a a' ℓ : L} (h : Lat.le a' a = true) :
    Lat.le (Lat.join a' ℓ) (Lat.join a ℓ) = true :=
  Lat.join_le _ _ _ (Lat.le_trans _ _ _ h (Lat.le_join_l a ℓ)) (Lat.le_join_r a ℓ)

section
variable {pol : Policy L} {cap cap' : Option L}

/-- A derivation at the context label `pc` and the ceiling `cap` gives one at every lower context
label and under every ceiling that admits what `cap` admits. -/
theorem Flows.mono (hcap : capLe cap' cap = true) {varTypes : List Ty} {t : Ty} {pc : L}
    {Λ : LEnv L varTypes} {e : Exp [] varTypes t} {r : RL L t} (h : Flows pol cap pc Λ e r) :
    ∀ {pc' : L}, Lat.le pc' pc = true → Flows pol cap' pc' Λ e r := by
  have ok := fun {ℓ : L} (hc : capOk cap ℓ = true) => capOk_of_capLe hcap hc
  induction h with
  | atom ha => exact fun _ => .atom ha
  | let_ _ _ ih₁ ih₂ => exact fun hp => .let_ (ih₁ hp) (ih₂ hp)
  | ite ha hc _ _ hr ih₁ ih₂ =>
    exact fun hp => .ite ha (ok hc) (ih₁ (le_join_mono hp)) (ih₂ (le_join_mono hp)) hr
  | prim ha => exact fun _ => .prim ha
  | callB hl ha _ ih => exact fun hp => .callB hl ha (ih hp)
  | callE hl hb ha hs _ ih =>
    exact fun hp => .callE hl (Lat.le_trans _ _ _ hp hb) ha hs (ih hp)
  | ok ha => exact fun _ => .ok ha
  | err ha => exact fun _ => .err ha
  | match_ ha hc _ _ hr ih₁ ih₂ =>
    exact fun hp => .match_ ha (ok hc) (ih₁ (le_join_mono hp)) (ih₂ (le_join_mono hp)) hr
  | ext hi hs hpc hnr =>
    exact fun hp => .ext hi hs (Lat.le_trans _ _ _ hp hpc)
      (fun h => Lat.le_trans _ _ _ hp (hnr h))
  | extMut hi hs hpc hnr hf _ ih =>
    exact fun hp => .extMut hi hs (Lat.le_trans _ _ _ hp hpc)
      (fun h => Lat.le_trans _ _ _ hp (hnr h)) hf (ih hp)
  | mk ha => exact fun _ => .mk ha
  | mkTup ha => exact fun _ => .mkTup ha
  | mkFields ha hb => exact fun _ => .mkFields ha hb
  | mkPair ha => exact fun _ => .mkPair ha
  | read hr => exact fun _ => .read hr
  | assign ha hw _ ih => exact fun hp => .assign ha hw (ih hp)
  | case ha hc _ _ hr ih₁ ih₂ =>
    exact fun hp => .case ha (ok hc) (ih₁ (le_join_mono hp)) (ih₂ (le_join_mono hp)) hr
  | put hr hi ha hw _ ih => exact fun hp => .put hr hi ha hw (ih hp)
  | take hr hi hw _ ih => exact fun hp => .take hr hi hw (ih hp)
  | borrowShr hr _ _ ih₁ ih₂ => exact fun hp => .borrowShr hr (ih₁ hp) (ih₂ hp)
  | borrowMut hr _ hw _ ih₁ ih₂ => exact fun hp => .borrowMut hr (ih₁ hp) hw (ih₂ hp)
  | borrowMut2 hr hle _ hw _ ih₁ ih₂ => exact fun hp => .borrowMut2 hr hle (ih₁ hp) hw (ih₂ hp)
  | callRefB hl ha _ hw _ ih₁ ih₂ => exact fun hp => .callRefB hl ha (ih₁ hp) hw (ih₂ hp)
  | callRefE hl hb ha hs _ hw _ ih₁ ih₂ =>
    exact fun hp => .callRefE hl (Lat.le_trans _ _ _ hp hb) ha hs (ih₁ hp) hw (ih₂ hp)
  | guard hc => exact fun _ => .guard hc
  | loop hi hcr hle hcw hc _ _ hra hrc _ ihc ihb ihk =>
    exact fun hp => .loop hi hcr hle hcw (ok hc) (ihc (le_join_mono hp)) (ihb (le_join_mono hp))
      hra hrc (ihk hp)
  | sub _ hr ih => exact fun hp => .sub (ih hp) hr

/-- The call of a function that is not an endorser, from a derivation of its body at the labels
`Λg` of its parameters, the context label `pcg` and the ceiling `capg`. The arguments must have
labels at most `Λg`, the caller's context label must be at most `pcg`, and the caller's ceiling
must admit what `capg` admits. -/
theorem Flows.callAt {varTypes ps : List Ty} {t : Ty} {pc pcg : L} {capg : Option L} {Λ : LEnv L varTypes}
    {name : String} {body : Exp [] ps t} {args : Args varTypes ps} {Λg : LEnv L ps} {r : RL L t}
    (hl : pol.find name = none) (ha : ArgsEnv Λ args Λg)
    (hg : Flows pol capg pcg Λg body r) (hpc : Lat.le pc pcg = true)
    (hcap : capLe cap capg = true) : Flows pol cap pc Λ (.callB name body args) r :=
  .callB hl ha (hg.mono hcap hpc)

/-- The call of a function with `&` or `&mut` parameters that is not an endorser, from a
derivation of its body at the labels `Λg` of its parameters, the context label `pcg` and the
ceiling `capg`. The values it hands back are written to the `&mut` arguments with the labels `ro`
that the callee's derivation gives them. -/
theorem Flows.callRefAt {varTypes ps os : List Ty} {t u : Ty} {pc pcg : L} {capg : Option L}
    {Λ Λ' : LEnv L varTypes} {name : String} {req : Env ps → Prop} {body : Exp [] ps (.pair t (.tup os))}
    {args : RArgs varTypes ps os} {k : Exp [] (t :: varTypes) u} {Λg : LEnv L ps} {rr : RL L t}
    {ro : RL L (Ty.tup os)} {r : RL L u}
    (hl : pol.find name = none) (ha : RArgsEnv Λ args Λg)
    (hg : Flows pol capg pcg Λg body (.pair rr ro)) (hpc : Lat.le pc pcg = true)
    (hcap : capLe cap capg = true) (hw : RArgsWB Λ args ro Λ')
    (hk : Flows pol cap pc (.cons rr Λ') k r) :
    Flows pol cap pc Λ (.callRefB name req body args k) r :=
  .callRefB hl ha (hg.mono hcap hpc) hw hk

/-- The call of an endorser, from a derivation of its body at the labels `Λg` of its parameters,
which must lie within the endorsement's bound on arguments. -/
theorem Flows.callEAt {varTypes ps : List Ty} {t : Ty} {pc pcg : L} {capg : Option L} {Λ : LEnv L varTypes}
    {name : String} {body : Exp [] ps t} {args : Args varTypes ps} {Λg : LEnv L ps} {r : RL L t}
    {en : Endorsement L} (hl : pol.find name = some en) (hb : Lat.le pc Lat.bot = true)
    (ha : ArgsEnv Λ args Λg) (hs : Λg.AtMost en.src) (hg : Flows pol capg pcg Λg body r)
    (hpc : Lat.le pc pcg = true) (hcap : capLe cap capg = true) :
    Flows pol cap pc Λ (.callB name body args) (.whole en.dst) :=
  .callE hl hb ha hs (hg.mono hcap hpc)

/-- The call of an endorser with `&` or `&mut` parameters, from a derivation of its body at the
labels `Λg` of its parameters, which must lie within the endorsement's bound on arguments. -/
theorem Flows.callRefEAt {varTypes ps os : List Ty} {t u : Ty} {pc pcg : L} {capg : Option L}
    {Λ Λ' : LEnv L varTypes} {name : String} {req : Env ps → Prop} {body : Exp [] ps (.pair t (.tup os))}
    {args : RArgs varTypes ps os} {k : Exp [] (t :: varTypes) u} {Λg : LEnv L ps} {rb : RL L (.pair t (.tup os))}
    {en : Endorsement L} {r : RL L u} (hl : pol.find name = some en)
    (hb : Lat.le pc Lat.bot = true) (ha : RArgsEnv Λ args Λg) (hs : Λg.AtMost en.src)
    (hg : Flows pol capg pcg Λg body rb) (hpc : Lat.le pc pcg = true)
    (hcap : capLe cap capg = true) (hw : RArgsWB Λ args (.whole en.dst) Λ')
    (hk : Flows pol cap pc (.cons (.whole en.dst) Λ') k r) :
    Flows pol cap pc Λ (.callRefB name req body args k) r :=
  .callRefE hl hb ha hs (hg.mono hcap hpc) hw hk

end

end Millipede.Flow
