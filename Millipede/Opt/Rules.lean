module

public import Millipede.Opt.RefSite

@[expose] public section

/-!
# The Core passes

Each pass is a local rule, an `Opt.Pass` whose laws hold at one node, applied everywhere bottom-up
by `Pass.bu`. A rule that changes a binder's scope goes through `Exp.subst`, with one of two
substitutions. `Sub.under h` removes the innermost binder, mapping it to the atom `h`, or forbidding
it when `h` is `none`, and `Sub.args as` maps a callee's parameters to the argument atoms. The
passes are the following:

* `inline` replaces a call `f(as)` whose body reads its parameters only as atoms, and so never
  writes one, by the body with the arguments substituted and then folded, when that needs no more
  frame slots than the call and the body passes `Exp.mkOk`. It replaces a call with one `&mut`
  argument and owned others by a mutable borrow of the argument's place, whose body is the
  callee's body with its parameters substituted, when that needs no more frame slots than the
  call.
* `fold` replaces `let x := v; k`, where `v` is a constant that can be evaluated now, by `k` with
  `x` replaced by the literal. It replaces an `if` on a literal by the branch taken, and a `match`
  or `case` on a literal by the arm taken with the payload substituted. A node whose substitution
  fails, because the variable is written, stays as it is.
* `dce` replaces `let x := e; k` by `k` when `x` does not occur in `k` and `e` is pure, which
  means that it calls no extern and writes nothing. The obligations of `e` are dropped, which
  `safe` allows.
* `strength` replaces the unsigned `x / 2^k` and `x % 2^k`, on words and on sizes, by `x >>> k` and
  `x &&& (2^k - 1)`, which on sizes are the word operations, because a size is a word.

## Theorem map

Each pass's laws rest on `Exp.subst_denote` and `Exp.subst_safe` of Subst.lean, with
`Sub.under_rel`, `Sub.under_inj`, `Sub.args_rel` and `Sub.args_inj` for its two substitutions.
`Exp.litVal?_denote` and `Exp.pure_world` give the laws of `fold` and `dce`, `udiv_pow2` and
`umod_pow2` with `log2?_spec` those of `strength`, and `refBody_denote` and `refBody_safe` the
borrow that `inline` makes of a call with references.

The passes are described in doc/design/compiler.md.
-/

namespace Millipede.Opt

open Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs} {varTypes : List Ty}

/-! ## Three substitutions -/

/-- Removes the innermost binder, which becomes the atom `h` where it is read and must not occur
when `h` is `none`. It is never written, and the other variables move down by one. -/
def Sub.under {s : Ty} (h : Option (Atom varTypes s)) : Sub (s :: varTypes) varTypes where
  atomOf := fun {_} m => match m with
    | .here => h
    | .there m => some (.var m)
  varOf := fun {_} m => match m with
    | .here => none
    | .there m => some m
  atomOf_var := fun m x hx => by cases m with
    | here => cases hx
    | there m => cases hx; rfl

theorem Sub.under_rel {s : Ty} {h : Option (Atom varTypes s)} {v : s.carrier} {env : Env varTypes}
    (hv : ∀ a, h = some a → a.denote env = v) : (Sub.under h).Rel (.cons v env) env := by
  intro t m a ha
  cases m with
  | here => exact hv a ha
  | there m => cases ha; rfl

theorem Sub.under_inj {s : Ty} {h : Option (Atom varTypes s)} (hh : ∀ y, h ≠ some (.var y)) :
    (Sub.under h).Inj := by
  intro t u m₁ m₂ x y h₁ h₂ he
  cases m₁ with
  | here => cases h₁
  | there m₁ =>
    cases h₁
    cases m₂ with
    | here => exact absurd h₂ (hh y)
    | there m₂ => cases h₂; simp only [Mem.idx] at he ⊢; omega

/-- The atom of argument `m`. -/
def _root_.Millipede.Args.nth : {ps : List Ty} → Args varTypes ps → {t : Ty} → Mem t ps → Atom varTypes t
  | _, .cons a _, _, .here => a
  | _, .cons _ as, _, .there m => as.nth m

theorem _root_.Millipede.Args.nth_denote {ps : List Ty} (as : Args varTypes ps) {t : Ty} (m : Mem t ps)
    (env : Env varTypes) : (as.nth m).denote env = (as.denote env).get m := by
  induction as with
  | nil => cases m
  | cons a as ih => cases m <;> simp [Args.nth, Args.denote, ih]

/-- Maps a callee's parameters to the argument atoms, none of which is written. -/
def Sub.args {ps : List Ty} (as : Args varTypes ps) : Sub ps varTypes where
  atomOf := fun m => some (as.nth m)
  varOf := fun _ => none
  atomOf_var := fun _ _ h => by cases h

theorem Sub.args_rel {ps : List Ty} (as : Args varTypes ps) (env : Env varTypes) :
    (Sub.args as).Rel (as.denote env) env := by
  intro t m a ha; cases ha; exact Args.nth_denote as m env

theorem Sub.args_inj {ps : List Ty} (as : Args varTypes ps) : (Sub.args as).Inj := by
  intro t u m₁ m₂ x y h₁; cases h₁

/-! ## Constants and purity -/

/-- The values of literal arguments. -/
def _root_.Millipede.Args.lits? : {ps : List Ty} → Args varTypes ps → Option (Env ps)
  | _, .nil => some .nil
  | _, .cons (.lit v) as => (as.lits?).map (.cons v)
  | _, .cons (.var _) _ => none

theorem _root_.Millipede.Args.lits?_denote {ps : List Ty} {as : Args varTypes ps} {vs : Env ps}
    (h : as.lits? = some vs) (env : Env varTypes) : as.denote env = vs := by
  induction as with
  | nil => cases h; rfl
  | cons a as ih =>
    cases a with
    | var => cases h
    | lit v =>
      simp only [Args.lits?, Option.map_eq_some_iff] at h
      obtain ⟨vs', h', rfl⟩ := h
      simp only [Args.denote, Atom.denote, ih h']

/-- Whether a constructor of literals of type `t` may be folded to a literal: the value may be
copied, it is at most 32 words, so a literal written at each use stays short, and the constructor
does not fill an array, which is written by a loop. -/
def mkFolds {ps : List Ty} {t : Ty} (c : Ctor ps t) : Bool :=
  !t.linear && decide (t.words ≤ 32) && match c.kind with
    | .fill => false
    | _ => true

/-- The value of a term that is a constant, which is a literal, a primitive applied to literals,
`ok` or `err` of a literal, or a constructor of literals that `mkFolds` admits. -/
def _root_.Millipede.Exp.litVal? : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Option t.carrier
  | _, _, .atom (.lit v) => some v
  | _, _, .prim p args => (args.lits?).map p.denote
  | _, _, .ok (.lit v) => some (.ok v)
  | _, _, .err (.lit v) => some (.error v)
  | _, _, .mk c args => if mkFolds c then (args.lits?).map c.build else none
  | _, _, _ => none

theorem _root_.Millipede.Exp.litVal?_denote {t : Ty} {e : Exp fnSigs varTypes t} {v : t.carrier}
    (h : e.litVal? = some v) (oracle : Oracle) (env : Env varTypes) (w : World) : e.denote oracle calleeSems env w = (v, w) := by
  cases e
  case atom a => cases a <;> simp only [Exp.litVal?, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
  case prim p args =>
    simp only [Exp.litVal?, Option.map_eq_some_iff] at h
    obtain ⟨vs, hv, rfl⟩ := h
    simp only [Exp.denote, Args.lits?_denote hv]
  case ok a => cases a <;> simp only [Exp.litVal?, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
  case err a => cases a <;> simp only [Exp.litVal?, Option.some.injEq, reduceCtorEq] at h; subst h; rfl
  case mk c args =>
    simp only [Exp.litVal?] at h
    split at h
    · obtain ⟨vs, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      simp only [Exp.denote, Args.lits?_denote hv]
    · cases h
  all_goals simp [Exp.litVal?] at h

/-- A term that calls no extern, writes nothing, so its world is unchanged, and moves no linear
value, since every value it binds, reads, builds or passes may be copied. Dropping it therefore
keeps the borrow checker's accounting. -/
def _root_.Millipede.Exp.pure : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .atom (t := t) _ => !t.linear
  | _, _, .prim _ _ => true
  | _, _, .mk (ps := ps) (t := t) _ _ => !t.linear && ps.all (!·.linear)
  | _, _, .read (t := t) _ => !t.linear
  | _, _, .let_ (s := s) e₁ e₂ => !s.linear && e₁.pure && e₂.pure
  | _, _, .ite _ e₁ e₂ => e₁.pure && e₂.pure
  | _, _, .callB (ps := ps) (r := r) _ body _ => !r.linear && ps.all (!·.linear) && body.pure
  | _, _, .case (t := t) _ _ eP eQ => !t.linear && eP.pure && eQ.pure
  | _, _, _ => false

theorem _root_.Millipede.Exp.pure_world (oracle : Oracle) {t : Ty} (e : Exp fnSigs varTypes t) (h : e.pure = true) :
    ∀ (env : Env varTypes) (w : World), (e.denote oracle calleeSems env w).2 = w := by
  induction e <;> intro env w <;> simp only [Exp.pure, Bool.and_eq_true, reduceCtorEq] at h
  case case s sp _ _ _ _ =>
    cases hs : sp.split (s.denote env) <;>
      simp only [Exp.denote, hs, Sum.elim_inl, Sum.elim_inr] <;> grind
  all_goals grind [Exp.denote]

/-! ## The rules -/

/-- The arm of a node `d` that introduces a binder whose value is the constant `v`. It is the
continuation `k` with `v` substituted, or `d` itself when the substitution fails, so that the
result never takes more steps than `d`. -/
def instOr {s t : Ty} (v : s.carrier) (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t) : Exp fnSigs varTypes t :=
  (k.subst (Sub.under (some (.lit v)))).getD d

theorem instOr_denote (oracle : Oracle) {s t : Ty} (v : s.carrier) (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) (hd : d.denote oracle calleeSems env w = k.denote oracle calleeSems (.cons v env) w) :
    (instOr v k d).denote oracle calleeSems env w = d.denote oracle calleeSems env w := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => rfl
  | some k' =>
    rw [hd]
    exact Exp.subst_denote oracle k _ _ (Sub.under_inj (by simp)) h _ _
      (Sub.under_rel (by intro a ha; cases ha; rfl)) w

theorem instOr_safe (oracle : Oracle) {s t : Ty} (v : s.carrier) (k : Exp fnSigs (s :: varTypes) t) (d : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) (hd : d.safe oracle calleeSems env w) (hs : k.safe oracle calleeSems (.cons v env) w) :
    (instOr v k d).safe oracle calleeSems env w := by
  unfold instOr
  cases h : k.subst (Sub.under (some (.lit v))) with
  | none => exact hd
  | some k' =>
    exact Exp.subst_safe oracle k _ _ (Sub.under_inj (by simp)) h _ _
      (Sub.under_rel (by intro a ha; cases ha; rfl)) w hs

/-- The `fold` rule at one node. -/
def foldRule : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .ite (.lit b) e₁ e₂ => if b then e₁ else e₂
  | _, _, .let_ e₁ e₂ => match e₁.litVal? with
    | some v => instOr v e₂ (.let_ e₁ e₂)
    | none => .let_ e₁ e₂
  | _, _, .match_ (.lit r) eE eO => match r with
    | .error e => instOr e eE (.match_ (.lit (.error e)) eE eO)
    | .ok a => instOr a eO (.match_ (.lit (.ok a)) eE eO)
  | _, _, .case (.lit v) sp eP eQ => match sp.split v with
    | .inl x => instOr x eP (.case (.lit v) sp eP eQ)
    | .inr y => instOr y eQ (.case (.lit v) sp eP eQ)
  | _, _, e => e

/-- The `fold` rule at one node as a pass. -/
def foldNode : Pass := {
  name := "fold"
  run := foldRule
  denote := fun oracle _ _ _ _ e env w => by
    unfold foldRule; split
    · rename_i b _ _; cases b <;> rfl
    · rename_i e₁ e₂
      split
      · rename_i v hv
        exact instOr_denote oracle _ _ _ env w (by simp only [Exp.denote, Exp.litVal?_denote hv])
      · rfl
    · rename_i r _ _
      cases r <;> exact instOr_denote oracle _ _ _ env w (by simp [Exp.denote, Atom.denote])
    · rename_i v sp _ _
      split <;> rename_i h <;>
        exact instOr_denote oracle _ _ _ env w (by simp [Exp.denote, Atom.denote, h])
    · rfl
  safe := fun oracle _ _ _ _ e env w hs => by
    revert hs; unfold foldRule; split
    · rename_i b _ _; cases b <;> simp [Exp.safe, Atom.denote]
    · rename_i e₁ e₂
      split
      · rename_i v hv
        intro hs
        refine instOr_safe oracle v e₂ _ env w hs ?_
        simp only [Exp.safe, Exp.litVal?_denote hv] at hs
        exact hs.2
      · exact id
    · rename_i r _ _
      cases r <;> intro hs <;>
        exact instOr_safe oracle _ _ _ env w hs (by simp_all [Exp.safe, Atom.denote])
    · rename_i v sp _ _
      split <;> rename_i h <;> intro hs <;>
        exact instOr_safe oracle _ _ _ env w hs (by simp_all [Exp.safe, Atom.denote])
    · exact id }

/-- Constant folding and propagation, with dead branches removed. It makes three sweeps, because a
constant substituted into a binder's scope is folded there by the next sweep. -/
def foldPass : Pass := (Pass.bu foldNode).iter 2

/-- `foldPass` outside the bodies of the callees named in `imports`. -/
def foldPassO (imports : List String) : Pass := (Pass.buO imports foldNode).iter 2

/-- The `dce` rule at one node. -/
def dceRule : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .let_ e₁ e₂ =>
    if e₁.pure then (e₂.subst (Sub.under none)).getD (.let_ e₁ e₂) else .let_ e₁ e₂
  | _, _, e => e

/-- The `dce` rule at one node as a pass. -/
def dceNode : Pass := {
  name := "dce"
  run := dceRule
  denote := fun oracle _ _ _ _ e env w => by
    unfold dceRule; split
    · rename_i e₁ e₂
      split
      · rename_i hp
        cases h : e₂.subst (Sub.under none) with
        | none => rfl
        | some k =>
          simp only [Option.getD_some, Exp.denote]
          rw [Exp.subst_denote oracle e₂ _ _ (Sub.under_inj (by simp)) h _ _
            (Sub.under_rel (v := (e₁.denote oracle _ env w).1) (by simp)) w]
          conv => rhs; rw [Exp.pure_world oracle e₁ hp env w]
      · rfl
    · rfl
  safe := fun oracle _ _ _ _ e env w hs => by
    revert hs; unfold dceRule; split
    · rename_i e₁ e₂
      split
      · rename_i hp
        intro hs
        cases h : e₂.subst (Sub.under none) with
        | none => exact hs
        | some k =>
          have := Exp.subst_safe oracle e₂ _ _ (Sub.under_inj (by simp)) h _ _
            (Sub.under_rel (v := (e₁.denote oracle _ env w).1) (env := env) (by simp)) _ hs.2
          rwa [Exp.pure_world oracle e₁ hp env w] at this
      · exact id
    · exact id }

/-- Dead `let` elimination. -/
def dcePass : Pass := Pass.bu dceNode

/-- Dead `let` elimination outside the bodies of the callees named in `imports`. -/
def dcePassO (imports : List String) : Pass := Pass.buO imports dceNode

/-! ## Inlining -/

/-- Every constructor in a tail position of the term, where the term's mode reaches it, has a
first argument no wider than its value, so that handing back the other components in place never
costs more than writing the whole value. -/
def _root_.Millipede.Exp.mkOk {fnSigs : List FSig} : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .mk (ps := ps) (t := t) _ _ => match ps with
    | p :: _ => decide (p.words ≤ t.words)
    | [] => true
  | _, _, .let_ _ e₂ => e₂.mkOk
  | _, _, .ite _ e₁ e₂ => e₁.mkOk && e₂.mkOk
  | _, _, .match_ _ eE eO => eE.mkOk && eO.mkOk
  | _, _, .extMut _ _ k => k.mkOk
  | _, _, .assign _ _ k => k.mkOk
  | _, _, .case _ _ eP eQ => eP.mkOk && eQ.mkOk
  | _, _, .put _ _ _ k => k.mkOk
  | _, _, .take (dflt := _) _ _ k => k.mkOk
  | _, _, .borrowShr _ _ k => k.mkOk
  | _, _, .borrowMut _ _ k => k.mkOk
  | _, _, .borrowMut2 _ _ k => k.mkOk
  | _, _, .callRefB _ _ _ _ k => k.mkOk
  | _, _, .callRef _ _ k => k.mkOk
  | _, _, .loop _ _ _ _ _ k => k.mkOk
  | _, _, _ => true

/-- The number of nodes of a term, without entering the bodies of callees. -/
def _root_.Millipede.Exp.nodes {fnSigs : List FSig} : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .let_ e₁ e₂ => 1 + e₁.nodes + e₂.nodes
  | _, _, .ite _ e₁ e₂ => 1 + e₁.nodes + e₂.nodes
  | _, _, .match_ _ eE eO => 1 + eE.nodes + eO.nodes
  | _, _, .extMut _ _ k => 1 + k.nodes
  | _, _, .assign _ _ k => 1 + k.nodes
  | _, _, .case _ _ eP eQ => 1 + eP.nodes + eQ.nodes
  | _, _, .put _ _ _ k => 1 + k.nodes
  | _, _, .take (dflt := _) _ _ k => 1 + k.nodes
  | _, _, .borrowShr _ b k => 1 + b.nodes + k.nodes
  | _, _, .borrowMut _ b k => 1 + b.nodes + k.nodes
  | _, _, .borrowMut2 _ b k => 1 + b.nodes + k.nodes
  | _, _, .callRefB _ _ _ _ k => 1 + k.nodes
  | _, _, .callRef _ _ k => 1 + k.nodes
  | _, _, .loop _ _ _ c b k => 1 + c.nodes + b.nodes + k.nodes
  | _, _, _ => 1

/-- The most nodes of an inlined body that needs more frame slots than the call's arguments and
result, so that inlining such bodies into each other stops before the code doubles many times. -/
abbrev INL_NODES : Nat := 256

/-- Whether the body `b`, inlined for a call of `body` with parameters `ps` and result `r`, is
admitted by its frame slots: it needs no more than the call's arguments and result, or no more than
the callee's frame, which the call no longer pushes, and then it has at most `INL_NODES` nodes. -/
def inlFits {fnSigs : List FSig} {varTypes ps : List Ty} {r r' : Ty} (b : Exp fnSigs varTypes r') (body : Exp fnSigs ps r) : Bool :=
  decide (b.slotWords ≤ r.words + ctxWords ps) ||
    (decide (b.slotWords ≤ calleeWords body) && decide (b.nodes ≤ INL_NODES))

/-- A borrow's place and body, of the borrowed type `t`, whose body hands back a pair of the result
`r` and the final value of the binder. -/
abbrev RefBody (fnSigs : List FSig) (varTypes : List Ty) (r : Ty) := (t : Ty) × Place varTypes t × Exp fnSigs (t :: varTypes) (.pair r t)

/-- The mutable borrow of a `RefBody` with the continuation `k`. -/
def RefBody.borrow {varTypes : List Ty} {r u : Ty} : RefBody fnSigs varTypes r → Exp fnSigs (r :: varTypes) u → Exp fnSigs varTypes u
  | ⟨_, p, b⟩, k => .borrowMut p b k

/-- The borrow that replaces a call with one `&mut` argument and owned others, when the callee's
body has its parameters substituted, its tail constructors replaced by `Exp.retail`, and
`inlFits` admits the result. -/
def refBody {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os))) (args : RArgs varTypes ps os) :
    Option (RefBody fnSigs varTypes r) :=
  args.oneMut?.bind fun om => (body.subst om.substMap).bind fun b =>
    (b.retail (congrArg (fun os => Ty.pair r (Ty.tup os)) om.hos)).bind fun b' =>
      if inlFits b' body then some ⟨om.t, om.p, b'⟩ else none

theorem refBody_denote (oracle : Oracle) {varTypes ps os : List Ty} {r u : Ty} {body : Exp fnSigs ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {rb : RefBody fnSigs varTypes r} (h : refBody body args = some rb) (n : String)
    (req : Env ps → Prop) (k : Exp fnSigs (r :: varTypes) u) (env : Env varTypes) (w : World) :
    (rb.borrow k).denote oracle calleeSems env w = (Exp.callRefB n req body args k).denote oracle calleeSems env w := by
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, hom, b, hb, b', hb', h⟩ := h
  split at h
  · cases h
    have g := args.oneMut?_good om hom
    obtain ⟨t, hos, p, substMap⟩ := om
    subst hos
    simp only [RefBody.borrow, Exp.denote]
    rw [Exp.retail_denote oracle b _ hb', Exp.subst_denote oracle body substMap b g.inj hb _ _ (g.rel env), g.back]
    rfl
  · cases h

theorem refBody_safe (oracle : Oracle) {varTypes ps os : List Ty} {r u : Ty} {body : Exp fnSigs ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {rb : RefBody fnSigs varTypes r} (h : refBody body args = some rb) (n : String)
    (req : Env ps → Prop) (k : Exp fnSigs (r :: varTypes) u) (env : Env varTypes) (w : World)
    (hs : (Exp.callRefB n req body args k).safe oracle calleeSems env w) : (rb.borrow k).safe oracle calleeSems env w := by
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, hom, b, hb, b', hb', h⟩ := h
  split at h
  · cases h
    have g := args.oneMut?_good om hom
    obtain ⟨t, hos, p, substMap⟩ := om
    subst hos
    obtain ⟨ho, hr, hbs, hk⟩ := hs
    simp only [RefBody.borrow, Exp.safe]
    rw [Exp.retail_denote oracle b _ hb', Exp.subst_denote oracle body substMap b g.inj hb _ _ (g.rel env)]
    refine ⟨g.ok env ho, Exp.retail_safe oracle b _ hb' _ _ ?_, ?_⟩
    · exact Exp.subst_safe oracle body substMap b g.inj hb _ _ (g.rel env) w (hbs _ w hr)
    · rw [g.back] at hk; simpa only [untupV, cast_eq] using hk
  · cases h

/-- The `inline` rule at one node, which gives the callee's body with the arguments substituted
and folded. It applies when the callee's name is not in `nl`, the substitution succeeds and
`inlFits` admits the result. The driver puts in `nl` the functions that another module calls and
that are not declared `inline`, so the rule crosses a module boundary only for an `inline`
function. The rule only proposes,
and the pass is kept when the program's stack and step bounds do not grow. The callee's body
must also pass `Exp.mkOk`, because the inlined body runs in the mode of the call site, where a
tail constructor may hand back its components in place, while the call runs the body in the mode
that copies its value. The pass `fold` folds the inlined body. -/
def inlineRuleWith (fold : Pass) (nl : List String) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .callB (ps := ps) (r := r) n body args =>
    if nl.contains n then .callB n body args else
    match body.subst (Sub.args args) with
    | some b =>
      let b' := fold.run b
      if inlFits b' body && body.mkOk then b'
      else .callB n body args
    | none => .callB n body args
  | _, _, .callRefB n req body args k =>
    if nl.contains n then .callRefB n req body args k else
    match refBody body args with
    | some rb => rb.borrow k
    | none => .callRefB n req body args k
  | _, _, e => e

/-- The `inline` rule at one node, with inlined bodies folded by `foldPass`. -/
def inlineRule (nl : List String) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t :=
  inlineRuleWith foldPass nl

/-- The `inline` rule at one node as a pass, where `fold` folds an inlined body. -/
def inlineNode (fold : Pass) (nl : List String) : Pass := {
  name := "inline"
  run := inlineRuleWith fold nl
  denote := fun oracle _ _ _ _ e env w => by
    unfold inlineRuleWith; split
    · rename_i args body
      split; · rfl
      cases h : body.subst (Sub.args args) with
      | none => rfl
      | some b =>
        simp only
        split
        · rw [fold.denote]; simp only [Exp.denote]
          exact Exp.subst_denote oracle body _ _ (Sub.args_inj args) h _ _ (Sub.args_rel args env) w
        · rfl
    · split; · rfl
      split
      · rename_i h; exact refBody_denote oracle h _ _ _ env w
      · rfl
    · rfl
  safe := fun oracle _ _ _ _ e env w hs => by
    revert hs; unfold inlineRuleWith; split
    · rename_i args body
      split; · exact id
      cases h : body.subst (Sub.args args) with
      | none => exact id
      | some b =>
        simp only
        split
        · intro hs; apply fold.safe
          exact Exp.subst_safe oracle body _ _ (Sub.args_inj args) h _ _ (Sub.args_rel args env) w hs
        · exact id
    · split; · exact id
      split
      · rename_i h; exact refBody_safe oracle h _ _ _ env w
      · exact id
    · exact id }

/-- Inlining, except of the callees named in `nl`. -/
def inlinePass (nl : List String) : Pass := Pass.bu (inlineNode foldPass nl)

/-- Inlining, except of the callees named in `nl`, outside the bodies of the callees named in
`imports`, whose inlined bodies are folded the same way. -/
def inlinePassO (imports nl : List String) : Pass := Pass.buO imports (inlineNode (foldPassO imports) nl)

/-! ## Strength reduction -/

theorem udiv_pow2 (x d k : UInt64) (hd : d.toNat = 2 ^ k.toNat) (hk : k.toNat < 64) :
    x / d = x >>> k := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow, hd]

theorem umod_pow2 (x d k : UInt64) (hd : d.toNat = 2 ^ k.toNat) : x % d = x &&& (d - 1) := by
  apply UInt64.toNat_inj.mp
  have h1 : (1 : UInt64) ≤ d := by
    rw [UInt64.le_iff_toNat_le]; simp [hd]; exact Nat.one_le_two_pow
  rw [UInt64.toNat_mod, UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ h1, hd]; simp

/-- The exponent `k` of a power of two `d = 2^k` with `k < 64`. -/
def log2? (d : UInt64) : Option UInt64 :=
  if d.toNat = 2 ^ d.toNat.log2 ∧ d.toNat.log2 < 64 then some (UInt64.ofNat d.toNat.log2) else none

theorem log2?_spec {d k : UInt64} (h : log2? d = some k) : d.toNat = 2 ^ k.toNat ∧ k.toNat < 64 := by
  unfold log2? at h; split at h
  · rename_i hc; cases h
    have : (UInt64.ofNat d.toNat.log2).toNat = d.toNat.log2 := by
      exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    rw [this]; exact hc
  · cases h

/-- Recognises the arguments `x, 2^k` of a word type `t` and returns `x`, `2^k` and `k`. -/
def pow2Args? {t : Ty} (ht : t.carrier = UInt64) : Args varTypes [t, t] → Option (Atom varTypes t × UInt64 × UInt64)
  | .cons x (.cons a .nil) => match a with
    | .lit d => (log2? (cast ht d)).map fun k => (x, cast ht d, k)
    | .var _ => none

theorem pow2Args?_spec {t : Ty} {ht : t.carrier = UInt64} {args : Args varTypes [t, t]} {x : Atom varTypes t}
    {d k : UInt64} (h : pow2Args? ht args = some (x, d, k)) :
    args = .cons x (.cons (.lit (cast ht.symm d)) .nil) ∧ d.toNat = 2 ^ k.toNat ∧ k.toNat < 64 := by
  rcases args with _ | ⟨x', _ | ⟨a, _ | _⟩⟩
  cases a with
  | var => cases h
  | lit d' =>
    simp only [pow2Args?, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨k', hk, h1, h2, h3⟩ := h
    subst h1 h2 h3
    exact ⟨by simp, log2?_spec hk⟩

/-- The `strength` rule on a primitive. -/
def strengthPrim : {ps : List Ty} → {r : Ty} → Prim ps r → Args varTypes ps → Exp fnSigs varTypes r
  | _, _, .udiv, args => match pow2Args? rfl args with
    | some (x, _, k) => .prim .shr (.cons x (.cons (.lit k) .nil))
    | none => .prim .udiv args
  | _, _, .umod, args => match pow2Args? rfl args with
    | some (x, d, _) => .prim .band (.cons x (.cons (.lit (d - 1)) .nil))
    | none => .prim .umod args
  | _, _, .udivNz, args => match pow2Args? rfl args with
    | some (x, _, k) => .prim .shr (.cons x (.cons (.lit k) .nil))
    | none => .prim .udivNz args
  | _, _, .umodNz, args => match pow2Args? rfl args with
    | some (x, d, _) => .prim .band (.cons x (.cons (.lit (d - 1)) .nil))
    | none => .prim .umodNz args
  | _, _, .divW, args => match pow2Args? rfl args with
    | some (x, _, k) => .prim .shrW (.cons x (.cons (.lit k) .nil))
    | none => .prim .divW args
  | _, _, .modW, args => match pow2Args? rfl args with
    | some (x, d, _) => .prim .bandW (.cons x (.cons (.lit (d - 1)) .nil))
    | none => .prim .modW args
  | _, _, p, args => .prim p args

/-- The `strength` rule at one node. -/
def strengthRule : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Exp fnSigs varTypes t
  | _, _, .prim p args => strengthPrim p args
  | _, _, e => e

/-- The `strength` rule at one node as a pass. -/
def strengthNode : Pass := {
  name := "strength"
  run := strengthRule
  denote := fun oracle _ _ _ _ e env w => by
    cases e <;> try rfl
    case prim args p =>
    cases p <;> try rfl
    all_goals
      simp only [strengthRule, strengthPrim]; split
      · rename_i x d k hk; obtain ⟨h1, hd, hk'⟩ := pow2Args?_spec hk
        subst h1
        simp only [Exp.denote, Prim.denote, Args.denote, Atom.denote, Env.get_here, Env.get_there,
          cast_eq, udiv_pow2 _ _ _ hd hk', umod_pow2 _ _ _ hd]
      · rfl
  safe := fun oracle _ _ _ _ e env w hs => by
    cases e <;> try exact hs
    case prim args p =>
    cases p <;> try exact hs
    all_goals simp only [strengthRule, strengthPrim]; split <;> trivial }

/-- Strength reduction. -/
def strengthPass : Pass := Pass.bu strengthNode

/-- Strength reduction outside the bodies of the callees named in `imports`. -/
def strengthPassO (imports : List String) : Pass := Pass.buO imports strengthNode

end Millipede.Opt
