module

public import Millipede.Opt.TabPass

@[expose] public section

/-!
# Inlining over a table

`inline` replaces a call by the callee's body with the arguments substituted and folded by the
three sweeps of `fold`, which enter the bodies of the callees inside it. A callee `g` called inside
an inlined body therefore carries `F3 (I g)` there, where `I g` is `g`'s body after `inline` and
`F3` is `foldPass.run`, while a call of `g` elsewhere carries `I g`. The inlined program has two
bodies under one name, and its table is not one function per name.

The `fold` pass that follows `inline` in every round rewrites both to `F3 (I g)` when that body is
stable under a further sweep of `fold`, so after `fold` the program is again in a table, `T1`,
whose function of each name is `F3 (I g)`. This file computes the inlined program's bounds, which
the resource guard of `inline` compares, and the program after `fold`, with each function of the
table visited once.

A call site of the inlined program is good when its body, folded by `F3`, is the function of its
name in `T1`. `inline` keeps a call of `g` with body `I g`, which is good by definition, and an
inlined body has the call sites of the callee's body folded by `F3`, which are good when the
callee's are and `T1` is stable at their names.

## Theorem map

`inline_bu_repl` and `inline_bu_repl'` say that `inline`'s rewrite of a term is the rewrite of
its call sites by the memo, through `inlineRule_call` and `inlineRule_callRef` at one site.
`Exp.costN_eq` and `Exp.stackN_eq` compute the inlined program's step bounds and stack measure
`Exp.ownStackBytes` from the memo, and
`T1_get?`, `stab_F3` and `f3Fixed_F3` describe the table `T1` that `fold` leaves. TabOpt.lean cites
them.
-/

namespace Millipede.Opt

open Millipede

-- the callees that `inline` leaves called
variable {nl : List String}

/-! ## The three sweeps of `fold` split at the call sites -/

/-- The three sweeps of `fold` without entering the bodies of callees. -/
def foldNC {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t) : Exp [] varTypes t :=
  ((x.buNC foldRule).buNC foldRule).buNC foldRule

/-- The three sweeps of `fold` on a callee's body. -/
abbrev F3 : BodyMap := fun b => foldPass.run b

theorem foldNC_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t) :
    foldNC (x.mapCalls g) = (foldNC x).mapCalls g := by
  simp only [foldNC, Exp.buNC_mapCalls g (foldRule_mapCalls g)]

theorem fold_bu_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (y : Exp [] varTypes t) :
    (y.mapCalls g).bu foldRule = (y.buNC foldRule).mapCalls (fun b => (g b).bu foldRule) := by
  rw [Exp.bu_eq_of foldRule foldRule (fun _ => True) foldRule_keeps
      (fun x _ => foldRule_mapCalls _ x) _ (fun _ _ => trivial),
    Exp.buNC_mapCalls g (foldRule_mapCalls g), Exp.mapCalls_mapCalls]

theorem foldPass_run_eq {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t) :
    foldPass.run x = (foldNC x).mapCalls F3 := by
  have h1 : x.bu foldRule = (x.buNC foldRule).mapCalls (fun b => b.bu foldRule) := by
    have := fold_bu_mapCalls (fun b => b) x
    rwa [Exp.mapCalls_self] at this
  show ((x.bu foldRule).bu foldRule).bu foldRule = _
  rw [h1, fold_bu_mapCalls, fold_bu_mapCalls]
  rfl

theorem slotWords_foldNC_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t) :
    (foldNC (x.mapCalls g)).slotWords = (foldNC x).slotWords := by
  rw [foldNC_mapCalls, Exp.slotWords_mapCalls]

theorem _root_.Millipede.Exp.nodes_mapCalls (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    (e.mapCalls g).nodes = e.nodes := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.nodes, *]

/-! ## `inline` at a call site -/

variable (nl) in
/-- The body inlined at a call site, computed from the callee's body after `inline` with its call
sites folded by `F3`, or `none` when the call is kept. -/
def inlRegion (n : String) {varTypes ps : List Ty} {r : Ty} (bj : Exp [] ps r) (args : Args varTypes ps) :
    Option (Exp [] varTypes r) :=
  if nl.contains n then none else
  match bj.subst (Sub.args args) with
  | some b =>
    let x := foldNC b
    if inlFits x bj && bj.mkOk then some x
    else none
  | none => none

theorem inlineRule_call {varTypes ps : List Ty} {r : Ty} (n : String) (B : Exp [] ps r) (args : Args varTypes ps) :
    (inlineRule nl) (.callB n B args) = (inlRegion nl n (B.mapCalls F3) args).getD (.callB n B args) := by
  simp only [inlineRule, inlineRuleWith, inlRegion, Exp.subst_mapCalls]
  by_cases hn : nl.contains n
  · rw [if_pos hn, if_pos hn]; rfl
  rw [if_neg hn, if_neg hn]
  cases B.subst (Sub.args args) with
  | none => rfl
  | some b =>
    simp only [Option.map_some, foldPass_run_eq, slotWords_foldNC_mapCalls, Exp.slotWords_mapCalls,
      Exp.mkOk_mapCalls, inlFits, calleeWords, Exp.nodes_mapCalls]
    split <;> simp_all [foldNC_mapCalls, Exp.nodes_mapCalls] <;> split <;> simp_all

/-- An inlined body is the call site's arguments substituted into the callee's body and folded, so
its call sites are those of the callee's body with their bodies folded by `F3`. -/
theorem inlRegion_calls {n : String} {varTypes ps : List Ty} {r : Ty} (B : Exp [] ps r) (args : Args varTypes ps)
    {x : Exp [] varTypes r} (h : inlRegion nl n (B.mapCalls F3) args = some x) :
    ∀ f ∈ x.calls, ∃ g ∈ B.calls, f = g.map F3 := by
  simp only [inlRegion, Exp.subst_mapCalls] at h
  split at h; · cases h
  cases hb : B.subst (Sub.args args) with
  | none => simp [hb] at h
  | some b =>
    simp only [hb, Option.map_some] at h
    split at h
    · cases h
      intro f hf
      rw [foldNC_mapCalls, Exp.calls_mapCalls, List.mem_map] at hf
      obtain ⟨g, hg, rfl⟩ := hf
      have hk : KeepsCalls (fun x => foldRule x) := foldRule_keeps
      have := Exp.calls_buNC hk _ g (Exp.calls_buNC hk _ g (Exp.calls_buNC hk _ g hg))
      exact ⟨g, by rwa [Exp.calls_subst _ _ hb] at this, rfl⟩
    · cases h

/-- A term whose call sites `F3` leaves as they are. -/
theorem mapCalls_F3_self {varTypes : List Ty} {r : Ty} {x : Exp [] varTypes r}
    (hs : ∀ f ∈ x.calls, f.map F3 = f) :
    x.mapCalls F3 = x := by
  rw [Exp.mapCalls_congr x (g₂ := fun b => b) fun f hf => by rw [hs f hf]; rfl, Exp.mapCalls_self]

/-! ## `inline` at a call with references -/

theorem _root_.Millipede.Exp.retail_mapCalls (g : BodyMap) {r m : Ty} {varTypes : List Ty} {t : Ty}
    (e : Exp [] varTypes t) : ∀ (h : t = .pair r (.tup [m])),
      (e.mapCalls g).retail h = (e.retail h).map (·.mapCalls g) := by
  induction e
  fmem_nil
  all_goals intro h
  all_goals simp only [Exp.mapCalls, Exp.retail, *, Option.map_map,
    Option.map_bind, Option.bind_map, Function.comp_def]
  all_goals try rfl
  case mk => split <;> rfl

theorem _root_.Millipede.Exp.retail_calls {r m : Ty} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ (h : t = .pair r (.tup [m])) {e' : Exp [] varTypes (.pair r m)}, e.retail h = some e' →
      e'.calls = e.calls := by
  induction e <;> intro h e' he <;> simp only [Exp.retail, Option.map_eq_some_iff,
    Option.bind_eq_some_iff] at he
  case mk => split at he <;> cases he; rfl
  all_goals first
    | (cases he; done)
    | (obtain ⟨k', hk, rfl⟩ := he; simp only [Exp.calls, *]; done)
    | (obtain ⟨a, ha, b, hb, rfl⟩ := he; simp only [Exp.calls, *]; done)
    | (obtain ⟨k', hk, rfl⟩ := he; grind [Exp.calls])

/-- A `RefBody` with its call sites rebuilt by `g`. -/
def RefBody.mapCalls (g : BodyMap) {varTypes : List Ty} {r : Ty} : RefBody [] varTypes r → RefBody [] varTypes r
  | ⟨t, p, b⟩ => ⟨t, p, b.mapCalls g⟩

theorem inlFits_mapCalls (g : BodyMap) {varTypes ps : List Ty} {r r' : Ty} (b : Exp [] varTypes r')
    (body : Exp [] ps r) : inlFits (b.mapCalls g) (body.mapCalls g) = inlFits b body := by
  simp only [inlFits, Exp.slotWords_mapCalls, Exp.nodes_mapCalls, calleeWords]; rfl

theorem refBody_mapCalls (g : BodyMap) {varTypes ps os : List Ty} {r : Ty}
    (B : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) :
    refBody (B.mapCalls g) args = (refBody B args).map (RefBody.mapCalls g) := by
  simp only [refBody, Exp.subst_mapCalls, Option.map_bind, Option.bind_map, Function.comp_def,
    Exp.retail_mapCalls, inlFits_mapCalls]
  congr 1; funext om; congr 1; funext b; congr 1; funext b'
  split <;> rfl

theorem refBody_calls {varTypes ps os : List Ty} {r : Ty} {B : Exp [] ps (.pair r (.tup os))}
    {args : RArgs varTypes ps os} {rb : RefBody [] varTypes r} (h : refBody B args = some rb) :
    rb.2.2.calls = B.calls := by
  simp only [refBody, Option.bind_eq_some_iff] at h
  obtain ⟨om, -, b, hb, b', hb', h⟩ := h
  split at h
  · cases h; rw [Exp.retail_calls _ _ hb', Exp.calls_subst _ _ hb]
  · cases h

variable (nl) in
/-- `inline` at a call with references, with the call sites of the result rebuilt by `g`, given
the continuation with its call sites rebuilt. -/
def refSite (g : BodyMap) {varTypes ps os : List Ty} {r u : Ty} (n : String) (req : Env ps → Prop)
    (B : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os) (k : Exp [] (r :: varTypes) u) : Exp [] varTypes u :=
  if nl.contains n then .callRefB n req (g B) args k else
  match refBody (B.mapCalls g) args with
  | some rb => rb.borrow k
  | none => .callRefB n req (g B) args k

theorem inlineRule_callRef (fold : Pass) (g : BodyMap) {varTypes ps os : List Ty} {r u : Ty} (n : String)
    (req : Env ps → Prop) (B : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (K : Exp [] (r :: varTypes) u) :
    ((inlineRuleWith fold nl) (.callRefB n req B args K)).mapCalls g = refSite nl g n req B args (K.mapCalls g) := by
  simp only [inlineRuleWith, refSite, refBody_mapCalls]
  by_cases hn : nl.contains n
  · rw [if_pos hn, if_pos hn]; rfl
  rw [if_neg hn, if_neg hn]
  cases refBody B args with
  | none => rfl
  | some rb => obtain ⟨_, _, _⟩ := rb; rfl

/-- The region of a call with references: the borrow's body has the call sites of the callee's
body. -/
theorem RefBody.borrow_calls {varTypes : List Ty} {r u : Ty} (rb : RefBody [] varTypes r) (k : Exp [] (r :: varTypes) u) :
    (rb.borrow k).calls = rb.2.2.calls ++ k.calls := by
  obtain ⟨_, _, _⟩ := rb; rfl

/-- `bu inline` rebuilt at the call sites. -/
theorem inline_bu_repl {varTypes : List Ty} {t : Ty} (g : BodyMap) (e : Exp [] varTypes t) :
    (e.bu (inlineRule nl)).mapCalls g = e.replCalls
      (fun n b args => ((inlineRule nl) (.callB n (b.bu (inlineRule nl)) args)).mapCalls g)
      (fun n req b args k => refSite nl g n req (b.bu (inlineRule nl)) args k) := by
  simp only [inlineRule]
  induction e
  fmem_nil
  all_goals simp only [Exp.bu, Exp.replCalls]
  all_goals first | rfl | simp only [inlineRule_callRef, *] | simp only [inlineRuleWith, Exp.mapCalls, *]

theorem inline_bu_repl' {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.bu (inlineRule nl) = e.replCalls (fun n b args => (inlineRule nl) (.callB n (b.bu (inlineRule nl)) args))
      (fun n req b args k => refSite nl (fun b => b) n req (b.bu (inlineRule nl)) args k) := by
  have := inline_bu_repl (nl := nl) (fun b => b) e
  simp only [Exp.mapCalls_self] at this
  exact this

/-! ## Bounds that read each callee's bound from its call site -/

/-- `Exp.cost` with the step bound of each callee's body in mode `Hb.of b` given by `C`. -/
def _root_.Millipede.Exp.costN (costModel : CostModel) (C : FnDef → Bool → Nat) :
    {varTypes : List Ty} → {t : Ty} → Hb → Exp [] varTypes t → Nat
  | _, _, hb, .let_ e₁ e₂ => costModel.let_ + e₁.costN costModel C .copy + e₂.costN costModel C hb.up
  | _, _, hb, .ite _ e₁ e₂ => costModel.ite + max (e₁.costN costModel C hb) (e₂.costN costModel C hb)
  | _, _, _, .callB (ps := ps) (r := r) n body _ =>
    costModel.call + (ctxWords ps + r.words) * costModel.word + C ⟨n, ps, r, body⟩ false
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    costModel.match_ + (Ty.result ε α).words * costModel.word + max (eE.costN costModel C hb.up) (eO.costN costModel C hb.up)
  | _, _, hb, .extMut _ args k => costModel.ext + args.cost costModel + k.costN costModel C hb.up
  | _, _, hb, .assign (t := t) p _ k =>
    costModel.mem + p.depth * costModel.place + t.words * costModel.word + k.costN costModel C hb
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    costModel.match_ + t.words * costModel.word + max (eP.costN costModel C hb.up) (eQ.costN costModel C hb.up)
  | _, _, hb, .put (t := t) p _ _ k =>
    costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + k.costN costModel C hb
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + k.costN costModel C hb.up
  | _, _, hb, .borrowShr p body k =>
    costModel.ref + p.depth * costModel.place + body.costN costModel C .copy + k.costN costModel C hb.up
  | _, _, hb, .borrowMut p body k =>
    costModel.ref + p.depth * costModel.place + body.costN costModel C .split + k.costN costModel C hb.up
  | _, _, hb, .borrowMut2 p body k =>
    costModel.ref + p.depth * costModel.place + body.costN costModel C .split + k.costN costModel C hb.up
  | _, _, hb, .callRefB (ps := ps) (os := os) (r := r) n _ body args k =>
    costModel.call + args.cost costModel + C ⟨n, ps, .pair r (.tup os), body⟩ (!os.isEmpty) + k.costN costModel C hb.up
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    costModel.loop + s.words * costModel.word +
      n * (costModel.iter + s.words * costModel.word + c.costN costModel C .copy + body.costN costModel C (Hb.of !ts.isEmpty)) +
      k.costN costModel C hb.up
  | _, _, hb, e => e.cost costModel .nil hb

theorem _root_.Millipede.Exp.costN_eq (costModel : CostModel) (C : FnDef → Bool → Nat) {varTypes : List Ty}
    {t : Ty} (e : Exp [] varTypes t) (h : ∀ f ∈ e.calls, ∀ b, C f b = f.body.cost costModel .nil (Hb.of b)) :
    ∀ hb, e.costN costModel C hb = e.cost costModel .nil hb := by
  induction e
  fmem_nil
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at h
  all_goals intro hb
  all_goals simp only [Exp.costN, Exp.cost]
  case callB => rw [h _ rfl]; rfl
  case callRefB n req b args k _ ihk => rw [h _ (.inl rfl), ihk fun f hf => h f (.inr hf)]
  all_goals grind

/-- What a call site of a function adds to the stack, split so that the site's own charge can be
computed from it: the callee's frame with the stack of its own calls, and the bytes of its own data.
This is data the memo of `inline` stores for each function. -/
structure SiteCharge where
  /-- the callee's frame and the stack of the calls inside its body -/
  frameCalls : Nat
  /-- the bytes of the callee body's own data -/
  data : Nat

/-- The stack a call site of function `g` adds, before the site's block is rounded. -/
def siteStack (frameModel : FrameModel) (g : FnDef) : SiteCharge :=
  ⟨frameModel.frame (frameWords (calleeWords g.body)) + g.body.ownStackBytes frameModel, g.body.ownData⟩

/-- The stack of a plain call site whose callee has charge `c`, as `Exp.ownStackBytes` counts it:
the callee's block holds a word per parameter, the result's address, the result and the callee's
own data, rounded up to whole words. -/
def SiteCharge.atCallB (c : SiteCharge) (params resultSize : Nat) : Nat :=
  c.frameCalls + 8 * ((8 * params + 8 + resultSize + c.data + 7) / 8)

/-- The stack of a reference call site whose callee has charge `c`, as `Exp.ownStackBytes` counts
it: the callee's block holds a pointer word per owned and two per reference parameter, a saved word, the result and the callee's own data, rounded up to
whole words. -/
def SiteCharge.atCallRefB (c : SiteCharge) (argBytes resultSize : Nat) : Nat :=
  c.frameCalls + 8 * ((argBytes + 8 + resultSize + c.data + 7) / 8)

/-- `Exp.ownStackBytes` with the charge of each call site's callee given by `S`. -/
def _root_.Millipede.Exp.stackN (frameModel : FrameModel) (S : FnDef → SiteCharge) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .let_ e₁ e₂ => max (e₁.stackN frameModel S) (e₂.stackN frameModel S)
  | _, _, .ite _ e₁ e₂ => max (e₁.stackN frameModel S) (e₂.stackN frameModel S)
  | _, _, .callB (ps := ps) (r := r) n body _ => (S ⟨n, ps, r, body⟩).atCallB ps.length r.size
  | _, _, .match_ _ eE eO => max (eE.stackN frameModel S) (eO.stackN frameModel S)
  | _, _, .extMut sig _ k => max sig.cStack (k.stackN frameModel S)
  | _, _, .assign _ _ k => k.stackN frameModel S
  | _, _, .case _ _ eP eQ => max (eP.stackN frameModel S) (eQ.stackN frameModel S)
  | _, _, .put _ _ _ k => k.stackN frameModel S
  | _, _, .take (dflt := _) _ _ k => k.stackN frameModel S
  | _, _, .borrowShr _ body k => max (body.stackN frameModel S) (k.stackN frameModel S)
  | _, _, .borrowMut _ body k => max (body.stackN frameModel S) (k.stackN frameModel S)
  | _, _, .borrowMut2 _ body k => max (body.stackN frameModel S) (k.stackN frameModel S)
  | _, _, .callRefB (ps := ps) (os := os) (r := r) n _ body args k =>
    max ((S ⟨n, ps, .pair r (.tup os), body⟩).atCallRefB args.ptrBytes r.size) (k.stackN frameModel S)
  | _, _, .loop _ _ _ c body k => max (max (c.stackN frameModel S) (body.stackN frameModel S)) (k.stackN frameModel S)
  | _, _, e => e.ownStackBytes frameModel

theorem _root_.Millipede.Exp.stackN_eq (frameModel : FrameModel) (S : FnDef → SiteCharge) {varTypes : List Ty}
    {t : Ty} (e : Exp [] varTypes t) (h : ∀ f ∈ e.calls, S f = siteStack frameModel f) :
    e.stackN frameModel S = e.ownStackBytes frameModel := by
  induction e
  fmem_nil
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at h
  all_goals simp only [Exp.stackN, Exp.ownStackBytes]
  case callB => rw [h _ rfl]; simp only [SiteCharge.atCallB, siteStack]; omega
  case callRefB n req b args k _ ihk =>
    rw [h _ (.inl rfl), ihk fun f hf => h f (.inr hf)]; simp only [SiteCharge.atCallRefB, siteStack]; omega
  all_goals grind

/-! ## Terms that `fold` leaves as they are -/

/-- Whether an atom is a literal. -/
def _root_.Millipede.Atom.isLit {varTypes : List Ty} {t : Ty} : Atom varTypes t → Bool
  | .lit _ => true
  | .var _ => false

/-- No node of the term outside callee bodies is one that `foldRule` rewrites. -/
def _root_.Millipede.Exp.foldInert : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.litVal?.isNone && e₁.foldInert && e₂.foldInert
  | _, _, .ite c e₁ e₂ => !c.isLit && e₁.foldInert && e₂.foldInert
  | _, _, .match_ s eE eO => !s.isLit && eE.foldInert && eO.foldInert
  | _, _, .extMut _ _ k => k.foldInert
  | _, _, .assign _ _ k => k.foldInert
  | _, _, .case s _ eP eQ => !s.isLit && eP.foldInert && eQ.foldInert
  | _, _, .put _ _ _ k => k.foldInert
  | _, _, .take (dflt := _) _ _ k => k.foldInert
  | _, _, .borrowShr _ body k => body.foldInert && k.foldInert
  | _, _, .borrowMut _ body k => body.foldInert && k.foldInert
  | _, _, .borrowMut2 _ body k => body.foldInert && k.foldInert
  | _, _, .callRefB _ _ _ _ k => k.foldInert
  | _, _, .loop _ _ _ c body k => c.foldInert && body.foldInert && k.foldInert
  | _, _, _ => true

theorem _root_.Millipede.Exp.buNC_fold_inert {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t)
    (h : e.foldInert = true) : e.buNC foldRule = e := by
  induction e
  fmem_nil
  all_goals simp only [Exp.foldInert, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  all_goals simp only [Exp.buNC]
  case let_ e₁ e₂ ih₁ ih₂ => rw [ih₁ h.1.2, ih₂ h.2]; simp only [foldRule, h.1.1]
  case ite c e₁ e₂ ih₁ ih₂ =>
    rw [ih₁ h.1.2, ih₂ h.2]; cases c with
    | var => rfl
    | lit => simp [Atom.isLit] at h
  case match_ s eE eO ih₁ ih₂ =>
    rw [ih₁ h.1.2, ih₂ h.2]; cases s with
    | var => rfl
    | lit => simp [Atom.isLit] at h
  case case s sp eP eQ ih₁ ih₂ =>
    rw [ih₁ h.1.2, ih₂ h.2]; cases s with
    | var => rfl
    | lit => simp [Atom.isLit] at h
  all_goals simp_all <;> rfl

/-! ## The memo of `inline` -/

variable (nl) in
/-- A callee's body after `inline`. -/
abbrev BI : BodyMap := fun b => b.bu (inlineRule nl)

variable (nl) in
/-- The table after `inline` and `fold`. -/
def T1 (T : FnTable) : FnTable := T.mapDefs (fun b => F3 ((BI nl) b))

theorem T1_get? {T : FnTable} {n : String} {f : FnDef} (h : T.get? n = some f) :
    (T1 nl T).get? n = some (f.map fun b => F3 ((BI nl) b)) := by
  rw [T1, FnTable.get?_mapDefs, h]; rfl

theorem T1_get?_inv {T : FnTable} {g : FnDef} (h : (T1 nl T).get? g.name = some g) :
    ∃ f, T.get? g.name = some f ∧ g = f.map fun b => F3 ((BI nl) b) := by
  rw [T1, FnTable.get?_mapDefs, Option.map_eq_some_iff] at h
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f, hf, rfl⟩

/-- The bound of mode `split` when the flag is set and of mode `copy` otherwise. -/
def pick (c : Nat × Nat) (b : Bool) : Nat := if b then c.2 else c.1

/-- What the memo of `inline` holds for a function `f`: its body after `inline` with the call sites
folded by `F3`, its body after `inline` and `F3`, whether the call sites of its body after `inline`
are good, whether its body after `F3` is stable under `fold`, and the step bounds and stack charges of its
body after `inline`, before and after `F3`. This is data the memo stores, and `IV.Rel` states
what each field is. -/
structure IV where
  /-- the body after `inline`, with its call sites folded by `F3` -/
  inlFolded : FnDef
  /-- the body after `inline` and `F3` -/
  inlF3 : FnDef
  /-- whether the call sites of the body after `inline` and folding are good -/
  ok : Bool
  /-- whether the body after `inline` and `F3` is stable under `fold` -/
  stable : Bool
  /-- the step bounds of the body after `inline`, for the two modes -/
  inlCost : Nat × Nat
  /-- the step bounds of the body after `inline` and `F3`, for the two modes -/
  inlF3Cost : Nat × Nat
  /-- the stack charge of the function after `inline` -/
  inlStack : SiteCharge
  /-- the stack charge of the function after `inline` and `F3` -/
  inlF3Stack : SiteCharge
  /-- the function after `inline` -/
  inlDef : FnDef
  /-- whether the call sites of the body after `inline` are in the inlined table -/
  inlInT : Bool
  /-- whether `F3` leaves the body after `inline` unchanged -/
  f3Fixed : Bool

variable (nl) in
/-- The memo entry `v` of `inline` is right for function `f`: each field of `v` is what `IV` says it
is. This is proof-only evidence, with one field per field of `IV`. -/
structure IV.Rel (costModel : CostModel) (frameModel : FrameModel) (T : FnTable) (f : FnDef) (v : IV) : Prop where
  inlFolded : v.inlFolded = f.map (fun b => ((BI nl) b).mapCalls F3)
  inlF3 : v.inlF3 = f.map (fun b => F3 ((BI nl) b))
  ok : v.ok = true → (((BI nl) f.body).mapCalls F3).InT (T1 nl T)
  stable : v.stable = true → (F3 ((BI nl) f.body)).bu foldRule = F3 ((BI nl) f.body)
  inlCost : ∀ b, pick v.inlCost b = ((BI nl) f.body).cost costModel .nil (Hb.of b)
  inlF3Cost : ∀ b, pick v.inlF3Cost b = (F3 ((BI nl) f.body)).cost costModel .nil (Hb.of b)
  inlStack : v.inlStack = siteStack frameModel (f.map (BI nl))
  inlF3Stack : v.inlF3Stack = siteStack frameModel (f.map fun b => F3 ((BI nl) b))
  inlDef : v.inlDef = f.map (BI nl)
  inlInT : v.inlInT = true → ((BI nl) f.body).InT (T.mapDefs (BI nl))
  f3Fixed : v.f3Fixed = true → F3 ((BI nl) f.body) = (BI nl) f.body

variable (nl) in
/-- A sound lookup of the memo of `inline`. This is a mix: `look` is data and `sound` a proof. -/
structure ILook (costModel : CostModel) (frameModel : FrameModel) (T : FnTable) where
  /-- the memo entry of a function, by name -/
  look : String → Option IV
  /-- every entry the lookup returns is right -/
  sound : Memo.LookSound T (IV.Rel nl costModel frameModel T) look

namespace ILook

variable {costModel : CostModel} {frameModel : FrameModel} {T : FnTable} (L : ILook nl costModel frameModel T)

/-- The body after `inline` of a function of the table, with its call sites folded by `F3`. -/
def inlFolded {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : Exp [] ps r // x = ((BI nl) b).mapCalls F3} :=
  Memo.body (·.inlFolded) (fun b => ((BI nl) b).mapCalls F3) (fun _ _ h => h.inlFolded) L.look L.sound n b h

/-- The body after `inline` and `F3` of a function of the table. -/
def inlF3 {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : Exp [] ps r // x = F3 ((BI nl) b)} :=
  Memo.body (·.inlF3) (fun b => F3 ((BI nl) b)) (fun _ _ h => h.inlF3) L.look L.sound n b h

/-- The step bound of a function of `T1`. -/
def inlF3Cost (g : FnDef) (b : Bool) : Nat :=
  match L.look g.name with
  | some v => pick v.inlF3Cost b
  | none => g.body.cost costModel .nil (Hb.of b)

theorem inlF3Cost_eq {g : FnDef} (hg : (T1 nl T).get? g.name = some g) (b : Bool) :
    L.inlF3Cost g b = g.body.cost costModel .nil (Hb.of b) := by
  obtain ⟨f, hf, rfl⟩ := T1_get?_inv hg
  unfold inlF3Cost
  split
  · rename_i v hv; exact (L.sound _ v hv f hf).inlF3Cost b
  · rfl

/-- The stack charge of a call site of a function of `T1`. -/
def inlF3Stack (g : FnDef) : SiteCharge :=
  match L.look g.name with
  | some v => v.inlF3Stack
  | none => siteStack frameModel g

theorem inlF3Stack_eq {g : FnDef} (hg : (T1 nl T).get? g.name = some g) : L.inlF3Stack g = siteStack frameModel g := by
  obtain ⟨f, hf, rfl⟩ := T1_get?_inv hg
  unfold inlF3Stack
  split
  · rename_i v hv; exact (L.sound _ v hv f hf).inlF3Stack
  · rfl

/-- Whether the function of name `n` in `T1` is stable under `fold`. -/
def stab (n : String) : Bool := (L.look n).any (·.stable)

theorem stab_eq {g : FnDef} (hg : (T1 nl T).get? g.name = some g) (hs : L.stab g.name = true) :
    g.map (fun b => b.bu foldRule) = g := by
  obtain ⟨f, hf, rfl⟩ := T1_get?_inv hg
  unfold stab at hs
  cases hv : L.look f.name with
  | none => simp [FnDef.map_name, hv] at hs
  | some v =>
    simp only [FnDef.map_name, hv, Option.any_some] at hs
    simp only [FnDef.map, (L.sound _ v hv f hf).stable hs]

theorem stab_F3 {g : FnDef} (hg : (T1 nl T).get? g.name = some g) (hs : L.stab g.name = true) :
    g.map F3 = g := by
  have h := L.stab_eq hg hs
  obtain ⟨n, ps, r, b⟩ := g
  simp only [FnDef.map, FnDef.mk.injEq, heq_eq_eq, true_and] at h ⊢
  show ((b.bu foldRule).bu foldRule).bu foldRule = b
  rw [h, h, h]

/-- An inlined body is in `T1` when the call sites of the callee's body after `inline` are good. -/
theorem region_inT {ps : List Ty} {r : Ty} {varTypes : List Ty} {b : Exp [] ps r} {args : Args varTypes ps}
    {x : Exp [] varTypes r} (hx : inlRegion nl n (((BI nl) b).mapCalls F3) args = some x)
    (hok : (((BI nl) b).mapCalls F3).InT (T1 nl T)) : x.InT (T1 nl T) := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := inlRegion_calls _ _ hx f hf
  exact hok _ (by rw [Exp.calls_mapCalls]; exact List.mem_map_of_mem hg)

/-- The entry of a call site's function and the callee's body after `inline` with its call sites
folded by `F3`. -/
def entry {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩)
    (v : IV) (hv : L.look n = some v) : {x : Exp [] ps r // x = ((BI nl) b).mapCalls F3} :=
  have hj : v.inlFolded = ⟨n, ps, r, ((BI nl) b).mapCalls F3⟩ := (L.sound n v hv _ h).inlFolded
  ⟨v.inlFolded.bodyAs (FnDef.types_of hj), FnDef.bodyAs_of hj _⟩

/-- A call site after `inline`, with its call sites folded by `F3`. -/
def jc {varTypes ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (args : Args varTypes ps)
    (h : T.get? n = some ⟨n, ps, r, b⟩) :
    Built (T1 nl T) (((inlineRule nl) (.callB n ((BI nl) b) args)).mapCalls F3) :=
  match hv : L.look n with
  | none => ⟨(_, false), rfl, nofun⟩
  | some v =>
    let bj := L.entry n b h v hv
    match hx : inlRegion nl n bj.1 args with
    | some x =>
      if hok : v.ok && x.calls.all (fun g => L.stab g.name) then
        ⟨(x, true), by
          have hx' := hx; rw [bj.2] at hx'
          simp only [Bool.and_eq_true, List.all_eq_true] at hok
          have hin := region_inT hx' ((L.sound n v hv _ h).ok hok.1)
          rw [inlineRule_call, hx', Option.getD_some]
          exact (mapCalls_F3_self fun f hf => L.stab_F3 (hin f hf) (hok.2 f hf)).symm, by
          intro _
          have hx' := hx; rw [bj.2] at hx'
          simp only [Bool.and_eq_true] at hok
          exact region_inT hx' ((L.sound n v hv _ h).ok hok.1)⟩
      else ⟨(_, false), rfl, nofun⟩
    | none =>
      let t := L.inlF3 n b h
      ⟨(.callB n t.1 args, true), by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_none, t.2]; rfl, by
          intro _ f hf
          simp only [Exp.calls, List.mem_singleton] at hf
          subst hf
          rw [T1_get? h, t.2]; rfl⟩

/-- Whether the call sites of the body after `inline` of the function of name `n`, folded by
`F3`, are good. -/
def okOf (n : String) : Bool := (L.look n).any (·.ok)

theorem okOf_inT {ps : List Ty} {r : Ty} {n : String} {b : Exp [] ps r}
    (h : T.get? n = some ⟨n, ps, r, b⟩) (hk : L.okOf n = true) : (((BI nl) b).mapCalls F3).InT (T1 nl T) := by
  unfold okOf at hk
  cases hv : L.look n with
  | none => simp [hv] at hk
  | some v => simp only [hv, Option.any_some] at hk; exact (L.sound n v hv _ h).ok hk

/-- A call with references after `inline`, with its call sites folded by `F3`. When it is
inlined, the borrow's body has the call sites of the callee's body after `inline` folded by
`F3`, which are good when the callee's entry says so. -/
def jr {varTypes ps os : List Ty} {r u : Ty} {k : Exp [] (r :: varTypes) u} (n : String) (req : Env ps → Prop)
    (b : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (h : T.get? n = some ⟨n, ps, .pair r (.tup os), b⟩) (c : Built (T1 nl T) k) :
    Built (T1 nl T) (refSite nl F3 n req ((BI nl) b) args k) :=
  if hn : nl.contains n then
    let t := L.inlF3 n b h
    let y := Built.callRef n req args ⟨(t.1, true), t.2, fun _ => by rw [T1_get? h, t.2]; rfl⟩ c
    ⟨y.1, by rw [y.2.1]; simp only [refSite, hn, Bool.false_eq_true, ↓reduceIte], y.2.2⟩
  else
  let x := L.inlFolded n b h
  match hx : refBody x.1 args with
  | some rb =>
    ⟨(rb.borrow c.1.1, L.okOf n && c.1.2), by
      have hx' := hx; rw [x.2] at hx'; simp only [refSite, hn, hx', c.2.1, Bool.false_eq_true, ↓reduceIte], fun hk => by
      simp only [Bool.and_eq_true] at hk
      intro f hf
      rw [RefBody.borrow_calls, List.mem_append, refBody_calls hx, x.2] at hf
      rcases hf with hf | hf
      · exact L.okOf_inT h hk.1 f hf
      · exact c.2.2 hk.2 f hf⟩
  | none =>
    let t := L.inlF3 n b h
    let y := Built.callRef n req args ⟨(t.1, true), t.2, fun _ => by rw [T1_get? h, t.2]; rfl⟩ c
    ⟨y.1, by rw [y.2.1]; have hx' := hx; rw [x.2] at hx'; simp only [refSite, hn, hx', Bool.false_eq_true, ↓reduceIte], y.2.2⟩

/-- A term after `inline`, with its call sites folded by `F3`, and whether its call sites are
good. -/
def jt {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.InT T) :
    Built (T1 nl T) ((e.bu (inlineRule nl)).mapCalls F3) :=
  let y := e.replCallsM (T1 nl T) (fun g => T.get? g.name = some g)
    (fun n b args => ((inlineRule nl) (.callB n (b.bu (inlineRule nl)) args)).mapCalls F3)
    (fun n req b args k => refSite nl F3 n req (b.bu (inlineRule nl)) args k)
    (fun n b args h => L.jc n b args h) (fun n req b args h c => L.jr n req b args h c) he
  ⟨y.1, by rw [y.2.1, inline_bu_repl], y.2.2⟩

/-- The body after `inline` of a function of the table. -/
def inlDef {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : Exp [] ps r // x = (BI nl) b} :=
  Memo.body (·.inlDef) (BI nl) (fun _ _ h => h.inlDef) L.look L.sound n b h

theorem get?_T0 {n : String} {ps : List Ty} {r : Ty} {b : Exp [] ps r}
    (h : T.get? n = some ⟨n, ps, r, b⟩) : (T.mapDefs (BI nl)).get? n = some ⟨n, ps, r, (BI nl) b⟩ := by
  rw [FnTable.get?_mapDefs, h]; rfl

/-- Whether `fold` leaves the body after `inline` of the function of name `n` as it is. -/
def f3FixedOf (n : String) : Bool := (L.look n).any (·.f3Fixed)

theorem T0_get?_inv {g : FnDef} (hg : (T.mapDefs (BI nl)).get? g.name = some g) :
    ∃ f, T.get? g.name = some f ∧ g = f.map (BI nl) := by
  rw [FnTable.get?_mapDefs, Option.map_eq_some_iff] at hg
  obtain ⟨f, hf, rfl⟩ := hg
  exact ⟨f, hf, rfl⟩

/-- Whether the call sites of the body after `inline` of the function of name `n` are in the
table after `inline`. -/
def inlInTOf (n : String) : Bool := (L.look n).any (·.inlInT)

theorem inlInTOf_inT {ps : List Ty} {r : Ty} {n : String} {b : Exp [] ps r}
    (h : T.get? n = some ⟨n, ps, r, b⟩) (hk : L.inlInTOf n = true) : ((BI nl) b).InT (T.mapDefs (BI nl)) := by
  unfold inlInTOf at hk
  cases hv : L.look n with
  | none => simp [hv] at hk
  | some v => simp only [hv, Option.any_some] at hk; exact (L.sound n v hv _ h).inlInT hk

/-- The step bound of a function of the table after `inline`. -/
def cb0 (g : FnDef) (b : Bool) : Nat :=
  match L.look g.name with
  | some v => pick v.inlCost b
  | none => g.body.cost costModel .nil (Hb.of b)

theorem cb0_eq {g : FnDef} (hg : (T.mapDefs (BI nl)).get? g.name = some g) (b : Bool) :
    L.cb0 g b = g.body.cost costModel .nil (Hb.of b) := by
  obtain ⟨f, hf, rfl⟩ := T0_get?_inv hg
  unfold cb0
  split
  · rename_i v hv; exact (L.sound _ v hv f hf).inlCost b
  · rfl

/-- The stack charge of a call site of a function of the table after `inline`. -/
def sb0 (g : FnDef) : SiteCharge :=
  match L.look g.name with
  | some v => v.inlStack
  | none => siteStack frameModel g

theorem sb0_eq {g : FnDef} (hg : (T.mapDefs (BI nl)).get? g.name = some g) : L.sb0 g = siteStack frameModel g := by
  obtain ⟨f, hf, rfl⟩ := T0_get?_inv hg
  unfold sb0
  split
  · rename_i v hv; exact (L.sound _ v hv f hf).inlStack
  · rfl

/-- The step bound of a term whose call sites are those of the body after `inline` of the
function of name `n`. -/
def rcost {scopeTypes ps : List Ty} {r t' : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩)
    (y : Exp [] scopeTypes t') (hy : y.calls = ((BI nl) b).calls) (hb : Hb) : {c : Nat // c = y.cost costModel .nil hb} :=
  if hok : L.inlInTOf n then
    ⟨y.costN costModel L.cb0 hb,
      y.costN_eq costModel L.cb0 (fun f hf b => L.cb0_eq (L.inlInTOf_inT h hok f (hy ▸ hf)) b) hb⟩
  else ⟨y.cost costModel .nil hb, rfl⟩

/-- The stack of a term whose call sites are those of the body after `inline` of the function of
name `n`. -/
def rstack {scopeTypes ps : List Ty} {r t' : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩)
    (y : Exp [] scopeTypes t') (hy : y.calls = ((BI nl) b).calls) : {c : Nat // c = y.ownStackBytes frameModel} :=
  if hok : L.inlInTOf n then
    ⟨y.stackN frameModel L.sb0, y.stackN_eq frameModel L.sb0 (fun f hf => L.sb0_eq (L.inlInTOf_inT h hok f (hy ▸ hf)))⟩
  else ⟨y.ownStackBytes frameModel, rfl⟩

theorem f3Fixed_F3 {g : FnDef} (hg : (T.mapDefs (BI nl)).get? g.name = some g)
    (hx : L.f3FixedOf g.name = true) : g.map F3 = g := by
  obtain ⟨f, hf, rfl⟩ := T0_get?_inv hg
  unfold f3FixedOf at hx
  cases hv : L.look f.name with
  | none => simp [FnDef.map_name, hv] at hx
  | some v =>
    simp only [FnDef.map_name, hv, Option.any_some] at hx
    simp only [FnDef.map, (L.sound _ v hv f hf).f3Fixed hx]

/-- A call site after `inline`, with a flag that says that it is in the table after `inline`. It
holds when the call is kept, or when the call sites of the inlined body carry bodies after `inline`
that `fold` leaves as they are. -/
def bc {varTypes ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (args : Args varTypes ps)
    (h : T.get? n = some ⟨n, ps, r, b⟩) :
    Built (T.mapDefs (BI nl)) ((inlineRule nl) (.callB n ((BI nl) b) args)) :=
  match hv : L.look n with
  | none => ⟨((inlineRule nl) (.callB n ((BI nl) b) args), false), rfl, nofun⟩
  | some v =>
    let bj := L.entry n b h v hv
    match hx : inlRegion nl n bj.1 args with
    | some x =>
      ⟨(x, v.inlInT && x.calls.all fun g => L.f3FixedOf g.name), by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_some], fun he => by
          have hx' := hx; rw [bj.2] at hx'
          simp only [Bool.and_eq_true, List.all_eq_true] at he
          intro f hf
          obtain ⟨g, hg, rfl⟩ := inlRegion_calls _ _ hx' f hf
          have hg0 := (L.sound n v hv _ h).inlInT he.1 g hg
          rw [FnDef.map_name, L.f3Fixed_F3 hg0 (by simpa using he.2 _ hf)]
          exact hg0⟩
    | none =>
      let t := L.inlDef n b h
      ⟨(.callB n t.1 args, true), by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_none, t.2], by
          intro _ f hf
          simp only [Exp.calls, List.mem_singleton] at hf
          subst hf
          rw [get?_T0 h, t.2]⟩

/-- A call with references after `inline`, with a flag that says that it is in the table after
`inline`. -/
def br {varTypes ps os : List Ty} {r u : Ty} {k : Exp [] (r :: varTypes) u} (n : String) (req : Env ps → Prop)
    (b : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os)
    (h : T.get? n = some ⟨n, ps, .pair r (.tup os), b⟩) (c : Built (T.mapDefs (BI nl)) k) :
    Built (T.mapDefs (BI nl)) (refSite nl (fun b => b) n req ((BI nl) b) args k) :=
  let x := L.inlDef n b h
  if hn : nl.contains n then
    let y := Built.callRef n req args ⟨(x.1, true), x.2, fun _ => by rw [get?_T0 h, x.2]⟩ c
    ⟨y.1, by rw [y.2.1]; simp only [refSite, hn, Bool.false_eq_true, ↓reduceIte], y.2.2⟩
  else
  match hx : refBody x.1 args with
  | some rb =>
    ⟨(rb.borrow c.1.1, L.inlInTOf n && c.1.2), by
      have hx' := hx; rw [x.2] at hx'; simp only [refSite, hn, Exp.mapCalls_self, hx', c.2.1, Bool.false_eq_true, ↓reduceIte],
      fun hk => by
      simp only [Bool.and_eq_true] at hk
      intro f hf
      rw [RefBody.borrow_calls, List.mem_append, refBody_calls hx, x.2] at hf
      rcases hf with hf | hf
      · exact L.inlInTOf_inT h hk.1 f hf
      · exact c.2.2 hk.2 f hf⟩
  | none =>
    let y := Built.callRef n req args ⟨(x.1, true), x.2, fun _ => by rw [get?_T0 h, x.2]⟩ c
    ⟨y.1, by
      rw [y.2.1]; have hx' := hx; rw [x.2] at hx'; simp only [refSite, hn, Exp.mapCalls_self, hx', Bool.false_eq_true, ↓reduceIte],
      y.2.2⟩

/-- A term after `inline`, with a flag that says that it is in the table after `inline`. -/
def bt {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.InT T) :
    Built (T.mapDefs (BI nl)) (e.bu (inlineRule nl)) :=
  let y := e.replCallsM (T.mapDefs (BI nl)) (fun g => T.get? g.name = some g)
    (fun n b args => (inlineRule nl) (.callB n (b.bu (inlineRule nl)) args))
    (fun n req b args k => refSite nl (fun b => b) n req (b.bu (inlineRule nl)) args k)
    (fun n b args h => L.bc n b args h) (fun n req b args h c => L.br n req b args h c) he
  ⟨y.1, by rw [y.2.1, inline_bu_repl'], y.2.2⟩

/-- The step bound of a call site after `inline`. -/
def ccall (hb : Hb) {varTypes ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (args : Args varTypes ps)
    (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {c : Nat // c = ((inlineRule nl) (.callB n ((BI nl) b) args)).cost costModel .nil hb} :=
  match hv : L.look n with
  | none => ⟨_, rfl⟩
  | some v =>
    let bj := L.entry n b h v hv
    match hx : inlRegion nl n bj.1 args with
    | some x =>
      if hok : v.ok then
        ⟨x.costN costModel L.inlF3Cost hb, by
          have hx' := hx; rw [bj.2] at hx'
          have hin := region_inT hx' ((L.sound n v hv _ h).ok hok)
          rw [inlineRule_call, hx', Option.getD_some]
          exact x.costN_eq costModel L.inlF3Cost (fun f hf b => L.inlF3Cost_eq (hin f hf) b) hb⟩
      else ⟨x.cost costModel .nil hb, by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_some]⟩
    | none =>
      ⟨costModel.call + (ctxWords ps + r.words) * costModel.word + pick v.inlCost false, by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_none, (L.sound n v hv _ h).inlCost false]
          rfl⟩

/-- The step bound in mode `Hb.of c` of the body after `inline` of a function of the table. -/
def inlCost {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩)
    (c : Bool) : {x : Nat // x = ((BI nl) b).cost costModel .nil (Hb.of c)} :=
  match hv : L.look n with
  | some v => ⟨pick v.inlCost c, (L.sound n v hv _ h).inlCost c⟩
  | none => ⟨_, rfl⟩

/-- The step bound of a term after `inline`, from the source term. -/
def cost : {varTypes : List Ty} → {t : Ty} → (hb : Hb) → (e : Exp [] varTypes t) → e.InT T →
    {c : Nat // c = (e.bu (inlineRule nl)).cost costModel .nil hb}
  | _, _, hb, .let_ e₁ e₂, h =>
    let a := cost .copy e₁ (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up e₂ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.let_ + a.1 + b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .ite c e₁ e₂, h =>
    let a := cost hb e₁ (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb e₂ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.ite + max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .callB n b args, h => L.ccall hb n b args (h _ (List.mem_singleton_self _))
  | _, _, hb, .match_ (ε := ε) (α := α) s eE eO, h =>
    let a := cost hb.up eE (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up eO (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.match_ + (Ty.result ε α).words * costModel.word + max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .extMut _ args k, h =>
    let a := cost hb.up k h
    ⟨costModel.ext + args.cost costModel + a.1, by rw [a.2]; rfl⟩
  | _, _, hb, .assign (t := t) p _ k, h =>
    let a := cost hb k h
    ⟨costModel.mem + p.depth * costModel.place + t.words * costModel.word + a.1, by rw [a.2]; rfl⟩
  | _, _, hb, .case (t := t) _ _ eP eQ, h =>
    let a := cost hb.up eP (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up eQ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.match_ + t.words * costModel.word + max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .put (t := t) p _ _ k, h =>
    let a := cost hb k h
    ⟨costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + a.1, by rw [a.2]; rfl⟩
  | _, _, hb, .take (t := t) (dflt := _) p _ k, h =>
    let a := cost hb.up k h
    ⟨costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + a.1, by rw [a.2]; rfl⟩
  | _, _, hb, .borrowShr p body k, h =>
    let a := cost .copy body (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.ref + p.depth * costModel.place + a.1 + b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .borrowMut p body k, h =>
    let a := cost .split body (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.ref + p.depth * costModel.place + a.1 + b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .borrowMut2 p body k, h =>
    let a := cost .split body (fun f hf => h f (List.mem_append_left _ hf))
    let b := cost hb.up k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.ref + p.depth * costModel.place + a.1 + b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, hb, .callRefB (os := os) n req body args k, h =>
    let hn := h _ (List.mem_cons_self ..)
    let b := cost hb.up k (fun f hf => h f (List.mem_cons_of_mem _ hf))
    let x := L.inlDef n body hn
    if hk : nl.contains n then
      let a := L.inlCost n body hn (!os.isEmpty)
      ⟨costModel.call + args.cost costModel + a.1 + b.1, by
        rw [a.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).cost costModel .nil hb
        simp only [inlineRule, inlineRuleWith, hk, Bool.false_eq_true, ↓reduceIte]; rfl⟩
    else
    match hx : refBody x.1 args with
    | some rb =>
      let c := L.rcost n body hn rb.2.2 (by rw [refBody_calls hx, x.2]) .split
      ⟨costModel.ref + rb.2.1.depth * costModel.place + c.1 + b.1, by
        have hx' := hx; rw [x.2] at hx'
        rw [c.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).cost costModel .nil hb
        simp only [inlineRule, inlineRuleWith, hk, hx', Bool.false_eq_true, ↓reduceIte]; obtain ⟨_, _, _⟩ := rb; rfl⟩
    | none =>
      let a := L.inlCost n body hn (!os.isEmpty)
      ⟨costModel.call + args.cost costModel + a.1 + b.1, by
        have hx' := hx; rw [x.2] at hx'
        rw [a.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).cost costModel .nil hb
        simp only [inlineRule, inlineRuleWith, hk, hx', Bool.false_eq_true, ↓reduceIte]; rfl⟩
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k, h =>
    let a := cost .copy c (fun f hf => h f (List.mem_append_left _ (List.mem_append_left _ hf)))
    let b := cost (Hb.of !ts.isEmpty) body
      (fun f hf => h f (List.mem_append_left _ (List.mem_append_right _ hf)))
    let d := cost hb.up k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨costModel.loop + s.words * costModel.word + n * (costModel.iter + s.words * costModel.word + a.1 + b.1) + d.1, by
      rw [a.2, b.2, d.2]; rfl⟩
  | _, _, hb, .atom a, _ => ⟨(Exp.atom a).cost costModel .nil hb, rfl⟩
  | _, _, hb, .prim p args, _ => ⟨(Exp.prim p args).cost costModel .nil hb, rfl⟩
  | _, _, hb, .ok a, _ => ⟨(Exp.ok a).cost costModel .nil hb, rfl⟩
  | _, _, hb, .err a, _ => ⟨(Exp.err a).cost costModel .nil hb, rfl⟩
  | _, _, hb, .ext sig args, _ => ⟨(Exp.ext sig args).cost costModel .nil hb, rfl⟩
  | _, _, hb, .mk c args, _ => ⟨(Exp.mk c args).cost costModel .nil hb, rfl⟩
  | _, _, hb, .read p, _ => ⟨(Exp.read p).cost costModel .nil hb, rfl⟩
  | _, _, hb, .guard g, _ => ⟨(Exp.guard g).cost costModel .nil hb, rfl⟩

/-- The stack of a call site after `inline`. -/
def scall {varTypes ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (args : Args varTypes ps)
    (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {c : Nat // c = ((inlineRule nl) (.callB n ((BI nl) b) args)).ownStackBytes frameModel} :=
  match hv : L.look n with
  | none => ⟨_, rfl⟩
  | some v =>
    let bj := L.entry n b h v hv
    match hx : inlRegion nl n bj.1 args with
    | some x =>
      if hok : v.ok then
        ⟨x.stackN frameModel L.inlF3Stack, by
          have hx' := hx; rw [bj.2] at hx'
          have hin := region_inT hx' ((L.sound n v hv _ h).ok hok)
          rw [inlineRule_call, hx', Option.getD_some]
          exact x.stackN_eq frameModel L.inlF3Stack (fun f hf => L.inlF3Stack_eq (hin f hf))⟩
      else ⟨x.ownStackBytes frameModel, by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_some]⟩
    | none =>
      ⟨v.inlStack.atCallB ps.length r.size, by
          have hx' := hx; rw [bj.2] at hx'
          rw [inlineRule_call, hx', Option.getD_none, (L.sound n v hv _ h).inlStack]
          simp only [SiteCharge.atCallB, siteStack, FnDef.map, Exp.ownStackBytes]; omega⟩

/-- The stack charge of the callee of a call site with references after `inline`. -/
def inlStack {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : SiteCharge // x = siteStack frameModel ⟨n, ps, r, (BI nl) b⟩} :=
  match hv : L.look n with
  | some v => ⟨v.inlStack, (L.sound n v hv _ h).inlStack⟩
  | none => ⟨_, rfl⟩

/-- The stack measure `Exp.ownStackBytes` of a term after `inline`, from the source term. -/
def stack : {varTypes : List Ty} → {t : Ty} → (e : Exp [] varTypes t) → e.InT T →
    {c : Nat // c = (e.bu (inlineRule nl)).ownStackBytes frameModel}
  | _, _, .let_ e₁ e₂, h =>
    let a := stack e₁ (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack e₂ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .ite c e₁ e₂, h =>
    let a := stack e₁ (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack e₂ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .callB n b args, h => L.scall n b args (h _ (List.mem_singleton_self _))
  | _, _, .match_ s eE eO, h =>
    let a := stack eE (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack eO (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .extMut sig _ k, h => let a := stack k h; ⟨max sig.cStack a.1, by rw [a.2]; rfl⟩
  | _, _, .assign _ _ k, h => let a := stack k h; ⟨a.1, by rw [a.2]; rfl⟩
  | _, _, .case _ _ eP eQ, h =>
    let a := stack eP (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack eQ (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .put _ _ _ k, h => let a := stack k h; ⟨a.1, by rw [a.2]; rfl⟩
  | _, _, .take (dflt := _) _ _ k, h => let a := stack k h; ⟨a.1, by rw [a.2]; rfl⟩
  | _, _, .borrowShr _ body k, h =>
    let a := stack body (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .borrowMut _ body k, h =>
    let a := stack body (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .borrowMut2 _ body k, h =>
    let a := stack body (fun f hf => h f (List.mem_append_left _ hf))
    let b := stack k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max a.1 b.1, by rw [a.2, b.2]; rfl⟩
  | _, _, .callRefB (r := r) n req body args k, h =>
    let hn := h _ (List.mem_cons_self ..)
    let b := stack k (fun f hf => h f (List.mem_cons_of_mem _ hf))
    let x := L.inlDef n body hn
    if hk : nl.contains n then
      let a := L.inlStack n body hn
      ⟨max (a.1.atCallRefB args.ptrBytes r.size) b.1, by
        rw [a.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).ownStackBytes frameModel
        simp only [inlineRule, inlineRuleWith, hk, Bool.false_eq_true, ↓reduceIte, Exp.ownStackBytes, SiteCharge.atCallRefB,
          siteStack]; omega⟩
    else
    match hx : refBody x.1 args with
    | some rb =>
      let c := L.rstack n body hn rb.2.2 (by rw [refBody_calls hx, x.2])
      ⟨max c.1 b.1, by
        have hx' := hx; rw [x.2] at hx'
        rw [c.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).ownStackBytes frameModel
        simp only [inlineRule, inlineRuleWith, hk, hx', Bool.false_eq_true, ↓reduceIte]; obtain ⟨_, _, _⟩ := rb; rfl⟩
    | none =>
      let a := L.inlStack n body hn
      ⟨max (a.1.atCallRefB args.ptrBytes r.size) b.1, by
        have hx' := hx; rw [x.2] at hx'
        rw [a.2, b.2]
        show _ = ((inlineRule nl) (.callRefB n req ((BI nl) body) args (k.bu (inlineRule nl)))).ownStackBytes frameModel
        simp only [inlineRule, inlineRuleWith, hk, hx', Bool.false_eq_true, ↓reduceIte, Exp.ownStackBytes, SiteCharge.atCallRefB,
          siteStack]; omega⟩
  | _, _, .loop _ _ _ c body k, h =>
    let a := stack c (fun f hf => h f (List.mem_append_left _ (List.mem_append_left _ hf)))
    let b := stack body (fun f hf => h f (List.mem_append_left _ (List.mem_append_right _ hf)))
    let d := stack k (fun f hf => h f (List.mem_append_right _ hf))
    ⟨max (max a.1 b.1) d.1, by rw [a.2, b.2, d.2]; rfl⟩
  | _, _, .atom a, _ => ⟨0, rfl⟩
  | _, _, .prim _ _, _ => ⟨0, rfl⟩
  | _, _, .ok _, _ => ⟨0, rfl⟩
  | _, _, .err _, _ => ⟨0, rfl⟩
  | _, _, .ext sig _, _ => ⟨sig.cStack, rfl⟩
  | _, _, .mk _ _, _ => ⟨0, rfl⟩
  | _, _, .read _, _ => ⟨0, rfl⟩
  | _, _, .guard _, _ => ⟨0, rfl⟩

end ILook

theorem foldNC_calls {varTypes : List Ty} {t : Ty} (x : Exp [] varTypes t) : ∀ g ∈ (foldNC x).calls, g ∈ x.calls :=
  fun g hg =>
    have hk : KeepsCalls (fun x => foldRule x) := foldRule_keeps
    Exp.calls_buNC hk _ g (Exp.calls_buNC hk _ g (Exp.calls_buNC hk _ g hg))

theorem foldNC_j {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    foldNC (((BI nl) e).mapCalls F3) = F3 ((BI nl) e) := by
  rw [foldNC_mapCalls, ← foldPass_run_eq]

theorem pick_cost (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (b : Bool) :
    pick (e.cost costModel .nil .copy, e.cost costModel .nil .split) b = e.cost costModel .nil (Hb.of b) := by
  cases b <;> rfl

/-- The memo entry of `inline` for a function of a closed table, from the entries of its
callees. -/
def imaker (costModel : CostModel) (frameModel : FrameModel) {T : FnTable} (hC : T.Closed) :
    Memo.Maker T (IV.Rel nl costModel frameModel T) := fun look hl f hf =>
  let L : ILook nl costModel frameModel T := ⟨look, hl⟩
  let he : f.body.InT T := hC _ _ hf
  let j := L.jt f.body he
  let t1 := foldNC j.1.1
  have ht1 : t1 = F3 ((BI nl) f.body) := by simp only [t1, j.2.1, foldNC_j]
  have hcalls : j.1.2 = true → ∀ g ∈ t1.calls, (T1 nl T).get? g.name = some g :=
    fun hok g hg => j.2.2 hok g (foldNC_calls _ g hg)
  let stable := j.1.2 && t1.foldInert && t1.calls.all (fun g => L.stab g.name)
  let c1 : Nat × Nat := if j.1.2 then (t1.costN costModel L.inlF3Cost .copy, t1.costN costModel L.inlF3Cost .split)
    else (t1.cost costModel .nil .copy, t1.cost costModel .nil .split)
  let s1 := if j.1.2 then t1.stackN frameModel L.inlF3Stack else t1.ownStackBytes frameModel
  let sb := L.stack f.body he
  let b0 := L.bt f.body he
  ⟨⟨⟨f.name, f.params, f.ret, j.1.1⟩, ⟨f.name, f.params, f.ret, t1⟩, j.1.2, stable,
    ((L.cost .copy f.body he).1, (L.cost .split f.body he).1), c1,
    ⟨frameModel.frame (frameWords (calleeWords j.1.1)) + sb.1, j.1.1.ownData⟩,
    ⟨frameModel.frame (frameWords (calleeWords t1)) + s1, t1.ownData⟩, ⟨f.name, f.params, f.ret, b0.1.1⟩,
    b0.1.2, b0.1.2 && b0.1.1.foldInert && b0.1.1.calls.all fun g => L.f3FixedOf g.name⟩, by
    refine ⟨by simp only [FnDef.map, j.2.1], by simp only [FnDef.map, ht1], fun hok => ?_,
      fun hs => ?_, fun b => ?_, fun b => ?_, ?_, ?_, by simp only [FnDef.map, b0.2.1],
      fun h0 => by have := b0.2.2 h0; rwa [b0.2.1] at this, fun hx => ?_⟩
    · rw [← j.2.1]; exact j.2.2 hok
    · simp only [stable, Bool.and_eq_true, List.all_eq_true] at hs
      rw [← ht1, Exp.bu_eq_of foldRule foldRule (fun _ => True) foldRule_keeps
        (fun x _ => foldRule_mapCalls _ x) _ (fun _ _ => trivial), Exp.buNC_fold_inert _ hs.1.2]
      rw [Exp.mapCalls_congr t1 (g₂ := fun b => b) fun g hg => by
        rw [L.stab_eq (hcalls hs.1.1 g hg) (hs.2 g hg)]; rfl, Exp.mapCalls_self]
    · cases b
      · exact (L.cost .copy f.body he).2
      · exact (L.cost .split f.body he).2
    · rw [← ht1]
      simp only [c1]
      split
      · rename_i hok
        rw [← pick_cost]
        simp only [Exp.costN_eq costModel L.inlF3Cost t1 (fun g hg b => L.inlF3Cost_eq (hcalls hok g hg) b)]
      · exact pick_cost costModel t1 b
    · simp only [siteStack, FnDef.map, sb.2, j.2.1, calleeWords, Exp.slotWords_mapCalls, Exp.ownData_mapCalls]
    · simp only [siteStack, FnDef.map, ← ht1, s1]
      split
      · rename_i hok
        rw [Exp.stackN_eq frameModel L.inlF3Stack t1 fun g hg => L.inlF3Stack_eq (hcalls hok g hg)]
      · rfl
    · simp only [Bool.and_eq_true, List.all_eq_true] at hx
      have hin := b0.2.2 hx.1.1
      have hb : (BI nl) f.body = b0.1.1 := b0.2.1.symm
      rw [hb]; show foldPass.run _ = _; rw [foldPass_run_eq]
      simp only [foldNC, Exp.buNC_fold_inert _ hx.1.2]
      rw [Exp.mapCalls_congr _ (g₂ := fun b => b) fun g hg => L.f3Fixed_F3 (hin g hg) (hx.2 g hg),
        Exp.mapCalls_self]⟩

end Millipede.Opt
