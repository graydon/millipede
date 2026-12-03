module

public import Millipede.Opt.Calls
public import Std.Data.HashMap.Lemmas

@[expose] public section

/-!
# Memos over a table of functions

A table of named functions is closed when every call site of each of its bodies names a function
of the table and carries that function's body, which `FnTable.Closed` states, and a term is in the
table when each of its call sites is, which `Exp.InT` states. A program made by `mp program` whose
call sites all name functions of its table is in its table.

A memo maps each name of a closed table to a value computed from the function of that name, such
as its body rewritten by a pass or its step bound. `Memo.build` fills it with each function once,
after the functions that its body calls, so the value of a function is computed from the values of
its callees. `Memo.Sound` says that each entry is right for the function of its name.

`Exp.replCallsM` rebuilds a term with each call site replaced by what a handler gives, without
entering bodies. A handler takes the value of the site's function from a memo, and the result is
proved equal to the plain rewrite, `Exp.replCalls`.

## Theorem map

`Memo.look_sound` says that every entry of a built memo is right. `FnTable.coh_of_closed` and
`Exp.inT_of_coh` relate a closed table to the terms in it, `Exp.inT_of_allIn` decides that a
program is in its table, and `Exp.mapCalls_eq_repl` says that the memo's rewrite of the call
sites is the plain one.
-/

namespace Millipede

universe u

/-! ## Tables that are closed -/

/-- Every call site of the term names a function of the table and carries its body. -/
def Exp.InT (T : FnTable) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Prop :=
  ∀ f ∈ e.calls, T.get? f.name = some f

/-- Every body of the table is in the table. -/
def FnTable.Closed (T : FnTable) : Prop := ∀ n f, T.get? n = some f → f.body.InT T

theorem FnTable.get?_name {T : FnTable} {n : String} {f : FnDef} (h : T.get? n = some f) :
    f.name = n := by
  have := List.find?_some h
  simpa using this

theorem FnTable.get?_self {T : FnTable} {n : String} {f : FnDef} (h : T.get? n = some f) :
    T.get? f.name = some f := by
  rw [FnTable.get?_name h]; exact h

/-- A term that is in the table agrees with it. -/
theorem Exp.coh_of_inT {T : FnTable} {varTypes : List Ty} {t : Ty} {e : Exp [] varTypes t} (h : e.InT T) :
    e.Coh T := by
  induction e <;>
    simp only [Exp.InT, Exp.calls, Exp.Coh, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_imp, forall_and, forall_eq, false_imp_iff, implies_true] at h ⊢
  all_goals first
    | exact nomatch ‹FMem _ []›
    | (simp only [h.1]; exact ⟨rfl, by simp_all [Exp.InT]⟩)
    | (simp only [h]; rfl)
    | simp_all [Exp.InT]

theorem FnTable.coh_of_closed {T : FnTable} (h : T.Closed) : T.Coh :=
  fun n f hf => Exp.coh_of_inT (h n f hf)

/-- A term that agrees with the table and whose call sites all name functions of the table is in
the table. -/
theorem Exp.inT_of_coh {T : FnTable} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (h : e.Coh T)
    (hs : ∀ f ∈ e.calls, (T.get? f.name).isSome) : e.InT T := by
  induction e
  fmem_nil
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
    or_false] at hs
  all_goals simp only [Exp.Coh] at h
  all_goals intro f hf
  all_goals simp only [Exp.calls, List.mem_append, List.mem_cons, List.mem_nil_iff,
      or_false] at hf
  case callB n b args _ =>
    subst hf
    have hs := hs _ rfl
    split at h
    · rename_i g hg; subst h; exact hg
    · rename_i hg; simp [hg] at hs
  case callRefB n req b args k _ ihk =>
    rcases hf with rfl | hf
    · have hs := hs _ (.inl rfl)
      split at h
      · rename_i g hg; obtain ⟨rfl, -⟩ := h; exact hg
      · rename_i hg; simp [hg] at hs
    · exact ihk h.2 (fun g hg => hs g (.inr hg)) f hf
  all_goals grind [Exp.InT]

/-- Whether every call site of a term names a function of the table, read from the table's
index. -/
def Exp.allIn (ix : Std.HashMap String FnDef) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Bool :=
  e.calls.all fun f => ix.contains f.name

/-! ## The index of a table -/

/-- The table as a hash map from each name to the first function of that name. -/
def FnTable.index (T : FnTable) : Std.HashMap String FnDef :=
  T.foldr (fun f m => m.insert f.name f) ∅

theorem FnTable.index_get (T : FnTable) (n : String) : T.index[n]? = T.get? n := by
  induction T with
  | nil => simp [FnTable.index, FnTable.get?]
  | cons f T ih =>
    simp only [FnTable.index, List.foldr_cons, FnTable.get?, List.find?_cons] at ih ⊢
    rw [Std.HashMap.getElem?_insert]
    by_cases h : f.name = n
    · simp [h]
    · have : (f.name == n) = false := by simpa using h
      simp [ih, this]

theorem FnTable.index_contains (T : FnTable) (n : String) :
    T.index.contains n = (T.get? n).isSome := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, FnTable.index_get]

theorem Exp.inT_of_allIn {T : FnTable} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (h : e.Coh T)
    (hs : e.allIn T.index = true) : e.InT T :=
  e.inT_of_coh h fun f hf => by
    have := List.all_eq_true.1 hs f hf
    rwa [FnTable.index_contains] at this

/-! ## Memos -/

/-- Every entry of the memo `m` is right for the table's function of its name, as `R` says. -/
def Memo.Sound {V : Type u} (T : FnTable) (R : FnDef → V → Prop) (m : Std.HashMap String V) : Prop :=
  ∀ n v, m[n]? = some v → ∀ f, T.get? n = some f → R f v

/-- A lookup is sound when every value it gives is right for the table's function. -/
def Memo.LookSound {V : Type u} (T : FnTable) (R : FnDef → V → Prop) (look : String → Option V) :
    Prop :=
  ∀ n v, look n = some v → ∀ f, T.get? n = some f → R f v

/-- A memo whose entries are right for the table. -/
abbrev Memo {V : Type u} (T : FnTable) (R : FnDef → V → Prop) := {m : Std.HashMap String V // Memo.Sound T R m}

/-- How the value of a function of the table is made from a sound lookup of its callees'
values. -/
abbrev Memo.Maker {V : Type u} (T : FnTable) (R : FnDef → V → Prop) :=
  (look : String → Option V) → Memo.LookSound T R look → (f : FnDef) → T.get? f.name = some f →
    {v : V // R f v}

section
variable {V : Type u} {T : FnTable} {R : FnDef → V → Prop}

/-- The lookup of a memo. -/
def Memo.look (M : Memo T R) : String → Option V := fun n => M.1[n]?

theorem Memo.look_sound (M : Memo T R) : Memo.LookSound T R M.look := M.2

def Memo.empty : Memo T R := ⟨∅, fun n v hv => by simp at hv⟩

/-- Adds the value of a function of the table. -/
def Memo.insert (M : Memo T R) (f : FnDef) (hf : T.get? f.name = some f) (v : {v : V // R f v}) :
    Memo T R :=
  ⟨M.1.insert f.name v.1, fun n w hw g hg => by
    rw [Std.HashMap.getElem?_insert] at hw
    split at hw
    · rename_i he
      cases hw
      have hn : f.name = n := by simpa using he
      rw [← hn, hf] at hg; cases hg
      exact v.2
    · exact M.2 n w hw g hg⟩

/-- Adds the value of function `f` to the memo after the values of the functions its body calls,
unless its name is there. The fuel bounds the depth of calls, and a function reached with no fuel
left is not added. -/
def Memo.ensure (hC : T.Closed) (mk : Memo.Maker T R) :
    Nat → (f : FnDef) → T.get? f.name = some f → Memo T R → Memo T R
  | 0, _, _, M => M
  | fuel + 1, f, hf, M =>
    if M.1.contains f.name then M
    else
      let M' := f.body.calls.attach.foldl
        (fun M g => Memo.ensure hC mk fuel g.1 (hC _ _ hf g.1 g.2) M) M
      M'.insert f hf (mk M'.look M'.look_sound f hf)

/-- The memo of every function of the table. -/
def Memo.build (hC : T.Closed) (mk : Memo.Maker T R) : Memo T R :=
  let ix := T.index
  T.foldl (fun M f => match h : ix[f.name]? with
    | some g =>
      Memo.ensure hC mk (T.length + 1) g
        (FnTable.get?_self (n := f.name) (by rw [← FnTable.index_get]; exact h)) M
    | none => M) Memo.empty

end

/-! ## Rebuilding a term at its call sites -/

/-- A replacement for call nodes. -/
abbrev CallMap := ∀ {varTypes ps : List Ty} {r : Ty}, String → Exp [] ps r → Args varTypes ps → Exp [] varTypes r

/-- A replacement for call nodes with references, given the continuation already rebuilt. -/
abbrev RefMap := ∀ {varTypes ps os : List Ty} {r u : Ty}, String → (Env ps → Prop) →
  Exp [] ps (.pair r (.tup os)) → RArgs varTypes ps os → Exp [] (r :: varTypes) u → Exp [] varTypes u

/-- Replaces each call node `.callB n b args` by `gc n b args` and each call with references
`.callRefB n req b args k` by `gr n req b args k'`, where `k'` is `k` rebuilt, without entering
bodies. -/
def Exp.replCalls (gc : CallMap) (gr : RefMap) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Exp [] varTypes t
  | _, _, .atom a => .atom a
  | _, _, .let_ e₁ e₂ => .let_ (e₁.replCalls gc gr) (e₂.replCalls gc gr)
  | _, _, .ite c e₁ e₂ => .ite c (e₁.replCalls gc gr) (e₂.replCalls gc gr)
  | _, _, .prim p args => .prim p args
  | _, _, .callB n body args => gc n body args
  | _, _, .ok a => .ok a
  | _, _, .err a => .err a
  | _, _, .match_ s eE eO => .match_ s (eE.replCalls gc gr) (eO.replCalls gc gr)
  | _, _, .ext sig args => .ext sig args
  | _, _, .extMut sig args k => .extMut sig args (k.replCalls gc gr)
  | _, _, .mk c args => .mk c args
  | _, _, .read p => .read p
  | _, _, .assign p a k => .assign p a (k.replCalls gc gr)
  | _, _, .case s sp eP eQ => .case s sp (eP.replCalls gc gr) (eQ.replCalls gc gr)
  | _, _, .put p i a k => .put p i a (k.replCalls gc gr)
  | _, _, .take (dflt := _) p i k => .take p i (k.replCalls gc gr)
  | _, _, .borrowShr p b k => .borrowShr p (b.replCalls gc gr) (k.replCalls gc gr)
  | _, _, .borrowMut p b k => .borrowMut p (b.replCalls gc gr) (k.replCalls gc gr)
  | _, _, .borrowMut2 p b k => .borrowMut2 p (b.replCalls gc gr) (k.replCalls gc gr)
  | _, _, .callRefB n req b args k => gr n req b args (k.replCalls gc gr)
  | _, _, .guard g => .guard g
  | _, _, .loop n cs init c b k =>
    .loop n cs init (c.replCalls gc gr) (b.replCalls gc gr) (k.replCalls gc gr)

theorem Exp.mapCalls_eq_repl (g : BodyMap) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    e.mapCalls g = e.replCalls (fun n b args => .callB n (g b) args)
      (fun n req b args k => .callRefB n req (g b) args k) := by
  induction e
  fmem_nil
  all_goals simp only [Exp.mapCalls, Exp.replCalls, *]

/-- A term built to be `spec`, with a flag that, when set, says that the term is in `T`. -/
abbrev Built (T : FnTable) {varTypes : List Ty} {t : Ty} (spec : Exp [] varTypes t) :=
  {p : Exp [] varTypes t × Bool // p.1 = spec ∧ (p.2 = true → p.1.InT T)}

theorem Exp.InT.nil {T : FnTable} {varTypes : List Ty} {t : Ty} {x : Exp [] varTypes t} (h : x.calls = []) :
    x.InT T := fun f hf => by simp [h] at hf

theorem Exp.InT.one {T : FnTable} {varTypes varTypes₁ : List Ty} {t t₁ : Ty} {x : Exp [] varTypes t} {a : Exp [] varTypes₁ t₁}
    (h : x.calls = a.calls) (ha : a.InT T) : x.InT T := fun f hf => ha f (h ▸ hf)

theorem Exp.InT.two {T : FnTable} {varTypes varTypes₁ varTypes₂ : List Ty} {t t₁ t₂ : Ty} {x : Exp [] varTypes t}
    {a : Exp [] varTypes₁ t₁} {b : Exp [] varTypes₂ t₂} (h : x.calls = a.calls ++ b.calls) (ha : a.InT T)
    (hb : b.InT T) : x.InT T := fun f hf => by
  rw [h, List.mem_append] at hf
  exact hf.elim (ha f) (hb f)

/-- A call with references rebuilt from its rebuilt body and continuation. -/
def Built.callRef {T : FnTable} {varTypes ps os : List Ty} {r u : Ty} (n : String) (req : Env ps → Prop)
    {b : Exp [] ps (.pair r (.tup os))} (args : RArgs varTypes ps os) {k : Exp [] (r :: varTypes) u}
    (a : {p : Exp [] ps (.pair r (.tup os)) × Bool //
      p.1 = b ∧ (p.2 = true → T.get? n = some ⟨n, ps, .pair r (.tup os), p.1⟩)})
    (c : Built T k) : Built T (.callRefB n req b args k) :=
  ⟨(.callRefB n req a.1.1 args c.1.1, a.1.2 && c.1.2), by rw [a.2.1, c.2.1], fun hk => by
    simp only [Bool.and_eq_true] at hk
    intro f hf
    simp only [Exp.calls, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact a.2.2 hk.1
    · exact c.2.2 hk.2 f hf⟩

/-- A mutable borrow rebuilt from its rebuilt body and continuation. -/
def Built.borrowMut {T : FnTable} {varTypes : List Ty} {t u v : Ty} (p : Place varTypes t)
    {b : Exp [] (t :: varTypes) (.pair u t)} {k : Exp [] (u :: varTypes) v} (a : Built T b) (c : Built T k) :
    Built T (.borrowMut p b k) :=
  ⟨(.borrowMut p a.1.1 c.1.1, a.1.2 && c.1.2), by rw [a.2.1, c.2.1], fun hk => by
    simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (c.2.2 hk.2)⟩

/-- `Built.borrowMut` for a borrow of the two components of a pair place. -/
def Built.borrowMut2 {T : FnTable} {varTypes : List Ty} {t u v : Ty} (p : Place varTypes (.pair t t))
    {b : Exp [] (t :: t :: varTypes) (.pair u (.pair t t))} {k : Exp [] (u :: varTypes) v} (a : Built T b)
    (c : Built T k) : Built T (.borrowMut2 p b k) :=
  ⟨(.borrowMut2 p a.1.1 c.1.1, a.1.2 && c.1.2), by rw [a.2.1, c.2.1], fun hk => by
    simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (c.2.2 hk.2)⟩

section
variable (T : FnTable) (P : FnDef → Prop) (gc : CallMap) (gr : RefMap)
  (hc : ∀ {varTypes ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (args : Args varTypes ps),
    P ⟨n, ps, r, b⟩ → Built T (gc n b args))
  (hr : ∀ {varTypes ps os : List Ty} {r u : Ty} {k : Exp [] (r :: varTypes) u} (n : String) (req : Env ps → Prop)
    (b : Exp [] ps (.pair r (.tup os))) (args : RArgs varTypes ps os),
    P ⟨n, ps, .pair r (.tup os), b⟩ → Built T k → Built T (gr n req b args k))

/-- `Exp.replCalls` with each replacement given by a handler, for a term whose call sites satisfy
`P`. The flag says that every handler set its own. -/
def Exp.replCallsM : {varTypes : List Ty} → {t : Ty} → (e : Exp [] varTypes t) → (∀ f ∈ e.calls, P f) →
    Built T (e.replCalls gc gr)
  | _, _, .atom a, _ => ⟨(.atom a, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .let_ e₁ e₂, h =>
    let a := e₁.replCallsM (fun f hf => h f (List.mem_append_left _ hf))
    let b := e₂.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.let_ a.1.1 b.1.1, a.1.2 && b.1.2), by rw [a.2.1, b.2.1]; rfl, fun hk => by
      simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (b.2.2 hk.2)⟩
  | _, _, .ite c e₁ e₂, h =>
    let a := e₁.replCallsM (fun f hf => h f (List.mem_append_left _ hf))
    let b := e₂.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.ite c a.1.1 b.1.1, a.1.2 && b.1.2), by rw [a.2.1, b.2.1]; rfl, fun hk => by
      simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (b.2.2 hk.2)⟩
  | _, _, .prim p args, _ => ⟨(.prim p args, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .callB n body args, h => hc n body args (h _ (List.mem_singleton_self _))
  | _, _, .ok a, _ => ⟨(.ok a, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .err a, _ => ⟨(.err a, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .match_ s eE eO, h =>
    let a := eE.replCallsM (fun f hf => h f (List.mem_append_left _ hf))
    let b := eO.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.match_ s a.1.1 b.1.1, a.1.2 && b.1.2), by rw [a.2.1, b.2.1]; rfl, fun hk => by
      simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (b.2.2 hk.2)⟩
  | _, _, .ext sig args, _ => ⟨(.ext sig args, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .extMut sig args k, h =>
    let a := k.replCallsM h
    ⟨(.extMut sig args a.1.1, a.1.2), by rw [a.2.1]; rfl, fun hk => Exp.InT.one rfl (a.2.2 hk)⟩
  | _, _, .mk c args, _ => ⟨(.mk c args, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .read p, _ => ⟨(.read p, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .assign p v k, h =>
    let a := k.replCallsM h
    ⟨(.assign p v a.1.1, a.1.2), by rw [a.2.1]; rfl, fun hk => Exp.InT.one rfl (a.2.2 hk)⟩
  | _, _, .case s sp eP eQ, h =>
    let a := eP.replCallsM (fun f hf => h f (List.mem_append_left _ hf))
    let b := eQ.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.case s sp a.1.1 b.1.1, a.1.2 && b.1.2), by rw [a.2.1, b.2.1]; rfl, fun hk => by
      simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (b.2.2 hk.2)⟩
  | _, _, .put p i v k, h =>
    let a := k.replCallsM h
    ⟨(.put p i v a.1.1, a.1.2), by rw [a.2.1]; rfl, fun hk => Exp.InT.one rfl (a.2.2 hk)⟩
  | _, _, .take (dflt := _) p i k, h =>
    let a := k.replCallsM h
    ⟨(.take p i a.1.1, a.1.2), by rw [a.2.1]; rfl, fun hk => Exp.InT.one rfl (a.2.2 hk)⟩
  | _, _, .borrowShr p body k, h =>
    let a := body.replCallsM (fun f hf => h f (List.mem_append_left _ hf))
    let b := k.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.borrowShr p a.1.1 b.1.1, a.1.2 && b.1.2), by rw [a.2.1, b.2.1]; rfl, fun hk => by
      simp only [Bool.and_eq_true] at hk; exact Exp.InT.two rfl (a.2.2 hk.1) (b.2.2 hk.2)⟩
  | _, _, .borrowMut p body k, h =>
    Built.borrowMut p (body.replCallsM (fun f hf => h f (List.mem_append_left _ hf)))
      (k.replCallsM (fun f hf => h f (List.mem_append_right _ hf)))
  | _, _, .borrowMut2 p body k, h =>
    Built.borrowMut2 p (body.replCallsM (fun f hf => h f (List.mem_append_left _ hf)))
      (k.replCallsM (fun f hf => h f (List.mem_append_right _ hf)))
  | _, _, .callRefB n req body args k, h =>
    hr n req body args (h _ (List.mem_cons_self ..))
      (k.replCallsM (fun f hf => h f (List.mem_cons_of_mem _ hf)))
  | _, _, .guard g, _ => ⟨(.guard g, true), rfl, fun _ => Exp.InT.nil rfl⟩
  | _, _, .loop n cs init c body k, h =>
    let a := c.replCallsM (fun f hf => h f (List.mem_append_left _ (List.mem_append_left _ hf)))
    let b := body.replCallsM
      (fun f hf => h f (List.mem_append_left _ (List.mem_append_right _ hf)))
    let d := k.replCallsM (fun f hf => h f (List.mem_append_right _ hf))
    ⟨(.loop n cs init a.1.1 b.1.1 d.1.1, a.1.2 && b.1.2 && d.1.2), by rw [a.2.1, b.2.1, d.2.1]; rfl,
      fun hk => by
        simp only [Bool.and_eq_true] at hk
        intro f hf
        simp only [Exp.calls, List.mem_append] at hf
        rcases hf with (hf | hf) | hf
        · exact a.2.2 hk.1.1 f hf
        · exact b.2.2 hk.1.2 f hf
        · exact d.2.2 hk.2 f hf⟩

end

/-- The body of a function at the parameter and result types of a call site, when they agree. -/
def FnDef.bodyAs (d : FnDef) {ps : List Ty} {r : Ty} (h : d.params = ps ∧ d.ret = r) : Exp [] ps r :=
  h.2 ▸ h.1 ▸ d.body

theorem FnDef.bodyAs_of {d : FnDef} {n : String} {ps : List Ty} {r : Ty} {b : Exp [] ps r}
    (hd : d = ⟨n, ps, r, b⟩) (h : d.params = ps ∧ d.ret = r) : d.bodyAs h = b := by
  subst hd; rfl

theorem FnDef.types_of {d : FnDef} {n : String} {ps : List Ty} {r : Ty} {b : Exp [] ps r}
    (hd : d = ⟨n, ps, r, b⟩) : d.params = ps ∧ d.ret = r := by
  subst hd; exact ⟨rfl, rfl⟩

/-- The body that the memo gives for a call site of a function of the table, `G b`, or `G b`
computed at the site when the memo has no entry. -/
def Memo.body {V : Type u} {T : FnTable} {R : FnDef → V → Prop} (get : V → FnDef) (G : BodyMap)
    (hget : ∀ f v, R f v → get v = f.map G) (look : String → Option V) (hl : Memo.LookSound T R look)
    {ps : List Ty} {r : Ty} (n : String) (b : Exp [] ps r) (h : T.get? n = some ⟨n, ps, r, b⟩) :
    {x : Exp [] ps r // x = G b} :=
  match hv : look n with
  | some v =>
    have hd : get v = ⟨n, ps, r, G b⟩ := hget _ v (hl n v hv _ h)
    ⟨(get v).bodyAs (FnDef.types_of hd), FnDef.bodyAs_of hd _⟩
  | none => ⟨G b, rfl⟩

end Millipede
