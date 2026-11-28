module

public import Millipede.Core.WfFastSound
public import Millipede.Core.Effects

@[expose] public section

/-!
# Facts about a term from facts about its callees

Purity, the absence of partial operations and the extern symbols are folds over a term that enter
the body of every callee. Each has a shallow form here that treats a call as a leaf, and a lemma
that gives the fact about the whole term from the shallow form and the fact about each callee at
the term's call sites, as `Exp.sites` lists them. The kernel then evaluates only the term itself,
and a callee's fact is the theorem stated once at the callee's definition.
-/

namespace Millipede

variable {Δ : List FSig} {S : FEnv Δ}

/-- `Exp.isPure` with each callee assumed pure. -/
def Exp.isPureS : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.isPureS && e₂.isPureS
  | _, _, .ite _ e₁ e₂ => e₁.isPureS && e₂.isPureS
  | _, _, .prim _ _ => true
  | _, _, .callB _ _ _ => true
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.isPureS && eO.isPureS
  | _, _, .ext _ _ => false
  | _, _, .extMut _ _ _ => false
  | _, _, .mk _ _ => true
  | _, _, .read _ => true
  | _, _, .assign _ _ k => k.isPureS
  | _, _, .case _ _ eP eQ => eP.isPureS && eQ.isPureS
  | _, _, .put _ _ _ k => k.isPureS
  | _, _, .take (dflt := _) _ _ k => k.isPureS
  | _, _, .borrowShr _ body k => body.isPureS && k.isPureS
  | _, _, .borrowMut _ body k => body.isPureS && k.isPureS
  | _, _, .callRefB _ _ _ _ k => k.isPureS
  | _, _, .call _ _ => false
  | _, _, .callRef _ _ _ => false
  | _, _, .guard _ => true
  | _, _, .loop _ _ _ c body k => c.isPureS && body.isPureS && k.isPureS

/-- `Exp.total` with each callee assumed total. -/
def Exp.totalS : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.totalS && e₂.totalS
  | _, _, .ite _ e₁ e₂ => e₁.totalS && e₂.totalS
  | _, _, .prim p _ => p.total
  | _, _, .callB _ _ _ => true
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.totalS && eO.totalS
  | _, _, .ext _ args => args.total
  | _, _, .extMut _ _ _ => false
  | _, _, .mk _ _ => true
  | _, _, .read p => p.total
  | _, _, .assign p _ k => p.total && k.totalS
  | _, _, .case _ _ eP eQ => eP.totalS && eQ.totalS
  | _, _, .put _ _ _ _ => false
  | _, _, .take (dflt := _) _ _ _ => false
  | _, _, .borrowShr p body k => p.total && body.totalS && k.totalS
  | _, _, .borrowMut p body k => p.total && body.totalS && k.totalS
  | _, _, .callRefB _ _ _ _ _ => false
  | _, _, .call _ _ => false
  | _, _, .callRef _ _ _ => false
  | _, _, .guard _ => true
  | _, _, .loop _ _ _ c body k => c.totalS && body.totalS && k.totalS

/-- The extern symbols that `e` calls outside its callees, with repeats. -/
def Exp.symsS : {Γ : List Ty} → {t : Ty} → Exp Δ Γ t → List String
  | _, _, .atom _ => []
  | _, _, .let_ e₁ e₂ => e₁.symsS ++ e₂.symsS
  | _, _, .ite _ e₁ e₂ => e₁.symsS ++ e₂.symsS
  | _, _, .prim _ _ => []
  | _, _, .callB _ _ _ => []
  | _, _, .ok _ => []
  | _, _, .err _ => []
  | _, _, .match_ _ eE eO => eE.symsS ++ eO.symsS
  | _, _, .ext sig _ => [sig.sym]
  | _, _, .extMut sig _ k => sig.sym :: k.symsS
  | _, _, .mk _ _ => []
  | _, _, .read _ => []
  | _, _, .assign _ _ k => k.symsS
  | _, _, .case _ _ eP eQ => eP.symsS ++ eQ.symsS
  | _, _, .put _ _ _ k => k.symsS
  | _, _, .take (dflt := _) _ _ k => k.symsS
  | _, _, .borrowShr _ body k => body.symsS ++ k.symsS
  | _, _, .borrowMut _ body k => body.symsS ++ k.symsS
  | _, _, .callRefB _ _ _ _ k => k.symsS
  | _, _, .call _ _ => []
  | _, _, .callRef _ _ k => k.symsS
  | _, _, .guard _ => []
  | _, _, .loop _ _ _ c body k => c.symsS ++ body.symsS ++ k.symsS

/-- A term is pure when it is pure with its callees assumed pure and each callee is pure. -/
theorem Exp.isPure_of_sites {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (vw : List Bool), e.isPureS = true →
      Sites.All (fun s => s.body.isPure = true) (e.sites vw) → e.isPure = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.isPureS, Exp.isPure, Exp.sites, Sites.All.append, Sites.All, Bool.and_eq_true]
      at h hS ⊢
  all_goals grind

/-- A term has no partial operation when it has none with its callees assumed total and each
callee has none. -/
theorem Exp.total_of_sites {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t) :
    ∀ (vw : List Bool), e.totalS = true →
      Sites.All (fun s => s.body.total = true) (e.sites vw) → e.total = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.totalS, Exp.total, Exp.sites, Sites.All.append, Sites.All, Bool.and_eq_true]
      at h hS ⊢
  all_goals grind

/-- Every extern symbol of a term is in `L` when every symbol outside its callees is and every
symbol of each callee is. -/
theorem Exp.syms_sub_of_sites {Γ : List Ty} {t : Ty} (L : List String) (e : Exp Δ Γ t) :
    ∀ (vw : List Bool), (e.symsS.all L.contains) = true →
      Sites.All (fun s => (s.body.syms.all L.contains) = true) (e.sites vw) →
      (e.syms.all L.contains) = true := by
  induction e <;> intro vw h hS <;>
    simp only [Exp.symsS, Exp.syms, Exp.sites, Sites.All.append, Sites.All, List.all_append,
      List.all_cons, List.all_nil, Bool.and_eq_true] at h hS ⊢
  all_goals grind

/-- Every symbol of a list is in `L'` when every one is in `L` and `L` is contained in `L'`. -/
theorem syms_all_mono {l L L' : List String} (h : (l.all L.contains) = true)
    (hL : (L.all L'.contains) = true) : (l.all L'.contains) = true := by
  simp only [List.all_eq_true, List.contains_iff_mem] at h hL ⊢
  exact fun s hs => hL s (h s hs)

/-- `e.NoCalls S ns` when every symbol of `e` is in `L` and no symbol of `L` is in `ns`. -/
theorem Exp.noCalls_of_sub (hS : S.Silent) {Γ : List Ty} {t : Ty} (e : Exp Δ Γ t)
    (ns L : List String)
    (h : (e.syms.all L.contains) = true) (hL : (L.all fun s => !ns.contains s) = true) :
    e.NoCalls S ns :=
  e.noCalls_of_syms hS ns (List.all_eq_true.mpr fun s hs =>
    List.all_eq_true.mp hL s (List.contains_iff_mem.mp (List.all_eq_true.mp h s hs)))

/-! ## Call sites that agree with a table of functions

The compiler's frontend can be given a table of a program's named functions, and it then treats a
call by name as a call of the table's function. That is right only when the call site carries the
table's body, which `Exp.Coh` states, since Core terms hold Lean functions and cannot be compared
when the program runs. -/

/-- A named function of a program: the name that its call sites carry and its typed body. -/
structure FnDef where
  name : String
  ps : List Ty
  r : Ty
  body : Exp [] ps r

/-- The table of named functions that the frontend is given. -/
abbrev FnTable := List FnDef

/-- The first function of the table with name `n`. -/
def FnTable.get? (T : FnTable) (n : String) : Option FnDef := T.find? (·.name == n)

/-- Every call site of the term whose name is in the table carries the table's function of that
name. A call whose name is not in the table is lowered at its site, so its body must satisfy this
too. -/
def Exp.Coh (T : FnTable) : {Γ : List Ty} → {t : Ty} → Exp [] Γ t → Prop
  | _, _, .atom _ => True
  | _, _, .let_ e₁ e₂ => e₁.Coh T ∧ e₂.Coh T
  | _, _, .ite _ e₁ e₂ => e₁.Coh T ∧ e₂.Coh T
  | _, _, .prim _ _ => True
  | _, _, .callB (ps := ps) (r := r) name body _ =>
    match T.get? name with
    | some f => f = ⟨name, ps, r, body⟩
    | none => body.Coh T
  | _, _, .ok _ => True
  | _, _, .err _ => True
  | _, _, .match_ _ eE eO => eE.Coh T ∧ eO.Coh T
  | _, _, .ext _ _ => True
  | _, _, .extMut _ _ k => k.Coh T
  | _, _, .mk _ _ => True
  | _, _, .read _ => True
  | _, _, .assign _ _ k => k.Coh T
  | _, _, .case _ _ eP eQ => eP.Coh T ∧ eQ.Coh T
  | _, _, .put _ _ _ k => k.Coh T
  | _, _, .take (dflt := _) _ _ k => k.Coh T
  | _, _, .borrowShr _ body k => body.Coh T ∧ k.Coh T
  | _, _, .borrowMut _ body k => body.Coh T ∧ k.Coh T
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name _ body _ k =>
    (match T.get? name with
     | some f => f = ⟨name, ps, .pair r (.tup os), body⟩
     | none => body.Coh T) ∧ k.Coh T
  | _, _, .guard _ => True
  | _, _, .call m _ => nomatch m
  | _, _, .callRef m _ _ => nomatch m
  | _, _, .loop _ _ _ c body k => c.Coh T ∧ body.Coh T ∧ k.Coh T

/-- Every body of the table satisfies `Exp.Coh`. -/
def FnTable.Coh (T : FnTable) : Prop := ∀ n f, T.get? n = some f → f.body.Coh T

/-- The program's `init` and `step` satisfy `Exp.Coh`, and so does every body of the table. -/
def Program.Coh (p : Program) (T : FnTable) : Prop :=
  T.Coh ∧ p.init.Coh T ∧ p.step.Coh T

/-! ## Proofs of coherence site by site

`mp program` proves `Program.Coh` one call site at a time. `Exp.calls` lists the call sites of a
term in the order of `Exp.sites`, without entering callee bodies, each as the function it calls. A
site is right for the table when the table's function of its name is the site's, or when the name
is not in the table and the site's body is coherent. -/

/-- The call sites of a term, each as the function it calls, in the order of `Exp.sites`. -/
def Exp.calls : {Γ : List Ty} → {t : Ty} → Exp [] Γ t → List FnDef
  | _, _, .let_ e₁ e₂ => e₁.calls ++ e₂.calls
  | _, _, .ite _ e₁ e₂ => e₁.calls ++ e₂.calls
  | _, _, .callB (ps := ps) (r := r) name body _ => [⟨name, ps, r, body⟩]
  | _, _, .match_ _ eE eO => eE.calls ++ eO.calls
  | _, _, .extMut _ _ k => k.calls
  | _, _, .assign _ _ k => k.calls
  | _, _, .case _ _ eP eQ => eP.calls ++ eQ.calls
  | _, _, .put _ _ _ k => k.calls
  | _, _, .take (dflt := _) _ _ k => k.calls
  | _, _, .borrowShr _ body k => body.calls ++ k.calls
  | _, _, .borrowMut _ body k => body.calls ++ k.calls
  | _, _, .callRefB (ps := ps) (os := os) (r := r) name _ body _ k =>
    ⟨name, ps, .pair r (.tup os), body⟩ :: k.calls
  | _, _, .call m _ => nomatch m
  | _, _, .callRef m _ _ => nomatch m
  | _, _, .loop _ _ _ c body k => c.calls ++ body.calls ++ k.calls
  | _, _, _ => []

/-- A call site is right for the table: the table's function of its name is the site's, or the
name is not in the table and the site's body is coherent. -/
def FnTable.SiteOk (T : FnTable) (f : FnDef) : Prop :=
  T.get? f.name = some f ∨ (T.get? f.name = none ∧ f.body.Coh T)

/-- Every site of a list is right, as a chain of conjunctions that a list of proofs fills. -/
def FnTable.CallsOk (T : FnTable) : List FnDef → Prop
  | [] => True
  | f :: fs => T.SiteOk f ∧ T.CallsOk fs

theorem FnTable.callsOk_append (T : FnTable) :
    ∀ (l₁ l₂ : List FnDef), T.CallsOk (l₁ ++ l₂) ↔ T.CallsOk l₁ ∧ T.CallsOk l₂
  | [], _ => by simp [FnTable.CallsOk]
  | f :: l₁, l₂ => by simp [FnTable.CallsOk, FnTable.callsOk_append T l₁ l₂, and_assoc]

theorem FnTable.siteOk_coh {T : FnTable} {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r}
    (h : T.SiteOk ⟨name, ps, r, body⟩) :
    match T.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T := by
  rcases h with h | ⟨h, hb⟩ <;> simp only [h]; exact hb

/-- A term whose call sites are right for the table is coherent. -/
theorem Exp.coh_of_calls (T : FnTable) {Γ : List Ty} {t : Ty} (e : Exp [] Γ t)
    (h : T.CallsOk e.calls) : e.Coh T := by
  induction e <;>
    simp only [Exp.calls, Exp.Coh, FnTable.callsOk_append, FnTable.CallsOk, and_true] at h ⊢
  all_goals first
    | exact nomatch ‹FMem _ []›
    | trivial
    | exact FnTable.siteOk_coh h
    | exact ⟨FnTable.siteOk_coh h.1, by simp_all⟩
    | simp_all

/-- The names of the table's functions are pairwise different, so a function's name finds that
function. -/
def FnTable.Distinct (T : FnTable) : Prop := T.Pairwise fun f g => f.name ≠ g.name

/-- In a table of distinct names, every function is the one its name finds. -/
theorem FnTable.get?_of_mem (T : FnTable) (h : T.Distinct) (f : FnDef) (hf : f ∈ T) :
    T.get? f.name = some f := by
  unfold FnTable.get?
  induction T with
  | nil => cases hf
  | cons g T ih =>
    rcases List.mem_cons.1 hf with rfl | hm
    · simp
    · have hb : (g.name == f.name) = false := by simpa using List.rel_of_pairwise_cons h hm
      rw [List.find?_cons, hb]
      exact ih (List.Pairwise.of_cons h) hm

/-! ## Distinct names checked by the kernel

The kernel compares two strings by decoding their bytes, which is slow, so `mp program` proves the
names of its table distinct from their code points. It spells each name as a list of numbers, and
the kernel checks that the name is the string of those code points, that each number is the code
point of a character, and that a key computed from each list increases along the table. The key
of a string's code points is a function of the string, so strictly increasing keys make the names
distinct. The functions on lists of numbers apply the recursor of `List` directly, which the
kernel evaluates without the auxiliary terms of structural recursion. -/

/-- Whether a number is the code point of a character: below `0x110000` and not a surrogate. -/
def codeValid (n : Nat) : Bool := n.blt 0xd800 || (Nat.blt 0xdfff n && n.blt 0x110000)

/-- Whether every number of a list is the code point of a character. -/
noncomputable def codesValid (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun n _ v => codeValid n && v) l

/-- The key of a list of code points, the number whose digits in base `0x110001` are the code
points plus one, the first digit the least significant. -/
noncomputable def codesKey (l : List Nat) : Nat :=
  @List.rec Nat (fun _ => Nat) 0 (fun n _ k => Nat.add (Nat.mul k 0x110001) (Nat.succ n)) l

/-- The characters with the code points of a list. -/
noncomputable def charsOfCodes (l : List Nat) : List Char :=
  @List.rec Nat (fun _ => List Char) [] (fun n _ cs => Char.ofNat n :: cs) l

theorem charsOfCodes_eq : ∀ l : List Nat, charsOfCodes l = l.map Char.ofNat
  | [] => rfl
  | n :: l => congrArg (Char.ofNat n :: ·) (charsOfCodes_eq l)

/-- The string whose characters have the code points of a list. -/
noncomputable def String.ofCodes (l : List Nat) : String := String.ofList (charsOfCodes l)

/-- Every list holds code points of characters, and the keys of neighbouring lists increase. -/
noncomputable def codesSorted : List (List Nat) → Bool
  | a :: b :: r => codesValid a && Nat.blt (codesKey a) (codesKey b) && codesSorted (b :: r)
  | [a] => codesValid a
  | [] => true

theorem codeValid_toNat {n : Nat} (h : codeValid n = true) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by
    simp only [codeValid, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    unfold Nat.isValidChar; omega
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

/-- On code points of characters, the key is the key of the code points of the string. -/
theorem codesKey_ofCodes : ∀ {l : List Nat}, codesValid l = true →
    codesKey ((String.ofCodes l).toList.map Char.toNat) = codesKey l
  | [], _ => by simp [String.ofCodes, charsOfCodes_eq]
  | n :: l, h => by
    have h' : codeValid n = true ∧ codesValid l = true := by
      rw [← Bool.and_eq_true]; exact h
    have ih := codesKey_ofCodes h'.2
    simp only [String.ofCodes, String.toList_ofList, charsOfCodes_eq, List.map_cons] at ih ⊢
    change Nat.add (Nat.mul (codesKey _) _) _ = Nat.add (Nat.mul (codesKey _) _) _
    rw [ih, codeValid_toNat h'.1]

theorem codesSorted_pairwise : ∀ {cs : List (List Nat)}, codesSorted cs = true →
    (cs.Pairwise fun a b => codesKey a < codesKey b) ∧ ∀ a ∈ cs, codesValid a = true
  | [], _ => by simp
  | [a], h => by simpa [codesSorted] using h
  | a :: b :: r, h => by
    simp only [codesSorted, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hp, hv⟩ := codesSorted_pairwise h.2
    refine ⟨List.Pairwise.cons (fun x hx => ?_) hp, fun x hx => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1.2
      · exact Nat.lt_trans h.1.2 (List.rel_of_pairwise_cons hp hx)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h.1.1
      · exact hv x hx

/-- A table whose names are the strings of lists of code points that `codesSorted` accepts has
distinct names. -/
theorem FnTable.distinct_of_codes (T : FnTable) (cs : List (List Nat))
    (hn : T.map (·.name) = cs.map String.ofCodes) (hc : codesSorted cs = true) : T.Distinct := by
  obtain ⟨hp, hv⟩ := codesSorted_pairwise hc
  have hs : (cs.map String.ofCodes).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    refine hp.imp_of_mem fun {a b} ha hb hlt heq => ?_
    have := congrArg (fun s => codesKey (s.toList.map Char.toNat)) heq
    simp only [codesKey_ofCodes (hv a ha), codesKey_ofCodes (hv b hb)] at this
    omega
  rw [← hn, List.pairwise_map] at hs
  exact hs

/-- Every function of a list is coherent with the table, as a chain of conjunctions. -/
def FnTable.AllCoh (T : FnTable) : FnTable → Prop
  | [] => True
  | f :: fs => f.body.Coh T ∧ T.AllCoh fs

theorem FnTable.coh_of_all (T : FnTable) (h : T.AllCoh T) : T.Coh := by
  intro n f hf
  have hm : f ∈ T := List.mem_of_find?_eq_some hf
  suffices ∀ L : FnTable, T.AllCoh L → ∀ f ∈ L, f.body.Coh T from this T h f hm
  intro L hL
  induction L with
  | nil => intro f hf; cases hf
  | cons g L ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hL.1
    · exact ih hL.2 f hf


/-- What the compiler's frontend is given to lower each named function of a program once: the
table of the functions, the proof that the program's call sites agree with it, and the proof that
its names are distinct. -/
structure Compile.Table (p : Program) where
  T : FnTable
  coh : p.Coh T
  distinct : T.Distinct

end Millipede
