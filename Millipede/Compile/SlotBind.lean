module

public import Millipede.Compile.Lower

@[expose] public section

/-!
# Slot-resident binders found in one pass

`Exp.slotBind` decides whether the binder of a scope lives in frame slots, and it walks the whole
scope. The lowering asks it at every binder, so a function of `n` nested binders takes time
proportional to `n²`. `Exp.sbt` gathers its answers for every binder of a term into a tree that
follows the term, and `Exp.sbFast` computes the same tree in one pass.

The pass keeps one entry per variable of the context, from the outermost, which collects the three
facts that `slotBind` reads of that variable: that it is not addressed, that it is used as a view
only through its elements, and that a whole-word field of it is used. At each node it updates the
entries of the variables that the node itself mentions, and a node says nothing about a variable it
does not mention. When the pass leaves a binder's scope, the binder's entry holds its facts.

The facts about view variables depend on the tail mode in which the node is reached from the
binder. It is `none` at the scope's root and stays `none` along tails until a construct sets the
mode of one of its parts, as a `&mut` borrow does for its body, so the pass keeps the depth and
the mode of the last such construct.
-/

namespace Millipede

variable {fnSigs : List FSig}

open Flat

/-! ## The variables a node mentions -/

def Atom.vars {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Nat
  | .var m => [m.idx]
  | .lit _ => []

def Args.vars {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List Nat
  | _, .nil => []
  | _, .cons a as => a.vars ++ as.vars

def Place.vars {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Nat
  | _, .var m => [m.idx]
  | _, .field p _ => p.vars
  | _, .index (dflt := _) p j => p.vars ++ j.vars
  | _, .slot (dflt := _) p j => p.vars ++ j.vars
  | _, .range p lo len => p.vars ++ lo.vars ++ len.vars
  | _, .pair2 (dflt := _) p j k => p.vars ++ j.vars ++ k.vars
  | _, .rangeS m lo len => m.idx :: lo.vars ++ len.vars
  | _, .pair2S (dflt := _) m j k => m.idx :: j.vars ++ k.vars

def Buf.vars {varTypes : List Ty} : Buf varTypes → List Nat
  | .const _ => []
  | .slice a lo len => a.vars ++ lo.vars ++ len.vars

def EArgs.vars {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → List Nat
  | _, .nil => []
  | _, .word a as => a.vars ++ as.vars
  | _, .bufIn b as => b.vars ++ as.vars
  | _, .bufOut as => as.vars
  | _, .sliceOut a lo cap as => a.vars ++ lo.vars ++ cap.vars ++ as.vars
  | _, .wordOut p as => p.vars ++ as.vars

def RArgs.vars {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → List Nat
  | _, _, .nil => []
  | _, _, .own a as => a.vars ++ as.vars
  | _, _, .shr p as => p.vars ++ as.vars
  | _, _, .mut p as => p.vars ++ as.vars

section
variable {varTypes : List Ty} {i : Nat}

theorem Atom.isVar_of_not_mem {t : Ty} {a : Atom varTypes t} (h : i ∉ a.vars) : a.isVar i = false := by
  cases a <;> simp only [Atom.vars, Atom.isVar, List.mem_singleton, List.not_mem_nil,
    beq_eq_false_iff_ne] at h ⊢ <;> first | rfl | exact Ne.symm h

theorem Args.mentions_of_not_mem {ps : List Ty} {as : Args varTypes ps} (h : i ∉ as.vars) :
    as.mentions i = false := by
  induction as <;> simp_all [Args.vars, Args.mentions, Atom.isVar_of_not_mem]

theorem Place.root_mem {t : Ty} (p : Place varTypes t) : p.root ∈ p.vars := by
  induction p <;> simp_all [Place.vars, Place.root]

theorem Place.root_ne_of_not_mem {t : Ty} {p : Place varTypes t} (h : i ∉ p.vars) : (p.root != i) = true := by
  have := p.root_mem; simp only [bne_iff_ne, ne_eq]; intro he; exact h (he ▸ this)

theorem Place.isVarAt_of_not_mem {t : Ty} {p : Place varTypes t} (h : i ∉ p.vars) :
    p.isVarAt i = false := by
  cases p <;> simp only [Place.vars, Place.isVarAt, List.mem_singleton, beq_eq_false_iff_ne] at h ⊢
  all_goals first | rfl | exact Ne.symm h

theorem Place.wordField_of_not_mem {t : Ty} {p : Place varTypes t} (h : i ∉ p.vars) :
    p.wordField i = false := by
  unfold Place.wordField
  split
  · rename_i m l; simp only [Place.vars, List.mem_singleton] at h
    simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; exact .inl (.inl (.inl (Ne.symm h)))
  · rfl

theorem Place.idxMentions_of_not_mem {t : Ty} {p : Place varTypes t} (h : i ∉ p.vars) :
    p.idxMentions i = false := by
  induction p <;> simp_all [Place.vars, Place.idxMentions, Atom.isVar_of_not_mem]

theorem Place.VSafe_of_not_mem {t : Ty} {p : Place varTypes t} (h : i ∉ p.vars) : p.VSafe i = true := by
  simp [Place.VSafe, Place.idxMentions_of_not_mem h, Place.isVarAt_of_not_mem h]

theorem EArgs.noAddr_of_not_mem {ps : List ExtParam} {as : EArgs varTypes ps} (h : i ∉ as.vars) :
    as.noAddr i = true := by
  induction as with
  | bufIn b as ih => cases b <;> simp_all [EArgs.vars, Buf.vars, EArgs.noAddr, Place.root_ne_of_not_mem]
  | _ => simp_all [EArgs.vars, EArgs.noAddr, Place.root_ne_of_not_mem]

theorem EArgs.VSafe_of_not_mem {ps : List ExtParam} {as : EArgs varTypes ps} (h : i ∉ as.vars) :
    as.VSafe i = true := by
  induction as with
  | bufIn b as ih =>
    cases b <;> simp_all [EArgs.vars, Buf.vars, EArgs.VSafe, Place.VSafe_of_not_mem,
      Atom.isVar_of_not_mem]
  | _ => simp_all [EArgs.vars, EArgs.VSafe, Place.VSafe_of_not_mem, Atom.isVar_of_not_mem]

theorem RArgs.noAddr_of_not_mem {ps os : List Ty} {as : RArgs varTypes ps os} (h : i ∉ as.vars) :
    as.noAddr i = true := by
  induction as <;> simp_all [RArgs.vars, RArgs.noAddr, Place.root_ne_of_not_mem]

theorem RArgs.VSafe_of_not_mem {ps os : List Ty} {as : RArgs varTypes ps os} (vok mok : Nat → Bool)
    (h : i ∉ as.vars) : ∀ j, as.VSafe i vok mok j = true := by
  induction as <;> intro j <;> simp_all [RArgs.vars, RArgs.VSafe, Place.VSafe_of_not_mem,
    Atom.isVar_of_not_mem]

end

/-! ## The facts of one variable -/

/-- What `slotBind` reads of a variable: it is not addressed, it is used as a view only through
its elements, and a whole-word field of it is used. -/
structure SF where
  na : Bool
  vs : Bool
  fu : Bool
deriving Inhabited

/-- Nothing is known against the variable. -/
def SF.one : SF := ⟨true, true, false⟩

/-- The facts of two parts of a term together. -/
def SF.and (a b : SF) : SF := ⟨a.na && b.na, a.vs && b.vs, a.fu || b.fu⟩

@[simp] theorem SF.and_one (a : SF) : a.and SF.one = a := by
  cases a; simp [SF.and, SF.one]

@[simp] theorem SF.one_and (a : SF) : SF.one.and a = a := by
  cases a; simp [SF.and, SF.one]

theorem SF.and_assoc (a b c : SF) : (a.and b).and c = a.and (b.and c) := by
  simp [SF.and, Bool.and_assoc, Bool.or_assoc]

theorem SF.and_self (a : SF) : a.and a = a := by
  cases a; simp [SF.and]

theorem SF.and_comm (a b : SF) : a.and b = b.and a := by
  simp [SF.and, Bool.and_comm, Bool.or_comm]

/-- The variable lives in frame slots when its type is slot-resident and its facts allow it, as
`Exp.slotBind` says. -/
def SF.bit (s : Ty) (f : SF) : Bool := s.slotTy && f.na && (!f.vs || f.fu)

/-! ## The tree of answers -/

/-- The answers of `slotBind` at the binders of a term, with one subtree per part of the term. -/
inductive SBT where
  | node (bs : List Bool) (cs : List SBT)

/-- The answer at binder `k` of the node. -/
def SBT.b : SBT → Nat → Bool
  | .node bs _, k => bs.getD k false

/-- The subtree of part `k` of the node. -/
def SBT.c : SBT → Nat → SBT
  | .node _ cs, k => cs.getD k (.node [] [])

/-- `slotBind` at every binder of the term, outside callee bodies. -/
def Exp.sbt : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT
  | _, _, .let_ e₁ e₂ => .node [e₂.slotBind] [e₁.sbt, e₂.sbt]
  | _, _, .ite _ e₁ e₂ => .node [] [e₁.sbt, e₂.sbt]
  | _, _, .match_ _ eE eO => .node [eE.slotBind, eO.slotBind] [eE.sbt, eO.sbt]
  | _, _, .extMut _ _ k => .node [k.slotBind] [k.sbt]
  | _, _, .assign _ _ k => .node [] [k.sbt]
  | _, _, .case _ _ eP eQ => .node [eP.slotBind, eQ.slotBind] [eP.sbt, eQ.sbt]
  | _, _, .put _ _ _ k => .node [] [k.sbt]
  | _, _, .take (dflt := _) _ _ k => .node [k.slotBind] [k.sbt]
  | _, _, .borrowShr _ body k => .node [] [body.sbt, k.sbt]
  | _, _, .borrowMut _ body k => .node [] [body.sbt, k.sbt]
  | _, _, .borrowMut2 _ body k => .node [] [body.sbt, k.sbt]
  | _, _, .callRefB _ _ _ _ k => .node [] [k.sbt]
  | _, _, .callRef _ _ k => .node [] [k.sbt]
  | _, _, .loop _ _ _ c body k => .node [] [c.sbt, body.sbt, k.sbt]
  | _, _, _ => .node [] []

/-! ## The pass -/

/-- The tail mode in which a node is reached from the binder of variable `ℓ`, counted from the
outermost, when the last construct on the way that sets a mode does so at depth `rd` with mode
`rt`. A binder below that construct reaches the node in mode `none`. -/
def tmOf (rd : Nat) (rt : Tl) (ℓ : Nat) : Tl := if ℓ + 1 ≤ rd then rt else .none

/-- The entries of the variables `vs` of a node at depth `d`, each joined with the node's own facts
`loc` about it. -/
def SF.upd (d rd : Nat) (rt : Tl) (loc : Nat → Tl → SF) (vs : List Nat) (acc : Array SF) :
    Array SF :=
  vs.foldl (fun acc i => if i < d then
    acc.modify (d - 1 - i) (fun f => f.and (loc i (tmOf rd rt (d - 1 - i)))) else acc) acc

/-- The facts of one binder's scope: the entry pushed for the binder, filled by the scope, and the
entries below it. -/
def SF.scope (go : Array SF → Array SF × SBT) (acc : Array SF) : Array SF × SBT × SF :=
  let r := go (acc.push SF.one)
  (r.1.pop, r.2, r.1.back?.getD SF.one)

/-- The facts of a scope of two binders, such as a loop's condition and body. -/
def SF.scope2 (go : Array SF → Array SF × SBT) (acc : Array SF) : Array SF × SBT :=
  let r := go ((acc.push SF.one).push SF.one)
  (r.1.pop.pop, r.2)

/-- The pass over a term at depth `varTypes.length`, with the depth and mode of the last construct
that sets a tail mode. It returns the entries and the tree of answers. -/
def Exp.sbGo : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Nat → Tl → Array SF → Array SF × SBT
  | _, _, .atom a, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !a.isVar i, false⟩) a.vars acc, .node [] [])
  | _, _, .let_ (s := s) e₁ e₂, d, rd, rt, acc =>
    let r₁ := e₁.sbGo d d .none acc
    let r₂ := SF.scope (e₂.sbGo (d + 1) rd rt.up) r₁.1
    (r₂.1, .node [r₂.2.2.bit s] [r₁.2, r₂.2.1])
  | _, _, .ite c e₁ e₂, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨true, !c.isVar i, false⟩) c.vars acc
    let r₁ := e₁.sbGo d rd rt acc
    let r₂ := e₂.sbGo d rd rt r₁.1
    (r₂.1, .node [] [r₁.2, r₂.2])
  | _, _, .prim _ args, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !args.mentions i, false⟩) args.vars acc, .node [] [])
  | _, _, .callB _ _ args, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !args.mentions i, false⟩) args.vars acc, .node [] [])
  | _, _, .call _ args, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !args.mentions i, false⟩) args.vars acc, .node [] [])
  | _, _, .callRef _ args k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨args.noAddr i,
      args.VSafe i (fun _ => false) (fun _ => false) 0, false⟩) args.vars acc
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) acc
    (rk.1, .node [] [rk.2.1])
  | _, _, .ok a, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !a.isVar i, false⟩) a.vars acc, .node [] [])
  | _, _, .err a, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨true, !a.isVar i, false⟩) a.vars acc, .node [] [])
  | _, _, .match_ (ε := ε) (α := α) s eE eO, d, rd, rt, acc =>
    let acc := SF.upd d rd rt
      (fun i _ => ⟨!s.isVar i || Ty.slotSum ε α, !s.isVar i, false⟩) s.vars acc
    let rE := SF.scope (eE.sbGo (d + 1) rd rt.up) acc
    let rO := SF.scope (eO.sbGo (d + 1) rd rt.up) rE.1
    (rO.1, .node [rE.2.2.bit ε, rO.2.2.bit α] [rE.2.1, rO.2.1])
  | _, _, .ext _ args, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨args.noAddr i, args.VSafe i, false⟩) args.vars acc,
      .node [] [])
  | _, _, .extMut _ args k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨args.noAddr i, args.VSafe i, false⟩) args.vars acc
    let r := SF.scope (k.sbGo (d + 1) rd rt.up) acc
    (r.1, .node [r.2.2.bit .u64] [r.2.1])
  | _, _, .mk c args, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i tm => ⟨true, (Exp.mk (fnSigs := fnSigs) c args).VSafe i tm, false⟩) args.vars acc,
      .node [] [])
  | _, _, .read p, d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨p.root != i || p.wordField i, p.VSafe i, p.wordField i⟩)
      p.vars acc, .node [] [])
  | _, _, .assign p a k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ =>
      ⟨p.root != i || p.isVarAt i || p.wordField i, p.VSafe i && !a.isVar i, p.wordField i⟩)
      (p.vars ++ a.vars) acc
    let r := k.sbGo d rd rt acc
    (r.1, .node [] [r.2])
  | _, _, .case (p := pt) (q := qt) s sp eP eQ, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨!s.isVar i || sp.slotOk, !s.isVar i, false⟩)
      s.vars acc
    let rP := SF.scope (eP.sbGo (d + 1) rd rt.up) acc
    let rQ := SF.scope (eQ.sbGo (d + 1) rd rt.up) rP.1
    (rQ.1, .node [rP.2.2.bit pt, rQ.2.2.bit qt] [rP.2.1, rQ.2.1])
  | _, _, .put p j a k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ =>
      ⟨p.root != i, p.VSafe i && !j.isVar i && !a.isVar i, false⟩) (p.vars ++ j.vars ++ a.vars) acc
    let r := k.sbGo d rd rt acc
    (r.1, .node [] [r.2])
  | _, _, .take (t := t) (dflt := _) p j k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨p.root != i, p.VSafe i && !j.isVar i, false⟩)
      (p.vars ++ j.vars) acc
    let r := SF.scope (k.sbGo (d + 1) rd rt.up) acc
    (r.1, .node [r.2.2.bit t] [r.2.1])
  | _, _, .borrowShr p body k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨p.root != i, p.VSafe i, false⟩) p.vars acc
    let rb := SF.scope (body.sbGo (d + 1) (d + 1) .none) acc
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) rb.1
    (rk.1, .node [] [rb.2.1, rk.2.1])
  | _, _, .borrowMut (t := t) (u := u) p body k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨p.root != i, p.VSafe i, false⟩) p.vars acc
    let rb := SF.scope (body.sbGo (d + 1) (d + 1) (borrowTl u t)) acc
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) rb.1
    (rk.1, .node [] [rb.2.1, rk.2.1])
  | _, _, .borrowMut2 (t := t) (u := u) p body k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨p.root != i, p.VSafe i, false⟩) p.vars acc
    let rb := SF.scope2 (body.sbGo (d + 2) (d + 2) (borrowTl2 u t)) acc
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) rb.1
    (rk.1, .node [] [rb.2, rk.2.1])
  | _, _, .callRefB (r := r) _ _ body args k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨args.noAddr i,
      args.VSafe i (fun j => body.VSafe j (.split r.size (args.comps r)))
        (fun j => body.VSafe j (.split r.size (args.comps r)) &&
          body.HBx j ((args.mutIdx 0).filter (j < ·))) 0, false⟩) args.vars acc
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) acc
    (rk.1, .node [] [rk.2.1])
  | _, _, .guard (.valid p _), d, rd, rt, acc =>
    (SF.upd d rd rt (fun i _ => ⟨p.root != i, p.VSafe i, false⟩) p.vars acc, .node [] [])
  | _, _, .loop (s := s) _ cs init c body k, d, rd, rt, acc =>
    let acc := SF.upd d rd rt (fun i _ => ⟨true, !init.isVar i &&
      (!cs.idxs.contains i || body.HBx (i + 2) ((cs.after i).map (· + 2))), false⟩)
      (init.vars ++ cs.idxs) acc
    let rc := SF.scope2 (c.sbGo (d + 2) (d + 2) .none) acc
    let rb := SF.scope2 (body.sbGo (d + 2) (d + 2) (.split s.size (cs.comps s))) rc.1
    let rk := SF.scope (k.sbGo (d + 1) rd rt.up) rb.1
    (rk.1, .node [] [rc.2, rb.2, rk.2.1])

/-- `Exp.sbt` in one pass. -/
def Exp.sbFast {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : SBT :=
  (e.sbGo varTypes.length 0 .none (Array.replicate varTypes.length SF.one)).2

/-! ## The pass computes the answers -/

/-- `f` maps every array of `d` entries to one of `d` entries, joining entry `ℓ` with `g ℓ`. -/
def SF.Spec (d : Nat) (f : Array SF → Array SF) (g : Nat → SF) : Prop :=
  ∀ acc : Array SF, acc.size = d → (f acc).size = d ∧ ∀ ℓ < d, (f acc)[ℓ]? = acc[ℓ]?.map (·.and (g ℓ))

private theorem ite_eq_left' {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

namespace SF.Spec

variable {d : Nat}

theorem comp {f₁ f₂ : Array SF → Array SF} {g₁ g₂ : Nat → SF} (h₁ : SF.Spec d f₁ g₁)
    (h₂ : SF.Spec d f₂ g₂) : SF.Spec d (fun a => f₂ (f₁ a)) (fun ℓ => (g₁ ℓ).and (g₂ ℓ)) := by
  intro acc hs
  obtain ⟨s₁, e₁⟩ := h₁ acc hs
  obtain ⟨s₂, e₂⟩ := h₂ _ s₁
  refine ⟨s₂, fun ℓ hℓ => ?_⟩
  rw [e₂ ℓ hℓ, e₁ ℓ hℓ, Option.map_map]
  congr 1; funext x; simp [SF.and_assoc]

theorem congr {f : Array SF → Array SF} {g g' : Nat → SF} (h : SF.Spec d f g)
    (hg : ∀ ℓ < d, g ℓ = g' ℓ) : SF.Spec d f g' := by
  intro acc hs
  obtain ⟨s₁, e₁⟩ := h acc hs
  exact ⟨s₁, fun ℓ hℓ => by rw [e₁ ℓ hℓ, hg ℓ hℓ]⟩

theorem id : SF.Spec d (fun a => a) (fun _ => SF.one) := fun _ hs =>
  ⟨hs, fun _ _ => by simp⟩

theorem upd (rd : Nat) (rt : Tl) {loc : Nat → Tl → SF} {vs : List Nat}
    (hn : ∀ i, i ∉ vs → ∀ tm, loc i tm = SF.one) :
    SF.Spec d (SF.upd d rd rt loc vs) (fun ℓ => loc (d - 1 - ℓ) (tmOf rd rt ℓ)) := by
  -- each entry is joined once for every time its variable occurs, and joining is idempotent
  let F := fun (acc : Array SF) (i : Nat) => if i < d then
    acc.modify (d - 1 - i) (fun f => f.and (loc i (tmOf rd rt (d - 1 - i)))) else acc
  suffices H : ∀ (l : List Nat) (acc : Array SF), acc.size = d →
      (l.foldl F acc).size = d ∧ ∀ ℓ < d, (l.foldl F acc)[ℓ]? =
        acc[ℓ]?.map (fun f => if d - 1 - ℓ ∈ l then f.and (loc (d - 1 - ℓ) (tmOf rd rt ℓ)) else f) by
    intro acc hs
    obtain ⟨h1, h2⟩ := H vs acc hs
    refine ⟨h1, fun ℓ hℓ => ?_⟩
    show (vs.foldl F acc)[ℓ]? = _
    rw [h2 ℓ hℓ]
    congr 1; funext f
    split
    · rfl
    · rename_i hm; simp only [hn _ hm, SF.and_one]
  intro l
  induction l with
  | nil => intro acc hs; exact ⟨hs, fun ℓ _ => by simp⟩
  | cons i l ih =>
    intro acc hs
    simp only [List.foldl_cons]
    have hs' : (F acc i).size = d := by
      simp only [F]; split <;> simp [hs]
    obtain ⟨h1, h2⟩ := ih _ hs'
    refine ⟨h1, fun ℓ hℓ => ?_⟩
    rw [h2 ℓ hℓ]
    by_cases hi : i < d
    · simp only [F, hi, ite_true, Array.getElem?_modify]
      by_cases he : d - 1 - i = ℓ
      · have hi' : i = d - 1 - ℓ := by omega
        subst hi'
        cases acc[ℓ]? <;> simp [he, SF.and_assoc, SF.and_self] <;> split <;> simp [SF.and_assoc, SF.and_self]
      · have hne : d - 1 - ℓ ≠ i := by omega
        simp only [he, ite_false, List.mem_cons, hne, false_or]
    · have hne : d - 1 - ℓ ≠ i := by omega
      simp only [F, hi, ite_false, List.mem_cons, hne, false_or]

theorem scope {go : Array SF → Array SF × SBT} {g : Nat → SF}
    (h : SF.Spec (d + 1) (fun a => (go a).1) g) : SF.Spec d (fun a => (SF.scope go a).1) g := by
  intro acc hs
  obtain ⟨s₁, e₁⟩ := h (acc.push SF.one) (by simp [hs])
  refine ⟨by simp [SF.scope, s₁], fun ℓ hℓ => ?_⟩
  simp only [SF.scope, Array.getElem?_pop, s₁, show ℓ < d + 1 - 1 by omega, ite_true]
  rw [e₁ ℓ (by omega), Array.getElem?_push]
  simp [show ℓ ≠ acc.size by omega]

theorem scope_bit {go : Array SF → Array SF × SBT} {g : Nat → SF}
    (h : SF.Spec (d + 1) (fun a => (go a).1) g) {acc : Array SF} (hs : acc.size = d) :
    (SF.scope go acc).2.2 = g d := by
  obtain ⟨s₁, e₁⟩ := h (acc.push SF.one) (by simp [hs])
  simp only [SF.scope, Array.back?_eq_getElem?, s₁, Nat.add_sub_cancel]
  rw [e₁ d (by omega), Array.getElem?_push]
  simp [hs]

theorem scope2 {go : Array SF → Array SF × SBT} {g : Nat → SF}
    (h : SF.Spec (d + 2) (fun a => (go a).1) g) : SF.Spec d (fun a => (SF.scope2 go a).1) g := by
  intro acc hs
  obtain ⟨s₁, e₁⟩ := h ((acc.push SF.one).push SF.one) (by simp [hs])
  refine ⟨by simp [SF.scope2, s₁], fun ℓ hℓ => ?_⟩
  simp only [SF.scope2, Array.getElem?_pop, Array.size_pop, s₁]
  rw [ite_eq_left' (show ℓ < d + 2 - 1 - 1 by omega), ite_eq_left' (show ℓ < d + 2 - 1 by omega),
    e₁ ℓ (by omega), Array.getElem?_push,
    Array.getElem?_push]
  simp [show ℓ ≠ acc.size by omega, show ℓ ≠ acc.size + 1 by omega]

end SF.Spec

theorem tmOf_up (rd : Nat) (rt : Tl) (ℓ : Nat) : tmOf rd rt.up ℓ = (tmOf rd rt ℓ).up := by
  unfold tmOf; split <;> rfl

theorem tmOf_reset (r : Nat) (rt : Tl) {ℓ : Nat} (h : ℓ < r) : tmOf r rt ℓ = rt := by
  simp [tmOf, show ℓ + 1 ≤ r by omega]

@[simp] theorem tmOf_none (r ℓ : Nat) : tmOf r .none ℓ = .none := by
  unfold tmOf; split <;> rfl

theorem tmOf_new {rd : Nat} (rt : Tl) {d : Nat} (h : rd ≤ d) : tmOf rd rt d = .none := by
  simp [tmOf, show ¬ d + 1 ≤ rd by omega]

/-- The facts that `slotBind` reads of variable `i` in term `e` reached in mode `tm`. -/
def Exp.sf {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (i : Nat) (tm : Tl) : SF :=
  ⟨e.noAddr i, e.VSafe i tm, e.fieldUse i⟩

theorem SF.bit_eq {varTypes : List Ty} {s t : Ty} (e : Exp fnSigs (s :: varTypes) t) :
    SF.bit s (e.sf 0 .none) = e.slotBind := by
  simp [SF.bit, Exp.sf, Exp.slotBind, Bool.and_assoc]

/-- What the pass computes of a term: each entry `ℓ` joined with the facts of its variable, and the
tree of answers. -/
def Exp.SBSpec {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (rd : Nat) (rt : Tl) : Prop :=
  SF.Spec varTypes.length (fun acc => (e.sbGo varTypes.length rd rt acc).1)
    (fun ℓ => e.sf (varTypes.length - 1 - ℓ) (tmOf rd rt ℓ)) ∧
  ∀ acc : Array SF, acc.size = varTypes.length → (e.sbGo varTypes.length rd rt acc).2 = e.sbt

theorem mk_VSafe_of_not_mem {varTypes ps : List Ty} {t : Ty} {c : Ctor ps t} {args : Args varTypes ps} {i : Nat}
    (h : i ∉ args.vars) (tm : Tl) : (Exp.mk (fnSigs := fnSigs) c args).VSafe i tm = true := by
  unfold Exp.VSafe
  split
  · rename_i a _ _; simp only [Args.vars, List.mem_append, not_or] at h
    simp [Atom.isVar_of_not_mem h.1]
  · simp [Args.mentions_of_not_mem h]

section
variable {varTypes : List Ty} {s t : Ty}

/-- A scope of one binder reached along a tail. -/
theorem Exp.SBSpec.up {e : Exp fnSigs (s :: varTypes) t} {rd : Nat} {rt : Tl} (hrd : rd ≤ varTypes.length)
    (h : ∀ rd' rt', rd' ≤ (s :: varTypes).length → e.SBSpec rd' rt') :
    SF.Spec varTypes.length (fun a => (SF.scope (e.sbGo (varTypes.length + 1) rd rt.up) a).1)
      (fun ℓ => e.sf (varTypes.length - 1 - ℓ + 1) (tmOf rd rt ℓ).up) ∧
    ∀ acc : Array SF, acc.size = varTypes.length →
      (SF.scope (e.sbGo (varTypes.length + 1) rd rt.up) acc).2.1 = e.sbt ∧ (SF.scope (e.sbGo (varTypes.length + 1) rd rt.up) acc).2.2 = e.sf 0 .none := by
  obtain ⟨h₂, a₂⟩ := h rd rt.up (by simp; omega)
  simp only [List.length_cons] at h₂ a₂
  refine ⟨(SF.Spec.scope h₂).congr fun ℓ hℓ => ?_, fun acc hs => ⟨a₂ _ (by simp [hs]), ?_⟩⟩
  · simp only [tmOf_up, show varTypes.length + 1 - 1 - ℓ = varTypes.length - 1 - ℓ + 1 by omega]
  · rw [SF.Spec.scope_bit h₂ hs]; simp [tmOf_new _ hrd]

/-- A scope of one binder in which a construct sets the tail mode. -/
theorem Exp.SBSpec.reset {e : Exp fnSigs (s :: varTypes) t} (rt : Tl)
    (h : ∀ rd' rt', rd' ≤ (s :: varTypes).length → e.SBSpec rd' rt') :
    SF.Spec varTypes.length (fun a => (SF.scope (e.sbGo (varTypes.length + 1) (varTypes.length + 1) rt) a).1)
      (fun ℓ => e.sf (varTypes.length - 1 - ℓ + 1) rt) ∧
    ∀ acc : Array SF, acc.size = varTypes.length → (SF.scope (e.sbGo (varTypes.length + 1) (varTypes.length + 1) rt) acc).2.1 = e.sbt := by
  obtain ⟨h₂, a₂⟩ := h (varTypes.length + 1) rt (by simp)
  simp only [List.length_cons] at h₂ a₂
  refine ⟨(SF.Spec.scope h₂).congr fun ℓ hℓ => ?_, fun acc hs => a₂ _ (by simp [hs])⟩
  simp only [tmOf_reset _ _ (show ℓ < varTypes.length + 1 by omega),
    show varTypes.length + 1 - 1 - ℓ = varTypes.length - 1 - ℓ + 1 by omega]

/-- A scope of two binders in which a construct sets the tail mode. -/
theorem Exp.SBSpec.reset2 {s₂ : Ty} {e : Exp fnSigs (s₂ :: s :: varTypes) t} (rt : Tl)
    (h : ∀ rd' rt', rd' ≤ (s₂ :: s :: varTypes).length → e.SBSpec rd' rt') :
    SF.Spec varTypes.length (fun a => (SF.scope2 (e.sbGo (varTypes.length + 2) (varTypes.length + 2) rt) a).1)
      (fun ℓ => e.sf (varTypes.length - 1 - ℓ + 2) rt) ∧
    ∀ acc : Array SF, acc.size = varTypes.length → (SF.scope2 (e.sbGo (varTypes.length + 2) (varTypes.length + 2) rt) acc).2 = e.sbt := by
  obtain ⟨h₂, a₂⟩ := h (varTypes.length + 2) rt (by simp)
  simp only [List.length_cons] at h₂ a₂
  refine ⟨(SF.Spec.scope2 h₂).congr fun ℓ hℓ => ?_, fun acc hs => a₂ _ (by simp [hs])⟩
  simp only [tmOf_reset _ _ (show ℓ < varTypes.length + 2 by omega),
    show varTypes.length + 2 - 1 - ℓ = varTypes.length - 1 - ℓ + 2 by omega]

end

/-- Closes the equation of a node's facts with the facts of its parts. -/
macro "sf_eq" : tactic => `(tactic| (
  simp only [Exp.sf, SF.and, SF.one, Exp.noAddr, Exp.fieldUse, tmOf_none, Exp.VSafe,
    Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, Bool.and_assoc, Bool.or_assoc]
  try rfl))

/-- A node says nothing about a variable it does not mention. -/
macro "sf_one" : tactic => `(tactic| (
  intro i hi tm
  try simp only [List.mem_append, not_or] at hi
  simp_all [SF.one, Atom.isVar_of_not_mem, Args.mentions_of_not_mem, Place.root_ne_of_not_mem,
    Place.wordField_of_not_mem, Place.isVarAt_of_not_mem, Place.VSafe_of_not_mem,
    EArgs.noAddr_of_not_mem, EArgs.VSafe_of_not_mem, RArgs.noAddr_of_not_mem,
    RArgs.VSafe_of_not_mem, mk_VSafe_of_not_mem]))

theorem Exp.sbGo_spec : ∀ {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (rd : Nat) (rt : Tl),
    rd ≤ varTypes.length → e.SBSpec rd rt := by
  intro varTypes t e
  induction e with
  | @callRef varTypes ps os r u req m args k ihk =>
    intro rd rt hrd
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ => ⟨args.noAddr i,
      args.VSafe i (fun _ => false) (fun _ => false) 0, false⟩) (vs := args.vars) (by sf_one)
    refine ⟨(U.comp hk).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, (ak _ s₀).1]
  | atom a =>
    intro rd rt _
    refine ⟨(SF.Spec.upd rd rt fun i hi tm => ?_).congr fun ℓ _ => ?_, fun _ _ => rfl⟩
    · simp [Atom.isVar_of_not_mem hi, SF.one]
    · sf_eq
  | @let_ varTypes s t e₁ e₂ ih₁ ih₂ =>
    intro rd rt hrd
    obtain ⟨h₁, a₁⟩ := ih₁ varTypes.length .none (Nat.le_refl _)
    obtain ⟨h₂, a₂⟩ := Exp.SBSpec.up hrd ih₂
    refine ⟨(h₁.comp h₂).congr fun ℓ hℓ => ?_, fun acc hs => ?_⟩
    · sf_eq
    · have hs₁ := (h₁ acc hs).1
      simp only [Exp.sbGo, Exp.sbt, a₁ acc hs, (a₂ _ hs₁).1, (a₂ _ hs₁).2, SF.bit_eq]
  | prim _ _ | callB _ _ _ | call _ _ | ok _ | err _ | ext _ _ | mk _ _ | read _ =>
    intro rd rt _
    exact ⟨(SF.Spec.upd rd rt (by sf_one)).congr fun ℓ _ => by sf_eq, fun _ _ => rfl⟩
  | guard g =>
    cases g
    intro rd rt _
    exact ⟨(SF.Spec.upd rd rt (by sf_one)).congr fun ℓ _ => by sf_eq, fun _ _ => rfl⟩
  | @ite varTypes t c e₁ e₂ ih₁ ih₂ =>
    intro rd rt hrd
    obtain ⟨h₁, a₁⟩ := ih₁ rd rt hrd
    obtain ⟨h₂, a₂⟩ := ih₂ rd rt hrd
    have U := SF.Spec.upd (d := varTypes.length) rd rt
      (loc := fun i _ => ⟨true, !c.isVar i, false⟩) (vs := c.vars) (by sf_one)
    refine ⟨((U.comp h₁).comp h₂).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (h₁ _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, a₁ _ s₀, a₂ _ s₁]
  | @match_ varTypes ε α t s eE eO ihE ihO =>
    intro rd rt hrd
    obtain ⟨hE, aE⟩ := Exp.SBSpec.up hrd ihE
    obtain ⟨hO, aO⟩ := Exp.SBSpec.up hrd ihO
    have U := SF.Spec.upd (d := varTypes.length) rd rt
      (loc := fun i _ => ⟨!s.isVar i || Ty.slotSum ε α, !s.isVar i, false⟩) (vs := s.vars)
      (by sf_one)
    refine ⟨((U.comp hE).comp hO).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hE _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, (aE _ s₀).1, (aE _ s₀).2, (aO _ s₁).1, (aO _ s₁).2, SF.bit_eq]
  | @extMut varTypes u sig args k ih =>
    intro rd rt hrd
    obtain ⟨h, a⟩ := Exp.SBSpec.up hrd ih
    have U := SF.Spec.upd (d := varTypes.length) rd rt
      (loc := fun i _ => ⟨args.noAddr i, args.VSafe i, false⟩) (vs := args.vars) (by sf_one)
    refine ⟨(U.comp h).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, (a _ s₀).1, (a _ s₀).2, SF.bit_eq]
  | @assign varTypes t u p v k ih =>
    intro rd rt hrd
    obtain ⟨h, a⟩ := ih rd rt hrd
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i || p.isVarAt i || p.wordField i, p.VSafe i && !v.isVar i, p.wordField i⟩)
      (vs := p.vars ++ v.vars) (by sf_one)
    refine ⟨(U.comp h).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, a _ s₀]
  | @case varTypes t pt qt u s sp eP eQ ihP ihQ =>
    intro rd rt hrd
    obtain ⟨hP, aP⟩ := Exp.SBSpec.up hrd ihP
    obtain ⟨hQ, aQ⟩ := Exp.SBSpec.up hrd ihQ
    have U := SF.Spec.upd (d := varTypes.length) rd rt
      (loc := fun i _ => ⟨!s.isVar i || sp.slotOk, !s.isVar i, false⟩) (vs := s.vars) (by sf_one)
    refine ⟨((U.comp hP).comp hQ).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hP _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, (aP _ s₀).1, (aP _ s₀).2, (aQ _ s₁).1, (aQ _ s₁).2, SF.bit_eq]
  | @put varTypes t n u p j v k ih =>
    intro rd rt hrd
    obtain ⟨h, a⟩ := ih rd rt hrd
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i, p.VSafe i && !j.isVar i && !v.isVar i, false⟩) (vs := p.vars ++ j.vars ++ v.vars)
      (by sf_one)
    refine ⟨(U.comp h).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, a _ s₀]
  | @take varTypes t n u dflt p j k ih =>
    intro rd rt hrd
    obtain ⟨h, a⟩ := Exp.SBSpec.up hrd ih
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i, p.VSafe i && !j.isVar i, false⟩) (vs := p.vars ++ j.vars) (by sf_one)
    refine ⟨(U.comp h).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, (a _ s₀).1, (a _ s₀).2, SF.bit_eq]
  | @borrowShr varTypes t u v p body k ihb ihk =>
    intro rd rt hrd
    obtain ⟨hb, ab⟩ := Exp.SBSpec.reset .none ihb
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i, p.VSafe i, false⟩) (vs := p.vars) (by sf_one)
    refine ⟨((U.comp hb).comp hk).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hb _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, ab _ s₀, (ak _ s₁).1]
  | @borrowMut varTypes t u v p body k ihb ihk =>
    intro rd rt hrd
    obtain ⟨hb, ab⟩ := Exp.SBSpec.reset (borrowTl u t) ihb
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i, p.VSafe i, false⟩) (vs := p.vars) (by sf_one)
    refine ⟨((U.comp hb).comp hk).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hb _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, ab _ s₀, (ak _ s₁).1]
  | @borrowMut2 varTypes t u v p body k ihb ihk =>
    intro rd rt hrd
    obtain ⟨hb, ab⟩ := Exp.SBSpec.reset2 (borrowTl2 u t) ihb
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ =>
      ⟨p.root != i, p.VSafe i, false⟩) (vs := p.vars) (by sf_one)
    refine ⟨((U.comp hb).comp hk).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hb _ s₀).1
    simp only [Exp.sbGo, Exp.sbt, ab _ s₀, (ak _ s₁).1]
  | @callRefB varTypes ps os r u n req body args k _ ihk =>
    intro rd rt hrd
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ => ⟨args.noAddr i,
      args.VSafe i (fun j => body.VSafe j (.split r.size (args.comps r)))
        (fun j => body.VSafe j (.split r.size (args.comps r)) &&
          body.HBx j ((args.mutIdx 0).filter (j < ·))) 0, false⟩) (vs := args.vars) (by sf_one)
    refine ⟨(U.comp hk).congr fun ℓ hℓ => by sf_eq, fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    simp only [Exp.sbGo, Exp.sbt, (ak _ s₀).1]
  | @loop varTypes ts s u N cs init c body k ihc ihb ihk =>
    intro rd rt hrd
    obtain ⟨hc, ac⟩ := Exp.SBSpec.reset2 .none ihc
    obtain ⟨hb, ab⟩ := Exp.SBSpec.reset2 (.split s.size (cs.comps s)) ihb
    obtain ⟨hk, ak⟩ := Exp.SBSpec.up hrd ihk
    have U := SF.Spec.upd (d := varTypes.length) rd rt (loc := fun i _ => ⟨true, !init.isVar i &&
      (!cs.idxs.contains i || body.HBx (i + 2) ((cs.after i).map (· + 2))), false⟩)
      (vs := init.vars ++ cs.idxs) (by sf_one)
    refine ⟨(((U.comp hc).comp hb).comp hk).congr fun ℓ hℓ => by
      sf_eq; simp only [SF.mk.injEq, true_and, and_true]; ac_rfl,
      fun acc hs => ?_⟩
    have s₀ := (U acc hs).1
    have s₁ := (hc _ s₀).1
    have s₂ := (hb _ s₁).1
    simp only [Exp.sbGo, Exp.sbt, ac _ s₀, ab _ s₁, (ak _ s₂).1]

theorem Exp.sbFast_eq {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : e.sbFast = e.sbt :=
  (e.sbGo_spec 0 .none (Nat.zero_le _)).2 _ (by simp)

@[csimp] theorem Exp.sbt_eq_fast : @Exp.sbt = @Exp.sbFast := by
  funext _ varTypes t e; exact (Exp.sbFast_eq e).symm

/-! ## The lowering with the answers -/

/-- `Exp.slotNeed` with the answers of `slotBind` from the tree. -/
def Exp.slotNeedA : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT → Nat
  | _, _, .let_ (s := s) e₁ e₂, an =>
    if an.b 0 then max (e₁.slotNeedA (an.c 0)) (e₂.slotNeedA (an.c 1) + s.slotN)
      else max (e₁.slotNeedA (an.c 0)) (e₂.slotNeedA (an.c 1))
  | _, _, .ite _ e₁ e₂, an => max (e₁.slotNeedA (an.c 0)) (e₂.slotNeedA (an.c 1))
  | _, _, .match_ (ε := ε) (α := α) _ eE eO, an =>
    max (if an.b 0 then eE.slotNeedA (an.c 0) + ε.slotN else eE.slotNeedA (an.c 0))
      (if an.b 1 then eO.slotNeedA (an.c 1) + α.slotN else eO.slotNeedA (an.c 1))
  | _, _, .extMut _ _ k, an => if an.b 0 then k.slotNeedA (an.c 0) + 1 else k.slotNeedA (an.c 0)
  | _, _, .assign _ _ k, an => k.slotNeedA (an.c 0)
  | _, _, .case (p := pt) (q := qt) _ _ eP eQ, an =>
    max (if an.b 0 then eP.slotNeedA (an.c 0) + pt.slotN else eP.slotNeedA (an.c 0))
      (if an.b 1 then eQ.slotNeedA (an.c 1) + qt.slotN else eQ.slotNeedA (an.c 1))
  | _, _, .put _ _ _ k, an => k.slotNeedA (an.c 0)
  | _, _, .take (t := t) (dflt := _) _ _ k, an =>
    if an.b 0 then k.slotNeedA (an.c 0) + t.slotN else k.slotNeedA (an.c 0)
  | _, _, .borrowShr _ body k, an => max (body.slotNeedA (an.c 0)) (k.slotNeedA (an.c 1))
  | _, _, .borrowMut _ body k, an => max (body.slotNeedA (an.c 0)) (k.slotNeedA (an.c 1))
  | _, _, .borrowMut2 _ body k, an => max (body.slotNeedA (an.c 0)) (k.slotNeedA (an.c 1))
  | _, _, .callRefB _ _ _ _ k, an => k.slotNeedA (an.c 0)
  | _, _, .callRef _ _ k, an => k.slotNeedA (an.c 0)
  | _, _, .loop (s := s) _ _ _ c body k, an =>
    let A := if Exp.accSlot c body k then s.slotN else 0
    max (A + (if Exp.cntSlot c body then 1 else 0) +
        max (if c.Conf (.word FR) then max 1 (c.slotNeedA (an.c 0)) else c.slotNeedA (an.c 0))
          (if Exp.bodyW c body k then max s.slotN (body.slotNeedA (an.c 1))
            else body.slotNeedA (an.c 1)))
      (A + k.slotNeedA (an.c 2))
  | _, _, e, _ => e.slotNeed

theorem Exp.slotNeedA_eq {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : e.slotNeedA e.sbt = e.slotNeed := by
  induction e <;> simp only [Exp.slotNeedA, Exp.slotNeed, Exp.sbt, SBT.b, SBT.c, List.getD_cons_zero,
    List.getD_cons_succ, *]

/-- `Exp.slotNeed` with the answers of `slotBind` computed in one pass. -/
def Exp.slotNeedFast {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Nat := e.slotNeedA e.sbt

@[csimp] theorem Exp.slotNeed_eq_fast : @Exp.slotNeed = @Exp.slotNeedFast := by
  funext _ varTypes t e; exact (Exp.slotNeedA_eq e).symm

namespace Flat

/-- `lowerM` with the answers of `slotBind` given as the tree `an` and the number of frame slots
that the variables in `pos.locations` take given as the last argument. With the tree `e.sbt` and the
count `slotsIn pos.locations` the result is `lowerM e tm pos`, which `lowerMA_eq` states. -/
def lowerMA : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT → Tl → CodePos → Nat → (targets : List CallTarget := []) → Stmt
  | _, _, .atom (t := t) a, _, tm, ⟨locs, _, d⟩, _, _ =>
    .seq (.tick (.atom (tm.hb.atomW t)))
      (match tm with
       | .whole _ => .skip
       | .word k => atomSlots a locs k t.slotN
       | _ => atomTo a locs d)
  | _, _, .let_ (s := s) e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    if an.b 0 then
      -- a slot-resident binder's value goes to its frame slots from `FR + slotsIn locs`, computed
      -- straight into them when the bound term's tails allow it, and through memory and loads otherwise
      .seq (.tick .let_) (.seq (if e₁.Conf (.word (FR + sρ)) then
          lowerMA (targets := targets) e₁ (an.c 0) (.word (FR + sρ)) ⟨locs, n + s.size, n⟩ sρ
        else .seq (lowerMA (targets := targets) e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ)
            (ldSlots (scalarWidth s.size) (FR + sρ) (.slot BP) n s.slotN))
        (lowerMA (targets := targets) e₂ (an.c 1) tm.up ⟨.slot n (FR + sρ) s.slotN :: locs, n + s.size, d⟩ (Loc.nw (.slot n (FR + sρ) s.slotN) + sρ)))
    else
      .seq (.tick .let_) (.seq (lowerMA (targets := targets) e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ) (lowerMA (targets := targets) e₂ (an.c 1) tm.up ⟨.own n :: locs, n + s.size, d⟩ (Loc.nw (.own n) + sρ)))
  | _, _, .ite c e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick .ite) (.seq (atomWord c locs RT)
      (.ite (.slot RT) (lowerMA (targets := targets) e₁ (an.c 0) tm ⟨locs, n, d⟩ sρ) (lowerMA (targets := targets) e₂ (an.c 1) tm ⟨locs, n, d⟩ sρ)))
  | _, _, .prim (r := r) p args, _, tm, ⟨locs, _, d⟩, _, _ =>
    let pc := primCode p [.slot RX, .slot RY]
    .seq (.tick pc.1) (.seq (primLoad args locs)
      (match tm with
       | .word k => .bin pc.2.1 k pc.2.2.1 pc.2.2.2
       | _ => .seq (.bin pc.2.1 RT pc.2.2.1 pc.2.2.2)
          (.store (scalarWidth r.size) (.slot BP) (UInt64.ofNat d) (.slot RT))))
  | _, _, .callB (ps := ps) (r := r) name body args, _, tm, ⟨locs, n, d⟩, _, targets =>
    -- every parameter is a word in the callee's frame slots, a pointer parameter's word the address
    -- of its temporary at the watermark; a result that is not words goes through a result pointer
    let callee : CalleeFrame := callFrame body
    let q := slotsIn callee.paramLocs
    .seq (.tick (.call (ctxWords ps + width r)))
      (.seq (argsPass body.wordParam args locs n 0)
      (if body.wordRet then
        .seq (.call name (callee.firstFree + max r.slotN body.slotNeed)
            (.seq (.block BP) (lowerMA (targets := targets) body body.sbt (.word callee.firstFree) ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩ q))
            (retSlots callee.firstFree r.slotN)
            (callOpsB false ps) (match tm with | .word k => k | _ => REXT) callee.data)
          (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN)
      else
        .seq (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat
            (match tm with | .word _ => n + tempBytes body.wordParam ps 0 | _ => d))))
          (.seq (.call name (callee.firstFree + max 1 body.slotNeed)
            (.seq (.block BP) (sretBody ps.length (callee.paramBytes - 8) callee.paramBytes r.size
              (lowerMA (targets := targets) body body.sbt .none ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩ q)))
            [.slot RA] (callOpsB true ps) REXT callee.data)
          (match tm with
           | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + tempBytes body.wordParam ps 0) r.slotN
           | _ => .skip))))
  | _, _, .ok (ε := ε) (α := α) a, _, tm, ⟨locs, _, d⟩, _, _ =>
    .seq (.tick (.ctor (width (.result ε α)))) (resultCode ε α a 1 tm locs d)
  | _, _, .err (ε := ε) (α := α) a, _, tm, ⟨locs, _, d⟩, _, _ =>
    .seq (.tick (.ctor (width (.result ε α)))) (resultCode ε α a 0 tm locs d)
  | _, _, .match_ (ε := ε) (α := α) (t := t) s eE eO, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    -- the scrutinee is at `ls`, after a literal or a reference is copied to `n`; the payload is copied
    -- to the arm's variable at `n'` or loaded into its frame slots
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s locs n
    let n' := n + S
    match s.slotOf locs with
    | some k =>
      -- a slot-resident scrutinee: the tag is the low byte of its first word, the payload the words
      -- after it
      .seq (.tick (.match_ (width (.result ε α)))) (.seq (.bin .band RT (.slot k) (.imm 0xFF))
        (.ite (.slot RT)
          (slotArm (an.b 1) α (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerMA (targets := targets) eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
          (slotArm (an.b 0) ε (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerMA (targets := targets) eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ))))
    | none =>
    .seq (.tick (.match_ (width (.result ε α)))) (.seq (scrutPre s locs n) (.seq (.load .w8 RT (.slot BP) (UInt64.ofNat ls))
      (.ite (.slot RT)
        (memArm (an.b 1) α (FR + sρ) BP (ls + po) n'
          fun l => lowerMA (targets := targets) eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
        (memArm (an.b 0) ε (FR + sρ) BP (ls + po) n'
          fun l => lowerMA (targets := targets) eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ)))))
  | _, _, .ext sig args, _, tm, ⟨locs, _, d⟩, _, _ =>
    let out := extArgs args locs REXT
    .seq (.tick (.ext args.depth args.slices)) (.seq out.code
      (match tm with
       | .word k => .seq (.ext sig.sym sig.noreturn k out.record sig.flatC) .skip
       | _ => .seq (.ext sig.sym sig.noreturn RX out.record sig.flatC) (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RX))))
  | _, _, .extMut sig args k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    -- the result word goes to `n`, the continuation's variable, or to its frame slot; the slice is
    -- written in place
    let out := extArgs args locs REXT
    .seq (.tick (.ext args.depth args.slices)) (.seq out.code
      (if an.b 0 then
        .seq (.ext sig.sym sig.noreturn (FR + sρ) out.record sig.flatC)
          (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.slot n (FR + sρ) 1 :: locs, n + 8, d⟩ (Loc.nw (.slot n (FR + sρ) 1) + sρ))
      else .seq (.ext sig.sym sig.noreturn RX out.record sig.flatC)
        (.seq (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX))
          (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own n :: locs, n + 8, d⟩ (Loc.nw (.own n) + sρ)))))
  | _, _, .mk (ps := ps) (t := t) c args, _, tm, ⟨locs, _, d⟩, _, _ =>
    match tm, mkCode? c args locs d (tm.hb.mkW ps t) with
    | .none, some code => code
    | _, _ =>
    .seq (.tick (.ctor (tm.hb.mkW ps t)))
      (match tm with
       | .word k => if c.slotOk then ctorCode args c.plan locs k t.slotN else .skip
       | _ => .seq (argsTo args
          (match tm with
           | .split _ _ => c.plan.1.take 1
           | _ => c.plan.1) locs d)
        (match c.plan.2 with
         | some i => .store .w8 (.slot BP) (UInt64.ofNat d) (.imm (UInt64.ofNat i))
         | none => .skip))
  | _, _, .read (t := t) p, _, tm, ⟨locs, _, d⟩, _, _ =>
    .seq (.tick (.mem p.depth (width t)))
      (match p.slotField locs with
       | some (K, nw) =>
         -- a whole-word field of a slot-resident variable: its slots
         match tm with
         | .word k => movSlots k K (min t.slotN nw)
         | _ => stSlots (scalarWidth t.size) (.slot BP) d K (min t.slotN nw)
       | none =>
         match tm with
         | .word k => .seq (placeAddrD p locs).1
           (ldSlots (scalarWidth t.size) k (.slot RA) (placeAddrD p locs).2 t.slotN)
         | _ => placeRead p locs d)
  | _, _, .assign (t := t) p a k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    match p.slotOf locs with
    | some x => .seq (.tick (.mem p.depth (width t)))
      (.seq (atomSlots a locs x (locs.getD p.root default).nw) (lowerMA (targets := targets) k (an.c 0) tm ⟨locs, n, d⟩ sρ))
    | none =>
      match p.slotField locs with
      | some (K, nw) =>
        -- a whole-word field of a slot-resident variable: the atom's words into its slots
        .seq (.tick (.mem p.depth (width t))) (.seq (atomSlotsS a locs K (min t.slotN nw))
          (lowerMA (targets := targets) k (an.c 0) tm ⟨locs, n, d⟩ sρ))
      | none =>
        .seq (.tick (.mem p.depth (width t))) (.seq (assignW p a locs n) (lowerMA (targets := targets) k (an.c 0) tm ⟨locs, n, d⟩ sρ))
  | _, _, .case (t := t) (p := pt) (q := qt) (u := u) s sp eP eQ, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s locs n
    let n' := n + t.size
    match s.slotOf locs with
    | some k =>
      -- a slot-resident scrutinee: the tag is the low byte of its first word, the payload the words
      -- after it, and the rest either those words or the whole value's
      .seq (.tick (.match_ (width t))) (.seq (.bin .band RT (.slot k) (.imm 0xFF))
        (.seq (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag)))
        (.ite (.slot RX)
          (slotArm (an.b 0) pt (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerMA (targets := targets) eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
          (slotArm (an.b 1) qt (FR + sρ) (k + sp.restOff) (s.slotNw locs - sp.restOff) n'
            fun l => lowerMA (targets := targets) eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ)))))
    | none =>
    .seq (.tick (.match_ (width t))) (.seq (scrutPre s locs n) (.seq (.load .w8 RT (.slot BP) (UInt64.ofNat ls))
      (.seq (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag)))
      (.ite (.slot RX)
        (memArm (an.b 0) pt (FR + sρ) BP (ls + po) n'
          fun l => lowerMA (targets := targets) eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
        (restArm sp.mode (an.b 1) qt (FR + sρ) sp.tag ls po n'
          fun l => lowerMA (targets := targets) eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ))))))
  | _, _, .put (t := t) p i a k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick (.mem (p.depth + 1) (width t))) (.seq (atomTo a locs n)
      (.seq (placeAddr p locs) (.seq (elemAddr i locs t.size)
        (.seq (copyB (.slot BP) n (.slot RA) 0 t.size) (lowerMA (targets := targets) k (an.c 0) tm ⟨locs, n, d⟩ sρ)))))
  | _, _, .take (t := t) (dflt := _) p i k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick (.mem (p.depth + 1) (width t)))
      (.seq (placeAddr p locs) (.seq (elemAddr i locs t.size)
        (memArm (an.b 0) t (FR + sρ) RA 0 n fun l => lowerMA (targets := targets) k (an.c 0) tm.up ⟨l :: locs, n + t.size, d⟩ (Loc.nw (l) + sρ))))
  | _, _, .borrowShr (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick (.ref p.depth)) (.seq (borrowSet p locs n)
      (.seq (lowerMA (targets := targets) body (an.c 0) .none ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerMA (targets := targets) k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick (.ref p.depth)) (.seq (borrowSet p locs n)
      (.seq (lowerMA (targets := targets) body (an.c 0) (borrowTl u t) ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerMA (targets := targets) k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut2 (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    .seq (.tick (.ref p.depth)) (.seq (placeAddr p locs) (.seq (pairStore n)
      (.seq (lowerMA (targets := targets) body (an.c 0) (borrowTl2 u t) ⟨.ref (n + 8) :: .ref n :: locs, n + 16 + u.size, n + 16⟩
          (Loc.nw (.ref (n + 8)) + (Loc.nw (.ref n) + sρ)))
        (lowerMA (targets := targets) k (an.c 1) tm.up ⟨.own (n + 16) :: locs, n + 16 + u.size, d⟩ (Loc.nw (.own (n + 16)) + sρ)))))
  | _, _, .callRefB (ps := ps) (r := r) name _ body args k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let callee : CalleeFrame := callRefFrame body args
    let temps := args.temps body.wordParam 0
    let ops := callOpsR r ps
    let code := lowerMA (targets := targets) body body.sbt (callTl r args) ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩
        (slotsIn callee.paramLocs)
    .seq (.tick (.callR args.depth args.refs args.ownWords))
      (.seq (rargsPass body.wordParam args locs n)
      (if resPtr r then
        .seq (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat (n + temps))))
          (.seq (.call name (max ops.length (callee.firstFree + body.slotNeed))
              (.seq (.block BP) (sretBody (ops.length - FR - 1) (callee.paramBytes - 8)
                callee.paramBytes r.size code))
              [.slot RA] ops REXT callee.data)
            (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else if refWordRet r then
        .seq (.call name (max ops.length (callee.firstFree + body.slotNeed))
            (.seq (.block BP) (.seq code
              (ldSlots (scalarWidth r.size) RX (.slot BP) callee.paramBytes r.slotN)))
            (retSlots RX r.slotN) ops REXT callee.data)
          (.seq (stSlots (scalarWidth r.size) (.slot BP) (n + temps) REXT r.slotN)
            (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else
        .seq (.call name (max ops.length (callee.firstFree + body.slotNeed))
            (.seq (.block BP) code) [] ops 0 callee.data)
          (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps, d⟩ (Loc.nw (.own (n + temps)) + sρ))))
  | _, _, .guard g, _, _, ⟨locs, _, d⟩, _, _ => .seq (.tick (.mem g.depth 0)) (guardCode g locs d)
  | _, _, .loop (s := s) N cs init c body k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    -- The accumulator is at `n`, which is the continuation's variable, so nothing is copied at the
    -- exit, or in frame slots. Above it are the loop's cells: the counter at `a` or in the counter
    -- variable's frame slot, the counter variable at `a + 8`, the condition at `a + 16` or in frame
    -- slot `T` after the loop variables', and the body's new accumulator at `a + 17` or in the slots
    -- from `T`. The body writes the carried variables and hands them back in place, so nothing is
    -- copied for them.
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlot c body k) locs n s.slotN
    let lc := cntLoc (Exp.cntSlot c body) (la :: locs) a
    let locs' := lc :: la :: locs
    let tmc := flagTl c (FR + slotsIn locs')
    let tmb := bodyTl cs c body k (FR + slotsIn locs')
    .seq (.tick (.loop (width s))) (.seq (accInit la init locs)
      (.seq (cntInit lc a)
      (.seq (.while
        (.seq (cntTest lc a N)
            (.ite (.slot RX)
              (.seq (cntEnter lc a)
                (.seq (lowerMA (targets := targets) c (an.c 0) tmc ⟨locs', m, a + 16⟩ (slotsIn locs'))
                  (.seq (flagLoad tmc a)
                    (.ite (.slot RX) .skip (.tick (.iter (width s)))))))
              .skip))
        (.slot RX)
        (.seq (.tick (.iter (width s))) (.seq (lowerMA (targets := targets) body (an.c 1) tmb ⟨locs', m, a + 17⟩ (slotsIn locs'))
          (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a)))))
        (lowerMA (targets := targets) k (an.c 2) tm.up ⟨la :: locs, a, d⟩ (Loc.nw (la) + sρ)))))
  | _, _, .call (r := r) m args, _, tm, pos, _, targets => callSigCode (targets.getD m.idx default) r args tm pos
  | _, _, .callRef (ps := ps) (r := r) m args k, an, tm, ⟨locs, n, d⟩, sρ, targets =>
    let tg := targets.getD m.idx default
    let c := tg.conv
    let temps := args.temps c.wordParam 0
    .seq (.tick (.callR args.depth args.refs args.ownWords))
      (.seq (rargsPass c.wordParam args locs n)
      (if c.retPtr then
        .seq (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat (n + temps))))
          (.seq (.call tg.sym (sigFrame c ps r) .skip (sigRet c r) (sigOps c ps) REXT 0)
            (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩
              (Loc.nw (.own (n + temps)) + sρ)))
      else
        .seq (.call tg.sym (sigFrame c ps r) .skip (sigRet c r) (sigOps c ps) REXT 0)
          (.seq (stSlots (scalarWidth r.size) (.slot BP) (n + temps) REXT r.slotN)
            (lowerMA (targets := targets) k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩
              (Loc.nw (.own (n + temps)) + sρ)))))




theorem slotsIn_cons' (l : Loc) (locs : List Loc) : l.nw + slotsIn locs = slotsIn (l :: locs) := rfl

theorem lowerMA_eq {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) {targets : List CallTarget} :
    ∀ tm locs n d, lowerMA e e.sbt tm ⟨locs, n, d⟩ (slotsIn locs) targets = lowerM e tm ⟨locs, n, d⟩ targets := by
  induction e <;> intro tm locs n d
  all_goals
    simp only [lowerMA, lowerM, Exp.sbt, SBT.b, SBT.c, List.getD_cons_zero, List.getD_cons_succ,
      slotsIn_cons', *] <;> rfl

/-- `lower` with the answers of `slotBind` computed in one pass for each term. -/
def lowerFast (p : Program) : Except String Prog :=
  if p.init.memOk && p.step.memOk
  then
    let S := p.State.size
    let ai := p.init.sbt
    let as := p.step.sbt
    let sc := if p.step.Conf (.whole 0) then lowerMA p.step as (.whole 0) ⟨[.own 0], S, 0⟩ (slotsIn [.own 0])
      else .seq (lowerMA p.step as .none ⟨[.own 0], S + S, S⟩ (slotsIn [.own 0])) (copyM S 0 S)
    .ok ⟨.seq (.block BP) (.seq (lowerMA p.init ai .none ⟨[], S, 0⟩ (slotsIn [])) (.while .skip (.imm 1) sc)),
      FR + max (p.init.slotNeedA ai) (p.step.slotNeedA as)⟩
  else lower p

@[csimp] theorem lower_eq_fast : @lower = @lowerFast := by
  funext p
  unfold lowerFast
  split
  · rename_i h
    simp only [lower, h, ite_true, lowerProg, stepCode, lowerMA_eq, Exp.slotNeedA_eq]
  · rfl

end Flat

end Millipede
