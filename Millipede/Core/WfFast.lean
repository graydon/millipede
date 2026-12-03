module

public import Millipede.Core.Wf

@[expose] public section

/-!
# The checker in time proportional to the term

`Exp.chk` is a second borrow and linearity checker whose kernel evaluation takes time that grows
with the size of the term itself and, for each access to a variable, with the logarithm of the
number of variables in scope. `mp def` proves `f.wf` by kernel evaluation of `Exp.chk`, and
`Exp.chk_sound` in `WfFastSound.lean` says that a term it accepts passes `Exp.check`.

`Exp.check` makes every binder read-only when it enters a block, by rewriting the whole state, and
compares whole states where two arms join. `Exp.chk` records with each binder the depth of the
deepest block in which it may be written, so entering a block increments one number. With the
state after a term it returns a count `d` such that the term changed nothing but the `moved`
flags of the first `d` binders, so a join compares only those binders and leaving a block copies
back only their flags. Its state is a random-access list, in which reading a binder, pushing one
and popping one do not walk the whole state.

`Exp.chk` does not enter the body of a callee, which passes the checker at its own definition.
`Exp.sites` lists the call sites of a term, each with the callee's body and the binders that
`Exp.check` checks it with. For a call with reference arguments these binders depend on the
argument modes and on whether each argument is a slice view.

## Theorem map

This file defines the fast checker and the call sites and states no theorem. `Exp.chk_sound` in
`WfFastSound.lean` is its soundness theorem.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs}

/-- The fast checker's state of one binder. It is a `BS` in which the flag `writable` is replaced by
`writeDepth`, the depth of the deepest block in which the binder may be written. This is data, which
the fast checker computes with. -/
structure FB where
  /-- how the binder holds its value: owned, `&` or `&mut` -/
  mode : Mode
  /-- whether the binder's type is linear -/
  lin : Bool
  /-- whether the binder's value has been moved out -/
  moved : Bool
  /-- the depth of the deepest block in which the binder may be written -/
  writeDepth : Nat
  /-- the loans currently taken of places rooted at the binder -/
  loans : List Loan
  /-- whether the binder is a slice view, which is a pointer at the machine -/
  view : Bool
deriving DecidableEq, Repr

namespace FB

/-- A fresh binder, writable in the block at depth `cur` unless it is a shared reference. -/
def fresh (cur : Nat) (m : Mode) (lin : Bool) : FB := ⟨m, lin, false, cur, [], false⟩

/-- The `BS` that a binder stands for in a block at depth `cur`. -/
def abs (cur : Nat) (b : FB) : BS :=
  { mode := b.mode, lin := b.lin, moved := b.moved, writable := b.mode != .shr && decide (cur ≤ b.writeDepth),
    loans := b.loans, view := b.view }

/-- A binder may go out of scope when it is a reference, not linear, or already moved. -/
def done (b : FB) : Bool := b.mode == .shr || !b.lin || b.moved

/-- Accesses `path` under a binder in a block at depth `cur`, as `BS.access` does. -/
def access (cur : Nat) (b : FB) (path : List Sel) (a : Acc) : Option FB :=
  if b.moved then none
  else if b.loans.any (fun l => Sel.overlap l.path path && (l.excl || a != .read)) then none
  else match a with
    | .read => some b
    | .write => if b.mode != .shr && decide (cur ≤ b.writeDepth) then some b else none
    | .move => if b.mode != .shr && path.isEmpty then some { b with moved := true } else none

end FB

/-! ## States

A state is a random-access list, a list of complete binary trees whose sizes are of the form
`2^h - 1`, read in preorder from the first tree on. Binder `k`, counted from the innermost, is
found in a number of steps that grows as the logarithm of `k`, and pushing or popping a binder
takes one step. -/

/-- A complete binary tree of binder states. -/
inductive Tr where
  | leaf (x : FB)
  | node (x : FB) (l r : Tr)

/-- Binder `k` of a tree of `w` binders. -/
def Tr.get : Tr → Nat → Nat → Option FB
  | .leaf x, _, 0 => some x
  | .leaf _, _, _ + 1 => none
  | .node x _ _, _, 0 => some x
  | .node _ l r, w, k + 1 => if k < w / 2 then l.get (w / 2) k else r.get (w / 2) (k - w / 2)

/-- Applies `f` to binder `k` of a tree of `w` binders. -/
def Tr.modify : Tr → Nat → Nat → (FB → FB) → Tr
  | .leaf x, _, 0, f => .leaf (f x)
  | .leaf x, _, _ + 1, _ => .leaf x
  | .node x l r, _, 0, f => .node (f x) l r
  | .node x l r, w, k + 1, f =>
    if k < w / 2 then .node x (l.modify (w / 2) k f) r else .node x l (r.modify (w / 2) (k - w / 2) f)

/-- Whether every binder of a tree satisfies `p`. -/
def Tr.all (p : FB → Bool) : Tr → Bool
  | .leaf x => p x
  | .node x l r => p x && l.all p && r.all p

/-- A fast checker state, a list of trees, each with its number of binders. -/
abbrev St := List (Nat × Tr)

/-- Binder `k` of a state. -/
def St.get : St → Nat → Option FB
  | [], _ => none
  | (w, t) :: ts, k => if k < w then t.get w k else St.get ts (k - w)

/-- Applies `f` to binder `k` of a state. -/
def St.modify : St → Nat → (FB → FB) → St
  | [], _, _ => []
  | (w, t) :: ts, k, f =>
    if k < w then (w, t.modify w k f) :: ts else (w, t) :: St.modify ts (k - w) f

/-- Pushes a binder. -/
def St.cons (x : FB) : St → St
  | (w₁, t₁) :: (w₂, t₂) :: ts =>
    if w₁ == w₂ then (2 * w₁ + 1, .node x t₁ t₂) :: ts
    else (1, .leaf x) :: (w₁, t₁) :: (w₂, t₂) :: ts
  | ts => (1, .leaf x) :: ts

/-- Pops a binder. -/
def St.tail : St → St
  | [] => []
  | (_, .leaf _) :: ts => ts
  | (w, .node _ l r) :: ts => (w / 2, l) :: (w / 2, r) :: ts

/-- The state of a list of binders, the first one innermost. -/
def St.ofList (l : List FB) : St := l.foldr St.cons []

/-- Whether every binder of a state satisfies `p`. -/
def St.all (s : St) (p : FB → Bool) : Bool := List.all s fun (_, t) => t.all p

/-- Accesses `path` under binder number `k`. A read or a write changes nothing, so the state is
returned as it is. -/
def fAccess (cur : Nat) (st : St) (k : Nat) (p : List Sel) (a : Acc) : Option St :=
  match st.get k with
  | none => none
  | some b => match b.access cur p a with
    | none => none
    | some _b' => match a with
      | .move => some (st.modify k fun x => { x with moved := true })
      | _ => some st

/-- Adds a loan to binder number `k`. -/
def fAddLoan (st : St) (k : Nat) (l : Loan) : St :=
  st.modify k fun b => { b with loans := l :: b.loans }

/-- Pops a binder going out of scope, which must be `done`. -/
def fPop (st : St) : Option St :=
  match st.get 0 with
  | some b => if b.done then some st.tail else none
  | none => none

/-- Whether binder number `k` is a slice view binder. -/
def fIsView (st : St) (k : Nat) : Bool := (st.get k).any (·.view)

/-- The state after leaving a block that started from `o` and ended in `a`, in which the `d`
binders of `o` from number `i` on take their `moved` flags from `a`. It is the checker's state
after the block when the block changed nothing else of `o` but loans. -/
def fExit : Nat → Nat → St → St → St
  | 0, _, o, _ => o
  | d + 1, i, o, a =>
    fExit d (i + 1) (match a.get i with
      | some y => o.modify i fun x => { x with moved := y.moved }
      | none => o) a

/-- Sets the write depth of binder number `k` to `w`, and when `mv` holds marks it moved if it is
linear. This is what a loop body may do to a carried binder. -/
def fCarry (w : Nat) (mv : Bool) (st : St) (k : Nat) : St :=
  st.modify k fun b => { b with writeDepth := w, moved := b.moved || (mv && b.lin) }

/-- Whether the `d` binders of `a` from number `i` on equal those of `b` from number `j` on. -/
def topEq : Nat → St → Nat → St → Nat → Bool
  | 0, _, _, _, _ => true
  | d + 1, a, i, b, j => a.get i == b.get j && topEq d a (i + 1) b (j + 1)

/-- The initial state of a context, in which every binder is owned. -/
def St.ofCtx (varTypes : List Ty) : St := St.ofList (varTypes.map fun t => FB.fresh 0 .own t.linear)

/-- `refBinders` as a list of fast binder states. -/
def fRefL : List Ty → List Mode → List Bool → List FB
  | t :: ts, m :: ms, v :: vs => { FB.fresh 0 m t.linear with view := v } :: fRefL ts ms vs
  | _, _, _ => []

/-- `refBinders` as a fast checker state. -/
def fRef (ps : List Ty) (ms : List Mode) (vs : List Bool) : St := St.ofList (fRefL ps ms vs)

/-- One more than the largest de Bruijn index that an atom moves, which is 0 when it moves
nothing. -/
def Atom.dep {varTypes : List Ty} {t : Ty} : Atom varTypes t → Nat
  | .var m => if t.linear then m.idx + 1 else 0
  | .lit _ => 0

/-- Uses an atom, as `Atom.use` does. -/
def Atom.useF {varTypes : List Ty} {t : Ty} (cur : Nat) (st : St) : Atom varTypes t → Option St
  | .var m => fAccess cur st m.idx [] (if t.linear then .move else .read)
  | .lit _ => some st

/-- The largest `Atom.dep` of the arguments. -/
def Args.dep {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → Nat
  | _, .nil => 0
  | _, .cons a as => max a.dep as.dep

/-- Uses argument atoms, left to right. -/
def Args.useF {varTypes : List Ty} (cur : Nat) : {ps : List Ty} → St → Args varTypes ps → Option St
  | _, st, .nil => some st
  | _, st, .cons a as => do let st ← a.useF cur st; Args.useF cur st as

namespace Place
variable {varTypes : List Ty}

/-- The largest `Atom.dep` of the index atoms of a place. -/
def dep : {t : Ty} → Place varTypes t → Nat
  | _, .var _ => 0
  | _, .field p _ => p.dep
  | _, .index (dflt := _) p i => max p.dep i.dep
  | _, .slot (dflt := _) p i => max p.dep i.dep
  | _, .range p lo len => max p.dep (max lo.dep len.dep)
  | _, .pair2 (dflt := _) p i j => max p.dep (max i.dep j.dep)
  | _, .rangeS _ lo len => max lo.dep len.dep
  | _, .pair2S (dflt := _) _ i j => max i.dep j.dep

/-- Reads the index atoms of a place. -/
def useIdxF (cur : Nat) (pair : Bool) : {t : Ty} → St → Place varTypes t → Option St
  | _, st, .var _ => some st
  | _, st, .field p _ => p.useIdxF cur false st
  | _, st, .index (dflt := _) p i => do let st ← p.useIdxF cur false st; i.useF cur st
  | _, st, .slot (dflt := _) p i => do let st ← p.useIdxF cur false st; i.useF cur st
  | _, st, .range p lo len => do let st ← p.useIdxF cur false st; let st ← lo.useF cur st; len.useF cur st
  | _, st, .pair2 (dflt := _) p i j =>
    if pair then do let st ← p.useIdxF cur false st; let st ← i.useF cur st; j.useF cur st else none
  | _, st, .rangeS _ lo len => do let st ← lo.useF cur st; len.useF cur st
  | _, st, .pair2S (dflt := _) _ i j => if pair then do let st ← i.useF cur st; j.useF cur st else none

/-- A view place, as `Place.wholeView` decides. -/
def wholeViewF : {t : Ty} → St → Place varTypes t → Bool
  | _, st, .var m => fIsView st m.idx
  | _, _, .range _ _ _ => true
  | _, _, .rangeS _ _ _ => true
  | _, _, _ => false

/-- Accesses a place, as `Place.access` does. -/
def accessF {t : Ty} (cur : Nat) (st : St) (p : Place varTypes t) (a : Acc) (pair : Bool := false) :
    Option St := do
  let st ← p.useIdxF cur pair st
  fAccess cur st p.root p.path a

end Place

/-- The largest `Atom.dep` of the atoms of extern arguments. -/
def EArgs.dep {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Nat
  | _, .nil => 0
  | _, .word a as => max a.dep as.dep
  | _, .bufIn (.const _) as => as.dep
  | _, .bufIn (.slice a lo len) as => max (max a.dep (max lo.dep len.dep)) as.dep
  | _, .bufOut as => as.dep
  | _, .sliceOut a lo cap as => max (max a.dep (max lo.dep cap.dep)) as.dep
  | _, .wordOut p as => max p.dep as.dep

/-- Uses extern arguments, as `EArgs.use` does. -/
def EArgs.useF {varTypes : List Ty} (cur : Nat) : {ps : List ExtParam} → St → EArgs varTypes ps →
    Option St
  | _, st, .nil => some st
  | _, st, .word a as => do let st ← a.useF cur st; EArgs.useF cur st as
  | _, st, .bufIn (.const _) as => EArgs.useF cur st as
  | _, st, .bufIn (.slice a lo len) as => do
    let st ← lo.useF cur st; let st ← len.useF cur st; let st ← a.accessF cur st .read
    EArgs.useF cur st as
  | _, st, .bufOut as => EArgs.useF cur st as
  | _, st, .sliceOut a lo cap as => do
    let st ← lo.useF cur st; let st ← cap.useF cur st; let st ← a.accessF cur st .write
    EArgs.useF cur st as
  | _, st, .wordOut p as => do let st ← p.accessF cur st .write; EArgs.useF cur st as

/-- The largest `Atom.dep` of the atoms of call arguments and of the index atoms of their
places. -/
def RArgs.dep {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat
  | _, _, .nil => 0
  | _, _, .own a as => max a.dep as.dep
  | _, _, .shr p as => max p.dep as.dep
  | _, _, .mut p as => max p.dep as.dep

/-- The accesses of call arguments, as `RArgs.use` makes them. -/
def RArgs.useF {varTypes : List Ty} (cur : Nat) : {ps os : List Ty} → St → RArgs varTypes ps os →
    Option St
  | _, _, st, .nil => some st
  | _, _, st, .own a as => do let st ← a.useF cur st; RArgs.useF cur st as
  | _, _, st, .shr p as => do
    let st ← p.accessF cur st .read
    RArgs.useF cur (fAddLoan st p.root ⟨false, p.path⟩) as
  | _, _, st, .mut p as => do
    let st ← p.accessF cur st .write
    RArgs.useF cur (fAddLoan st p.root ⟨true, p.path⟩) as

/-- The writes a loop makes to its carried variables, as `Carry.use` makes them. -/
def Carry.useF {varTypes : List Ty} (cur : Nat) : {ts : List Ty} → St → Carry varTypes ts →
    Option St
  | _, st, .nil => some st
  | _, st, .cons m cs => do let st ← fAccess cur st m.idx [] .write; Carry.useF cur st cs

/-- One more than the largest index of a carried variable. -/
def Carry.dep {varTypes : List Ty} : {ts : List Ty} → Carry varTypes ts → Nat
  | _, .nil => 0
  | _, .cons m cs => max (m.idx + 1) cs.dep

/-- The carried binders made writable at depth `w`, and when `mv` holds the linear ones marked
moved. -/
def Carry.carryF {varTypes : List Ty} (w : Nat) (mv : Bool) : {ts : List Ty} → Carry varTypes ts → St →
    St
  | _, .nil, st => st
  | _, .cons m cs, st => Carry.carryF w mv cs (fCarry w mv st m.idx)

/-- Reads the places of a guard. -/
def Guard.useF {varTypes : List Ty} (cur : Nat) (st : St) : Guard varTypes → Option St
  | .valid p _ => p.accessF cur st .read

/-- The largest `Atom.dep` of a guard's place. -/
def Guard.dep {varTypes : List Ty} : Guard varTypes → Nat
  | .valid p _ => p.dep

/-- The modes of call arguments. -/
def RArgs.modes {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → List Mode
  | _, _, .nil => []
  | _, _, .own _ as => .own :: as.modes
  | _, _, .shr _ as => .shr :: as.modes
  | _, _, .mut _ as => .mut :: as.modes

/-- `Place.wholeView` on the view flags `vw` of the binders. -/
def Place.wholeViewV {varTypes : List Ty} {t : Ty} (vw : List Bool) : Place varTypes t → Bool
  | .var m => vw.getD m.idx false
  | .range _ _ _ => true
  | .rangeS _ _ _ => true
  | _ => false

/-- Whether each call argument is a view place, given the view flags `vw` of the binders. -/
def RArgs.viewFlags {varTypes : List Ty} (vw : List Bool) : {ps os : List Ty} → RArgs varTypes ps os → List Bool
  | _, _, .nil => []
  | _, _, .own _ as => false :: as.viewFlags vw
  | _, _, .shr p as => p.wholeViewV vw :: as.viewFlags vw
  | _, _, .mut p as => p.wholeViewV vw :: as.viewFlags vw

/-- What the fast checker returns for a term it accepts: the fast state after the term and a depth
such that the term changed nothing but the `moved` flags of that many binders, counted from the
innermost. This is data. -/
structure ChkOut where
  /-- the fast state after the term -/
  state : St
  /-- the number of innermost binders whose `moved` flags the term may have changed -/
  depth : Nat

/-- The fast checker. It returns the state after `e` and a depth such that `e` changed nothing but
the `moved` flags of that many binders, or `none` on a violation. -/
def Exp.chk : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → St → Option ChkOut
  | _, _, .atom a, cur, st => (a.useF cur st).map (ChkOut.mk · a.dep)
  | _, _, @Exp.let_ _ _ s _ e₁ e₂, cur, st => do
    let ⟨s₁, d₁⟩ ← e₁.chk (cur + 1) st
    let ⟨s₂, d₂⟩ ← e₂.chk cur (St.cons (FB.fresh cur .own s.linear) s₁)
    let s₃ ← fPop s₂
    some ⟨s₃, max d₁ (d₂ - 1)⟩
  | _, _, .ite c e₁ e₂, cur, st => do
    let st ← c.useF cur st
    let ⟨s₁, d₁⟩ ← e₁.chk cur st
    let ⟨s₂, d₂⟩ ← e₂.chk cur st
    let d := max d₁ d₂
    if topEq d s₁ 0 s₂ 0 then some ⟨s₁, max c.dep d⟩ else none
  | _, _, .prim _ args, cur, st => (args.useF cur st).map (ChkOut.mk · args.dep)
  | _, _, .callB _ _ args, cur, st => (args.useF cur st).map (ChkOut.mk · args.dep)
  | _, _, .ok a, cur, st => (a.useF cur st).map (ChkOut.mk · a.dep)
  | _, _, .err a, cur, st => (a.useF cur st).map (ChkOut.mk · a.dep)
  | _, _, @Exp.match_ _ _ ε α _ s eE eO, cur, st => do
    let st ← s.useF cur st
    let ⟨sE, dE⟩ ← eE.chk cur (St.cons (FB.fresh cur .own ε.linear) st)
    let ⟨sO, dO⟩ ← eO.chk cur (St.cons (FB.fresh cur .own α.linear) st)
    let sE ← fPop sE
    let sO ← fPop sO
    let d := max dE dO - 1
    if topEq d sE 0 sO 0 then some ⟨sE, max s.dep d⟩ else none
  | _, _, .ext _ args, cur, st =>
    if args.noOut then (args.useF cur st).map (ChkOut.mk · args.dep) else none
  | _, _, .extMut _ args k, cur, st => do
    let st ← args.useF cur st
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own false) st)
    let sk ← fPop sk
    some ⟨sk, max args.dep (dk - 1)⟩
  | _, _, .mk _ args, cur, st => (args.useF cur st).map (ChkOut.mk · args.dep)
  | _, _, .read (t := t) p, cur, st =>
    if t.linear then none else (p.accessF cur st .read).map (ChkOut.mk · p.dep)
  | _, _, .assign (t := t) p a k, cur, st =>
    if t.linear || p.wholeViewF st then none else do
    let st ← a.useF cur st
    let st ← p.accessF cur st .write
    let ⟨sk, dk⟩ ← k.chk cur st
    some ⟨sk, max (max a.dep p.dep) dk⟩
  | _, _, @Exp.case _ _ _ pt qt _ s _ eP eQ, cur, st => do
    let st ← s.useF cur st
    let ⟨sP, dP⟩ ← eP.chk cur (St.cons (FB.fresh cur .own pt.linear) st)
    let ⟨sQ, dQ⟩ ← eQ.chk cur (St.cons (FB.fresh cur .own qt.linear) st)
    let sP ← fPop sP
    let sQ ← fPop sQ
    let d := max dP dQ - 1
    if topEq d sP 0 sQ 0 then some ⟨sP, max s.dep d⟩ else none
  | _, _, .put p i a k, cur, st =>
    if p.wholeViewF st then none else do
    let st ← i.useF cur st
    let st ← a.useF cur st
    let st ← p.accessF cur st .write
    let ⟨sk, dk⟩ ← k.chk cur st
    some ⟨sk, max (max i.dep (max a.dep p.dep)) dk⟩
  | _, _, .take (t := t) (dflt := _) p i k, cur, st =>
    if p.wholeViewF st then none else do
    let st ← i.useF cur st
    let st ← p.accessF cur st .write
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own t.linear) st)
    let sk ← fPop sk
    some ⟨sk, max (max i.dep p.dep) (dk - 1)⟩
  | _, _, .borrowShr (t := t) (u := u) p body k, cur, st => do
    let st₀ ← p.accessF cur st .read
    let ⟨sb, db⟩ ← body.chk (cur + 1) (St.cons { FB.fresh (cur + 1) .shr t.linear with
      view := p.wholeViewF st } (fAddLoan st₀ p.root ⟨false, p.path⟩))
    let sb ← fPop sb
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own u.linear) (fExit (db - 1) 0 st₀ sb))
    let sk ← fPop sk
    some ⟨sk, max (max p.dep (db - 1)) (dk - 1)⟩
  | _, _, .borrowMut (t := t) (u := u) p body k, cur, st => do
    let st₀ ← p.accessF cur st .write
    let ⟨sb, db⟩ ← body.chk (cur + 1) (St.cons { FB.fresh (cur + 1) .mut t.linear with
      view := p.wholeViewF st } (fAddLoan st₀ p.root ⟨true, p.path⟩))
    let sb ← fPop sb
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own u.linear) (fExit (db - 1) 0 st₀ sb))
    let sk ← fPop sk
    some ⟨sk, max (max p.dep (db - 1)) (dk - 1)⟩
  | _, _, .borrowMut2 (t := t) (u := u) p body k, cur, st => do
    let st₀ ← p.accessF cur st .write true
    let ⟨sb, db⟩ ← body.chk (cur + 1) (St.cons (FB.fresh (cur + 1) .mut t.linear)
      (St.cons (FB.fresh (cur + 1) .mut t.linear) (fAddLoan st₀ p.root ⟨true, p.path⟩)))
    let sb ← fPop sb
    let sb ← fPop sb
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own u.linear) (fExit (db - 1 - 1) 0 st₀ sb))
    let sk ← fPop sk
    some ⟨sk, max (max p.dep (db - 1 - 1)) (dk - 1)⟩
  | _, _, .callRefB (r := r) _ _ _ args k, cur, st => do
    let st₁ ← args.useF cur st
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own r.linear) (fExit args.dep 0 st st₁))
    let sk ← fPop sk
    some ⟨sk, max args.dep (dk - 1)⟩
  | _, _, .call _ args, cur, st => (args.useF cur st).map (ChkOut.mk · args.dep)
  | _, _, .callRef (r := r) _ args k, cur, st => do
    let st₁ ← args.useF cur st
    let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own r.linear) (fExit args.dep 0 st st₁))
    let sk ← fPop sk
    some ⟨sk, max args.dep (dk - 1)⟩
  | _, _, .guard g, cur, st => (g.useF cur st).map (ChkOut.mk · g.dep)
  | _, _, @Exp.loop _ _ _ s _ _ cs init c body k, cur, st =>
    if !cs.distinct then none else do
    let st ← init.useF cur st
    let st ← cs.useF cur st
    let ci := St.cons (FB.fresh cur .own false) (St.cons (FB.fresh cur .own s.linear) st)
    let ⟨sc, dc⟩ ← c.chk (cur + 1) ci
    let bi := St.cons (FB.fresh (cur + 1) .own false) (St.cons (FB.fresh (cur + 1) .own s.linear)
      (cs.carryF (cur + 1) false st))
    let ⟨sb, db⟩ ← body.chk (cur + 1) bi
    let d := max (db - 2) cs.dep
    if topEq dc sc 0 ci 0 && topEq d sb 2 (cs.carryF (cur + 1) true st) 0 &&
        (sb.get 1).all FB.done then
      let ⟨sk, dk⟩ ← k.chk cur (St.cons (FB.fresh cur .own s.linear) st)
      let sk ← fPop sk
      some ⟨sk, max init.dep (dk - 1)⟩
    else none

/-- The fast checker on a function body, which must leave every parameter `done`. -/
def Exp.chkBody {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (st : St) : Bool :=
  match e.chk 0 st with
  | some ⟨s, _⟩ => s.all FB.done
  | none => false

/-- The fast checker on a term, with the binders of its context owned. -/
def Exp.chkWf {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) : Bool := (e.chk 0 (St.ofCtx varTypes)).isSome

/-! ## Call sites -/

/-- A call site: the callee's body and the binders `Exp.check` checks it with. This is data, which
`Exp.sites` returns. -/
structure Site (fnSigs : List FSig) where
  /-- the callee's parameter types -/
  params : List Ty
  /-- the callee's result type -/
  ret : Ty
  /-- the callee's body -/
  body : Exp fnSigs params ret
  /-- the checker's state of the callee's parameters, one binder each -/
  bs : List BS

/-- The callee passes the checker with its binders and leaves each of them `done`. -/
def Site.Ok (s : Site fnSigs) : Prop := checkBody s.body.check s.bs = true

/-- Every site of a list satisfies `P`, as a chain of conjunctions that a list of proofs fills. -/
def Sites.All (P : Site fnSigs → Prop) : List (Site fnSigs) → Prop
  | [] => True
  | s :: l => P s ∧ Sites.All P l

/-- The call sites of a term in order, given the view flags `vw` of its binders. Callee bodies
are not entered. -/
def Exp.sites : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → List Bool → List (Site fnSigs)
  | _, _, .atom _, _ => []
  | _, _, .let_ e₁ e₂, vw => e₁.sites vw ++ e₂.sites (false :: vw)
  | _, _, .ite _ e₁ e₂, vw => e₁.sites vw ++ e₂.sites vw
  | _, _, .prim _ _, _ => []
  | _, _, @Exp.callB _ _ ps r _ body _, _ => [⟨ps, r, body, initCtx ps⟩]
  | _, _, .ok _, _ => []
  | _, _, .err _, _ => []
  | _, _, .match_ _ eE eO, vw => eE.sites (false :: vw) ++ eO.sites (false :: vw)
  | _, _, .ext _ _, _ => []
  | _, _, .extMut _ _ k, vw => k.sites (false :: vw)
  | _, _, .mk _ _, _ => []
  | _, _, .read _, _ => []
  | _, _, .assign _ _ k, vw => k.sites vw
  | _, _, .case _ _ eP eQ, vw => eP.sites (false :: vw) ++ eQ.sites (false :: vw)
  | _, _, .put _ _ _ k, vw => k.sites vw
  | _, _, .take (dflt := _) _ _ k, vw => k.sites (false :: vw)
  | _, _, .borrowShr p body k, vw => body.sites (p.wholeViewV vw :: vw) ++ k.sites (false :: vw)
  | _, _, .borrowMut p body k, vw => body.sites (p.wholeViewV vw :: vw) ++ k.sites (false :: vw)
  | _, _, .borrowMut2 _ body k, vw => body.sites (false :: false :: vw) ++ k.sites (false :: vw)
  | _, _, @Exp.callRefB _ _ ps os r _ _ _ body args k, vw =>
    ⟨ps, .pair r (.tup os), body, refBinders ps args.modes (args.viewFlags vw)⟩ ::
      k.sites (false :: vw)
  | _, _, .call _ _, _ => []
  | _, _, .callRef _ _ k, vw => k.sites (false :: vw)
  | _, _, .guard _, _ => []
  | _, _, .loop _ _ _ c body k, vw =>
    c.sites (false :: false :: vw) ++ body.sites (false :: false :: vw) ++ k.sites (false :: vw)

end Millipede
