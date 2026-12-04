module

public import Millipede.Compile.LowerSig

@[expose] public section

/-!
# The table lowering of a term with calls by signature

A module's own functions are terms over the signatures of the functions they call (`Exp fnSigs`),
and `lowerTASig` lowers such a term into the table form. It is `lowerTA` with one more case: a call
of a member of the signatures lowers by `lowerCallSig` to a call of the member's symbol under its
convention, which `targets` gives by the member's position. A call by signature is opaque to the
lowering, so the lowering's facts about a term treat it as a plain call whose callee's body is
unknown: it can return its value into slots when its result type is slot-resident, it addresses
no variable, and it needs no frame slots of its own.

Those facts (`Exp.Conf`, `Exp.noAddr`, `Exp.slotNeed`, `Exp.sbt` and the facts they read) are
defined over terms without calls by signature, so this module restates each over `Exp fnSigs`
with an `S` suffix. Each restatement has the cases of its original and adds the case of a call by
signature, and treats a call by reference of a member as a call that addresses and assigns its
arguments. A term reaches `lowerMA` only at a leaf, which `Exp.leaf?` retypes, because a leaf calls
nothing.

A function of the module that other code calls by signature is entered and returns as its
convention says, which the types give, and adapts inside its own code when its body would choose
otherwise (`addFnSig`). A word parameter that the body addresses arrives in a slot and is stored to
the function's own memory at entry. A result that the convention returns in words but the body
cannot compute into slots is computed in memory and loaded into the returned slots. A result that
the convention returns through memory is computed in memory and copied to the caller's address,
whatever the body could do.
-/

namespace Millipede

namespace Flat

open Tab

variable {fnSigs : List FSig}

/-- A leaf of a term, which calls nothing and so is a term over no signatures: an atom, a
primitive, a constructor, an extern call, a read or a guard. Any other term gives `none`. -/
def _root_.Millipede.Exp.leaf? : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t →
    Option (Exp [] varTypes t)
  | _, _, .atom a => some (.atom a)
  | _, _, .prim p args => some (.prim p args)
  | _, _, .ok a => some (.ok a)
  | _, _, .err a => some (.err a)
  | _, _, .ext sig args => some (.ext sig args)
  | _, _, .mk c args => some (.mk c args)
  | _, _, .read p => some (.read p)
  | _, _, .guard g => some (.guard g)
  | _, _, _ => none

/-- The term makes no call by reference of a member of its signatures, which `lowerTASig` does not
lower. -/
def _root_.Millipede.Exp.callRefFree : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.callRefFree && e₂.callRefFree
  | _, _, .ite _ e₁ e₂ => e₁.callRefFree && e₂.callRefFree
  | _, _, .callB _ body _ => body.callRefFree
  | _, _, .match_ _ eE eO => eE.callRefFree && eO.callRefFree
  | _, _, .extMut _ _ k => k.callRefFree
  | _, _, .assign _ _ k => k.callRefFree
  | _, _, .case _ _ eP eQ => eP.callRefFree && eQ.callRefFree
  | _, _, .put _ _ _ k => k.callRefFree
  | _, _, .take (dflt := _) _ _ k => k.callRefFree
  | _, _, .borrowShr _ body k => body.callRefFree && k.callRefFree
  | _, _, .borrowMut _ body k => body.callRefFree && k.callRefFree
  | _, _, .borrowMut2 _ body k => body.callRefFree && k.callRefFree
  | _, _, .callRefB _ _ body _ k => body.callRefFree && k.callRefFree
  | _, _, .callRef _ _ _ => false
  | _, _, .loop _ _ _ c body k => c.callRefFree && body.callRefFree && k.callRefFree
  | _, _, _ => true

/-- `Exp.HBx` over a term with calls by signature. -/
def _root_.Millipede.Exp.HBxS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → List Nat → Bool
  | _, _, .let_ _ e₂, i, xs => e₂.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .ite _ e₁ e₂, i, xs => e₁.HBxS i xs && e₂.HBxS i xs
  | _, _, .match_ _ eE eO, i, xs => eE.HBxS (i + 1) (xs.map (· + 1)) && eO.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .mk c args, i, xs => c.occs.isSome && args.endVars (i :: xs)
  | _, _, .assign p _ k, i, xs => p.keeps i && k.HBxS i xs
  | _, _, .case _ _ eP eQ, i, xs => eP.HBxS (i + 1) (xs.map (· + 1)) && eQ.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .put p _ _ k, i, xs => p.root != i && k.HBxS i xs
  | _, _, .take (dflt := _) p _ k, i, xs => p.root != i && k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .borrowShr _ _ k, i, xs => k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut p _ k, i, xs => p.keeps i && k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut2 p _ k, i, xs => p.keeps i && k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .callRefB _ _ body args k, i, xs =>
    args.keepsX i (fun j => body.HBxS j ((args.mutIdx 0).filter (j < ·))) 0 false &&
      k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .extMut _ args k, i, xs => args.rootsNe i && k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, .loop _ cs _ _ body k, i, xs =>
    cs.distinct && (!cs.idxs.contains i || body.HBxS (i + 2) ((cs.after i).map (· + 2))) &&
      k.HBxS (i + 1) (xs.map (· + 1))
  | _, _, _, _, _ => false

/-- `Exp.HBv` over a term with calls by signature. -/
def _root_.Millipede.Exp.HBvS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → List Nat → Bool
  | _, _, .let_ _ e₂, i, xs => e₂.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .ite _ e₁ e₂, i, xs => e₁.HBvS i xs && e₂.HBvS i xs
  | _, _, .match_ _ eE eO, i, xs => eE.HBvS (i + 1) (xs.map (· + 1)) && eO.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .mk c args, i, xs => c.occs.isSome && args.endVars (i :: xs)
  | _, _, .assign p _ k, i, xs => p.keeps i && k.HBvS i xs
  | _, _, .case _ _ eP eQ, i, xs => eP.HBvS (i + 1) (xs.map (· + 1)) && eQ.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .put p _ _ k, i, xs => p.keeps i && k.HBvS i xs
  | _, _, .take (dflt := _) p _ k, i, xs => p.keeps i && k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .borrowShr _ _ k, i, xs => k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut p _ k, i, xs => p.keeps i && k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut2 p _ k, i, xs => p.keeps i && k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .callRefB _ _ body args k, i, xs =>
    args.keeps i (fun j => body.HBxS j ((args.mutIdx 0).filter (j < ·))) 0 &&
      k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .extMut _ args k, i, xs => args.keeps i && k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, .loop _ cs _ _ body k, i, xs =>
    cs.distinct && (!cs.idxs.contains i || body.HBvS (i + 2) ((cs.after i).map (· + 2))) &&
      k.HBvS (i + 1) (xs.map (· + 1))
  | _, _, _, _, _ => false

/-- `Exp.VSafe` over a term with calls by signature. -/
def _root_.Millipede.Exp.VSafeS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Tl → Bool
  | _, _, .atom a, i, _ => !a.isVar i
  | _, _, .let_ e₁ e₂, i, tm => e₁.VSafeS i .none && e₂.VSafeS (i + 1) tm.up
  | _, _, .ite c e₁ e₂, i, tm => !c.isVar i && e₁.VSafeS i tm && e₂.VSafeS i tm
  | _, _, .prim _ args, i, _ => !args.mentions i
  | _, _, .callB _ _ args, i, _ => !args.mentions i
  | _, _, .call _ args, i, _ => !args.mentions i
  | _, _, .callRef _ _ _, _, _ => false
  | _, _, .ok a, i, _ => !a.isVar i
  | _, _, .err a, i, _ => !a.isVar i
  | _, _, .match_ s eE eO, i, tm => !s.isVar i && eE.VSafeS (i + 1) tm.up && eO.VSafeS (i + 1) tm.up
  | _, _, .ext _ args, i, _ => args.VSafe i
  | _, _, .extMut _ args k, i, tm => args.VSafe i && k.VSafeS (i + 1) tm.up
  | _, _, .mk _ args, i, tm =>
    match tm, args with
    | .split _ _, .cons a _ => !a.isVar i
    | _, _ => !args.mentions i
  | _, _, .read p, i, _ => p.VSafe i
  | _, _, .assign p a k, i, tm => p.VSafe i && !a.isVar i && k.VSafeS i tm
  | _, _, .case s _ eP eQ, i, tm => !s.isVar i && eP.VSafeS (i + 1) tm.up && eQ.VSafeS (i + 1) tm.up
  | _, _, .put p j a k, i, tm => p.VSafe i && !j.isVar i && !a.isVar i && k.VSafeS i tm
  | _, _, .take (dflt := _) p j k, i, tm => p.VSafe i && !j.isVar i && k.VSafeS (i + 1) tm.up
  | _, _, .borrowShr p body k, i, tm => p.VSafe i && body.VSafeS (i + 1) .none && k.VSafeS (i + 1) tm.up
  | _, _, .borrowMut (t := t) (u := u) p body k, i, tm =>
    p.VSafe i && body.VSafeS (i + 1) (.split u.size [(0, fieldOff (Data.shape (u.carrier × t.carrier)) 1, t.size)]) &&
      k.VSafeS (i + 1) tm.up
  | _, _, .borrowMut2 (t := t) (u := u) p body k, i, tm =>
    p.VSafe i && body.VSafeS (i + 2) (borrowTl2 u t) && k.VSafeS (i + 1) tm.up
  | _, _, .callRefB (r := r) _ _ body args k, i, tm =>
    args.VSafe i (fun j => body.VSafeS j (.split r.size (args.comps r)))
      (fun j => body.VSafeS j (.split r.size (args.comps r)) &&
        body.HBxS j ((args.mutIdx 0).filter (j < ·))) 0 && k.VSafeS (i + 1) tm.up
  | _, _, .guard (.valid p _), i, _ => p.VSafe i
  | _, _, .loop (s := s) _ cs init c body k, i, tm =>
    !init.isVar i && c.VSafeS (i + 2) .none && body.VSafeS (i + 2) (.split s.size (cs.comps s)) &&
      (!cs.idxs.contains i || body.HBxS (i + 2) ((cs.after i).map (· + 2))) && k.VSafeS (i + 1) tm.up

/-- `Exp.Conf` over a term with calls by signature. -/
def _root_.Millipede.Exp.ConfS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Tl → Bool
  | _, _, _, .none => true
  | _, _, .atom (.var m), .whole x => m.idx == x
  | _, _, .atom (t := t) _, .word _ => t.slotTy
  | _, _, .prim _ _, .word _ => true
  | _, _, .read (t := t) p, .word _ => p.contig && t.slotTy
  | _, _, .ext _ _, .word _ => true
  | _, _, .callB (r := r) _ _ _, .word _ => r.slotTy
  | _, _, .call (r := r) _ _, .word _ => r.slotTy
  | _, _, .ok (ε := ε) (α := α) _, .word _ => Ty.slotSum ε α
  | _, _, .err (ε := ε) (α := α) _, .word _ => Ty.slotSum ε α
  | _, _, .mk (ps := ps) c args, .split f0 cs =>
    match ps, args with
    | p0 :: ps', .cons _ rest =>
      decide (c.plan.2 = none) && decide (p0.size = f0) &&
        decide (c.plan.1 = [0] :: cs.map fun c => [c.2.1]) &&
        rest.areVars (cs.map (·.1)) && decide (tySizes ps' = cs.map (·.2.2))
    | _, _ => false
  | _, _, .mk c _, .word _ => c.slotOk
  | _, _, .let_ _ e₂, tm => e₂.ConfS tm.up
  | _, _, .ite _ e₁ e₂, tm => e₁.ConfS tm && e₂.ConfS tm
  | _, _, .match_ _ eE eO, tm => eE.ConfS tm.up && eO.ConfS tm.up
  | _, _, .assign _ _ k, tm => k.ConfS tm
  | _, _, .case _ _ eP eQ, tm => eP.ConfS tm.up && eQ.ConfS tm.up
  | _, _, .put _ _ _ k, tm => k.ConfS tm
  | _, _, .take (dflt := _) _ _ k, tm => k.ConfS tm.up
  | _, _, .borrowShr _ _ k, tm => k.ConfS tm.up
  | _, _, .borrowMut _ _ k, tm => k.ConfS tm.up
  | _, _, .borrowMut2 _ _ k, tm => k.ConfS tm.up
  | _, _, .callRefB _ _ _ _ k, tm => k.ConfS tm.up
  | _, _, .extMut _ _ k, tm => k.ConfS tm.up
  | _, _, .loop _ _ _ _ _ k, tm => k.ConfS tm.up
  | _, _, _, _ => false

/-- `Exp.noAddr` over a term with calls by signature. -/
def _root_.Millipede.Exp.noAddrS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Bool
  | _, _, .atom _, _ => true
  | _, _, .let_ e₁ e₂, i => e₁.noAddrS i && e₂.noAddrS (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.noAddrS i && e₂.noAddrS i
  | _, _, .prim _ _, _ => true
  | _, _, .callB _ _ _, _ => true
  | _, _, .call _ _, _ => true
  | _, _, .callRef _ _ _, _ => false
  | _, _, .ok _, _ => true
  | _, _, .err _, _ => true
  | _, _, .match_ (ε := ε) (α := α) s eE eO, i =>
    (!s.isVar i || Ty.slotSum ε α) && eE.noAddrS (i + 1) && eO.noAddrS (i + 1)
  | _, _, .ext _ args, i => args.noAddr i
  | _, _, .extMut _ args k, i => args.noAddr i && k.noAddrS (i + 1)
  | _, _, .mk _ _, _ => true
  | _, _, .read p, i => p.root != i || p.wordField i
  | _, _, .assign p _ k, i => (p.root != i || p.isVarAt i || p.wordField i) && k.noAddrS i
  | _, _, .case s sp eP eQ, i => (!s.isVar i || sp.slotOk) && eP.noAddrS (i + 1) && eQ.noAddrS (i + 1)
  | _, _, .put p _ _ k, i => p.root != i && k.noAddrS i
  | _, _, .take (dflt := _) p _ k, i => p.root != i && k.noAddrS (i + 1)
  | _, _, .borrowShr p body k, i => p.root != i && body.noAddrS (i + 1) && k.noAddrS (i + 1)
  | _, _, .borrowMut p body k, i => p.root != i && body.noAddrS (i + 1) && k.noAddrS (i + 1)
  | _, _, .borrowMut2 p body k, i => p.root != i && body.noAddrS (i + 2) && k.noAddrS (i + 1)
  | _, _, .callRefB _ _ _ args k, i => args.noAddr i && k.noAddrS (i + 1)
  | _, _, .guard (.valid p _), i => p.root != i
  | _, _, .loop _ _ _ c body k, i => c.noAddrS (i + 2) && body.noAddrS (i + 2) && k.noAddrS (i + 1)

/-- `Exp.wordParam` over a term with calls by signature. -/
def _root_.Millipede.Exp.wordParamS {ps : List Ty} {t : Ty} (body : Exp fnSigs ps t) (j : Nat) : Bool :=
  decide (j < FR - REXT) && (ps.getD j .unit).wordTy && body.noAddrS j

/-- `rlocs` over a term with calls by signature. -/
abbrev rlocsS {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : List Loc :=
  slotW (fun _ => true) (args.locs body.wordParamS 0 0) 0

/-- `Exp.fieldUse` over a term with calls by signature. -/
def _root_.Millipede.Exp.fieldUseS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Bool
  | _, _, .let_ e₁ e₂, i => e₁.fieldUseS i || e₂.fieldUseS (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.fieldUseS i || e₂.fieldUseS i
  | _, _, .match_ _ eE eO, i => eE.fieldUseS (i + 1) || eO.fieldUseS (i + 1)
  | _, _, .extMut _ _ k, i => k.fieldUseS (i + 1)
  | _, _, .read p, i => p.wordField i
  | _, _, .assign p _ k, i => p.wordField i || k.fieldUseS i
  | _, _, .case _ _ eP eQ, i => eP.fieldUseS (i + 1) || eQ.fieldUseS (i + 1)
  | _, _, .put _ _ _ k, i => k.fieldUseS i
  | _, _, .take (dflt := _) _ _ k, i => k.fieldUseS (i + 1)
  | _, _, .borrowShr _ body k, i => body.fieldUseS (i + 1) || k.fieldUseS (i + 1)
  | _, _, .borrowMut _ body k, i => body.fieldUseS (i + 1) || k.fieldUseS (i + 1)
  | _, _, .borrowMut2 _ body k, i => body.fieldUseS (i + 2) || k.fieldUseS (i + 1)
  | _, _, .callRefB _ _ _ _ k, i => k.fieldUseS (i + 1)
  | _, _, .loop _ _ _ c body k, i => c.fieldUseS (i + 2) || body.fieldUseS (i + 2) || k.fieldUseS (i + 1)
  | _, _, _, _ => false

/-- `Exp.slotBind` over a term with calls by signature. -/
def _root_.Millipede.Exp.slotBindS {varTypes : List Ty} {s t : Ty} (e₂ : Exp fnSigs (s :: varTypes) t) : Bool :=
  s.slotTy && e₂.noAddrS 0 && (!e₂.VSafeS 0 .none || e₂.fieldUseS 0)

/-- `Exp.noAsg` over a term with calls by signature. -/
def _root_.Millipede.Exp.noAsgS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Bool
  | _, _, .let_ e₁ e₂, i => e₁.noAsgS i && e₂.noAsgS (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.noAsgS i && e₂.noAsgS i
  | _, _, .match_ _ eE eO, i => eE.noAsgS (i + 1) && eO.noAsgS (i + 1)
  | _, _, .extMut _ _ k, i => k.noAsgS (i + 1)
  | _, _, .assign p _ k, i => !p.isVarAt i && !p.wordField i && k.noAsgS i
  | _, _, .case _ _ eP eQ, i => eP.noAsgS (i + 1) && eQ.noAsgS (i + 1)
  | _, _, .put _ _ _ k, i => k.noAsgS i
  | _, _, .take (dflt := _) _ _ k, i => k.noAsgS (i + 1)
  | _, _, .borrowShr _ body k, i => body.noAsgS (i + 1) && k.noAsgS (i + 1)
  | _, _, .borrowMut _ body k, i => body.noAsgS (i + 1) && k.noAsgS (i + 1)
  | _, _, .borrowMut2 _ body k, i => body.noAsgS (i + 2) && k.noAsgS (i + 1)
  | _, _, .callRefB _ _ _ _ k, i => k.noAsgS (i + 1)
  | _, _, .loop _ cs _ c body k, i =>
    !cs.idxs.contains i && c.noAsgS (i + 2) && body.noAsgS (i + 2) && k.noAsgS (i + 1)
  | _, _, .callRef _ _ _, _ => false
  | _, _, _, _ => true

/-- `Exp.cntSlot` over a term with calls by signature. -/
def _root_.Millipede.Exp.cntSlotS {varTypes : List Ty} {s t : Ty} (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) t) : Bool :=
  c.noAddrS 0 && body.noAddrS 0 && body.noAsgS 0

/-- `Exp.accSlot` over a term with calls by signature. -/
def _root_.Millipede.Exp.accSlotS {varTypes : List Ty} {s t u : Ty} (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) t) (k : Exp fnSigs (s :: varTypes) u) : Bool :=
  s.slotTy && c.noAddrS 1 && body.noAddrS 1 && k.noAddrS 0

/-- `Exp.bodyW` over a term with calls by signature. -/
def _root_.Millipede.Exp.bodyWS {varTypes ts : List Ty} {s u : Ty} (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) : Bool :=
  Exp.accSlotS c body k && ts.isEmpty && decide ((Ty.pair s (.tup ts)).size = s.size) &&
    body.ConfS (.word FR) &&
    -- no view the body may use is an argument of a constructor into slots
    (List.range varTypes.length).all fun i => !body.VSafeS (i + 2) (.split s.size []) || body.VSafeS (i + 2) .none

/-- `bodyTl` over a term with calls by signature. -/
def bodyTlS {varTypes ts : List Ty} {s u : Ty} (cs : Carry varTypes ts) (c : Exp fnSigs (.usize :: s :: varTypes) .bool)
    (body : Exp fnSigs (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp fnSigs (s :: varTypes) u) (T : Nat) : Tl :=
  if Exp.bodyWS c body k then .word T else loopTl s cs

/-- `flagTl` over a term with calls by signature. -/
def flagTlS {varTypes : List Ty} (c : Exp fnSigs varTypes .bool) (T : Nat) : Tl :=
  if c.ConfS (.word FR) then .word T else .none

/-- `Exp.slotNeed` over a term with calls by signature. -/
def _root_.Millipede.Exp.slotNeedS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ (s := s) e₁ e₂ => if e₂.slotBindS then max e₁.slotNeedS (e₂.slotNeedS + s.slotN)
      else max e₁.slotNeedS e₂.slotNeedS
  | _, _, .ite _ e₁ e₂ => max e₁.slotNeedS e₂.slotNeedS
  | _, _, .prim _ _ => 0
  | _, _, .callB _ _ _ => 0
  | _, _, .call _ _ => 0
  | _, _, .callRef _ _ k => k.slotNeedS
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ (ε := ε) (α := α) _ eE eO =>
    max (if eE.slotBindS then eE.slotNeedS + ε.slotN else eE.slotNeedS)
      (if eO.slotBindS then eO.slotNeedS + α.slotN else eO.slotNeedS)
  | _, _, .ext _ _ => 0
  | _, _, .extMut _ _ k => if k.slotBindS then k.slotNeedS + 1 else k.slotNeedS
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.slotNeedS
  | _, _, .case (p := pt) (q := qt) _ _ eP eQ =>
    max (if eP.slotBindS then eP.slotNeedS + pt.slotN else eP.slotNeedS)
      (if eQ.slotBindS then eQ.slotNeedS + qt.slotN else eQ.slotNeedS)
  | _, _, .put _ _ _ k => k.slotNeedS
  | _, _, .take (t := t) (dflt := _) _ _ k => if k.slotBindS then k.slotNeedS + t.slotN else k.slotNeedS
  | _, _, .borrowShr _ body k => max body.slotNeedS k.slotNeedS
  | _, _, .borrowMut _ body k => max body.slotNeedS k.slotNeedS
  | _, _, .borrowMut2 _ body k => max body.slotNeedS k.slotNeedS
  | _, _, .callRefB _ _ _ _ k => k.slotNeedS
  | _, _, .guard _ => 0
  | _, _, .loop (s := s) _ _ _ c body k =>
    let A := if Exp.accSlotS c body k then s.slotN else 0
    max (A + (if Exp.cntSlotS c body then 1 else 0) +
        max (if c.ConfS (.word FR) then max 1 c.slotNeedS else c.slotNeedS)
          (if Exp.bodyWS c body k then max s.slotN body.slotNeedS else body.slotNeedS))
      (A + k.slotNeedS)

/-- `Exp.wordRet` over a term with calls by signature. -/
def _root_.Millipede.Exp.wordRetS {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) : Bool :=
  body.ConfS (.word FR) && decide (r.slotN ≤ 2)

/-- `callFrame` over a term with calls by signature. -/
abbrev callFrameS {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) : CalleeFrame :=
  { paramLocs := paramLocs body.wordParamS ps 0 0
    paramBytes := ptrFrame body.wordParamS ps 0 + if body.wordRetS then 0 else 8
    firstFree := FR + slotsIn (paramLocs body.wordParamS ps 0 0)
    data := (ptrFrame body.wordParamS ps 0 + if body.wordRetS then 0 else 8) + r.size + body.ownData }

/-- `callRefFrame` over a term with calls by signature. -/
abbrev callRefFrameS {varTypes ps os : List Ty} {r : Ty} (body : Exp fnSigs ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : CalleeFrame :=
  { paramLocs := rlocsS body args
    paramBytes := args.frame body.wordParamS 0 + if resPtr r then 8 else 0
    firstFree := FR + slotsIn (rlocsS body args)
    data := (args.frame body.wordParamS 0 + if resPtr r then 8 else 0) +
      r.size + body.ownData }

/-- `Exp.sbt` over a term with calls by signature. -/
def _root_.Millipede.Exp.sbtS : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT
  | _, _, .let_ e₁ e₂ => .node [e₂.slotBindS] [e₁.sbtS, e₂.sbtS]
  | _, _, .ite _ e₁ e₂ => .node [] [e₁.sbtS, e₂.sbtS]
  | _, _, .match_ _ eE eO => .node [eE.slotBindS, eO.slotBindS] [eE.sbtS, eO.sbtS]
  | _, _, .extMut _ _ k => .node [k.slotBindS] [k.sbtS]
  | _, _, .assign _ _ k => .node [] [k.sbtS]
  | _, _, .case _ _ eP eQ => .node [eP.slotBindS, eQ.slotBindS] [eP.sbtS, eQ.sbtS]
  | _, _, .put _ _ _ k => .node [] [k.sbtS]
  | _, _, .take (dflt := _) _ _ k => .node [k.slotBindS] [k.sbtS]
  | _, _, .borrowShr _ body k => .node [] [body.sbtS, k.sbtS]
  | _, _, .borrowMut _ body k => .node [] [body.sbtS, k.sbtS]
  | _, _, .borrowMut2 _ body k => .node [] [body.sbtS, k.sbtS]
  | _, _, .callRefB _ _ _ _ k => .node [] [k.sbtS]
  | _, _, .loop _ _ _ c body k => .node [] [c.sbtS, body.sbtS, k.sbtS]
  | _, _, .callRef _ _ k => .node [] [k.sbtS]
  | _, _, _ => .node [] []

/-- `lowerTA` over a term with calls by signature. A call of member `m` of the callee signatures
calls `targets[m.idx]` by `lowerCallSig`, and every other case is `lowerTA`'s. A call by reference
of a member is not lowered: its code is empty, so a compile must reject a term that has one
(`Exp.callRefFree`). -/
def lowerTASig (T : FnTable) (targets : List CallTarget) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → SBT → Tl → CodePos → Nat → LM
  | _, _, .let_ (s := s) e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ =>
    if an.b 0 then
      seqM (emitM (.tick .let_)) (seqM (if e₁.ConfS (.word (FR + sρ)) then
          lowerTASig T targets e₁ (an.c 0) (.word (FR + sρ)) ⟨locs, n + s.size, n⟩ sρ
        else seqM (lowerTASig T targets e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ)
            (emitM (ldSlots (scalarWidth s.size) (FR + sρ) (.slot BP) n s.slotN)))
        (lowerTASig T targets e₂ (an.c 1) tm.up ⟨.slot n (FR + sρ) s.slotN :: locs, n + s.size, d⟩ (Loc.nw (.slot n (FR + sρ) s.slotN) + sρ)))
    else
      seqM (emitM (.tick .let_))
        (seqM (lowerTASig T targets e₁ (an.c 0) .none ⟨locs, n + s.size, n⟩ sρ) (lowerTASig T targets e₂ (an.c 1) tm.up ⟨.own n :: locs, n + s.size, d⟩ (Loc.nw (.own n) + sρ)))
  | _, _, .ite c e₁ e₂, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick .ite)) (seqM (emitM (atomWord c locs RT))
      (iteM (.slot RT) (lowerTASig T targets e₁ (an.c 0) tm ⟨locs, n, d⟩ sρ) (lowerTASig T targets e₂ (an.c 1) tm ⟨locs, n, d⟩ sρ)))
  | _, _, .callB (ps := ps) (r := r) name body args, _, tm, ⟨locs, n, d⟩, _ =>
    let callee : CalleeFrame := callFrameS body
    let P := callee.paramBytes
    let ρc := callee.paramLocs
    let q := slotsIn ρc
    seqM (emitM (.tick (.call (ctxWords ps + width r))))
      (seqM (emitM (argsPass body.wordParamS args locs n 0))
      (if body.wordRetS then
        seqM (callM T ⟨name, .word callee.firstFree, ρc, P + r.size, P,
              callee.firstFree + max r.slotN body.slotNeedS, retSlots callee.firstFree r.slotN,
              (callOpsB false ps).length, false, ps.length, none, []⟩ body.ownData
            (lowerTASig T targets body body.sbtS (.word callee.firstFree) ⟨ρc, P + r.size, P⟩ q)
            (callOpsB false ps) (match tm with | .word k => k | _ => REXT))
          (emitM (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN))
      else
        seqM (emitM (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat
            (match tm with | .word _ => n + tempBytes body.wordParamS ps 0 | _ => d)))))
          (seqM (callM T ⟨name, .none, ρc, P + r.size, P, callee.firstFree + max 1 body.slotNeedS,
                [.slot RA], (callOpsB true ps).length, true, ps.length, none, []⟩
              body.ownData
              (lowerTASig T targets body body.sbtS .none ⟨ρc, P + r.size, P⟩ q)
              (callOpsB true ps) REXT)
            (emitM (match tm with
             | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + tempBytes body.wordParamS ps 0) r.slotN
             | _ => .skip)))))
  | _, _, .match_ (ε := ε) (α := α) s eE eO, an, tm, ⟨locs, n, d⟩, sρ =>
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s locs n
    let n' := n + S
    match s.slotOf locs with
    | some k =>
      seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (iteM (.slot RT)
          (slotArmM (an.b 1) α (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTASig T targets eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
          (slotArmM (an.b 0) ε (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTASig T targets eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ))))
    | none =>
    seqM (emitM (.tick (.match_ (width (.result ε α))))) (seqM (emitM (scrutPre s locs n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (iteM (.slot RT)
        (memArmM (an.b 1) α (FR + sρ) BP (ls + po) n'
          fun l => lowerTASig T targets eO (an.c 1) tm.up ⟨l :: locs, n' + α.size, d⟩ (Loc.nw (l) + sρ))
        (memArmM (an.b 0) ε (FR + sρ) BP (ls + po) n'
          fun l => lowerTASig T targets eE (an.c 0) tm.up ⟨l :: locs, n' + ε.size, d⟩ (Loc.nw (l) + sρ)))))
  | _, _, .extMut sig args k, an, tm, ⟨locs, n, d⟩, sρ =>
    let out := extArgs args locs REXT
    seqM (emitM (.tick (.ext args.depth args.slices))) (seqM (emitM out.code)
      (if an.b 0 then
        seqM (emitM (.ext sig.sym sig.noreturn (FR + sρ) out.record sig.flatC))
          (lowerTASig T targets k (an.c 0) tm.up ⟨.slot n (FR + sρ) 1 :: locs, n + 8, d⟩ (Loc.nw (.slot n (FR + sρ) 1) + sρ))
      else seqM (emitM (.ext sig.sym sig.noreturn RX out.record sig.flatC))
        (seqM (emitM (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX)))
          (lowerTASig T targets k (an.c 0) tm.up ⟨.own n :: locs, n + 8, d⟩ (Loc.nw (.own n) + sρ)))))
  | _, _, .assign (t := t) p a k, an, tm, ⟨locs, n, d⟩, sρ =>
    match p.slotOf locs with
    | some x => seqM (emitM (.tick (.mem p.depth (width t))))
      (seqM (emitM (atomSlots a locs x (locs.getD p.root default).nw)) (lowerTASig T targets k (an.c 0) tm ⟨locs, n, d⟩ sρ))
    | none =>
      match p.slotField locs with
      | some (K, nw) =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (atomSlotsS a locs K (min t.slotN nw)))
          (lowerTASig T targets k (an.c 0) tm ⟨locs, n, d⟩ sρ))
      | none =>
        seqM (emitM (.tick (.mem p.depth (width t)))) (seqM (emitM (assignW p a locs n))
          (lowerTASig T targets k (an.c 0) tm ⟨locs, n, d⟩ sρ))
  | _, _, .case (t := t) (p := pt) (q := qt) s sp eP eQ, an, tm, ⟨locs, n, d⟩, sρ =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s locs n
    let n' := n + t.size
    match s.slotOf locs with
    | some k =>
      seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (.bin .band RT (.slot k) (.imm 0xFF)))
        (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
        (iteM (.slot RX)
          (slotArmM (an.b 0) pt (FR + sρ) (k + 1) (s.slotNw locs - 1) n'
            fun l => lowerTASig T targets eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
          (slotArmM (an.b 1) qt (FR + sρ) (k + sp.restOff) (s.slotNw locs - sp.restOff) n'
            fun l => lowerTASig T targets eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ)))))
    | none =>
    seqM (emitM (.tick (.match_ (width t)))) (seqM (emitM (scrutPre s locs n))
      (seqM (emitM (.load .w8 RT (.slot BP) (UInt64.ofNat ls)))
      (seqM (emitM (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag))))
      (iteM (.slot RX)
        (memArmM (an.b 0) pt (FR + sρ) BP (ls + po) n'
          fun l => lowerTASig T targets eP (an.c 0) tm.up ⟨l :: locs, n' + pt.size, d⟩ (Loc.nw (l) + sρ))
        (restArmM sp.mode (an.b 1) qt (FR + sρ) sp.tag ls po n'
          fun l => lowerTASig T targets eQ (an.c 1) tm.up ⟨l :: locs, n' + qt.size, d⟩ (Loc.nw (l) + sρ))))))
  | _, _, .put (t := t) p i a k, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t)))) (seqM (emitM (atomTo a locs n))
      (seqM (emitM (placeAddr p locs)) (seqM (emitM (elemAddr i locs t.size))
        (seqM (emitM (copyB (.slot BP) n (.slot RA) 0 t.size)) (lowerTASig T targets k (an.c 0) tm ⟨locs, n, d⟩ sρ)))))
  | _, _, .take (t := t) (dflt := _) p i k, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick (.mem (p.depth + 1) (width t))))
      (seqM (emitM (placeAddr p locs)) (seqM (emitM (elemAddr i locs t.size))
        (memArmM (an.b 0) t (FR + sρ) RA 0 n fun l => lowerTASig T targets k (an.c 0) tm.up ⟨l :: locs, n + t.size, d⟩ (Loc.nw (l) + sρ))))
  | _, _, .borrowShr (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (borrowSet p locs n))
      (seqM (lowerTASig T targets body (an.c 0) .none ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerTASig T targets k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (borrowSet p locs n))
      (seqM (lowerTASig T targets body (an.c 0) (borrowTl u t) ⟨p.bindLoc locs n :: locs, n + 8 + u.size, n + 8⟩ (Loc.nw (p.bindLoc locs n) + sρ))
        (lowerTASig T targets k (an.c 1) tm.up ⟨.own (n + 8) :: locs, n + 8 + u.size, d⟩ (Loc.nw (.own (n + 8)) + sρ))))
  | _, _, .borrowMut2 (t := t) (u := u) p body k, an, tm, ⟨locs, n, d⟩, sρ =>
    seqM (emitM (.tick (.ref p.depth))) (seqM (emitM (placeAddr p locs)) (seqM (emitM (pairStore n))
      (seqM (lowerTASig T targets body (an.c 0) (borrowTl2 u t) ⟨.ref (n + 8) :: .ref n :: locs, n + 16 + u.size, n + 16⟩
          (Loc.nw (.ref (n + 8)) + (Loc.nw (.ref n) + sρ)))
        (lowerTASig T targets k (an.c 1) tm.up ⟨.own (n + 16) :: locs, n + 16 + u.size, d⟩ (Loc.nw (.own (n + 16)) + sρ)))))
  | _, _, .callRefB (ps := ps) (r := r) name _ body args k, an, tm, ⟨locs, n, d⟩, sρ =>
    let callee : CalleeFrame := callRefFrameS body args
    let P := callee.paramBytes
    let temps := args.temps body.wordParamS 0
    let ops := callOpsR r ps
    let code := lowerTASig T targets body body.sbtS (callTl r args) ⟨callee.paramLocs, P + r.size, P⟩
      (slotsIn callee.paramLocs)
    seqM (emitM (.tick (.callR args.depth args.refs args.ownWords)))
      (seqM (emitM (rargsPass body.wordParamS args locs n))
      (if resPtr r then
        seqM (emitM (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat (n + temps)))))
          (seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
                max ops.length (callee.firstFree + body.slotNeedS), [.slot RA], ops.length, true,
                ops.length - FR - 1, none, []⟩
              body.ownData code ops REXT)
            (lowerTASig T targets k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else if refWordRet r then
        seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
              max ops.length (callee.firstFree + body.slotNeedS),
              retSlots RX r.slotN, ops.length, false, 0, some (RX, r.slotN), []⟩
            body.ownData code ops REXT)
          (seqM (emitM (stSlots (scalarWidth r.size) (.slot BP) (n + temps) REXT r.slotN))
            (lowerTASig T targets k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps + r.size, d⟩ (Loc.nw (.own (n + temps)) + sρ)))
      else
        seqM (callM T ⟨name, callTl r args, callee.paramLocs, P + r.size, P,
              max ops.length (callee.firstFree + body.slotNeedS), [], ops.length, false, 0, none, []⟩
            body.ownData code ops 0)
          (lowerTASig T targets k (an.c 0) tm.up ⟨.own (n + temps) :: locs, n + temps, d⟩ (Loc.nw (.own (n + temps)) + sρ))))
  | _, _, .loop (s := s) N cs init c body k, an, tm, ⟨locs, n, d⟩, sρ =>
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlotS c body k) locs n s.slotN
    let lc := cntLoc (Exp.cntSlotS c body) (la :: locs) a
    let locs' := lc :: la :: locs
    let tmc := flagTlS c (FR + slotsIn locs')
    let tmb := bodyTlS cs c body k (FR + slotsIn locs')
    seqM (emitM (.tick (.loop (width s)))) (seqM (emitM (accInit la init locs))
      (seqM (emitM (cntInit lc a))
      (seqM (whileM
        (seqM (emitM (cntTest lc a N))
            (iteM (.slot RX)
              (seqM (emitM (cntEnter lc a))
                (seqM (lowerTASig T targets c (an.c 0) tmc ⟨locs', m, a + 16⟩ (slotsIn locs'))
                  (seqM (emitM (flagLoad tmc a))
                    (emitM (.ite (.slot RX) .skip (.tick (.iter (width s))))))))
              (emitM .skip)))
        (.slot RX)
        (seqM (emitM (.tick (.iter (width s)))) (seqM (lowerTASig T targets body (an.c 1) tmb ⟨locs', m, a + 17⟩ (slotsIn locs'))
          (emitM (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a))))))
        (lowerTASig T targets k (an.c 2) tm.up ⟨la :: locs, a, d⟩ (Loc.nw (la) + sρ)))))
  | _, _, .call (r := r) m args, _, tm, pos, _ => lowerCallSig (targets.getD m.idx default) r args tm pos
  | _, _, e, an, tm, pos, sρ =>
    match e.leaf? with
    | some e' => emitM (lowerMA e' an tm pos sρ)
    | none => emitM .skip

/-! ## A function's own entry and result by its convention -/

/-- The locations of the parameters of a function of the module, number `j` first, from offset
`o`, when the convention passes parameter `j` as a word exactly when `cw j` and the body keeps it in
a frame slot exactly when `bw j`. A word that the body keeps in a slot stays in a slot, a word that
the body addresses lives in the function's own memory at its offset, and any other parameter is the
address of the caller's copy, in a slot. The slots are numbered as `paramLocs` numbers them, so the
last parameter in a slot gets `FR`. -/
def paramLocsSig (cw bw : Nat → Bool) : List Ty → Nat → Nat → List Loc
  | [], _, _ => []
  | t :: ts, o, j =>
    let rest := paramLocsSig cw bw ts (o + if cw j then t.size else 8) (j + 1)
    (if cw j then (if bw j then .slot o (FR + slotsIn rest) 1 else .own o)
      else .aref o (FR + slotsIn rest)) :: rest

/-- The entry code of a function of the module, which moves each parameter from the slot its word
arrives in, `FR` for the last parameter and one more for each earlier one, to its location in
`paramLocsSig`. A word that the body addresses is stored to its offset, and any other word moves
down to its slot. The last parameter moves first, so no move overwrites a word that has not moved.
The code pays no tick, since the call's tick pays for every parameter word. -/
def paramEntry (cw bw : Nat → Bool) : List Ty → Nat → Nat → Stmt
  | [], _, _ => .skip
  | t :: ts, o, j =>
    let o' := o + if cw j then t.size else 8
    let rest := paramLocsSig cw bw ts o' (j + 1)
    let src := FR + ts.length
    .seq (paramEntry cw bw ts o' (j + 1))
      (if cw j && !bw j then .store (scalarWidth t.size) (.slot BP) (UInt64.ofNat o) (.slot src)
       else if FR + slotsIn rest = src then .skip else .mov (FR + slotsIn rest) (.slot src))

/-- The frame of a function of the module with convention `c` and body `body`: where its
parameters live, the bytes its parameters take at the start of its own block, its first free frame
slot and its own block's bytes. The parameters' bytes include the saved result address when the
result comes back through memory. This is data. -/
def fnFrameSig (c : SigConv) {ps : List Ty} {r : Ty} (body : Exp fnSigs ps r) : CalleeFrame :=
  let locs := paramLocsSig c.wordParam body.wordParamS ps 0 0
  let pb := ptrFrame c.wordParam ps 0 + if c.retPtr then 8 else 0
  { paramLocs := locs
    paramBytes := pb
    firstFree := FR + slotsIn locs
    data := pb + r.size + body.ownData }

/-- The code of a function of the module with convention `c` and body `body`, whose entry and
result follow `c` whatever the body does. The entry moves the parameters to their locations
(`paramEntry`). A result that `c` returns through memory is computed at the function's destination
and copied to the caller's address, as `sretBody` does. A result that `c` returns in words is
computed into the first free slots when the body can compute it there, and otherwise computed at
the destination and loaded into those slots. -/
def fnCodeSig (T : FnTable) (targets : List CallTarget) (c : SigConv) {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) : LM :=
  let fr := fnFrameSig c body
  let entry := emitM (paramEntry c.wordParam body.wordParamS ps 0 0)
  let pos : CodePos := ⟨fr.paramLocs, fr.paramBytes + r.size, fr.paramBytes⟩
  let sρ := slotsIn fr.paramLocs
  seqM (emitM (.block BP))
    (if c.retPtr then
      sretM ps.length (fr.paramBytes - 8) fr.paramBytes r.size
        (seqM entry (lowerTASig T targets body body.sbtS .none pos sρ))
    else if body.ConfS (.word FR) then
      seqM entry (lowerTASig T targets body body.sbtS (.word fr.firstFree) pos sρ)
    else
      seqM entry (seqM (lowerTASig T targets body body.sbtS .none pos sρ)
        (emitM (ldSlots (scalarWidth r.size) fr.firstFree (.slot BP) fr.paramBytes r.slotN))))

/-- The function of the table form for the function `tg` of the module with body `body`, added to
the functions made so far unless an equal one is there, with its index. Its argument words are
those a call by signature passes (`sigOps`), so a caller that knows only the signature calls it. -/
def addFnSig (T : FnTable) (targets : List CallTarget) (tg : CallTarget) {ps : List Ty} {r : Ty}
    (body : Exp fnSigs ps r) (st : LSt) : Nat × LSt :=
  let fr := fnFrameSig tg.conv body
  let rb := fnCodeSig T targets tg.conv body st
  let frame := max (sigOps tg.conv ps).length
    (fr.firstFree + max (if tg.conv.retPtr then 1 else r.slotN) body.slotNeedS)
  let ret := if tg.conv.retPtr then [.slot RA] else retSlots fr.firstFree r.slotN
  let added := addFnT ⟨tg.sym, frame, rb.1, ret, (sigOps tg.conv ps).length, fr.data⟩ rb.2.t
  (added.1, { rb.2 with t := added.2 })

/-- `lowerT` over a term with calls by signature. -/
def lowerTSig (T : FnTable) (targets : List CallTarget) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (tm : Tl) (pos : CodePos) : LM :=
  lowerTASig T targets e e.sbtS tm pos (slotsIn pos.locations)

end Flat

end Millipede
