module

public import Millipede.Core.Exp

@[expose] public section

/-!
# The certification check

Each lens, constructor and split that `deriving Data` and `mp def` produce carries its law as a
certificate. `Exp.certified` checks that every building block of a term carries one, and the
compiler refuses a term that fails the check, so the lowering may assume the blocks are lawful.
-/

namespace Millipede.Flat

variable {fnSigs : List FSig}

/-- Whether a lens's target is its field: field number `index` of the structure has the target's
shape. -/
def _root_.Millipede.Lens.aligned {s t : Ty} (l : Lens s t) : Bool :=
  match s.data.shape with
  | .prod fs => match fs[l.index]? with
    | some sh => Shape.eqb sh t.data.shape
    | none => false
  | _ => false


/-- Every lens of a place carries a certificate of its law. -/
def _root_.Millipede.Place.certified {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => true
  | _, .field p l => p.certified && l.law.isSome && l.aligned
  | _, .index (dflt := _) p _ => p.certified
  | _, .slot (dflt := _) p _ => p.certified
  | _, .range p _ _ => p.certified
  | _, .pair2 (dflt := _) p _ _ => p.certified
  | _, .rangeS _ _ _ => true
  | _, .pair2S (dflt := _) _ _ _ => true

/-- The argument places of a reference call are certified. -/
def _root_.Millipede.RArgs.certified {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.certified
  | _, _, .shr p as => p.certified && as.certified
  | _, _, .mut p as => p.certified && as.certified

/-- The array places of an extern call's slices are certified. -/
def _root_.Millipede.EArgs.certified {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.certified
  | _, .bufIn (.const _) as => as.certified
  | _, .bufIn (.slice a _ _) as => a.certified && as.certified
  | _, .bufOut as => as.certified
  | _, .sliceOut a _ _ as => a.certified && as.certified
  | _, .wordOut p as => p.certified && as.certified

/-- Every building block of a term, callees included, carries a certificate of its law. This is
the check that `compile` runs. -/
def _root_.Millipede.Exp.certified : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.certified && e₂.certified
  | _, _, .ite _ e₁ e₂ => e₁.certified && e₂.certified
  | _, _, .prim _ _ => true
  | _, _, .callB _ body _ => body.certified
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.certified && eO.certified
  | _, _, .ext _ args => args.certified
  | _, _, .extMut _ args k => args.certified && k.certified
  | _, _, .mk c _ => c.law.isSome
  | _, _, .read p => p.certified
  | _, _, .assign p _ k => p.certified && k.certified
  | _, _, .case _ sp eP eQ => sp.law.isSome && eP.certified && eQ.certified
  | _, _, .put p _ _ k => p.certified && k.certified
  | _, _, .take (dflt := _) p _ k => p.certified && k.certified
  | _, _, .borrowShr p body k => p.certified && body.certified && k.certified
  | _, _, .borrowMut p body k => p.certified && body.certified && k.certified
  | _, _, .borrowMut2 p body k => p.certified && body.certified && k.certified
  | _, _, .callRefB _ _ body args k => args.certified && body.certified && k.certified
  | _, _, .call _ _ => true
  | _, _, .callRef _ args k => args.certified && k.certified
  | _, _, .guard g =>
    match g with
    | .valid p _ => p.certified
  | _, _, .loop _ _ _ c body k => c.certified && body.certified && k.certified

end Millipede.Flat
