module

public import Millipede.Compile.LowerTabProof
public import Millipede.Compile.FoldMemo
public import Millipede.Compile.LowerLawful

@[expose] public section

/-!
# Folds over a term with each callee of the table visited once

`lower` checks `Exp.memOk` and computes `Exp.memNeed`, and `compile` checks `Exp.certified`. Each
is a fold that enters a callee's body at every call site. The folds here keep a memo of callee
values in `FM`, as `memNeedT` does, and each is proved equal to the plain one for a term whose call
sites agree with the table.
-/

namespace Millipede

namespace Flat

/-- `Exp.memOk` with each callee of the table visited once. -/
def memOkT (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String Bool
  | _, _, .let_ e₁ e₂ => FM.bind2 (· && ·) (memOkT T e₁) (memOkT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· && ·) (memOkT T e₁) (memOkT T e₂)
  | _, _, .callB (ps := ps) name body _ =>
    FM.map (fun x => x && decide (ps.length + (if body.wordRet then 0 else 1) + 1 ≤ ABIW))
      (FM.callee T name name (memOkT T body))
  | _, _, .match_ _ eE eO => FM.bind2 (· && ·) (memOkT T eE) (memOkT T eO)
  | _, _, .extMut sig args k =>
    FM.map (fun x => sig.mutOk args && args.memOk && decide (args.wordCount ≤ FR - REXT) && x)
      (memOkT T k)
  | _, _, .assign p _ k => FM.map (p.memOk && ·) (memOkT T k)
  | _, _, .case (t := t) _ _ eP eQ =>
    FM.bind2 (fun x y => (match t.data.shape with
     | .sum vs => decide (vs.length ≤ 2 ^ 8)
     | _ => false) && x && y) (memOkT T eP) (memOkT T eQ)
  | _, _, .put p _ _ k => FM.map (p.contig && ·) (memOkT T k)
  | _, _, .take (dflt := _) p _ k => FM.map (p.contig && ·) (memOkT T k)
  | _, _, .borrowShr p body k =>
    FM.bind2 (fun x y => p.refOk && (p.contig || body.VSafe 0 .none) && x && y)
      (memOkT T body) (memOkT T k)
  | _, _, .borrowMut (t := t) (u := u) p body k =>
    FM.bind2 (fun x y => p.refOk && (p.contig || body.VSafe 0 (borrowTl u t) && (!p.isRange || body.HB 0)) &&
      body.Conf (borrowTl u t) && x && y) (memOkT T body) (memOkT T k)
  | _, _, .callRefB (r := r) name _ body args k =>
    FM.bind2 (fun x y => args.memOk && args.mutOk [] && args.viewsOk body &&
      body.Conf (callTl r args) && x && y) (FM.callee T name name (memOkT T body)) (memOkT T k)
  | _, _, .loop (s := s) N cs _ c body k =>
    FM.bind3 (fun x y z => decide (N < UInt64.size) && cs.distinct && body.Conf (loopTl s cs) && x &&
      y && z) (memOkT T c) (memOkT T body) (memOkT T k)
  | _, _, e => FM.pure e.memOk

def certifiedT (T : FnTable) : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → FM String Bool
  | _, _, .let_ e₁ e₂ => FM.bind2 (· && ·) (certifiedT T e₁) (certifiedT T e₂)
  | _, _, .ite _ e₁ e₂ => FM.bind2 (· && ·) (certifiedT T e₁) (certifiedT T e₂)
  | _, _, .callB name body _ => FM.callee T name name (certifiedT T body)
  | _, _, .match_ _ eE eO => FM.bind2 (· && ·) (certifiedT T eE) (certifiedT T eO)
  | _, _, .extMut _ args k => FM.map (args.certified && ·) (certifiedT T k)
  | _, _, .assign p _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .case _ sp eP eQ =>
    FM.bind2 (fun x y => sp.law.isSome && x && y) (certifiedT T eP) (certifiedT T eQ)
  | _, _, .put p _ _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .take (dflt := _) p _ k => FM.map (p.certified && ·) (certifiedT T k)
  | _, _, .borrowShr p body k =>
    FM.bind2 (fun x y => p.certified && x && y) (certifiedT T body) (certifiedT T k)
  | _, _, .borrowMut p body k =>
    FM.bind2 (fun x y => p.certified && x && y) (certifiedT T body) (certifiedT T k)
  | _, _, .callRefB name _ body args k =>
    FM.bind2 (fun x y => args.certified && x && y) (FM.callee T name name (certifiedT T body))
      (certifiedT T k)
  | _, _, .loop _ _ _ c body k =>
    FM.bind3 (fun x y z => x && y && z) (certifiedT T c) (certifiedT T body) (certifiedT T k)
  | _, _, e => FM.pure e.certified

theorem memOkT_spec (T : FnTable) (hT : T.Coh) : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.memOk) (memOkT T e) e.memOk := by
  fold_spec memOkT Exp.memOk hT

theorem certifiedT_spec (T : FnTable) (hT : T.Coh) : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.Coh T →
    FM.Spec (FM.NameR T fun f => f.body.certified) (certifiedT T e) e.certified := by
  fold_spec certifiedT Exp.certified hT

/-- `Program.memBytes` with each callee of the table visited once. -/
def memBytesT (T : FnTable) (p : Program) : Nat :=
  FM.run (FM.bind2 (fun x y => p.State.size + max x (p.stepTmp + y)) (memNeedT T p.init)
    (memNeedT T p.step))

theorem memBytesT_eq {T : FnTable} {p : Program} (h : p.Coh T) : memBytesT T p = p.memBytes :=
  FM.run_eq (FM.bind2_spec _ (memNeedT_spec T h.1 _ h.2.1) (memNeedT_spec T h.1 _ h.2.2))

/-- `memOk` of `init` and of `step`, with each callee of the table visited once. -/
def memOkP (T : FnTable) (p : Program) : Bool :=
  FM.run (FM.bind2 (· && ·) (memOkT T p.init) (memOkT T p.step))

theorem memOkP_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    memOkP T p = (p.init.memOk && p.step.memOk) :=
  FM.run_eq (FM.bind2_spec _ (memOkT_spec T h.1 _ h.2.1) (memOkT_spec T h.1 _ h.2.2))

/-- `Exp.certified` of `init` and of `step`, with each callee of the table visited once. -/
def certifiedP (T : FnTable) (p : Program) : Bool :=
  FM.run (FM.bind2 (· && ·) (certifiedT T p.init) (certifiedT T p.step))

theorem certifiedP_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    certifiedP T p = (p.init.certified && p.step.certified) :=
  FM.run_eq (FM.bind2_spec _ (certifiedT_spec T h.1 _ h.2.1) (certifiedT_spec T h.1 _ h.2.2))

/-- `lower` followed by `hoist`, with each callee of the table lowered once per key. A program
that `lower` refuses is refused with `lower`'s message. -/
def lowerTab (T : FnTable) (p : Program) : Except String Tab.Prog :=
  if memOkP T p && decide (memBytesT T p < 2 ^ 47) then .ok (hoistTab T p)
  else (lower p).map hoist

/-- For a program whose call sites agree with the table, the table lowering is `hoist` of
`lower`. -/
theorem lowerTab_eq {T : FnTable} {p : Program} (h : p.Coh T) :
    lowerTab T p = (lower p).map hoist := by
  unfold lowerTab
  rw [memOkP_eq h, memBytesT_eq h]
  split
  · rename_i hc
    simp only [lower, hc, ite_true, Except.map, hoistTab_eq T p h]
  · rfl

end Flat

end Millipede
