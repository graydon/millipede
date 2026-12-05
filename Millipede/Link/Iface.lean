module

public import Millipede.Top.ModSrcI
public import Millipede.Link.SrcConv
public import Millipede.Core.StackSig

@[expose] public section

/-!
# The machine contract of an import, from its interface

A module that calls a function of another module knows it by its interface (`IfaceDecl`), and the
proof of the importing module knows the callee's meaning only as a member of a function environment
that meets the interface's postcondition. `ImpIface` is what the proof asks of the machine-level
import that a link puts in the callee's place: on every entry that the convention describes and that
meets the interface's precondition, the import's precondition holds, its outcome is the member's
result as the convention hands it back, and its cost and stack lie within given bounds.

The link charges a call of an import the interface's cost bound at the call's arguments under the
interface's ceiling (`IfaceDecl.callCost`), and counts for its stack the interface's stack ceiling.

The convention of an interface hands a Core result back in two parts. A function with `&mut`
parameters returns the pair of its declared result and the tuple of those parameters' final values,
and the convention leaves the final values at the addresses the caller lent and returns the
declared result in words, or through a hidden result pointer, or not at all. `IfaceConv` adds to an
interface the split of its Core result into the two parts, and `IfaceAnswers` says that an outcome
holds a given Core result under the convention, which is `CoreAnswersC` with the result given rather
than computed from a body.

## Theorem map

- `IfaceConv.transport` and `ImpIface.transport`: an import that meets the exporter's interface
  meets every interface the exporter's implies (`IfaceDecl.Implies`), with the meaning read through
  the equal types.
- `ImpIface.mono`: larger bounds keep the contract.
- `IfaceDecl.Implies.charge`: the exporter's declared charge is within the importer's, which with
  `ImpIface.transport` carries an export's machine contract to its importer's declared bounds.
- `ImpSrcC.toIface`: an import that meets the contract of a Core function's body (`ImpSrcC`) meets
  the contract of that function's interface with the body's meaning, when the interface has the
  function's types and convention and the function's obligations follow from its precondition.
-/

namespace Millipede.IfaceConv

open Millipede.Flat Millipede.Comp.X64

/-- The read-only form of a parameter kind. -/
def _root_.Millipede.ParamKind.readOnly : ParamKind → ParamKind
  | .word => .word
  | .ref _ => .ref false
  | .slice _ => .slice false

/-- Parameter kinds `ks` with each one whose flag in `ms` is not set made read-only. -/
def maskKinds : List ParamKind → List Bool → List ParamKind
  | [], _ => []
  | k :: ks, [] => k.readOnly :: maskKinds ks []
  | k :: ks, m :: ms => (if m then k else k.readOnly) :: maskKinds ks ms

/-- Masking kinds by their own writability leaves them unchanged. -/
theorem maskKinds_isMut : (ks : List ParamKind) → maskKinds ks (ks.map ParamKind.isMut) = ks
  | [] => rfl
  | k :: ks => by cases k <;> simp [maskKinds, ParamKind.readOnly, ParamKind.isMut, maskKinds_isMut ks] <;> grind

/-- A read-only kind is not writable. -/
theorem readOnly_isMut (k : ParamKind) : k.readOnly.isMut = false := by cases k <;> rfl

/-- Kinds masked by no flags are all read-only. -/
theorem maskKinds_nil_isMut : (ks : List ParamKind) → ∀ k ∈ maskKinds ks [], k.isMut = false
  | [] => by simp [maskKinds]
  | k :: ks => by
    simp only [maskKinds, List.mem_cons, forall_eq_or_imp]
    exact ⟨readOnly_isMut k, maskKinds_nil_isMut ks⟩

/-- Parameters none of whose kinds is writable include no `&mut` parameter. -/
theorem _root_.Millipede.mutParams_readOnly : ∀ (ts : List Ty) (ks : List ParamKind) (ws : List UInt64),
    (∀ k ∈ ks, k.isMut = false) → mutParams ts ks ws = []
  | [], _, _, _ => by simp [mutParams]
  | _ :: _, [], _, _ => by simp [mutParams]
  | _ :: ts, k :: ks, ws, hk => by
    simp only [mutParams, hk k List.mem_cons_self, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact mutParams_readOnly ts ks _ fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')

variable (x : IfaceConv)

/-- The parameter types. -/
abbrev params : List Ty := x.decl.fsig.params

/-- The kind of each parameter, as the interface's convention gives it. -/
abbrev kinds : List ParamKind := x.decl.conv.kinds

/-- How the declared result comes back. -/
abbrev way : RetWay := x.decl.conv.ret

/-- The kind of each parameter as an output: its kind when it is `&mut`, and the read-only form of
its kind otherwise, so that a copy passed by address is not read as an output. -/
def outKinds : List ParamKind := maskKinds x.kinds x.muts

/-- The number of words the parameters take. -/
def words : Nat := (x.kinds.map ParamKind.words).sum

/-- The C argument words of a call with parameter words `ws` in parameter order and result address
`rp`: the result's address first when the result comes back through memory, then the parameters'
words in C's order. -/
def cArgs (ws : List UInt64) (rp : UInt64) : List UInt64 :=
  match x.way with
  | .ptr => rp :: cArgWords x.kinds ws
  | _ => cArgWords x.kinds ws

/-- The range a result in memory occupies at address `rp`, writable, and none for any other way. -/
def resRange (rp : UInt64) : List (Nat × Nat × Bool) :=
  match x.way with
  | .ptr => [(rp.toNat, x.res.size, true)]
  | _ => []

/-- The ranges a call lends its callee, each with whether the callee may write it: the ranges of the
reference and slice parameters, then the result's range. -/
def lent (ws : List UInt64) (rp : UInt64) : List (Nat × Nat × Bool) :=
  refRanges x.params x.kinds ws ++ x.resRange rp

/-- The outcome `out` of a call with result address `rp` holds the declared result `v`: in its
returned words, as the one returned word `rp` with the bytes at `rp` representing `v`, or, for a
result without bytes, as no returned word. This is proof-only evidence. -/
def RetAt (v : x.res.carrier) (rp : UInt64) (out : Outcome) : Prop :=
  match x.way with
  | .words => out.rets.length = x.res.slotN ∧ WordsRel x.res v (Frame.ofList out.rets) 0
  | .ptr => out.rets = [rp] ∧ RefDenotes out.bytes x.res rp.toNat v
  | .none => out.rets = []

/-- The convention of the importer's interface `d` that the exporter's convention `x` gives, when
the exporter's interface implies `d`: the same split, read through the equal result types. -/
def transport (x : IfaceConv) (d : IfaceDecl) (h : x.decl.Implies d) : IfaceConv :=
  ⟨d, x.res, x.outs, fun v => x.split (cast (congrArg Ty.carrier h.ret.symm) v), x.muts⟩

/-- The meaning of the exporter's interface read as a meaning of the importer's interface `d`, when
the exporter's interface implies `d`: the arguments and the result cross the equal types. -/
def transportSem (x : IfaceConv) {d : IfaceDecl} (h : x.decl.Implies d)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) :
    Oracle → Env d.fsig.params → World → d.fsig.ret.carrier × World :=
  fun oracle env w =>
    let r := sem oracle (cast (congrArg Env h.params.symm) env) w
    (cast (congrArg Ty.carrier h.ret) r.1, r.2)

end Millipede.IfaceConv

namespace Millipede.Comp.X64

open Millipede.Flat

/-! ## The bounds an interface declares -/

/-- The charges that interfaces `xs` declare, aligned with their signatures. -/
def _root_.Millipede.IfaceConv.costs : (xs : List IfaceConv) → CostEnv (IfaceConv.sigs xs)
  | [] => .nil
  | x :: xs => .cons x.decl.callCost (IfaceConv.costs xs)

/-- The stack bytes per call that interfaces `xs` declare, aligned with their signatures. -/
def _root_.Millipede.IfaceConv.stacks : (xs : List IfaceConv) → StackEnv (IfaceConv.sigs xs)
  | [] => .nil
  | x :: xs => .cons x.decl.stackCeil (IfaceConv.stacks xs)

/-- The exporter's declared charge, at arguments read across from the importer's, is within the
importer's declared charge, when the exporter's interface implies the importer's and the arguments
meet the importer's precondition. The exporter's bound is at most the importer's there
(`IfaceDecl.Implies.cost`), and its ceiling at most the importer's (`IfaceDecl.Implies.ceil`). -/
theorem _root_.Millipede.IfaceDecl.Implies.charge {exp imp : IfaceDecl} (hI : exp.Implies imp)
    (env : Env imp.fsig.params) (hr : imp.fsig.req env) :
    min (exp.callCost.atArgs (cast (congrArg Env hI.params.symm) env)) exp.callCost.ceil ≤
      min (imp.callCost.atArgs env) imp.callCost.ceil := by
  have hle := hI.cost env hr
  have hc := hI.ceil
  obtain ⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack, gceil, gsc⟩ := exp
  obtain ⟨dname, ⟨dps, dret, dreq⟩, dpost, dconv, ddecl, dcost, dstack, dceil, dsc⟩ := imp
  obtain ⟨-, hp, -, -, -, -, -, -, -, -⟩ := id hI
  dsimp only at hp
  subst hp
  cases gcost <;> cases dcost <;> simp_all [CostExp.LeAt, IfaceDecl.callCost] <;> omega

/-- The outcome `out` of a call with parameter words `ws`, result address `rp` and memory `h` holds
the Core result `r` under the convention `x`. The outcome's world is the result's world. When that
world is running, the outcome holds the declared result, each `&mut` parameter holds its final value,
and every byte outside the writable lent ranges keeps its value. A copy passed by address is lent
writable, so the callee may clobber it, but it holds no promised final value. This is proof-only evidence. -/
structure IfaceAnswers (x : IfaceConv) (r : x.decl.fsig.ret.carrier × World) (ws : List UInt64)
    (rp : UInt64) (h : Heap) (out : Outcome) : Prop where
  /-- the outcome's world is the result's world -/
  world : out.world = r.2
  /-- a running call holds the declared result -/
  rets : out.world.halted = false → x.RetAt (x.split r.1).1 rp out
  /-- a running call leaves each `&mut` parameter's final value at its range -/
  writes : out.world.halted = false →
    OutsDenote out.bytes (mutParams x.params x.outKinds ws) x.outs (x.split r.1).2
  /-- a running call keeps every byte outside the writable lent ranges -/
  keeps : out.world.halted = false → ∀ a : UInt64,
    (∀ b n, (b, n, true) ∈ x.lent ws rp → ¬ InR b n a.toNat) → out.bytes a = h a

/-- The entries of a call that an interface's contract speaks of: the C argument words are in the
argument registers of frame `vs`, the parameter words `ws` denote `env`, the writable lent ranges
are apart, no lent range wraps, a result address is aligned, and the arguments meet the interface's
precondition. This is proof-only evidence. -/
structure IfaceEntry (k : Nat) (x : IfaceConv) (ws : List UInt64) (rp : UInt64) (h : Heap)
    (vs : List UInt64) (env : Env x.params) : Prop where
  /-- the frame holds the C argument words in the argument registers -/
  args : ArgsAt k (x.cArgs ws rp) (Flat.Frame.ofList vs)
  /-- the parameter words denote the environment -/
  denotes : ArgsDenote h env x.kinds (ws.take x.words)
  /-- the writable lent ranges are apart -/
  disjoint : MutDisjoint (x.lent (ws.take x.words) rp)
  /-- no lent range runs past the top of the address space -/
  noWrap : ∀ b n m, (b, n, m) ∈ x.lent (ws.take x.words) rp → b + n ≤ 2 ^ 64
  /-- a result in memory has an aligned address -/
  resAligned : x.way = .ptr → Aligned x.res rp.toNat
  /-- the arguments meet the interface's precondition -/
  req : x.decl.fsig.req env

/-- Import `im` of a module whose frames start at slot `k` meets the interface with convention `x`
whose meaning is `sem`, within the charge `charge` in units of the open semantics' clock and `stack`
bytes of stack: on every entry the interface's contract speaks of, the import's precondition holds,
from a running world its outcome holds `sem`'s result under the convention, and it costs at most the
smaller of the charge at the entry's arguments and the charge's ceiling; its stack is at most
`stack`; and every call of it from a running world on its precondition only appends events. This is proof-only evidence. -/
structure ImpIface (k : Nat) (x : IfaceConv)
    (sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) (charge : CallCost x.params)
    (stack : Nat) (im : Imp) : Prop where
  /-- the import's precondition holds on every entry of the contract -/
  pre : ∀ oracle ws rp h w vs env, IfaceEntry k x ws rp h vs env → im.pre oracle vs h w
  /-- the import's outcome from a running entry holds the meaning's result -/
  core : ∀ oracle ws rp h w vs env, IfaceEntry k x ws rp h vs env → w.halted = false →
    IfaceAnswers x (sem oracle env w) (ws.take x.words) rp h (im.mean oracle vs h w)
  /-- the import costs at most its charge at the arguments, under the ceiling, on every entry of the
  contract -/
  cost : ∀ oracle ws rp h w vs env, IfaceEntry k x ws rp h vs env →
    im.cost oracle vs h w ≤ min (charge.atArgs env) charge.ceil
  /-- the import's stack is at most `stack` -/
  stack : im.stack ≤ stack
  /-- a call of the import from a running world on its precondition only appends events, whether
  or not the entry is one of the contract's -/
  events : ∀ oracle vs h (w : World), w.halted = false → im.pre oracle vs h w →
    w.events <+: (im.mean oracle vs h w).world.events

/-- Larger bounds keep an import's contract: a charge at least as large wherever the precondition
holds, and a larger stack. -/
theorem ImpIface.mono {k : Nat} {x : IfaceConv}
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World} {charge charge' : CallCost x.params}
    {stack stack' : Nat} {im : Imp} (h : ImpIface k x sem charge stack im)
    (hc : ∀ env, x.decl.fsig.req env → min (charge.atArgs env) charge.ceil ≤ min (charge'.atArgs env) charge'.ceil)
    (hs : stack ≤ stack') : ImpIface k x sem charge' stack' im :=
  ⟨h.pre, h.core, fun o ws rp hp w vs env he => Nat.le_trans (h.cost o ws rp hp w vs env he) (hc env he.req),
    Nat.le_trans h.stack hs, h.events⟩

/-! ## Transport along `IfaceDecl.Implies` -/

/-- An import that meets the exporter's interface meets the importer's interface `d` that it
implies, with the meaning read through the equal types, within the importer's charge `charge'` and
stack `stack'` when they cover the exporter's. The two interfaces have the same types and
convention, so their entries and answers are the same, and the importer's precondition gives the
exporter's. The proof substitutes the equal types and convention and then reads each field across. -/
theorem ImpIface.transport {k : Nat} {x : IfaceConv} {d : IfaceDecl} (hI : x.decl.Implies d)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World} {charge : CallCost x.params}
    {stack : Nat} {im : Imp} (h : ImpIface k x sem charge stack im) {charge' : CallCost d.fsig.params}
    {stack' : Nat}
    (hcost : ∀ env, d.fsig.req env → min (charge.atArgs (cast (congrArg Env hI.params.symm) env)) charge.ceil ≤
      min (charge'.atArgs env) charge'.ceil) (hs : stack ≤ stack') :
    ImpIface k (x.transport d hI) (x.transportSem hI sem) charge' stack' im := by
  -- make the two interfaces' types and convention syntactically equal
  obtain ⟨⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack, gceil, gsc⟩, res, outs, split, muts⟩ := x
  obtain ⟨dname, ⟨dps, dret, dreq⟩, dpost, dconv, ddecl, dcost, dstack, dceil, dsc⟩ := d
  obtain ⟨-, hp, hr, hc, hreq, -, -, -, -, -⟩ := id hI
  dsimp only at hp hr hc hreq
  subst hp hr hc
  -- every entry of the importer's interface is one of the exporter's
  have entry : ∀ ws rp hp vs env,
      IfaceEntry k (IfaceConv.transport ⟨⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack, gceil, gsc⟩,
        res, outs, split, muts⟩ ⟨dname, ⟨gps, gret, dreq⟩, dpost, gconv, ddecl, dcost, dstack, dceil, dsc⟩ hI) ws rp hp vs env →
      IfaceEntry k ⟨⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack, gceil, gsc⟩, res, outs, split, muts⟩
        ws rp hp vs env :=
    fun ws rp hp vs env e => ⟨e.args, e.denotes, e.disjoint, e.noWrap, e.resAligned, hreq env e.req⟩
  exact ⟨fun o ws rp hp w vs env e => h.pre o ws rp hp w vs env (entry ws rp hp vs env e),
    fun o ws rp hp w vs env e hw => by
      have a := h.core o ws rp hp w vs env (entry ws rp hp vs env e) hw
      exact ⟨a.world, a.rets, a.writes, a.keeps⟩,
    fun o ws rp hp w vs env e => Nat.le_trans (h.cost o ws rp hp w vs env (entry ws rp hp vs env e))
      (hcost env e.req), Nat.le_trans h.stack hs, h.events⟩

/-! ## The contract of a Core body as an interface's -/

/-- The interface of a Core function with convention `x`, precondition `x.src.requires`,
postcondition `post`, declaration `decl` and the calling convention `conv`, whose kinds and result
way are `x`'s. -/
def ExportConv.iface (x : ExportConv)
    (post : Env x.src.fn.params → World → x.src.fn.ret.carrier × World → Prop) (decl : Mod.Decl)
    (conv : SigConv) : IfaceConv :=
  ⟨⟨x.src.fn.name, ⟨x.src.fn.params, x.src.fn.ret, x.src.requires⟩, post, conv, decl, none, none, 0, 0⟩,
    x.res, x.outs, x.split, x.src.kinds.map ParamKind.isMut⟩

/-- An import that meets the contract of a Core function's body (`ImpSrcC`) meets the contract of
the function's interface, with the body's meaning and with the body's steps bounded by `cost`, when
the interface's convention has the function's kinds and result way and the function's obligations
follow from its precondition (`ReqSafe`), and when the import only appends events. The entries of the two contracts are the same once the
precondition gives the body's safety, so each field is read across. -/
theorem ImpSrcC.toIface {k : Nat} {x : ExportConv} {im : Imp} (h : ImpSrcC k x im)
    (hreq : x.src.ReqSafe) {post : Env x.src.fn.params → World → x.src.fn.ret.carrier × World → Prop}
    {decl : Mod.Decl} {conv : SigConv} (hk : conv.kinds = x.src.kinds) (hr : conv.ret = x.way)
    (hext : ∀ oracle vs h (w : World), w.halted = false → im.pre oracle vs h w →
      w.events <+: (im.mean oracle vs h w).world.events)
    {cost : Nat} (hcost : ∀ oracle (env : Env x.src.fn.params) w,
      (x.src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !x.outs.isEmpty) env w).steps ≤ cost) :
    ImpIface k (x.iface post decl conv) (fun oracle env w => x.src.fn.body.denote oracle .nil env w)
      (.const cost) im.stack im := by
  -- the interface's words, arguments and lent ranges are the export's
  have hw : (x.iface post decl conv).words = x.src.words := by
    simp only [IfaceConv.words, ExportConv.iface, IfaceConv.kinds, hk, ExportSrc.words]
  have hc : ∀ ws rp, (x.iface post decl conv).cArgs ws rp = x.cArgs ws rp := by
    intro ws rp; simp only [IfaceConv.cArgs, ExportConv.cArgs, ExportConv.iface, IfaceConv.way,
      IfaceConv.kinds, hk, hr]; cases x.way <;> rfl
  have hl : ∀ ws rp, (x.iface post decl conv).lent ws rp = x.lent ws rp := by
    intro ws rp; simp only [IfaceConv.lent, ExportConv.lent, IfaceConv.resRange, ExportConv.resRange,
      ExportConv.iface, IfaceConv.way, IfaceConv.kinds, IfaceConv.params, hk, hr]; cases x.way <;> rfl
  -- an entry of the interface's contract is an entry of the body's
  have entry : ∀ oracle ws rp hp w vs env, IfaceEntry k (x.iface post decl conv) ws rp hp vs env →
      ConvEntry k x oracle ws rp hp w vs env := by
    intro oracle ws rp hp w vs env e
    have hd := e.denotes
    rw [hw] at hd
    simp only [ExportConv.iface, IfaceConv.kinds, IfaceConv.params, hk] at hd
    exact ⟨hc ws rp ▸ e.args, hd, by rw [← hw, ← hl]; exact e.disjoint,
      by rw [← hw, ← hl]; exact e.noWrap, by rw [← hr]; exact e.resAligned,
      hreq oracle env w e.req⟩
  refine ⟨fun oracle ws rp hp w vs env e => ?_, fun oracle ws rp hp w vs env e hwr => ?_,
    fun oracle ws rp hp w vs env e => Nat.le_trans (h.cost oracle ws rp hp w vs env
      (entry oracle ws rp hp w vs env e)) (Nat.le_min.2 ⟨hcost oracle env w, hcost oracle env w⟩), Nat.le_refl _,
    hext⟩
  · have E := entry oracle ws rp hp w vs env e
    exact h.pre oracle ws rp hp w vs ⟨⟨env, E.denotes, E.safe⟩, E.disjoint, E.noWrap, E.resAligned⟩ E.args
  · have a := h.core oracle ws rp hp w vs env (entry oracle ws rp hp w vs env e) hwr
    rw [hw]
    refine ⟨a.world, fun hh => ?_, fun hh => ?_, fun hh => ?_⟩
    · have := a.rets hh
      simp only [IfaceConv.RetAt, ExportConv.RetAt, ExportConv.iface, IfaceConv.way, hr] at this ⊢
      exact this
    · simpa [ExportConv.iface, IfaceConv.outKinds, IfaceConv.kinds, IfaceConv.params, hk, IfaceConv.maskKinds_isMut]
        using a.writes hh
    · rw [hl]; exact a.keeps hh

end Millipede.Comp.X64
