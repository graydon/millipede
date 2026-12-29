module

public import Millipede.Compile.LowerCtAtoms

/-!
# Constant-time leakage-equivalence lemmas for Core expressions

Proves `lowerExp_sameLeak` by structural induction over Core expressions, using `OneRun`,
`SameLeak`, `SafeFlat` (`LowerCtBase`), and `resolvePlace_sameLeak` (`LowerCtAtoms`).
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Lower.Sim Millipede.Flat
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-- Environment, oracle, and callee-leakage assumptions shared across an expression's proof. -/
public structure CtRunCtx (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) (e : Exp) : Prop where
  env₁ : run₁.core = ⟨.w64, env o₁, o₁⟩
  env₂ : run₂.core = ⟨.w64, env o₂, o₂⟩
  envOk : EnvLabelled lctx₁.labels env
  ext : ExternsNoninterfere .w64 lctx₁.labels
  agree : Noninterference.OraclesAgree lctx₁.labels o₁ o₂
  fcallees : FlatCalleesLeak lctx₁ lctx₂ e
  calls : ∀ sym sig, (sym, sig) ∈ Lower.callSites e →
    ∀ own inst, lctx₁.labels (.fn sym) = some own →
      Noninterferes lctx₁.labels sig.params (own.at inst) (fun o => env o sym) .w64

/-- A memory destination's address slot does not belong to any live cell. -/
@[expose] public def DestNotCell (run₁ run₂ : Run .w64) (scope : Lower.Scope) (dest : Dest) : Prop :=
  ∀ a o, dest = .mem a o →
    (∀ c ∈ cellsOf run₁ scope, a ∉ c.slots) ∧ (∀ c ∈ cellsOf run₂ scope, a ∉ c.slots)

/-- Simulation, evaluation, and visit-typing data for one Core/Flat run of `e`. -/
public structure OneRun (run : Run .w64) (low : Lowered) (chk : Checked) (e : Exp)
    (st : Core.State) (fst : Flat.State 64) (out : Core.Outcome) : Prop where
  before : Before run low chk e st fst
  eval : e.eval run.core st = some out
  typed : ∀ x ∈ Borrow.NoAlias.visits run.core e st, TypeSound.Typed run.core x

/-- Induction hypothesis for `lowerExp_sameLeak`. -/
@[expose] public def SameLeakHyp (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) (e : Exp) : Prop :=
  ∀ {retTree : LabelTree} {cells : List LabelCheck.Cell} {ctOut : LabelCheck.Out}
    {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
    {out₁ out₂ : Core.Outcome},
    CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂ →
    CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e →
    OneRun run₁ low chk e st₁ fst₁ out₁ → OneRun run₂ low chk e st₂ fst₂ out₂ →
    LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok ctOut →
    ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false e = true →
    DestAgree low.before low.dest fst₁ fst₂ → DestNotCell run₁ run₂ low.scope low.dest →
    RefAgree cells out₁.state out₂.state ∧ SameLeak lctx₁ lctx₂ low.code fst₁ fst₂

section Helpers
variable {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
  {env : Oracle → Core.Env} {o₁ o₂ : Oracle}
  {retTree : LabelTree} {cells : List LabelCheck.Cell} {scope : Lower.Scope} {alloc : Alloc}
  {low : Lowered} {chk : Checked} {st₁ st₂ : Core.State} {fst₁ fst₂ : Flat.State 64}
  {out₁ out₂ : Core.Outcome}

private theorem ret_sim_w64 (a : Atom) : ExpSim .w64 (.ret a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨_, src, _⟩, _, srcOk, _, _, retOk, lowCode, rfl⟩ := by
    simpa only [lowerExp_ret, M.bind_ok, M.pure_ok, seqs] using before.lowered
  obtain ⟨v, value, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  obtain ⟨_, found⟩ := atomSrc_found before.inv.tick srcOk (before.inv.runOk.coreWidth ▸ value)
  obtain rfl := atomSrc_typed (t := low.scope.resultTy) before.agrees
    (by rw [← before.agrees.result]; exact typed_ret before.typed) srcOk
  obtain ⟨_, fst₂, charged, le, cost, ends, returns, inv₂⟩ :=
    emitReturn_ends (found.returnReady before.inv.tick before.agrees.resultClass
      (grows_atomSrc _ _ _ _ _ srcOk).slots) retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach ends)
  exact ⟨fuel, by
    rw [← lowCode, ran]
    exact ⟨v, rfl, returns, inv₂.withCost (cost := fst₂.cost + charged) (by
      simpa [cost, found.fresh.cost, State.tick] using
        charge_le before.inv.cost (Nat.le_trans le before.workFits))⟩⟩

mutual
public theorem expSim_w64 : (e : Exp) → ExpSim .w64 e
  | .atom a => atom_sim .w64 a | .bin op ty a b => bin_sim .w64 op ty a b
  | .checked op ty a b => checked_sim .w64 op ty a b | .un op ty a => un_sim .w64 op ty a
  | .read p => read_sim .w64 p | .borrow ex p => borrow_sim .w64 ex p
  | .borrow2 p q => borrow2_sim .w64 p q | .slice ex p lo hi => slice_sim .w64 ex p lo hi
  | .len p => len_sim .w64 p | .mk ty args => mk_sim .w64 ty args
  | .ctor ty tag payload => ctor_sim .w64 ty tag payload
  | .call callee sig args => call_sim .w64 callee sig args
  | .letIn _ bound body => letIn_sim .w64 (expSim_w64 bound) (expSim_w64 body)
  | .assign p rhs => assign_sim .w64 p rhs (expSim_w64 rhs)
  | .seq first second => seq_sim .w64 (expSim_w64 first) (expSim_w64 second)
  | .ite _ t f => ite_sim .w64 (expSim_w64 t) (expSim_w64 f)
  | .matchEnum _ arms => matchEnum_sim .w64 (armsSim_w64 arms)
  | .switch _ _ arms dflt => switch_sim .w64 (armsSim_w64 arms) (expSim_w64 dflt)
  | .loop _ _ _ _ body => loop_sim .w64 (expSim_w64 body)
  | .brk => brk_sim .w64 | .cont => cont_sim .w64 | .ret a => ret_sim_w64 a

private theorem armsSim_w64 : (arms : ExpList) → ArmsSim .w64 arms
  | .nil => trivial | .cons arm rest => ⟨expSim_w64 arm, armsSim_w64 rest⟩
end

private theorem OneRun.finish {run : Run .w64} {e : Exp} {st : Core.State} {fst : Flat.State 64}
    {out : Core.Outcome} (r : OneRun run low chk e st fst out) :
    ∃ f, Finish run low.scope low.before chk.ty low.dest fst out (Flat.exec run.flat f low.code fst) :=
  expSim_w64 e run low chk st fst out r.before r.eval

private theorem CtRunCtx.sub {e e₀ : Exp} (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₀)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀) :
    CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e :=
  { rctx with fcallees := ⟨fun s sg hm => rctx.fcallees.fns s sg (hsub s sg hm)⟩
              calls := fun s sg hm => rctx.calls s sg (hsub s sg hm) }

private theorem CtRunCtx.lock {e e₀ : Exp} (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₀)
    {out : LabelCheck.Out} {r₁ r₂ : Core.Outcome}
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false e = .ok out)
    (hrel : LabelSound.Rel lctx₁.labels cells st₁ st₂)
    (ht₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core e st₁, TypeSound.Typed run₁.core x)
    (ht₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core e st₂, TypeSound.Typed run₂.core x)
    (hsub : ∀ sym sig, (sym, sig) ∈ Lower.callSites e → (sym, sig) ∈ Lower.callSites e₀)
    (ev₁ : e.eval run₁.core st₁ = some r₁) (ev₂ : e.eval run₂.core st₂ = some r₂) :
    LabelSound.Lock ⟨lctx₁.labels, retTree⟩ cells out r₁ r₂ :=
  LabelSound.lock rctx.envOk rctx.ext rctx.agree (ctCheck_implies_check _ _ _ _ _ hchk) hrel
    (rctx.env₁ ▸ ht₁) (rctx.env₂ ▸ ht₂) (fun s sg hs => rctx.calls s sg (hsub s sg hs))
    (rctx.env₁ ▸ ev₁) (rctx.env₂ ▸ ev₂)

private theorem finish_ne {run : Run .w64} {ty : Option Ty} {dest : Dest} {fst : Flat.State 64}
    {out : Core.Outcome} {fo : Flat.Outcome 64}
    (fin : Finish run scope alloc ty dest fst out fo) : fo ≠ .outOfFuel ∧ fo ≠ .stuck := by
  cases fo <;> simp_all [Finish]

private theorem leaf_refAgree (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope alloc st₁ st₂ fst₁ fst₂)
    (h₁ : out₁.state.cells = st₁.cells) (h₂ : out₂.state.cells = st₂.cells) :
    RefAgree cells out₁.state out₂.state := fun i c hc hr => by
  rw [h₁, h₂]; exact ct.refAgree i c hc hr

private theorem sameLeak_of_safeFlat {e : Exp} {post : SlotSet}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk e st₁ fst₁ out₁) (r₂ : OneRun run₂ low chk e st₂ fst₂ out₂)
    (hd : DestAgree low.before low.dest fst₁ fst₂)
    (hs : SafeFlat (ctPub low.scope low.dest) low.code post) :
    SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ := by
  obtain ⟨f₁, fin₁⟩ := r₁.finish; obtain ⟨f₂, fin₂⟩ := r₂.finish
  exact (SafeFlatBr.sound hs (ct.frameAgree hd)
    (f₁ := f₁) (by rw [← ct.ctx₁]; rfl) (finish_ne fin₁).1 (finish_ne fin₁).2
    (f₂ := f₂) (by rw [← ct.ctx₂]; rfl) (finish_ne fin₂).1 (finish_ne fin₂).2).1

public theorem finish_normal_inv {run : Run .w64} {ty : Option Ty} {dest : Dest}
    {fst : Flat.State 64} {v : Val} {st' : Core.State} {fo : Flat.Outcome 64}
    (fin : Finish run scope alloc ty dest fst ⟨.normal v, st'⟩ fo) :
    ∃ fst', fo = .normal fst' ∧ Keeps run scope alloc ty dest fst fst' ∧
      Inv run scope alloc st' fst' ∧
      (∀ t cell, ty = some t → destCell fst' t dest = some cell →
        Holds .w64 (homeIn run scope) fst' cell v) := by
  cases fo with | normal fst' => exact ⟨fst', rfl, fin.1, fin.2.2.1, fin.2.2.2⟩ | _ => simp [Finish] at fin

private theorem finish_uncharge_exec {run : Run .w64} {a : Alloc} {ty : Option Ty} {dest : Dest}
    {fst : Flat.State 64} {d : Nat} {out : Core.Outcome} {f : Nat} {s : Flat.Stmt}
    (h : Finish run scope a ty dest { fst with cost := fst.cost + d } out
      (Flat.exec run.flat f s { fst with cost := fst.cost + d })) :
    Finish run scope a ty dest fst out (Flat.exec run.flat f s fst) :=
  ((exec_addCost (width := 64) run.flat d f s fst) ▸ h).uncharge.restart rfl rfl

private theorem CtInv.update {cells' : List LabelCheck.Cell} {scope' : Lower.Scope} {a a' : Alloc}
    {st₁' st₂' : Core.State} {fst₁' fst₂' : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a st₁ st₂ fst₁ fst₂)
    (inv₁ : Inv run₁ scope' a' st₁' fst₁') (inv₂ : Inv run₂ scope' a' st₂' fst₂')
    (rel : LabelSound.Rel lctx₁.labels cells' st₁' st₂') (refAgree : RefAgree cells' st₁' st₂') :
    CtInv run₁ run₂ lctx₁ lctx₂ cells' scope' a' st₁' st₂' fst₁' fst₂' :=
  { inv₁, inv₂, rel, refAgree, hsl := ct.hsl, ctx₁ := ct.ctx₁, ctx₂ := ct.ctx₂,
    dataAddrEq := inv₁.dataAddr.trans ((ct.inv₁.dataAddr.symm.trans
      (ct.dataAddrEq.trans ct.inv₂.dataAddr)).trans inv₂.dataAddr.symm),
    hiddenEq := ct.hiddenEq, targetsEq := ct.targetsEq, freeEq := ct.freeEq }

private theorem sameLeak_tick_tail {e : Exp} {body : Flat.Stmt} {s₁ s₂ : Core.State} {v₁ v₂ : Val}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk e st₁ fst₁ ⟨.normal v₁, s₁⟩)
    (r₂ : OneRun run₂ low chk e st₂ fst₂ ⟨.normal v₂, s₂⟩) (hcode : low.code = .seq (.tick 1) body)
    (hbody : ∀ f₁ f₂, Reaches lctx₁.ctx body { fst₁ with cost := fst₁.cost + 1 } f₁ →
      Reaches lctx₂.ctx body { fst₂ with cost := fst₂.cost + 1 } f₂ →
      SameLeak lctx₁ lctx₂ body { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 }) :
    SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ := by
  obtain ⟨n₁, fin₁⟩ := r₁.finish; obtain ⟨n₂, fin₂⟩ := r₂.finish
  obtain ⟨f₁, hf₁, _⟩ := finish_normal_inv fin₁; obtain ⟨f₂, hf₂, _⟩ := finish_normal_inv fin₂
  rw [hcode] at hf₁ hf₂ ⊢
  exact SameLeak.tick_tail ⟨n₁, ct.ctx₁ ▸ hf₁⟩ ⟨n₂, ct.ctx₂ ▸ hf₂⟩ (hbody f₁ f₂)

private theorem destAgree_of_keeps {a₀ a₁ : Alloc} {ty : Option Ty} {dest d : Dest}
    {fst₁' fst₂' : Flat.State 64} (hd : DestAgree a₀ d fst₁ fst₂)
    (hnc : DestNotCell run₁ run₂ scope d) (hg : Alloc.Grows a₀ a₁)
    (k₁ : Keeps run₁ scope a₀ ty dest fst₁ fst₁') (k₂ : Keeps run₂ scope a₀ ty dest fst₂ fst₂')
    (hdisj : ∀ a o, d = .mem a o → a ∉ destWrites dest) : DestAgree a₁ d fst₁' fst₂' :=
  ⟨fun a o heq => by
    obtain ⟨heq_s, hlt⟩ := hd.1 a o heq; obtain ⟨nc₁, nc₂⟩ := hnc a o heq
    exact ⟨by rw [k₁.slots a hlt (fun c hc ha => absurd ha (nc₁ c hc)) (hdisj a o heq),
        k₂.slots a hlt (fun c hc ha => absurd ha (nc₂ c hc)) (hdisj a o heq), heq_s],
      Nat.lt_of_lt_of_le hlt hg.slots⟩,
   fun g hg' => Nat.lt_of_lt_of_le (hd.2 g hg') hg.slots⟩

private theorem destNotCell_push {a₀ a₁ : Alloc} {nv : Var} {dest : Dest}
    (hd : DestAgree a₀ dest fst₁ fst₂) (hnc : DestNotCell run₁ run₂ scope dest)
    (fh₁ : FreshHome run₁ a₀ a₁ nv) (fh₂ : FreshHome run₂ a₀ a₁ nv) :
    DestNotCell run₁ run₂ (scope.push nv) dest := fun a o heq => by
  obtain ⟨_, hlt⟩ := hd.1 a o heq; obtain ⟨nc₁, nc₂⟩ := hnc a o heq
  exact ⟨fun c hc ha => (List.mem_cons.1 (cellsOf_push .. ▸ hc)).elim
      (fun h => by have := (fh₁.slots a (h ▸ ha)).1; omega) (fun h => nc₁ c h ha),
    fun c hc ha => (List.mem_cons.1 (cellsOf_push .. ▸ hc)).elim
      (fun h => by have := (fh₂.slots a (h ▸ ha)).1; omega) (fun h => nc₂ c h ha)⟩

private theorem OneRun.sub {run : Run .w64} {low' : Lowered} {chk' : Checked} {e sub : Exp}
    {st st' : Core.State} {fst fst' : Flat.State 64} {out out' : Core.Outcome}
    (r : OneRun run low chk e st fst out)
    (hlow : lowerExp low'.scope sub low'.dest low'.before = .ok (low'.code, low'.after))
    (fits : low'.after.dataMax ≤ run.dataBytes) (workFits : low'.after.work ≤ run.work)
    (typed : Check.typeOf chk'.ctx sub = .ok chk'.ty)
    (borrowed : ∃ x, Borrow.borrowExp chk'.ctx chk'.loans chk'.liveAfter sub = .ok x)
    (agrees : Agrees low'.scope chk'.ctx) (sites : SitesWithin sub e)
    (inv : Inv run low'.scope low'.before st' fst')
    (dest : ∀ t, chk'.ty = some t → DestOk run low'.scope low'.before fst' t low'.dest)
    (ev : sub.eval run.core st' = some out')
    (hvis : ∀ v ∈ Borrow.NoAlias.visits run.core sub st',
      v ∈ Borrow.NoAlias.visits run.core e st) : OneRun run low' chk' sub st' fst' out' :=
  ⟨⟨hlow, fits, workFits, typed, borrowed, agrees, r.before.callees.mono sites, inv,
    fun v mv => r.before.sound v (hvis v mv), dest⟩, ev, fun x mx => r.typed x (hvis x mx)⟩

private theorem destOk_none {run : Run .w64} {a : Alloc} {fst : Flat.State 64} {t : Ty} :
    DestOk run scope a fst t .none :=
  ⟨by simp [destSlots], rfl, ⟨by simp [destSlots], by simp [destCell]⟩, by simp⟩

private theorem twoAtom_pub_reaches {before a₁ a₂ : Alloc} {dest : Dest} {lhs rhs : Atom}
    {c1 c2 : Flat.Stmt} {a b : Flat.Operand} {ty : Scalar} {ll lr : LabelTree} {v₁ v₂ : Nat}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope before st₁ st₂ fst₁ fst₂)
    (hd : DestAgree before dest fst₁ fst₂)
    (h1 : Lower.atomOperand scope lhs before = .ok ((c1, a), a₁))
    (h2 : Lower.atomOperand scope rhs a₁ = .ok ((c2, b), a₂))
    (hll : atomLabel cells lhs = .ok ll) (hlr : atomLabel cells rhs = .ok lr)
    (hns₁ : ll.isSecret = false) (hns₂ : lr.isSecret = false)
    (ha₁ : lhs.evalScalar .w64 st₁.cells ty = some v₁)
    (hb₁ : rhs.evalScalar .w64 st₁.cells ty = some v₂) :
    let pub := ((SlotSet.ofDest dest).or (.ofOp a)).or (.ofOp b)
    ∃ m₁₁ m₂₁ m₁₂ m₂₂,
      Reaches lctx₁.ctx c1 fst₁ m₁₁ ∧ Reaches lctx₂.ctx c1 fst₂ m₂₁ ∧ SameLeak lctx₁ lctx₂ c1 fst₁ fst₂ ∧
      Reaches lctx₁.ctx c2 m₁₁ m₁₂ ∧ Reaches lctx₂.ctx c2 m₂₁ m₂₂ ∧ SameLeak lctx₁ lctx₂ c2 m₁₁ m₂₁ ∧
      OnlyFresh before fst₁ m₁₂ ∧ OnlyFresh before fst₂ m₂₂ ∧ pub.Bounded a₂.nextSlot ∧
      FrameAgree pub m₁₂ m₂₂ ∧ Operand.readsIn pub a ∧ Operand.readsIn pub b := by
  have hg₁ := grows_atomOperand _ _ _ _ _ h1; have hg₂ := grows_atomOperand _ _ _ _ _ h2
  obtain ⟨_, m₁₁, m₂₁, r₁₁, r₂₁, sl₁, of₁₁, of₂₁, ea₁, ea₂⟩ :=
    atomOperand_pub_eq ct h1 hll hns₁ (Atom.evalScalar_eval ha₁)
  have ct₁ := ct.ofFresh hg₁ of₁₁ of₂₁
  obtain ⟨_, m₁₂, m₂₂, r₁₂, r₂₂, sl₂, of₁₂, of₂₂, eb₁, eb₂⟩ :=
    atomOperand_pub_eq ct₁ h2 hlr hns₂ (Atom.evalScalar_eval hb₁)
  have ha_lt : ∀ k, a = .slot k → k < a₁.nextSlot := fun _ hk => atomOperand_below ct.inv₁ (hk ▸ h1)
  have hd₂ := DestAgree.of_onlyFresh (DestAgree.of_onlyFresh hd hg₁ of₁₁ of₂₁) hg₂ of₁₂ of₂₂
  have hda := of₁₂.dataAddr.trans (ct₁.dataAddrEq.trans of₂₂.dataAddr.symm)
  refine ⟨m₁₁, m₂₁, m₁₂, m₂₂, r₁₁, r₂₁, sl₁, r₁₂, r₂₂, sl₂, of₁₁.trans (of₁₂.mono hg₁.slots),
    of₂₁.trans (of₂₂.mono hg₁.slots), fun k hk => ?_, ?_, by cases a <;> simp, by cases b <;> simp⟩
  · rcases hk with (h | h) | h
    · exact hd₂.bounded k h
    · cases a <;> simp at h; exact Nat.lt_of_lt_of_le (ha_lt _ rfl) hg₂.slots |> (h ▸ ·)
    · cases b <;> simp at h; exact h ▸ atomOperand_below ct₁.inv₁ h2
  · exact ((hd₂.frameAgree hda).or (FrameAgree.ofOp hda (by
      cases a with | imm _ => rfl | slot s =>
        simp only [Flat.Operand.eval, of₁₂.slots s (ha_lt s rfl), of₂₂.slots s (ha_lt s rfl)]
        exact ea₁.trans ea₂.symm))).or (FrameAgree.ofOp hda (eb₁.trans eb₂.symm))

private theorem resolve_pub_frame {before mid : Alloc} {dest : Dest} {r : Resolved} {path : Path}
    {m₁ m₂ : Flat.State 64}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope before st₁ st₂ fst₁ fst₂)
    (hd : DestAgree before dest fst₁ fst₂) (hg : Alloc.Grows before mid)
    (pf₁ : PlaceFound run₁ scope before mid r { fst₁ with cost := fst₁.cost + 1 } m₁ path)
    (pf₂ : PlaceFound run₂ scope before mid r { fst₂ with cost := fst₂.cost + 1 } m₂ path)
    (hmem : ∀ a o, r.loc = .mem a o → m₁.frame.slots a = m₂.frame.slots a) :
    let pub := (SlotSet.ofDest dest).or (.ofLoc r.loc)
    pub.Bounded mid.nextSlot ∧ FrameAgree pub m₁ m₂ := by
  have hd₁ := DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
    (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hd hg pf₁.fresh pf₂.fresh
  have hda := pf₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pf₂.fresh.dataAddr.symm)
  exact ⟨fun k hk => hk.elim (hd₁.bounded k) fun h => by
      cases hloc : r.loc <;> simp [hloc] at h; subst h; exact (pf₁.below _ (by simp [hloc, locSlots])).1,
    (hd₁.frameAgree hda).or ⟨hda, fun _ hk => by
      cases hloc : r.loc <;> simp [hloc] at hk; subst hk; exact hmem _ _ hloc⟩⟩

private theorem seq_stop_sameLeak {a : Alloc} {ty : Option Ty} {dest : Dest} {c₁ c₂ : Flat.Stmt}
    {st₁' st₂' : Core.State} {sig₁ sig₂ : Signal} {f₁ f₂ : Nat}
    (ctx₁ : run₁.flat = lctx₁.ctx) (ctx₂ : run₂.flat = lctx₂.ctx)
    (fin₁ : Finish run₁ scope a ty dest fst₁ ⟨sig₁, st₁'⟩ (Flat.exec run₁.flat f₁ c₁ fst₁))
    (fin₂ : Finish run₂ scope a ty dest fst₂ ⟨sig₂, st₂'⟩ (Flat.exec run₂.flat f₂ c₁ fst₂))
    (hnn₁ : ∀ v, sig₁ ≠ .normal v) (hnn₂ : ∀ v, sig₂ ≠ .normal v)
    (sl : SameLeak lctx₁ lctx₂ c₁ fst₁ fst₂) : SameLeak lctx₁ lctx₂ (.seq c₁ c₂) fst₁ fst₂ := by
  have shp : ∀ {run : Run .w64} {fst : Flat.State 64} {sig : Signal} {st' : Core.State}
      {fo : Flat.Outcome 64}, Finish run scope a ty dest fst ⟨sig, st'⟩ fo → (∀ v, sig ≠ .normal v) →
      (∃ d s', fo = .branch d s') ∨ (∃ vs s', fo = .ret vs s') := fun {run _ sig _ fo} fin hnn => by
    cases fo with
    | normal _ => cases sig <;> simp [Finish] at fin; exact absurd rfl (hnn _)
    | branch _ _ => exact .inl ⟨_, _, rfl⟩ | ret _ _ => exact .inr ⟨_, _, rfl⟩
    | _ => simp [Finish] at fin
  exact SameLeak.seq_stop (by rw [← ctx₁]; rfl) (by rw [← ctx₂]; rfl) (shp fin₁ hnn₁) (shp fin₂ hnn₂) sl

private theorem runBranch {oS : LabelCheck.Out} {e sub : Exp} {a₀ a₁ : Alloc} {sc : Flat.Stmt}
    {tyS : Option Ty} {m₁ m₂ : Flat.State 64} {outS₁ outS₂ : Core.Outcome}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e)
    (r₁ : OneRun run₁ low chk e st₁ fst₁ out₁) (r₂ : OneRun run₂ low chk e st₂ fst₂ out₂)
    (hd : DestAgree low.before low.dest fst₁ fst₂) (hnc : DestNotCell run₁ run₂ low.scope low.dest)
    (gA : Alloc.Grows low.before a₀) (gB : Alloc.Grows a₁ low.after)
    (of₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } m₁)
    (of₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } m₂)
    (ih : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ sub)
    (hlowS : lowerExp low.scope sub low.dest a₀ = .ok (sc, a₁))
    (htyS : Check.typeOf chk.ctx sub = .ok tyS) (hsame : ∀ t, tyS = some t → chk.ty = some t)
    (hborS : ∃ x, Borrow.borrowExp chk.ctx chk.loans chk.liveAfter sub = .ok x)
    (swS : SitesWithin sub e)
    (e1 : sub.eval run₁.core st₁.tick = some outS₁) (e2 : sub.eval run₂.core st₂.tick = some outS₂)
    (hv1 : ∀ v ∈ Borrow.NoAlias.visits run₁.core sub st₁.tick, v ∈ Borrow.NoAlias.visits run₁.core e st₁)
    (hv2 : ∀ v ∈ Borrow.NoAlias.visits run₂.core sub st₂.tick, v ∈ Borrow.NoAlias.visits run₂.core e st₂)
    (hoS : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false sub = .ok oS)
    (hlS : ctLowerOk ⟨lctx₁.labels, retTree⟩ cells false sub = true) :
    RefAgree cells outS₁.state outS₂.state ∧ SameLeak lctx₁ lctx₂ sc m₁ m₂ := by
  have ctS := ct.tick.ofFresh gA of₁ of₂
  exact ih (low := ⟨low.scope, low.dest, a₀, a₁, sc⟩) (chk := ⟨chk.ctx, tyS, chk.loans, chk.liveAfter⟩)
    ctS (rctx.sub fun s sg m => swS.1 (s, sg) m)
    (r₁.sub hlowS (Nat.le_trans gB.size r₁.before.fits) (Nat.le_trans gB.work r₁.before.workFits)
      htyS hborS r₁.before.agrees swS ctS.inv₁
      (fun t ht => ((r₁.before.dest t (hsame t ht)).keep (Keeps.tick.then of₁.keeps) gA).1) e1 hv1)
    (r₂.sub hlowS (Nat.le_trans gB.size r₂.before.fits) (Nat.le_trans gB.work r₂.before.workFits)
      htyS hborS r₂.before.agrees swS ctS.inv₂
      (fun t ht => ((r₂.before.dest t (hsame t ht)).keep (Keeps.tick.then of₂.keeps) gA).1) e2 hv2)
    hoS hlS (DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
      (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hd gA of₁ of₂) hnc

private theorem pushVar_oneRun {run : Run .w64} {e body : Exp} {nv : Var} {aBind aBody : Alloc}
    {bodyCode : Flat.Stmt} {tyBody : Option Ty} {binder : Check.Binder} {loans : List Borrow.Loan}
    {st st' : Core.State} {fst fstB : Flat.State 64} {v : Val} {out outBody : Core.Outcome}
    (r : OneRun run low chk e st fst out) (fh : FreshHome run low.before aBind nv)
    (keeps : Keeps run low.scope low.before none .none fst fstB)
    (invPush : Inv run (low.scope.push nv) aBind (st'.push v) fstB)
    (agreesP : Agrees (low.scope.push nv) (chk.ctx.push nv.ty binder))
    (fitsAll : aBody.dataMax ≤ run.dataBytes) (workAll : aBody.work ≤ run.work)
    (bodyOk : lowerExp (low.scope.push nv) body low.dest aBind = .ok (bodyCode, aBody))
    (typedBody : Check.typeOf (chk.ctx.push nv.ty binder) body = .ok tyBody)
    (same : ∀ t, tyBody = some t → chk.ty = some t)
    (borrowBody : ∃ x, Borrow.borrowExp (chk.ctx.push nv.ty binder) loans chk.liveAfter body = .ok x)
    (swBody : SitesWithin body e) (evBody : body.eval run.core (st'.push v) = some outBody)
    (hvB : ∀ x ∈ Borrow.NoAlias.visits run.core body (st'.push v),
      x ∈ Borrow.NoAlias.visits run.core e st) :
    OneRun run ⟨low.scope.push nv, low.dest, aBind, aBody, bodyCode⟩
      ⟨chk.ctx.push nv.ty binder, tyBody, loans, chk.liveAfter⟩ body (st'.push v) fstB outBody :=
  r.sub bodyOk fitsAll workAll typedBody borrowBody agreesP swBody invPush
    (fun t ht => ((((r.before.dest t (same t ht)).keep keeps (Alloc.Grows.refl _)).1.push fh).keep
      ((OnlyFresh.refl _ _).keeps (ty := none)) fh.grows).1) evBody hvB

/-! ## Pure `SafeFlat` leaf cases -/

private theorem safe_atom_code {a : Atom}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk (.atom a) st₁ fst₁ out₁)
    (hd : DestAgree low.before low.dest fst₁ fst₂) :
    SafeFlat (ctPub low.scope low.dest) low.code
      ((ctPub low.scope low.dest).clear (destWrites low.dest)) := by
  rcases low with ⟨scope, dest, before, after, code⟩; dsimp only at ct r₁ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨⟨_, src, _⟩, _, hsrc, _, _, hcp, rfl, rfl⟩ := by
    simpa only [lowerExp_atom, M.bind_ok, M.pure_ok] using r₁.before.lowered
  obtain ⟨hs₁, hsp_b, haddr, hle⟩ := safe_atomSrc_step (ctPub_bounded ct.inv₁.allocated hd) hsrc
  exact (SafeFlatBr.seq .tick (.seq hs₁ (safe_copy hsp_b (fun _ _ hs => by subst hs; simp)
    (fun _ _ hdp => hle _ (by simp [hdp]))
    (fun _ _ g hs hdg => by subst hs; obtain ⟨ha, _⟩ := haddr _ _ rfl; have := hd.2 g hdg; omega)
    (hsw ▸ hcp)))).weaken_post fun k ⟨hk, hne⟩ => ⟨hle k hk, hne⟩

private theorem safeFlat_leaf_sameLeak {e : Exp}
    (hcase : e = .brk ∨ e = .cont ∨ (∃ a, e = .atom a) ∨ (∃ a, e = .ret a) ∨
      (∃ op ty a, e = .un op ty a) ∨ (∃ p, e = .len p)) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e := by
  intro _ _ _ low _ _ _ _ _ _ _ ct _ r₁ r₂ _ _ hd _
  refine ⟨by rcases hcase with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    exact leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩; dsimp only at ct r₁ r₂ hd ⊢
  let pub := ctPub scope dest; have hsw := ct.inv₁.scopeWidth
  have hb : pub.Bounded before.nextSlot := ctPub_bounded ct.inv₁.allocated hd
  have hdest : ∀ b p, dest = .mem b p → pub b := fun _ _ h => by simp [pub, h]
  have hlow := r₁.before.lowered; dsimp only at hlow
  rcases hcase with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨op, ty, a, rfl⟩ | ⟨p, rfl⟩
  · simp only [lowerExp_brk] at hlow; split at hlow; rotate_left; · simp at hlow
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.br (post := pub) fun _ => False.elim))
  · simp only [lowerExp_cont] at hlow; split at hlow; rotate_left; · simp at hlow
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.br (post := pub) fun _ => False.elim))
  · exact sameLeak_of_safeFlat ct r₁ r₂ hd (safe_atom_code ct r₁ hd)
  · obtain ⟨⟨_, src, _⟩, _, hsrc, _, _, hret, rfl, rfl⟩ := by
      simpa only [lowerExp_ret, M.bind_ok, M.pure_ok] using hlow
    obtain ⟨hs₁, hsp_b, _, hle⟩ := safe_atomSrc_step hb hsrc
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq hs₁ (safe_emitReturn (post := pub)
      hsw hsp_b (fun _ hr => hle _ (by simp [pub, hr])) (fun _ _ hs => by subst hs; simp) hret)))
  · have hnw : ∀ s : Scalar, ¬ (scope.width.bytes < s.bytes scope.width) :=
      fun s => by rw [hsw]; cases s <;> decide
    obtain ⟨⟨c, opA⟩, mid, hop, hlow⟩ := by
      simpa only [lowerExp_un, lowerUn, hnw ty, ↓reduceIte, M.bind_ok] using hlow
    simp only [hnw, ↓reduceIte] at hlow
    have hrun : ∀ {outTy : Scalar} {make : Nat → Flat.Stmt}, (∀ t, SafeFlat pub (make t) (pub.set t False)) →
        (do return seqs [.tick 1, c, ← toDest scope.width (.scalar outTy) dest make] : M Flat.Stmt)
          mid = .ok (code, after) → SafeFlat pub code (pub.clear (destWrites dest)) := fun hmake hl => by
      obtain ⟨_, _, htd, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using hl
      exact .seq .tick (.seq (safe_atomOperand hsw hb hop)
        (safe_toDest (SlotSet.bounded_mono hb (grows_atomOperand _ _ _ _ _ hop).slots) hdest hmake (hsw ▸ htd)))
    refine sameLeak_of_safeFlat (post := pub.clear (destWrites dest)) ct r₁ r₂ hd ?_
    have hmov : ∀ t, SafeFlat pub (.mov t opA) (pub.set t False) := fun t =>
      SafeFlatBr.mov.weaken_post fun k hk => by by_cases h : k = t <;> simp [h] at hk ⊢; exact hk
    cases op with
    | not => cases ty <;> exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) hlow
    | toU8W => exact hrun (fun _ => SafeFlatBr.bin_nvl rfl) hlow
    | toU8 | conv _ => exact hrun hmov hlow
    | convW target =>
      exact hrun (fun t => by
        rw [hsw]
        exact (safe_convWNarrow target t opA).weaken_post fun k hk => by
          by_cases h : k = t <;> simp [h] at hk ⊢; exact hk) hlow
    | toU64 | toUsize =>
      cases ty <;>
        (first | exact hrun hmov hlow
               | exact hrun (fun _ => by
                   simp only [hsw, show Width.w64.bits = 64 from rfl, ↓reduceIte]
                   exact SafeFlatBr.bin_nvl rfl) hlow)
  · obtain ⟨⟨_, rloc, rty⟩, _, hres, htail⟩ := by simpa only [lowerExp_len, lowerLen, M.bind_ok] using hlow
    have hg := grows_resolvePlace _ _ _ _ _ hres; dsimp only at htail
    have hcopy : ∀ {src : Src} {a' : Alloc},
        (do return seqs [.tick 1, ← copy scope.width (.scalar .usize) src dest] : M Flat.Stmt)
          a' = .ok (code, after) → before.nextSlot ≤ a'.nextSlot → (∀ a o, src ≠ .mem a o) →
        SafeFlat pub code (pub.clear (destWrites dest)) := fun h hle hnm => by
      obtain ⟨_, _, hcp, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using h
      exact .seq .tick (safe_copy (SlotSet.bounded_mono hb hle) (fun a o hs => absurd hs (hnm a o))
        hdest (fun a o _ hs _ => absurd hs (hnm a o)) (hsw ▸ hcp))
    refine sameLeak_of_safeFlat (post := pub.clear (destWrites dest)) ct r₁ r₂ hd ?_
    cases rty with
    | slice _ _ => cases rloc with
      | pair _ => exact hcopy htail hg.slots (by rintro _ _ ⟨⟩)
      | _ => simp [M.refuse_ok] at htail
    | arr _ n =>
      by_cases hbig : 2 ^ scope.width.bits ≤ n
      · simp [hbig, M.bind_ok, M.refuse_ok] at htail
      · exact hcopy (by simpa only [hbig, ↓reduceIte] using htail) hg.slots (by rintro _ _ ⟨⟩)
    | _ => simp [M.refuse_ok] at htail

private theorem mk_ctor_sameLeak {e : Exp}
    (hcase : (∃ ty args, e = .mk ty args) ∨ (∃ ty tag pay, e = .ctor ty tag pay)) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e := by
  intro _ _ _ low _ _ _ _ _ _ _ ct _ r₁ r₂ _ _ hd _
  refine ⟨by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩; dsimp only at ct r₁ r₂ hd ⊢
  let pub := ctPub scope dest; have hsw := ct.inv₁.scopeWidth
  have hb : pub.Bounded before.nextSlot := ctPub_bounded ct.inv₁.allocated hd
  have hlow := r₁.before.lowered; dsimp only at hlow
  have hfield : ∀ {a_in a_out : Alloc} {pty : Ty} {addr off : Nat} {arg : Atom} {w : Flat.Stmt},
      pub.Bounded a_in.nextSlot → pub addr →
      (do let (c, src, _) ← atomSrc scope arg
          return Flat.Stmt.seq c (← copy scope.width pty src (.mem addr off))) a_in = .ok (w, a_out) →
      SafeFlat pub w pub ∧ a_in.nextSlot ≤ a_out.nextSlot := fun hb_in ha hw => by
    obtain ⟨⟨_, src, _⟩, _, hsrc, _, _, hcp, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using hw
    obtain ⟨hs₁, hsp_b, _, hle⟩ := safe_atomSrc_step hb_in hsrc
    exact ⟨(SafeFlatBr.seq hs₁ (safe_copy hsp_b (fun _ _ hs => by subst hs; simp)
      (fun _ _ hdp => by cases hdp; exact hle _ ha) (by rintro _ _ _ _ ⟨⟩)
      (hsw ▸ hcp))).weaken_post fun k hk => ⟨hle k hk, by simp [destWrites]⟩,
      ((grows_atomSrc _ _ _ _ _ hsrc).trans (grows_copy _ _ _ _ _ _ _ hcp)).slots⟩
  rcases hcase with ⟨ty, args, rfl⟩ | ⟨ty, tag, pay, rfl⟩
  · simp only [lowerExp_mk, lowerMk] at hlow; cases dest with
    | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact sameLeak_of_safeFlat ct r₁ r₂ hd .tick
    | mem a o =>
      have ha_pub : pub a := by simp [pub]
      obtain ⟨_, _, hmd, hrest⟩ := M.bind_ok.1 (by simpa only [memDest] using hlow)
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hmd
      have ⟨parts, hrest⟩ : ∃ parts : List (Ty × Nat), (do
          let zero ← zeroBytes scope.width.bytes (ty.size scope.width) a o
          let writes ← (parts.zip args).mapM fun ((pty, poff), arg) => do
            let (c, src, _) ← atomSrc scope arg
            return Flat.Stmt.seq c (← copy scope.width pty src (.mem a (o + poff)))
          return seqs ([Flat.Stmt.tick 1, zero] ++ writes)) before = .ok (code, after) := by
        cases ty <;> try (simp [M.bind_ok, M.refuse_ok] at hrest; done)
        all_goals
          obtain ⟨_, _, ⟨rfl, rfl⟩, hrest⟩ := by simpa only [M.bind_ok, M.pure_ok] using hrest
          split at hrest; · simp [M.bind_ok, M.refuse_ok] at hrest
          · exact ⟨_, hrest⟩
      obtain ⟨zero, _, hzero, writes, _, hwrites, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using hrest
      exact sameLeak_of_safeFlat ct r₁ r₂ hd (SafeFlatBr.seqs_cons .tick (SafeFlatBr.seqs_cons
        (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero))
        (safe_mapM (fun _ _ _ _ hbi hw => hfield hbi ha_pub hw)
          (SlotSet.bounded_mono hb (grows_zeroBytes _ _ _ _ _ _ _ hzero).slots) hwrites) (fun _ _ h => h)) nofun)
    | _ => simp [memDest, M.bind_ok] at hlow
  · simp only [lowerExp_ctor, lowerCtor] at hlow; cases dest with
    | none => obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; exact sameLeak_of_safeFlat ct r₁ r₂ hd .tick
    | mem a o =>
      have ha_pub : pub a := by simp [pub]
      obtain ⟨_, _, hmd, hrest⟩ := M.bind_ok.1 (by simpa only [memDest] using hlow)
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 hmd
      cases ty with
      | enum payloads _ =>
        obtain ⟨_, _, ⟨rfl, rfl⟩, hrest⟩ := by simpa only [M.bind_ok, M.pure_ok] using hrest
        cases hget : payloads.get? tag with
        | none => simp [hget, M.bind_ok, M.refuse_ok] at hrest
        | some pty =>
          obtain ⟨_, _, ⟨rfl, rfl⟩, hrest⟩ := by simpa only [hget, M.bind_ok, M.pure_ok] using hrest
          split at hrest; · simp [M.bind_ok, M.refuse_ok] at hrest
          obtain ⟨zero, _, hzero, _, _, hacc, ⟨_, src, _⟩, _, hsrc, _, _, hwr, rfl, rfl⟩ := by
            simpa only [M.bind_ok, M.pure_ok] using hrest
          obtain ⟨_, ha₅⟩ := accessOf_ok hacc; rw [ha₅] at hsrc
          obtain ⟨hs₁, hsp_b, _, hle⟩ := safe_atomSrc_step
            (SlotSet.bounded_mono hb (grows_zeroBytes _ _ _ _ _ _ _ hzero).slots) hsrc
          exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq
            (safe_zeroBytes ha_pub (by simpa [hsw, show Width.w64.bytes = 8 by rfl] using hzero))
            (.seq (.store ha_pub) (.seq hs₁ (safe_copy hsp_b (fun _ _ hs => by subst hs; simp)
              (fun _ _ hdp => by cases hdp; exact hle a ha_pub) (by rintro _ _ _ _ ⟨⟩) (hsw ▸ hwr))))))
      | _ => simp [M.bind_ok, M.refuse_ok] at hrest
    | _ => simp [memDest, M.bind_ok] at hlow

/-! ## Binary, checked, read, and `refBound` expressions -/

private theorem bin_sameLeak {op : Core.BinOp} {ty : Scalar} {lhs rhs : Atom} :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.bin op ty lhs rhs) := by
  intro _ cells _ low _ st₁ st₂ _ _ _ _ ct _ r₁ r₂ hchk _ hd _
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩; dsimp only at ct r₁ r₂ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  have hnw : ¬ (scope.width.bytes < ty.bytes scope.width) := by rw [hsw]; cases ty <;> decide
  obtain ⟨⟨c1, a⟩, a₁, h1, ⟨c2, b⟩, a₂, h2, c3, _, h3, rfl, rfl⟩ := by
    simpa only [lowerExp_bin, lowerBin, hnw, ↓reduceIte, M.bind_ok, M.pure_ok] using r₁.before.lowered
  by_cases hvl : LabelCheck.isVarLatencyOp op = true
  · obtain ⟨ll, hll, lr, hlr, hchk⟩ := by simpa only [LabelCheck.ctCheck, except_bind_ok] using hchk
    simp only [hvl, Bool.true_and] at hchk; split at hchk; · simp [LabelCheck.refuse] at hchk
    rename_i hns; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
    have ev₁ := r₁.eval; have ev₂ := r₂.eval
    simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, rfl⟩ := ev₁; obtain ⟨_, _, rfl⟩ := ev₂
    obtain ⟨_, _, _, _, r₁₁, r₂₁, sl₁, r₁₂, r₂₂, sl₂, _, _, hb_pub, hag, ha_r, hb_r⟩ :=
      twoAtom_pub_reaches ct.tick hd h1 h2 hll hlr hns.1 hns.2 ha₁ hb₁
    have hsf := safe_toDest hb_pub (fun _ _ h => by simp [h])
      (fun t => (safe_binCode op ty t a b fun _ => ⟨ha_r, hb_r⟩).weaken_post fun k hk => by
        by_cases h : k = t <;> simp [h] at hk ⊢; exact hk) (hsw ▸ h3)
    exact sameLeak_tick_tail ct r₁ r₂ rfl fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail r₁₁ r₂₁ hr₁ hr₂ sl₁ fun hr₁ hr₂ =>
        SameLeak.seq_tail r₁₂ r₂₂ hr₁ hr₂ sl₂ fun hr₁ hr₂ => (hsf.reaches hag hr₁ hr₂).1
  · have hb := ctPub_bounded ct.inv₁.allocated hd
    have hb₁ := SlotSet.bounded_mono hb (grows_atomOperand _ _ _ _ _ h1).slots
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq (safe_atomOperand hsw hb h1)
      (.seq (safe_atomOperand hsw hb₁ h2)
        (safe_toDest (SlotSet.bounded_mono hb₁ (grows_atomOperand _ _ _ _ _ h2).slots)
          (fun _ _ h => by simp [h]) (fun t => (safe_binCode op ty t a b fun hv => absurd hv hvl).weaken_post
            fun k hk => by by_cases h : k = t <;> simp [h] at hk ⊢; exact hk) (hsw ▸ h3)))))

private theorem checked_sameLeak {op : CheckedOp} {ty : Scalar} {lhs rhs : Atom} :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.checked op ty lhs rhs) := by
  intro _ cells _ low _ st₁ st₂ _ _ _ _ ct _ r₁ r₂ _ hlowOk hd _
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  rcases low with ⟨scope, dest, before, after, code⟩; dsimp only at ct r₁ r₂ hd ⊢
  have hsw := ct.inv₁.scopeWidth
  have hnw : ¬ (scope.width.bytes < ty.bytes scope.width) := by rw [hsw]; cases ty <;> decide
  obtain ⟨ll, hll, lr, hlr, hns⟩ : ∃ ll, atomLabel cells lhs = .ok ll ∧
      ∃ lr, atomLabel cells rhs = .ok lr ∧ ll.isSecret = false ∧ lr.isSecret = false := by
    simp only [ctLowerOk] at hlowOk
    cases h1 : atomLabel cells lhs <;> cases h2 : atomLabel cells rhs <;> simp [h1, h2] at hlowOk
    exact ⟨_, rfl, _, rfl, hlowOk⟩
  obtain ⟨⟨c1, a⟩, a₁, h1, ⟨c2, b⟩, a₂, h2, hlow⟩ := by
    simpa only [lowerExp_checked, lowerChecked, hnw, ↓reduceIte, M.bind_ok] using r₁.before.lowered
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hlow; have hb := ctPub_bounded ct.inv₁.allocated hd
    exact sameLeak_of_safeFlat ct r₁ r₂ hd (.seq .tick (.seq (safe_atomOperand hsw hb h1)
      (safe_atomOperand hsw (SlotSet.bounded_mono hb (grows_atomOperand _ _ _ _ _ h1).slots) h2)))
  | mem addr off =>
    obtain ⟨⟨_, _⟩, _, hmd, hlow⟩ := M.bind_ok.1 (by simpa only [memDest, hsw] using hlow)
    obtain ⟨hp, rfl⟩ := M.pure_ok.1 hmd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hlow⟩ := by simpa only [M.bind_ok, freshSlot_ok] using hlow
    have ev₁ := r₁.eval; have ev₂ := r₂.eval
    simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases ha₁ : lhs.evalScalar .w64 st₁.cells ty <;> simp [ha₁] at ev₁
    cases hb₁ : rhs.evalScalar .w64 st₁.cells ty <;> simp [hb₁] at ev₁
    cases ha₂ : lhs.evalScalar .w64 st₂.cells ty <;> simp [ha₂] at ev₂
    cases hb₂ : rhs.evalScalar .w64 st₂.cells ty <;> simp [hb₂] at ev₂
    obtain ⟨_, _, rfl⟩ := ev₁; obtain ⟨_, _, rfl⟩ := ev₂
    obtain ⟨_, _, _, _, r₁₁, r₂₁, sl₁, r₁₂, r₂₂, sl₂, _, _, hb_pub, hag, ha_r, hb_r⟩ :=
      twoAtom_pub_reaches ct.tick hd h1 h2 hll hlr hns.1 hns.2 ha₁ hb₁
    let pub := ((SlotSet.ofDest (.mem addr off)).or (.ofOp a)).or (.ofOp b)
    let pub' := (pub.add a₂.nextSlot).add (a₂.nextSlot + 1)
    have hcomp : ∃ comp a₆, SafeFlat pub comp pub' ∧ a₂.nextSlot + 2 ≤ a₆.nextSlot ∧
        (do let zero ← zeroBytes Width.w64.bytes ((Ty.result .unit (.scalar ty)).size .w64) addr off
            let tagW ← accessOf Width.w64.bytes
            let cp ← copy .w64 (.scalar ty) (.word (.slot a₂.nextSlot))
              (.mem addr (off + Layout.payloadOffset .w64
                (TyList.shapes .w64 (.cons (.scalar ty) (.cons .unit .nil)))))
            return seqs [.tick 1, c1, c2, comp, zero, .ite (.slot (a₂.nextSlot + 1))
              (.store tagW (.slot addr) off (.imm 1))
              (seqs [.store tagW (.slot addr) off (.imm 0), cp])]) a₆ = .ok (code, after) := by
      have ha1 := Operand.readsIn_add a₂.nextSlot ha_r
      have hb1 := Operand.readsIn_add a₂.nextSlot hb_r
      cases op with
      | add =>
        obtain ⟨comp, a₆, hcomp, hrest⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcomp
        refine ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) ?_, by dsimp only; omega, hrest⟩
        split; · exact SafeFlatBr.bin_pub (by simp) ha1
        · exact SafeFlatBr.bin_pub (by simp) (by simp)
      | sub =>
        obtain ⟨comp, a₆, hcomp, hrest⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcomp
        exact ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) (SafeFlatBr.bin_pub ha1 hb1),
          by dsimp only; omega, hrest⟩
      | mul =>
        dsimp only at hlow; split at hlow
        · obtain ⟨_, _, hq, hlow⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hq
          obtain ⟨_, _, hnz, hlow⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hnz
          obtain ⟨comp, a₆, hcomp, hrest⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcomp
          refine ⟨_, _, (SafeFlatBr.seq (SafeFlatBr.bin_pub ha_r hb_r)
            (.seq (SafeFlatBr.bin_pub (by simp) ha1)
              (.seq (SafeFlatBr.bin_pub (by simp) (Operand.readsIn_add _ hb1))
                (.seq (SafeFlatBr.bin_pub (Operand.readsIn_add _ (Operand.readsIn_add _ ha1)) (by simp))
                  (SafeFlatBr.bin_pub (by simp) (by simp)))))).weaken_post fun k hk =>
                    hk.elim (fun h => .inl h) fun h => h.elim (fun h => .inr (.inr (.inr (.inr (.inl h)))))
                      fun h => .inr (.inr (.inr (.inr (.inr h)))),
            by dsimp only; omega, hrest⟩
        · obtain ⟨comp, a₆, hcomp, hrest⟩ := M.bind_ok.1 hlow; obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hcomp
          exact ⟨_, _, .seq (SafeFlatBr.bin_pub ha_r hb_r) (SafeFlatBr.bin_pub (by simp) (by simp)),
            by dsimp only; omega, hrest⟩
    obtain ⟨comp, a₆, hcomp_sf, ha₆_ge, hrest⟩ := hcomp
    obtain ⟨zero, _, hzero, tw, _, hacc, cp, _, hcp, hcode, rfl⟩ := by
      simpa only [M.bind_ok, M.pure_ok] using hrest
    obtain ⟨_, rfl⟩ := accessOf_ok hacc
    have hb_pub' : pub'.Bounded a₆.nextSlot := SlotSet.bounded_mono
      (SlotSet.bounded_add (SlotSet.bounded_add hb_pub (Nat.le_refl _)) (Nat.le_refl _)) ha₆_ge
    have haddr' : pub' addr := by simp [pub', pub]
    have hrest_sf : SafeFlat pub (seqs [comp, zero, .ite (.slot (a₂.nextSlot + 1))
        (.store tw (.slot addr) off (.imm 1)) (seqs [.store tw (.slot addr) off (.imm 0), cp])]) _ :=
      .seq hcomp_sf (.seq (safe_zeroBytes haddr' (by simpa [show Width.w64.bytes = 8 by rfl] using hzero))
        (.ite (by simp [pub']) ((SafeFlatBr.store (by simpa using haddr')).weaken_post fun _ h => h.1)
          (.seq (.store (by simpa using haddr'))
            (safe_copy (SlotSet.bounded_mono hb_pub' (grows_zeroBytes _ _ _ _ _ _ _ hzero).slots)
              (by rintro _ _ ⟨⟩) (fun _ _ h => by cases h; exact haddr') (by rintro _ _ _ ⟨⟩ _) hcp))))
    exact sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail r₁₁ r₂₁ hr₁ hr₂ sl₁ fun hr₁ hr₂ =>
        SameLeak.seq_tail r₁₂ r₂₂ hr₁ hr₂ sl₂ fun hr₁ hr₂ => (hrest_sf.reaches hag hr₁ hr₂).1
  | _ => simp [memDest, M.bind_ok] at hlow

private theorem read_core_sameLeak {p : Core.Place} {pl : PlaceLabel} {path : Path} {v₁ v₂ : Val}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk (.read p) st₁ fst₁ ⟨.normal v₁, st₁.tick⟩)
    (r₂ : OneRun run₂ low chk (.read p) st₂ fst₂ ⟨.normal v₂, st₂.tick⟩)
    (hvp : viewPlace cells p = .ok pl) (hidx : pl.index = false)
    (hp₁ : p.resolve .w64 st₁ = some path) (hd : DestAgree low.before low.dest fst₁ fst₂)
    (hpair : ∀ {r mid a o g fst₁'}, resolvePlace low.scope p low.before = .ok (r, mid) →
      PlaceFound run₁ low.scope low.before mid r { fst₁ with cost := fst₁.cost + 1 } fst₁' path →
      r.loc = .mem a o → low.dest = .pair g → a ≠ g) :
    SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ := by
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨r, mid, hres, cp, _, hcp, hcode, _⟩ := by
    simpa only [lowerExp_read, M.bind_ok, M.pure_ok] using r₁.before.lowered
  obtain ⟨pty, hpty, _⟩ := by
    have ht := r₁.before.typed; simp only [Check.typeOf] at ht; exact except_bind_ok.1 ht
  obtain ⟨_, _, _, pf₁, pf₂, sl_r, hmem_r⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres hpty
    hvp hidx ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
  obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hd (grows_resolvePlace _ _ _ _ _ hres) pf₁ pf₂ hmem_r
  have hsf := safe_copy hb_pub
    (fun a o hs => by cases hloc : r.loc <;> simp [hloc, Loc.src, not_isWide_w64] at hs; simp [hs.1])
    (fun _ _ h => by simp [h])
    (fun a o g hs hdg => by
      cases hloc : r.loc <;> simp [hloc, Loc.src, not_isWide_w64] at hs
      exact hpair hres pf₁ (hs.1 ▸ hloc) hdg)
    (hsw ▸ hcp)
  exact sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
    SameLeak.seq_tail (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach) hr₁ hr₂ sl_r
      fun hr₁ hr₂ => (hsf.reaches hag hr₁ hr₂).1

private theorem read_sameLeak {p : Core.Place} :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.read p) := by
  intro _ cells _ low chk st₁ st₂ _ _ _ _ ct _ r₁ r₂ hchk _ hd _
  refine ⟨leaf_refAgree ct (Exp.eval_leaf trivial r₁.eval).1 (Exp.eval_leaf trivial r₂.eval).1, ?_⟩
  obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  split at hchk; · simp [LabelCheck.refuse] at hchk
  rename_i hpl_idx; have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁; rename_i path₁
  cases hg₁ : st₁.get path₁ <;> simp [hg₁] at ev₁
  cases hp₂ : p.resolve .w64 st₂ <;> simp [hp₂] at ev₂; rename_i path₂
  cases hg₂ : st₂.get path₂ <;> simp [hg₂] at ev₂; subst ev₁ ev₂
  exact read_core_sameLeak ct r₁ r₂ (viewPlace_of_placeLabel' hpl) (by simpa using hpl_idx) hp₁ hd
    fun {r _ _ _ g _} hres pf₁ hloc hdg => by
      obtain ⟨pty, hpty, _⟩ := by
        have ht := r₁.before.typed; simp only [Check.typeOf] at ht; exact except_bind_ok.1 ht
      have hty_eq := resolvePlace_ty r₁.before.agrees p hres hpty
      have hfits := (r₁.before.dest pty (by
        have ht := r₁.before.typed
        simp only [Check.typeOf, hpty, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at ht
        exact ht.symm)).fits
      rw [hdg] at hfits
      have ⟨_, _, hsp⟩ : ∃ ex el, pty = .slice ex el := by
        cases pty <;> first | exact ⟨_, _, rfl⟩ | simp [destFits, not_isWide_w64] at hfits
      subst hsp; obtain ⟨_, hh, hty_h, _⟩ := hloc ▸ pf₁.at_
      obtain ⟨_, _, _, _, enc, _⟩ := ct.inv₁.pathValue hh; rw [hty_h, hty_eq] at enc; simp [Ty.encodeIn] at enc

private theorem refBound_slice_sameLeak {cell : LabelCheck.Cell} {direct : Option (Nat × List Nat)}
    {ex : Bool} {p : Core.Place} {lo hi : Atom} {pl : PlaceLabel}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk (.slice ex p lo hi) st₁ fst₁ out₁)
    (r₂ : OneRun run₂ low chk (.slice ex p lo hi) st₂ fst₂ out₂)
    (hrb : refBound cells (.slice ex p lo hi) = some (.ok (cell, direct)))
    (hpl : placeLabel cells p = .ok pl) (hpi : pl.index = false)
    (hd : DestAgree low.before low.dest fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ ∧ ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨_, _, llo, hllo, lhi, hlhi, hrb⟩ := by
    simpa only [refBound, Option.some.injEq, except_bind_ok] using hrb
  split at hrb; · simp [LabelCheck.refuse] at hrb
  rename_i hnb; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnb
  obtain ⟨⟨rc, rloc, rty⟩, a₁, hres, ⟨c1, l⟩, a₂, hl_ok, ⟨c2, h⟩, a₃, hh_ok, htail⟩ := by
    simpa only [lowerExp_slice, lowerSlice, M.bind_ok] using r₁.before.lowered
  obtain ⟨_, _, _, _, pty, hpty, _⟩ := by
    have ht := r₁.before.typed; simp only [Check.typeOf, except_bind_ok] at ht; exact ht
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁; rename_i path
  cases hlo₁ : lo.evalScalar .w64 st₁.cells .usize <;> simp [hlo₁] at ev₁; rename_i lv
  cases hhi₁ : hi.evalScalar .w64 st₁.cells .usize <;> simp [hhi₁] at ev₁; rename_i hv
  obtain ⟨hp₂, _, _, pf₁, pf₂, sl_r, hmem_r⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres hpty
    (viewPlace_of_placeLabel' hpl) hpi ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
  have hp₂' : p.resolve .w64 st₂ = some path := (Core.Place.resolve_addSteps _ st₂ 1 p).symm.trans hp₂
  have hlo₂ : lo.evalScalar .w64 st₂.cells .usize = some lv := by rw [← Rel.atom_scalar ct.rel hllo hnb.1, hlo₁]
  have hhi₂ : hi.evalScalar .w64 st₂.cells .usize = some hv := by rw [← Rel.atom_scalar ct.rel hlhi hnb.2, hhi₁]
  have hg_r := grows_resolvePlace _ _ _ _ _ hres; have hg_1 := grows_atomOperand _ _ _ _ _ hl_ok
  have hg_2 := grows_atomOperand _ _ _ _ _ hh_ok
  obtain ⟨_, _, m₁_2, m₂_2, r₁_1, r₂_1, sl_1, r₁_2, r₂_2, sl_2, of₁_12, of₂_12, hb_lh, hag_lh, _, _⟩ :=
    twoAtom_pub_reaches (ct.tick.ofFresh hg_r pf₁.fresh pf₂.fresh)
      (DestAgree.of_onlyFresh (fst₁ := { fst₁ with cost := fst₁.cost + 1 })
        (fst₂ := { fst₂ with cost := fst₂.cost + 1 }) hd hg_r pf₁.fresh pf₂.fresh)
      hl_ok hh_ok hllo hlhi hnb.1 hnb.2 hlo₁ hhi₁
  have finishSlice : ∀ {bc ac c3 : Flat.Stmt} {bSlot bs ptr : Nat} {el : Ty} {a₄ a₅ a₉ : Alloc} {v : Val},
      bSlot < a₃.nextSlot → m₁_2.frame.slots bSlot = m₂_2.frame.slots bSlot →
      indexAddr (.slot bs) l (el.size low.scope.width) a₄ = .ok ((ac, ptr), a₅) →
      copy low.scope.width (.slice false el) (.pair (a₅.nextSlot + 1)) low.dest
        { a₅ with nextSlot := a₅.nextSlot + 3 } = .ok (c3, a₉) →
      seqs [.tick 1, rc, c1, c2, bc, ac, .bin a₅.nextSlot .sub h l,
        .mov (a₅.nextSlot + 1) (.slot ptr), .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3] = low.code →
      (let pub₃ := (((SlotSet.ofDest low.dest).or (.ofOp l)).or (.ofOp h)).or (.ofSlot bSlot)
       ∃ pub₄, SafeFlat pub₃ bc pub₄ ∧ pub₄.Le pub₃ ∧ pub₄ bs) →
      a₃.nextSlot ≤ a₄.nextSlot → out₁ = .value v st₁.tick → out₂ = .value v st₂.tick →
      SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ ∧ ∃ v', out₁ = .value v' st₁.tick ∧ out₂ = .value v' st₂.tick := by
    intro bc ac c3 bSlot bs ptr el a₄ a₅ _ v hb_lt hb_eq hac hc3 hcode ⟨pub₄, hbc, hle_p34, hbs_p⟩ hle₃₄ hv₁ hv₂
    let pub₃ := (((SlotSet.ofDest low.dest).or (.ofOp l)).or (.ofOp h)).or (.ofSlot bSlot)
    have hb₃ : pub₃.Bounded a₃.nextSlot := fun k hk => hk.elim (hb_lh k) (· ▸ hb_lt)
    have hag₃ : FrameAgree pub₃ m₁_2 m₂_2 := hag_lh.or (FrameAgree.ofSlot hag_lh.1 hb_eq)
    obtain ⟨hac_sf, _⟩ := safe_indexAddr (by simpa using hbs_p)
      (by cases l with | imm _ => trivial | slot s => exact hle_p34 s (by simp)) hac
    have hg_ac := grows_indexAddr (.slot bs) l (el.size low.scope.width) a₄ _ _ hac
    have hsf : SafeFlat pub₃ (seqs [bc, ac, .bin a₅.nextSlot .sub h l,
        .mov (a₅.nextSlot + 1) (.slot ptr), .mov (a₅.nextSlot + 1 + 1) (.slot a₅.nextSlot), c3])
        (pub₃.clear (destWrites low.dest)) :=
      .seq hbc (.seq (hac_sf.drop_add.weaken_post hle_p34)
        (.seq ((SafeFlatBr.bin_nvl rfl).drop hb₃ (by have := hg_ac.slots; omega))
          (.seq (SafeFlatBr.mov.drop hb₃ (by have := hg_ac.slots; omega))
            (.seq (SafeFlatBr.mov.drop hb₃ (by have := hg_ac.slots; omega))
              (safe_copy (SlotSet.bounded_mono hb₃
                  (show a₃.nextSlot ≤ a₅.nextSlot + 3 by have := hg_ac.slots; omega))
                (by rintro _ _ ⟨⟩) (fun _ _ h' => by simp [h']) (by rintro _ _ _ ⟨⟩ _) (hsw ▸ hc3))))))
    exact ⟨sameLeak_tick_tail ct (hv₁ ▸ r₁) (hv₂ ▸ r₂) hcode.symm fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach) hr₁ hr₂ sl_r fun hr₁ hr₂ =>
        SameLeak.seq_tail r₁_1 r₂_1 hr₁ hr₂ sl_1 fun hr₁ hr₂ =>
          SameLeak.seq_tail r₁_2 r₂_2 hr₁ hr₂ sl_2 fun hr₁ hr₂ => (hsf.reaches hag₃ hr₁ hr₂).1, v, hv₁, hv₂⟩
  simp only [hp₂', hlo₂, hhi₂] at ev₂
  cases rty with
  | arr elem n => cases rloc with
    | mem a o =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨_, _, _⟩, _, h1', ⟨_, _⟩, _, hac, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
        _, _, ⟨rfl, rfl⟩, _, _, hc3, hcode, _⟩ := by simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using htail
      obtain ⟨h2', rfl⟩ := h1'; obtain ⟨rfl, h3'⟩ := Prod.mk.inj h2'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3'
      obtain ⟨_, hh₁, hty₁, _⟩ := pf₁.at_; obtain ⟨_, hh₂, hty₂, _⟩ := pf₂.at_
      obtain ⟨_, gv₁, hl₁⟩ := arr_len_eq ct.inv₁ hh₁ hty₁; obtain ⟨_, gv₂, hl₂⟩ := arr_len_eq ct.inv₂ hh₂ hty₂
      simp only [gv₁, hl₁] at ev₁; simp only [gv₂, hl₂] at ev₂
      split at ev₁; rotate_left; · simp at ev₁
      rename_i hcond; simp only [Option.some.injEq] at ev₁
      simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
      have ha_lt : a < a₁.nextSlot := (pf₁.below a (by simp [locSlots])).1
      refine finishSlice (bSlot := a) (Nat.lt_of_lt_of_le ha_lt (hg_1.trans hg_2).slots)
        (by rw [of₁_12.slots _ ha_lt, of₂_12.slots _ ha_lt]; exact hmem_r _ o rfl)
        hac (by simpa [Nat.add_assoc] using hc3) hcode
        ⟨_, SafeFlatBr.bin_pub (by simp) (by simp), SlotSet.le_add _, by simp⟩ (Nat.le_succ _) ev₁.symm ev₂.symm
    | _ => simp [M.bind_ok, M.refuse_ok] at htail
  | slice _ elem => cases rloc with
    | pair f =>
      obtain ⟨⟨_, _, _⟩, _, h1', ⟨_, _⟩, _, hac, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩,
        _, _, ⟨rfl, rfl⟩, _, _, hc3, hcode, _⟩ := by simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using htail
      obtain ⟨h2', rfl⟩ := h1'; obtain ⟨rfl, h3'⟩ := Prod.mk.inj h2'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3'
      obtain ⟨hsel, c, hc₁, cplace, cty⟩ := pf₁.at_; simp only [cellPlaceOf, Option.some.injEq] at cplace
      cases hg₁' : st₁.get path with | none => simp [hg₁'] at ev₁ | some v₁ =>
      obtain ⟨_, _, _, rfl, hg₂', hsf_eq⟩ := slice_place_holds ct hsel hc₁ cplace.symm cty hg₁'
      simp only [hg₁'] at ev₁; simp only [hg₂'] at ev₂
      split at ev₁; rotate_left; · simp at ev₁
      rename_i hcond; simp only [Option.some.injEq] at ev₁
      simp only [hcond, true_and, ↓reduceIte, Option.some.injEq] at ev₂
      have hf_lt : f < low.before.nextSlot := (ct.inv₁.allocated.slots f (List.mem_flatMap.2
        ⟨c, List.mem_of_getElem? (cellAt_index hc₁).2, by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
      refine finishSlice (bSlot := f) (Nat.lt_of_lt_of_le hf_lt (hg_r.trans (hg_1.trans hg_2)).slots)
        (by rw [of₁_12.slots _ (Nat.lt_of_lt_of_le hf_lt hg_r.slots),
          of₂_12.slots _ (Nat.lt_of_lt_of_le hf_lt hg_r.slots),
          pf₁.fresh.slots _ hf_lt, pf₂.fresh.slots _ hf_lt]; exact hsf_eq)
        hac (by simpa [Nat.add_assoc] using hc3) hcode ⟨_, .skip, fun _ h => h, by simp⟩
        (Nat.le_refl _) ev₁.symm ev₂.symm
    | _ => simp [M.bind_ok, M.refuse_ok] at htail
  | _ => cases rloc <;> simp [M.bind_ok, M.refuse_ok] at htail

private theorem refBound_sameLeak {cell : LabelCheck.Cell} {direct : Option (Nat × List Nat)}
    {bound : Exp} (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk bound st₁ fst₁ out₁) (r₂ : OneRun run₂ low chk bound st₂ fst₂ out₂)
    (hrb : refBound cells bound = some (.ok (cell, direct)))
    (hidx_ok : ∀ p, (bound = .borrow false p ∨ bound = .borrow true p ∨
        ∃ ex lo hi, bound = .slice ex p lo hi) → ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false)
    (hd : DestAgree low.before low.dest fst₁ fst₂) :
    SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ ∧ ∃ v, out₁ = .value v st₁.tick ∧ out₂ = .value v st₂.tick := by
  have hsw := ct.inv₁.scopeWidth; have ev₁ := r₁.eval; have ev₂ := r₂.eval
  cases bound with
  | atom a => cases a with | unit | lit _ _ => simp [refBound] at hrb | var idx =>
    simp only [refBound] at hrb; cases hc : cells[idx]? with | none => simp [hc] at hrb | some c =>
    simp only [hc] at hrb; split at hrb <;> simp at hrb; rename_i href
    simp only [Exp.eval, Atom.eval, ct.refAgree idx c hc href] at ev₁ ev₂
    cases hv : st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂; subst ev₁ ev₂
    exact ⟨sameLeak_of_safeFlat ct r₁ r₂ hd (safe_atom_code ct r₁ hd), _, rfl, rfl⟩
  | read p => cases p with | field _ _ | index _ _ | deref _ => simp [refBound] at hrb | var idx =>
    simp only [refBound] at hrb; cases hc : cells[idx]? with | none => simp [hc] at hrb | some c =>
    simp only [hc] at hrb; split at hrb <;> simp at hrb; rename_i href
    have hlt := (List.getElem?_eq_some_iff.1 hc).1
    have hlt₁ : idx < st₁.cells.length := ct.rel.holds₁.length ▸ hlt
    have hlt₂ : idx < st₂.cells.length := ct.rel.holds₂.length ▸ hlt
    simp only [Exp.eval, Core.Place.resolve, hlt₁, hlt₂, ↓reduceIte, get_var hlt₁, get_var hlt₂,
      ct.refAgree idx c hc href] at ev₁ ev₂
    cases hv : st₂.cells[idx]? <;> simp [hv] at ev₁ ev₂; subst ev₁ ev₂
    refine ⟨read_core_sameLeak ct r₁ r₂ (pl := ⟨c.label, false, some (idx, [])⟩)
      (by simp [viewPlace, viewLabel, hc]) rfl (path := ⟨st₁.cells.length - 1 - idx, []⟩)
      (by simp [Core.Place.resolve, hlt₁]) hd fun {r _ a _ g _} hres _ hloc hdg => ?_, _, rfl, rfl⟩
    have := hd.2 g hdg; simp only [resolvePlace] at hres
    cases hv' : low.scope.vars[idx]? <;> simp [hv'] at hres; rename_i v; cases hh : v.home with
    | none => simp [hh, M.pure_ok] at hres; obtain ⟨rfl, _⟩ := hres; simp at hloc
    | slot _ =>
      rw [hh, hsw] at hres; simp only [not_isWide_w64, Bool.false_eq_true, ↓reduceIte] at hres
      cases hvt : v.ty <;> (simp only [hvt, M.pure_ok] at hres; obtain ⟨rfl, _⟩ := hres; simp at hloc)
    | frame _ =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := by
        simpa only [hh, Functor.map, Functor.mapConst, StateT.map, M.bind_ok, freshSlot_ok, M.pure_ok] using hres
      simp at hloc; omega
  | borrow ex p =>
    obtain ⟨pl, hpl, hpi⟩ := hidx_ok p (by cases ex <;> simp)
    obtain ⟨r, mid, hres, htail⟩ := by simpa only [lowerExp_borrow, lowerBorrow, M.bind_ok] using r₁.before.lowered
    cases hloc : r.loc <;> try (simp [hloc] at htail; done)
    rename_i a o; obtain ⟨c, _, htd, hcode, _⟩ := by simpa only [hloc, M.bind_ok, M.pure_ok] using htail
    obtain ⟨pty, hpty, _⟩ := by
      have ht := r₁.before.typed; simp only [Check.typeOf] at ht; exact except_bind_ok.1 ht
    simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
    cases hp₁ : p.resolve .w64 st₁ <;> simp [hp₁] at ev₁; rename_i path; subst ev₁
    obtain ⟨hp₂, _, _, pf₁, pf₂, sl_r, hmem_r⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees p hres hpty
      (viewPlace_of_placeLabel' hpl) hpi ((Core.Place.resolve_addSteps _ st₁ 1 p).trans hp₁)
    simp only [(Core.Place.resolve_addSteps _ st₂ 1 p).symm.trans hp₂, Option.map_some, Option.some.injEq] at ev₂
    subst ev₂
    obtain ⟨hb_pub, hag⟩ := resolve_pub_frame ct hd (grows_resolvePlace _ _ _ _ _ hres) pf₁ pf₂ hmem_r
    have hsf := safe_toDest hb_pub (fun _ _ h => by simp [h]) (fun _ => SafeFlatBr.bin_nvl rfl) (hsw ▸ htd)
    exact ⟨sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
      SameLeak.seq_tail (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach) hr₁ hr₂ sl_r
        fun hr₁ hr₂ => (hsf.reaches hag hr₁ hr₂).1, _, rfl, rfl⟩
  | slice ex p lo hi =>
    obtain ⟨pl, hpl, hpi⟩ := hidx_ok p (.inr (.inr ⟨ex, lo, hi, rfl⟩))
    exact refBound_slice_sameLeak ct r₁ r₂ hrb hpl hpi hd
  | _ => simp [refBound] at hrb

/-! ## Structured control flow: `seq`, `ite`, `assign`, `letIn` -/

private structure HomePrep (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (scope : Lower.Scope) (a₀ a₁ : Alloc) (nv : Var) (hc : Flat.Stmt) (hd : Dest)
    (fst₁ fst₂ fstH₁ fstH₂ : Flat.State 64) : Prop where
  r₁ : Reaches lctx₁.ctx hc fst₁ fstH₁
  r₂ : Reaches lctx₂.ctx hc fst₂ fstH₂
  sl : SameLeak lctx₁ lctx₂ hc fst₁ fst₂
  of₁ : OnlyFresh a₀ fst₁ fstH₁
  of₂ : OnlyFresh a₀ fst₂ fstH₂
  lh₁ : LetHome run₁ scope a₀ a₁ nv hd fstH₁
  lh₂ : LetHome run₂ scope a₀ a₁ nv hd fstH₂
  hdA : DestAgree a₁ hd fstH₁ fstH₂
  hnc : DestNotCell run₁ run₂ scope hd

private theorem homeShape_sameLeak {a₀ a₁ : Alloc} {nv : Var} {hc : Flat.Stmt} {hd : Dest}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (shape : HomeShape scope.width nv.ty a₀ nv.home hc hd a₁)
    (fits₁ : a₁.dataMax ≤ run₁.dataBytes) (fits₂ : a₁.dataMax ≤ run₂.dataBytes) :
    ∃ fstH₁ fstH₂, HomePrep run₁ run₂ lctx₁ lctx₂ scope a₀ a₁ nv hc hd fst₁ fst₂ fstH₁ fstH₂ := by
  obtain ⟨fstH₁, r₁, of₁, lh₁⟩ := letHome ct.inv₁ shape fits₁
  obtain ⟨fstH₂, r₂, of₂, lh₂⟩ := letHome ct.inv₂ shape fits₂
  have hnc : DestNotCell run₁ run₂ scope hd := fun a o heq =>
    ⟨lh₁.dest.fresh.1 a (by simp [heq, destSlots]), lh₂.dest.fresh.1 a (by simp [heq, destSlots])⟩
  have r₁' : Reaches lctx₁.ctx hc fst₁ fstH₁ := ct.ctx₁ ▸ r₁
  have r₂' : Reaches lctx₂.ctx hc fst₂ fstH₂ := ct.ctx₂ ▸ r₂
  rcases nv with ⟨_, _, _⟩; dsimp only at shape lh₁ lh₂
  cases shape with
  | none _ | slot _ _ =>
    exact ⟨fstH₁, fstH₂, r₁', r₂', (SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .skip
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂').1, of₁, of₂, lh₁, lh₂,
      DestAgree.nonMem (by simp) (by simp), hnc⟩
  | wide hwide => exfalso; rw [ct.inv₁.scopeWidth] at hwide; exact absurd hwide (by simp [not_isWide_w64])
  | pair _ _ _ =>
    exact ⟨fstH₁, fstH₂, r₁', r₂', (SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .skip
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂').1,
      of₁, of₂, lh₁, lh₂, ⟨by rintro _ _ ⟨⟩, fun g hg => by cases hg; dsimp only; omega⟩, hnc⟩
  | frame _ a _ _ _ =>
    have ⟨sl, hag⟩ := SafeFlatBr.reaches (pub := fun _ => False) (brs := noBr) .frameAddr
      ⟨ct.dataAddrEq, fun _ => False.elim⟩ r₁' r₂'
    exact ⟨fstH₁, fstH₂, r₁', r₂', sl, of₁, of₂, lh₁, lh₂,
      ⟨fun _ _ heq => by cases heq; exact ⟨hag.2 a.nextSlot (by simp), by dsimp only; omega⟩, by rintro _ ⟨⟩⟩, hnc⟩

private theorem seq_sameLeak {e₁ e₂ : Exp}
    (ih₁ : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₁)
    (ih₂ : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e₂) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.seq e₁ e₂) := by
  intro retTree cells _ low chk st₁ st₂ _ _ _ _ ct rctx r₁ r₂ hchk hlowOk hd hnc
  obtain ⟨c₁, m₁, h1, c₂, _, h2, hcode, rfl⟩ := by
    simpa only [lowerExp_seq, M.bind_ok, M.pure_ok] using r₁.before.lowered
  have g₁ := lowerExp_grows _ _ _ _ _ _ h1; have g₂ := lowerExp_grows _ _ _ _ _ _ h2
  obtain ⟨ty₁, typed₁, hseq_ty⟩ := except_bind_ok.1 (by simpa only [Check.typeOf] using r₁.before.typed)
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨_, borrow₁, borrow₂⟩ := except_bind_ok.1 (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨o₁', ho₁, hrest⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  simp only [CtSound.ctCheck_exit_false _ _ _ _ ho₁, Bool.or_false] at hrest
  obtain ⟨o₂', ho₂, _⟩ := bind_eq_ok hrest; simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := r₁.eval; have ev₂ := r₂.eval; simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : e₁.eval run₁.core st₁.tick with | none => simp [hev₁] at ev₁ | some out₁' =>
  cases hev₂ : e₁.eval run₂.core st₂.tick with | none => simp [hev₂] at ev₂ | some out₂' =>
  have sw₁ : SitesWithin e₁ (.seq e₁ e₂) :=
    ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m], fun _ m => by simp [syscallSites, m]⟩
  have hv₁ : ∀ {run : Run .w64} {st : Core.State} v, v ∈ Borrow.NoAlias.visits run.core e₁ st.tick →
      v ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st := fun _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mv)
  let low₁ : Lowered := ⟨low.scope, .none, low.before, m₁, c₁⟩
  let chk₁ : Checked := ⟨chk.ctx, ty₁, chk.loans, chk.liveAfter ++ Borrow.usedLevels chk.ctx e₂⟩
  have r1₁ := r₁.sub (low' := low₁) (chk' := chk₁) h1 (Nat.le_trans g₂.size r₁.before.fits)
    (Nat.le_trans g₂.work r₁.before.workFits) typed₁ ⟨_, borrow₁⟩ r₁.before.agrees sw₁ r₁.before.inv.tick
    (fun _ _ => destOk_none) hev₁ hv₁
  have r1₂ := r₂.sub (low' := low₁) (chk' := chk₁) h1 (Nat.le_trans g₂.size r₂.before.fits)
    (Nat.le_trans g₂.work r₂.before.workFits) typed₁ ⟨_, borrow₁⟩ r₂.before.agrees sw₁ r₂.before.inv.tick
    (fun _ _ => destOk_none) hev₂ hv₁
  obtain ⟨href₁, sl₁⟩ := ih₁ (low := low₁) (chk := chk₁) ct.tick (rctx.sub fun s sg m => sw₁.1 (s, sg) m)
    r1₁ r1₂ ho₁ hlowOk.1 (DestAgree.nonMem (by simp) (by simp)) (by rintro _ _ h; cases h)
  obtain ⟨f₁, fin₁⟩ := r1₁.finish; obtain ⟨f₂, fin₂⟩ := r1₂.finish
  have hlk := rctx.lock ho₁ ct.rel.tick r1₁.typed r1₂.typed (fun s sg m => sw₁.1 (s, sg) m) hev₁ hev₂
  have hag := hlk.agree (CtSound.ctCheck_exit_false _ _ _ _ ho₁)
  rcases out₁' with ⟨sig₁, st₁'⟩; rcases out₂' with ⟨sig₂, st₂'⟩
  cases sig₁ with
  | normal _ => cases sig₂ with
    | normal _ =>
      simp only [hev₁, hev₂] at ev₁ ev₂
      obtain ⟨_, hfe₁, k₁, inv₁', _⟩ := finish_normal_inv fin₁
      obtain ⟨_, hfe₂, k₂, inv₂', _⟩ := finish_normal_inv fin₂
      have hty₂ : Check.typeOf chk.ctx e₂ = .ok chk.ty := by
        obtain ⟨t₁, ht₁, _⟩ := (hfe₁ ▸ fin₁).2.1
        dsimp only [chk₁] at ht₁; rw [ht₁] at hseq_ty; dsimp only at hseq_ty
        split at hseq_ty; · simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hseq_ty
        exact hseq_ty
      have sw₂ : SitesWithin e₂ (.seq e₁ e₂) :=
        ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
          fun _ m => by simp [syscallSites, m]⟩
      have hv₂ : ∀ {run : Run .w64} {st st' : Core.State} {v : Val},
          e₁.eval run.core st.tick = some ⟨.normal v, st'⟩ →
          ∀ x ∈ Borrow.NoAlias.visits run.core e₂ st', x ∈ Borrow.NoAlias.visits run.core (.seq e₁ e₂) st :=
        fun he _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))
      have ct₂ := ct.update (inv₁'.realloc (ct.inv₁.allocated.grow g₁))
        (inv₂'.realloc (ct.inv₂.allocated.grow g₁)) hlk.rel href₁
      obtain ⟨href₂, sl₂⟩ := ih₂ (low := ⟨low.scope, low.dest, m₁, low.after, c₂⟩) ct₂
        (rctx.sub fun s sg m => sw₂.1 (s, sg) m)
        (r₁.sub h2 r₁.before.fits r₁.before.workFits hty₂ ⟨_, borrow₂⟩ r₁.before.agrees sw₂ ct₂.inv₁
          (fun t ht => ((r₁.before.dest t ht).keep (Keeps.tick.then k₁.weaken) g₁).1) ev₁ (hv₂ hev₁))
        (r₂.sub h2 r₂.before.fits r₂.before.workFits hty₂ ⟨_, borrow₂⟩ r₂.before.agrees sw₂ ct₂.inv₂
          (fun t ht => ((r₂.before.dest t ht).keep (Keeps.tick.then k₂.weaken) g₁).1) ev₂ (hv₂ hev₂))
        ho₂ hlowOk.2 (destAgree_of_keeps hd hnc g₁ (Keeps.tick.then k₁.weaken) (Keeps.tick.then k₂.weaken)
          (by simp [destWrites])) hnc
      exact ⟨href₂, by
        rw [← hcode]
        exact SameLeak.tick_seq (SameLeak.seq_normal ⟨f₁, ct.ctx₁ ▸ hfe₁⟩ ⟨f₂, ct.ctx₂ ▸ hfe₂⟩ sl₁ sl₂)⟩
    | _ => simp [LabelSound.Agree] at hag
  | brk | cont | ret _ =>
    simp only [hev₁, hev₂, Option.some.injEq] at ev₁ ev₂
    cases sig₂ <;> try (simp [LabelSound.Agree] at hag; done)
    all_goals
      simp only [Option.some.injEq] at ev₂; subst ev₁ ev₂
      exact ⟨href₁, by rw [← hcode]
                       exact SameLeak.tick_seq (seq_stop_sameLeak ct.ctx₁ ct.ctx₂ fin₁ fin₂
                         (by intro _; simp) (by intro _; simp) sl₁)⟩

private theorem ite_sameLeak {cond : Atom} {tExp eExp : Exp}
    (ihT : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ tExp)
    (ihE : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ eExp) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.ite cond tExp eExp) := by
  intro retTree cells _ low chk st₁ st₂ _ _ out₁ out₂ ct rctx r₁ r₂ hchk hlowOk hd hnc
  obtain ⟨⟨_, op⟩, m₁, hC, tc, m₂, hT, ec, _, hE, hcode, rfl⟩ := by
    simpa only [lowerExp_ite, M.bind_ok, M.pure_ok] using r₁.before.lowered
  have gC := grows_atomOperand _ _ _ _ _ hC
  have gT := lowerExp_grows _ _ _ _ _ _ hT; have gE := lowerExp_grows _ _ _ _ _ _ hE
  obtain ⟨_, _, _, typedT, _, typedE, joined⟩ := by
    have ht := r₁.before.typed; simp only [Check.typeOf, except_bind_ok] at ht; exact ht
  have both := join_some joined
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨_, _, _, bT, _, bE, _⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using hb
  obtain ⟨lc, hlc, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  split at hchk; · simp [LabelCheck.refuse] at hchk
  rename_i hns; obtain ⟨_, hoT, _, hoE, _⟩ := by simpa only [except_bind_ok] using hchk
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hc₁ : cond.evalScalar .w64 st₁.cells .bool with | none => simp [hc₁] at ev₁ | some b =>
  have hlc0 : lc.isSecret = false := Bool.eq_false_iff.2 hns
  have hc₂ : cond.evalScalar .w64 st₂.cells .bool = some b := by rw [← Rel.atom_scalar ct.rel hlc hlc0, hc₁]
  simp only [hc₁] at ev₁; simp only [hc₂] at ev₂
  obtain ⟨_, _, _, r₁C, r₂C, slC, of₁, of₂, ew₁, ew₂⟩ :=
    atomOperand_pub_eq ct.tick hC hlc hlc0 (Atom.evalScalar_eval hc₁)
  by_cases hb0 : b = 0
  · subst hb0
    obtain ⟨href, slE⟩ := runBranch ct rctx r₁ r₂ hd hnc (gC.trans gT) (Alloc.Grows.refl _) of₁ of₂
      ihE hE typedE both.2 ⟨_, bE⟩
      ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
        fun _ m => by simp [syscallSites, m]⟩
      ev₁ ev₂
      (fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [ct.inv₁.runOk.coreWidth, hc₁, mv]))
      (fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [ct.inv₂.runOk.coreWidth, hc₂, mv]))
      hoE hlowOk.2
    exact ⟨href, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal r₁C r₂C slC
      (SameLeak.ite_false (by rw [ew₁]; decide) (by rw [ew₂]; decide) slE))⟩
  · have hb1 : b = 1 := by
      have := ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hc₁); simp [Scalar.size] at this; omega
    subst hb1
    obtain ⟨href, slT⟩ := runBranch ct rctx r₁ r₂ hd hnc gC gE of₁ of₂ ihT hT typedT both.1 ⟨_, bT⟩
      ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
        fun _ m => by simp [syscallSites, m]⟩
      ev₁ ev₂
      (fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [ct.inv₁.runOk.coreWidth, hc₁, mv]))
      (fun _ mv => by
        rw [Borrow.NoAlias.visits.eq_def]
        exact List.mem_cons_of_mem _ (by simp [ct.inv₂.runOk.coreWidth, hc₂, mv]))
      hoT hlowOk.1
    exact ⟨href, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal r₁C r₂C slC
      (SameLeak.ite_true (by rw [ew₁]; decide) (by rw [ew₂]; decide) slT))⟩

private theorem prepIntoHome {e part : Exp} {a₀ aPart aEnd : Alloc} {nv : Var}
    {hc partCode : Flat.Stmt} {hdH : Dest} {tyP : Option Ty} {liveP : List Nat}
    {outP₁ outP₂ : Core.Outcome}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (r₁ : OneRun run₁ low chk e st₁ fst₁ out₁) (r₂ : OneRun run₂ low chk e st₂ fst₂ out₂)
    (g₀ : Alloc.Grows low.before a₀) (gH : Alloc.Grows a₀ aPart)
    (fitsH₁ : aPart.dataMax ≤ run₁.dataBytes) (fitsH₂ : aPart.dataMax ≤ run₂.dataBytes)
    (fitsP₁ : aEnd.dataMax ≤ run₁.dataBytes) (fitsP₂ : aEnd.dataMax ≤ run₂.dataBytes)
    (workP₁ : aEnd.work ≤ run₁.work) (workP₂ : aEnd.work ≤ run₂.work)
    (shape : HomeShape low.scope.width nv.ty a₀ nv.home hc hdH aPart)
    (partOk : lowerExp low.scope part hdH aPart = .ok (partCode, aEnd))
    (typedP : Check.typeOf chk.ctx part = .ok tyP) (tyIs : ∀ t', tyP = some t' → t' = nv.ty)
    (borrowP : ∃ x, Borrow.borrowExp chk.ctx chk.loans liveP part = .ok x) (swP : SitesWithin part e)
    (hev₁ : part.eval run₁.core st₁.tick = some outP₁) (hev₂ : part.eval run₂.core st₂.tick = some outP₂)
    (hv : ∀ {run : Run .w64} {st : Core.State} v, v ∈ Borrow.NoAlias.visits run.core part st.tick →
      v ∈ Borrow.NoAlias.visits run.core e st) :
    ∃ fstH₁ fstH₂ f₁P f₂P,
      HomePrep run₁ run₂ lctx₁ lctx₂ low.scope a₀ aPart nv hc hdH
        { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } fstH₁ fstH₂ ∧
      CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope aPart st₁.tick st₂.tick
        { fstH₁ with cost := fstH₁.cost + run₁.work } { fstH₂ with cost := fstH₂.cost + run₂.work } ∧
      OneRun run₁ ⟨low.scope, hdH, aPart, aEnd, partCode⟩ ⟨chk.ctx, tyP, chk.loans, liveP⟩ part
        st₁.tick { fstH₁ with cost := fstH₁.cost + run₁.work } outP₁ ∧
      OneRun run₂ ⟨low.scope, hdH, aPart, aEnd, partCode⟩ ⟨chk.ctx, tyP, chk.loans, liveP⟩ part
        st₂.tick { fstH₂ with cost := fstH₂.cost + run₂.work } outP₂ ∧
      Finish run₁ low.scope aPart tyP hdH { fstH₁ with cost := fstH₁.cost + run₁.work } outP₁
        (Flat.exec run₁.flat f₁P partCode { fstH₁ with cost := fstH₁.cost + run₁.work }) ∧
      Finish run₂ low.scope aPart tyP hdH { fstH₂ with cost := fstH₂.cost + run₂.work } outP₂
        (Flat.exec run₂.flat f₂P partCode { fstH₂ with cost := fstH₂.cost + run₂.work }) := by
  have ct₀ := ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨fstH₁, fstH₂, hp⟩ := homeShape_sameLeak ct₀ shape fitsH₁ fitsH₂
  have ctP := ct.tick.update
    (((hp.of₁.inv ct₀.inv₁).realloc (ct₀.inv₁.allocated.grow gH)).withCost (cost := fstH₁.cost + run₁.work)
      (by simpa [hp.of₁.cost, Core.State.tick] using charge_le r₁.before.inv.cost (Nat.le_refl _)))
    (((hp.of₂.inv ct₀.inv₂).realloc (ct₀.inv₂.allocated.grow gH)).withCost (cost := fstH₂.cost + run₂.work)
      (by simpa [hp.of₂.cost, Core.State.tick] using charge_le r₂.before.inv.cost (Nat.le_refl _)))
    ct.rel.tick ct.tick.refAgree
  have rP₁ := r₁.sub (low' := ⟨low.scope, hdH, aPart, aEnd, partCode⟩) (chk' := ⟨chk.ctx, tyP, chk.loans, liveP⟩)
    partOk fitsP₁ workP₁ typedP borrowP r₁.before.agrees swP ctP.inv₁
    (fun t' ht => by rw [tyIs t' ht]; exact ⟨hp.lh₁.dest.1, hp.lh₁.dest.2, hp.lh₁.dest.3, hp.lh₁.dest.4⟩) hev₁ hv
  have rP₂ := r₂.sub (low' := ⟨low.scope, hdH, aPart, aEnd, partCode⟩) (chk' := ⟨chk.ctx, tyP, chk.loans, liveP⟩)
    partOk fitsP₂ workP₂ typedP borrowP r₂.before.agrees swP ctP.inv₂
    (fun t' ht => by rw [tyIs t' ht]; exact ⟨hp.lh₂.dest.1, hp.lh₂.dest.2, hp.lh₂.dest.3, hp.lh₂.dest.4⟩) hev₂ hv
  obtain ⟨f₁P, fin₁P⟩ := rP₁.finish; obtain ⟨f₂P, fin₂P⟩ := rP₂.finish
  exact ⟨fstH₁, fstH₂, f₁P, f₂P, hp, ctP, rP₁, rP₂, fin₁P, fin₂P⟩

private theorem assign_sameLeak {p : Core.Place} {rhs : Exp}
    (ihR : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ rhs) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.assign p rhs) := by
  intro _ cells _ low chk st₁ st₂ _ _ _ _ ct rctx r₁ r₂ hchk hlowOk _ _
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨r₀, a₁, r₀Ok, ⟨tc, td, ts⟩, a₂, tempOk, c, a₃, cOk, r, a₄, rOk, cc, a₅, ccOk, hcode, rfl⟩ := by
    simpa only [lowerExp_assign, M.bind_ok, M.pure_ok] using r₁.before.lowered
  obtain ⟨_, t, tyR, typedP, _, typedR, -, someR⟩ := typed_assign r₁.before.typed
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨_, borrowR, _⟩ := except_bind_ok.1 (by simpa only [Borrow.borrowExp] using hb)
  obtain ⟨oR, hoR, pl, hpl, hchk⟩ := by simpa only [LabelCheck.ctCheck, except_bind_ok] using hchk
  split at hchk; · simp [LabelCheck.refuse] at hchk
  rename_i hi; have hpi : pl.index = false := Bool.eq_false_iff.2 hi
  have g₁ := grows_resolvePlace _ _ _ _ _ r₀Ok; have g₂ := grows_tempFor low.scope.width r₀.ty _ _ _ tempOk
  have g₃ := lowerExp_grows _ _ _ _ _ _ cOk; have g₄ := grows_resolvePlace _ _ _ _ _ rOk
  have g₅ := grows_copy _ _ _ _ _ _ _ ccOk
  rw [resolvePlace_ty r₁.before.agrees p r₀Ok typedP] at tempOk
  obtain ⟨home, shape, srcIs⟩ := tempFor_shape tempOk
  have ev₁ := r₁.eval; have ev₂ := r₂.eval; simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : rhs.eval run₁.core st₁.tick with | none => simp [hev₁] at ev₁ | some outR₁ =>
  cases hev₂ : rhs.eval run₂.core st₂.tick with | none => simp [hev₂] at ev₂ | some outR₂ =>
  have swR : SitesWithin rhs (.assign p rhs) :=
    ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m], fun _ m => by simp [syscallSites, m]⟩
  obtain ⟨fstH₁, fstH₂, f₁R, f₂R, hp, ctR, rR₁, rR₂, fin₁R, fin₂R⟩ := prepIntoHome ct r₁ r₂ g₁ g₂
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size r₁.before.fits)
    (Nat.le_trans (g₃.trans (g₄.trans g₅)).size r₂.before.fits)
    (Nat.le_trans (g₄.trans g₅).size r₁.before.fits) (Nat.le_trans (g₄.trans g₅).size r₂.before.fits)
    (Nat.le_trans (g₄.trans g₅).work r₁.before.workFits) (Nat.le_trans (g₄.trans g₅).work r₂.before.workFits)
    (nv := ⟨t, home, true⟩) shape cOk typedR (fun t' ht => (someR t' ht).1) ⟨_, borrowR⟩ swR hev₁ hev₂
    (fun _ mv => by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ mv)
  obtain ⟨hrefR, slR_c⟩ := ihR ctR (rctx.sub fun s sg m => swR.1 (s, sg) m) rR₁ rR₂ hoR hlowOk hp.hdA hp.hnc
  have hlk := rctx.lock hoR ct.rel.tick rR₁.typed rR₂.typed (fun s sg m => swR.1 (s, sg) m) hev₁ hev₂
  have fin₁R' := finish_uncharge_exec fin₁R; have fin₂R' := finish_uncharge_exec fin₂R
  have hag := hlk.agree (CtSound.ctCheck_exit_false _ _ _ _ hoR)
  rcases outR₁ with ⟨sig₁, stR₁⟩; rcases outR₂ with ⟨sig₂, stR₂⟩
  cases sig₁ with
  | normal v₁ => cases sig₂ with
    | normal v₂ =>
      simp only [hev₁, hev₂] at ev₁ ev₂
      cases hp₁ : p.resolve run₁.core.width stR₁ with | none => simp [hp₁] at ev₁ | some path =>
      obtain ⟨_, hfe₁, k₁, invR₁, _⟩ := finish_normal_inv fin₁R'
      obtain ⟨_, hfe₂, k₂, invR₂, _⟩ := finish_normal_inv fin₂R'
      have ctR' := ct.update (invR₁.realloc (ct.inv₁.allocated.grow (g₁.trans (g₂.trans g₃))))
        (invR₂.realloc (ct.inv₂.allocated.grow (g₁.trans (g₂.trans g₃)))) hlk.rel hrefR
      obtain ⟨hp₂_w64, fstP₁, fstP₂, pf₁, pf₂, slP, hmemP⟩ := resolvePlace_sameLeak ctR' r₁.before.agrees p rOk
        typedP (viewPlace_of_placeLabel' hpl) hpi (by rw [← ct.inv₁.runOk.coreWidth]; exact hp₁)
      have hts_mem : ∀ a o, ts = .mem a o → td = .mem a o := fun a o hs => by
        rcases srcIs with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
          cases hs; rfl
      have hdP := DestAgree.of_onlyFresh
        (destAgree_of_keeps hp.hdA hp.hnc g₃ k₁ k₂ fun a o heq => by simp [heq, destWrites]) g₄ pf₁.fresh pf₂.fresh
      have hdaP := pf₁.fresh.dataAddr.trans (ctR'.dataAddrEq.trans pf₂.fresh.dataAddr.symm)
      have hbP : ((SlotSet.ofDest td).or (.ofLoc r.loc)).Bounded a₄.nextSlot := fun k hk =>
        hk.elim (hdP.bounded k) fun h => by
          cases hloc : r.loc <;> simp [hloc] at h; subst h; exact (pf₁.below _ (by simp [hloc, locSlots])).1
      have hagP : FrameAgree ((SlotSet.ofDest td).or (.ofLoc r.loc)) fstP₁ fstP₂ :=
        (hdP.frameAgree hdaP).or ⟨hdaP, fun _ hk => by
          cases hloc : r.loc <;> simp [hloc] at hk; subst hk; exact hmemP _ _ hloc⟩
      have hcc_sf := safe_copy hbP (fun a o hs => by simp [hts_mem a o hs])
        (fun _ _ hdp => by cases hloc : r.loc <;> simp [hloc, Loc.dest] at hdp; simp [hdp.1])
        (fun a o g hs hdp => by
          have ha_ge := hp.lh₁.slotsAbove a (by simp [hts_mem a o hs, destSlots])
          cases hloc : r.loc <;> simp [hloc, Loc.dest] at hdp; cases hdp
          obtain ⟨_, c', hc', cplace, _⟩ := hloc ▸ pf₁.at_; simp only [cellPlaceOf, Option.some.injEq] at cplace
          have := (ct.inv₁.allocated.slots g (List.mem_flatMap.2
            ⟨c', List.mem_of_getElem? (cellAt_index hc').2, by simp [Lower.Sim.Cell.slots, ← cplace]⟩)).1
          have := g₁.slots; omega) (hsw ▸ ccOk)
      cases hset₁ : stR₁.set path v₁ with | none => simp [hp₁, hset₁] at ev₁ | some st₁' =>
      simp only [hp₁, hset₁, Option.map_some, Option.some.injEq] at ev₁; subst ev₁
      have hp₂ : p.resolve run₂.core.width stR₂ = some path := ct.inv₂.runOk.coreWidth.symm ▸ hp₂_w64
      cases hset₂ : stR₂.set path v₂ with | none => simp [hp₂, hset₂] at ev₂ | some st₂' =>
      simp only [hp₂, hset₂, Option.map_some, Option.some.injEq] at ev₂; subst ev₂
      refine ⟨hrefR.of_keepsRefs
        (set_keeps_refs hlk.rel.holds₁ (hlk.rel.holds₁.resolve hpl (ct.inv₁.runOk.coreWidth ▸ hp₁)) hset₁)
        (set_keeps_refs hlk.rel.holds₂ (hlk.rel.holds₂.resolve hpl hp₂_w64) hset₂),
        sameLeak_tick_tail ct r₁ r₂ hcode.symm fun _ _ hr₁ hr₂ =>
          SameLeak.seq_tail hp.r₁ hp.r₂ hr₁ hr₂ hp.sl fun hr₁ hr₂ =>
            SameLeak.seq_tail ⟨f₁R, ct.ctx₁ ▸ hfe₁⟩ ⟨f₂R, ct.ctx₂ ▸ hfe₂⟩ hr₁ hr₂ slR_c.uncharge fun hr₁ hr₂ =>
              SameLeak.seq_tail (ct.ctx₁ ▸ pf₁.reach) (ct.ctx₂ ▸ pf₂.reach) hr₁ hr₂ slP fun hr₁ hr₂ =>
                (hcc_sf.reaches hagP hr₁ hr₂).1⟩
    | _ => simp [LabelSound.Agree] at hag
  | brk | cont | ret _ =>
    simp only [hev₁, hev₂, Option.some.injEq] at ev₁ ev₂
    cases sig₂ <;> try (simp [LabelSound.Agree] at hag; done)
    all_goals
      simp only [Option.some.injEq] at ev₂; subst ev₁ ev₂
      exact ⟨hrefR, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal hp.r₁ hp.r₂ hp.sl
        (seq_stop_sameLeak ct.ctx₁ ct.ctx₂ fin₁R' fin₂R' (by intro _; simp) (by intro _; simp) slR_c.uncharge))⟩

private theorem letIn_retry_mono {f : LabelTree → Result Out} :
    ∀ {n : Nat} {tr : LabelTree} {u₁ u₂ : Val}, ValAgree tr u₁ u₂ → ValAgree (retryLetTree f n tr) u₁ u₂
  | 0, _, _, _, h => h
  | n + 1, tr, _, _, h => by
    simp only [retryLetTree]; cases hf : f tr with
    | ok _ => exact h
    | error e => cases e with
      | refuse _ => exact h
      | raise i sel need => cases i with
        | succ _ => exact h
        | zero =>
          by_cases heq : tr.raiseAt sel need = tr <;> simp only [heq, ↓reduceIte]
          · exact h
          · exact letIn_retry_mono (ValAgree.mono (LabelTree.le_raiseAt _ _ _) h)

private theorem letIn_refBound_ok {lscope : LabelCheck.Scope} {ty : Ty} {bound body : Exp}
    {cell : LabelCheck.Cell} {direct : Option (Nat × List Nat)} {ctOut : LabelCheck.Out}
    (hrb : refBound cells bound = some (.ok (cell, direct)))
    (hchk : LabelCheck.ctCheck lscope cells false (.letIn ty bound body) = .ok ctOut)
    (hlowOk : ctLowerOk lscope cells false (.letIn ty bound body) = true) :
    LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut ∧
      (∀ p, (bound = .borrow false p ∨ bound = .borrow true p ∨
        ∃ ex lo hi, bound = .slice ex p lo hi) → ∃ pl, placeLabel cells p = .ok pl ∧ pl.index = false) ∧
      ctLowerOk lscope (cell :: cells) false body = true := by
  have hchkBody : LabelCheck.ctCheck lscope (cell :: cells) false body = .ok ctOut := by
    simp only [LabelCheck.ctCheck, hrb, bind, Except.bind] at hchk
    cases hbd : LabelCheck.ctCheck lscope (cell :: cells) false body with
    | ok _ => simp [unbind, hbd] at hchk; exact hchk ▸ rfl
    | error e => cases e with
      | refuse _ => simp [unbind, hbd] at hchk
      | raise idx _ _ => cases idx <;> (try cases direct) <;> simp [unbind, hbd, LabelCheck.refuse] at hchk
  refine ⟨hchkBody, ?_⟩
  cases bound with
  | borrow ex p | slice ex p _ _ =>
    cases ex <;> (
      dsimp only [ctLowerOk] at hlowOk; rw [hrb] at hlowOk
      cases hpl : placeLabel cells p with
      | error _ => simp [hpl] at hlowOk
      | ok pl =>
        simp only [hpl, Bool.and_eq_true, Bool.not_eq_true'] at hlowOk
        exact ⟨fun _ hp => by
          rcases hp with h | h | ⟨_, _, _, h⟩ <;> cases h <;> exact ⟨pl, hpl, hlowOk.1⟩, hlowOk.2⟩)
  | _ =>
    dsimp only [ctLowerOk] at hlowOk; rw [hrb] at hlowOk
    exact ⟨(by rintro _ (h | h | ⟨_, _, _, h⟩) <;> cases h), hlowOk⟩

private theorem letIn_bound_inv {run : Run .w64} {ty : Ty} {bound body : Exp} {st stB : Core.State}
    {fst fstH fstB : Flat.State 64} {out : Core.Outcome} {v : Val} {aBound aBody aAfter : Alloc}
    {boundCode bodyCode : Flat.Stmt} {nv : Var} {hdH : Dest} {tyB : Option Ty} {fB : Nat}
    (r : OneRun run low chk (.letIn ty bound body) st fst out) (nvEq : nv.ty = ty)
    (gH : Alloc.Grows low.before aBound) (gB : Alloc.Grows aBound aBody)
    (fitsAll : aAfter.dataMax ≤ run.dataBytes)
    (ofH : OnlyFresh low.before { fst with cost := fst.cost + 1 } fstH)
    (lh : LetHome run low.scope low.before aBound nv hdH fstH)
    (someB : ∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (chk.ctx.push ty .local) body = .ok chk.ty)
    (bodyOk : lowerExp (low.scope.push nv) body low.dest aBody = .ok (bodyCode, aAfter))
    (hvB : ∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
      x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st)
    (hfe : Flat.exec run.flat fB boundCode fstH = .normal fstB)
    (finB : Finish run low.scope aBound tyB hdH { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
      (Flat.exec run.flat fB boundCode { fstH with cost := fstH.cost + run.work })) :
    Check.typeOf (chk.ctx.push nv.ty .local) body = .ok chk.ty ∧
      Inv run (low.scope.push nv) aBody (stB.push v) fstB ∧
      Keeps run low.scope low.before none .none fst fstB := by
  obtain ⟨_, hfe', k, invB, holds⟩ := finish_normal_inv (hfe ▸ finish_uncharge_exec finB)
  obtain rfl := Flat.Outcome.normal.inj hfe'
  have hfin_c : Finish run low.scope aBound tyB hdH
      { fstH with cost := fstH.cost + run.work } ⟨.normal v, stB⟩
      ((Flat.Outcome.normal fstB).addCost run.work) :=
    ((exec_addCost (width := 64) run.flat run.work fB boundCode fstH).trans
      (congrArg (Flat.Outcome.addCost run.work) hfe)) ▸ finB
  obtain ⟨⟨t', ht', unitOk⟩, invAhead, _⟩ := hfin_c.2; obtain ⟨ht_eq, typedBody⟩ := someB t' ht'
  rw [ht_eq] at ht' unitOk
  have keeps : Keeps run low.scope low.before none .none fst fstB :=
    (Keeps.tick.then ofH.keeps).then (k.fromFresh gH (fun n hn => lh.slotsAbove n hn)
      fun t cell ht hc s hs pos => by
        rw [ht'] at ht; cases ht; exact lh.bytesAbove cell (by simpa [nvEq, destCell] using hc) s hs pos)
  have fh := lh.fresh aBody gB (Nat.le_trans (lowerExp_grows _ _ _ _ _ _ bodyOk).size fitsAll)
  exact ⟨nvEq ▸ typedBody, ((invB.realloc r.before.inv.allocated).push (nv := nv) fh
    (lh.holds _ fstB v (k.reads lh.dest) (nvEq ▸ unitOk) (holds _ · (nvEq ▸ ht')))
    ((Bool.and_eq_true _ _).mp (r.before.sound _ (hvB _ (visits_self _ _ _))).1).1).withCost
    (Nat.le_trans (Nat.le_add_right _ _) invAhead.cost), keeps⟩

private theorem letIn_runBody {ty : Ty} {bound body : Exp} {cell : LabelCheck.Cell}
    {v₁ v₂ : Val} {st₁ st₂ stB₁ stB₂ : Core.State}
    {fst₁ fst₂ fstH₁ fstH₂ fstB₁ fstB₂ : Flat.State 64} {out₁ out₂ : Core.Outcome}
    {aBound aBody aAfter : Alloc} {hc boundCode bodyCode : Flat.Stmt} {vhome : Home} {hdH : Dest}
    {tyB : Option Ty} {f₁B f₂B : Nat} {ctOutBody : LabelCheck.Out} {loansB : List Borrow.Loan} {rB}
    (ihBody : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body)
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.letIn ty bound body))
    (r₁ : OneRun run₁ low chk (.letIn ty bound body) st₁ fst₁ out₁)
    (r₂ : OneRun run₂ low chk (.letIn ty bound body) st₂ fst₂ out₂)
    (hd : DestAgree low.before low.dest fst₁ fst₂) (hnc : DestNotCell run₁ run₂ low.scope low.dest)
    (hcode : seqs [.tick 1, hc, boundCode, bodyCode] = low.code)
    (gH : Alloc.Grows low.before aBound) (gB : Alloc.Grows aBound aBody)
    (gBody : Alloc.Grows aBody aAfter) (fitsAll₁ : aAfter.dataMax ≤ run₁.dataBytes)
    (fitsAll₂ : aAfter.dataMax ≤ run₂.dataBytes) (workAll₁ : aAfter.work ≤ run₁.work)
    (workAll₂ : aAfter.work ≤ run₂.work)
    (hp : HomePrep run₁ run₂ lctx₁ lctx₂ low.scope low.before aBound ⟨ty, vhome, true⟩ hc hdH
      { fst₁ with cost := fst₁.cost + 1 } { fst₂ with cost := fst₂.cost + 1 } fstH₁ fstH₂)
    (someB : ∀ t', tyB = some t' → t' = ty ∧ Check.typeOf (chk.ctx.push ty .local) body = .ok chk.ty)
    (borrowBody : Borrow.borrowExp (chk.ctx.push ty .local) loansB chk.liveAfter body = .ok rB)
    (bodyOk : lowerExp (low.scope.push ⟨ty, vhome, true⟩) body low.dest aBody = .ok (bodyCode, aAfter))
    (hev₁ : bound.eval run₁.core st₁.tick = some ⟨.normal v₁, stB₁⟩)
    (hev₂ : bound.eval run₂.core st₂.tick = some ⟨.normal v₂, stB₂⟩)
    (hfe₁ : Flat.exec run₁.flat f₁B boundCode fstH₁ = .normal fstB₁)
    (hfe₂ : Flat.exec run₂.flat f₂B boundCode fstH₂ = .normal fstB₂)
    (fin₁B : Finish run₁ low.scope aBound tyB hdH { fstH₁ with cost := fstH₁.cost + run₁.work }
      ⟨.normal v₁, stB₁⟩ (Flat.exec run₁.flat f₁B boundCode { fstH₁ with cost := fstH₁.cost + run₁.work }))
    (fin₂B : Finish run₂ low.scope aBound tyB hdH { fstH₂ with cost := fstH₂.cost + run₂.work }
      ⟨.normal v₂, stB₂⟩ (Flat.exec run₂.flat f₂B boundCode { fstH₂ with cost := fstH₂.cost + run₂.work }))
    (slB : SameLeak lctx₁ lctx₂ boundCode fstH₁ fstH₂)
    (hrel' : LabelSound.Rel lctx₁.labels (cell :: cells) (stB₁.push v₁) (stB₂.push v₂))
    (href' : RefAgree (cell :: cells) (stB₁.push v₁) (stB₂.push v₂))
    (hchkBody : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (cell :: cells) false body = .ok ctOutBody)
    (hlowBody : ctLowerOk ⟨lctx₁.labels, retTree⟩ (cell :: cells) false body = true) :
    RefAgree cells out₁.state out₂.state ∧ SameLeak lctx₁ lctx₂ low.code fst₁ fst₂ := by
  let nv : Var := ⟨ty, vhome, true⟩
  have ev₁ := r₁.eval; have ev₂ := r₂.eval; simp only [Exp.eval, hev₁, hev₂] at ev₁ ev₂
  obtain ⟨outBody₁, evBody₁, rfl⟩ := Option.map_eq_some_iff.1 ev₁
  obtain ⟨outBody₂, evBody₂, rfl⟩ := Option.map_eq_some_iff.1 ev₂
  have swBody : SitesWithin body (.letIn ty bound body) :=
    ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
      fun _ m => by simp [syscallSites, m]⟩
  have hvB : ∀ {run : Run .w64} {st stB : Core.State} {v : Val},
      bound.eval run.core st.tick = some ⟨.normal v, stB⟩ →
      ∀ x ∈ Borrow.NoAlias.visits run.core body (stB.push v),
        x ∈ Borrow.NoAlias.visits run.core (.letIn ty bound body) st :=
    fun he _ mv => by
      rw [Borrow.NoAlias.visits.eq_def]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [he, mv]))
  obtain ⟨typedBody, invPush₁, keeps₁⟩ :=
    letIn_bound_inv r₁ rfl gH gB fitsAll₁ hp.of₁ hp.lh₁ someB bodyOk (hvB hev₁) hfe₁ fin₁B
  obtain ⟨_, invPush₂, keeps₂⟩ :=
    letIn_bound_inv r₂ rfl gH gB fitsAll₂ hp.of₂ hp.lh₂ someB bodyOk (hvB hev₂) hfe₂ fin₂B
  have fh₁ := hp.lh₁.fresh aBody gB (Nat.le_trans gBody.size fitsAll₁)
  have fh₂ := hp.lh₂.fresh aBody gB (Nat.le_trans gBody.size fitsAll₂)
  obtain ⟨hrefBody, slBody⟩ := ihBody (low := ⟨low.scope.push nv, low.dest, aBody, aAfter, bodyCode⟩)
    (ct.update invPush₁ invPush₂ hrel' href') (rctx.sub fun _ _ m => by simp [Lower.callSites, m])
    (pushVar_oneRun r₁ fh₁ keeps₁ invPush₁ (r₁.before.agrees.push nv.ty nv.home (by simp))
      fitsAll₁ workAll₁ bodyOk typedBody (fun _ h => h) ⟨_, borrowBody⟩ swBody evBody₁ (hvB hev₁))
    (pushVar_oneRun r₂ fh₂ keeps₂ invPush₂ (r₂.before.agrees.push nv.ty nv.home (by simp))
      fitsAll₂ workAll₂ bodyOk typedBody (fun _ h => h) ⟨_, borrowBody⟩ swBody evBody₂ (hvB hev₂))
    hchkBody hlowBody (destAgree_of_keeps hd hnc fh₁.grows keeps₁ keeps₂ (by simp [destWrites]))
    (destNotCell_push hd hnc fh₁ fh₂)
  exact ⟨hrefBody.pop, by
    rw [← hcode]
    exact SameLeak.tick_seq (SameLeak.seq_normal hp.r₁ hp.r₂ hp.sl
      (SameLeak.seq_normal ⟨f₁B, ct.ctx₁ ▸ hfe₁⟩ ⟨f₂B, ct.ctx₂ ▸ hfe₂⟩ slB slBody))⟩

private theorem letIn_sameLeak {ty : Ty} {bound body : Exp}
    (ihB : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ bound)
    (ihBody : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.letIn ty bound body) := by
  intro retTree cells ctOut low chk st₁ st₂ fst₁ fst₂ out₁ out₂ ct rctx r₁ r₂ hchk hlowOk hd hnc
  obtain ⟨_, inner, hafter⟩ := withinScope_ok (by simpa only [lowerExp_letIn] using r₁.before.lowered)
  obtain ⟨vhome, _, homeOk, ⟨hc, hdH⟩, aBound, destOk, boundCode, aBody, boundOk, bodyCode, aAfter,
    bodyOk, hcode, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using inner
  let nv : Var := ⟨ty, vhome, true⟩; obtain ⟨tyB, typedB, _, someB⟩ := typed_let r₁.before.typed
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨r₁B, borrowB, _, borrowBody, _⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using hb
  have gH := (grows_homeFor _ _ _ _ _ _ homeOk).trans (grows_homeDest _ _ _ _ _ _ destOk)
  have gB := lowerExp_grows _ _ _ _ _ _ boundOk; have gBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have fitsAll₁ : aAfter.dataMax ≤ run₁.dataBytes := by simpa [hafter] using r₁.before.fits
  have fitsAll₂ : aAfter.dataMax ≤ run₂.dataBytes := by simpa [hafter] using r₂.before.fits
  have workAll₁ : aAfter.work ≤ run₁.work := by simpa [hafter] using r₁.before.workFits
  have workAll₂ : aAfter.work ≤ run₂.work := by simpa [hafter] using r₂.before.workFits
  have ev₁ := r₁.eval; have ev₂ := r₂.eval; simp only [Exp.eval] at ev₁ ev₂
  cases hev₁ : bound.eval run₁.core st₁.tick with | none => simp [hev₁] at ev₁ | some outB₁ =>
  cases hev₂ : bound.eval run₂.core st₂.tick with | none => simp [hev₂] at ev₂ | some outB₂ =>
  have swB : SitesWithin bound (.letIn ty bound body) :=
    ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
      fun _ m => by simp [syscallSites, m]⟩
  obtain ⟨fstH₁, fstH₂, f₁B, f₂B, hp, ctB, rB₁, rB₂, fin₁B, fin₂B⟩ := prepIntoHome ct r₁ r₂
    (Alloc.Grows.refl _) gH (Nat.le_trans (gB.trans gBody).size fitsAll₁)
    (Nat.le_trans (gB.trans gBody).size fitsAll₂) (Nat.le_trans gBody.size fitsAll₁)
    (Nat.le_trans gBody.size fitsAll₂) (Nat.le_trans gBody.work workAll₁) (Nat.le_trans gBody.work workAll₂)
    (nv := nv) (homeShape homeOk destOk) boundOk typedB (fun t' ht => (someB t' ht).1) ⟨_, borrowB⟩ swB hev₁ hev₂
    (fun _ mv => by rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mv))
  cases hrb : refBound cells bound with
  | some label =>
    cases label with | error _ => simp [LabelCheck.ctCheck, hrb, bind, Except.bind] at hchk | ok cd =>
    rcases cd with ⟨cell, direct⟩
    obtain ⟨hchkBody, hidx_ok, hlowBody⟩ := letIn_refBound_ok hrb hchk hlowOk
    obtain ⟨slB_c, v, hv₁, hv₂⟩ := refBound_sameLeak ctB rB₁ rB₂ hrb hidx_ok hp.hdA
    obtain ⟨_, hfe₁, _, _, _⟩ := finish_normal_inv (hv₁ ▸ finish_uncharge_exec fin₁B)
    obtain ⟨_, hfe₂, _, _, _⟩ := finish_normal_inv (hv₂ ▸ finish_uncharge_exec fin₂B)
    obtain ⟨_, h1, top₁⟩ := LabelSound.refBound_run hrb ct.tick.rel.holds₁ (hv₁ ▸ hev₁)
    obtain ⟨_, h2, top₂⟩ := LabelSound.refBound_run hrb ct.tick.rel.holds₂ (hv₂ ▸ hev₂)
    cases h1; cases h2
    subst hv₁ hv₂
    exact letIn_runBody ihBody ct rctx r₁ r₂ hd hnc hcode gH gB gBody fitsAll₁ fitsAll₂ workAll₁
      workAll₂ hp someB borrowBody bodyOk hev₁ hev₂ hfe₁ hfe₂ fin₁B fin₂B slB_c.uncharge
      (LabelSound.Rel.push ct.tick.tick.rel top₁ top₂ (fun _ _ => rfl) (fun _ => ValAgree.refl _ _)
        fun _ _ _ _ _ _ h1 h2 => by rw [h1] at h2; cases h2; rfl)
      (fun idx c hc href => by
        cases idx with | zero => simp [Core.State.push] | succ k => exact ct.refAgree k c hc href)
      hchkBody hlowBody
  | none =>
    simp only [LabelCheck.ctCheck, hrb, ctLowerOk] at hchk hlowOk
    obtain ⟨ob, hob, hretry⟩ := bind_eq_ok hchk
    have hexit : ob.exit = false := CtSound.ctCheck_exit_false _ _ _ _ hob
    simp only [hob, hexit, Bool.or_false, Bool.and_eq_true] at hretry hlowOk
    obtain ⟨_, hretry', _⟩ := bind_eq_ok hretry
    obtain ⟨hrefB, slB_c⟩ := ihB ctB (rctx.sub fun s sg m => swB.1 (s, sg) m) rB₁ rB₂ hob hlowOk.1 hp.hdA hp.hnc
    have hlk := rctx.lock hob ct.rel.tick rB₁.typed rB₂.typed (fun s sg m => swB.1 (s, sg) m) hev₁ hev₂
    have hag := hlk.agree hexit
    rcases outB₁ with ⟨sig₁, stB₁⟩; rcases outB₂ with ⟨sig₂, stB₂⟩
    cases sig₁ with
    | normal v₁ => cases sig₂ with
      | normal v₂ =>
        obtain ⟨_, hfe₁, _, _, _⟩ := finish_normal_inv (finish_uncharge_exec fin₁B)
        obtain ⟨_, hfe₂, _, _, _⟩ := finish_normal_inv (finish_uncharge_exec fin₂B)
        have hrf₁ : Borrow.NoAlias.refFree v₁ = true := by
          simpa [Signal.free] using
            (LabelSound.run rctx.envOk (ctCheck_implies_check _ _ _ _ _ hob)
              ct.rel.tick.holds₁ (rctx.env₁ ▸ hev₁)).free
        have hrf₂ : Borrow.NoAlias.refFree v₂ = true := by
          simpa [Signal.free] using
            (LabelSound.run rctx.envOk (ctCheck_implies_check _ _ _ _ _ hob)
              ct.rel.tick.holds₂ (rctx.env₂ ▸ hev₂)).free
        exact letIn_runBody ihBody ct rctx r₁ r₂ hd hnc hcode gH gB gBody fitsAll₁ fitsAll₂
          workAll₁ workAll₂ hp someB borrowBody bodyOk hev₁ hev₂ hfe₁ hfe₂ fin₁B fin₂B slB_c.uncharge
          (LabelSound.Rel.push_free hlk.rel hrf₁ hrf₂ (letIn_retry_mono hag))
          (fun idx c hc href => by
            cases idx with | zero => simp at hc; subst hc; simp at href | succ k => exact hrefB k c hc href)
          (retryLetTree_ok hretry') hlowOk.2
      | _ => simp [LabelSound.Agree] at hag
    | brk | cont | ret _ =>
      simp only [hev₁, hev₂, Option.some.injEq] at ev₁ ev₂
      cases sig₂ <;> try (simp [LabelSound.Agree] at hag; done)
      all_goals
        simp only [Option.some.injEq] at ev₂; subst ev₁ ev₂
        exact ⟨hrefB, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal hp.r₁ hp.r₂ hp.sl
          (seq_stop_sameLeak ct.ctx₁ ct.ctx₂ (finish_uncharge_exec fin₁B) (finish_uncharge_exec fin₂B)
            (by intro _; simp) (by intro _; simp) slB_c.uncharge))⟩

/-! ## Multi-way branches: `switch` and `matchEnum` -/

private def SameLeakArmsHyp (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) : ExpList → Prop
  | .nil => True
  | .cons a rest => SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ a ∧
      SameLeakArmsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ rest

private theorem sameLeakArmsHyp_at :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      SameLeakArmsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arms → armAt arms k = some arm →
      SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm
  | .cons _ _, 0, _, h, a => by cases a; exact h.1
  | .cons _ _, _ + 1, _, h, a => sameLeakArmsHyp_at h.2 a
  | .nil, _, _, _, a => by cases a

private theorem ctCheckArms_at {lscope : LabelCheck.Scope} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {oa : Out},
      LabelCheck.ctCheckArms lscope cells false arms = .ok oa → armAt arms k = some arm →
      ∃ o, LabelCheck.ctCheck lscope cells false arm = .ok o
  | .cons _ _, 0, _, _, h, a => by
    cases a; obtain ⟨o, ho, _⟩ := (by simpa only [LabelCheck.ctCheckArms, except_bind_ok] using h); exact ⟨o, ho⟩
  | .cons _ _, _ + 1, _, _, h, a => by
    obtain ⟨_, _, _, hr, _⟩ := (by simpa only [LabelCheck.ctCheckArms, except_bind_ok] using h)
    exact ctCheckArms_at hr a
  | .nil, _, _, _, _, a => by cases a

private theorem ctLowerOkArms_at {lscope : LabelCheck.Scope} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ctLowerOkArms lscope cells false arms = true → armAt arms k = some arm →
      ctLowerOk lscope cells false arm = true
  | .cons _ _, 0, _, h, a => by cases a; simp only [ctLowerOkArms, Bool.and_eq_true] at h; exact h.1
  | .cons _ _, _ + 1, _, h, a => by simp only [ctLowerOkArms, Bool.and_eq_true] at h; exact ctLowerOkArms_at h.2 a
  | .nil, _, _, _, a => by cases a

private theorem borrowCases_at' {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp} {r},
      Borrow.borrowCases ctx loans live arms = .ok r → armAt arms k = some arm →
      ∃ r', Borrow.borrowExp ctx loans live arm = .ok r'
  | .cons _ _, 0, _, _, h, a => by
    cases a; obtain ⟨ra, ha, _⟩ := (by simpa only [Borrow.borrowCases, except_bind_ok] using h); exact ⟨ra, ha⟩
  | .cons _ _, _ + 1, _, _, h, a => by
    obtain ⟨_, _, _, hr, _⟩ := by simpa only [Borrow.borrowCases, except_bind_ok] using h
    exact borrowCases_at' hr a
  | .nil, _, _, _, _, a => by cases a

private theorem borrowArms_at' {ctx : Check.Ctx} {loans : List Borrow.Loan} {live : List Nat} :
    ∀ {payloads : TyList} {arms : ExpList} {k : Nat} {arm : Exp} {pty : Ty} {r},
      Borrow.borrowArms ctx loans live payloads arms = .ok r → armAt arms k = some arm →
      payloads.get? k = some pty → ∃ r', Borrow.borrowExp (ctx.push pty .payload) loans live arm = .ok r'
  | .cons _ _, .cons _ _, 0, _, _, _, h, a, hk => by
    cases a; cases hk
    obtain ⟨ra, ha, _⟩ := by simpa only [Borrow.borrowArms, except_bind_ok] using h
    exact ⟨ra, ha⟩
  | .cons _ _, .cons _ _, _ + 1, _, _, _, h, a, hk => by
    obtain ⟨_, _, _, _, _, hr, _⟩ := (by simpa only [Borrow.borrowArms, except_bind_ok] using h)
    exact borrowArms_at' hr a hk
  | .nil, _, _, _, _, _, _, _, hk => by cases hk
  | .cons _ _, .nil, _, _, _, _, _, a, _ => by cases a

private theorem sameLeak_testEq_ite {dst n c : Nat} {op : Flat.Operand} {t e : Flat.Stmt} {P : Prop}
    (w₁ : op.eval fst₁.frame = BitVec.ofNat 64 n) (w₂ : op.eval fst₂.frame = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hc : c < 2 ^ 64)
    (hT : n = c → P ∧ SameLeak lctx₁ lctx₂ t
      { fst₁ with frame := fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }
      { fst₂ with frame := fst₂.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) })
    (hF : n ≠ c → P ∧ SameLeak lctx₁ lctx₂ e
      { fst₁ with frame := fst₁.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }
      { fst₂ with frame := fst₂.frame.set dst (Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c)) }) :
    P ∧ SameLeak lctx₁ lctx₂ (.seq (.bin dst .eq op (.imm c)) (.ite (.slot dst) t e)) fst₁ fst₂ := by
  by_cases same : n = c
  · obtain ⟨hp, slT⟩ := hT same; refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩; rw [w₁, w₂]; subst same
    exact SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval])
      (by simp [Flat.Operand.eval, Frame.set_slots, Flat.BinOp.eval]) slT
  · obtain ⟨hp, slF⟩ := hF same
    have hv0 : Flat.BinOp.eval .eq (BitVec.ofNat 64 n) (BitVec.ofNat 64 c) = 0#64 :=
      ite_eq_right_iff.2 fun h => absurd ((ofNat_eq_iff n c hn hc).1 h) same
    refine ⟨hp, SameLeak.bin_nvl_seq rfl ?_⟩; rw [w₁, w₂]
    exact SameLeak.ite_false (by simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]; exact hv0)
      (by simp only [Flat.Operand.eval, Flat.Frame.set, ↓reduceIte]; exact hv0) slF

private theorem cases_sameLeak {scope : Lower.Scope} {dflt : Flat.Stmt} {op : Flat.Operand}
    {dest : Dest} {n : Nat} {P : Prop} :
    ∀ (cases : List Nat) (arms : ExpList) (m m' : Alloc) (code : Flat.Stmt) (fst₁ fst₂ : Flat.State 64),
      lowerCases scope cases arms dflt op dest m = .ok (code, m') →
      ChainReady m fst₁ op cases n → ChainReady m fst₂ op cases n →
      (firstCase cases n = none → ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
        P ∧ SameLeak lctx₁ lctx₂ dflt fst₁' fst₂') →
      (∀ k arm m₀ m₀' armCode, firstCase cases n = some k → armAt arms k = some arm →
        lowerExp scope arm dest m₀ = .ok (armCode, m₀') → Alloc.Grows m m₀ → Alloc.Grows m₀' m' →
        ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') →
      P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂
  | [], .nil, _, _, _, fst₁, fst₂, lowered, _, _, dfltOk, _ => by
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered; exact dfltOk rfl fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  | c :: cs, .cons arm rest, m, _, _, fst₁, fst₂, lowered, r₁, r₂, dfltOk, armOk => by
    obtain ⟨⟨_, _⟩, _, ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, armCode, a₂, armOk', others, _, othersOk, rfl, rfl⟩ :=
      by simpa only [lowerCases_cons_cons, testEq, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
    have gArm := lowerExp_grows _ _ _ _ _ _ armOk'; have gOthers := lowerCases_grows _ _ _ _ _ _ _ _ _ othersOk
    have grows₁ : Alloc.Grows m a₂ :=
      ⟨by have := gArm.slots; simp only at this; omega, gArm.top, gArm.size, gArm.fit, gArm.align, gArm.work⟩
    have fresh₁ := OnlyFresh.set (fst := fst₁) (Nat.le_refl m.nextSlot)
    have fresh₂ := OnlyFresh.set (fst := fst₂) (Nat.le_refl m.nextSlot)
    exact sameLeak_testEq_ite r₁.word r₂.word r₁.small (r₁.casesSmall c (by simp))
      (fun same => armOk 0 arm _ _ armCode (by simp [firstCase, same]) rfl armOk'
        (Alloc.Grows.bump m 1) gOthers _ _ (fresh₁ _) (fresh₂ _))
      (fun same =>
        have rest' : firstCase (c :: cs) n = (firstCase cs n).map (· + 1) := by simp [firstCase, Ne.symm same]
        cases_sameLeak cs rest a₂ _ others _ _ othersOk
          ⟨r₁.w_pos, by rw [(fresh₁ _).operand r₁.below, r₁.word],
            fun j h => Nat.lt_of_lt_of_le (r₁.below j h) grows₁.slots, r₁.small,
            fun c' h => r₁.casesSmall c' (by simp [h])⟩
          ⟨r₂.w_pos, by rw [(fresh₂ _).operand r₂.below, r₂.word],
            fun j h => Nat.lt_of_lt_of_le (r₂.below j h) grows₁.slots, r₂.small,
            fun c' h => r₂.casesSmall c' (by simp [h])⟩
          (fun hnone f1 f2 of1 of2 => dfltOk (by simp [rest', hnone]) f1 f2
            ((fresh₁ _).trans (of1.mono grows₁.slots)) ((fresh₂ _).trans (of2.mono grows₁.slots)))
          (fun k arm₀ m₀ m₀' code' hfirst hat hlow g₀ g₁ f1 f2 of1 of2 =>
            armOk (k + 1) arm₀ m₀ m₀' code' (by simp [rest', hfirst]) (by simpa [armAt] using hat)
              hlow (grows₁.trans g₀) g₁ f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
              ((fresh₂ _).trans (of2.mono grows₁.slots))))
  | [], .cons _ _, _, _, _, _, _, h, _, _, _, _ => by simp [lowerCases_nil_cons] at h
  | _ :: _, .nil, _, _, _, _, _, h, _, _, _, _ => by simp [lowerCases_cons_nil] at h

private theorem switch_sameLeak {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (ihArms : SameLeakArmsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arms)
    (ihDflt : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ dflt) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.switch scrut cases arms dflt) := by
  intro retTree cells _ low chk st₁ st₂ _ _ _ _ ct rctx r₁ r₂ hchk hlowOk hd hnc
  obtain ⟨⟨_, _, scrutTyL⟩, m₀, h₀, rest⟩ := by simpa only [lowerExp_switch, M.bind_ok] using r₁.before.lowered
  have hnw : Ty.isWide low.scope.width scrutTyL = false := by
    rw [ct.inv₁.scopeWidth]; exact not_isWide_w64 scrutTyL
  obtain ⟨⟨_, op⟩, m₁, h₁, _, m₂, h₂, chain, _, h₃, hcode, rfl⟩ := by
    simpa only [hnw, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok] using rest
  obtain ⟨_, _, _, scrutTy, notI32, fits, armsTyped, dfltTyped, joined⟩ := typed_switch r₁.before.typed
  have both := join_some joined
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨_, _, _, borrowArms, _, borrowDflt, _⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using hb
  obtain ⟨la, hla, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
  split at hchk; · simp [LabelCheck.refuse] at hchk
  rename_i hns; obtain ⟨_, hoa, _, hod, _⟩ := by simpa only [except_bind_ok] using hchk
  have hla0 : la.isSecret = false := Bool.eq_false_iff.2 hns
  simp only [ctLowerOk, Bool.and_eq_true] at hlowOk
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hn₁ : scrut.evalNat .w64 st₁.cells with | none => simp [hn₁] at ev₁ | some n =>
  obtain ⟨s', vScrut₁⟩ : ∃ s', scrut.eval .w64 st₁.cells = some (.scalar s' n) := by
    cases h : Atom.eval .w64 st₁.cells scrut <;> simp only [Atom.evalNat, h] at hn₁; · cases hn₁
    cases ‹Val› <;> cases hn₁; exact ⟨_, rfl⟩
  obtain rfl := ct.inv₁.tick.atom_scalar r₁.before.agrees scrutTy vScrut₁
  have vScrut₂ : scrut.eval .w64 st₂.cells = some (.scalar s' n) := by rw [← Rel.atom_eq ct.rel hla hla0, vScrut₁]
  have hn₂ : scrut.evalNat .w64 st₂.cells = some n := by simp [Atom.evalNat, vScrut₂]
  simp only [hn₁] at ev₁; simp only [hn₂] at ev₂
  have g₀ := grows_atomSrc _ _ _ _ _ h₀; have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := lowerExp_grows _ _ _ _ _ _ h₂; have g₃ := lowerCases_grows _ _ _ _ _ _ _ _ _ h₃
  have ct₀ := ct.tick.ofFresh g₀ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
  obtain ⟨_, fst₁', fst₂', r₁C, r₂C, slC, of₁, of₂, ew₁, ew₂⟩ := atomOperand_pub_eq ct₀ h₁ hla hla0 vScrut₁
  rw [Scalar.word_of_ne .w64 notI32] at ew₁ ew₂; have hle : s'.size .w64 ≤ 2 ^ 64 := by cases s' <;> decide
  have mkReady : ∀ {run : Run .w64} {fst0 fst' : Flat.State 64} {st : Core.State},
      Inv run low.scope m₀ st.tick fst0 → op.eval fst'.frame = BitVec.ofNat 64 n →
      scrut.eval .w64 st.cells = some (.scalar s' n) → ChainReady m₂ fst' op cases n :=
    fun inv₀ ew vs => ⟨by decide, ew,
      fun j hj => Nat.lt_of_lt_of_le (atomOperand_below inv₀ (hj ▸ h₁)) g₂.slots,
      Nat.lt_of_lt_of_le (inv₀.atom_lt vs) hle,
      fun c' hc' => Nat.lt_of_lt_of_le (fits c' hc')
        (by rw [r₁.before.agrees.width, ct.inv₁.scopeWidth]; exact hle)⟩
  obtain ⟨href, slChain⟩ := cases_sameLeak cases arms m₂ low.after chain fst₁' fst₂' h₃
    (mkReady ct₀.inv₁ ew₁ vScrut₁) (mkReady ct₀.inv₂ ew₂ vScrut₂)
    (fun hnone f1 f2 of1 of2 => by
      simp only [hnone] at ev₁ ev₂
      exact runBranch ct rctx r₁ r₂ hd hnc (g₀.trans g₁) g₃
        ((of₁.mono g₀.slots).trans (of1.mono (g₀.trans (g₁.trans g₂)).slots))
        ((of₂.mono g₀.slots).trans (of2.mono (g₀.trans (g₁.trans g₂)).slots))
        ihDflt h₂ dfltTyped both.2 ⟨_, borrowDflt⟩
        ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
          fun _ m => by simp [syscallSites, m]⟩
        ev₁ ev₂
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [ct.inv₁.runOk.coreWidth, hn₁, hnone, mv]))
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [ct.inv₂.runOk.coreWidth, hn₂, hnone, mv]))
        hod hlowOk.2)
    (fun k arm mA mB armCode hfirst hat hlowA gA gB f1 f2 of1 of2 => by
      have ar := armAt_some hat; simp only [hfirst, ar.eval] at ev₁ ev₂
      obtain ⟨_, armTyped, same⟩ := casesTy_at armsTyped hat; obtain ⟨_, hoA⟩ := ctCheckArms_at hoa hat
      exact runBranch ct rctx r₁ r₂ hd hnc (g₀.trans (g₁.trans (g₂.trans gA))) gB
        ((of₁.mono g₀.slots).trans (of1.mono (g₀.trans (g₁.trans g₂)).slots))
        ((of₂.mono g₀.slots).trans (of2.mono (g₀.trans (g₁.trans g₂)).slots))
        (sameLeakArmsHyp_at ihArms hat) hlowA armTyped (fun t ht => both.1 t (same t ht))
        (borrowCases_at' borrowArms hat)
        ⟨fun _ m => by simp [callSites, ar.calls _ m], fun _ m => by simp [externSites, ar.externs _ m],
          fun _ m => by simp [syscallSites, ar.syscalls _ m]⟩
        ev₁ ev₂
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [ct.inv₁.runOk.coreWidth, hn₁, hfirst, ar.visit, mv]))
        (fun _ mv => by
          rw [Borrow.NoAlias.visits.eq_def]
          exact List.mem_cons_of_mem _ (by simp [ct.inv₂.runOk.coreWidth, hn₂, hfirst, ar.visit, mv]))
        hoA (ctLowerOkArms_at hlowOk.1 hat))
  exact ⟨href, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal r₁C r₂C slC slChain)⟩

private theorem enum_tag_payload {run : Run .w64} {scope : Lower.Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State 64} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} {payloads : TyList} {lin : Bool} {tag : Nat} {payload : Val}
    (hh : homeIn run scope path = some home) (hty : home.ty = .enum payloads lin)
    (get : st.get path = some (.enum tag payload)) :
    tag < 2 ^ Width.w64.bits ∧ Width.w64.bytes ≤ home.ty.size .w64 ∧
      fst.mem.readBytes home.addr Width.w64.bytes = Memory.natBytes tag Width.w64.bytes ∧
      ∃ pty pb, payloads.get? tag = some pty ∧ Ty.encodeIn .w64 (homeIn run scope) pty payload = some pb ∧
        Layout.payloadOffset .w64 (payloads.shapes .w64) + pb.length ≤ home.ty.size .w64 ∧
        fst.mem.readBytes (home.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb.length = pb ∧
        fst.mem.readable (home.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb.length = true := by
  obtain ⟨_, _, get', _, enc, read⟩ := inv.pathValue hh; rw [get, Option.some.injEq] at get'; subst get'
  have len := Ty.encodeIn_length .w64 _ _ _ _ enc; have readable := inv.homeReadable hh
  simp only [hty] at enc len readable; simp only [Ty.encodeIn] at enc
  split at enc; case isFalse => simp at enc
  next small =>
    obtain ⟨pb, hpb, rfl⟩ := Option.map_eq_some_iff.1 enc
    obtain ⟨pty, hget, penc⟩ := Option.bind_eq_some_iff.1 ((encodeAtIn_eq _ _ _).symm.trans hpb)
    have off := Layout.roundUp_ge Width.w64.bytes _ (Layout.maxAlign_pos (payloads.shapes .w64))
    simp only [Layout.enumBytes, Layout.payloadOffset, List.length_append, Memory.natBytes_length,
      Layout.zeros_length] at len off read
    have tagRead := readBytes_part (pre := []) (part := Memory.natBytes tag Width.w64.bytes)
      (post := Layout.zeros (Layout.payloadOffset .w64 (payloads.shapes .w64) - Width.w64.bytes) ++ pb ++
        Layout.zeros ((Layout.enumShape .w64 (payloads.shapes .w64)).size -
          Layout.payloadOffset .w64 (payloads.shapes .w64) - pb.length))
      (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    have payRead := readBytes_part
      (pre := Memory.natBytes tag Width.w64.bytes ++
        Layout.zeros (Layout.payloadOffset .w64 (payloads.shapes .w64) - Width.w64.bytes))
      (part := pb) (post := Layout.zeros ((Layout.enumShape .w64 (payloads.shapes .w64)).size -
        Layout.payloadOffset .w64 (payloads.shapes .w64) - pb.length))
      (by simpa [List.append_assoc, Nat.add_assoc, Layout.payloadOffset] using read)
    simp only [List.length_append, Memory.natBytes_length, Layout.zeros_length, List.length_nil,
      Nat.add_zero] at tagRead payRead
    exact ⟨small, by rw [hty]; omega, by simpa using tagRead, pty, pb, hget, penc,
      by rw [hty]; simp only [Layout.payloadOffset]; omega,
      by simpa [Layout.payloadOffset, show Width.w64.bytes + (Layout.roundUp Width.w64.bytes
        (Layout.maxAlign (payloads.shapes .w64)) - Width.w64.bytes) =
        Layout.roundUp Width.w64.bytes (Layout.maxAlign (payloads.shapes .w64)) by omega] using payRead,
      by simpa [Nat.add_sub_cancel' (Nat.le_refl _), Layout.payloadOffset, Nat.add_comm] using
        readable_within readable (start := Layout.roundUp Width.w64.bytes (Layout.maxAlign (payloads.shapes .w64)))
          (len := pb.length) (by omega)⟩

private theorem arms_sameLeak {scope : Lower.Scope} {payloads : TyList} {op : Flat.Operand}
    {payload : Src} {dest : Dest} {n : Nat} {P : Prop} :
    ∀ (arms : ExpList) (k : Nat) (m m' : Alloc) (code : Flat.Stmt) (fst₁ fst₂ : Flat.State 64),
      lowerArms scope payloads arms k op payload dest m = .ok (code, m') →
      ChainReady m fst₁ op [] n → ChainReady m fst₂ op [] n → k ≤ n → (armAt arms (n - k)).isSome →
      (∀ arm m₀ m₀' armCode, armAt arms (n - k) = some arm →
        lowerArms scope payloads (.cons arm .nil) n op payload dest m₀ = .ok (armCode, m₀') →
        Alloc.Grows m m₀ → Alloc.Grows m₀' m' → ∀ fst₁' fst₂', OnlyFresh m fst₁ fst₁' → OnlyFresh m fst₂ fst₂' →
          P ∧ SameLeak lctx₁ lctx₂ armCode fst₁' fst₂') →
      P ∧ SameLeak lctx₁ lctx₂ code fst₁ fst₂
  | .nil, _, _, _, _, _, _, lowered, _, _, _, _, _ => by simp [lowerArms] at lowered
  | .cons arm rest, k, m, m', code, fst₁, fst₂, lowered, r₁, r₂, le, hsome, armOk => by
    have whole := lowered; cases hk : payloads.get? k with
    | none => simp [lowerArms, hk, M.bind_ok] at lowered
    | some pty =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, armCode, a₁, armLow, rest'⟩ := by
        simpa only [lowerArms, hk, M.bind_ok, M.pure_ok] using lowered
      cases rest with
      | nil =>
        obtain rfl : n = k := by
          cases h : n - k <;> simp only [h, armAt, Option.isSome_none, Bool.false_eq_true] at hsome; omega
        exact armOk arm m m' code (by simp [armAt]) whole (Alloc.Grows.refl _) (Alloc.Grows.refl _)
          fst₁ fst₂ (OnlyFresh.refl _ _) (OnlyFresh.refl _ _)
      | cons arm' rest =>
        obtain ⟨⟨_, _⟩, _, ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, others, _, othersOk, rfl, rfl⟩ := by
          simpa only [testEq, M.bind_ok, freshSlot_ok, M.pure_ok] using rest'
        have single : lowerArms scope payloads (.cons arm .nil) k op payload dest m = .ok (armCode, a₁) := by
          simpa [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using armLow
        have gArm := lowerArms_grows _ _ _ _ _ _ _ _ _ _ single
        have gOthers := lowerArms_grows _ _ _ _ _ _ _ _ _ _ othersOk
        have grows₁ : Alloc.Grows m { a₁ with nextSlot := a₁.nextSlot + 1 } := gArm.trans (Alloc.Grows.bump a₁ 1)
        have fresh₁ := OnlyFresh.set (fst := fst₁) gArm.slots
        have fresh₂ := OnlyFresh.set (fst := fst₂) gArm.slots
        exact sameLeak_testEq_ite r₁.word r₂.word r₁.small (by have := r₁.small; omega)
          (fun same => by
            subst same
            exact armOk arm m a₁ armCode (by simp [armAt]) single (Alloc.Grows.refl _)
              ((Alloc.Grows.bump a₁ 1).trans gOthers) _ _ (fresh₁ _) (fresh₂ _))
          (fun same => arms_sameLeak (.cons arm' rest) (k + 1) _ _ others _ _ othersOk
            ⟨r₁.w_pos, by rw [(fresh₁ _).operand r₁.below, r₁.word],
              fun j h => Nat.lt_of_lt_of_le (r₁.below j h) grows₁.slots, r₁.small, by simp⟩
            ⟨r₂.w_pos, by rw [(fresh₂ _).operand r₂.below, r₂.word],
              fun j h => Nat.lt_of_lt_of_le (r₂.below j h) grows₁.slots, r₂.small, by simp⟩
            (by omega) (by rw [show n - k = n - (k + 1) + 1 by omega] at hsome; simpa [armAt] using hsome)
            (fun arm₀ m₀ m₀' code' hat hlow g₀ g₁ f1 f2 of1 of2 => armOk arm₀ m₀ m₀' code'
              (by rw [show n - k = n - (k + 1) + 1 by omega]; simpa [armAt] using hat) hlow
              (grows₁.trans g₀) g₁ f1 f2 ((fresh₁ _).trans (of1.mono grows₁.slots))
              ((fresh₂ _).trans (of2.mono grows₁.slots))))

private structure EnumAt (rn : Run .w64) (scope : Lower.Scope) (payloads : TyList) (lin : Bool)
    (pty : Ty) (path : Path) (a o : Nat) (payload : Val) (fst fstP : Flat.State Width.w64.bits) where
  eh : PathHome
  pb : List UInt8
  hh : homeIn rn scope path = some eh
  homeTy : eh.ty = .enum payloads lin
  penc : Ty.encodeIn .w64 (homeIn rn scope) pty payload = some pb
  payIn : Layout.payloadOffset .w64 (payloads.shapes .w64) + pb.length ≤ eh.ty.size .w64
  payRead : fst.mem.readBytes (eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb.length = pb
  payRd : fst.mem.readable (eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64)) pb.length = true
  addr : 0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = eh.addr

private theorem matchEnum_copy_payload {rn : Run .w64} {low : Lowered} {chk : Checked}
    {scrut : Core.Place} {arms : ExpList} {arm : Exp} {payloads : TyList} {lin : Bool} {pty : Ty}
    {path : Path} {payload : Val} {a o : Nat} {m₀ aHome aBind aBody : Alloc} {nv : Var} {hdH : Dest}
    {bindCode : Flat.Stmt} {st : Core.State} {fst fstP fstA fstH : Flat.State Width.w64.bits} {out : Core.Outcome}
    (r : OneRun rn low chk (.matchEnum scrut arms) st fst out) (nvTy : nv.ty = pty)
    (gM₀ : Alloc.Grows low.before m₀) (gHome : Alloc.Grows m₀ aHome)
    (gBind : Alloc.Grows aHome aBind) (gBody : Alloc.Grows aBind aBody)
    (fitsAll : aBody.dataMax ≤ rn.dataBytes) (workAll : aBody.work ≤ rn.work)
    (ha_m0 : a < m₀.nextSlot) (invA : Inv rn low.scope m₀ st.tick fstA)
    (lh : LetHome rn low.scope m₀ aHome nv hdH fstH) (ofH : OnlyFresh m₀ fstA fstH)
    (freshA : OnlyFresh low.before { fst with cost := fst.cost + 1 } fstA)
    (ea : EnumAt rn low.scope payloads lin pty path a o payload fst fstP)
    (aEq : fstH.frame.slots a = fstP.frame.slots a)
    (bindOk : copy .w64 pty (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) hdH aHome =
      .ok (bindCode, aBind))
    (hv : ∀ x ∈ Borrow.NoAlias.visits rn.core arm (st.tick.push payload),
      x ∈ Borrow.NoAlias.visits rn.core (.matchEnum scrut arms) st) :
    ∃ (fstB : Flat.State 64), Reaches rn.flat bindCode fstH fstB ∧
      Inv rn (low.scope.push nv) aBind (st.tick.push payload) fstB ∧
      Keeps rn low.scope low.before none .none fst fstB := by
  let readyH : StoreReady rn low.scope aHome st.tick fstH pty hdH :=
    ⟨(ofH.inv invA).realloc (invA.allocated.grow gHome), nvTy ▸ lh.dest,
      Nat.le_trans (gBind.trans gBody).size fitsAll⟩
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← ea.homeTy]
    have := Layout.roundUp_ge Width.w64.bytes (Layout.maxAlign (payloads.shapes .w64))
      (Layout.maxAlign_pos _)
    have := ea.payIn; simp only [Layout.payloadOffset] at this; have : Width.w64.bytes = 8 := rfl; omega
  have srcAt : (fstH.frame.slots a).toNat + (o + Layout.payloadOffset .w64 (payloads.shapes .w64)) =
      ea.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64) := by rw [aEq, ← ea.addr hpos]; omega
  obtain ⟨fstB, ch, hch, reachB, stored⟩ := copy_stored (ctx := rn.flat) (fst := fstH) (v := payload) (ty := pty)
    (src := .mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) (dest := hdH)
    ⟨Nat.le_refl _, ⟨ea.pb, ea.penc,
        fun _ => by rw [srcAt]; have := (invA.pathValue ea.hh).1; have := ea.payIn; omega,
        by rw [srcAt, ofH.mem, freshA.mem]; exact ea.payRd,
        by rw [srcAt, ofH.mem, freshA.mem]; exact ea.payRead⟩,
      fun n hn => by
        simp only [srcSlots, List.mem_singleton] at hn; subst hn
        exact Nat.lt_of_lt_of_le ha_m0 gHome.slots,
      (nvTy ▸ lh.dest).reads, (nvTy ▸ lh.dest).fits,
      fun _ _ h pos => by subst h; exact DestOk.room readyH pos,
      ⟨nofun, nofun, fun _ _ _ ha hhd heq => by
        cases ha; subst heq; have := lh.slotsAbove a (by simp [destSlots, hhd]); omega⟩,
      fun _ _ _ _ hs hd' => by
        cases hs; subst hd'; rw [srcAt]
        have := Ty.encodeIn_length .w64 _ _ _ _ ea.penc; have := ea.payIn
        have := lh.dest.freshApart ea.hh (y := ea.eh.addr + Layout.payloadOffset .w64 (payloads.shapes .w64))
          ⟨by omega, by rw [nvTy]; omega⟩; rw [nvTy] at this; omega⟩ bindOk
  have unitImp : pty = .unit → payload = .unit := fun h => by
    subst h; have := ea.penc
    cases payload <;> simp only [Ty.encodeIn, Option.some.injEq, reduceCtorEq] at this; rfl
  obtain ⟨kB, invB, holdsB⟩ := stored_fresh readyH stored
  have fh := (lh.fresh aBind gBind (Nat.le_trans gBody.size fitsAll)).mono gM₀
  have kB' : Keeps rn low.scope aHome (some pty) hdH fstH { fstB with cost := fstB.cost + ch } :=
    ⟨kB.slots, kB.bytes⟩
  exact ⟨{ fstB with cost := fstB.cost + ch }, reachB,
    ((invB.realloc r.before.inv.allocated).withCost (cost := fstB.cost + ch) (by
      simpa [stored.cost, ofH.cost, freshA.cost, Core.State.tick] using charge_le r.before.inv.cost
        (show ch ≤ rn.work by have := gBody.work; omega))).push
      (nv := nv) fh (lh.holds _ _ payload (kB.reads (nvTy ▸ lh.dest)) (nvTy ▸ unitImp)
        (fun cell hc => holdsB cell (nvTy ▸ hc)))
      ((Bool.and_eq_true _ _).mp (r.before.sound _ (hv _ (visits_self _ _ _))).1).1,
    (Keeps.tick.then (freshA.trans (ofH.mono gM₀.slots)).keeps).then
      (Keeps.fromFresh kB' (gM₀.trans gHome) (fun n hn => Nat.le_trans gM₀.slots (lh.slotsAbove n hn))
        fun _ cell ht hc s hs pos => by
          cases ht; have := lh.bytesAbove cell (by simpa [nvTy, destCell] using hc) s hs pos
          have := gM₀.top; omega)⟩

private theorem matchEnum_arm_sameLeak {scrut : Core.Place} {arms : ExpList} {arm : Exp}
    {payloads : TyList} {lin : Bool} {pty : Ty} {path : Path}
    {tag a o : Nat} {payload : Val} {m₁ m₀ m₀' : Alloc} {armCode : Flat.Stmt} {op : Flat.Operand}
    {fstP₁ fstP₂ fstL₁ fstL₂ fstA₁ fstA₂ : Flat.State 64} {outArm₁ outArm₂ : Core.Outcome}
    {pl : PlaceLabel} {oa : Out} {brRes}
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells low.scope low.before st₁ st₂ fst₁ fst₂)
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.matchEnum scrut arms))
    (r₁ : OneRun run₁ low chk (.matchEnum scrut arms) st₁ fst₁ outArm₁.pop)
    (r₂ : OneRun run₂ low chk (.matchEnum scrut arms) st₂ fst₂ outArm₂.pop)
    (hd : DestAgree low.before low.dest fst₁ fst₂) (hnc : DestNotCell run₁ run₂ low.scope low.dest)
    (ihArm : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arm)
    (hpl : placeLabel cells scrut = .ok pl)
    (hres₁ : scrut.resolve .w64 st₁ = some path) (hres₂ : scrut.resolve .w64 st₂ = some path)
    (hget₁ : st₁.get path = some (.enum tag payload)) (hget₂ : st₂.get path = some (.enum tag payload))
    (hat : armAt arms tag = some arm) (hk : payloads.get? tag = some pty)
    (evalA₁ : arm.eval run₁.core (st₁.tick.push payload) = some outArm₁)
    (evalA₂ : arm.eval run₂.core (st₂.tick.push payload) = some outArm₂)
    (armsTyOk : Check.armsTy chk.ctx payloads arms = .ok chk.ty)
    (borrowedArms : Borrow.borrowArms chk.ctx chk.loans chk.liveAfter payloads arms = .ok brRes)
    (hoa : LabelCheck.ctCheckArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms = .ok oa)
    (hlowOk : ctLowerOkArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms = true)
    (lowA : lowerArms low.scope payloads (.cons arm .nil) tag op
      (.mem a (o + Layout.payloadOffset .w64 (payloads.shapes .w64))) low.dest m₀ = .ok (armCode, m₀'))
    (gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 })
    (g₀ : Alloc.Grows { m₁ with nextSlot := m₁.nextSlot + 1 } m₀) (g₁' : Alloc.Grows m₀' low.after)
    (aBelow : a < m₁.nextSlot) (hmemP : fstP₁.frame.slots a = fstP₂.frame.slots a)
    (freshL₁ : OnlyFresh low.before { fst₁ with cost := fst₁.cost + 1 } fstL₁)
    (freshL₂ : OnlyFresh low.before { fst₂ with cost := fst₂.cost + 1 } fstL₂)
    (freshT₁ : OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₁ fstA₁)
    (freshT₂ : OnlyFresh { m₁ with nextSlot := m₁.nextSlot + 1 } fstL₂ fstA₂)
    (hl1 : fstL₁.frame.slots a = fstP₁.frame.slots a) (hl2 : fstL₂.frame.slots a = fstP₂.frame.slots a)
    (ea₁ : EnumAt run₁ low.scope payloads lin pty path a o payload fst₁ fstP₁)
    (ea₂ : EnumAt run₂ low.scope payloads lin pty path a o payload fst₂ fstP₂) :
    RefAgree cells outArm₁.state.pop outArm₂.state.pop ∧ SameLeak lctx₁ lctx₂ armCode fstA₁ fstA₂ := by
  have hsw := ct.inv₁.scopeWidth; have ar := armAt_some hat
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, withinOk, rfl, rfl⟩ := by
    simpa only [lowerArms_cons, hk, M.bind_ok, M.pure_ok] using lowA
  obtain ⟨_, inner, rfl⟩ := withinScope_ok withinOk
  obtain ⟨vhome, _, homeOk, ⟨_, hdH⟩, aHome, destOk, _, aBind, bindOk, bodyCode, aBody, bodyOk, codeEq, rfl⟩ := by
    simpa only [M.bind_ok, M.pure_ok] using inner
  let nv : Var := ⟨pty, vhome, false⟩; have gM₀ := gM.trans g₀
  have gHome := (grows_homeFor _ _ _ _ _ _ homeOk).trans (grows_homeDest _ _ _ _ _ _ destOk)
  have gBind := grows_copy _ _ _ _ _ _ _ bindOk; have gBody := lowerExp_grows _ _ _ _ _ _ bodyOk
  have freshA₁ := freshL₁.trans (freshT₁.mono gM.slots); have freshA₂ := freshL₂.trans (freshT₂.mono gM.slots)
  have ctA := ct.tick.ofFresh gM₀ freshA₁ freshA₂
  obtain ⟨fstH₁, fstH₂, r₁H, r₂H, slH, ofH₁, ofH₂, lh₁, lh₂, hdHome, _⟩ := homeShape_sameLeak ctA (nv := nv)
    (homeShape homeOk destOk) (Nat.le_trans (gBind.trans gBody).size (Nat.le_trans g₁'.size r₁.before.fits))
    (Nat.le_trans (gBind.trans gBody).size (Nat.le_trans g₁'.size r₂.before.fits))
  have ha_m1 : a < ({ m₁ with nextSlot := m₁.nextSlot + 1 } : Alloc).nextSlot :=
    Nat.lt_of_lt_of_le aBelow (Nat.le_succ _)
  have ha_m0 : a < m₀.nextSlot := Nat.lt_of_lt_of_le ha_m1 g₀.slots
  have aEq₁ : fstH₁.frame.slots a = fstP₁.frame.slots a := by rw [ofH₁.slots a ha_m0, freshT₁.slots a ha_m1, hl1]
  have aEq₂ : fstH₂.frame.slots a = fstP₂.frame.slots a := by rw [ofH₂.slots a ha_m0, freshT₂.slots a ha_m1, hl2]
  have hdaH := ofH₁.dataAddr.trans (ctA.dataAddrEq.trans ofH₂.dataAddr.symm)
  have hbind_sf := safe_copy (pub := (SlotSet.ofSlot a).or (.ofDest hdH))
    (fun k hk => hk.elim (· ▸ Nat.lt_of_lt_of_le ha_m0 gHome.slots) (hdHome.bounded k))
    (fun _ _ hs => by cases hs; simp) (fun _ _ hdp => by subst hdp; simp)
    (fun _ _ g hs hdp => by obtain ⟨h1, _⟩ := Src.mem.inj hs; rw [← h1]; cases hdp
                            have := lh₁.slotsAbove g (by simp [destSlots]); omega) (hsw ▸ bindOk)
  obtain ⟨_, typedArm, same⟩ := armsTy_at armsTyOk hat hk
  obtain ⟨_, borrowArm⟩ := borrowArms_at' borrowedArms hat hk; obtain ⟨_, hoArm⟩ := ctCheckArms_at hoa hat
  have swArm : SitesWithin arm (.matchEnum scrut arms) :=
    ⟨fun _ m => by simpa [callSites] using ar.calls _ m, fun _ m => by simpa [externSites] using ar.externs _ m,
      fun _ m => by simpa [syscallSites] using ar.syscalls _ m⟩
  have hv : ∀ {run : Run .w64} {st : Core.State}, scrut.resolve .w64 st = some path →
      st.get path = some (.enum tag payload) → run.core.width = .w64 →
      ∀ v ∈ Borrow.NoAlias.visits run.core arm (st.tick.push payload),
        v ∈ Borrow.NoAlias.visits run.core (.matchEnum scrut arms) st := fun hres hget hw _ mv => by
    rw [Borrow.NoAlias.visits.eq_def]; exact List.mem_cons_of_mem _ (by simp [hw, hres, hget, ar.visit, mv])
  obtain ⟨_, reachB₁, invPush₁, keepsR₁⟩ := matchEnum_copy_payload r₁ rfl gM₀ gHome gBind gBody
    (Nat.le_trans g₁'.size r₁.before.fits) (Nat.le_trans g₁'.work r₁.before.workFits) ha_m0
    ctA.inv₁ lh₁ ofH₁ freshA₁ ea₁ aEq₁ (hsw ▸ bindOk) (hv hres₁ hget₁ ct.inv₁.runOk.coreWidth)
  obtain ⟨_, reachB₂, invPush₂, keepsR₂⟩ := matchEnum_copy_payload r₂ rfl gM₀ gHome gBind gBody
    (Nat.le_trans g₁'.size r₂.before.fits) (Nat.le_trans g₁'.work r₂.before.workFits) ha_m0
    ctA.inv₂ lh₂ ofH₂ freshA₂ ea₂ aEq₂ (hsw ▸ bindOk) (hv hres₂ hget₂ ct.inv₂.runOk.coreWidth)
  have hrf : Borrow.NoAlias.refFree payload = true := by
    simpa [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] using
      ct.rel.holds₁.get_free (ct.rel.holds₁.resolve hpl hres₁) hget₁
  have fh₁ := (lh₁.fresh aBind gBind (Nat.le_trans gBody.size (Nat.le_trans g₁'.size r₁.before.fits))).mono gM₀
  have fh₂ := (lh₂.fresh aBind gBind (Nat.le_trans gBody.size (Nat.le_trans g₁'.size r₂.before.fits))).mono gM₀
  obtain ⟨hrefArm, slBody⟩ := ihArm (low := ⟨low.scope.push nv, low.dest, aBind, aBody, bodyCode⟩)
    (ct.update invPush₁ invPush₂
      (LabelSound.Rel.push_free (tree := .leaf false) ct.rel.tick hrf hrf (ValAgree.refl (.leaf false) _))
      (fun idx c hc href => by
        cases idx with | zero => simp at hc; subst hc; simp at href | succ k => exact ct.refAgree k c hc href))
    (rctx.sub fun s sg hm => swArm.1 (s, sg) hm)
    (pushVar_oneRun r₁ fh₁ keepsR₁ invPush₁ (r₁.before.agrees.push nv.ty nv.home (by simp))
      (Nat.le_trans g₁'.size r₁.before.fits) (Nat.le_trans g₁'.work r₁.before.workFits)
      bodyOk typedArm same ⟨_, borrowArm⟩ swArm evalA₁ (hv hres₁ hget₁ ct.inv₁.runOk.coreWidth))
    (pushVar_oneRun r₂ fh₂ keepsR₂ invPush₂ (r₂.before.agrees.push nv.ty nv.home (by simp))
      (Nat.le_trans g₁'.size r₂.before.fits) (Nat.le_trans g₁'.work r₂.before.workFits)
      bodyOk typedArm same ⟨_, borrowArm⟩ swArm evalA₂ (hv hres₂ hget₂ ct.inv₂.runOk.coreWidth))
    hoArm (ctLowerOkArms_at hlowOk hat)
    (destAgree_of_keeps hd hnc fh₁.grows keepsR₁ keepsR₂ (by simp [destWrites]))
    (destNotCell_push hd hnc fh₁ fh₂)
  exact ⟨hrefArm.pop, by
    rw [← codeEq]; simp only [seqs]
    exact SameLeak.seq_normal r₁H r₂H slH (SameLeak.seq_normal (ct.ctx₁ ▸ reachB₁) (ct.ctx₂ ▸ reachB₂)
      (SafeFlatBr.reaches hbind_sf ((FrameAgree.ofSlot hdaH (by rw [aEq₁, aEq₂]; exact hmemP)).or
        (hdHome.frameAgree hdaH)) (ct.ctx₁ ▸ reachB₁) (ct.ctx₂ ▸ reachB₂)).1 slBody)⟩

private theorem matchEnum_load_tag {rn : Run .w64} {scope : Lower.Scope} {alloc : Alloc}
    {st : Core.State} {fst fstP : Flat.State Width.w64.bits} {path : Path} {eh : PathHome}
    {payloads : TyList} {lin : Bool} {dst a o tag : Nat} {tagW : Flat.Width}
    (inv : Inv rn scope alloc st.tick { fst with cost := fst.cost + 1 })
    (hh : homeIn rn scope path = some eh) (hty : eh.ty = .enum payloads lin)
    (tagBytes : tagW.bytes = Width.w64.bytes) (small : tag < 2 ^ Width.w64.bits)
    (sge : Width.w64.bytes ≤ eh.ty.size .w64)
    (tr : fst.mem.readBytes eh.addr Width.w64.bytes = Memory.natBytes tag Width.w64.bytes)
    (ad : 0 < (Ty.enum payloads lin).size .w64 → (fstP.frame.slots a).toNat + o = eh.addr)
    (fr : OnlyFresh alloc { fst with cost := fst.cost + 1 } fstP) :
    Reaches rn.flat (.load dst tagW (.slot a) o) fstP
      { fstP with frame := fstP.frame.set dst (BitVec.ofNat Width.w64.bits tag) } := by
  have hpos : 0 < (Ty.enum payloads lin).size .w64 := by
    rw [← hty]; have : Width.w64.bytes = 8 := rfl; omega
  have r := Reaches.load (ctx := rn.flat) (st := fstP) (dst := dst) (width := tagW)
    (base := .slot a) (offset := o)
    (by
      rw [Operand.eval_slot, effectiveAddr_of_fits (size := Width.w64.bytes) (by decide)
        (by have := (inv.pathValue hh).1; have : Width.w64.bits = 64 := rfl; rw [ad hpos]; omega),
        ad hpos])
    (by
      rw [tagBytes, fr.mem]
      simpa using readable_within (inv.homeReadable hh) (start := 0) (len := Width.w64.bytes) sge)
  rwa [show BitVec.ofNat Width.w64.bits (fstP.mem.readNat eh.addr tagW.bytes) =
      BitVec.ofNat Width.w64.bits tag by
    rw [readNat_eq_bytesToNat, tagBytes, fr.mem, tr, Layout.bytesToNat_natBytes,
      Width.pow_bytes, Nat.mod_eq_of_lt small]] at r

private theorem matchEnum_sameLeak {scrut : Core.Place} {arms : ExpList}
    (ihArms : SameLeakArmsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arms) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.matchEnum scrut arms) := by
  intro retTree cells _ low chk st₁ st₂ _ _ _ _ ct rctx r₁ r₂ hchk hlowOk hd hnc
  have hsw := ct.inv₁.scopeWidth
  obtain ⟨r, m₁, rOk, rest⟩ := by simpa only [lowerExp_matchEnum, M.bind_ok] using r₁.before.lowered
  obtain ⟨_, typedP, armsTyOk⟩ := by simpa only [Check.typeOf, except_bind_ok] using r₁.before.typed
  obtain ⟨_, hb⟩ := r₁.before.borrowed
  obtain ⟨_, -, _, typedP', borrowedArms⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using hb
  rw [typedP', Except.ok.injEq] at typedP; subst typedP
  obtain ⟨pl, hpl, hsec, hpi, oa, hoa⟩ : ∃ pl, placeLabel cells scrut = .ok pl ∧ pl.tree.isSecret = false ∧
      pl.index = false ∧ ∃ oa,
        LabelCheck.ctCheckArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms = .ok oa := by
    obtain ⟨pl, hpl, hchk⟩ := bind_eq_ok (by simpa only [LabelCheck.ctCheck] using hchk)
    split at hchk; · simp [LabelCheck.refuse] at hchk
    rename_i hns; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
    cases hca : LabelCheck.ctCheckArms ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false arms with
    | ok oa => exact ⟨pl, hpl, hns.1, hns.2, oa, rfl⟩
    | error e => cases e with
      | refuse _ => simp [hca, unbind, bind, Except.bind] at hchk
      | raise idx _ _ => cases idx <;> simp [hca, unbind, bind, Except.bind, LabelCheck.refuse] at hchk
  simp only [ctLowerOk] at hlowOk
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hres₁ : scrut.resolve .w64 st₁ with | none => simp [hres₁] at ev₁ | some path =>
  have hres₂ : scrut.resolve .w64 st₂ = some path := by
    rw [← Rel.resolve_eq ct.rel hpl (LabelTree.not_allSecret_of_not_isSecret hsec) hpi, hres₁]
  cases hget₁ : st₁.get path with | none => simp [hres₁, hget₁] at ev₁ | some v₁ =>
  cases v₁ <;> simp only [hres₁, hget₁, reduceCtorEq, Option.map_eq_some_iff] at ev₁
  rename_i tag payload; obtain ⟨outArm₁, evalArms₁, rfl⟩ := ev₁
  have hget₂ : st₂.get path = some (.enum tag payload) := by
    have ⟨_, lt, htc, tref, htr⟩ := ct.rel.holds₁.resolve hpl hres₁
    have hgt₁ := LabelSound.get_eq (st := st₁) (by rw [ct.rel.holds₁.length]; exact lt)
    have hgt₂ := LabelSound.get_eq (st := st₂) (by rw [ct.rel.holds₂.length]; exact lt)
    rw [ct.rel.holds₁.length] at hgt₁; rw [ct.rel.holds₂.length] at hgt₂; rw [hgt₁] at hget₁; rw [hgt₂]
    cases hc₁ : st₁.cells[cells.length - 1 - path.root]? with | none => simp [hc₁] at hget₁ | some c₁ =>
    cases hc₂ : st₂.cells[cells.length - 1 - path.root]? with
    | none => have := ct.rel.holds₂.length; exact absurd (List.getElem?_eq_none_iff.1 hc₂) (by omega)
    | some c₂ =>
      simp only [hc₁, Option.bind_some] at hget₁; simp only [Option.bind_some]
      rw [← ValAgree.get_eq_of_not_isSecret ((ct.rel.same _ _ htc).2 tref c₁ c₂ hc₁ hc₂)
        (htr.symm ▸ hsec), hget₁]
  simp only [hres₂, hget₂, Option.map_eq_some_iff] at ev₂; obtain ⟨outArm₂, evalArms₂, rfl⟩ := ev₂
  obtain ⟨arm, hat, evalA₁⟩ := evalArm_some evalArms₁; have ar := armAt_some hat
  have evalA₂ : arm.eval run₂.core (st₂.tick.push payload) = some outArm₂ := by rwa [← ar.eval]
  obtain ⟨_, fstP₁, fstP₂, pf₁, pf₂, slP, hmemP⟩ := resolvePlace_sameLeak ct.tick r₁.before.agrees scrut rOk
    typedP' (viewPlace_of_placeLabel' hpl) hpi ((Core.Place.resolve_addSteps .w64 st₁ 1 scrut).trans hres₁)
  have hrty := resolvePlace_ty r₁.before.agrees scrut rOk typedP'; have g₁ := grows_resolvePlace _ _ _ _ _ rOk
  rcases r with ⟨_, loc, rty⟩; simp only at hrty rest pf₁ pf₂ hmemP armsTyOk borrowedArms; subst hrty
  cases rty with
  | enum payloads lin => cases loc with
    | mem a o =>
      obtain ⟨_, _, ⟨rfl, rfl⟩, tagW, _, tagOk, chain, _, chainOk, hcode, rfl⟩ := by
        simpa only [M.bind_ok, freshSlot_ok, M.pure_ok] using rest
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk; rw [hsw] at chainOk tagBytes
      obtain ⟨eh₁, hh₁, homeTy₁, addr₁, -, -⟩ := pf₁.at_; obtain ⟨eh₂, hh₂, homeTy₂, addr₂, -, -⟩ := pf₂.at_
      obtain ⟨small, sizeGe₁, tagRead₁, pty, pb₁, hk, penc₁, payIn₁, payRead₁, payRd₁⟩ :=
        enum_tag_payload ct.inv₁.tick hh₁ homeTy₁ hget₁
      obtain ⟨_, sizeGe₂, tagRead₂, _, pb₂, hk₂, penc₂, payIn₂, payRead₂, payRd₂⟩ :=
        enum_tag_payload ct.inv₂.tick hh₂ homeTy₂ hget₂
      rw [hk, Option.some.injEq] at hk₂; subst hk₂
      have aBelow : a < m₁.nextSlot := (pf₁.below a (by simp [locSlots])).1
      let fstL₁ : Flat.State 64 := { fstP₁ with frame := fstP₁.frame.set m₁.nextSlot (BitVec.ofNat 64 tag) }
      let fstL₂ : Flat.State 64 := { fstP₂ with frame := fstP₂.frame.set m₁.nextSlot (BitVec.ofNat 64 tag) }
      have r₁L : Reaches lctx₁.ctx (.load m₁.nextSlot tagW (.slot a) o) fstP₁ fstL₁ :=
        ct.ctx₁ ▸ matchEnum_load_tag ct.inv₁.tick hh₁ homeTy₁ tagBytes small sizeGe₁ tagRead₁ addr₁ pf₁.fresh
      have r₂L : Reaches lctx₂.ctx (.load m₁.nextSlot tagW (.slot a) o) fstP₂ fstL₂ :=
        ct.ctx₂ ▸ matchEnum_load_tag ct.inv₂.tick hh₂ homeTy₂ tagBytes small sizeGe₂ tagRead₂ addr₂ pf₂.fresh
      have slL := (SafeFlatBr.reaches (SafeFlatBr.load (pub := .ofSlot a) (brs := noBr) (by simp))
        (FrameAgree.ofSlot (pf₁.fresh.dataAddr.trans (ct.dataAddrEq.trans pf₂.fresh.dataAddr.symm))
          (hmemP a o rfl)) r₁L r₂L).1
      have gM : Alloc.Grows low.before { m₁ with nextSlot := m₁.nextSlot + 1 } := g₁.trans (Alloc.Grows.bump _ 1)
      have mkCR : ∀ fstL : Flat.State 64, fstL.frame.slots m₁.nextSlot = BitVec.ofNat 64 tag →
          ChainReady { m₁ with nextSlot := m₁.nextSlot + 1 } fstL (.slot m₁.nextSlot) [] tag :=
        fun _ hs => ⟨by decide, by simp [hs], by rintro _ ⟨⟩; dsimp only; omega, small, by simp⟩
      obtain ⟨href, slChain⟩ := arms_sameLeak (P := RefAgree cells outArm₁.state.pop outArm₂.state.pop)
        arms 0 _ low.after chain fstL₁ fstL₂ chainOk
        (mkCR fstL₁ (by simp [fstL₁, Flat.Frame.set])) (mkCR fstL₂ (by simp [fstL₂, Flat.Frame.set]))
        (Nat.zero_le _) (by simp [hat])
        (fun arm₀ m₀ _ _ hat₀ lowA g₀ g₁' fstA₁ fstA₂ freshT₁ freshT₂ => by
          simp only [Nat.sub_zero, hat, Option.some.injEq] at hat₀; subst hat₀
          exact matchEnum_arm_sameLeak ct rctx r₁ r₂ hd hnc (sameLeakArmsHyp_at ihArms hat)
            hpl hres₁ hres₂ hget₁ hget₂ hat hk evalA₁ evalA₂ armsTyOk borrowedArms hoa hlowOk lowA
            gM g₀ g₁' aBelow (hmemP a o rfl)
            (pf₁.fresh.trans (OnlyFresh.set g₁.slots (BitVec.ofNat 64 tag)))
            (pf₂.fresh.trans (OnlyFresh.set g₁.slots (BitVec.ofNat 64 tag))) freshT₁ freshT₂
            (by simp [Nat.ne_of_lt aBelow]) (by simp [Nat.ne_of_lt aBelow])
            ⟨eh₁, pb₁, hh₁, homeTy₁, penc₁, payIn₁, payRead₁, payRd₁, addr₁⟩
            ⟨eh₂, pb₂, hh₂, homeTy₂, penc₂, payIn₂, payRead₂, payRd₂, addr₂⟩)
      exact ⟨href, by rw [← hcode]; exact SameLeak.tick_seq (SameLeak.seq_normal (ct.ctx₁ ▸ pf₁.reach)
        (ct.ctx₂ ▸ pf₂.reach) slP (SameLeak.seq_normal r₁L r₂L slL slChain))⟩
    | _ => exact (M.refuse_ok.1 rest).elim
  | _ => cases loc <;> exact (M.refuse_ok.1 rest).elim

/-! ## `LoopRun`-free `loop` proof -/

private theorem loop_counter_enter {run : Run .w64} {scope : Lower.Scope} {low : Lowered}
    {c : LoopCode} {ty : Scalar} {lo hi : Atom} {body : Exp} {i upper : Nat}
    {st : Core.State} {fst : Flat.State 64}
    (codeOk : c.Ok scope ty lo hi body low) (fits : low.after.dataMax ≤ run.dataBytes)
    (hsw : scope.width = .w64) (notI32 : ty ≠ .i32) (cSize : ty.size .w64 = 2 ^ 64)
    (inv : Inv run scope low.before st fst)
    (hcnt : fst.frame.slots c.counter = BitVec.ofNat 64 i)
    (hbnd : fst.frame.slots c.bound = BitVec.ofNat 64 upper) (hsmall : i < 2 ^ 64)
    (down : Borrow.NoAlias.pointsDown (st.push (.scalar ty i)) = true) :
    FreshHome run c.afterHi c.inBody (c.counterVar ty) ∧
    ∃ fstS, Reaches run.flat c.store { fst with frame := fst.frame.set c.test 1 } fstS ∧
      Inv run (c.bodyScope scope ty) c.inBody (st.push (.scalar ty i)) fstS ∧
      fstS.frame.slots c.counter = BitVec.ofNat 64 i ∧
      fstS.frame.slots c.bound = BitVec.ofNat 64 upper := by
  have gHi := (grows_atomOperand _ _ _ _ _ codeOk.lo).trans (grows_atomOperand _ _ _ _ _ codeOk.hi)
  have gBody := lowerExp_grows _ _ _ _ _ _ codeOk.body
  have home := codeOk.home; rw [codeOk.after] at fits
  have fh : FreshHome run c.afterHi c.inBody (c.counterVar ty) := by
    unfold CounterHome at home
    refine ⟨(Alloc.Grows.bump c.afterHi 3).trans codeOk.home.grows, Nat.le_trans gBody.size fits,
      fun n hn => ?_, fun off' h => ?_⟩ <;> split at home
    · obtain ⟨_, _, _, _, _, rfl, _, _, homeEq, _⟩ := home
      simp [varCell, LoopCode.counterVar, homeEq, Cell.slots] at hn
    · obtain ⟨homeEq, -, inBody⟩ := home
      simp only [varCell, LoopCode.counterVar, homeEq, not_isWide_w64, Bool.false_eq_true, ↓reduceIte,
        Cell.slots, List.mem_singleton] at hn
      subst hn; rw [inBody]; exact ⟨Nat.le_refl _, by simp [LoopCode.afterSlots]⟩
    · obtain ⟨_, _, _, _, alloc, rfl, inBody, _, homeEq, _⟩ := home
      obtain ⟨le, top, -⟩ := allocData_ok alloc
      simp only [LoopCode.counterVar, homeEq, Home.frame.injEq, LoopCode.afterSlots] at h le top
      subst h; rw [inBody]; exact ⟨le, by rw [top, hsw]; exact Nat.le_refl _⟩
    · obtain ⟨homeEq, -⟩ := home; simp only [LoopCode.counterVar, homeEq] at h; cases h
  refine ⟨fh, ?_⟩
  have htest_ge : low.before.nextSlot ≤ c.test := by
    have := gHi.slots; show _ ≤ c.afterHi.nextSlot + 2; omega
  have invT := ((OnlyFresh.set htest_ge (1 : Word 64)).inv inv).realloc (inv.allocated.grow gHi)
  unfold CounterHome at home; split at home
  · obtain ⟨off, a, _, w, alloc, rfl, _, wBytes, homeEq, storeEq⟩ := home
    obtain ⟨offLe, -, tSlot⟩ := allocData_ok alloc
    have vc : varCell .w64 run.dataAddr (c.counterVar ty) = ⟨.scalar ty, .mem (run.dataAddr + off), false⟩ := by
      simp [varCell, LoopCode.counterVar, homeEq]
    obtain ⟨apart, -, ends, -, writable, free⟩ := fh.span invT
      (s := ⟨run.dataAddr + off, (Ty.scalar ty).size .w64, false⟩) (by rw [vc]; rfl)
    have ends : run.dataAddr + off + ty.bytes .w64 ≤ 2 ^ 64 := ends
    have pos : 0 < ty.bytes .w64 := by cases ty <;> decide
    rw [hsw] at wBytes; have tEq : a.nextSlot = c.afterHi.nextSlot + 3 := by rw [tSlot]; rfl
    let bytes := Memory.natBytes i (ty.bytes .w64)
    let addr : BitVec Width.w64.bits := BitVec.ofNat Width.w64.bits ((fst.frame.set c.test 1).dataAddr + off)
    let fstF : Flat.State Width.w64.bits := { fst with frame := (fst.frame.set c.test 1).set a.nextSlot addr }
    have counterF : fstF.frame.slots c.counter = BitVec.ofNat Width.w64.bits i := by
      simp [fstF, Flat.Frame.set, tEq, hcnt]; rfl
    have boundF : fstF.frame.slots c.bound = BitVec.ofNat Width.w64.bits upper := by
      simp [fstF, Flat.Frame.set, tEq, hbnd]; rfl
    have hlt64 : run.dataAddr + off < 2 ^ Width.w64.bits := by rw [show Width.w64.bits = 64 from rfl]; omega
    have reachStore := Reaches.store (ctx := run.flat) (st := fstF) (width := w) (base := .slot a.nextSlot)
      (offset := 0) (addr := run.dataAddr + off) (src := .slot c.counter)
      (effectiveAddr_ofNat (base := run.dataAddr + off) (by omega)
        (by simp [fstF, addr, Flat.Operand.eval, Flat.Frame.set, inv.dataAddr, Nat.mod_eq_of_lt hlt64]))
      (wBytes ▸ writable)
    simp only [Memory.writeNat, Flat.Operand.eval, counterF, wBytes, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2 ^ Width.w64.bits from hsmall)] at reachStore
    have := gHi.top; have := gHi.slots; simp only [LoopCode.afterSlots] at offLe
    have invS := ((OnlyFresh.set (fst := { fst with frame := fst.frame.set c.test 1 }) (alloc := c.afterHi)
      (show c.afterHi.nextSlot ≤ a.nextSlot by omega) addr).inv invT).writeApart
      (data := bytes) (addr := run.dataAddr + off)
      (fun c' hc s hs => by
        rw [Span.disjoint_comm]; simp only [bytes, Memory.natBytes_length]; exact apart c' hc s hs)
      (fun x lo hi => .inl (free x (by
        simp only [bytes, Memory.natBytes_length] at hi
        simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨lo, hi⟩)))
    have holds : Holds .w64 (homeIn run scope) { fstF with mem := fst.mem.writeBytes (run.dataAddr + off) bytes }
        (varCell .w64 run.dataAddr (c.counterVar ty)) (.scalar ty i) := by
      rw [vc]
      exact ⟨bytes, by simp [bytes, Ty.encodeIn, Ty.encode, cSize, hsmall],
        readBytes_writeBytes_self fst.mem _ bytes⟩
    exact ⟨_, storeEq ▸ Reaches.seq (Reaches.frameAddr _ a.nextSlot off) reachStore,
      (invS.push fh holds down).withLoop true, counterF, boundF⟩
  · obtain ⟨homeEq, storeEq, -⟩ := home
    have hle : ty.bytes .w64 ≤ Width.w64.bytes := by have := codeOk.notWide; rw [hsw] at this; omega
    have holds : Holds .w64 (homeIn run scope) { fst with frame := fst.frame.set c.test 1 }
        (varCell .w64 run.dataAddr (c.counterVar ty)) (.scalar ty i) := by
      simp only [varCell, LoopCode.counterVar, homeEq, not_isWide_w64, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [Ty.admits, cSize, hsmall], i, by simp [wordOf, hle, Scalar.word_of_ne .w64 notI32],
        by simp [Flat.Frame.set, hcnt]; rfl⟩
    exact ⟨_, storeEq ▸ Reaches.skip _, (invT.push fh holds down).withLoop true,
      by simp [Flat.Frame.set, hcnt]; rfl, by simp [Flat.Frame.set, hbnd]; rfl⟩

private theorem loop_counter_leave {run : Run .w64} {scope : Lower.Scope} {low : Lowered}
    {c : LoopCode} {ty : Scalar} {lo hi : Atom} {body : Exp} {tyBody : Option Ty}
    {i upper : Nat} {st st' : Core.State} {fst fstS fstB : Flat.State 64}
    (codeOk : c.Ok scope ty lo hi body low) (inv0 : Inv run scope low.before st fst)
    (hcnt : fstS.frame.slots c.counter = BitVec.ofNat 64 i)
    (hbnd : fstS.frame.slots c.bound = BitVec.ofNat 64 upper)
    (keepsB : Keeps run (c.bodyScope scope ty) c.inBody tyBody .none fstS fstB)
    (invB : Inv run (c.bodyScope scope ty) c.inBody st' fstB) :
    Inv run scope low.before st'.pop fstB ∧
      fstB.frame.slots c.counter = BitVec.ofNat 64 i ∧
      fstB.frame.slots c.bound = BitVec.ofNat 64 upper := by
  have gHi := (grows_atomOperand _ _ _ _ _ codeOk.lo).trans (grows_atomOperand _ _ _ _ _ codeOk.hi)
  have kept : ∀ n, c.afterHi.nextSlot ≤ n → n < c.inBody.nextSlot → fstB.frame.slots n = fstS.frame.slots n :=
    fun n le lt => keepsB.slots n lt (fun c' hc hn => by
      rcases List.mem_cons.1 (cellsOf_push .. ▸ hc) with rfl | hc'
      · exact .inr (by dsimp only [varCell, LoopCode.counterVar]; split <;> (try split) <;> rfl)
      · have := (inv0.allocated.slots n (List.mem_flatMap.2 ⟨c', hc', hn⟩)).1; have := gHi.slots; omega)
      (by simp [destWrites])
  have slotsHi : c.afterHi.nextSlot + 3 ≤ c.inBody.nextSlot := codeOk.home.grows.slots
  exact ⟨(invB.withLoop (scope.push (c.counterVar ty)).inLoop).pop.realloc inv0.allocated,
    by rw [kept _ (Nat.le_refl _) (by omega)]; exact hcnt,
    by rw [kept _ (Nat.le_succ _) (show c.afterHi.nextSlot + 1 < _ by omega)]; exact hbnd⟩

private structure LoopCtx (run₁ run₂ : Run .w64) (lctx₁ lctx₂ : Flat.LeakCtx 64)
    (env : Oracle → Core.Env) (o₁ o₂ : Oracle) (retTree : LabelTree) (cells : List LabelCheck.Cell)
    (low : Lowered) (chk : Checked) (c : LoopCode) (ty : Scalar) (lo hi : Atom) (limit h : Nat)
    (body : Exp) (tyBody : Option Ty) (oB : Out) (out₁ out₂ : Core.Outcome) : Prop where
  codeOk : c.Ok low.scope ty lo hi body low
  rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.loop ty lo hi limit body)
  ihBody : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body
  fits₁ : low.after.dataMax ≤ run₁.dataBytes
  fits₂ : low.after.dataMax ≤ run₂.dataBytes
  work₁ : low.after.work ≤ run₁.work
  work₂ : low.after.work ≤ run₂.work
  agrees : Agrees low.scope chk.ctx
  callees₁ : Callees run₁ (.loop ty lo hi limit body)
  callees₂ : Callees run₂ (.loop ty lo hi limit body)
  typedBody : Check.typeOf ((chk.ctx.push (.scalar ty) .counter).withLoop true) body = .ok tyBody
  borrowBody : ∃ xB, Borrow.borrowExp ((chk.ctx.push (.scalar ty) .counter).withLoop true) chk.loans
    (chk.liveAfter ++ Borrow.usedLevels chk.ctx (.loop ty lo hi limit body)) body = .ok xB
  hoB : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = .ok oB
  hlowB : ctLowerOk ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = true
  notI32 : ty ≠ .i32
  cSize : ty.size .w64 = 2 ^ 64
  hUpper : h < 2 ^ 64
  hsw : low.scope.width = .w64
  hsl : lctx₁.labels = lctx₂.labels
  ctx₁ : run₁.flat = lctx₁.ctx
  ctx₂ : run₂.flat = lctx₂.ctx
  dataAddrEq : run₁.dataAddr = run₂.dataAddr
  hiddenEq : run₁.hidden = run₂.hidden
  targetsEq : run₁.targets = run₂.targets
  freeEq : run₁.free = run₂.free

private theorem loop_iter_exit {c : LoopCode} {i h : Nat} {f₁ f₂ : Flat.State 64}
    (hsmall : i < 2 ^ 64) (hUpper : h < 2 ^ 64) (hle : h ≤ i)
    (hc₁ : f₁.frame.slots c.counter = BitVec.ofNat 64 i) (hb₁ : f₁.frame.slots c.bound = BitVec.ofNat 64 h)
    (hc₂ : f₂.frame.slots c.counter = BitVec.ofNat 64 i) (hb₂ : f₂.frame.slots c.bound = BitVec.ofNat 64 h) :
    SameLeak lctx₁ lctx₂ (.loop c.iteration) f₁ f₂ := by
  have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 h) = 0#64 := by
    simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hUpper, Nat.not_lt.2 hle]
  have mkExit : ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64), f.frame.slots c.counter = BitVec.ofNat 64 i →
      f.frame.slots c.bound = BitVec.ofNat 64 h →
      ∃ fe, Flat.exec ctx fe c.iteration f = .branch 1 { f with frame := f.frame.set c.test 0#64 } :=
    fun ctx f hc hb =>
    ⟨_, exec_seq_normal (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, hc, hb, hult] :
          Flat.exec ctx 1 (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f =
            .normal { f with frame := f.frame.set c.test 0#64 })
      (exec_seq_stop
        (second := seqs [c.store, .block c.inner, .bin c.counter .add (.slot c.counter) (.imm 1), .br 0])
        (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots] :
          Flat.exec ctx 2 (.ite (.slot c.test) .skip (.br 1)) { f with frame := f.frame.set c.test 0#64 } =
            .branch 1 { f with frame := f.frame.set c.test 0#64 }) (by simp)) (by simp)⟩
  obtain ⟨_, he₁⟩ := mkExit lctx₁.ctx f₁ hc₁ hb₁; obtain ⟨_, he₂⟩ := mkExit lctx₂.ctx f₂ hc₂ hb₂
  refine SameLeak.loop_stop he₁ he₂ (.inr (.inl ⟨0, _, rfl⟩)) (.inr (.inl ⟨0, _, rfl⟩)) ?_
  simp only [LoopCode.iteration, seqs]
  refine SameLeak.bin_nvl_seq rfl ?_
  simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
  exact SameLeak.seq_stop (f₁ := 2) (f₂ := 2)
    (o₁ := .branch 1 { f₁ with frame := f₁.frame.set c.test 0#64 })
    (o₂ := .branch 1 { f₂ with frame := f₂.frame.set c.test 0#64 })
    (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots])
    (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots])
    (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩)
    (SameLeak.ite_false (by simp [Flat.Operand.eval, Frame.set_slots])
      (by simp [Flat.Operand.eval, Frame.set_slots]) ⟨1, 1, [], rfl, rfl⟩)

private theorem loop_body_cont {run : Run .w64} {c : LoopCode} {ty : Scalar} {tyBody : Option Ty}
    {fstS : Flat.State 64} {fB : Nat} {sig : Signal} {stB : Core.State}
    (fin : Finish run (c.bodyScope low.scope ty) c.inBody tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec run.flat fB c.inner fstS)) (hs : sig = .cont ∨ ∃ v, sig = .normal v) :
    ∃ m, Reaches run.flat (.block c.inner) fstS m ∧
      Keeps run (c.bodyScope low.scope ty) c.inBody tyBody .none fstS m ∧
      Inv run (c.bodyScope low.scope ty) c.inBody stB m := by
  cases h' : Flat.exec run.flat fB c.inner fstS with
  | normal m =>
    rcases hs with rfl | ⟨_, rfl⟩; · simp [h', Finish] at fin
    rw [h'] at fin; exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2.1⟩
  | branch d m =>
    rcases hs with rfl | ⟨_, rfl⟩
    · rw [h'] at fin; rcases fin.2.1 with ⟨hbad, _⟩ | ⟨_, rfl⟩; · cases hbad
      exact ⟨m, ⟨fB + 1, by simp [Flat.exec, h']⟩, fin.1, fin.2.2⟩
    · simp [h', Finish] at fin
  | _ => rcases hs with rfl | ⟨_, rfl⟩ <;> simp [h', Finish] at fin

private theorem loop_body_stop {run : Run .w64} {ctx : Flat.Ctx 64} {c : LoopCode} {ty : Scalar}
    {tyBody : Option Ty} {f fstS : Flat.State 64} {fB : Nat} {sig : Signal} {stB : Core.State}
    (hctx : run.flat = ctx)
    (rt' : Reaches ctx (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f
      { f with frame := f.frame.set c.test 1 })
    (rs : Reaches ctx c.store { f with frame := f.frame.set c.test 1 } fstS)
    (fin : Finish run (c.bodyScope low.scope ty) c.inBody tyBody .none fstS ⟨sig, stB⟩
      (Flat.exec run.flat fB c.inner fstS)) (hs : sig = .brk ∨ ∃ v, sig = .ret v) :
    ∃ fb o, Flat.exec ctx fb (.block c.inner) fstS = o ∧
      ((∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')) ∧
      ∃ fi, Flat.exec ctx fi c.iteration f = o := by
  have rIte : Reaches ctx (.ite (.slot c.test) .skip (.br 1)) { f with frame := f.frame.set c.test 1 }
      { f with frame := f.frame.set c.test 1 } :=
    ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
  have wrap : ∀ {o}, Flat.exec ctx (fB + 1) (.block c.inner) fstS = o →
      ((∃ d s', o = .branch (d + 1) s') ∨ (∃ vs s', o = .ret vs s')) →
      ∃ fi, Flat.exec ctx fi c.iteration f = o := fun {o} eb ho => by
    have hno : o ≠ .outOfFuel := by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    exact ⟨_, exec_seq_normal rt'.choose_spec (exec_seq_normal rIte.choose_spec (exec_seq_normal rs.choose_spec
      (exec_seq_stop (second := seqs [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0]) eb
        (by rcases ho with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)) hno) hno) hno⟩
  cases h' : Flat.exec run.flat fB c.inner fstS with
  | branch d m =>
    rcases hs with rfl | ⟨_, rfl⟩; rotate_left; · simp [h', Finish] at fin
    rw [h'] at fin; rcases fin.2.1 with ⟨_, rfl⟩ | ⟨hbad, _⟩; rotate_left; · cases hbad
    have eb : Flat.exec ctx (fB + 1) (.block c.inner) fstS = .branch 1 m :=
      hctx ▸ (by simp only [Flat.exec, h'] : Flat.exec run.flat (fB + 1) (.block c.inner) fstS = .branch 1 m)
    exact ⟨fB + 1, .branch 1 m, eb, .inl ⟨0, m, rfl⟩, wrap eb (.inl ⟨0, m, rfl⟩)⟩
  | ret vs m =>
    rcases hs with rfl | ⟨_, rfl⟩; · simp [h', Finish] at fin
    have eb : Flat.exec ctx (fB + 1) (.block c.inner) fstS = .ret vs m :=
      hctx ▸ (by simp only [Flat.exec, h'] : Flat.exec run.flat (fB + 1) (.block c.inner) fstS = .ret vs m)
    exact ⟨fB + 1, .ret vs m, eb, .inr ⟨vs, m, rfl⟩, wrap eb (.inr ⟨vs, m, rfl⟩)⟩
  | _ => rcases hs with rfl | ⟨_, rfl⟩ <;> simp [h', Finish] at fin

private theorem loop_store_safe {c : LoopCode} {scope : Lower.Scope} {ty : Scalar} {lo hi : Atom}
    {body : Exp} {low : Lowered} (codeOk : c.Ok scope ty lo hi body low) :
    ∃ postS, SafeFlat (.ofSlot c.counter) c.store postS := by
  have home := codeOk.home; unfold CounterHome at home; split at home
  · obtain ⟨_, _, _, _, _, rfl, _, _, _, storeEq⟩ := home; rw [storeEq]
    exact ⟨_, SafeFlatBr.seq .frameAddr (.store (by simp))⟩
  · rw [home.2.1]; exact ⟨_, .skip⟩

private theorem loop_mkStep {ctx : Flat.Ctx 64} {c : LoopCode} {i : Nat}
    {f fstS fstB : Flat.State 64}
    (rt' : Reaches ctx (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f
      { f with frame := f.frame.set c.test 1 })
    (rs : Reaches ctx c.store { f with frame := f.frame.set c.test 1 } fstS)
    (rb : Reaches ctx (.block c.inner) fstS fstB)
    (hcL : fstB.frame.slots c.counter = BitVec.ofNat 64 i) :
    ∃ fe, Flat.exec ctx fe c.iteration f =
      .branch 0 { fstB with frame := fstB.frame.set c.counter (BitVec.ofNat 64 (i + 1)) } := by
  have rIte : Reaches ctx (.ite (.slot c.test) .skip (.br 1))
      { f with frame := f.frame.set c.test 1 } { f with frame := f.frame.set c.test 1 } :=
    ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
  exact ⟨_, exec_seq_normal rt'.choose_spec (exec_seq_normal rIte.choose_spec
    (exec_seq_normal rs.choose_spec (exec_seq_normal rb.choose_spec
      (exec_seq_normal
        (by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, hcL, Flat.BinOp.eval, BitVec.ofNat_add] :
          Flat.exec ctx 1 (.bin c.counter .add (.slot c.counter) (.imm 1)) fstB =
            .normal { fstB with frame := fstB.frame.set c.counter (BitVec.ofNat 64 (i + 1)) })
        (show Flat.exec _ 1 (.br 0) _ = .branch 0 _ from rfl) (by simp)) (by simp)) (by simp))
    (by simp)) (by simp)⟩

private theorem loop_iter_body {c : LoopCode} {ty : Scalar} {lo hi : Atom} {limit h i : Nat}
    {body : Exp} {tyBody : Option Ty} {oB : Out}
    {s₁ s₂ : Core.State} {fstS₁ fstS₂ : Flat.State 64} {oBody₁ oBody₂ : Core.Outcome}
    (lc : LoopCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ retTree cells low chk c ty lo hi limit h body
      tyBody oB out₁ out₂)
    (invS₁ : Inv run₁ (c.bodyScope low.scope ty) c.inBody (s₁.push (.scalar ty i)) fstS₁)
    (invS₂ : Inv run₂ (c.bodyScope low.scope ty) c.inBody (s₂.push (.scalar ty i)) fstS₂)
    (hev₁ : body.eval run₁.core (s₁.push (.scalar ty i)) = some oBody₁)
    (hev₂ : body.eval run₂.core (s₂.push (.scalar ty i)) = some oBody₂)
    (hsd₁ : ∀ v ∈ Borrow.NoAlias.visits run₁.core body (s₁.push (.scalar ty i)), VisitOk .w64 run₁.core v)
    (hsd₂ : ∀ v ∈ Borrow.NoAlias.visits run₂.core body (s₂.push (.scalar ty i)), VisitOk .w64 run₂.core v)
    (hrel : LabelSound.Rel lctx₁.labels cells s₁ s₂) (href : RefAgree cells s₁ s₂)
    (htyp₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core body (s₁.push (.scalar ty i)), TypeSound.Typed run₁.core x)
    (htyp₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core body (s₂.push (.scalar ty i)), TypeSound.Typed run₂.core x) :
    RefAgree (⟨.leaf false, false⟩ :: cells) oBody₁.state oBody₂.state ∧
      SameLeak lctx₁ lctx₂ c.inner fstS₁ fstS₂ ∧
      (∃ f₁B, Finish run₁ (c.bodyScope low.scope ty) c.inBody tyBody .none fstS₁ oBody₁
        (Flat.exec run₁.flat f₁B c.inner fstS₁)) ∧
      (∃ f₂B, Finish run₂ (c.bodyScope low.scope ty) c.inBody tyBody .none fstS₂ oBody₂
        (Flat.exec run₂.flat f₂B c.inner fstS₂)) ∧
      LabelSound.Lock ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) oB oBody₁ oBody₂ := by
  have hswB : SitesWithin body (.loop ty lo hi limit body) :=
    ⟨fun _ m => by simp [callSites, m], fun _ m => by simp [externSites, m],
      fun _ m => by simp [syscallSites, m]⟩
  have hrf : Borrow.NoAlias.refFree (.scalar ty i) = true := rfl
  have hrelB := LabelSound.Rel.push_free (tree := .leaf false) hrel hrf hrf (ValAgree.refl (.leaf false) _)
  have hrefB : RefAgree (⟨.leaf false, false⟩ :: cells) (s₁.push (.scalar ty i)) (s₂.push (.scalar ty i)) :=
    fun idx cc hc hr => by
      cases idx with | zero => simp at hc; subst hc; simp at hr | succ j => exact href j cc hc hr
  have hagB : Agrees (c.bodyScope low.scope ty) ((chk.ctx.push (.scalar ty) .counter).withLoop true) :=
    { lc.agrees.push (.scalar ty) c.home (binder := .counter) (writable := false) rfl with inLoop := rfl }
  let bodyLow : Lowered := ⟨c.bodyScope low.scope ty, .none, c.inBody, c.afterBody, c.inner⟩
  let bodyChk : Checked := ⟨(chk.ctx.push (.scalar ty) .counter).withLoop true, tyBody, chk.loans,
    chk.liveAfter ++ Borrow.usedLevels chk.ctx (.loop ty lo hi limit body)⟩
  have rB₁ : OneRun run₁ bodyLow bodyChk body (s₁.push (.scalar ty i)) fstS₁ oBody₁ :=
    ⟨⟨lc.codeOk.body, by simpa [lc.codeOk.after] using lc.fits₁,
      by simpa [lc.codeOk.after] using lc.work₁, lc.typedBody, lc.borrowBody, hagB,
      lc.callees₁.mono hswB, invS₁, hsd₁, fun _ _ => destOk_none⟩, hev₁, htyp₁⟩
  have rB₂ : OneRun run₂ bodyLow bodyChk body (s₂.push (.scalar ty i)) fstS₂ oBody₂ :=
    ⟨⟨lc.codeOk.body, by simpa [lc.codeOk.after] using lc.fits₂,
      by simpa [lc.codeOk.after] using lc.work₂, lc.typedBody, lc.borrowBody, hagB,
      lc.callees₂.mono hswB, invS₂, hsd₂, fun _ _ => destOk_none⟩, hev₂, htyp₂⟩
  have rctxB := lc.rctx.sub fun _ _ m => by simpa [Lower.callSites] using m
  have ctB : CtInv run₁ run₂ lctx₁ lctx₂ (⟨.leaf false, false⟩ :: cells) (c.bodyScope low.scope ty) c.inBody
      (s₁.push (.scalar ty i)) (s₂.push (.scalar ty i)) fstS₁ fstS₂ :=
    ⟨invS₁, invS₂, hrelB, hrefB, lc.hsl, lc.ctx₁, lc.ctx₂,
      invS₁.dataAddr.trans (lc.dataAddrEq.trans invS₂.dataAddr.symm),
      lc.hiddenEq, lc.targetsEq, lc.freeEq⟩
  obtain ⟨hrefAfter, slB⟩ := lc.ihBody ctB rctxB rB₁ rB₂ lc.hoB lc.hlowB
    (DestAgree.nonMem (by simp [bodyLow]) (by simp [bodyLow])) (by rintro _ _ h; cases h)
  exact ⟨hrefAfter, slB, rB₁.finish, rB₂.finish,
    rctxB.lock lc.hoB hrelB rB₁.typed rB₂.typed (fun _ _ m => m) hev₁ hev₂⟩

private theorem loop_iter_sameLeak {c : LoopCode} {ty : Scalar} {lo hi : Atom} {limit h : Nat}
    {body : Exp} {tyBody : Option Ty} {oB : Out}
    (lc : LoopCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ retTree cells low chk c ty lo hi limit h body
      tyBody oB out₁ out₂) :
    let stepFn := fun (run : Run .w64) (i : Nat) (s : Core.State) =>
      (body.eval run.core (s.push (.scalar ty i))).map Outcome.pop
    let vStepFn := fun (run : Run .w64) (i : Nat) (s : Core.State) =>
      Borrow.NoAlias.visits run.core body (s.push (.scalar ty i))
    ∀ n i (s₁ s₂ : Core.State) (f₁ f₂ : Flat.State 64), h - i = n → i < 2 ^ 64 →
      Inv run₁ low.scope low.before s₁ f₁ → Inv run₂ low.scope low.before s₂ f₂ →
      f₁.frame.slots c.counter = BitVec.ofNat 64 i → f₁.frame.slots c.bound = BitVec.ofNat 64 h →
      f₂.frame.slots c.counter = BitVec.ofNat 64 i → f₂.frame.slots c.bound = BitVec.ofNat 64 h →
      Exp.iterate (stepFn run₁) n i s₁ = some out₁ → Exp.iterate (stepFn run₂) n i s₂ = some out₂ →
      (∀ v ∈ Borrow.NoAlias.visitIterate (vStepFn run₁) (stepFn run₁) n i s₁, VisitOk .w64 run₁.core v) →
      (∀ v ∈ Borrow.NoAlias.visitIterate (vStepFn run₂) (stepFn run₂) n i s₂, VisitOk .w64 run₂.core v) →
      LabelSound.Rel lctx₁.labels cells s₁ s₂ → RefAgree cells s₁ s₂ →
      (∀ x ∈ Borrow.NoAlias.visitIterate (vStepFn run₁) (stepFn run₁) n i s₁, TypeSound.Typed run₁.core x) →
      (∀ x ∈ Borrow.NoAlias.visitIterate (vStepFn run₂) (stepFn run₂) n i s₂, TypeSound.Typed run₂.core x) →
      RefAgree cells out₁.state out₂.state ∧ SameLeak lctx₁ lctx₂ (.loop c.iteration) f₁ f₂ := by
  intro stepFn vStepFn n
  have gHi := (grows_atomOperand _ _ _ _ _ lc.codeOk.lo).trans (grows_atomOperand _ _ _ _ _ lc.codeOk.hi)
  have hbc : c.bound ≠ c.counter := by simp [LoopCode.bound, LoopCode.counter]
  obtain ⟨_, hstore_sf⟩ := loop_store_safe lc.codeOk
  induction n with
  | zero =>
    intro i _ _ f₁ f₂ hn hsmall _ _ hc₁ hb₁ hc₂ hb₂ hit₁ hit₂ _ _ _ href _ _
    simp only [Exp.iterate, Option.some.injEq] at hit₁ hit₂
    exact ⟨by rw [← hit₁, ← hit₂]; exact href, loop_iter_exit hsmall lc.hUpper (by omega) hc₁ hb₁ hc₂ hb₂⟩
  | succ k ih =>
    intro i s₁ s₂ f₁ f₂ hn hsmall inv₁ inv₂ hc₁ hb₁ hc₂ hb₂ hit₁ hit₂ hsd₁ hsd₂ hrel href htyp₁ htyp₂
    simp only [Exp.iterate, stepFn] at hit₁ hit₂
    cases hev₁ : body.eval run₁.core (s₁.push (.scalar ty i)) with
    | none => simp [hev₁] at hit₁ | some oBody₁ =>
    cases hev₂ : body.eval run₂.core (s₂.push (.scalar ty i)) with
    | none => simp [hev₂] at hit₂ | some oBody₂ =>
    simp only [Borrow.NoAlias.visitIterate, vStepFn, stepFn] at hsd₁ hsd₂ htyp₁ htyp₂
    have hult : Flat.BinOp.eval .ult (BitVec.ofNat 64 i) (BitVec.ofNat 64 h) = 1#64 := by
      simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsmall,
        Nat.mod_eq_of_lt lc.hUpper, show i < h by omega]
    have rIte : ∀ (ctx : Flat.Ctx 64) (s : Flat.State 64),
        Reaches ctx (.ite (.slot c.test) .skip (.br 1)) { s with frame := s.frame.set c.test 1 }
          { s with frame := s.frame.set c.test 1 } := fun _ _ =>
      ⟨2, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, Frame.set_slots]⟩
    have rt : ∀ (ctx : Flat.Ctx 64) (f : Flat.State 64), f.frame.slots c.counter = BitVec.ofNat 64 i →
        f.frame.slots c.bound = BitVec.ofNat 64 h →
        Reaches ctx (.bin c.test .ult (.slot c.counter) (.slot c.bound)) f
          { f with frame := f.frame.set c.test 1 } :=
      fun _ _ hc hb => ⟨1, by simp [Flat.exec, Flat.execSimple, Flat.Operand.eval, hc, hb, hult]⟩
    have rt₁ := rt lctx₁.ctx f₁ hc₁ hb₁; have rt₂ := rt lctx₂.ctx f₂ hc₂ hb₂
    obtain ⟨_, fstS₁, store₁, invS₁, hcS₁, hbS₁⟩ := loop_counter_enter lc.codeOk lc.fits₁ lc.hsw lc.notI32
      lc.cSize inv₁ hc₁ hb₁ hsmall
      ((Bool.and_eq_true _ _).mp (hsd₁ _ (List.mem_append_left _ (visits_self _ _ _))).1).1
    obtain ⟨_, fstS₂, store₂, invS₂, hcS₂, hbS₂⟩ := loop_counter_enter lc.codeOk lc.fits₂ lc.hsw lc.notI32
      lc.cSize inv₂ hc₂ hb₂ hsmall
      ((Bool.and_eq_true _ _).mp (hsd₂ _ (List.mem_append_left _ (visits_self _ _ _))).1).1
    have slS := (SafeFlatBr.reaches hstore_sf
      (FrameAgree.ofSlot (fst₁ := { f₁ with frame := f₁.frame.set c.test 1 })
        (fst₂ := { f₂ with frame := f₂.frame.set c.test 1 })
        (inv₁.dataAddr.trans (lc.dataAddrEq.trans inv₂.dataAddr.symm)) (by simp [Flat.Frame.set, hc₁, hc₂]))
      (lc.ctx₁ ▸ store₁) (lc.ctx₂ ▸ store₂)).1
    obtain ⟨hrefAfter, slB, ⟨_, fin₁B⟩, ⟨_, fin₂B⟩, hlk⟩ := loop_iter_body lc invS₁ invS₂ hev₁ hev₂
      (fun _ mv => hsd₁ _ (List.mem_append_left _ mv)) (fun _ mv => hsd₂ _ (List.mem_append_left _ mv))
      hrel href (fun _ mx => htyp₁ _ (List.mem_append_left _ mx))
      (fun _ mx => htyp₂ _ (List.mem_append_left _ mx))
    have hag := hlk.agree (CtSound.ctCheck_exit_false _ _ _ _ lc.hoB)
    have wrapPre : ∀ {tail : Flat.Stmt}, SameLeak lctx₁ lctx₂ tail fstS₁ fstS₂ →
        SameLeak lctx₁ lctx₂ (.seq (.bin c.test .ult (.slot c.counter) (.slot c.bound))
          (.seq (.ite (.slot c.test) .skip (.br 1)) (.seq c.store tail))) f₁ f₂ := fun slTail =>
      SameLeak.bin_nvl_seq rfl (by
        simp only [Flat.Operand.eval, hc₁, hb₁, hc₂, hb₂, hult]
        exact SameLeak.seq_normal (rIte lctx₁.ctx f₁) (rIte lctx₂.ctx f₂)
          (SameLeak.ite_true (by simp [Flat.Operand.eval, Frame.set_slots])
            (by simp [Flat.Operand.eval, Frame.set_slots]) ⟨1, 1, [], rfl, rfl⟩)
          (SameLeak.seq_normal (lc.ctx₁ ▸ store₁) (lc.ctx₂ ▸ store₂) slS slTail))
    rcases oBody₁ with ⟨sig₁, stB₁⟩; rcases oBody₂ with ⟨sig₂, stB₂⟩
    cases sig₁ with
    | normal _ | cont =>
      have hsig₂ : sig₂ = .cont ∨ ∃ v, sig₂ = .normal v := by cases sig₂ <;> simp [LabelSound.Agree] at hag ⊢
      obtain ⟨fstB₁, rBlk₁, kB₁, invB₁⟩ := loop_body_cont fin₁B (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
      obtain ⟨fstB₂, rBlk₂, kB₂, invB₂⟩ := loop_body_cont fin₂B hsig₂
      obtain ⟨invL₁, hcL₁, hbL₁⟩ := loop_counter_leave lc.codeOk inv₁ hcS₁ hbS₁ kB₁ invB₁
      obtain ⟨invL₂, hcL₂, hbL₂⟩ := loop_counter_leave lc.codeOk inv₂ hcS₂ hbS₂ kB₂ invB₂
      let fstN₁ : Flat.State 64 := { fstB₁ with frame := fstB₁.frame.set c.counter (BitVec.ofNat 64 (i + 1)) }
      let fstN₂ : Flat.State 64 := { fstB₂ with frame := fstB₂.frame.set c.counter (BitVec.ofNat 64 (i + 1)) }
      have hmem₂ : ∀ x, x ∈ Borrow.NoAlias.visitIterate (vStepFn run₂) (stepFn run₂) k (i + 1) stB₂.pop →
          x ∈ Borrow.NoAlias.visitIterate (vStepFn run₂) (stepFn run₂) (k + 1) i s₂ := fun x mx => by
        dsimp only [Borrow.NoAlias.visitIterate, stepFn]
        rcases hsig₂ with rfl | ⟨_, rfl⟩ <;>
          simp only [hev₂, Option.map_some, Outcome.pop, List.mem_append] <;> exact .inr mx
      obtain ⟨hrefRest, slRest⟩ := ih (i + 1) stB₁.pop stB₂.pop fstN₁ fstN₂ (by omega)
        (by have := lc.hUpper; omega)
        ((OnlyFresh.set gHi.slots _).inv invL₁) ((OnlyFresh.set gHi.slots _).inv invL₂)
        (by simp [fstN₁, Flat.Frame.set]) (by simp only [fstN₁, Flat.Frame.set, hbc, ↓reduceIte, hbL₁])
        (by simp [fstN₂, Flat.Frame.set]) (by simp only [fstN₂, Flat.Frame.set, hbc, ↓reduceIte, hbL₂])
        (by simpa only [hev₁, Option.map_some, Outcome.pop] using hit₁)
        (by rcases hsig₂ with rfl | ⟨_, rfl⟩ <;> simpa only [hev₂, Option.map_some, Outcome.pop] using hit₂)
        (fun _ mv => hsd₁ _ (by simp only [hev₁, Option.map_some, Outcome.pop, List.mem_append]; exact .inr mv))
        (fun _ mv => hsd₂ _ (hmem₂ _ mv)) hlk.rel.pop hrefAfter.pop
        (fun _ mx => htyp₁ _ (by simp only [hev₁, Option.map_some, Outcome.pop, List.mem_append]; exact .inr mx))
        (fun _ mx => htyp₂ _ (hmem₂ _ mx))
      obtain ⟨_, he₁⟩ := loop_mkStep rt₁ (lc.ctx₁ ▸ store₁) (lc.ctx₁ ▸ rBlk₁) hcL₁
      obtain ⟨_, he₂⟩ := loop_mkStep rt₂ (lc.ctx₂ ▸ store₂) (lc.ctx₂ ▸ rBlk₂) hcL₂
      exact ⟨hrefRest, SameLeak.loop_step he₁ he₂ (wrapPre (SameLeak.seq_normal (lc.ctx₁ ▸ rBlk₁)
        (lc.ctx₂ ▸ rBlk₂) slB.block (SameLeak.bin_nvl_seq rfl ⟨1, 1, [], rfl, rfl⟩))) slRest⟩
    | brk | ret _ =>
      cases sig₂ <;> try (simp [LabelSound.Agree] at hag; done)
      all_goals
        simp only [hev₁, hev₂, Option.map_some, Outcome.pop, Option.some.injEq] at hit₁ hit₂
        obtain ⟨_, _, eb₁, hs₁, _, ei₁⟩ :=
          loop_body_stop lc.ctx₁ rt₁ (lc.ctx₁ ▸ store₁) fin₁B (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        obtain ⟨_, _, eb₂, hs₂, _, ei₂⟩ :=
          loop_body_stop lc.ctx₂ rt₂ (lc.ctx₂ ▸ store₂) fin₂B (by first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
        exact ⟨by rw [← hit₁, ← hit₂]; exact hrefAfter.pop, SameLeak.loop_stop ei₁ ei₂ (.inr hs₁) (.inr hs₂)
          (wrapPre (SameLeak.seq_stop eb₁ eb₂ (hs₁.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr)
            (hs₂.elim (fun ⟨d, s', h⟩ => .inl ⟨d + 1, s', h⟩) .inr) slB.block))⟩

private theorem loop_mkInit {run : Run .w64} {low : Lowered} {c : LoopCode} {ty : Scalar} {lo hi : Atom}
    {body : Exp} {l h : Nat} {st : Core.State} {fst fst₁' fst₂' : Flat.State 64}
    (codeOk : c.Ok low.scope ty lo hi body low) (inv : Inv run low.scope low.before st fst)
    (ofL : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁')
    (ofH : OnlyFresh c.afterLo fst₁' fst₂') (eL : c.loOp.eval fst₁'.frame = BitVec.ofNat 64 l)
    (eH : c.hiOp.eval fst₂'.frame = BitVec.ofNat 64 h) :
    let s₁ : Flat.State 64 := { fst₂' with frame := fst₂'.frame.set c.bound (c.hiOp.eval fst₂'.frame) }
    let s₂ : Flat.State 64 := { s₁ with frame := s₁.frame.set c.counter (c.loOp.eval s₁.frame) }
    Inv run low.scope low.before st.tick s₂ ∧ s₂.frame.slots c.counter = BitVec.ofNat 64 l ∧
      s₂.frame.slots c.bound = BitVec.ofNat 64 h := by
  have gLo := grows_atomOperand _ _ _ _ _ codeOk.lo; have gHi := grows_atomOperand _ _ _ _ _ codeOk.hi
  have hbc : c.bound ≠ c.counter := by simp [LoopCode.bound, LoopCode.counter]
  have hleBnd : low.before.nextSlot ≤ c.bound := by
    show _ ≤ c.afterHi.nextSlot + 1; have := gLo.slots; have := gHi.slots; omega
  let s₁ : Flat.State 64 := { fst₂' with frame := fst₂'.frame.set c.bound (c.hiOp.eval fst₂'.frame) }
  have ofAll : OnlyFresh low.before { fst with cost := fst.cost + 1 }
      { s₁ with frame := s₁.frame.set c.counter (c.loOp.eval s₁.frame) } :=
    ((ofL.trans (ofH.mono gLo.slots)).trans (OnlyFresh.set (fst := fst₂') hleBnd _)).trans
      (OnlyFresh.set (fst := s₁) (gLo.trans gHi).slots _)
  exact ⟨ofAll.inv inv.tick, by
    simp only [Frame.set_slots, ↓reduceIte]
    show c.loOp.eval s₁.frame = BitVec.ofNat 64 l
    rw [← eL, (ofH.trans (OnlyFresh.set (n := c.afterHi.nextSlot + 1)
      (by have := gHi.slots; omega) _)).operand fun k hk => atomOperand_below inv.tick (hk ▸ codeOk.lo)],
    by simp only [Frame.set_slots, hbc, ↓reduceIte]; exact eH⟩

private theorem loop_sameLeak {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (ihBody : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ body) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.loop ty lo hi limit body) := by
  intro retTree cells _ low chk st₁ st₂ fst₁ fst₂ out₁ out₂ ct rctx r₁ r₂ hchk hlowOk _ _
  have hnw : ¬ (low.scope.width.bytes < ty.bytes low.scope.width) := by
    rw [ct.inv₁.scopeWidth]; cases ty <;> decide
  obtain ⟨c, codeOk⟩ : ∃ c : LoopCode, c.Ok low.scope ty lo hi body low := by
    obtain ⟨⟨_, _⟩, _, loOk, ⟨_, _⟩, _, hiOk, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rest⟩ := by
      simpa only [lowerExp_loop, hnw, ↓reduceIte, M.bind_ok, freshSlot_ok] using r₁.before.lowered
    obtain ⟨_, inner, after⟩ := withinScope_ok rest
    cases hb : borrowsAt 0 body <;>
      simp only [hb, Bool.false_eq_true, ite_false, ite_true, M.bind_ok, M.pure_ok, freshSlot_ok] at inner
    · obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, innerOk, codeEq, rfl⟩ := inner
      exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, hnw, loOk, hiOk,
        by simp [CounterHome, LoopCode.afterSlots, hb], innerOk, after, codeEq.symm⟩
    · obtain ⟨off, _, offOk, _, _, ⟨rfl, rfl⟩, w, _, wOk, _, _, ⟨⟨rfl, rfl⟩, rfl⟩, _, _, innerOk,
        codeEq, rfl⟩ := inner
      obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
      exact ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, hnw, loOk, hiOk,
        by simp only [CounterHome, hb, ite_true]
           exact ⟨off, _, _, w, offOk, rfl, rfl, wBytes, rfl, rfl⟩, innerOk, after, codeEq.symm⟩
  obtain ⟨_, counterTy, tyBody, typedBody⟩ := typed_loop r₁.before.typed
  obtain ⟨_, borrowBody⟩ : ∃ xB, Borrow.borrowExp ((chk.ctx.push (.scalar ty) .counter).withLoop true)
      chk.loans (chk.liveAfter ++ Borrow.usedLevels chk.ctx (.loop ty lo hi limit body)) body = .ok xB := by
    obtain ⟨_, hb⟩ := r₁.before.borrowed
    obtain ⟨_, _, _, _, xB, hB, _⟩ := by simpa only [Borrow.borrowExp, except_bind_ok] using hb
    exact ⟨xB, (Borrow.borrowExp_inLoop (chk.ctx.push (.scalar ty) .counter) true _ _ _ body).symm ▸ hB⟩
  obtain ⟨llo, hllo, lhi, hlhi, hchk⟩ := by simpa only [LabelCheck.ctCheck, except_bind_ok] using hchk
  split at hchk; · simp [LabelCheck.refuse] at hchk
  rename_i hns; simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hns
  obtain ⟨oB, hoB⟩ : ∃ oB,
      LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = .ok oB := by
    cases hcb : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body with
    | ok oB => exact ⟨oB, rfl⟩
    | error e => cases e with
      | refuse _ => simp [hcb, unbind, bind, Except.bind] at hchk
      | raise idx _ _ => cases idx <;> simp [hcb, unbind, bind, Except.bind, LabelCheck.refuse] at hchk
  have hlowB : ctLowerOk ⟨lctx₁.labels, retTree⟩ (⟨.leaf false, false⟩ :: cells) false body = true := by
    simp only [ctLowerOk, hoB, Bool.and_eq_true] at hlowOk; exact hlowOk.1
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hlo₁ : lo.evalScalar .w64 st₁.cells ty with | none => simp [hlo₁] at ev₁ | some l =>
  cases hhi₁ : hi.evalScalar .w64 st₁.cells ty with | none => simp [hlo₁, hhi₁] at ev₁ | some h =>
  have hlo₂ : lo.evalScalar .w64 st₂.cells ty = some l := by rw [← Rel.atom_scalar ct.rel hllo hns.1, hlo₁]
  have hhi₂ : hi.evalScalar .w64 st₂.cells ty = some h := by rw [← Rel.atom_scalar ct.rel hlhi hns.2, hhi₁]
  simp only [hlo₁, hhi₁] at ev₁; simp only [hlo₂, hhi₂] at ev₂
  have within : h - l ≤ limit := Classical.byContradiction fun h' => by simp [h'] at ev₁
  simp only [within, ↓reduceIte] at ev₁ ev₂
  have gLo := grows_atomOperand _ _ _ _ _ codeOk.lo
  obtain ⟨_, _, _, r₁Lo, r₂Lo, slLo, ofLo₁, ofLo₂, ewLo₁, ewLo₂⟩ :=
    atomOperand_pub_eq ct.tick codeOk.lo hllo hns.1 (Atom.evalScalar_eval hlo₁)
  have ctLo := ct.tick.ofFresh gLo ofLo₁ ofLo₂
  obtain ⟨_, fst₂₁, fst₂₂, r₁Hi, r₂Hi, slHi, ofHi₁, ofHi₂, ewHi₁, ewHi₂⟩ :=
    atomOperand_pub_eq ctLo codeOk.hi hlhi hns.2 (Atom.evalScalar_eval hhi₁)
  have notI32 : ty ≠ .i32 := by rcases counterTy with rfl | rfl <;> decide
  have cSize : ty.size .w64 = 2 ^ 64 := by rcases counterTy with rfl | rfl <;> decide
  have hUpper : h < 2 ^ 64 := cSize ▸ ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hhi₁)
  rw [Scalar.word_of_ne .w64 notI32] at ewLo₁ ewLo₂ ewHi₁ ewHi₂
  obtain ⟨invI₁, hcI₁, hbI₁⟩ := loop_mkInit codeOk ct.inv₁ ofLo₁ ofHi₁ ewLo₁ ewHi₁
  obtain ⟨invI₂, hcI₂, hbI₂⟩ := loop_mkInit codeOk ct.inv₂ ofLo₂ ofHi₂ ewLo₂ ewHi₂
  have hvL : ∀ {run : Run .w64} {st : Core.State}, run.core.width = .w64 →
      lo.evalScalar .w64 st.cells ty = some l → hi.evalScalar .w64 st.cells ty = some h →
      ∀ x ∈ Borrow.NoAlias.visitIterate (fun i s => Borrow.NoAlias.visits run.core body (s.push (.scalar ty i)))
          (fun i s => (body.eval run.core (s.push (.scalar ty i))).map Outcome.pop) (h - l) l st.tick,
        x ∈ Borrow.NoAlias.visits run.core (.loop ty lo hi limit body) st := fun hw hlo hhi _ mx => by
    rw [Borrow.NoAlias.visits.eq_def]; simp only [hw, hlo, hhi, within, ↓reduceIte]
    exact List.mem_cons_of_mem _ mx
  obtain ⟨href, slLoop⟩ := loop_iter_sameLeak
    ⟨codeOk, rctx, ihBody, r₁.before.fits, r₂.before.fits, r₁.before.workFits, r₂.before.workFits,
      r₁.before.agrees, r₁.before.callees, r₂.before.callees, typedBody, ⟨_, borrowBody⟩, hoB, hlowB,
      notI32, cSize, hUpper, ct.inv₁.scopeWidth, ct.hsl, ct.ctx₁, ct.ctx₂,
      ct.inv₁.dataAddr.symm.trans (ct.dataAddrEq.trans ct.inv₂.dataAddr),
      ct.hiddenEq, ct.targetsEq, ct.freeEq⟩
    (h - l) l st₁.tick st₂.tick _ _ rfl (cSize ▸ ct.inv₁.tick.atom_lt (Atom.evalScalar_eval hlo₁))
    invI₁ invI₂ hcI₁ hbI₁ hcI₂ hbI₂ ev₁ ev₂
    (fun _ mx => r₁.before.sound _ (hvL ct.inv₁.runOk.coreWidth hlo₁ hhi₁ _ mx))
    (fun _ mx => r₂.before.sound _ (hvL ct.inv₂.runOk.coreWidth hlo₂ hhi₂ _ mx))
    ct.rel.tick ct.tick.refAgree
    (fun _ mx => r₁.typed _ (hvL ct.inv₁.runOk.coreWidth hlo₁ hhi₁ _ mx))
    (fun _ mx => r₂.typed _ (hvL ct.inv₂.runOk.coreWidth hlo₂ hhi₂ _ mx))
  exact ⟨href, by rw [codeOk.code]; exact SameLeak.tick_seq (SameLeak.seq_normal r₁Lo r₂Lo slLo
    (SameLeak.seq_normal r₁Hi r₂Hi slHi (SameLeak.mov_seq (SameLeak.mov_seq slLoop.block))))⟩

/-! ## Calls and top-level dispatch -/

private theorem extern_world_eq {labels : Core.Callee → Option Core.FnLabels} {w₁ w₂ w₁' w₂' : World}
    {ev₁ ev₂ : Event} (hpre : publicTrace labels w₁ = publicTrace labels w₂)
    (hpost : publicTrace labels w₁' = publicTrace labels w₂')
    (ha₁ : w₁' = w₁ ++ [ev₁]) (ha₂ : w₂' = w₂ ++ [ev₂]) :
    publicEvent labels ev₁ = publicEvent labels ev₂ := by
  subst ha₁ ha₂; simp only [publicTrace, List.map_append, List.map_cons, List.map_nil] at hpre hpost
  rw [hpre] at hpost; exact (List.cons.inj (List.append_cancel_left hpost)).1

private theorem callExtern_world_append {ctx : Core.Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {res : CallResult}
    (h : ctx.callExtern name sig passed world = some res) : ∃ ev, res.world = world ++ [ev] := by
  cases name <;> simp only [Core.Ctx.callExtern, Bool.true_or, Bool.false_or, ite_true] at h
  all_goals repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact ⟨_, rfl⟩)

private theorem argLabels_length {cells : List LabelCheck.Cell} :
    ∀ {tys : List Ty} {args : List Atom} {ls : List LabelTree},
      argLabels cells tys args = .ok ls → ls.length = tys.length
  | [], [], _, h => by simp [argLabels] at h; subst h; rfl
  | _ :: _, _ :: _, _, h => by
    obtain ⟨_, _, _, hrest, rfl⟩ := by
      simpa only [argLabels, except_bind_ok, pure, Except.pure, Except.ok.injEq] using h
    simp [argLabels_length hrest]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [argLabels, LabelCheck.refuse] at h

private theorem flowsAll_length : ∀ {as bs : List LabelTree}, flowsAll as bs = true → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [flowsAll, Bool.and_eq_true] at h; simp [flowsAll_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [flowsAll] at h

private theorem finishCall_normal_eq {w : Nat} {st st' : Flat.State w} {dsts : List Nat}
    {out : CallOutcome w} (h : Flat.finishCall st dsts (some out) = .normal st') :
    out.results.length = dsts.length ∧ st'.world = out.world ∧ st'.frame.dataAddr = st.frame.dataAddr ∧
      (∀ k, k ∉ dsts → st'.frame.slots k = st.frame.slots k) := by
  rcases out with ⟨rs, m, wr⟩; by_cases hlen : rs.length = dsts.length
  · simp only [Flat.finishCall, hlen, ↓reduceIte, Flat.Outcome.normal.injEq] at h; subst h
    have auxD : ∀ ds vs (fr : Flat.Frame w), (fr.setAll ds vs).dataAddr = fr.dataAddr := fun ds => by
      induction ds with | nil => intros; rfl | cons _ _ ih => intro vs _; cases vs <;> first | rfl | exact ih _ _
    have auxS : ∀ ds vs (fr : Flat.Frame w) k, k ∉ ds → (fr.setAll ds vs).slots k = fr.slots k := fun ds => by
      induction ds with | nil => intros; rfl | cons _ _ ih =>
        intro vs _ k hnot; cases vs with
        | nil => rfl
        | cons _ _ =>
          simp only [List.mem_cons, not_or] at hnot
          rw [Flat.Frame.setAll, ih _ _ k hnot.2]; simp [Flat.Frame.set, hnot.1]
    exact ⟨hlen, rfl, auxD dsts rs st.frame, fun k hk => auxS dsts rs st.frame k hk⟩
  · simp [Flat.finishCall, hlen] at h

private theorem hidden_onlyFresh {ctx : Flat.Ctx 64} {scope : Lower.Scope} {a₁ a₂ : Alloc}
    {fst fst' : Flat.State 64} {sig : Sig} {conv : Convention} {dest : Dest} {hidden : Hidden}
    (hsw : scope.width = .w64) (lowered : hiddenOf scope sig conv.result dest a₁ = .ok (hidden, a₂))
    (reach : Reaches ctx hidden.code fst fst') :
    OnlyFresh a₁ fst fst' ∧
      ∀ ws : List Nat,
        Lower.paramWords conv (hidden.words.map (fun op => (op.eval fst'.frame).toNat) ++ ws) = ws := by
  cases hr : conv.result with
  | hidden _ =>
    obtain ⟨⟨_, d, _⟩, a', ht, ⟨a, o⟩, a₂', hm, _, _, ⟨rfl, rfl⟩, _, _, _, ⟨rfl⟩, rfl⟩ := by
      simpa only [hiddenOf, hr, hsw, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
    obtain ⟨hd_eq, rfl⟩ : d = .mem a o ∧ a' = a₂' := by
      cases d <;> simp [memDest, M.pure_ok, M.refuse_ok] at hm; exact ⟨by rw [hm.1.1, hm.1.2], hm.2⟩
    subst hd_eq; obtain ⟨_, shape, _⟩ := tempFor_shape ht
    cases shape with
    | frame _ a_d _ _ _ =>
      have hns := (allocData_ok (by assumption)).2.2
      obtain rfl := reaches_det rfl reach
        ((Reaches.frameAddr (ctx := ctx) fst a_d.nextSlot _).seq (Reaches.bin _ (a_d.nextSlot + 1) .add _ _))
      exact ⟨(OnlyFresh.set (by omega) _).trans (OnlyFresh.set (by omega) _),
        fun ws => by simp [Lower.paramWords, hr]⟩
  | _ =>
    obtain ⟨⟨rfl⟩, rfl⟩ := M.pure_ok.1 (by simpa [hiddenOf, hr] using lowered)
    rw [Reaches.skip_inv reach]; exact ⟨OnlyFresh.refl _ _, fun ws => by simp [Lower.paramWords, hr]⟩

private theorem callStmt_sameLeak_fn {retTree : LabelTree} {cells : List LabelCheck.Cell}
    {out : LabelCheck.Out} {scope : Lower.Scope} {a₀ : Alloc}
    {st₁ st₂ : Core.State} {fst₁ fst₂ f₁ f₂ f₁' f₂' : Flat.State 64}
    {sym : String} {sig : Sig} {args : List Atom} {conv : Convention}
    {words : List Flat.Operand} {hidden : Hidden} {dsts : List Nat}
    {vals₁ vals₂ passed₁ passed₂ : List Val}
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call (.fn sym) sig args))
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (ht₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.call (.fn sym) sig args) st₁, TypeSound.Typed run₁.core x)
    (ht₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.call (.fn sym) sig args) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.call (.fn sym) sig args) = .ok out)
    (convOk : Convention.ofSig .w64 sig = .ok conv)
    (hv₁ : args.mapM (Atom.eval .w64 st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval .w64 st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂)
    (hworld : publicTrace lctx₁.labels f₁.world = publicTrace lctx₁.labels f₂.world)
    (hview₁ : (argsView .w64 f₁.mem conv.params sig.params passed₁
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₁.frame).toNat))).represents = true)
    (hview₂ : (argsView .w64 f₂.mem conv.params sig.params passed₂
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₂.frame).toNat))).represents = true)
    (r₁ : Reaches lctx₁.ctx (.call sym (hidden.words ++ words) dsts false) f₁ f₁')
    (r₂ : Reaches lctx₂.ctx (.call sym (hidden.words ++ words) dsts false) f₂ f₂') :
    SameLeak lctx₁ lctx₂ (.call sym (hidden.words ++ words) dsts false) f₁ f₂ := by
  obtain ⟨n₁, hf₁⟩ := r₁; obtain ⟨n₂, hf₂⟩ := r₂
  cases n₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
  cases n₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
  simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
  have t₁ : TypeSound.Typed ⟨.w64, env o₁, o₁⟩ ⟨.call (.fn sym) sig args, st₁⟩ := by
    rw [← rctx.env₁]; exact ht₁ _ (visits_self _ _ _)
  have t₂ : TypeSound.Typed ⟨.w64, env o₂, o₂⟩ ⟨.call (.fn sym) sig args, st₂⟩ := by
    rw [← rctx.env₂]; exact ht₂ _ (visits_self _ _ _)
  obtain ⟨_, hcl, _⟩ := by simpa only [LabelCheck.ctCheck, except_bind_ok] using hchk
  simp only [callLabel] at hcl
  cases hown : lctx₁.labels (.fn sym) with | none => simp [hown, LabelCheck.refuse] at hcl | some own =>
  obtain ⟨ls, hls, hcl⟩ := by simpa only [hown, except_bind_ok] using hcl
  split at hcl; · simp [LabelCheck.refuse] at hcl
  split at hcl; · simp [LabelCheck.refuse] at hcl
  rename_i hslices; split at hcl; · simp [LabelCheck.refuse] at hcl
  rename_i hflows; let inst := instOf own.paramTreesList ls
  have hsfit : slicesFit own.slices sig.params = true := by simpa using hslices
  have hflows' : flowsAll ls (own.paramTreesList.map (·.at inst)) = true := by simpa using hflows
  have hfn := rctx.fcallees.fns sym sig (by simp [Lower.callSites]) f₁.world f₂.world passed₁ passed₂
    ((hidden.words ++ words).map (·.eval f₁.frame)) ((hidden.words ++ words).map (·.eval f₂.frame))
    f₁.mem f₂.mem conv (own.paramTreesList.map (·.at inst)) own.slices convOk
    (by rw [← flowsAll_length hflows']; exact argLabels_length hls)
    (by simp only [slicesFit, Bool.and_eq_true] at hsfit; exact of_decide_eq_true hsfit.1)
    (fun _ h' => by rw [hown] at h'; cases h'; exact ⟨inst, rfl, rfl⟩) (fun h' => by rw [hown] at h'; cases h')
    (ct.rel.passed_agree t₂ rfl hls hflows' hv₁ hv₂ hp₁ hp₂)
    (ShapeAgree.congr (fun k => (LabelSound.slicesFit_iff hsfit k).symm)
      (ct.rel.passed_shape t₁ t₂ hls hv₁ hv₂ hp₁ hp₂))
    hworld (by simpa [List.map_map, Function.comp_def] using hview₁)
    (by simpa [List.map_map, Function.comp_def] using hview₂)
  cases he₁ : lctx₁.ctx.env sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
  | none => rw [he₁] at hf₁; cases hf₁ | some out₁ =>
  cases he₂ : lctx₂.ctx.env sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem with
  | none => rw [he₂] at hf₂; cases hf₂ | some out₂ =>
  obtain ⟨hlen₁, -⟩ := finishCall_normal_eq (st := f₁) (dsts := dsts) (out := out₁) (by rw [he₁] at hf₁; exact hf₁)
  obtain ⟨hlen₂, -⟩ := finishCall_normal_eq (st := f₂) (dsts := dsts) (out := out₂) (by rw [he₂] at hf₂; exact hf₂)
  cases hl₁ : lctx₁.fnLeak sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
  | none => exact absurd hl₁ hfn.2
  | some sub =>
    exact ⟨n₁ + 1, n₂ + 1, .call sym :: sub,
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, hlen₁, hl₁,
           ↓reduceIte, Bool.false_eq_true, Option.map_some],
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, hlen₂, hfn.1.symm.trans hl₁,
           ↓reduceIte, Bool.false_eq_true, Option.map_some]⟩

private theorem callStmt_sameLeak {retTree : LabelTree} {cells : List LabelCheck.Cell}
    {out : LabelCheck.Out} {scope : Lower.Scope} {a₀ a₅ a₆ : Alloc}
    {st₁ st₂ st₁' st₂' : Core.State} {fst₁ fst₂ f₁ f₂ f₁' f₂' : Flat.State 64}
    {callee : Callee} {sig : Sig} {args : List Atom} {conv : Convention}
    {callStmt : Flat.Stmt} {words : List Flat.Operand} {hidden : Hidden} {dsts : List Nat}
    {vals₁ vals₂ passed₁ passed₂ : List Val} {r₁_core r₂_core : CallResult} {out₁_c out₂_c : Core.Outcome}
    (rctx : CtRunCtx run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call callee sig args))
    (ct : CtInv run₁ run₂ lctx₁ lctx₂ cells scope a₀ st₁ st₂ fst₁ fst₂)
    (ev₁ : (Exp.call callee sig args).eval run₁.core st₁ = some out₁_c)
    (ev₂ : (Exp.call callee sig args).eval run₂.core st₂ = some out₂_c)
    (ht₁ : ∀ x ∈ Borrow.NoAlias.visits run₁.core (.call callee sig args) st₁, TypeSound.Typed run₁.core x)
    (ht₂ : ∀ x ∈ Borrow.NoAlias.visits run₂.core (.call callee sig args) st₂, TypeSound.Typed run₂.core x)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.call callee sig args) = .ok out)
    (convOk : Convention.ofSig .w64 sig = .ok conv)
    (stmtOk : callStmtOf scope callee hidden.words words dsts a₅ = .ok (callStmt, a₆))
    (hv₁ : args.mapM (Atom.eval .w64 st₁.cells) = some vals₁)
    (hv₂ : args.mapM (Atom.eval .w64 st₂.cells) = some vals₂)
    (hp₁ : st₁.passArgs sig.params vals₁ = some passed₁)
    (hp₂ : st₂.passArgs sig.params vals₂ = some passed₂)
    (hc₁ : run₁.core.call callee sig passed₁ st₁.world = some r₁_core)
    (hc₂ : run₂.core.call callee sig passed₂ st₂.world = some r₂_core)
    (hwb₁ : st₁.writeBack sig.params vals₁ r₁_core.finals = some st₁')
    (hwb₂ : st₂.writeBack sig.params vals₂ r₂_core.finals = some st₂')
    (hw₁_pre : f₁.world = st₁.world) (hw₂_pre : f₂.world = st₂.world)
    (hw₁_out : f₁'.world = r₁_core.world) (hw₂_out : f₂'.world = r₂_core.world)
    (hview₁ : (argsView .w64 f₁.mem conv.params sig.params passed₁
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₁.frame).toNat))).represents = true)
    (hview₂ : (argsView .w64 f₂.mem conv.params sig.params passed₂
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval f₂.frame).toNat))).represents = true)
    (r₁ : Reaches lctx₁.ctx callStmt f₁ f₁') (r₂ : Reaches lctx₂.ctx callStmt f₂ f₂') :
    SameLeak lctx₁ lctx₂ callStmt f₁ f₂ := by
  have hworld : publicTrace lctx₁.labels f₁.world = publicTrace lctx₁.labels f₂.world := by
    rw [hw₁_pre, hw₂_pre]; exact ct.rel.world
  have houtW₁ : out₁_c.state.world = r₁_core.world := by
    simp [Exp.eval, ct.inv₁.runOk.coreWidth, hv₁, hp₁, hc₁, hwb₁] at ev₁; subst ev₁; rfl
  have houtW₂ : out₂_c.state.world = r₂_core.world := by
    simp [Exp.eval, ct.inv₂.runOk.coreWidth, hv₂, hp₂, hc₂, hwb₂] at ev₂; subst ev₂; rfl
  have extEv : ∀ {w1' w2' : World}, w1' = r₁_core.world → w2' = r₂_core.world →
      (∃ ev, r₁_core.world = st₁.world ++ [ev]) → (∃ ev, r₂_core.world = st₂.world ++ [ev]) →
      ∃ ev₁' ev₂', w1'.reverse.head? = some ev₁' ∧ w2'.reverse.head? = some ev₂' ∧
        publicEvent lctx₂.labels ev₂' = publicEvent lctx₁.labels ev₁' := by
    intro w1' w2' hw1 hw2 ⟨ev₁', hev₁⟩ ⟨ev₂', hev₂⟩
    have lkk := rctx.lock hchk ct.rel ht₁ ht₂ (fun _ _ m => m) ev₁ ev₂
    have hw_eq := extern_world_eq ct.rel.world (by rw [← houtW₁, ← houtW₂]; exact lkk.rel.world) hev₁ hev₂
    exact ⟨ev₁', ev₂', by simp [hw1, hev₁], by simp [hw2, hev₂], by rw [← ct.hsl, hw_eq]⟩
  cases callee with
  | fn sym =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
    exact callStmt_sameLeak_fn rctx ct ht₁ ht₂ hchk convOk hv₁ hv₂ hp₁ hp₂ hworld hview₁ hview₂ r₁ r₂
  | externC sym =>
    obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk
    obtain ⟨n₁, hf₁⟩ := r₁; obtain ⟨n₂, hf₂⟩ := r₂
    cases n₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    cases n₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
    cases he₁ : lctx₁.ctx.env sym f₁.world ((hidden.words ++ words).map (·.eval f₁.frame)) f₁.mem with
    | none => rw [he₁] at hf₁; cases hf₁ | some out₁ =>
    cases he₂ : lctx₂.ctx.env sym f₂.world ((hidden.words ++ words).map (·.eval f₂.frame)) f₂.mem with
    | none => rw [he₂] at hf₂; cases hf₂ | some out₂ =>
    obtain ⟨hlen₁, hwo₁', -⟩ := finishCall_normal_eq (st := f₁) (dsts := dsts) (out := out₁)
      (by rw [he₁] at hf₁; exact hf₁)
    obtain ⟨hlen₂, hwo₂', -⟩ := finishCall_normal_eq (st := f₂) (dsts := dsts) (out := out₂)
      (by rw [he₂] at hf₂; exact hf₂)
    obtain ⟨ev₁', ev₂', h1, h2, hpe⟩ := extEv (hwo₁'.symm.trans hw₁_out) (hwo₂'.symm.trans hw₂_out)
      (callExtern_world_append (by simpa [Core.Ctx.call] using hc₁))
      (callExtern_world_append (by simpa [Core.Ctx.call] using hc₂))
    exact ⟨n₁ + 1, n₂ + 1, [.call sym, .extern (publicEvent lctx₁.labels ev₁')],
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, hlen₁, ↓reduceIte, h1],
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, hlen₂, ↓reduceIte, h2, hpe]⟩
  | syscall number =>
    have ⟨d, hsc⟩ : ∃ d, callStmt = .syscall (.imm number :: words) d := by
      simp only [callStmtOf] at stmtOk; split at stmtOk; · simp [M.refuse_ok] at stmtOk
      split at stmtOk
      · obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := by
          simpa [M.bind_ok, freshSlot_ok, M.pure_ok] using stmtOk
        exact ⟨_, rfl⟩
      · obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk; exact ⟨_, rfl⟩
      · simp [M.refuse_ok] at stmtOk
    subst hsc; obtain ⟨n₁, hf₁⟩ := r₁; obtain ⟨n₂, hf₂⟩ := r₂
    cases n₁ with | zero => simp [Flat.exec] at hf₁ | succ n₁ =>
    cases n₂ with | zero => simp [Flat.exec] at hf₂ | succ n₂ =>
    simp only [Flat.exec, Flat.execSimple] at hf₁ hf₂
    cases he₁ : lctx₁.ctx.syscalls.perform lctx₁.ctx.oracle f₁.world f₁.mem
        ((Flat.Operand.imm number :: words).map (·.eval f₁.frame)) with
    | none => rw [he₁] at hf₁; cases hf₁ | some out₁ =>
    cases he₂ : lctx₂.ctx.syscalls.perform lctx₂.ctx.oracle f₂.world f₂.mem
        ((Flat.Operand.imm number :: words).map (·.eval f₂.frame)) with
    | none => rw [he₂] at hf₂; cases hf₂ | some out₂ =>
    obtain ⟨hlen₁, hwo₁', -⟩ := finishCall_normal_eq (st := f₁) (dsts := [d]) (out := out₁)
      (by rw [he₁] at hf₁; exact hf₁)
    obtain ⟨hlen₂, hwo₂', -⟩ := finishCall_normal_eq (st := f₂) (dsts := [d]) (out := out₂)
      (by rw [he₂] at hf₂; exact hf₂)
    obtain ⟨ev₁', ev₂', h1, h2, hpe⟩ := extEv (hwo₁'.symm.trans hw₁_out) (hwo₂'.symm.trans hw₂_out)
      (callExtern_world_append (by simpa [Core.Ctx.call] using hc₁))
      (callExtern_world_append (by simpa [Core.Ctx.call] using hc₂))
    exact ⟨n₁ + 1, n₂ + 1, [.syscall, .extern (publicEvent lctx₁.labels ev₁')],
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₁, show out₁.results.length = 1 from hlen₁,
           ↓reduceIte, h1],
      by simp only [Flat.Stmt.leak, Flat.Stmt.leakSimple, he₂, show out₂.results.length = 1 from hlen₂,
           ↓reduceIte, h2, hpe]⟩

private theorem callStmt_frameAgree {pub : SlotSet} {ctx₁ ctx₂ : Flat.Ctx 64} {scope : Lower.Scope}
    {callee : Callee} {hw ws : List Flat.Operand} {dsts : List Nat} {a₄ a₅ a₆ : Alloc}
    {callStmt : Flat.Stmt} {f₁ f₂ f₁' f₂' : Flat.State 64}
    (hb : pub.Bounded a₄.nextSlot) (hdsts : ∀ d ∈ dsts, a₄.nextSlot ≤ d) (ha5 : a₄.nextSlot ≤ a₅.nextSlot)
    (stmtOk : callStmtOf scope callee hw ws dsts a₅ = .ok (callStmt, a₆)) (hag : FrameAgree pub f₁ f₂)
    (r₁ : Reaches ctx₁ callStmt f₁ f₁') (r₂ : Reaches ctx₂ callStmt f₂ f₂') : FrameAgree pub f₁' f₂' := by
  have step : ∀ {ctx : Flat.Ctx 64} {f f' : Flat.State 64}, Reaches ctx callStmt f f' →
      f'.frame.dataAddr = f.frame.dataAddr ∧ ∀ k, pub k → f'.frame.slots k = f.frame.slots k := by
    intro ctx f f' ⟨n, hn⟩; cases n with | zero => simp [Flat.exec] at hn | succ _ =>
    cases callee with
    | fn sym | externC sym =>
      obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk; simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.env sym f.world ((hw ++ ws).map (·.eval f.frame)) f.mem with
      | none => rw [he] at hn; cases hn | some _ =>
      obtain ⟨_, _, hda, hsl⟩ := finishCall_normal_eq (by rw [he] at hn; exact hn)
      exact ⟨hda, fun k hk => hsl k fun hm => by have := hb k hk; have := hdsts k hm; omega⟩
    | syscall number =>
      have ⟨d, hd, hsc⟩ : ∃ d, a₄.nextSlot ≤ d ∧ callStmt = .syscall (.imm number :: ws) d := by
        simp only [callStmtOf] at stmtOk; split at stmtOk; · simp [M.refuse_ok] at stmtOk
        split at stmtOk
        · obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, _⟩ := by
            simpa [M.bind_ok, freshSlot_ok, M.pure_ok] using stmtOk
          exact ⟨a₅.nextSlot, ha5, rfl⟩
        · obtain ⟨rfl, _⟩ := M.pure_ok.1 stmtOk; exact ⟨_, hdsts _ (by simp), rfl⟩
        · simp [M.refuse_ok] at stmtOk
      subst hsc; simp only [Flat.exec, Flat.execSimple] at hn
      cases he : ctx.syscalls.perform ctx.oracle f.world f.mem
          ((Flat.Operand.imm number :: ws).map (·.eval f.frame)) with
      | none => rw [he] at hn; cases hn | some _ =>
      obtain ⟨_, _, hda, hsl⟩ := finishCall_normal_eq (by rw [he] at hn; exact hn)
      exact ⟨hda, fun k hk => hsl k fun hm => by
        simp only [List.mem_singleton] at hm; subst hm; have := hb k hk; omega⟩
  obtain ⟨hda₁, hsl₁⟩ := step r₁; obtain ⟨hda₂, hsl₂⟩ := step r₂
  exact ⟨hda₁.trans (hag.1.trans hda₂.symm), fun k hk => (hsl₁ k hk).trans ((hag.2 k hk).trans (hsl₂ k hk).symm)⟩

private theorem freshSlots_range : ∀ n a ds a', ((List.range n).mapM fun _ => freshSlot) a = .ok (ds, a') →
    ds = (List.range n).map (a.nextSlot + ·) ∧ a' = { a with nextSlot := a.nextSlot + n }
  | 0, _, _, _, h => by obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h; exact ⟨rfl, by simp⟩
  | n + 1, a, _, _, h => by
    rw [List.range_succ, List.mapM_append] at h
    obtain ⟨_, _, h1, _, _, h2, rfl, rfl⟩ := by simpa only [M.bind_ok, M.pure_ok] using h
    obtain ⟨rfl, rfl⟩ := freshSlots_range n a _ _ h1
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
      simpa only [List.mapM_cons, List.mapM_nil, M.bind_ok, freshSlot_ok, M.pure_ok] using h2
    exact ⟨by simp [List.range_succ], by simp [Nat.add_assoc]⟩

private theorem call_keepsRefs {retTree : LabelTree} {cells : List LabelCheck.Cell} {out : LabelCheck.Out}
    {env : Oracle → Core.Env} {o : Oracle} {callee : Callee} {sig : Sig} {args : List Atom}
    {st st' : Core.State} {vals passed : List Val} {rc : CallResult}
    (envOk : EnvLabelled lctx₁.labels env)
    (hchk : LabelCheck.ctCheck ⟨lctx₁.labels, retTree⟩ cells false (.call callee sig args) = .ok out)
    (holds : LabelSound.Holds cells st) (hv : args.mapM (Atom.eval .w64 st.cells) = some vals)
    (hp : st.passArgs sig.params vals = some passed)
    (hc : ({ width := .w64, env := env o, oracle := o } : Core.Ctx).call callee sig passed st.world = some rc)
    (hwb : st.writeBack sig.params vals rc.finals = some st') : KeepsRefs cells st st' := by
  obtain ⟨_, hcl, _⟩ := checkMode_call (mode := none) (ctCheck_implies_check _ _ _ _ _ hchk)
  obtain ⟨_, _, _, hls, _⟩ := callLabel_ok hcl; have each := holds.args hv hls
  have passedFree := holds.passArgs (fun i ty v hty hv' => by
    obtain ⟨_, _, _, _, _, _, byRef, byVal⟩ := each i ty v hty hv'
    exact ⟨fun e => by
      obtain ⟨p, tc, pts, lt, lab, tref, _⟩ := byRef e
      exact ⟨p, tc.label.atPath p.sel, pts, tc, lt, lab, tref, rfl⟩, byVal⟩) hp
  have hfin : ∀ f ∈ rc.finals, Borrow.NoAlias.refFree f = true := by
    cases callee with
    | fn sym => exact (envOk.refFree sym _ _ _ rc passedFree hc).2
    | externC _ | syscall _ =>
      exact (Borrow.NoAlias.callExtern_refFree (by simpa only [Core.Ctx.call] using hc)).2
  exact writeBack_keeps_refs holds (fun i ty v hty ex hv' => by
    obtain ⟨_, _, _, _, _, _, byRef, _⟩ := each i ty v hty hv'
    obtain ⟨p, tc, pts, lt, lab, tref, _⟩ := byRef (isByRef_of_isExclusive ex)
    exact ⟨p, tc.label.atPath p.sel, pts, tc, lt, lab, tref, rfl⟩) hfin hwb

private theorem call_mkView {run : Run .w64} {low : Lowered} {chk : Checked}
    {callee : Callee} {sig : Sig} {args : List Atom} {conv : Convention} {cCall : Bool}
    {argCode : Flat.Stmt} {words : List Flat.Operand} {hidden : Hidden} {a₃ a₄ : Alloc}
    {st : Core.State} {fst fstA fstH : Flat.State 64} {vals passed : List Val}
    (hsw : low.scope.width = .w64) (tyEq : chk.ty = some sig.result)
    (checked : Check.checkArgs chk.ctx sig.params args = .ok ())
    (convOk : Convention.ofSig .w64 sig = .ok conv)
    (argsOk : argsWords low.scope cCall conv.params args low.before = .ok ((argCode, words), a₃))
    (hidOk : hiddenOf low.scope sig conv.result low.dest a₃ = .ok (hidden, a₄))
    (b : Before run low chk (.call callee sig args) st fst)
    (hv : args.mapM (Atom.eval .w64 st.cells) = some vals)
    (hp : st.passArgs sig.params vals = some passed)
    (rA : Reaches run.flat argCode { fst with cost := fst.cost + 1 } fstA)
    (rH : Reaches run.flat hidden.code fstA fstH) :
    (argsView .w64 fstH.mem conv.params sig.params passed
      (Lower.paramWords conv ((hidden.words ++ words).map fun op => (op.eval fstH.frame).toNat))).represents =
      true := by
  obtain ⟨paramsOk, _⟩ := ofSig_parts convOk
  have gArgs := grows_argsWords _ _ _ _ _ _ _ argsOk
  have gHid := grows_hiddenOf low.scope sig conv.result low.dest _ _ _ hidOk
  obtain ⟨fstA', rA', freshA, belowA, holdsA⟩ :=
    argsWords_holds ⟨(b.start tyEq).inv, ⟨chk.ctx, b.agrees, checked⟩, ⟨0, paramsOk⟩, hv⟩ argsOk
  obtain rfl := reaches_det rfl rA rA'
  have invA := (freshA.inv (b.start tyEq).inv).realloc ((b.start tyEq).inv.allocated.grow gArgs)
  obtain ⟨freshH, hpw⟩ := hidden_onlyFresh hsw hidOk rH
  have sound := (b.sound _ (visits_self _ _ _)).1
  simp only [Borrow.NoAlias.Visit.sound, Bool.and_eq_true, hv] at sound
  obtain ⟨w', hp', hcv⟩ := callView_holds (sig := ⟨sig.params, .unit⟩) (conv := ⟨conv.params, .none⟩) (hw := [])
    ((freshH.inv invA).realloc (invA.allocated.grow gHid))
    (by simp [Convention.ofSig, paramsOk, ResultClass.ofTy, Ty.holdsRef, bind, Except.bind, pure, Except.pure])
    ((freshH.operands belowA).symm ▸ holdsA) (by simp [HiddenWords]) sound.2
  obtain rfl : passed = w' := by
    have hp_eq : st.tick.passArgs sig.params vals = st.passArgs sig.params vals := by
      simpa [Core.State.tick, Core.State.addSteps] using
        Core.State.addSteps_passArgs (st := st) (d := 1) sig.params vals
    rw [hp_eq, hp] at hp'; exact Option.some.inj hp'
  have hcv' := congrArg CallView.represents hcv
  simp only [callView, List.nil_append, Lower.paramWords, Bool.and_eq_true] at hcv'
  simpa only [List.map_append, hpw] using hcv'.1.1.2

private theorem call_sameLeak {callee : Callee} {sig : Sig} {args : List Atom} :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ (.call callee sig args) := by
  intro _ cells _ low chk st₁ st₂ fst₁ fst₂ _ _ ct rctx r₁ r₂ hchk _ hd _
  obtain ⟨tyEq, checked⟩ := typed_call r₁.before.typed; have hsw := ct.inv₁.scopeWidth
  obtain ⟨_, _, callOk, codeEq, rfl⟩ := by simpa only [lowerExp_call, M.bind_ok, M.pure_ok] using r₁.before.lowered
  delta Millipede.Lower.lowerCall at callOk; rw [hsw] at callOk
  cases convOk : Convention.ofSig .w64 sig with
  | error _ => simp [convOk, M.bind_ok, M.refuse_ok] at callOk | ok conv =>
  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨argCode, words⟩, a₃, argsOk, hidden, a₄, hidOk, dsts, a₅, dstsM,
    callStmt, a₆, stmtOk, resultCode, a₇, resOk, callEq, rfl⟩ := by
    simpa only [convOk, M.bind_ok, M.pure_ok] using callOk
  obtain ⟨dstsEq, a5Eq⟩ := freshSlots_range conv.resultWords a₄ dsts a₅ dstsM
  have ev₁ := r₁.eval; have ev₂ := r₂.eval
  simp only [Exp.eval, ct.inv₁.runOk.coreWidth, ct.inv₂.runOk.coreWidth] at ev₁ ev₂
  cases hv₁ : List.mapM (Atom.eval .w64 st₁.cells) args <;> simp [hv₁] at ev₁; rename_i vals₁
  cases hv₂ : List.mapM (Atom.eval .w64 st₂.cells) args <;> simp [hv₂] at ev₂; rename_i vals₂
  cases hp₁ : st₁.passArgs sig.params vals₁ <;> simp [hp₁] at ev₁; rename_i passed₁
  cases hp₂ : st₂.passArgs sig.params vals₂ <;> simp [hp₂] at ev₂; rename_i passed₂
  cases hc₁ : run₁.core.call callee sig passed₁ st₁.world <;> simp [hc₁] at ev₁; rename_i rc₁
  cases hc₂ : run₂.core.call callee sig passed₂ st₂.world <;> simp [hc₂] at ev₂; rename_i rc₂
  obtain ⟨st₁', hwb₁, hout₁⟩ := ev₁; obtain ⟨st₂', hwb₂, hout₂⟩ := ev₂; subst hout₁ hout₂
  obtain ⟨fuel₁, fin₁⟩ := r₁.finish; obtain ⟨fuel₂, fin₂⟩ := r₂.finish
  obtain ⟨fstEnd₁, hfe₁, _, invEnd₁, _⟩ := finish_normal_inv fin₁
  obtain ⟨fstEnd₂, hfe₂, _, invEnd₂, _⟩ := finish_normal_inv fin₂
  have gArgs := grows_argsWords _ _ _ _ _ _ _ argsOk
  have gStmt := grows_callStmtOf low.scope callee hidden.words words dsts _ _ _ stmtOk
  have hdsts_ge : ∀ d ∈ dsts, a₄.nextSlot ≤ d := fun d hm => by rw [dstsEq] at hm; simp at hm; omega
  have sfArgs := safe_argsWords (pub := .ofDest low.dest) hsw hd.bounded argsOk
  obtain ⟨pub', sfHid, _, hbP, sfOut, hhidDest⟩ := safe_hiddenOf hsw
    (SlotSet.bounded_mono hd.bounded gArgs.slots) (fun _ _ hdp => by simp [hdp])
    (fun g hdp => Nat.lt_of_lt_of_le (hd.2 g hdp) gArgs.slots) hidOk
  have sfTail : SafeFlat pub' (seqs [maskOf .w64 sig.result dsts, resultCode, hidden.copyOut])
      (pub'.clear (destWrites low.dest)) := by
    refine (safe_maskOf (ty := sig.result) hbP hdsts_ge).seq ((safe_resultCodeOf
      (SlotSet.bounded_mono hbP (Nat.le_trans (by simp [a5Eq]) gStmt.slots)) hhidDest resOk).seq ?_)
    cases hcr : conv.result with
    | hidden _ =>
      have hhd : hidden.dest = .none := by
        simp only [hiddenOf, hcr, M.bind_ok, M.pure_ok] at hidOk
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨rfl⟩, _⟩ := hidOk; rfl
      exact sfOut.weaken (fun k hk => ⟨hk, by simp [hhd, destWrites]⟩) (fun _ _ h => h) (fun _ h => h)
    | none | words _ _ =>
      have hco : hidden.copyOut = .skip := by
        simp only [hiddenOf, hcr, M.pure_ok] at hidOk; obtain ⟨rfl, _⟩ := hidOk; rfl
      have hhd : hidden.dest = low.dest := by
        simp only [hiddenOf, hcr, M.pure_ok] at hidOk; obtain ⟨rfl, _⟩ := hidOk; rfl
      rw [hco, hhd]; exact .skip
  refine ⟨by
      simpa [RefAgree, Outcome.value] using ct.refAgree.of_keepsRefs
        (call_keepsRefs rctx.envOk hchk ct.rel.holds₁ hv₁ hp₁ (rctx.env₁ ▸ hc₁) hwb₁)
        (call_keepsRefs rctx.envOk hchk ct.rel.holds₂ hv₂ hp₂ (rctx.env₂ ▸ hc₂) hwb₂), ?_⟩
  have rAll₁ : Reaches lctx₁.ctx
      (seqs [.tick 1, argCode, hidden.code, callStmt, maskOf .w64 sig.result dsts, resultCode, hidden.copyOut])
      fst₁ fstEnd₁ := by
    simp only [seqs] at callEq ⊢; rw [callEq, codeEq]; exact ⟨fuel₁, ct.ctx₁ ▸ hfe₁⟩
  have rAll₂ : Reaches lctx₂.ctx
      (seqs [.tick 1, argCode, hidden.code, callStmt, maskOf .w64 sig.result dsts, resultCode, hidden.copyOut])
      fst₂ fstEnd₂ := by
    simp only [seqs] at callEq ⊢; rw [callEq, codeEq]; exact ⟨fuel₂, ct.ctx₂ ▸ hfe₂⟩
  rw [← codeEq, ← callEq]; simp only [seqs] at rAll₁ rAll₂ ⊢
  exact SameLeak.tick_tail rAll₁ rAll₂ fun r₁' r₂' =>
    SameLeak.seq_safe sfArgs (hd.frameAgree ct.dataAddrEq) r₁' r₂' fun fstA₁ fstA₂ rA₁ rA₂ hagA r₁' r₂' =>
      SameLeak.seq_safe sfHid hagA r₁' r₂' fun fstH₁ fstH₂ rH₁ rH₂ hagH r₁' r₂' => by
        obtain ⟨fstC₁, rC₁, rTail₁⟩ := Reaches.seq_inv r₁'
        obtain ⟨fstC₂, rC₂, rTail₂⟩ := Reaches.seq_inv r₂'
        exact SameLeak.seq_normal rC₁ rC₂
          (callStmt_sameLeak rctx ct r₁.eval r₂.eval r₁.typed r₂.typed hchk convOk stmtOk hv₁ hv₂ hp₁ hp₂
            hc₁ hc₂ hwb₁ hwb₂
            ((SafeFlatBr.reaches_world sfHid rH₁).trans
              ((SafeFlatBr.reaches_world sfArgs rA₁).trans ct.inv₁.tick.world))
            ((SafeFlatBr.reaches_world sfHid rH₂).trans
              ((SafeFlatBr.reaches_world sfArgs rA₂).trans ct.inv₂.tick.world))
            ((SafeFlatBr.reaches_world sfTail rTail₁).symm.trans invEnd₁.world)
            ((SafeFlatBr.reaches_world sfTail rTail₂).symm.trans invEnd₂.world)
            (call_mkView hsw tyEq checked convOk argsOk hidOk r₁.before hv₁ hp₁
              (ct.ctx₁.symm ▸ rA₁) (ct.ctx₁.symm ▸ rH₁))
            (call_mkView hsw tyEq checked convOk argsOk hidOk r₂.before hv₂ hp₂
              (ct.ctx₂.symm ▸ rA₂) (ct.ctx₂.symm ▸ rH₂)) rC₁ rC₂)
          (SafeFlatBr.reaches sfTail
            (callStmt_frameAgree hbP hdsts_ge (by simp [a5Eq]) stmtOk hagH rC₁ rC₂) rTail₁ rTail₂).1

mutual
private theorem exp_sameLeak (e : Exp) : SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e := by
  cases e with
  | brk => exact safeFlat_leaf_sameLeak (.inl rfl)
  | cont => exact safeFlat_leaf_sameLeak (.inr (.inl rfl))
  | atom a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inl ⟨a, rfl⟩)))
  | ret a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inl ⟨a, rfl⟩))))
  | un op ty a => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inl ⟨op, ty, a, rfl⟩)))))
  | len p => exact safeFlat_leaf_sameLeak (.inr (.inr (.inr (.inr (.inr ⟨p, rfl⟩)))))
  | mk ty args => exact mk_ctor_sameLeak (.inl ⟨ty, args, rfl⟩)
  | ctor ty tag pay => exact mk_ctor_sameLeak (.inr ⟨ty, tag, pay, rfl⟩)
  | bin _ _ _ _ => exact bin_sameLeak | checked _ _ _ _ => exact checked_sameLeak
  | read _ => exact read_sameLeak | call _ _ _ => exact call_sameLeak
  | seq a b => exact seq_sameLeak (exp_sameLeak a) (exp_sameLeak b)
  | ite _ t e => exact ite_sameLeak (exp_sameLeak t) (exp_sameLeak e)
  | assign _ rhs => exact assign_sameLeak (exp_sameLeak rhs)
  | borrow _ _ | borrow2 _ _ | slice _ _ _ _ =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk; simp [LabelCheck.ctCheck, LabelCheck.refuse] at hchk
  | letIn _ bound body => exact letIn_sameLeak (exp_sameLeak bound) (exp_sameLeak body)
  | matchEnum _ arms => exact matchEnum_sameLeak (arms_sameLeak_all arms)
  | switch _ _ arms dflt => exact switch_sameLeak (arms_sameLeak_all arms) (exp_sameLeak dflt)
  | loop _ _ _ _ body => exact loop_sameLeak (exp_sameLeak body)

private theorem arms_sameLeak_all : (arms : ExpList) → SameLeakArmsHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ arms
  | .nil => trivial | .cons a rest => ⟨exp_sameLeak a, arms_sameLeak_all rest⟩
end

end Helpers

public theorem lowerExp_sameLeak {run₁ run₂ : Run .w64} {lctx₁ lctx₂ : Flat.LeakCtx 64}
    {env : Oracle → Core.Env} {o₁ o₂ : Oracle} (e : Exp) :
    SameLeakHyp run₁ run₂ lctx₁ lctx₂ env o₁ o₂ e :=
  exp_sameLeak e

end Millipede.LowerCt
