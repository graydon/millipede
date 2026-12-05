module

public import Millipede.Core.Denote
public import Millipede.Extern.SysCost

@[expose] public section

/-!
# Cost

A `CostModel costModel` holds one constant per construct. It is a variable in every theorem, and
each backend supplies its own model and proves that its code stays within it.
`Exp.cost costModel hb e` is a static bound computed from the syntax, in which a conditional is
bounded by the larger of its branches and a loop by `n` full iterations.
`Exp.exec oracle S costModel C hb e env w` is an instrumented semantics, which computes the value
and the world independently of `denote` and counts the steps of the path actually taken, charging
each construct as it runs. `Exp.exec_sound` proves that, for every oracle, environment and world,
`exec` agrees with `denote` and takes at most `cost` steps.

A construct that copies a value pays `costModel.word` for each 64-bit word of it on top of its
constant. This applies to the result of an atom or a constructor, a call's arguments and result, a
place read or write, the scrutinee of a `match` or `case`, whose payload is copied into the arm, and
a loop's accumulator. Each place selector pays `costModel.place`, each memory operation pays
`costModel.mem`, and an extern call pays `costModel.ext` for the code that makes it. The kernel's
work for the call is the declared cost `costModel.sys`, a function of the call's event, which the
top-level step bound adds to the program's own steps.

Nothing is charged for a value that is not copied. A conditional's arms write their values where the
conditional's value goes, so the join itself is free. A reference is the place's address, or two
addresses for a pair of places, so a borrow pays `costModel.ref` and its address computation, and a
call passes each `&` or `&mut` argument for `costModel.ref` and its selectors. The body of a borrow
or of a call with references writes its result where the continuation's variable lives.

The mode `hb : Hb` says how the value of a term reaches its consumer. A function with `&mut`
parameters returns their final values with its result, a mutable borrow's body returns the
borrowed value, and a loop body returns the variables it writes with its accumulator. These
components are handed back in place, so in mode `split` a tail constructor pays only for its first
argument. The reactor step hands back its root in place when every tail of it is the root's
variable, which is mode `whole`, and such a tail atom pays no words.

## Theorem map

The headline theorem is `Exp.exec_sound`, which `Exp.exec_val`, `Exp.exec_world` and
`Exp.exec_steps_le` split into its three parts for callers. Its loop case rests on
`loopExec_sound`, which compares the instrumented loop driver with the value semantics' driver
iteration by iteration. `Program.stepSteps_le_stepCost` and the compiler's cost proofs cite
`Exp.exec_steps_le`.
-/

namespace Millipede

variable {fnSigs : List FSig} {calleeSems : FEnv fnSigs} {calleeCosts : CostEnv fnSigs}

/-- One cost constant per construct, which prices each step of the instrumented semantics. This is
data, and each backend supplies its own model. -/
structure CostModel where
  /-- a term that is an atom, a variable or a literal -/
  atom : Nat
  /-- a `let` binding -/
  let_ : Nat
  /-- a conditional -/
  ite : Nat
  /-- arithmetic, bitwise and comparison primitives -/
  prim : Nat
  /-- division and remainder -/
  div : Nat
  /-- loop entry -/
  loop : Nat
  /-- per-iteration overhead of a loop -/
  iter : Nat
  /-- a call of a function -/
  call : Nat
  /-- `ok` and `err` -/
  ctor : Nat
  /-- one `match` on a `Result` or one `case` step on an enum -/
  match_ : Nat
  /-- the code that makes an extern call, apart from the kernel's work -/
  ext : Nat
  /-- per 64-bit word moved or copied -/
  word : Nat
  /-- per place selector, which is a field, an index, a cell, a slice or an element -/
  place : Nat
  /-- a memory operation, which is a read, an assignment, `put`, `take` or a guard -/
  mem : Nat
  /-- making a reference by a borrow or by passing one `&` or `&mut` argument, which is one
  address or two, whatever the width of the referenced value -/
  ref : Nat
  /-- the kernel's declared work for each system call, which no construct is charged; the
  machine's work and the amplification bound count it per event -/
  sys : SysCost := .std
deriving Repr

/-- The words moved when a value of type `t` is copied, which is the width of its shape. -/
abbrev Ty.words (t : Ty) : Nat := t.data.shape.words

/-- The words occupied by values of the types in a context. -/
def ctxWords : List Ty → Nat
  | [] => 0
  | t :: ts => t.data.shape.words + ctxWords ts

@[simp] theorem ctxWords_nil : ctxWords [] = 0 := rfl
@[simp] theorem ctxWords_cons (t : Ty) (ts : List Ty) :
    ctxWords (t :: ts) = t.words + ctxWords ts := rfl
@[simp] theorem Ty.words_u64 : Ty.u64.words = 1 := rfl
@[simp] theorem Ty.words_bool : Ty.bool.words = 1 := rfl
@[simp] theorem Ty.words_unit : Ty.unit.words = 0 := rfl
@[simp] theorem Ty.words_result (ε α : Ty) :
    (Ty.result ε α).words = 1 + max ε.words α.words := by
  simp only [Ty.words, Data.shape, Shape.words, Shape.wordsMax]
  omega

/-- The number of selectors of the places a guard tests. -/
def Guard.depth {varTypes : List Ty} : Guard varTypes → Nat
  | .valid p _ => p.depth

/-- The words of the owned arguments of a call, which are copied into the callee's frame.
Reference arguments are addresses and cost only their selectors and a constant each. -/
def RArgs.ownWords {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat
  | _, _, .nil => 0
  | _, _, .own (t := t) _ as => t.words + as.ownWords
  | _, _, .shr _ as => as.ownWords
  | _, _, .mut _ as => as.ownWords

/-- The number of reference arguments of a call. -/
def RArgs.refs {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat
  | _, _, .nil => 0
  | _, _, .own _ as => as.refs
  | _, _, .shr _ as => as.refs + 1
  | _, _, .mut _ as => as.refs + 1

/-- The cost of passing the arguments of a call. Each owned argument costs its words, and each
reference argument costs `costModel.ref` and `costModel.place` per selector. -/
def RArgs.cost {varTypes : List Ty} {ps os : List Ty} (costModel : CostModel) (as : RArgs varTypes ps os) : Nat :=
  as.depth * costModel.place + as.refs * costModel.ref + as.ownWords * costModel.word

/-- The cost of passing the slice arguments of an extern call, each of which is an address and a
length and costs `costModel.ref` and `costModel.place` per selector. -/
def EArgs.cost {varTypes : List Ty} {ps : List ExtParam} (costModel : CostModel) (as : EArgs varTypes ps) : Nat :=
  costModel.place * as.depth + costModel.ref * as.slices

/-- The cost of one primitive under `costModel`. -/
def Prim.cost {ps : List Ty} {r : Ty} (costModel : CostModel) : Prim ps r → Nat
  | .udiv => costModel.div
  | .umod => costModel.div
  | .udivNz => costModel.div
  | .umodNz => costModel.div
  | .divW => costModel.div
  | .modW => costModel.div
  | .divWrap => costModel.div
  | .modWrap => costModel.div
  | _ => costModel.prim

/-- How the value of a term reaches its consumer, which decides what its tail copies:
* `copy`: the value is written where its consumer reads it;
* `whole x`: the value is variable `x`'s, handed back in place, and nothing is copied;
* `split`: the value is a pair or tuple whose first component is written and whose other
  components, the final values of `&mut` parameters or of loop-carried variables, are handed back
  in place. -/
inductive Hb where
  | copy
  | whole (x : Nat)
  | split
deriving DecidableEq, Repr

/-- The mode under one more binder. -/
def Hb.up : Hb → Hb
  | .whole x => .whole (x + 1)
  | h => h

/-- `split` when some component is handed back in place, and `copy` otherwise. -/
def Hb.of (b : Bool) : Hb := if b then .split else .copy

/-- The words that a tail atom of type `t` copies. -/
def Hb.atomW (t : Ty) : Hb → Nat
  | .whole _ => 0
  | _ => t.words

/-- The words that a tail constructor of type `t` with argument types `ps` copies: in mode `split`
only its first argument. -/
def Hb.mkW (ps : List Ty) (t : Ty) : Hb → Nat
  | .split => match ps with
    | p :: _ => p.words
    | [] => t.words
  | _ => t.words

@[simp] theorem Hb.up_copy : Hb.copy.up = .copy := rfl
@[simp] theorem Hb.up_split : Hb.split.up = .split := rfl
@[simp] theorem Hb.up_whole (x : Nat) : (Hb.whole x).up = .whole (x + 1) := rfl

/-- Every tail of the term is variable `x`, through `let`, branches and the continuations of
statements, so that its value is that variable's and can be handed back in place. -/
def Exp.tailVar : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Nat → Bool
  | _, _, .atom (.var m), x => m.idx == x
  | _, _, .let_ _ e₂, x => e₂.tailVar (x + 1)
  | _, _, .ite _ e₁ e₂, x => e₁.tailVar x && e₂.tailVar x
  | _, _, .match_ _ eE eO, x => eE.tailVar (x + 1) && eO.tailVar (x + 1)
  | _, _, .assign _ _ k, x => k.tailVar x
  | _, _, .case _ _ eP eQ, x => eP.tailVar (x + 1) && eQ.tailVar (x + 1)
  | _, _, .put _ _ _ k, x => k.tailVar x
  | _, _, .take (dflt := _) _ _ k, x => k.tailVar (x + 1)
  | _, _, .borrowShr _ _ k, x => k.tailVar (x + 1)
  | _, _, .borrowMut _ _ k, x => k.tailVar (x + 1)
  | _, _, .borrowMut2 _ _ k, x => k.tailVar (x + 1)
  | _, _, .callRefB _ _ _ _ k, x => k.tailVar (x + 1)
  | _, _, .callRef _ _ k, x => k.tailVar (x + 1)
  | _, _, .extMut _ _ k, x => k.tailVar (x + 1)
  | _, _, .loop _ _ _ _ _ k, x => k.tailVar (x + 1)
  | _, _, _, _ => false

/-- The static step bound of a term, computed from syntax. A call by name is charged its callee's
bound in the cost environment `calleeCosts`. -/
def Exp.cost (costModel : CostModel) (calleeCosts : CostEnv fnSigs) : {varTypes : List Ty} → {t : Ty} → Hb → Exp fnSigs varTypes t → Nat
  | _, _, hb, .atom (t := t) _ => costModel.atom + hb.atomW t * costModel.word
  | _, _, hb, .let_ e₁ e₂ => costModel.let_ + e₁.cost costModel calleeCosts .copy + e₂.cost costModel calleeCosts hb.up
  | _, _, hb, .ite _ e₁ e₂ => costModel.ite + max (e₁.cost costModel calleeCosts hb) (e₂.cost costModel calleeCosts hb)
  | _, _, _, .prim p _ => p.cost costModel
  | _, _, _, .callB (ps := ps) (r := r) _ body _ =>
    costModel.call + (ctxWords ps + r.words) * costModel.word + body.cost costModel calleeCosts .copy
  | _, _, _, .ok (ε := ε) (α := α) _ => costModel.ctor + (Ty.result ε α).words * costModel.word
  | _, _, _, .err (ε := ε) (α := α) _ => costModel.ctor + (Ty.result ε α).words * costModel.word
  | _, _, hb, .match_ (ε := ε) (α := α) _ eE eO =>
    costModel.match_ + (Ty.result ε α).words * costModel.word + max (eE.cost costModel calleeCosts hb.up) (eO.cost costModel calleeCosts hb.up)
  | _, _, _, .ext _ args => costModel.ext + args.cost costModel
  | _, _, hb, .extMut _ args k => costModel.ext + args.cost costModel + k.cost costModel calleeCosts hb.up
  | _, _, hb, .mk (ps := ps) (t := t) _ _ => costModel.ctor + hb.mkW ps t * costModel.word
  | _, _, _, .read (t := t) p => costModel.mem + p.depth * costModel.place + t.words * costModel.word
  | _, _, hb, .assign (t := t) p _ k => costModel.mem + p.depth * costModel.place + t.words * costModel.word + k.cost costModel calleeCosts hb
  | _, _, hb, .case (t := t) _ _ eP eQ =>
    costModel.match_ + t.words * costModel.word + max (eP.cost costModel calleeCosts hb.up) (eQ.cost costModel calleeCosts hb.up)
  | _, _, hb, .put (t := t) p _ _ k =>
    costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + k.cost costModel calleeCosts hb
  | _, _, hb, .take (t := t) (dflt := _) p _ k =>
    costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + k.cost costModel calleeCosts hb.up
  | _, _, hb, .borrowShr p body k =>
    costModel.ref + p.depth * costModel.place + body.cost costModel calleeCosts .copy + k.cost costModel calleeCosts hb.up
  | _, _, hb, .borrowMut p body k =>
    costModel.ref + p.depth * costModel.place + body.cost costModel calleeCosts .split + k.cost costModel calleeCosts hb.up
  | _, _, hb, .borrowMut2 p body k =>
    costModel.ref + p.depth * costModel.place + body.cost costModel calleeCosts .split + k.cost costModel calleeCosts hb.up
  | _, _, hb, .callRefB (os := os) _ _ body args k =>
    costModel.call + args.cost costModel + body.cost costModel calleeCosts (Hb.of !os.isEmpty) + k.cost costModel calleeCosts hb.up
  | _, _, _, .call (ps := ps) (r := r) m _ => costModel.call + (ctxWords ps + r.words) * costModel.word + (calleeCosts.get m).ceil
  | _, _, hb, .callRef m args k => costModel.call + args.cost costModel + (calleeCosts.get m).ceil + k.cost costModel calleeCosts hb.up
  | _, _, _, .guard g => costModel.mem + g.depth * costModel.place
  | _, _, hb, .loop (ts := ts) (s := s) n _ _ c body k =>
    costModel.loop + s.words * costModel.word +
      n * (costModel.iter + s.words * costModel.word + c.cost costModel calleeCosts .copy + body.cost costModel calleeCosts (Hb.of !ts.isEmpty)) +
      k.cost costModel calleeCosts hb.up

/-- The result of an instrumented run, which is the value, the world with its events, and the
number of steps taken. This is data, which `Exp.exec` returns. -/
structure Out (α : Type) where
  /-- the value of the term -/
  val : α
  /-- the world after the run, with the events it appended -/
  world : World
  /-- the steps of the path the run took, priced by the cost model -/
  steps : Nat

/-- The instrumented result `out` agrees with `reference`, the value and the world that the value
semantics computes, and took at most `bound` steps. This is proof-only evidence. -/
structure Out.Agrees {α : Type} (out : Out α) (reference : α × World) (bound : Nat) : Prop where
  /-- the value is the value semantics' value -/
  val : out.val = reference.1
  /-- the world is the value semantics' world -/
  world : out.world = reference.2
  /-- the steps are within the bound -/
  stepsLe : out.steps ≤ bound

/-- `Out.Agrees` as its three conjuncts, the form that `grind` and `simp` work with. -/
theorem Out.agrees_iff {α : Type} (out : Out α) (reference : α × World) (bound : Nat) :
    out.Agrees reference bound ↔
      out.val = reference.1 ∧ out.world = reference.2 ∧ out.steps ≤ bound :=
  ⟨fun h => ⟨h.val, h.world, h.stepsLe⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The instrumented loop driver, which charges `costModel.iter` for each iteration started. It
recurses structurally on `n`. -/
def loopExec {σ : Type} (costModel : CostModel) (cond : UInt64 → σ → World → Out Bool)
    (body : UInt64 → σ → World → Out σ) : Nat → Nat → σ → World → Out σ
  | 0, _, acc, w => ⟨acc, w, 0⟩
  | n + 1, i, acc, w =>
    let c := cond (UInt64.ofNat i) acc w
    match c.val with
    | false => ⟨acc, c.world, costModel.iter + c.steps⟩
    | true =>
      let b := body (UInt64.ofNat i) acc c.world
      let r := loopExec costModel cond body n (i + 1) b.val b.world
      ⟨r.val, r.world, costModel.iter + c.steps + b.steps + r.steps⟩

/-- The instrumented semantics, which returns the value, the world and the steps of the path
actually taken. A call by name takes its value from the function environment `calleeSems` and is
charged its callee's bound in the cost environment `calleeCosts`. -/
def Exp.exec (oracle : Oracle) (calleeSems : FEnv fnSigs) (costModel : CostModel) (calleeCosts : CostEnv fnSigs) :
    {varTypes : List Ty} → {t : Ty} → Hb → Exp fnSigs varTypes t → Env varTypes → World → Out t.carrier
  | _, _, hb, .atom (t := t) a, env, w => ⟨a.denote env, w, costModel.atom + hb.atomW t * costModel.word⟩
  | _, _, hb, .let_ e₁ e₂, env, w =>
    let r₁ := e₁.exec oracle calleeSems costModel calleeCosts .copy env w
    let r₂ := e₂.exec oracle calleeSems costModel calleeCosts hb.up (.cons r₁.val env) r₁.world
    ⟨r₂.val, r₂.world, costModel.let_ + r₁.steps + r₂.steps⟩
  | _, _, hb, .ite c e₁ e₂, env, w =>
    match (c.denote env : Bool) with
    | true => let r := e₁.exec oracle calleeSems costModel calleeCosts hb env w; ⟨r.val, r.world, costModel.ite + r.steps⟩
    | false => let r := e₂.exec oracle calleeSems costModel calleeCosts hb env w; ⟨r.val, r.world, costModel.ite + r.steps⟩
  | _, _, _, .prim p args, env, w => ⟨p.denote (args.denote env), w, p.cost costModel⟩
  | _, _, _, .callB (ps := ps) (r := rt) _ body args, env, w =>
    let r := body.exec oracle calleeSems costModel calleeCosts .copy (args.denote env) w
    ⟨r.val, r.world, costModel.call + (ctxWords ps + rt.words) * costModel.word + r.steps⟩
  | _, _, _, .ok (ε := ε) (α := α) a, env, w =>
    ⟨Except.ok (a.denote env), w, costModel.ctor + (Ty.result ε α).words * costModel.word⟩
  | _, _, _, .err (ε := ε) (α := α) a, env, w =>
    ⟨Except.error (a.denote env), w, costModel.ctor + (Ty.result ε α).words * costModel.word⟩
  | _, _, hb, @Exp.match_ _ _ ε α _ s eE eO, env, w =>
    match (s.denote env : Except ε.carrier α.carrier) with
    | .error e => let r := eE.exec oracle calleeSems costModel calleeCosts hb.up (.cons e env) w
      ⟨r.val, r.world, costModel.match_ + (Ty.result ε α).words * costModel.word + r.steps⟩
    | .ok a => let r := eO.exec oracle calleeSems costModel calleeCosts hb.up (.cons a env) w
      ⟨r.val, r.world, costModel.match_ + (Ty.result ε α).words * costModel.word + r.steps⟩
  | _, _, _, .ext sig args, env, w =>
    let r := w.call oracle (sig.call args env) sig.noreturn
    ⟨r.1, r.2, costModel.ext + args.cost costModel⟩
  | _, _, hb, .extMut sig args k, env, w =>
    let r := w.ask oracle (sig.call args env) sig.noreturn
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons r.1.result
      (args.fill env env (fitOut (sig.call args env).outCaps r.1.bytesOut) r.1.result2)) r.2
    ⟨rk.val, rk.world, costModel.ext + args.cost costModel + rk.steps⟩
  | _, _, hb, .mk (ps := ps) (t := t) c args, env, w =>
    ⟨c.build (args.denote env), w, costModel.ctor + hb.mkW ps t * costModel.word⟩
  | _, _, _, .read (t := t) p, env, w =>
    ⟨p.get env, w, costModel.mem + p.depth * costModel.place + t.words * costModel.word⟩
  | _, _, hb, .assign (t := t) p a k, env, w =>
    let r := k.exec oracle calleeSems costModel calleeCosts hb (p.set env (a.denote env)) w
    ⟨r.val, r.world, costModel.mem + p.depth * costModel.place + t.words * costModel.word + r.steps⟩
  | _, _, hb, .case (t := t) s sp eP eQ, env, w =>
    match sp.split (s.denote env) with
    | .inl x => let r := eP.exec oracle calleeSems costModel calleeCosts hb.up (.cons x env) w
      ⟨r.val, r.world, costModel.match_ + t.words * costModel.word + r.steps⟩
    | .inr y => let r := eQ.exec oracle calleeSems costModel calleeCosts hb.up (.cons y env) w
      ⟨r.val, r.world, costModel.match_ + t.words * costModel.word + r.steps⟩
  | _, _, hb, .put (t := t) p i a k, env, w =>
    let r := k.exec oracle calleeSems costModel calleeCosts hb
      (p.set env (Slots.setCell (p.get env) (i.denote env).toNat (some (a.denote env)))) w
    ⟨r.val, r.world, costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + r.steps⟩
  | _, _, hb, .take (t := t) (dflt := _) p i k, env, w =>
    let r := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons (((p.get env : Slots _ _).cell (i.denote env).toNat).getD default)
      (p.set env (Slots.setCell (p.get env) (i.denote env).toNat none))) w
    ⟨r.val, r.world, costModel.mem + (p.depth + 1) * costModel.place + t.words * costModel.word + r.steps⟩
  | _, _, hb, .borrowShr p body k, env, w =>
    let rb := body.exec oracle calleeSems costModel calleeCosts .copy (.cons (p.get env) env) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons rb.val env) rb.world
    ⟨rk.val, rk.world, costModel.ref + p.depth * costModel.place + rb.steps + rk.steps⟩
  | _, _, hb, .borrowMut p body k, env, w =>
    let rb := body.exec oracle calleeSems costModel calleeCosts .split (.cons (p.get env) env) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons rb.val.1 (p.set env rb.val.2)) rb.world
    ⟨rk.val, rk.world, costModel.ref + p.depth * costModel.place + rb.steps + rk.steps⟩
  | _, _, hb, .borrowMut2 p body k, env, w =>
    let rb := body.exec oracle calleeSems costModel calleeCosts .split (.cons (p.get env).2 (.cons (p.get env).1 env)) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons rb.val.1 (p.set env rb.val.2)) rb.world
    ⟨rk.val, rk.world, costModel.ref + p.depth * costModel.place + rb.steps + rk.steps⟩
  | _, _, hb, .callRefB (os := os) _ _ body args k, env, w =>
    let rb := body.exec oracle calleeSems costModel calleeCosts (Hb.of !os.isEmpty) (args.denote env) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons rb.val.1 (args.writeBack env rb.val.2)) rb.world
    ⟨rk.val, rk.world, costModel.call + args.cost costModel + rb.steps + rk.steps⟩
  | _, _, _, .call (ps := ps) (r := rt) m args, env, w =>
    let r := calleeSems.get m (args.denote env) w
    ⟨r.1, r.2, costModel.call + (ctxWords ps + rt.words) * costModel.word +
      min ((calleeCosts.get m).atArgs (args.denote env)) (calleeCosts.get m).ceil⟩
  | _, _, hb, .callRef m args k, env, w =>
    let rb := calleeSems.get m (args.denote env) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons rb.1.1 (args.writeBack env rb.1.2)) rb.2
    ⟨rk.val, rk.world, costModel.call + args.cost costModel +
      min ((calleeCosts.get m).atArgs (args.denote env)) (calleeCosts.get m).ceil + rk.steps⟩
  | _, _, _, .guard g, env, w =>
    ⟨if g.denote env then .ok () else .error (), w, costModel.mem + g.depth * costModel.place⟩
  | _, _, hb, .loop (ts := ts) (s := s) n cs init c body k, env, w =>
    let r := loopExec { costModel with iter := costModel.iter + s.words * costModel.word }
      (fun i st w => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))) w)
      n 0 (init.denote env, cs.get env) w
    let rk := k.exec oracle calleeSems costModel calleeCosts hb.up (.cons r.val.1 (cs.set env r.val.2)) r.world
    ⟨rk.val, rk.world, costModel.loop + s.words * costModel.word + r.steps + rk.steps⟩

/-- The instrumented loop driver agrees with the value semantics' driver when each condition and
body run does: it computes the same accumulator and world, and takes at most
`costModel.iter + kc + kb` steps for each of the `n` iterations. The proof is by induction on `n`.
-/
theorem loopExec_sound {σ : Type} (costModel : CostModel)
    (condE : UInt64 → σ → World → Out Bool) (bodyE : UInt64 → σ → World → Out σ)
    (condD : UInt64 → σ → World → Bool × World) (bodyD : UInt64 → σ → World → σ × World)
    (kc kb : Nat) (hc : ∀ i a w, (condE i a w).Agrees (condD i a w) kc)
    (hb : ∀ i a w, (bodyE i a w).Agrees (bodyD i a w) kb) :
    ∀ n i acc w, (loopExec costModel condE bodyE n i acc w).Agrees (loopDenote condD bodyD n i acc w)
      (n * (costModel.iter + kc + kb)) := by
  simp only [Out.agrees_iff] at hc hb ⊢
  intro n
  induction n <;> intro i acc w
  case zero => simp [loopExec, loopDenote]
  case succ n ih =>
    have := hc (UInt64.ofNat i) acc w
    have := hb (UInt64.ofNat i) acc (condE (UInt64.ofNat i) acc w).world
    have := ih (i + 1) (bodyE (UInt64.ofNat i) acc (condE (UInt64.ofNat i) acc w).world).val
      (bodyE (UInt64.ofNat i) acc (condE (UInt64.ofNat i) acc w).world).world
    grind [loopExec, loopDenote]

/-- The cost bound is sound. For every oracle `oracle`, cost model `costModel`, mode, environment
and world, the instrumented semantics computes exactly the value and the world of `denote`, and so
the same events, and takes at most `e.cost costModel calleeCosts hb` steps. The proof is by
induction on the term. A `match` splits on the scrutinee, and a loop compares the two loop drivers
by `loopExec_sound`. -/
theorem Exp.exec_sound (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (hb : Hb) (env : Env varTypes) (w : World),
      (e.exec oracle calleeSems costModel calleeCosts hb env w).Agrees (e.denote oracle calleeSems env w) (e.cost costModel calleeCosts hb) := by
  -- the proof works with the three conjuncts of `Out.Agrees`
  induction e <;> intro hb env w <;> simp only [Out.agrees_iff] at *
  case match_ s eE eO ihE ihO =>
    cases hs' : (s.denote env : Except _ _) <;>
      simp only [Exp.exec, Exp.denote, Exp.cost, hs', Except.elim_error, Except.elim_ok] <;> grind
  case loop ts s u n cs init c body k ihc ihb ihk =>
    obtain ⟨hv, hw, hs⟩ := loopExec_sound { costModel with iter := costModel.iter + s.words * costModel.word }
      (fun i st => c.exec oracle calleeSems costModel calleeCosts .copy (.cons i (.cons st.1 (cs.set env st.2))))
      (fun i st => body.exec oracle calleeSems costModel calleeCosts (Hb.of !ts.isEmpty) (.cons i (.cons st.1 (cs.set env st.2))))
      (fun i st => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))))
      (fun i st => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2)))) (c.cost costModel calleeCosts .copy)
      (body.cost costModel calleeCosts (Hb.of !ts.isEmpty))
      (fun i a w => (Out.agrees_iff ..).mpr (ihc _ _ w))
      (fun i a w => (Out.agrees_iff ..).mpr (ihb _ _ w)) n 0 (init.denote env, cs.get env) w
    simp only [Exp.exec, Exp.denote, Exp.cost]
    rw [hv, hw]
    refine ⟨(ihk _ _ _).1, (ihk _ _ _).2.1, ?_⟩
    exact Nat.add_le_add (Nat.add_le_add_left hs _) (ihk _ _ _).2.2
  all_goals grind [Exp.exec, Exp.denote, Exp.cost]

/-- The value of `exec` is the value of `denote`. -/
theorem Exp.exec_val (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} {hb : Hb} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) : (e.exec oracle calleeSems costModel calleeCosts hb env w).val = (e.denote oracle calleeSems env w).1 :=
  (e.exec_sound oracle costModel hb env w).val

/-- The world of `exec`, and so its events, is the world of `denote`. -/
theorem Exp.exec_world (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} {hb : Hb} (e : Exp fnSigs varTypes t)
    (env : Env varTypes) (w : World) : (e.exec oracle calleeSems costModel calleeCosts hb env w).world = (e.denote oracle calleeSems env w).2 :=
  (e.exec_sound oracle costModel hb env w).world

/-- `exec` never takes more than `cost` steps. -/
theorem Exp.exec_steps_le (oracle : Oracle) (costModel : CostModel) {varTypes : List Ty} {t : Ty} {hb : Hb}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) : (e.exec oracle calleeSems costModel calleeCosts hb env w).steps ≤ e.cost costModel calleeCosts hb :=
  (e.exec_sound oracle costModel hb env w).stepsLe

end Millipede
