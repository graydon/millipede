module

public import Millipede.Translate.Term

/-!
# The soundness of the typed denotation

`Exp.sound` says that where the denotation of a typed term gives a result, the Core meaning of the
term's erasure gives its encoding. It is proved once, by induction on typed terms, for every
environment in which each function the term calls agrees with its normal form, which is all a
call reads of a callee. `Exp.agrees` takes it to a whole function: the Core meaning of a function
whose body is the erasure agrees with the normal form `normalForm`, in the sense of `Agree`, which
is the shape of the statement `f.Agrees` that `mp def` makes. `mp def` proves `f.denote_eq` as
`Exp.agrees` at the function's typed term, with the equations of `f.core` and of `f` checked by
the kernel.

The lemmas `binK_some` and `unK_some` relate each operation on Lean values to Core's operation
on their numbers, and `Vars.restore_pick` says that a join gives back what its branches left.
-/

@[expose] public section

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp UnOp)

/-! ## Values and stores -/

/-- The number a Core scalar value holds for a Lean value of a scalar type. -/
def _root_.Millipede.Core.Scalar.nat : (s : Core.Scalar) → s.code.lean → Nat
  | .u64, x => (x : UInt64).toNat
  | .u8, x => (x : UInt8).toNat
  | .bool, x => if (x : Bool) then 1 else 0
  | .usize, x => (x : usize)

theorem scalar_val (s : Core.Scalar) (x : s.code.lean) : s.code.val x = .scalar s (s.nat x) := by
  cases s <;> rfl

theorem Store.length_cells : {codes : List Code} → (s : Store codes) →
    s.cells.length = codes.length
  | [], _ => rfl
  | _ :: _, s => by simp [Store.cells, Store.length_cells s.2]

theorem Var.idx_lt {scope : List Code} {c : Code} (v : Var scope c) : v.idx < scope.length := by
  induction v <;> simp [Var.idx, *]

theorem Var.getElem_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    s.cells[v.idx]? = some (c.val (v.get s)) := by
  induction v with
  | zero => rfl
  | succ v ih => simp [Var.idx, Var.get, Store.cells, ih]

theorem Var.set_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) : (v.set s x).cells = s.cells.set v.idx (c.val x) := by
  induction v with
  | zero => rfl
  | succ v ih => simp [Var.idx, Var.set, Store.cells, ih]

/-- A numeral below the size of its type on a 32-bit target is below it on every target. -/
theorem size_w32_le (s : Core.Scalar) (width : Width) : s.size .w32 ≤ s.size width := by
  cases s <;> simp only [Core.Scalar.size, Width.w32, Nat.le_refl]
  rcases width.valid with h | h <;> simp [h]

theorem ofNat_val (s : Core.Scalar) {n : Nat} (fits : n < s.size .w32) :
    s.code.val (ofNat s n) = .scalar s n := by
  cases s
  case bool =>
    match n, fits with
    | 0, _ => rfl
    | 1, _ => rfl
  all_goals simp only [ofNat, Code.val, Core.Scalar.code]
  all_goals simp_all [Data.toVal, Core.Scalar.size, Width.w32, UInt64.toNat_ofNat, UInt8.toNat_ofNat]
  rfl

theorem Atom.eval_erase (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    (s : Store scope) : a.erase.eval width s.cells = some (c.val (a.den s)) := by
  cases a with
  | var v => exact v.getElem_cells s
  | lit ty n fits =>
    simp [Atom.erase, Core.Atom.eval, Atom.den, ofNat_val ty fits,
      Nat.lt_of_lt_of_le fits (size_w32_le ty width)]
  | unit => rfl

theorem Atom.evalScalar_erase (width : Width) {scope : List Code} {s : Core.Scalar}
    (a : Atom scope s.code) (st : Store scope) :
    a.erase.evalScalar width st.cells s = some (s.nat (a.den st)) := by
  simp [Core.Atom.evalScalar, a.eval_erase, scalar_val]

/-! ## Operations -/

theorem pow32_le (width : Width) : 4294967296 ≤ 2 ^ width.bits := by
  rcases width.valid with h | h <;> simp [h]

theorem binK_some {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : binK op s a b k = some r) :
    ∃ x, op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧
      k x = some r := by
  -- each case is a Lean operation, one through `Op` with its obligation, or no operation
  cases op <;> cases s <;> simp only [binK] at h
  all_goals first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | (obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
       refine ⟨x, ?_, hk⟩
       clear h hk k
       simp only [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.shl, Op.shr] at hx
       split at hx <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
         Option.some.injEq] at hx
       subst hx)
  all_goals simp_all [BinOp.apply, Core.Scalar.result, Core.Scalar.hasWrap, Core.Scalar.hasBits,
    Core.Scalar.hasArith, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal,
    Core.Scalar.shiftBits, Scalar.toNat, Scalar.bound, sizeMax, UInt64.toNat_inj, UInt8.toNat_inj,
    UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le,
    UInt64.toNat_sub, UInt8.toNat_sub, Nat.mod_eq_of_lt, decide_eq_true_eq]
  all_goals first
    | omega
    | (have : UInt64.toNat b < 18446744073709551616 := UInt64.toNat_lt_size b; omega)
    | (have : UInt8.toNat b < 256 := UInt8.toNat_lt_size b; omega)
    | (split <;> split <;> simp_all; done)
    | exact decide_eq_true (Nat.lt_of_lt_of_le ‹_› (pow32_le width))
    | (cases a <;> cases b <;> rfl)

theorem unK_some {A : Type} {op : UnOp} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : unK op s a k = some r) :
    ∃ x, op.apply width s (s.nat a) = some ((unResult op s).code.val x) ∧ k x = some r := by
  cases op <;> cases s <;> simp only [unK] at h
  all_goals first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | (obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
       refine ⟨x, ?_, hk⟩
       clear h hk k
       simp only [Op.wordToU8, Op.usizeToU8, Op.wordToUsize] at hx
       split at hx <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
         Option.some.injEq] at hx
       subst hx)
  all_goals simp_all [UnOp.apply, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal,
    Width.max, sizeMax, UInt64.toNat_not, UInt8.toNat_not, UInt64.toNat_toUInt8,
    UInt8.toNat_toUInt64, Nat.mod_eq_of_lt]
  case not.bool => cases a <;> rfl
  -- a size from a word is below `2^32`, which every target's word holds
  case toUsize.u64.isTrue h =>
    have := pow32_le width
    simp [show UInt64.toNat a ≤ 2 ^ width.bits - 1 by omega]
  case toUsize.u8 =>
    have := pow32_le width
    have : UInt8.toNat a < 256 := UInt8.toNat_lt_size a
    simp [show UInt8.toNat a ≤ 2 ^ width.bits - 1 by omega]

/-! ## Places and calls -/

theorem resolve_var (width : Width) (st : State) {i : Nat} (h : i < st.cells.length) :
    (Core.Place.var i).resolve width st = some ⟨st.cells.length - 1 - i, []⟩ := by
  simp [Core.Place.resolve, h]

theorem get_var (st : State) {i : Nat} (h : i < st.cells.length) :
    st.get ⟨st.cells.length - 1 - i, []⟩ = st.cells[i]? := by
  simp only [State.get, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  cases st.cells[i]? <;> rfl

theorem set_var (st : State) {i : Nat} (h : i < st.cells.length) (v : Val) :
    st.set ⟨st.cells.length - 1 - i, []⟩ v = some { st with cells := st.cells.set i v } := by
  simp only [State.set, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp (by simp [h] : st.cells[i]?.isSome)
  simp [hcell, Core.Val.set]

/-- The Core values of a call's atoms. -/
def Atoms.vals {scope cs : List Code} : Atoms scope cs → Store scope → List Val
  | .nil, _ => []
  | .cons (c := c) a rest, s => c.val (a.den s) :: rest.vals s

theorem Atoms.mapM_eval (width : Width) {scope cs : List Code} (args : Atoms scope cs)
    (s : Store scope) : args.erase.mapM (Core.Atom.eval width s.cells) = some (args.vals s) := by
  induction args <;> simp_all [Atoms.erase, Atoms.vals, Atom.eval_erase]

theorem Atoms.passArgs {scope cs : List Code} (args : Atoms scope cs) (s : Store scope)
    (byVal : byValue cs = true) (st : State) :
    st.passArgs (cs.map Code.ty) (args.vals s) = some (args.vals s) := by
  induction args <;> simp_all [byValue, Atoms.vals, State.passArgs, State.passArg]

theorem Atoms.writeBack {scope cs : List Code} (args : Atoms scope cs) (s : Store scope)
    (byVal : byValue cs = true) (st : State) :
    st.writeBack (cs.map Code.ty) (args.vals s) [] = some st := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    simp only [byValue, List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at byVal
    have hex : ∀ ty : Core.Ty, ty.isByRef = false → ty.isExclusive = false := by
      intro ty; cases ty <;> simp [Core.Ty.isByRef, Core.Ty.isExclusive]
    simp [Atoms.vals, State.writeBack, hex _ byVal.1, ih byVal.2]

/-- A Core meaning agrees with a function of the normal form: for all arguments on which the
function gives a result, the meaning gives the encoded result and leaves the world as it was. The
arguments are taken one by one, after the encoded values `vals` of those taken before, so that
`f.Agrees` of a function `f` that `mp def` made is this statement at `f`'s parameters. -/
def Agree (m : Core.FnMeaning) (result : Code) :
    (params : List Code) → Fun params result → List Val → Prop
  | [], f, vals => ∀ world : World, (f : Option result.lean).isSome = true →
    m vals world = (f : Option result.lean).map fun x =>
      @Data.callResult result.lean result.data x world
  | p :: ps, f, vals => ∀ x : p.lean, Agree m result ps (f x) (vals ++ [p.val x])

theorem Atoms.apply_agree {m : Core.FnMeaning} {result : Code} {scope cs : List Code}
    (args : Atoms scope cs) (s : Store scope) :
    ∀ {f : Fun cs result} {vals : List Val}, Agree m result cs f vals → ∀ {x : result.lean},
      args.apply s f = some x → ∀ world, m (vals ++ args.vals s) world =
        some (@Data.callResult result.lean result.data x world) := by
  induction args with
  | nil =>
    intro f vals agree x h world
    have := agree world (by simp [Atoms.apply] at h; simp [h])
    simp_all [Atoms.apply, Atoms.vals]
  | cons a rest ih =>
    intro f vals agree x h world
    simpa [Atoms.vals] using ih (agree (a.den s)) h world

/-- Every callee of a list agrees in an environment with its normal form. -/
def CalleesAgree (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs => Agree (env g.sym) g.result g.params g.fn [] ∧ CalleesAgree env gs

theorem CalleesAgree.of_mem {env : Core.Env} {callees : List Callee} {g : Callee}
    (agree : CalleesAgree env callees) (mem : g ∈ callees) :
    Agree (env g.sym) g.result g.params g.fn [] := by
  induction mem with
  | head => exact agree.1
  | tail _ _ ih => exact ih agree.2

/-! ## Joins -/

/-- The store with the variables' values replaced by those of a tuple. -/
def Vars.restore {scope cs : List Code} : Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs) (p : Store cs)
    (s : Store scope) (k : Store scope → Option A) : vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s with
  | nil => rfl
  | cons n v rest ih => exact ih p.2 _

/-- A join gives back what its branches left: restoring the variables a store `s'` holds, over a
store `s` that differs from it only at those variables, gives `s'`. -/
theorem Vars.restore_pick {scope cs : List Code} (vars : Vars scope cs) {s' : Store scope} :
    ∀ (s : Store scope), (∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]?) →
      (vars.restore (vars.pick s') s).cells = s'.cells := by
  induction vars with
  | nil => intro s same; exact List.ext_getElem? fun i => (same i (by simp [Vars.idxs])).symm
  | cons n v rest ih =>
    intro s same
    apply ih
    intro i hi
    rw [Var.set_cells, List.getElem?_set]
    by_cases hv : v.idx = i
    · subst hv
      rw [Var.getElem_cells v s']
      simp [Store.length_cells, Var.idx_lt, Vars.pick]
    · simp only [hv, ite_false]
      exact same i (by simp [Vars.idxs, hi, Ne.symm hv])

/-- A join's check gives what `restore_pick` needs: a store that keeps every variable the join does
not give back differs from the store before the join only at those variables. -/
theorem Vars.differ_only {scope cs : List Code} (vars : Vars scope cs) {keeps : Nat → Bool}
    (covers : (List.range scope.length).all (fun i => vars.idxs.contains i || keeps i) = true)
    {s s' : Store scope} (frame : ∀ i, keeps i = true → s'.cells[i]? = s.cells[i]?) :
    ∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]? := by
  intro i hi
  by_cases hlt : i < scope.length
  · have := List.all_eq_true.mp covers i (List.mem_range.mpr hlt)
    exact frame i (by simpa [hi] using this)
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-! ## The theorem -/

theorem bindName_eq {α β : Type} (name : Option String) (x : α) (k : α → β) :
    bindName name x k = k x := by
  cases name <;> rfl

/-- The setting of a run of a body: the context Core terms are evaluated in, and the evidence
that each callee agrees there with its normal form. This is a mix: `ctx` is data and `agree` is
evidence. -/
structure Setting (callees : List Callee) where
  /-- the width, the environment of meanings and the oracle -/
  ctx : Ctx
  /-- each callee's meaning agrees with its normal form -/
  agree : CalleesAgree ctx.env callees

/-- A run of a term's denotation that gave an answer: the store it ran on, its continuations, and
the answer. This is data. -/
structure Ran (result : Code) (scope : List Code) (c : Code) (A : Type) where
  /-- the store the term ran on -/
  store : Store scope
  /-- what a returned value goes on to -/
  ret : result.lean → Option A
  /-- what a value the term finishes with goes on to, with the store after the term -/
  next : Store scope → c.lean → Option A
  /-- the answer -/
  answer : A

/-- A Core outcome reaches the answer of a run: it returns a value that the run's `ret` takes to
the answer, or it finishes with a value, on the cells of a store that keeps each variable `keeps`
names, which the run's `next` takes to the answer. -/
def Ran.Reaches {result : Code} {scope : List Code} {c : Code} {A : Type}
    (run : Ran result scope c A) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  (∃ x, out.signal = .ret (result.val x) ∧ run.ret x = some run.answer) ∨
  ∃ (s : Store scope) (x : c.lean), out.signal = .normal (c.val x) ∧ out.state.cells = s.cells ∧
    (∀ i, keeps i = true → s.cells[i]? = run.store.cells[i]?) ∧ run.next s x = some run.answer

theorem Ran.Reaches.mono {result : Code} {scope : List Code} {c : Code} {A : Type}
    {run : Ran result scope c A} {keeps fewer : Nat → Bool} {out : Outcome}
    (reach : run.Reaches keeps out) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer out := by
  rcases reach with ret | ⟨s, x, hsig, hcells, frame, hk⟩
  · exact .inl ret
  · exact .inr ⟨s, x, hsig, hcells, fun i hi => frame i (sub i hi), hk⟩

/-- Where the denotation of a typed term gives an answer, the Core meaning of its erasure, run on
the cells of the store, gives an outcome that reaches the answer and leaves the world as it was.
The proof is by induction on the term, with each callee read through its agreement. -/
theorem Exp.sound {callees : List Callee} {result : Code} (setting : Setting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    t.ok = true → ∀ {A : Type} (run : Ran result scope c A) (st : State),
      st.cells = run.store.cells → t.den run.store run.ret run.next = some run.answer →
      ∃ out, t.erase.eval setting.ctx st = some out ∧ out.state.world = st.world ∧
        run.Reaches t.keeps out := by
  induction t with
  | atom a =>
    intro _ A run st hst h
    exact ⟨.value (Code.val _ (a.den run.store)) st.tick,
      by simp [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase], rfl,
      .inr ⟨run.store, _, rfl, hst, fun _ _ => rfl, h⟩⟩
  | bin op ty a b =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := binK_some setting.ctx.width h
    exact ⟨.value _ st.tick, by simp [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, happly], rfl,
      .inr ⟨run.store, x, rfl, hst, fun _ _ => rfl, hk⟩⟩
  | un op ty a =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := unK_some setting.ctx.width h
    exact ⟨.value _ st.tick, by simp [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, happly], rfl,
      .inr ⟨run.store, x, rfl, hst, fun _ _ => rfl, hk⟩⟩
  | read v =>
    intro _ A run st hst h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    have hget : st.get ⟨st.cells.length - 1 - v.idx, []⟩ = some (Code.val _ (v.get run.store)) := by
      rw [get_var _ hlt, hst, Var.getElem_cells]
    exact ⟨.value _ st.tick, by simp only [Exp.erase, Core.Exp.eval, resolve_var _ _ hlt, hget,
      Option.map_some], rfl, .inr ⟨run.store, _, rfl, hst, fun _ _ => rfl, h⟩⟩
  | call g mem args =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := Option.bind_eq_some_iff.mp h
    have hm := args.apply_agree run.store (setting.agree.of_mem mem) happly st.world
    rw [List.nil_append] at hm
    have heval : (Exp.call (result := result) g mem args).erase.eval setting.ctx st =
        some ⟨.normal (g.result.val x), { st with steps := st.steps + 1 }⟩ := by
      simp [Exp.erase, Core.Exp.eval, Callee.sig, Atoms.mapM_eval, hst,
        args.passArgs _ g.byValueParams, Core.Ctx.call, hm, Data.callResult,
        args.writeBack _ g.byValueParams, Core.Outcome.value]
    exact ⟨_, heval, rfl, .inr ⟨run.store, x, rfl, hst, fun _ _ => rfl, hk⟩⟩
  | letIn name bound body ihb ihbody =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihb hok.1 ⟨run.store, run.ret, fun s' x =>
      bindName name x fun y => body.den (y, s') run.ret fun s'' z => run.next s''.2 z,
      run.answer⟩ st.tick hst h
    rcases reach1 with ⟨x, hsig, hkr⟩ | ⟨s1, x, hsig, hcells, hframe, hk⟩
    · simp only at hsig
      subst hsig
      exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1], hw1, .inl ⟨x, rfl, hkr⟩⟩
    · simp only at hsig hcells hw1
      subst hsig
      dsimp only at hk
      rw [bindName_eq] at hk
      obtain ⟨out2, h2, hw2, reach2⟩ := ihbody hok.2 ⟨(x, s1), run.ret, _, run.answer⟩
        (st1.push (Code.val _ x)) (by simp [State.push, hcells, Store.cells]) hk
      refine ⟨out2.pop, by simp [Exp.erase, Core.Exp.eval, h1, h2],
        by simp [Outcome.pop, State.pop, hw2, State.push, hw1, State.tick], ?_⟩
      rcases reach2 with ⟨y, hsig2, hkr2⟩ | ⟨s2, y, hsig2, hcells2, hframe2, hk2⟩
      · exact .inl ⟨y, hsig2, hkr2⟩
      · refine .inr ⟨s2.2, y, hsig2, by simp [Outcome.pop, State.pop, hcells2, Store.cells], ?_,
          hk2⟩
        intro i hi
        simp only [Exp.keeps, Bool.and_eq_true] at hi
        have := hframe2 (i + 1) hi.2
        simp only [Store.cells, List.getElem?_cons_succ] at this
        rw [this, hframe i hi.1]
  | assign name v rhs ih =>
    intro hok A run st hst h
    simp only [Exp.ok] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ih hok ⟨run.store, run.ret, fun s' x =>
      let y := named name x; run.next (v.set s' y) (), run.answer⟩ st.tick hst h
    rcases reach1 with ⟨x, hsig, hkr⟩ | ⟨s1, x, hsig, hcells, hframe, hk⟩
    · simp only at hsig
      subst hsig
      exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1], hw1, .inl ⟨x, rfl, hkr⟩⟩
    · simp only at hsig hcells hw1
      subst hsig
      have hlt : v.idx < st1.cells.length := by rw [hcells, Store.length_cells]; exact v.idx_lt
      refine ⟨.value .unit { st1 with cells := st1.cells.set v.idx (Code.val _ x) },
        by simp [Exp.erase, Core.Exp.eval, h1, resolve_var _ _ hlt, set_var _ hlt],
        hw1, .inr ⟨v.set s1 x, (), rfl, by simp [Var.set_cells, hcells, Core.Outcome.value], ?_,
          hk⟩⟩
      intro i hi
      simp only [Exp.keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [Var.set_cells, List.getElem?_set_ne hi.1, hframe i hi.2]
  | seq first second ihf ihs =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihf hok.1 ⟨run.store, run.ret, fun s' _ =>
      second.den s' run.ret run.next, run.answer⟩ st.tick hst h
    rcases reach1 with ⟨x, hsig, hkr⟩ | ⟨s1, x, hsig, hcells, hframe, hk⟩
    · simp only at hsig
      subst hsig
      exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1], hw1, .inl ⟨x, rfl, hkr⟩⟩
    · simp only at hsig hcells hw1
      subst hsig
      obtain ⟨out2, h2, hw2, reach2⟩ := ihs hok.2 ⟨s1, run.ret, run.next, run.answer⟩ st1
        hcells hk
      refine ⟨out2, by simp [Exp.erase, Core.Exp.eval, h1, h2], hw2.trans hw1, ?_⟩
      rcases reach2 with ret | ⟨s2, y, hsig2, hcells2, hframe2, hk2⟩
      · exact .inl ret
      · refine .inr ⟨s2, y, hsig2, hcells2, fun i hi => ?_, hk2⟩
        simp only [Exp.keeps, Bool.and_eq_true] at hi
        rw [hframe2 i hi.2, hframe i hi.1]
  | @ite scope c cond thenB elseB join iht ihe =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨hokt, hoke⟩, hjoin⟩ := hok
    have hcond := cond.evalScalar_erase setting.ctx.width run.store
    rw [← hst] at hcond
    have keepsThen : ∀ i, (Exp.ite cond thenB elseB join).keeps i = true → thenB.keeps i = true :=
      fun i hi => by simp only [Exp.keeps, Bool.and_eq_true] at hi; exact hi.1
    have keepsElse : ∀ i, (Exp.ite cond thenB elseB join).keeps i = true → elseB.keeps i = true :=
      fun i hi => by simp only [Exp.keeps, Bool.and_eq_true] at hi; exact hi.2
    cases join with
    | copy =>
      simp only [Exp.den] at h
      cases hb : cond.den run.store <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h
      · obtain ⟨out, he, hw, reach⟩ := ihe hoke run st.tick hst h
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he], hw,
          reach.mono keepsElse⟩
      · obtain ⟨out, he, hw, reach⟩ := iht hokt run st.tick hst h
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he], hw,
          reach.mono keepsThen⟩
    | vars vars =>
      simp only [Exp.den] at h
      obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
      rw [Vars.unpick_eq] at hrest
      simp only at hjoin
      -- the branch taken finishes with the value and the store the join gives back
      have joined : ∀ {branch : Exp callees result scope c} {out : Outcome},
          (∀ i, (Exp.ite cond thenB elseB (.vars vars)).keeps i = true → branch.keeps i = true) →
          (∀ i, i < scope.length → vars.idxs.contains i = false → branch.keeps i = true) →
          (⟨run.store, fun _ => none, fun s' x => pure (x, vars.pick s'), p⟩ :
            Ran result scope c (c.lean × Store _)).Reaches branch.keeps out →
          run.Reaches (Exp.ite cond thenB elseB (.vars vars)).keeps out := by
        intro branch out sub covered reach
        rcases reach with ⟨x, _, hkr⟩ | ⟨s1, x, hsig, hcells, hframe, hk⟩
        · cases hkr
        · cases hk
          have same := vars.restore_pick run.store (vars.differ_only (keeps := branch.keeps)
            (List.all_eq_true.mpr fun i hi => by
              cases hc : vars.idxs.contains i
              · simpa using covered i (List.mem_range.mp hi) hc
              · rfl) hframe)
          exact .inr ⟨_, x, hsig, hcells.trans same.symm, fun i hi => by
            rw [same]; exact hframe i (sub i hi), hrest⟩
      cases hb : cond.den run.store <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hp
      · obtain ⟨out, he, hw, reach⟩ := ihe hoke ⟨run.store, _, _, p⟩ st.tick hst hp
        refine ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he], hw,
          joined keepsElse (fun i hi hc => ?_) reach⟩
        have := List.all_eq_true.mp hjoin i (List.mem_range.mpr hi)
        simp_all
      · obtain ⟨out, he, hw, reach⟩ := iht hokt ⟨run.store, _, _, p⟩ st.tick hst hp
        refine ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he], hw,
          joined keepsThen (fun i hi hc => ?_) reach⟩
        have := List.all_eq_true.mp hjoin i (List.mem_range.mpr hi)
        simp_all
  | ret a =>
    intro _ A run st hst h
    exact ⟨⟨.ret (Code.val _ (a.den run.store)), st.tick⟩,
      by simp [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase], rfl, .inl ⟨_, rfl, h⟩⟩

/-! ## Functions -/

theorem entryCells_byValue : ∀ (tys : List Core.Ty) (vals : List Val) (next : Nat),
    tys.length = vals.length → tys.all (fun ty => !ty.isByRef) = true →
    Core.entryCells tys vals next = some ⟨vals, []⟩
  | [], [], _, _, _ => rfl
  | ty :: tys, v :: vs, next, hlen, hbv => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hbv
    have later := entryCells_byValue tys vs next (by simpa using hlen) hbv.2
    cases ty <;> simp_all [Core.entryCells, Core.Ty.isByRef]

theorem finalValues_byValue (st : State) : ∀ (tys : List Core.Ty) (next : Nat),
    tys.all (fun ty => !ty.isByRef) = true → Core.finalValues st tys next = some []
  | [], _, _ => rfl
  | ty :: tys, next, hbv => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hbv
    simp [Core.finalValues, hbv.1, finalValues_byValue st tys next hbv.2]

/-- A function over a store agrees with a meaning when its body does on the store of all its
arguments: `Fun.lam` takes the arguments one by one, as `Agree` does. -/
theorem Fun.lam_agree {m : Core.FnMeaning} {result : Code} :
    ∀ (params : List Code) {scope : List Code}
      (body : Store (params.reverseAux scope) → Option result.lean) (outer : Store scope),
      (∀ (s : Store (params.reverseAux scope)) (world : World), (body s).isSome = true →
        m s.cells.reverse world = (body s).map fun x =>
          @Data.callResult result.lean result.data x world) →
      Agree m result params (Fun.lam params body outer) outer.cells.reverse
  | [], _, body, outer, agree => fun world => agree outer world
  | p :: ps, _, body, outer, agree => fun x => by
    have := Fun.lam_agree ps body (x, outer) agree
    simpa [Store.cells, Fun.lam] using this

/-- What `mp def` checks of a function's typed term: the body of the function's Core term is the
term's erasure, its parameters are those of the term, passed by value, and each join of the term
covers what its branches assign. Each is checked by the kernel's evaluation. -/
structure Erases {callees : List Callee} {result : Code} (fn : Core.Fn) (params : List Code)
    (body : Exp callees result (params.reverseAux []) result) : Prop where
  /-- the Core body is the erasure -/
  erasure : fn.body = body.erase
  /-- the Core parameters are the codes' types -/
  sig : fn.sig.params = params.map Code.ty
  /-- every parameter is passed by value -/
  byValueParams : byValue params = true
  /-- every join covers its branches' assignments -/
  joins : body.ok = true

/-- The Core meaning of a function whose body is the erasure of a typed term agrees with the
normal form the term denotes, in every setting whose callees agree with theirs. This is
`f.Agrees` of the function, so `f.denote_eq` is this theorem at the function's typed term. -/
theorem Exp.agrees {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Code} {body : Exp callees result (params.reverseAux []) result} {fn : Core.Fn}
    (erases : Erases fn params body) :
    Agree (Core.Fn.meaning setting.ctx fn) result params (normalForm params body) [] := by
  refine Fun.lam_agree params (scope := []) _ () fun s world some => ?_
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  have hbv : (fn.sig.params).all (fun ty => !ty.isByRef) = true := by
    simpa [erases.sig, byValue] using erases.byValueParams
  have hlen : fn.sig.params.length = s.cells.reverse.length := by
    simp [erases.sig, Store.length_cells]
  obtain ⟨out, heval, hw, reach⟩ := body.sound setting erases.joins
    ⟨s, pure, fun _ x => pure x, answer⟩ ⟨s.cells, world, 0⟩ rfl hans
  rw [hans]
  simp only [Core.Fn.meaning, entryCells_byValue _ _ 0 hlen hbv, List.reverse_reverse,
    List.reverse_nil, List.append_nil, erases.erasure, heval, finalValues_byValue _ _ 0 hbv]
  rcases reach with ⟨x, hsig, hx⟩ | ⟨_, x, hsig, _, _, hx⟩ <;> cases hx <;>
    simp [hsig, Core.Signal.result, hw, Data.callResult]

end Millipede.Typed
