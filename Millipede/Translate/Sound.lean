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

/-- Replacing a part one step below a path replaces, at the path, the value there by that value
with the part replaced. -/
theorem Val.set_snoc : ∀ (v : Val) (sel : List Nat) (k : Nat) (new : Val),
    v.set (sel ++ [k]) new = (v.get sel).bind fun w => (w.set [k] new).bind (v.set sel)
  | v, [], k, new => by cases v.set [k] new <;> simp [Core.Val.get, Core.Val.set]
  | .agg elems, j :: sel, k, new => by
    simp only [List.cons_append, Core.Val.set, Core.Val.get]
    cases elems[j]? with
    | none => rfl
    | some e =>
      simp only [Val.set_snoc e sel k new]
      cases e.get sel with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases w.set [k] new <;> rfl
  | .unit, _ :: _, _, _ | .scalar .., _ :: _, _, _ | .enum .., _ :: _, _, _ | .ref _, _ :: _, _, _
  | .slice .., _ :: _, _, _ => rfl

theorem State.get_snoc (st : State) (path : Core.Path) (k : Nat) :
    st.get { path with sel := path.sel ++ [k] } = (st.get path).bind (·.get [k]) := by
  simp only [State.get]
  split <;> simp [Core.Val.get_append]

theorem State.set_snoc (st : State) (path : Core.Path) (k : Nat) (v : Val) :
    st.set { path with sel := path.sel ++ [k] } v =
      (st.get path).bind fun w => (w.set [k] v).bind (st.set path) := by
  simp only [State.set, State.get]
  split
  · rename_i cell hcell
    simp only [Val.set_snoc]
    cases cell.get path.sel with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      cases w.set [k] v <;> simp [State.set, hcell]
  · rfl

theorem arr_val {c : Code} {n : Nat} (a : (Code.arr c n).lean) :
    (Code.arr c n).val a = .agg (a.toList.map c.val) := (rfl)

theorem arr_getElem? {α : Type} {n : Nat} (a : Arr α n) (i : usize) (h : i < n) :
    a.toList[i]? = some a[i] := by simp [h]

/-- Where a place's value, passed to `k`, gives an answer, Core resolves the place to a path of
the place's variable that holds the value's encoding. -/
theorem Place.getK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} {k : c.lean → Option A} {a : A}, p.getK s k = some a →
      ∃ path x, p.erase.resolve width st = some path ∧ st.get path = some (c.val x) ∧ k x = some a := by
  induction p with
  | var n v =>
    intro A k a h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    exact ⟨_, v.get s, resolve_var width st hlt, by rw [get_var _ hlt, hst, Var.getElem_cells], h⟩
  | field base f ih =>
    intro A k a h
    obtain ⟨path, x, hr, hg, hk⟩ := ih h
    exact ⟨{ path with sel := path.sel ++ [f.idx] }, f.get x,
      by simp [Place.erase, Core.Place.resolve, hr], by simp [State.get_snoc, hg, f.get_val], hk⟩
  | @elem c' n base i ih =>
    intro A k a h
    obtain ⟨path, arr, hr, hg, hk⟩ := ih h
    obtain ⟨e, he, hk⟩ := Option.bind_eq_some_iff.mp hk
    simp only [Op.idx] at he
    split at he <;> simp only [reduceCtorEq, pure, Option.some.injEq] at he
    rename_i hlt
    subst he
    rw [arr_val] at hg
    have hi := i.evalScalar_erase width s
    rw [← hst] at hi
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    have hget := arr_getElem? arr (i.den s) hlt
    exact ⟨{ path with sel := path.sel ++ [i.den s] }, _,
      by simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt],
      by simp [State.get_snoc, hg, Core.Val.get, hget], hk⟩

/-- Where replacing a place's value by `y` in a store, and passing the store to `k`, gives an
answer, Core resolves the place to a path, and replacing the value there by the encoding of `y`
gives the cells of that store, which differs from the first only at the place's variable. -/
theorem Place.setK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} (y : c.lean) {k : Store scope → Option A} {a : A}, p.setK s y k = some a →
      ∃ path s', p.erase.resolve width st = some path ∧
        st.set path (c.val y) = some { st with cells := s'.cells } ∧
        (∀ i, i ≠ p.root → s'.cells[i]? = s.cells[i]?) ∧ k s' = some a := by
  induction p with
  | var n v =>
    intro A y k a h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    exact ⟨_, v.set s y, resolve_var width st hlt, by rw [set_var _ hlt, hst, Var.set_cells],
      fun i hi => by rw [Var.set_cells, List.getElem?_set_ne (Ne.symm hi : v.idx ≠ i)], h⟩
  | field base f ih =>
    intro A y k a h
    obtain ⟨path, x, hr, hg, hk⟩ := base.getK_sound width hst h
    obtain ⟨path', s', hr', hset, hframe, hk'⟩ := ih (f.set x y) hk
    rw [hr] at hr'
    cases hr'
    exact ⟨{ path with sel := path.sel ++ [f.idx] }, s', by simp [Place.erase, Core.Place.resolve, hr],
      by simp [State.set_snoc, hg, f.set_val, hset], hframe, hk'⟩
  | @elem c' n base i ih =>
    intro A y k a h
    obtain ⟨path, arr, hr, hg, hk⟩ := base.getK_sound width hst h
    obtain ⟨arr', hset0, hk⟩ := Option.bind_eq_some_iff.mp hk
    simp only [Op.set] at hset0
    split at hset0 <;> simp only [reduceCtorEq, pure, Option.some.injEq] at hset0
    rename_i hlt
    subst hset0
    obtain ⟨path', s', hr', hset, hframe, hk'⟩ := ih _ hk
    rw [hr] at hr'
    cases hr'
    have hi := i.evalScalar_erase width s
    rw [← hst] at hi
    rw [arr_val] at hg
    rw [arr_val (c := c') (n := n) (Vector.set arr _ y hlt)] at hset
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    have hget := arr_getElem? arr (i.den s) hlt
    refine ⟨{ path with sel := path.sel ++ [i.den s] }, s',
      by simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt], ?_, hframe,
      hk'⟩
    rw [State.set_snoc, hg, ← hset]
    simp [Core.Val.set, hget]
    rw [← List.map_set]
    rfl

theorem Atoms.vals_eq {scope cs : List Code} (args : Atoms scope cs) (s : Store scope) :
    args.vals s = (args.store s).cells := by
  induction args <;> simp_all [Atoms.vals, Atoms.store, Store.cells]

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

/-- A Core meaning agrees with a function of the normal form over the world before a call: for
all arguments and worlds on which the function gives a result `x`, the meaning gives `read x` of
the world. The arguments are taken one by one, after the encoded values `vals` of those taken
before, so that `f.Agrees` of a function `f` that `mp def` made is this statement at `f`'s
parameters. -/
def Agree (m : Core.FnMeaning) {T : Type} (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals => ∀ world : World, (f world : Option T).isSome = true →
    m vals world = (f world : Option T).map fun x => read x world
  | p :: ps, f, vals => ∀ x : p.lean, Agree m read ps (fun w => f w x) (vals ++ [p.val x])

/-- What a function without effects gives back: its result's encoding, with the world as it
was. -/
def pureRead (result : Code) (x : result.lean) (world : World) : Core.CallResult :=
  @Data.callResult result.lean result.data x world

/-- What an effectful function gives back: its result's encoding, with the world after the
call. -/
def fxRead (result : Code) (r : result.lean × World) (_ : World) : Core.CallResult :=
  ⟨result.val r.1, [], r.2⟩

theorem Atoms.apply_agree {m : Core.FnMeaning} {result : Code} {scope cs : List Code}
    (args : Atoms scope cs) (s : Store scope) :
    ∀ {f : Fun cs (Option result.lean)} {vals : List Val},
      Agree m (pureRead result) cs (fun _ => f) vals → ∀ {x : result.lean},
      args.apply s f = some x → ∀ world, m (vals ++ args.vals s) world =
        some (pureRead result x world) := by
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
  | g :: gs => Agree (env g.sym) (pureRead g.result) g.params (fun _ => g.fn) [] ∧
    CalleesAgree env gs

theorem CalleesAgree.of_mem {env : Core.Env} {callees : List Callee} {g : Callee}
    (agree : CalleesAgree env callees) (mem : g ∈ callees) :
    Agree (env g.sym) (pureRead g.result) g.params (fun _ => g.fn) [] := by
  induction mem with
  | head => exact agree.1
  | tail _ _ ih => exact ih agree.2

/-! ## Joins and loops -/

theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean)
    (ret : result.lean → Option A) (brk cont : Option A) (next : c.lean → Option A) :
    afterJoin returns leaves (joinNext returns leaves x) ret brk cont next = next x := by
  cases leaves <;> cases returns <;> rfl

/-- The store with the variables' values replaced by those of a tuple. -/
def Vars.restore {scope cs : List Code} : Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs) (p : Store cs)
    (s : Store scope) (k : Store scope → Option A) : vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s with
  | nil => rfl
  | cons n v rest ih => exact ih p.2 _

theorem Tuple.toStore_ofStore : {cs : List Code} → (s : Store cs) → toStore (ofStore s) = s
  | [], () => rfl
  | [_], (_, ()) => rfl
  | _ :: _ :: _, (_, s) => congrArg (Prod.mk _) (Tuple.toStore_ofStore s)

namespace Carried

variable {T : Type} {world : Bool}

@[simp] theorem val_mk (w : World) (x : T) : (mk w x : Carried world T).val = x := by
  cases world <;> rfl

/-- A state that holds the world `w'` gives it back, and one without the world gives `w`. -/
theorem world_mk {w w' : World} (x : T) (h : world = true ∨ w' = w) :
    (mk w' x : Carried world T).world w = w' := by
  cases world
  · exact (h.resolve_left Bool.false_ne_true).symm
  · rfl

theorem world_of_false (h : world = false) (p : Carried world T) (w : World) : p.world w = w := by
  subst h
  rfl

end Carried

theorem joinThen_eq {T B : Type} (world : Bool) (w : World) (x : Option (Carried world T))
    (k : World → T → Option B) : joinThen world w x k = bind x fun p => k (p.world w) p.val := by
  cases world <;> rfl

/-- Restoring the variables changes no other variable. -/
theorem Vars.restore_other {scope cs : List Code} (vars : Vars scope cs) {i : Nat}
    (hi : i ∉ vars.idxs) : ∀ (p : Store cs) (s : Store scope),
      (vars.restore p s).cells[i]? = s.cells[i]? := by
  induction vars with
  | nil => intro _ _; rfl
  | cons n v rest ih =>
    intro p s
    simp only [Vars.idxs, List.mem_cons, not_or] at hi
    rw [Vars.restore, ih hi.2, Var.set_cells, List.getElem?_set_ne (Ne.symm hi.1)]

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

/-- The variables of a store `s'` that keeps each variable `keeps` holds of, given back as a tuple
over a store `s` that it agrees with there, give `s'`, when the variables and `keeps` cover the
scope. -/
theorem Vars.restore_tuple {scope cs : List Code} (vars : Vars scope cs) {keeps : Nat → Bool}
    (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s'))) s).cells = s'.cells := by
  rw [Tuple.toStore_ofStore]
  refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · have := List.all_eq_true.mp covers i (List.mem_range.mpr hlt)
    exact frame i hi (by simpa [hi] using this)
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool) (s : Store scope)
    (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

theorem retStep_some {result : Code} {β : Type} {returns : Bool} {x : result.lean} {b : β}
    {step : Loop.Step (retCode returns result).lean β} (h : retStep returns x b = some step) :
    ∃ y, step = .ret y b ∧ (retCode returns result).val y = result.val x := by
  cases returns
  · cases h
  · exact ⟨x, (Option.some.inj h).symm, rfl⟩

theorem afterLoop_some {result : Code} {A : Type} {returns : Bool} {v : (retCode returns result).lean}
    {ret : result.lean → Option A} {next : Option A} {a : A}
    (h : afterLoop returns (some v) ret next = some a) :
    ∃ x, (retCode returns result).val v = result.val x ∧ ret x = some a := by
  cases returns
  · exact (v : Empty).elim
  · exact ⟨v, rfl, h⟩

theorem afterLoop_none {result : Code} {A : Type} (returns : Bool) (ret : result.lean → Option A)
    (next : Option A) : afterLoop returns none ret next = next := by
  cases returns <;> rfl

/-- The loop counter's number is the scalar's. -/
theorem counter_toNat (s : Core.Scalar) (x : s.code.lean) :
    @Scalar.toNat _ s.counter.toScalar x = s.nat x := by
  cases s <;> rfl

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
  /-- what the term goes on to -/
  kont : Kont result scope c A
  /-- the answer -/
  answer : A

/-- The continuation of `k` for a Core signal takes the store `s` and the world `w` to the answer
`a`: the end of the term or a `return` with the encoding of a value, a `break`, or a
`continue`. -/
def Kont.Takes {result : Code} {scope : List Code} {c : Code} {A : Type}
    (k : Kont result scope c A) (s : Store scope) (w : World) : Signal → A → Prop
  | .normal v, a => ∃ x, v = c.val x ∧ k.next s w x = some a
  | .ret v, a => ∃ x, v = result.val x ∧ k.ret s w x = some a
  | .brk, a => k.brk s w = some a
  | .cont, a => k.cont s w = some a

/-- A Core outcome reaches the answer of a run: it leaves the term on the cells of a store that
keeps each variable `keeps` names, which with the outcome's world the run's continuation for its
signal takes to the answer. -/
def Ran.Reaches {result : Code} {scope : List Code} {c : Code} {A : Type}
    (run : Ran result scope c A) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  ∃ s : Store scope, out.state.cells = s.cells ∧
    (∀ i, keeps i = true → s.cells[i]? = run.store.cells[i]?) ∧
    run.kont.Takes s out.state.world out.signal run.answer

variable {result : Code} {scope : List Code} {c : Code} {A : Type}

/-- A run reaches an outcome from a store `s1` that agrees with its own where `keeps1` holds. -/
theorem Ran.Reaches.from {run : Ran result scope c A} {s1 : Store scope} {keeps1 keeps2 fewer : Nat → Bool}
    {out : Outcome} (reach : (⟨s1, run.kont, run.answer⟩ : Ran result scope c A).Reaches keeps2 out)
    (frame : ∀ i, keeps1 i = true → s1.cells[i]? = run.store.cells[i]?)
    (sub : ∀ i, fewer i = true → keeps1 i = true ∧ keeps2 i = true) : run.Reaches fewer out := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  exact ⟨s, hc, fun i hi => (hf i (sub i hi).2).trans (frame i (sub i hi).1), ht⟩

/-- A term that leaves before its end leaves the term around it as it is: the continuations of
the term around it take its signal alike. -/
theorem Ran.Reaches.abrupt {run : Ran result scope c A} {d : Code}
    {n : Store scope → World → d.lean → Option A} {keeps fewer : Nat → Bool} {sig : Signal}
    {st : State}
    (reach : (⟨run.store, run.kont.withNext n, run.answer⟩ : Ran result scope d A).Reaches keeps ⟨sig, st⟩)
    (abrupt : ∀ v, sig ≠ .normal v) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer ⟨sig, st⟩ := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s, hc, fun i hi => hf i (sub i hi), ?_⟩
  cases sig
  · exact absurd rfl (abrupt _)
  all_goals exact ht

/-- A run under the binder of one more variable reaches, once the binder is popped, what the run
around it reaches. -/
theorem Ran.Reaches.pop {run : Ran result scope c A} {d : Code} {x : d.lean} {keeps : Nat → Bool}
    {out : Outcome}
    (reach : (⟨(x, run.store), run.kont.under, run.answer⟩ : Ran result (d :: scope) c A).Reaches
      keeps out) : run.Reaches (fun i => keeps (i + 1)) out.pop := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s.2, by simp [Outcome.pop, State.pop, hc, Store.cells], fun i hi => by
    simpa [Store.cells] using hf (i + 1) hi, ?_⟩
  obtain ⟨sig, st⟩ := out
  cases sig <;> exact ht

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. The proof is by
induction on the term, with each callee without effects read through its agreement and each call
of the world through Core's call. -/
theorem Exp.sound {callees : List Callee} (setting : Setting callees) {scope : List Code} {c : Code}
    (t : Exp callees result scope c) :
    t.ok = true → ∀ {A : Type} (run : Ran result scope c A) (st : State),
      st.cells = run.store.cells → t.den setting.ctx run.store st.world run.kont = some run.answer →
      ∃ out, t.erase.eval setting.ctx st = some out ∧
        (t.fx = false → out.state.world = st.world) ∧ run.Reaches t.keeps out := by
  induction t with
  | atom a =>
    intro _ A run st hst h
    exact ⟨.value (Code.val _ (a.den run.store)) st.tick,
      by simp [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase], fun _ => rfl,
      run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | bin op ty a b =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := binK_some setting.ctx.width h
    exact ⟨.value _ st.tick, by simp [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, happly],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | un op ty a =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := unK_some setting.ctx.width h
    exact ⟨.value _ st.tick, by simp [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, happly],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | read p =>
    intro _ A run st hst h
    obtain ⟨path, x, hr, hg, hk⟩ := p.getK_sound setting.ctx.width hst h
    exact ⟨.value (Code.val _ x) st.tick, by simp [Exp.erase, Core.Exp.eval, hr, hg], fun _ => rfl,
      run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | mk shape args =>
    intro _ A run st hst h
    exact ⟨.value (Code.val _ (shape.build.apply (args.store run.store))) st.tick,
      by simp [Exp.erase, Core.Exp.eval, hst, Atoms.mapM_eval, shape.build_val, Atoms.vals_eq],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | call g mem args =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := Option.bind_eq_some_iff.mp h
    have hm := args.apply_agree run.store (setting.agree.of_mem mem) happly st.world
    rw [List.nil_append] at hm
    have heval : (Exp.call (result := result) g mem args).erase.eval setting.ctx st =
        some ⟨.normal (g.result.val x), { st with steps := st.steps + 1 }⟩ := by
      simp [Exp.erase, Core.Exp.eval, Callee.sig, Atoms.mapM_eval, hst,
        args.passArgs _ g.byValueParams, Core.Ctx.call, hm, pureRead, Data.callResult,
        args.writeBack _ g.byValueParams, Core.Outcome.value]
    exact ⟨_, heval, fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | callFx g args =>
    intro _ A run st hst h
    obtain ⟨r, hr, hk⟩ := Option.bind_eq_some_iff.mp h
    have heval : (Exp.callFx (callees := callees) (result := result) g args).erase.eval
        setting.ctx st = some ⟨.normal (g.result.val r.1), { st with world := r.2, steps := st.steps + 1 }⟩ := by
      simp [Exp.erase, Core.Exp.eval, Atoms.mapM_eval, hst, g.sigParams,
        args.passArgs _ g.byValueParams, Effect.call_some hr, args.writeBack _ g.byValueParams,
        Core.Outcome.value]
    exact ⟨_, heval, by simp [Exp.fx], run.store, hst, fun _ _ => rfl, r.1, rfl, hk⟩
  | letIn name bound body ihb ihbody =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihb hok.1 ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.letIn name bound body).keeps i = true → bound.keeps i = true :=
      fun i hi => by simp_all [Exp.keeps]
    cases sig
    case normal v =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      dsimp only [Kont.withNext] at hk hcells hw1
      rw [bindName_eq] at hk
      obtain ⟨out2, h2, hw2, reach2⟩ := ihbody hok.2 ⟨(x, s1), run.kont.under, run.answer⟩
        (st1.push (Code.val _ x)) (by simp [State.push, hcells, Store.cells]) hk
      exact ⟨out2.pop, by simp [Exp.erase, Core.Exp.eval, h1, h2],
        fun hfx => by simp_all [Exp.fx, Outcome.pop, State.pop, State.push, State.tick],
        reach2.pop.from hframe fun i hi => by simp_all [Exp.keeps]⟩
    all_goals exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1],
      fun hfx => hw1 (by simp_all [Exp.fx]), reach1.abrupt (by simp) sub⟩
  | assign p rhs ih =>
    intro hok A run st hst h
    simp only [Exp.ok] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ih hok ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.assign p rhs).keeps i = true → rhs.keeps i = true :=
      fun i hi => by simp_all [Exp.keeps]
    cases sig
    case normal w =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      dsimp only at hcells hw1 hk
      obtain ⟨path, s2, hr, hset, hframe2, hk2⟩ := p.setK_sound setting.ctx.width hcells x hk
      refine ⟨.value .unit { st1 with cells := s2.cells },
        by simp [Exp.erase, Core.Exp.eval, h1, hr, hset], hw1, s2, rfl, ?_, (), rfl, hk2⟩
      intro i hi
      simp only [Exp.keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [hframe2 i (Ne.symm hi.1), hframe i hi.2]
    all_goals exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1], hw1, reach1.abrupt (by simp) sub⟩
  | seq first second ihf ihs =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihf hok.1 ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.seq first second).keeps i = true → first.keeps i = true :=
      fun i hi => by simp_all [Exp.keeps]
    cases sig
    case normal w =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      obtain ⟨out2, h2, hw2, reach2⟩ := ihs hok.2 ⟨s1, run.kont, run.answer⟩ st1 hcells hk
      exact ⟨out2, by simp [Exp.erase, Core.Exp.eval, h1, h2],
        fun hfx => by simp_all [Exp.fx, State.tick],
        reach2.from hframe fun i hi => by simp_all [Exp.keeps]⟩
    all_goals exact ⟨_, by simp [Exp.erase, Core.Exp.eval, h1],
      fun hfx => hw1 (by simp_all [Exp.fx]), reach1.abrupt (by simp) sub⟩
  | @ite scope c cond thenB elseB join iht ihe =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨hokt, hoke⟩, hjoin⟩ := hok
    have hcond := cond.evalScalar_erase setting.ctx.width run.store
    rw [← hst] at hcond
    cases join with
    | copy =>
      simp only [Exp.den] at h
      cases hb : cond.den run.store <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h
      · obtain ⟨out, he, hw, reach⟩ := ihe hoke run st.tick hst h
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
          fun hfx => hw (by simp_all [Exp.fx]),
          reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi => by simp_all [Exp.keeps]⟩
      · obtain ⟨out, he, hw, reach⟩ := iht hokt run st.tick hst h
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
          fun hfx => hw (by simp_all [Exp.fx]),
          reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi => by simp_all [Exp.keeps]⟩
    | vars vars returns leaves world =>
      simp only [Exp.den, joinThen_eq] at h
      obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
      rw [Vars.unpick_eq] at hrest
      simp only [Bool.and_eq_true, beq_iff_eq] at hjoin
      -- the branch taken finishes with the value, the store and the world the join gives back
      have joined : ∀ {branch : Exp callees result scope c} {out : Outcome},
          (∀ i, (Exp.ite cond thenB elseB (.vars vars returns leaves world)).keeps i = true →
            branch.keeps i = true) →
          (∀ i, (thenB.keeps i && elseB.keeps i) = true → branch.keeps i = true) →
          (world = true ∨ out.state.world = st.world) →
          (⟨run.store, Kont.join vars returns leaves world, p⟩ : Ran result scope c _).Reaches
            branch.keeps out →
          run.Reaches (Exp.ite cond thenB elseB (.vars vars returns leaves world)).keeps out := by
        rintro branch ⟨sig, stO⟩ sub covered hwo ⟨s1, hcells, hframe, ht⟩
        have same := vars.restore_tuple hjoin.1 fun i _ hi => hframe i (covered i hi)
        cases sig <;> simp only [Kont.Takes, Kont.join] at ht
        case normal =>
          obtain ⟨x, hx, hk⟩ := ht
          cases hk
          simp only [Carried.val_mk, afterJoin_next, Carried.world_mk _ hwo] at hrest
          exact ⟨_, hcells.trans same.symm,
            fun i hi => by rw [same]; exact hframe i (sub i hi), x, hx, hrest⟩
        case ret =>
          obtain ⟨x, hx, hk⟩ := ht
          cases leaves <;> cases returns <;>
            simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hk <;> subst hk <;>
            simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest <;>
            exact ⟨_, hcells.trans same.symm,
            fun i hi => by rw [same]; exact hframe i (sub i hi), x, hx, hrest⟩
        all_goals
          cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at ht
          subst ht
          simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest
          exact ⟨_, hcells.trans same.symm,
            fun i hi => by rw [same]; exact hframe i (sub i hi), hrest⟩
      cases hb : cond.den run.store <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hp
      · obtain ⟨out, he, hw, reach⟩ := ihe hoke ⟨run.store, _, p⟩ st.tick hst hp
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
          fun hfx => hw (by simp_all [Exp.fx]),
          joined (fun i hi => by simp_all [Exp.keeps]) (fun i hi => by simp_all)
            (by cases world <;> simp_all [State.tick]) reach⟩
      · obtain ⟨out, he, hw, reach⟩ := iht hokt ⟨run.store, _, p⟩ st.tick hst hp
        exact ⟨out, by simp [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
          fun hfx => hw (by simp_all [Exp.fx]),
          joined (fun i hi => by simp_all [Exp.keeps]) (fun i hi => by simp_all)
            (by cases world <;> simp_all [State.tick]) reach⟩
  | ret a =>
    intro _ A run st hst h
    exact ⟨⟨.ret (Code.val _ (a.den run.store)), st.tick⟩,
      by simp [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase], fun _ => rfl, run.store, hst,
      fun _ _ => rfl, _, rfl, h⟩
  | brk =>
    intro _ A run st hst h
    exact ⟨⟨.brk, st.tick⟩, rfl, fun _ => rfl, run.store, hst, fun _ _ => rfl, h⟩
  | cont =>
    intro _ A run st hst h
    exact ⟨⟨.cont, st.tick⟩, rfl, fun _ => rfl, run.store, hst, fun _ _ => rfl, h⟩
  | guard pre dec body ih =>
    intro hok A run st hst h
    simp only [Exp.den] at h
    split at h
    · exact ih hok run st hst h
    · cases h
  | @loop scope cs d head vars body ih =>
    intro hok A run st hst h
    simp only [Exp.ok, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [Exp.den] at h
    obtain ⟨⟨ret?, p⟩, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hafter
    -- a loop that does not carry the world keeps it
    have kept : head.world = false → ∀ q : Carried head.world (Tuple cs), q.world st.world = st.world :=
      fun hwd q => Carried.world_of_false hwd q st.world
    have agrees : @Loop.Agrees _ _ _ head.ty.counter (retCode head.returns result).data
        ⟨setting.ctx, head.ty, head.lo.erase, head.hi.erase, body.erase⟩ st
        (vars.frame head.world run.store st.world)
        ⟨⟨head.lo.den run.store, head.hi.den run.store⟩, head.limit,
          Carried.mk st.world (Tuple.ofStore (vars.pick run.store)), named head.name fun i p =>
            vars.unpick (Tuple.toStore p.val) run.store fun s' =>
              body.den setting.ctx (i, s') (p.world st.world)
                (Kont.loop vars head.returns head.world)⟩ := by
      refine @Loop.Agrees.mk _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ ?_ ?_ ?_
        ⟨?_, (Carried.world_mk _ (.inr rfl)).symm⟩
      · simp [hst, Atom.evalScalar_erase, counter_toNat]
      · simp [hst, Atom.evalScalar_erase, counter_toNat]
      · -- an iteration of the body: its outcome is a step with the state it leaves
        intro x p st' _ _ hold step hstep
        have hw' : p.world st.world = st'.world := hold.2.symm
        simp only [named, Vars.unpick_eq, hw'] at hstep
        obtain ⟨out, he, hw, s2, hc2, hf2, ht⟩ :=
          ih hok.1.1 ⟨(x, _), Kont.loop vars head.returns head.world, step⟩
          (st'.push (.scalar head.ty (@Scalar.toNat _ head.ty.counter.toScalar x)))
          (by simp [State.push, Store.cells, hold.1, Vars.frame, scalar_val, counter_toNat]) hstep
        have hcells : (vars.frame head.world run.store st.world).cellsOf
            (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) = s2.2.cells := by
          simp only [Vars.frame, Carried.val_mk]
          exact vars.restore_tuple hok.1.2 fun i hi hk => by
            have := hf2 (i + 1) hk
            simp only [Store.cells, List.getElem?_cons_succ] at this
            rw [this, vars.restore_other hi]
        have hpop : out.pop.state.cells = s2.2.cells := by
          simp [Outcome.pop, State.pop, hc2, Store.cells]
        have hworld : out.pop.state.world = (vars.frame head.world run.store st.world).worldOf
            (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) := by
          refine (Carried.world_mk _ ?_).symm
          rcases Bool.eq_false_or_eq_true head.world with hwd | hwd
          · exact .inl hwd
          · exact .inr ((hw (hok.2 ▸ hwd)).trans (hw'.symm.trans (kept hwd p)))
        dsimp only
        rw [he, Option.map_some]
        obtain ⟨sig, stE⟩ := out
        cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
        · obtain ⟨_, _, hk⟩ := ht
          obtain rfl := Option.some.inj hk
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain rfl := Option.some.inj ht
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain rfl := Option.some.inj ht
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain ⟨_, rfl, hk⟩ := ht
          obtain ⟨y, rfl, hy⟩ := retStep_some hk
          exact ⟨hy.symm, hpop.trans hcells.symm, hworld⟩
      · simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
          vars.restore_pick run.store fun _ _ => rfl, hst]
    have exit := @Loop.eval_agrees _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ _
      agrees hrun
    -- after the loop, the store holds the carried variables it ended with
    have frameAfter : ∀ i, (Exp.loop head vars body).keeps i = true →
        (vars.restore (Tuple.toStore p.val) run.store).cells[i]? = run.store.cells[i]? := fun i hi =>
      vars.restore_other (by simp_all [Exp.keeps]) _ _
    cases ret? with
    | none =>
      obtain ⟨stE, he, hold⟩ := exit
      have hwE : p.world st.world = stE.world := hold.2.symm
      rw [hwE, afterLoop_none] at hafter
      exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hok.2.trans hfx) p), _, hold.1, frameAfter,
        (), rfl, hafter⟩
    | some v =>
      obtain ⟨stE, he, hold⟩ := exit
      have hwE : p.world st.world = stE.world := hold.2.symm
      rw [hwE] at hafter
      obtain ⟨x, hx, hk⟩ := afterLoop_some hafter
      exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hok.2.trans hfx) p), _, hold.1, frameAfter,
        x, hx, hk⟩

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
theorem Fun.lam_agree {m : Core.FnMeaning} {T : Type} {read : T → World → Core.CallResult} :
    ∀ (params : List Code) {scope : List Code}
      (body : World → Store (params.reverseAux scope) → Option T) (outer : Store scope),
      (∀ (s : Store (params.reverseAux scope)) (world : World), (body world s).isSome = true →
        m s.cells.reverse world = (body world s).map fun x => read x world) →
      Agree m read params (fun w => Fun.lam params (body w) outer) outer.cells.reverse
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

/-- Where the denotation of a function's body gives an answer, on the store of the arguments and
a world, the Core meaning of the function gives back the encoding of a value `x` and a world
that `finish` takes, with `x`, to the answer, and that is the world before the call when the body
does not call the world. -/
theorem Exp.call_body {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Code} {body : Exp callees result (params.reverseAux []) result} {fn : Core.Fn}
    (erases : Erases fn params body) {T : Type} {finish : result.lean → World → T}
    (s : Store (params.reverseAux [])) (world : World) {answer : T}
    (h : body.den setting.ctx s world (Kont.body result _ finish) = some answer) :
    ∃ x after, Core.Fn.meaning setting.ctx fn s.cells.reverse world = some ⟨result.val x, [], after⟩ ∧
      (body.fx = false → after = world) ∧ finish x after = answer := by
  have hbv : (fn.sig.params).all (fun ty => !ty.isByRef) = true := by
    simpa [erases.sig, byValue] using erases.byValueParams
  have hlen : fn.sig.params.length = s.cells.reverse.length := by
    simp [erases.sig, Store.length_cells]
  obtain ⟨out, heval, hw, _, _, _, ht⟩ := body.sound setting erases.joins
    ⟨s, Kont.body result _ finish, answer⟩ ⟨s.cells, world, 0⟩ rfl h
  simp only [Core.Fn.meaning, entryCells_byValue _ _ 0 hlen hbv, List.reverse_reverse,
    List.reverse_nil, List.append_nil, erases.erasure, heval, finalValues_byValue _ _ 0 hbv]
  cases hsig : out.signal <;> rw [hsig] at ht <;> simp only [Kont.Takes, Kont.body] at ht
  all_goals first
    | (obtain ⟨x, rfl, hx⟩ := ht
       exact ⟨x, _, by simp [Core.Signal.result], hw, Option.some.inj hx⟩)
    | cases ht

/-- The Core meaning of a function without effects whose body is the erasure of a typed term
agrees with the normal form the term denotes, in every setting whose callees agree with theirs.
This is `f.Agrees` of the function, so `f.denote_eq` is this theorem at the function's typed
term. -/
theorem Exp.agrees {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Code} {body : Exp callees result (params.reverseAux []) result} {fn : Core.Fn}
    (erases : Erases fn params body) (pure : body.fx = false) :
    Agree (Core.Fn.meaning setting.ctx fn) (pureRead result) params
      (fun w => normalForm setting.ctx w params body) [] := by
  refine Fun.lam_agree params (scope := []) _ () fun s world some => ?_
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨x, after, hm, hw, rfl⟩ := Exp.call_body setting erases s world hans
  rw [hm, hans, hw pure]
  rfl

/-- The Core meaning of an effectful function whose body is the erasure of a typed term agrees
with the normal form the term denotes, in every setting whose callees without effects agree with
theirs. This is `f.Agrees` of the function at the setting's context. -/
theorem Exp.agreesFx {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Code} {body : Exp callees result (params.reverseAux []) result} {fn : Core.Fn}
    (erases : Erases fn params body) :
    Agree (Core.Fn.meaning setting.ctx fn) (fxRead result) params
      (fun w => normalFormFx params body setting.ctx w) [] := by
  refine Fun.lam_agree params (scope := []) _ () fun s world some => ?_
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  obtain ⟨x, after, hm, -, rfl⟩ := Exp.call_body setting erases s world hans
  rw [hm, hans]
  rfl

end Millipede.Typed
