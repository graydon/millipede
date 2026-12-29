module

public import Millipede.Compile.TypeSound
public import Millipede.Compile.LowerSim

/-!
# What a call passes and gives back

A call passes, for each parameter, a value of a reference's target type, the array of a slice's
elements, or a value of the parameter's type, `PassedFits`, and gives back a result of its result
type and, for each exclusive reference or slice, a final value of the target's type or an array as
long as the one passed, `FinalsFit`. A meaning that gives back what fits its signature whenever it
is passed what fits it, `MeaningFits`, is what a function's theorem assumes of its callees and
proves of itself.

`passArgs_fits` shows that a call of a checked term passes what fits its signature, and
`writeBack_ok` that writing back what fits keeps the store's types. `callExtern_fits` shows that a
C function or a system call gives back what fits its signature, because Core reads its answer
back as encodings. The operations on scalars give numbers of their types, `binOp_ok`, `unOp_ok`,
and `checkedOp_ok`.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## What fits a signature -/

/-- Each value of a list is related to the type at its position, and the lists are as long. This
is a `Prop`. -/
@[expose]
public def Each (rel : Ty → Val → Prop) : List Ty → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs => rel ty v ∧ Each rel tys vs
  | _, _ => False

/-- What a call passes for a parameter fits it: a value of a reference's target type, an array
of a slice's element type whose length fits a word, and a value of any other parameter's type.
This is a `Prop`. -/
@[expose]
public def PassedFits : Ty → Val → (width : Width := .w64) → Prop
  | .ref _ target, v, width => Fits target v width
  | .slice _ elem, v, width =>
    ∃ elems, v = .agg elems ∧ elems.length < 2 ^ width.bits ∧ Fits (.arr elem elems.length) v width
  | ty, v, width => Fits ty v width

/-- The final value of an exclusive reference or slice fits it, given what was passed for it: a
value of the target's type, or an array of the slice's elements as long as the one passed. This
is a `Prop`. -/
@[expose]
public def FinalFits : Ty → Val → Val → (width : Width := .w64) → Prop
  | .ref _ target, _, final, width => Fits target final width
  | .slice _ elem, passed, final, width =>
    ∃ elems, passed = .agg elems ∧ Fits (.arr elem elems.length) final width
  | _, _, _, _ => False

/-- The final values of a call fit its exclusive parameters, one each, given what was passed. This
is a `Prop`. -/
@[expose]
public def FinalsFit : List Ty → List Val → List Val → (width : Width := .w64) → Prop
  | [], [], finals, _ => finals = []
  | ty :: tys, v :: vs, finals, width =>
    if ty.isExclusive then
      ∃ final rest,
        finals = final :: rest ∧ FinalFits ty v final width ∧ FinalsFit tys vs rest width
    else FinalsFit tys vs finals width
  | _, _, _, _ => False

/-- A meaning gives back what fits its signature whenever it is passed what fits it. This is a
`Prop`. -/
@[expose]
public def MeaningFits (sig : Sig) (meaning : FnMeaning) (width : Width := .w64) : Prop :=
  ∀ passed world r,
    Each (PassedFits · · width) sig.params passed →
      meaning passed world = some r →
      Fits sig.result r.result width ∧ FinalsFit sig.params passed r.finals width

/-! ## Arguments -/

/-- The atoms of a call the checks accept evaluate to values of the parameters' types. -/
public theorem Scope.Ok.args {scope : Scope} {st : State} (ok : scope.Ok st) :
    ∀ {tys : List Ty} {args : List Atom} {vals : List Val},
      Check.checkArgs scope.check tys args = .ok () →
        args.mapM (Atom.eval scope.check.width st.cells) = some vals →
        Each (ValOk scope.top) tys vals
  | [], [], vals, _, got => by
    simp at got
    subst got
    trivial
  | ty :: tys, a :: args, vals, checked, got => by
    obtain ⟨_, expected, checked⟩ := bind_eq_ok checked
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at got
    obtain ⟨v, gotV, gotTail⟩ := got
    obtain ⟨vs, gotVs, rfl⟩ := gotTail
    exact ⟨ok.atom ⟨a, ty, v⟩ (Borrow.NoAlias.expectAtom_ok expected) gotV, ok.args checked gotVs⟩
  | [], _ :: _, _, checked, _ | _ :: _, [], _, checked, _ => by simp [Check.checkArgs] at checked

/-- Pointwise implication lifts through `Each`. -/
public theorem Each.mono {rel rel' : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val},
      (∀ ty ∈ tys, ∀ v, rel ty v → rel' ty v) → Each rel tys vs → Each rel' tys vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, sub, each =>
    ⟨sub _ (by simp) _ each.1, Each.mono (fun ty member => sub ty (by simp [member])) each.2⟩
  | [], _ :: _, _, each | _ :: _, [], _, each => each.elim

/-- `Each` implies equal lengths of the type and value lists. -/
public theorem Each.length {rel : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val}, Each rel tys vs → vs.length = tys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, each => by simp [Each.length each.2]
  | [], _ :: _, each | _ :: _, [], each => each.elim

/-- `Each Fits` over a `TyList`'s elements gives `FieldsFit`. -/
public theorem Each.fieldsFit {width : Width} :
    ∀ {fields : TyList} {vs : List Val},
      Each (Fits · · width) fields.toList vs → FieldsFit fields vs width
  | .nil, [], _ => rfl
  | .cons _ _, _ :: _, each => ⟨each.1, Each.fieldsFit each.2⟩
  | .nil, _ :: _, each | .cons _ _, [], each => each.elim

/-- `Each Fits` over a replicated element type implies every element fits that type. -/
public theorem Each.replicate {width : Width} {elem : Ty} :
    ∀ {n : Nat} {vs : List Val},
      Each (Fits · · width) (List.replicate n elem) vs → ∀ v ∈ vs, Fits elem v width
  | 0, [], _ => by simp
  | n + 1, _ :: _, each => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨each.1, Each.replicate each.2⟩
  | 0, _ :: _, each | _ + 1, [], each => each.elim

/-- Inputs and typing evidence for passing one argument to a call. This is proof-only evidence. -/
private structure PassArgOk (env : TyEnv) (st : State) (ty : Ty) (v : Val) : Prop where
  /-- the store satisfies `StoreOk` -/
  store : StoreOk env st
  /-- the argument value is well-typed in `env.top` -/
  valOk : ValOk env.top ty v
  /-- the parameter type is valid for a function signature -/
  paramOk : Borrow.NoAlias.paramTyOk ty = true

/-- What a call passes for an argument of its parameter's type fits the parameter. -/
private theorem passArg_fits {env : TyEnv} {st : State} {ty : Ty} {v w : Val}
    (arg : PassArgOk env st ty v) (passed : st.passArg ty v = some w) :
    PassedFits ty w env.width := by
  rcases arg.valOk.cases with ⟨noRef, fits⟩ | ref | ⟨pair, pairOk⟩
  · have byRef : ty.isByRef = false := by
      cases ty <;>
        first
        | rfl
        | simp [Lower.Ty.holdsRef] at noRef
    simp only [State.passArg, byRef, Option.some.injEq] at passed
    subst passed
    cases ty <;>
      first
      | exact fits
      | simp [Lower.Ty.holdsRef] at noRef
  · cases ty <;> cases v <;> simp only [RefOk] at ref
    · obtain ⟨noRef, to⟩ := ref
      obtain ⟨w', got, okW⟩ := arg.store.get to
      simp only [State.passArg, Ty.isByRef, got, Option.some.injEq] at passed
      subst passed
      exact okW.fits noRef
    · rename_i exclusive elem array start len
      obtain ⟨n, within, to⟩ := ref.inArray
      obtain ⟨w', got, okW⟩ := arg.store.get to
      have arrNoRef : Lower.Ty.holdsRef (.arr elem n) = false := by
        simpa [Lower.Ty.holdsRef] using ref.noRef
      obtain ⟨elems, arr⟩ := fits_arr.mp (okW.fits arrNoRef)
      rw [arr.valEq] at got
      simp only [State.passArg, Ty.isByRef, got, Option.some.injEq] at passed
      subst passed
      have lenEq := arr.lengthEq
      have runLength : ((elems.drop start).take len).length = len := by
        simp
        omega
      have short : ((elems.drop start).take len).length < 2 ^ env.width.bits := by
        have hlt := ref.lenLt
        dsimp only [TyEnv.top] at hlt
        omega
      refine ⟨_, rfl, short, fits_arr.mpr ⟨_, ⟨rfl, rfl, fun x member => ?_⟩⟩⟩
      exact arr.elemsFit x (List.mem_of_mem_drop (List.mem_of_mem_take member))
  · have param := arg.paramOk
    rw [pairOk.tyEq] at param
    simp [Borrow.NoAlias.paramTyOk, Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef,
      pairOk.firstOk.holdsRef] at param

/-- What a call passes for arguments of its parameters' types fits the parameters. -/
public theorem passArgs_fits {env : TyEnv} {st : State} (store : StoreOk env st) :
    ∀ {params : List Ty} {vals passed : List Val},
      Each (ValOk env.top) params vals →
        (∀ ty ∈ params, Borrow.NoAlias.paramTyOk ty = true) →
        st.passArgs params vals = some passed → Each (PassedFits · · env.width) params passed
  | [], [], passed, _, _, got => by
    simp [State.passArgs] at got
    subst got
    trivial
  | ty :: params, v :: vals, passed, each, ok, got => by
    simp only [State.passArgs] at got
    split at got <;> cases got
    exact
      ⟨passArg_fits ⟨store, each.1, ok ty (by simp)⟩ ‹_›,
        passArgs_fits store each.2 (fun t member => ok t (by simp [member])) ‹_›⟩
  | [], _ :: _, _, each, _, _ | _ :: _, [], _, each, _, _ => each.elim

/-- Evidence for writing back one exclusive argument value into the store. This is proof-only
evidence. -/
private structure WriteArgPremises (env : TyEnv) (st : State) (ty : Ty) (v p final : Val) :
    Prop where
  /-- the store satisfies `StoreOk` -/
  store : StoreOk env st
  /-- the argument value is well-typed in `env.top` -/
  valOk : ValOk env.top ty v
  /-- the parameter is exclusive -/
  exclusive : ty.isExclusive = true
  /-- the final value fits the parameter -/
  finalFits : FinalFits ty p final env.width

/-- Writing back a single exclusive argument value keeps `StoreOk`. -/
private theorem writeArg_ok {env : TyEnv} {st st' : State} {ty : Ty} {v p final : Val}
    (pre : WriteArgPremises env st ty v p final) (argWritten : st.writeArg v final = some st') :
    StoreOk env st' := by
  have exclusive := pre.exclusive
  rcases pre.valOk.cases with ⟨noRef, -⟩ | ref | ⟨pair, pairOk⟩
  · cases ty <;>
      simp only [Ty.isExclusive, Lower.Ty.holdsRef, Bool.false_eq_true,
        reduceCtorEq] at exclusive noRef
  · cases ty <;> cases v <;> simp only [RefOk, Ty.isExclusive] at ref exclusive
    · subst exclusive
      have fits := pre.finalFits
      simp only [FinalFits] at fits
      exact pre.store.set (w := ⟨_, _, final⟩) ⟨ref.2, ref.1, fits⟩ argWritten
    · rename_i elem array start len
      subst exclusive
      obtain ⟨n, within, to⟩ := ref.inArray
      obtain ⟨elems, -, finalFit⟩ := pre.finalFits
      obtain ⟨new, newArr⟩ := fits_arr.mp finalFit
      obtain ⟨w, got, okW⟩ := pre.store.get to
      have arrNoRef : Lower.Ty.holdsRef (.arr elem n) = false := by
        simpa [Lower.Ty.holdsRef] using ref.noRef
      obtain ⟨old, oldArr⟩ := fits_arr.mp (okW.fits arrNoRef)
      rw [oldArr.valEq] at got
      rw [newArr.valEq] at argWritten
      simp only [State.writeArg, got] at argWritten
      split at argWritten <;> try cases argWritten
      have oldLen := oldArr.lengthEq
      have newLen := newArr.lengthEq
      have mergedLen : (old.take start ++ new ++ old.drop (start + len)).length = n := by
        simp
        omega
      have mergedFits :
        Fits (.arr elem n) (.agg (old.take start ++ new ++ old.drop (start + len))) env.width := by
        refine fits_arr.mpr ⟨_, ⟨rfl, mergedLen, fun x m => ?_⟩⟩
        simp only [List.mem_append] at m
        rcases m with (m | m) | m
        · exact oldArr.elemsFit x (List.mem_of_mem_take m)
        · exact newArr.elemsFit x m
        · exact oldArr.elemsFit x (List.mem_of_mem_drop m)
      exact pre.store.set (w := ⟨array, .arr elem n, _⟩) ⟨to, arrNoRef, mergedFits⟩ argWritten
  · rw [pairOk.tyEq] at exclusive
    simp [Ty.isExclusive] at exclusive

/-- Writing back final values that fit the exclusive parameters keeps the store's types. -/
public theorem writeBack_ok {env : TyEnv} :
    ∀ {params : List Ty} {vals passed finals : List Val} {st st' : State},
      StoreOk env st →
        Each (ValOk env.top) params vals →
        FinalsFit params passed finals env.width →
        st.writeBack params vals finals = some st' → StoreOk env st'
  | [], [], [], finals, st, st', store, _, fit, written => by
    cases fit
    simp only [State.writeBack, Option.some.injEq] at written
    subst written
    exact store
  | ty :: params, v :: vals, p :: passed, finals, st, st', store, each, fit, written => by
    simp only [FinalsFit] at fit
    simp only [State.writeBack] at written
    split at fit
    · rename_i exclusive
      obtain ⟨final, tailFinals, fitHead⟩ := fit
      obtain ⟨rfl, finalFits, fitTail⟩ := fitHead
      simp only [exclusive, ↓reduceIte] at written
      split at written <;> try cases written
      rename_i st'' argWritten
      exact
        writeBack_ok (writeArg_ok ⟨store, each.1, exclusive, finalFits⟩ argWritten) each.2 fitTail
          written
    · rename_i shared
      simp only [shared] at written
      exact writeBack_ok store each.2 fit written
  | [], [], _ :: _, _, _, _, _, _, fit, _ | _ :: _, _ :: _, [], _, _, _, _, _, fit, _ => fit.elim
  | [], _ :: _, _, _, _, _, _, each, _, _ | _ :: _, [], _, _, _, _, _, each, _, _ => each.elim

/-! ## Extern calls -/

/-- A value decoded by `Ty.ofBytes?` fits its type. -/
private theorem ofBytes_fits {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (read : ty.ofBytes? width bytes = some v) : Fits ty v width := by
  rw [Fits, Lower.Sim.ofBytes_encode read]
  rfl

/-- The final values Core reads back from an extern call's answer fit the exclusive parameters. -/
private theorem externFinals_fit {width : Width} :
    ∀ {tys : List Ty} {passed : List Val} {params : List ExternParam} {out : List UInt8}
      {written : ExternFinals},
      externParams width tys passed = some params →
        externFinals width params out = some written → FinalsFit tys passed written.finals width
  | [], [], params, out, written, crossed, read => by
    simp only [externParams, Option.some.injEq] at crossed
    subst crossed
    simp only [externFinals, Option.some.injEq] at read
    subst read
    rfl
  | ty :: tys, v :: passed, params, out, written, crossed, read => by
    simp only [externParams] at crossed
    split at crossed <;> cases crossed
    rename_i here later hereIs laterIs
    simp only [externFinals, FinalsFit] at read ⊢
    cases ty with
    | ref exclusive target =>
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hereIs
      cases exclusive <;> simp only [Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at read ⊢
      · exact externFinals_fit laterIs read
      · split at read <;> cases read
        exact ⟨_, _, rfl, ofBytes_fits ‹_›, externFinals_fit laterIs ‹_›⟩
    | slice exclusive elem =>
      simp only [externParam] at hereIs
      split at hereIs <;> try cases hereIs
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hereIs
      cases exclusive <;> simp only [Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at read ⊢
      · exact externFinals_fit laterIs read
      · split at read <;> cases read
        exact ⟨_, _, rfl, ⟨_, rfl, ofBytes_fits ‹_›⟩, externFinals_fit laterIs ‹_›⟩
    | _ =>
      simp only [externParam, Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at hereIs read ⊢
      (repeat' split at hereIs) <;> try cases hereIs
      all_goals try obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hereIs
      all_goals exact externFinals_fit laterIs read
  | [], _ :: _, _, _, _, crossed, _ | _ :: _, [], _, _, _, crossed, _ => by
    simp [externParams] at crossed

/-- Inputs for an extern call whose result and final values are checked for fitting. This is data. -/
public structure ExternCallSite where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the extern function or syscall name -/
  name : ExternName
  /-- the extern signature -/
  sig : Sig
  /-- the passed argument values -/
  passed : List Val
  /-- the world at call entry -/
  world : World
  /-- the returned call result -/
  res : CallResult

/-- A C function or a system call gives back what fits its signature. -/
public theorem callExtern_fits (call : ExternCallSite)
    (called : call.ctx.callExtern call.name call.sig call.passed call.world = some call.res) :
    Fits call.sig.result call.res.result call.ctx.width ∧
      FinalsFit call.sig.params call.passed call.res.finals call.ctx.width := by
  unfold Ctx.callExtern at called
  repeat'
    (first
      | split at called
      | simp only at called)
  all_goals try simp only [reduceCtorEq] at called
  all_goals
    have hres := Option.some.inj called
    rw [← hres]
    refine ⟨?_, externFinals_fit ‹_› ‹_›⟩
  all_goals
    rename_i result
    simp only [externResult] at result
    split at result <;> exact ofBytes_fits result

/-! ## Operations on scalars -/

/-- Every scalar type's size is a power of two. -/
private theorem size_pow (width : Width) (s : Scalar) : ∃ k, s.size width = 2 ^ k := by
  rcases width.valid with h | h <;> cases s <;> simp only [Scalar.size, h] <;>
    first
    | exact ⟨64, rfl⟩
    | exact ⟨8, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨32, rfl⟩

/-- Every scalar type has positive size. -/
private theorem size_pos (width : Width) (s : Scalar) : 0 < s.size width :=
  Nat.pos_of_dvd_of_pos (Scalar.size_dvd width s) (by decide)

/-- A scalar numeral below `s.size frame.width` satisfies `ValOk`. -/
private theorem valOk_scalar {frame : TyFrame} {s : Scalar} {n : Nat}
    (lt : n < s.size frame.width) : ValOk frame (.scalar s) (.scalar s n) :=
  .of_fits rfl (fits_scalar.mpr ⟨_, rfl, lt⟩)

/-- `Check.binTy` assigns `.bool` to comparisons and `.scalar s` to all other binary operators. -/
private theorem binTy_arith {op : BinOp} {s : Scalar} {ty : Ty} (h : Check.binTy op s = .ok ty) :
    match op with
    | .eq | .ne | .lt | .le => ty = .bool
    | _ => ty = .scalar s := by
  cases op <;> simp only [Check.binTy] at h
  all_goals
    first
    | ( cases h
        rfl)
    | ( split at h <;> cases h
        rfl)

/-- Inputs of a binary scalar operation together with its checked result type and value. This is
data. -/
public structure BinOpCall where
  /-- the binary operator -/
  op : BinOp
  /-- the operand scalar type -/
  scalar : Scalar
  /-- the left operand numeral -/
  lhs : Nat
  /-- the right operand numeral -/
  rhs : Nat
  /-- the checked result type -/
  ty : Ty
  /-- the evaluated result value -/
  val : Val

/-- Evidence that a binary scalar operation is well-typed and evaluates at `width`. This is
proof-only evidence. -/
public structure BinOpOk (width : Width) (call : BinOpCall) : Prop where
  /-- the left operand fits `call.scalar` -/
  fitsLhs : call.lhs < call.scalar.size width
  /-- the right operand fits `call.scalar` -/
  fitsRhs : call.rhs < call.scalar.size width
  /-- `Check.binTy` produces `call.ty` -/
  typed : Check.binTy call.op call.scalar = .ok call.ty
  /-- `BinOp.apply` evaluates to `call.val` -/
  applied : call.op.apply width call.scalar call.lhs call.rhs = some call.val

/-- A signed binary scalar operation produces a value of its result type. -/
private theorem binOp_signed_ok {frame : TyFrame} (call : BinOpCall) (ok : BinOpOk frame.width call)
    (signed : (call.scalar.signed && call.op.isSigned) = true) : ValOk frame call.ty call.val := by
  have typed := ok.typed
  have applied := ok.applied
  have boolOk : ∀ flag : Bool, ValOk frame (.scalar .bool) (.bool flag) := fun flag =>
    .of_fits rfl (fits_scalar.mpr ⟨_, rfl, by cases flag <;> simp [Scalar.size]⟩)
  have ofIntOk :
    ∀ flag z,
      call.scalar.result flag (call.scalar.ofInt frame.width z) = some call.val →
        ValOk frame (.scalar call.scalar) call.val :=
    fun flag z h => by
    simp only [Scalar.result] at h
    split at h
    · have hval := Option.some.inj h
      have pos : (0 : Int) < call.scalar.size frame.width := by
        exact_mod_cast size_pos frame.width call.scalar
      have hlt := Int.emod_lt_of_pos z pos
      have bound : call.scalar.ofInt frame.width z < call.scalar.size frame.width := by
        simp only [Scalar.ofInt]
        omega
      rw [← hval]
      exact valOk_scalar bound
    · exact nomatch h
  simp only [BinOp.apply, signed, ↓reduceIte] at applied
  cases hop : call.op with
  | add
  | sub
  | mul
  | div
  | mod
  | shr =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    exact ofIntOk _ _ applied
  | lt
  | le =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    have hval := Option.some.inj applied
    rw [← hval]
    exact boolOk _
  | _ =>
    rw [hop] at applied
    simp only [BinOp.applySigned] at applied
    cases applied

/-- Inputs to `Scalar.result` for `valOk_scalar_result`. This is data. -/
private structure ScalarResultIn where
  /-- the scalar type -/
  scalar : Scalar
  /-- the signedness flag passed to `Scalar.result` -/
  flag : Bool
  /-- the raw result numeral -/
  num : Nat

/-- A `Scalar.result` outcome with an in-range numeral fits its scalar type. -/
private theorem valOk_scalar_result {frame : TyFrame} {r : ScalarResultIn} {v : Val}
    (lt : r.num < r.scalar.size frame.width) (h : r.scalar.result r.flag r.num = some v) :
    ValOk frame (.scalar r.scalar) v := by
  simp only [Scalar.result] at h
  split at h <;> cases h
  exact valOk_scalar lt

/-- Unsigned bitwise binary operations preserve scalar typing. -/
private theorem binOp_bit_ok {frame : TyFrame} (call : BinOpCall) (ok : BinOpOk frame.width call)
    (hnat : (call.scalar.signed && call.op.isSigned) = false)
    (hbit : call.op = .band ∨ call.op = .bor ∨ call.op = .bxor) : ValOk frame call.ty call.val := by
  have fitsA := ok.fitsLhs
  have fitsB := ok.fitsRhs
  have typed := ok.typed
  have applied := ok.applied
  obtain ⟨k, pow⟩ := size_pow frame.width call.scalar
  rw [BinOp.apply_of_nat hnat] at applied
  rcases hbit with hop | hop | hop
  all_goals
    rw [hop] at typed applied
    rw [binTy_arith typed]
    simp only [BinOp.applyNat] at applied
    refine valOk_scalar_result (r := ⟨call.scalar, _, _⟩) ?_ applied
    rw [pow] at fitsA fitsB ⊢
    first
    | exact Nat.lt_of_le_of_lt Nat.and_le_left fitsA
    | exact Nat.or_lt_two_pow fitsA fitsB
    | exact Nat.xor_lt_two_pow fitsA fitsB

/-- An operation on numbers of a scalar type gives a value of its result type. -/
public theorem binOp_ok {frame : TyFrame} (call : BinOpCall) (ok : BinOpOk frame.width call) :
    ValOk frame call.ty call.val := by
  by_cases signed : (call.scalar.signed && call.op.isSigned) = true
  · exact binOp_signed_ok call ok signed
  have hnat : (call.scalar.signed && call.op.isSigned) = false := by simpa using signed
  have fitsA := ok.fitsLhs
  have fitsB := ok.fitsRhs
  have typed := ok.typed
  have applied := ok.applied
  rw [BinOp.apply_of_nat hnat] at applied
  cases hop : call.op with
  | eq
  | ne
  | lt
  | le =>
    rw [hop] at typed applied
    rw [binTy_arith typed, ← Option.some.inj applied]
    exact .of_fits rfl (fits_scalar.mpr ⟨_, rfl, by split <;> simp [Scalar.size]⟩)
  | add
  | sub
  | mul =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    simp only [BinOp.applyNat, Scalar.result, Bool.and_eq_true, decide_eq_true_eq] at applied
    split at applied
    · rw [← Option.some.inj applied]
      exact valOk_scalar (by omega)
    · exact nomatch applied
  | div
  | mod
  | shr =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    simp only [BinOp.applyNat] at applied
    refine valOk_scalar_result (r := ⟨call.scalar, _, _⟩) ?_ applied
    first
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fitsA
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) fitsA
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) fitsA
  | addW
  | subW
  | mulW
  | shl =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    simp only [BinOp.applyNat] at applied
    exact
      valOk_scalar_result (r := ⟨call.scalar, _, _⟩)
        (Nat.mod_lt _ (size_pos frame.width call.scalar)) applied
  | mulHi =>
    rw [hop] at typed applied
    rw [binTy_arith typed]
    simp only [BinOp.applyNat] at applied
    exact
      valOk_scalar_result (r := ⟨call.scalar, _, _⟩)
        (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' fitsA fitsB)) applied
  | band => exact binOp_bit_ok call ok hnat (.inl hop)
  | bor => exact binOp_bit_ok call ok hnat (.inr (.inl hop))
  | bxor => exact binOp_bit_ok call ok hnat (.inr (.inr hop))

/-- Inputs of a checked scalar operation together with its evaluated value. This is data. -/
public structure CheckedOpCall where
  /-- the checked operator -/
  op : CheckedOp
  /-- the operand scalar type -/
  scalar : Scalar
  /-- the left operand numeral -/
  lhs : Nat
  /-- the right operand numeral -/
  rhs : Nat
  /-- the evaluated result value -/
  val : Val

/-- A checked operation gives a `Result` of its type. -/
public theorem checkedOp_ok {frame : TyFrame} (call : CheckedOpCall)
    (fitsA : call.lhs < call.scalar.size frame.width)
    (applied : call.op.apply frame.width call.scalar call.lhs call.rhs = some call.val) :
    ValOk frame (.result .unit (.scalar call.scalar)) call.val := by
  refine .of_fits (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) ?_
  have fit :
    ∀ tag p t,
      (TyList.cons (.scalar call.scalar) (.cons .unit .nil)).get? tag = some t →
        Fits t p frame.width →
        tag < 2 → Fits (.result .unit (.scalar call.scalar)) (.enum tag p) frame.width :=
    fun tag p t got fits lt =>
    fits_enum.mpr
      ⟨tag, p, t, ⟨rfl, by rcases frame.width.valid with h | h <;> simp [h] <;> omega, got, fits⟩⟩
  simp only [CheckedOp.apply] at applied
  split at applied
  · cases hop : call.op <;> rw [hop] at applied
    all_goals
      have hval := Option.some.inj applied
      rw [← hval]
      split
    all_goals
      first
      | exact fit 0 _ _ rfl (fits_scalar.mpr ⟨_, rfl, by omega⟩) (by omega)
      | exact fit 1 _ _ rfl (fits_unit.mpr rfl) (by omega)
  · exact nomatch applied

/-- Inputs of a unary scalar operation together with its checked result type and value. This is
data. -/
public structure UnOpCall where
  /-- the unary operator -/
  op : UnOp
  /-- the operand scalar type -/
  scalar : Scalar
  /-- the operand numeral -/
  arg : Nat
  /-- the checked result type -/
  ty : Ty
  /-- the evaluated result value -/
  val : Val

/-- Evidence that a unary scalar operation is well-typed and evaluates at `width`. This is
proof-only evidence. -/
public structure UnOpOk (width : Width) (call : UnOpCall) : Prop where
  /-- the operand fits `call.scalar` -/
  fitsArg : call.arg < call.scalar.size width
  /-- `Check.unTy` produces `call.ty` -/
  typed : Check.unTy call.op call.scalar = .ok call.ty
  /-- `UnOp.apply` evaluates to `call.val` -/
  applied : call.op.apply width call.scalar call.arg = some call.val

/-- The cast unary operations `toU64`, `toU8`, `toU8W`, and `toUsize` yield values of their result
type. -/
private theorem unOp_cast_ok {frame : TyFrame} (call : UnOpCall) (ok : UnOpOk frame.width call)
    (hcast : call.op = .toU64 ∨ call.op = .toU8 ∨ call.op = .toU8W ∨ call.op = .toUsize) :
    ValOk frame call.ty call.val := by
  have fitsA := ok.fitsArg
  have typed := ok.typed
  have applied := ok.applied
  rcases hcast with hop | hop | hop | hop
  · rw [hop] at typed applied
    rw [← Except.ok.inj typed, ← Option.some.inj applied]
    have hle := Nat.le_of_dvd (by decide) (Scalar.size_dvd frame.width call.scalar)
    exact
      valOk_scalar
        (by
          simp only [Scalar.size]
          omega)
  · rw [hop] at typed applied
    rw [← Except.ok.inj typed]
    simp only [UnOp.apply] at applied
    split at applied
    · rw [← Option.some.inj applied]
      exact
        valOk_scalar
          (by
            simp only [Scalar.size]
            omega)
    · exact nomatch applied
  · rw [hop] at typed applied
    rw [← Except.ok.inj typed, ← Option.some.inj applied]
    exact
      valOk_scalar
        (by
          simp only [Scalar.size]
          omega)
  · rw [hop] at typed applied
    rw [← Except.ok.inj typed]
    simp only [UnOp.apply] at applied
    split at applied
    · rw [← Option.some.inj applied]
      have hpos := Nat.two_pow_pos frame.width.bits
      exact
        valOk_scalar
          (by
            simp only [Scalar.size, Width.max] at *
            omega)
    · exact nomatch applied

/-- A unary operation on a number of a scalar type gives a value of its result type. -/
public theorem unOp_ok {frame : TyFrame} (call : UnOpCall) (ok : UnOpOk frame.width call) :
    ValOk frame call.ty call.val := by
  have fitsA := ok.fitsArg
  have typed := ok.typed
  have applied := ok.applied
  cases hop : call.op
  case conv t =>
    rw [hop] at typed applied
    simp only [Check.unTy] at typed
    split at typed
    · rw [← Except.ok.inj typed]
      obtain ⟨n', hconv⟩ := UnOp.conv_word applied fitsA
      rw [hconv.1]
      exact valOk_scalar hconv.2.1
    · exact nomatch typed
  case convW t =>
    rw [hop] at typed applied
    simp only [Check.unTy] at typed
    split at typed
    · rw [← Except.ok.inj typed, UnOp.convW_number applied]
      exact valOk_scalar (Nat.mod_lt _ (size_pos frame.width t))
    · exact nomatch typed
  case not =>
    rw [hop] at typed applied
    cases hs : call.scalar <;> rw [hs] at typed applied fitsA
    all_goals try simp only [Check.unTy, reduceCtorEq] at typed
    all_goals
      rw [← Except.ok.inj typed, ← Option.some.inj applied]
      exact
        valOk_scalar
          (by
            simp only [Scalar.size] at fitsA ⊢
            omega)
  case toU64 => exact unOp_cast_ok call ok (.inl hop)
  case toU8 => exact unOp_cast_ok call ok (.inr (.inl hop))
  case toU8W => exact unOp_cast_ok call ok (.inr (.inr (.inl hop)))
  case toUsize => exact unOp_cast_ok call ok (.inr (.inr (.inr hop)))

end Millipede.TypeSound
