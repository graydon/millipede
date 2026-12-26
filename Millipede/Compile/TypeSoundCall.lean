module

public import Millipede.Compile.TypeSound
public import Millipede.Compile.LowerSim

/-!
# What a call passes and gives back

A call passes, for each parameter, a value of a reference's target type, the array of a slice's
elements, or a value of the parameter's type, `ArgsFit`, and gives back a result of its result
type and, for each exclusive reference or slice, a final value of the target's type or an array as
long as the one passed, `FinalsFit`. A meaning that gives back what fits its signature whenever it
is passed what fits it, `MeaningFits`, is what a function's theorem assumes of its callees and
proves of itself.

`passArgs_fits` shows that a call of a checked term passes what fits its signature, and
`writeBack_ok` that writing back what fits keeps the store's types. `callExtern_fits` shows that a
C function or a system call gives back what fits its signature, because Core reads its answer
back as encodings. The operations on scalars give numbers of their types, `binOp_ok`, `unOp_ok`
and `checkedOp_ok`.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (bind_eq_ok)

/-! ## What fits a signature -/

/-- Each value of a list is related to the type at its position, and the lists are as long. This
is a `Prop`. -/
@[expose] public def Each (rel : Ty → Val → Prop) : List Ty → List Val → Prop
  | [], [] => True
  | ty :: tys, v :: vs => rel ty v ∧ Each rel tys vs
  | _, _ => False

/-- What a call passes for a parameter fits it: a value of a reference's target type, an array
of a slice's element type whose length fits a word, and a value of any other parameter's type.
This is a `Prop`. -/
@[expose] public def PassedFits : Ty → Val → (width : Width := .w64) → Prop
  | .ref _ target, v, width => Fits target v width
  | .slice _ elem, v, width =>
    ∃ elems, v = .agg elems ∧ elems.length < 2 ^ width.bits ∧ Fits (.arr elem elems.length) v width
  | ty, v, width => Fits ty v width

/-- The final value of an exclusive reference or slice fits it, given what was passed for it: a
value of the target's type, or an array of the slice's elements as long as the one passed. This
is a `Prop`. -/
@[expose] public def FinalFits : Ty → Val → Val → (width : Width := .w64) → Prop
  | .ref _ target, _, final, width => Fits target final width
  | .slice _ elem, passed, final, width =>
    ∃ elems, passed = .agg elems ∧ Fits (.arr elem elems.length) final width
  | _, _, _, _ => False

/-- The final values of a call fit its exclusive parameters, one each, given what was passed. This
is a `Prop`. -/
@[expose] public def FinalsFit : List Ty → List Val → List Val → (width : Width := .w64) → Prop
  | [], [], finals, _ => finals = []
  | ty :: tys, v :: vs, finals, width =>
    if ty.isExclusive then
      ∃ final rest,
        finals = final :: rest ∧ FinalFits ty v final width ∧ FinalsFit tys vs rest width
    else FinalsFit tys vs finals width
  | _, _, _, _ => False

/-- A meaning gives back what fits its signature whenever it is passed what fits it. This is a
`Prop`. -/
@[expose] public def MeaningFits (sig : Sig) (meaning : FnMeaning) (width : Width := .w64) : Prop :=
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
        Each (fun ty v => ValOk scope.tys scope.tys.length ty v scope.check.width) tys vals
  | [], [], vals, _, got => by
    simp at got; subst got; trivial
  | ty :: tys, a :: args, vals, checked, got => by
    obtain ⟨_, expected, checked⟩ := bind_eq_ok checked
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at got
    obtain ⟨v, gotV, vs, gotVs, rfl⟩ := got
    exact ⟨ok.atom (Borrow.NoAlias.expectAtom_ok expected) gotV, ok.args checked gotVs⟩
  | [], _ :: _, _, checked, _ | _ :: _, [], _, checked, _ => by simp [Check.checkArgs] at checked

public theorem Each.mono {rel rel' : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val},
      (∀ ty ∈ tys, ∀ v, rel ty v → rel' ty v) → Each rel tys vs → Each rel' tys vs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, sub, each =>
    ⟨sub _ (by simp) _ each.1, Each.mono (fun ty member => sub ty (by simp [member])) each.2⟩
  | [], _ :: _, _, each | _ :: _, [], _, each => each.elim

public theorem Each.length {rel : Ty → Val → Prop} :
    ∀ {tys : List Ty} {vs : List Val}, Each rel tys vs → vs.length = tys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, each => by simp [Each.length each.2]
  | [], _ :: _, each | _ :: _, [], each => each.elim

public theorem Each.fieldsFit {width : Width} :
    ∀ {fields : TyList} {vs : List Val},
      Each (Fits · · width) fields.toList vs → FieldsFit fields vs width
  | .nil, [], _ => rfl
  | .cons _ _, _ :: _, each => ⟨each.1, Each.fieldsFit each.2⟩
  | .nil, _ :: _, each | .cons _ _, [], each => each.elim

public theorem Each.replicate {width : Width} {elem : Ty} :
    ∀ {n : Nat} {vs : List Val},
      Each (Fits · · width) (List.replicate n elem) vs → ∀ v ∈ vs, Fits elem v width
  | 0, [], _ => by simp
  | n + 1, _ :: _, each => by
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨each.1, Each.replicate each.2⟩
  | 0, _ :: _, each | _ + 1, [], each => each.elim

/-- What a call passes for an argument of its parameter's type fits the parameter. -/
private theorem passArg_fits {width : Width} {tys : List Ty} {st : State} {ty : Ty} {v w : Val}
    (store : StoreOk tys st width) (ok : ValOk tys tys.length ty v width)
    (param : Borrow.NoAlias.paramTyOk ty = true) (passed : st.passArg ty v = some w) :
    PassedFits ty w width := by
  rcases ok.cases with ⟨noRef, fits⟩ | ref | ⟨a, b, x, y, rfl, rfl, _, -⟩
  · have byRef : ty.isByRef = false := by
      cases ty <;>
        first
        | rfl
        | simp [Lower.Ty.holdsRef] at noRef
    simp only [State.passArg, byRef, Option.some.injEq] at passed; subst passed
    cases ty <;>
      first
      | exact fits
      | simp [Lower.Ty.holdsRef] at noRef
  · cases ty <;> cases v <;> simp only [RefOk] at ref
    · -- a reference passes the value at its path
      obtain ⟨noRef, to⟩ := ref
      obtain ⟨w', got, okW⟩ :=
        store.get to
          (by
            have := to.1; omega)
      simp only [State.passArg, Ty.isByRef, got, Option.some.injEq] at passed
      subst passed
      exact okW.fits noRef
    · -- a slice passes the run of its array's elements
      rename_i exclusive elem array start len
      obtain ⟨noRef, short, n, within, to⟩ := ref
      obtain ⟨w', got, okW⟩ :=
        store.get to
          (by
            have := to.1; omega)
      obtain ⟨elems, rfl, length, fit⟩ :=
        fits_arr.mp (okW.fits (by simpa [Lower.Ty.holdsRef] using noRef))
      simp only [State.passArg, Ty.isByRef, got, Option.some.injEq] at passed
      subst passed
      have runLength : ((elems.drop start).take len).length = len := by
        simp; omega
      refine ⟨_, rfl, by omega, fits_arr.mpr ⟨_, rfl, rfl, fun x member => ?_⟩⟩
      exact fit x (List.mem_of_mem_drop (List.mem_of_mem_take member))
  · simp [Borrow.NoAlias.paramTyOk, Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef,
      ‹RefOk _ _ a _ width›.holdsRef] at param

/-- What a call passes for arguments of its parameters' types fits the parameters. -/
public theorem passArgs_fits {width : Width} {tys : List Ty} {st : State}
    (store : StoreOk tys st width) :
    ∀ {params : List Ty} {vals passed : List Val},
      Each (ValOk tys tys.length · · width) params vals →
        (∀ ty ∈ params, Borrow.NoAlias.paramTyOk ty = true) →
        st.passArgs params vals = some passed → Each (PassedFits · · width) params passed
  | [], [], passed, _, _, got => by
    simp [State.passArgs] at got; subst got; trivial
  | ty :: params, v :: vals, passed, each, ok, got => by
    simp only [State.passArgs] at got
    split at got <;> cases got
    exact
      ⟨passArg_fits store each.1 (ok ty (by simp)) ‹_›,
        passArgs_fits store each.2 (fun t member => ok t (by simp [member])) ‹_›⟩
  | [], _ :: _, _, each, _, _ | _ :: _, [], _, each, _, _ => each.elim

/-- Writing back final values that fit the exclusive parameters keeps the store's types. -/
public theorem writeBack_ok {width : Width} {tys : List Ty} :
    ∀ {params : List Ty} {vals passed finals : List Val} {st st' : State},
      StoreOk tys st width →
        Each (ValOk tys tys.length · · width) params vals →
        FinalsFit params passed finals width →
        st.writeBack params vals finals = some st' → StoreOk tys st' width
  | [], [], [], finals, st, st', store, _, fit, written => by
    cases fit; simp only [State.writeBack, Option.some.injEq] at written; subst written; exact store
  | ty :: params, v :: vals, p :: passed, finals, st, st', store, each, fit, written => by
    simp only [FinalsFit] at fit
    simp only [State.writeBack] at written
    split at fit
    · rename_i exclusive
      obtain ⟨final, rest, rfl, finalFits, fit⟩ := fit
      simp only [exclusive, ↓reduceIte] at written
      split at written <;> try cases written
      rename_i st'' argWritten
      refine writeBack_ok ?_ each.2 fit written
      rcases each.1.cases with ⟨noRef, -⟩ | ref | ⟨_, _, _, _, rfl, -⟩
      · cases ty <;>
          simp only [Ty.isExclusive, Lower.Ty.holdsRef, Bool.false_eq_true,
            reduceCtorEq] at exclusive noRef
      · cases ty <;> cases v <;> simp only [RefOk] at ref <;>
          simp only [Ty.isExclusive] at exclusive
        · exact store.set ref.2 ref.1 finalFits argWritten
        · rename_i elem array start len
          obtain ⟨noRef, -, n, within, to⟩ := ref
          obtain ⟨elems, -, finalFit⟩ := finalFits
          obtain ⟨new, rfl, -, newFit⟩ := fits_arr.mp finalFit
          obtain ⟨w, got, okW⟩ :=
            store.get to
              (by
                have := to.1; omega)
          obtain ⟨old, rfl, length, oldFit⟩ :=
            fits_arr.mp (okW.fits (by simpa [Lower.Ty.holdsRef] using noRef))
          simp only [State.writeArg, got] at argWritten
          split at argWritten <;> try cases argWritten
          refine
            store.set to (by simpa [Lower.Ty.holdsRef] using noRef)
              (fits_arr.mpr
                ⟨_, rfl, by
                  simp; omega, fun x m => ?_⟩)
              argWritten
          simp only [List.mem_append] at m
          rcases m with (m | m) | m
          · exact oldFit x (List.mem_of_mem_take m)
          · exact newFit x m
          · exact oldFit x (List.mem_of_mem_drop m)
      · simp [Ty.isExclusive] at exclusive
    · rename_i shared; simp only [shared] at written; exact writeBack_ok store each.2 fit written
  | [], [], _ :: _, _, _, _, _, _, fit, _ | _ :: _, _ :: _, [], _, _, _, _, _, fit, _ => fit.elim
  | [], _ :: _, _, _, _, _, _, each, _, _ | _ :: _, [], _, _, _, _, _, each, _, _ => each.elim

/-! ## Extern calls -/

private theorem ofBytes_fits {width : Width} {ty : Ty} {bytes : List UInt8} {v : Val}
    (read : ty.ofBytes? width bytes = some v) : Fits ty v width := by
  rw [Fits, Lower.Sim.ofBytes_encode read]; rfl

/-- The final values Core reads back from an extern call's answer fit the exclusive parameters. -/
private theorem externFinals_fit {width : Width} :
    ∀ {tys : List Ty} {passed : List Val} {params : List ExternParam} {out : List UInt8}
      {written : ExternFinals},
      externParams width tys passed = some params →
        externFinals width params out = some written → FinalsFit tys passed written.finals width
  | [], [], params, out, written, crossed, read => by
    simp only [externParams, Option.some.injEq] at crossed; subst crossed
    simp only [externFinals, Option.some.injEq] at read; subst read; rfl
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
      · split at read <;> cases read;
        exact ⟨_, _, rfl, ofBytes_fits ‹_›, externFinals_fit laterIs ‹_›⟩
    | slice exclusive elem =>
      simp only [externParam] at hereIs; split at hereIs <;> try cases hereIs
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hereIs
      cases exclusive <;> simp only [Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at read ⊢
      · exact externFinals_fit laterIs read
      · split at read <;> cases read;
        exact ⟨_, _, rfl, ⟨_, rfl, ofBytes_fits ‹_›⟩, externFinals_fit laterIs ‹_›⟩
    | _ =>
      simp only [externParam, Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at hereIs read ⊢
      (repeat' split at hereIs) <;> try cases hereIs
      all_goals try obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hereIs
      all_goals exact externFinals_fit laterIs read
  | [], _ :: _, _, _, _, crossed, _ | _ :: _, [], _, _, _, crossed, _ => by
    simp [externParams] at crossed

/-- A C function or a system call gives back what fits its signature. -/
public theorem callExtern_fits {ctx : Ctx} {name : ExternName} {sig : Sig}
    {passed : List Val} {world : World} {r : CallResult}
    (called : ctx.callExtern name sig passed world = some r) :
    Fits sig.result r.result ctx.width ∧ FinalsFit sig.params passed r.finals ctx.width := by
  unfold Ctx.callExtern at called
  repeat'
    (first
      | split at called
      | simp only at called)
  all_goals try cases called
  all_goals refine ⟨?_, externFinals_fit ‹_› ‹_›⟩
  all_goals
    rename_i result
    simp only [externResult] at result
    split at result <;> exact ofBytes_fits result

/-! ## Operations on scalars -/

private theorem size_pow (width : Width) (s : Scalar) : ∃ k, s.size width = 2 ^ k := by
  rcases width.valid with h | h <;> cases s <;> simp only [Scalar.size, h] <;>
    first
    | exact ⟨64, rfl⟩
    | exact ⟨8, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨32, rfl⟩

private theorem size_pos (width : Width) (s : Scalar) : 0 < s.size width :=
  Nat.pos_of_dvd_of_pos (Scalar.size_dvd width s) (by decide)

private theorem valOk_scalar {width : Width} {tys : List Ty} {bound : Nat} {s : Scalar} {n : Nat}
    (lt : n < s.size width) : ValOk tys bound (.scalar s) (.scalar s n) width :=
  .of_fits rfl (fits_scalar.mpr ⟨_, rfl, lt⟩)

private theorem binTy_arith {op : BinOp} {s : Scalar} {ty : Ty} (h : Check.binTy op s = .ok ty) :
    match op with
    | .eq | .ne | .lt | .le => ty = .bool
    | _ => ty = .scalar s := by
  cases op <;> simp only [Check.binTy] at h <;>
    first
    | (cases h; rfl)
    | (split at h <;> cases h; rfl)

/-- An operation on numbers of a scalar type gives a value of its result type. -/
public theorem binOp_ok {width : Width} {tys : List Ty} {bound : Nat} {op : BinOp} {s : Scalar}
    {a b : Nat} {ty : Ty} {v : Val} (fitsA : a < s.size width) (fitsB : b < s.size width)
    (typed : Check.binTy op s = .ok ty) (applied : op.apply width s a b = some v) :
    ValOk tys bound ty v width := by
  obtain ⟨k, pow⟩ := size_pow width s
  have boolOk : ∀ flag : Bool, ValOk tys bound (.scalar .bool) (.bool flag) width := fun flag =>
    .of_fits rfl (fits_scalar.mpr ⟨_, rfl, by cases flag <;> simp [Scalar.size]⟩)
  have resultOk :
    ∀ ok n, n < s.size width → s.result ok n = some v → ValOk tys bound (.scalar s) v width :=
    fun ok n lt h => by
    simp only [Scalar.result] at h; split at h <;> cases h; exact valOk_scalar lt
  -- a signed operation gives an `Int64` or `Int32` modulo its size, or a comparison's `Bool`
  by_cases signed : (s.signed && op.isSigned) = true
  · have ofIntOk :
      ∀ ok z, s.result ok (s.ofInt width z) = some v → ValOk tys bound (.scalar s) v width :=
      fun ok z h =>
      resultOk ok _
        (by
          have pos : (0 : Int) < s.size width := by exact_mod_cast size_pos width s
          have := Int.emod_lt_of_pos z pos; simp only [Scalar.ofInt]; omega)
        h
    simp only [BinOp.apply, signed, ↓reduceIte] at applied
    cases op with
    | add
    | sub
    | mul
    | div
    | mod
    | shr =>
      cases binTy_arith typed; exact ofIntOk _ _ applied
    | lt
    | le =>
      cases binTy_arith typed; cases applied; exact boolOk _
    | _ =>
      simp only [BinOp.applySigned] at applied; cases applied
  rw [BinOp.apply_of_nat (by simpa using signed)] at applied
  cases op with
  | eq
  | ne
  | lt
  | le =>
    cases binTy_arith typed; cases applied; exact boolOk _
  | add
  | sub
  | mul =>
    cases binTy_arith typed
    simp only [BinOp.applyNat, Scalar.result, Bool.and_eq_true, decide_eq_true_eq] at applied
    split at applied <;> cases applied; exact valOk_scalar (by omega)
  | div
  | mod
  | shr =>
    cases binTy_arith typed; simp only [BinOp.applyNat] at applied
    refine resultOk _ _ (Nat.lt_of_le_of_lt ?_ fitsA) applied
    first
    | exact Nat.div_le_self _ _
    | exact Nat.mod_le _ _
    | exact Nat.shiftRight_le _ _
  | addW
  | subW
  | mulW
  | shl =>
    cases binTy_arith typed; simp only [BinOp.applyNat] at applied
    exact resultOk _ _ (Nat.mod_lt _ (size_pos width s)) applied
  | mulHi =>
    cases binTy_arith typed; simp only [BinOp.applyNat] at applied
    exact resultOk _ _ (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' fitsA fitsB)) applied
  | band
  | bor
  | bxor =>
    cases binTy_arith typed; simp only [BinOp.applyNat] at applied
    refine resultOk _ _ ?_ applied; rw [pow] at fitsA fitsB ⊢
    first
    | exact Nat.lt_of_le_of_lt Nat.and_le_left fitsA
    | exact Nat.or_lt_two_pow fitsA fitsB
    | exact Nat.xor_lt_two_pow fitsA fitsB

/-- A checked operation gives a `Result` of its type. -/
public theorem checkedOp_ok {width : Width} {tys : List Ty} {bound : Nat} {op : CheckedOp}
    {s : Scalar} {a b : Nat} {v : Val} (fitsA : a < s.size width)
    (applied : op.apply width s a b = some v) :
    ValOk tys bound (.result .unit (.scalar s)) v width := by
  refine .of_fits (by simp [Lower.Ty.holdsRef, Lower.Ty.holdsRef.TyList.holdsRef]) ?_
  have fit :
    ∀ tag p t,
      (TyList.cons (.scalar s) (.cons .unit .nil)).get? tag = some t →
        Fits t p width → tag < 2 → Fits (.result .unit (.scalar s)) (.enum tag p) width :=
    fun tag p t got fits lt =>
      fits_enum.mpr ⟨tag, p, t, rfl, by rcases width.valid with h | h <;> simp [h] <;> omega, got, fits⟩
  simp only [CheckedOp.apply] at applied
  split at applied <;> try cases applied
  cases op <;> cases applied <;> split
  all_goals
    first
    | exact fit 0 _ _ rfl (fits_scalar.mpr ⟨_, rfl, by omega⟩) (by omega)
    | exact fit 1 _ _ rfl (fits_unit.mpr rfl) (by omega)

/-- A unary operation on a number of a scalar type gives a value of its result type. -/
public theorem unOp_ok {width : Width} {tys : List Ty} {bound : Nat} {op : UnOp} {s : Scalar}
    {a : Nat} {ty : Ty} {v : Val} (fitsA : a < s.size width) (typed : Check.unTy op s = .ok ty)
    (applied : op.apply width s a = some v) : ValOk tys bound ty v width := by
  -- a conversion keeps the number, or takes it modulo the target's size
  cases op
  case conv t =>
    simp only [Check.unTy] at typed; split at typed <;> cases typed
    obtain ⟨_, rfl, lt, -⟩ := UnOp.conv_word applied fitsA; exact valOk_scalar lt
  case convW t =>
    simp only [Check.unTy] at typed; split at typed <;> cases typed
    obtain rfl := UnOp.convW_number applied; exact valOk_scalar (Nat.mod_lt _ (size_pos width t))
  case not =>
    cases s <;> cases typed <;> cases applied <;>
      exact
        valOk_scalar
          (by
            simp only [Scalar.size] at fitsA ⊢; omega)
  case toU64 =>
    cases typed; cases applied; have := Nat.le_of_dvd (by decide) (Scalar.size_dvd width s)
    exact
      valOk_scalar
        (by
          simp only [Scalar.size]; omega)
  case toU8 =>
    cases typed; simp only [UnOp.apply] at applied; split at applied <;> cases applied
    exact
      valOk_scalar
        (by
          simp only [Scalar.size]; omega)
  case toU8W =>
    cases typed; cases applied;
    exact
      valOk_scalar
        (by
          simp only [Scalar.size]; omega)
  case toUsize =>
    cases typed; simp only [UnOp.apply] at applied; split at applied <;> cases applied
    exact
      valOk_scalar
        (by
          have := Nat.two_pow_pos width.bits
          simp only [Scalar.size, Width.max] at *; omega)

end Millipede.TypeSound
