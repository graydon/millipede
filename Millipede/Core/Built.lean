module

public import Millipede.Core.CloseCoh

@[expose] public section

/-!
# Built types of functions

A type is built (`Ty.Built`) when it is made from canonical types by the struct and sum builders
and arrays, which is what the padding proofs need: the bytes of a value of a built type with its
padding zeroed are its encoding. The class `Data.Built α` records that the carrier `α` with its
`Data` instance is built. This file gives the class its instances for the scalars, `Unit`, sizes,
ghosts, pairs, `Option`, arrays and the tuples of `&mut` results, and `deriving Data` adds one for
each struct and enum it derives. A type with a hand-written `Data` instance, such as `Except` or a
token type, has none, because the universe of `Data` instances is open and its `repr` may read
padding. `Slots` has none either, since its empty cells may hold anything, so a slice parameter is
built when its element type is (`Ty.ParamBuilt`).

`mp def` proves of each function that its parameter, `&mut` referent and result types are built
(`f.built : Sig.Built …`), by instance search over these classes, and it flags a type with a
hand-written instance. `mp program` proves the same of every function of its library
(`p.lib_built : p.compLib.Built`) from each function's `f.built`, and by instance search for an
instance of a generic function, whose types are closed in the library.

Theorem map:
- `Ty.Built.ofWord`, `Ty.Built.ofEmpty`: a canonical type of one word, or of no bytes, is built;
  they give the instances of the scalars, sizes, `Unit` and ghosts.
- `Ty.Built.pair`, `Ty.Built.tup`: pairs and tuples of built types are built, which
  `Sig.Built.toRef` uses for the signature of a reference function in a library.
- `Closure.table_built`: the table of a closure whose signatures are built has built functions,
  which `Compile.Lib.built_of` turns into `Compile.Lib.Built` for `mp program`.
- `FnDef.Built.canon`: a built function whose result type has no padding has a canonical result
  type (`Ty.Built.canonical_of_padFree`).
-/

namespace Millipede

/-- The carrier `α` with its `Data` instance is a built type. This is proof-only evidence, which
instance search assembles for a closed type. -/
class Data.Built (α : Type) [Data α] : Prop where
  /-- the type is built -/
  built : Ty.Built ⟨α⟩

/-- A type whose carrier has a `Data.Built` instance is built. -/
theorem Ty.built (t : Ty) [h : Data.Built t.carrier] : t.Built := h.built

/-! ## Instances -/

/-- A canonical type of one word is built, since a word has no padding. -/
theorem Ty.Built.ofWord {α : Type} [Data α] [hc : Data.Canonical α] (w : Width)
    (hs : Data.shape α = .word w) : Ty.Built ⟨α⟩ :=
  .canonical ⟨α⟩ hc (fun x => by
      show Shape.canonBytes (Data.shape α) _ = _
      rw [hs]; rfl)
    (fun b hb => by
      change b ∈ Shape.padBits (Data.shape α) at hb
      rw [hs] at hb; simp only [Shape.padBits, List.mem_replicate] at hb; exact hb.2)

/-- A canonical type of no bytes whose shape is a ghost or the empty struct is built. -/
theorem Ty.Built.ofEmpty {α : Type} [Data α] [hc : Data.Canonical α]
    (hs : Data.shape α = .ghost ∨ Data.shape α = .prod []) : Ty.Built ⟨α⟩ := by
  refine .canonical ⟨α⟩ hc (fun x => ?_) (fun b hb => ?_)
  · have hl : (Data.encodeBytes x).length = (Data.shape α).size := (Data.encode x).2
    show Shape.canonBytes (Data.shape α) _ = _
    rcases hs with hs | hs <;> rw [hs] at hl ⊢
    · rfl
    · have : Data.encodeBytes x = [] := List.eq_nil_of_length_eq_zero hl
      rw [this]; rfl
  · change b ∈ Shape.padBits (Data.shape α) at hb
    rcases hs with hs | hs <;> rw [hs] at hb <;> simp [Shape.padBits, Shape.padBitsFields, Shape.size, Shape.prodEnd, Shape.alignMax, alignUp] at hb

/-- A scalar is built. -/
theorem Data.scalar_built {α : Type} (w : Width) (toNat : α → Nat) :
    @Data.Built α (Data.scalar w toNat) :=
  @Data.Built.mk α (Data.scalar w toNat)
    (@Ty.Built.ofWord α (Data.scalar w toNat) (Data.scalar_canonical w toNat) w rfl)

instance : Data.Built UInt64 := ⟨Ty.Built.ofWord .w64 rfl⟩
instance : Data.Built Bool := ⟨Ty.Built.ofWord .w8 rfl⟩
instance : Data.Built Unit := ⟨Ty.Built.ofEmpty (.inr rfl)⟩
instance : Data.Built UInt8 := Data.scalar_built _ _
instance : Data.Built UInt16 := Data.scalar_built _ _
instance : Data.Built UInt32 := Data.scalar_built _ _
instance : Data.Built Int8 := Data.scalar_built _ _
instance : Data.Built Int16 := Data.scalar_built _ _
instance : Data.Built Int32 := Data.scalar_built _ _
instance : Data.Built Int64 := Data.scalar_built _ _
instance (n : Nat) : Data.Built (Fin n) := Data.scalar_built _ _
instance : @Data.Built Word Data.word := @Data.Built.mk Word Data.word (@Ty.Built.ofWord Word Data.word _ .w64 rfl)
instance {α : Type} : Data.Built (Ghost α) := ⟨Ty.Built.ofEmpty (.inl rfl)⟩
instance {p : Prop} : Data.Built (PLift p) := ⟨Ty.Built.ofEmpty (.inl rfl)⟩

/-- A struct of built field types is built. -/
theorem Data.struct_built {S : Type} (fs : List (Field S))
    (hf : ∀ f ∈ fs, Ty.Built (@Ty.mk f.T f.inst)) : @Data.Built S (Data.struct fs) :=
  @Data.Built.mk S (Data.struct fs) (Ty.Built.struct fs hf)

/-- A sum of at most `2^64` variants of built payload types is built. -/
theorem Data.sum_built {S : Type} (vs : List (Variant S)) (cover : ∀ s, ∃ v ∈ vs, (v.proj s).isSome)
    (few : vs.length ≤ 2 ^ 64) (hv : ∀ v ∈ vs, Ty.Built (@Ty.mk v.T v.inst)) :
    @Data.Built S (Data.sum vs cover) :=
  @Data.Built.mk S (Data.sum vs cover) (Ty.Built.sum vs cover few hv)

/-- Every field type of a struct is built, which instance search proves of the literal list of
fields of a derived struct. This is proof-only evidence. -/
class Fields.Built {S : Type} (fs : List (Field S)) : Prop where
  /-- each field type is built -/
  built : ∀ f ∈ fs, Ty.Built (@Ty.mk f.T f.inst)

instance {S : Type} : Fields.Built ([] : List (Field S)) := ⟨by simp⟩

instance {S T : Type} {inst : Data T} [hT : @Data.Built T inst] {get : S → T} {fs : List (Field S)}
    [h : Fields.Built fs] : Fields.Built (@Field.mk S T inst get :: fs) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hT.built, h.built⟩⟩

instance {S : Type} {fs : List (Field S)} [h : Fields.Built fs] : Fields.Built (Field.ghost S :: fs) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨Ty.Built.ofEmpty (α := Ghost Unit) (.inl rfl), h.built⟩⟩

/-- Every payload type of a sum is built, which instance search proves of the literal list of
variants of a derived enum. This is proof-only evidence. -/
class Variants.Built {S : Type} (vs : List (Variant S)) : Prop where
  /-- each payload type is built -/
  built : ∀ v ∈ vs, Ty.Built (@Ty.mk v.T v.inst)

instance {S : Type} : Variants.Built ([] : List (Variant S)) := ⟨by simp⟩

instance {S T : Type} {inst : Data T} [hT : @Data.Built T inst] {proj : S → Option T}
    {vs : List (Variant S)} [h : Variants.Built vs] : Variants.Built (@Variant.mk S T inst proj :: vs) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hT.built, h.built⟩⟩

/-- A struct whose field types instance search finds built is built; `deriving Data` gives each
struct it derives this instance. -/
theorem Data.struct_built' {S : Type} (fs : List (Field S)) [h : Fields.Built fs] :
    @Data.Built S (Data.struct fs) :=
  Data.struct_built fs h.built

/-- A sum whose payload types instance search finds built is built; `deriving Data` gives each
enum it derives this instance. -/
theorem Data.sum_built' {S : Type} (vs : List (Variant S)) (cover : ∀ s, ∃ v ∈ vs, (v.proj s).isSome)
    (few : vs.length ≤ 2 ^ 64) [h : Variants.Built vs] : @Data.Built S (Data.sum vs cover) :=
  Data.sum_built vs cover few h.built

instance {α β : Type} [Data α] [Data β] [Data.Built α] [Data.Built β] : Data.Built (α × β) :=
  Data.struct_built _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                          rintro f (rfl | rfl) <;> exact Data.Built.built)

instance {α : Type} [Data α] [Data.Built α] : Data.Built (Option α) :=
  Data.sum_built _ _ (by simp) (by simp only [List.mem_cons, List.not_mem_nil, or_false]
                                   rintro v (rfl | rfl) <;> exact Data.Built.built)

instance {α : Type} [Data α] [Data.Built α] (n : Nat) : Data.Built (Vector α n) :=
  ⟨Ty.Built.arr ⟨α⟩ n Data.Built.built⟩

/-- The tuple of no `&mut` results is built. -/
instance : Data.Built (Ty.tup []).carrier := inferInstanceAs (Data.Built Unit)

/-- A tuple of built types is built. -/
instance {t : Ty} {ts : List Ty} [Data.Built t.carrier] [Data.Built (Ty.tup ts).carrier] :
    Data.Built (Ty.tup (t :: ts)).carrier :=
  inferInstanceAs (Data.Built (t.carrier × (Ty.tup ts).carrier))

/-! ## Signatures -/

/-- A parameter type is built, or is a slice view whose element type is built. This is proof-only
evidence. -/
inductive Ty.ParamBuilt : Ty → Prop where
  /-- a built type -/
  | built {t : Ty} (h : t.Built) : Ty.ParamBuilt t
  /-- the cells of a slice view of a built element type -/
  | slots {t : Ty} (n : Nat) (h : t.Built) : Ty.ParamBuilt (t.slots n)

/-- Every parameter type of a list is built or a slice view of a built type, which instance
search proves of a closed list of types. This is proof-only evidence. -/
class Tys.ParamsBuilt (ts : List Ty) : Prop where
  /-- each type is built or a slice view of a built type -/
  built : ∀ t ∈ ts, t.ParamBuilt

/-- Every type of a list is built, which instance search proves of a closed list of types. This
is proof-only evidence. -/
class Tys.Built (ts : List Ty) : Prop where
  /-- each type is built -/
  built : ∀ t ∈ ts, t.Built

instance : Tys.ParamsBuilt [] := ⟨by simp⟩
instance : Tys.Built [] := ⟨by simp⟩

instance (priority := low) {t : Ty} {ts : List Ty} [Data.Built t.carrier] [h : Tys.ParamsBuilt ts] :
    Tys.ParamsBuilt (t :: ts) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨.built (Ty.built t), h.built⟩⟩

instance {α : Type} [Data α] [hα : Data.Built α] {n : Nat} {ts : List Ty} [h : Tys.ParamsBuilt ts] :
    Tys.ParamsBuilt (⟨Slots α n⟩ :: ts) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨.slots (t := ⟨α⟩) n hα.built, h.built⟩⟩

instance {t : Ty} {ts : List Ty} [Data.Built t.carrier] [h : Tys.Built ts] : Tys.Built (t :: ts) :=
  ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨Ty.built t, h.built⟩⟩

/-- The types of a function's signature are built: each parameter type is built or a slice view
of a built type, and each `&mut` referent type and the result type are built. This is proof-only
evidence, which `mp def` proves of each function as `f.built`. -/
structure Sig.Built (params outs : List Ty) (ret : Ty) : Prop where
  /-- each parameter type is built or a slice view of a built type -/
  params : ∀ t ∈ params, t.ParamBuilt
  /-- each `&mut` referent type is built -/
  outs : ∀ t ∈ outs, t.Built
  /-- the result type is built -/
  ret : ret.Built

/-- The signature types of closed types are built when instance search finds them so. -/
theorem Sig.Built.ofInst (params outs : List Ty) (ret : Ty) [hp : Tys.ParamsBuilt params]
    [ho : Tys.Built outs] [Data.Built ret.carrier] : Sig.Built params outs ret :=
  ⟨hp.built, ho.built, Ty.built ret⟩

/-- A pair of built types is built, since a pair is a struct of its two components. -/
theorem Ty.Built.pair {a b : Ty} (ha : a.Built) (hb : b.Built) : (Ty.pair a b).Built :=
  Ty.Built.struct (S := a.carrier × b.carrier) [⟨Prod.fst⟩, ⟨Prod.snd⟩] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro f (rfl | rfl)
    · exact ha
    · exact hb)

/-- A tuple of built types is built. -/
theorem Ty.Built.tup : (ts : List Ty) → (∀ t ∈ ts, t.Built) → (Ty.tup ts).Built
  | [], _ => Ty.Built.ofEmpty (α := Unit) (.inr rfl)
  | t :: ts, h => Ty.Built.pair (h t List.mem_cons_self) (Ty.Built.tup ts fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- The signature of a reference function in a library returns the result with the final values
of its `&mut` parameters, and is built when the function's types are. -/
theorem Sig.Built.toRef {params outs : List Ty} {ret : Ty} (h : Sig.Built params outs ret) :
    Sig.Built params [] (Ty.pair ret (Ty.tup outs)) :=
  ⟨h.params, by simp, Ty.Built.pair h.ret (Ty.Built.tup outs h.outs)⟩

/-- The parameter and result types of a signature of a library are built. -/
abbrev FSig.Built (s : FSig) : Prop := Sig.Built s.params [] s.ret

/-- The parameter and result types of a function of a table are built. -/
abbrev FnDef.Built (f : FnDef) : Prop := Sig.Built f.params [] f.ret

/-- Every signature of a list is built, as a chain of conjunctions that `mp program` proves one
signature at a time. -/
def FSig.AllBuilt : List FSig → Prop
  | [] => True
  | s :: ss => s.Built ∧ FSig.AllBuilt ss

/-- The functions of the table of a closure whose signatures are built are built, since each has
its signature's types. -/
theorem Closure.table_built : {fnSigs : List FSig} → (K : Closure fnSigs) → FSig.AllBuilt fnSigs →
    ∀ f ∈ K.table, f.Built
  | _, .nil, _ => by simp [Closure.table]
  | _, .cons _ _ K, ⟨hs, hr⟩ => by
    simp only [Closure.table, List.mem_cons, forall_eq_or_imp]
    exact ⟨hs, Closure.table_built K hr⟩

/-- Every function of a library's table is built. This is proof-only evidence, which `mp program`
proves as `p.lib_built`. -/
def Compile.Lib.Built {p : Program} (l : Compile.Lib p) : Prop := ∀ f ∈ l.T, f.Built

/-- A library whose signatures are built has built functions. -/
theorem Compile.Lib.built_of {p : Program} (l : Compile.Lib p) (h : FSig.AllBuilt l.lp.fnSigs) : l.Built :=
  Closure.table_built _ h

/-- A built function whose result type has no padding has a canonical result type, so the bytes
that represent its result are the result's encoding. -/
theorem FnDef.Built.canon {f : FnDef} (hb : f.Built) (hpad : f.ret.data.shape.padFree = true) :
    Data.Canonical f.ret.carrier :=
  Ty.Built.canonical_of_padFree hb.ret hpad

end Millipede
