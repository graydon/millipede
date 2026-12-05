module

public import Millipede.Core.Program
public import Millipede.Core.ValWf

@[expose] public section

/-!
# Safe evaluation keeps values well formed

`Exp.denote_wf` says that a safe evaluation of a term from a well-formed environment returns a
well-formed value, so a size computed by a program is at most `Word.max`. It holds of a term that
satisfies `Exp.WfOk`, a static condition on the parts of a term that the value semantics cannot
see into. Each lens, constructor and split the term uses keeps values well formed, each literal is
well formed, the default value of a partial selector is well formed, each loop runs at most
`Word.max + 1` times so that its counter is a size, and no primitive wraps a size around.
`Program.safe_of_wf` uses it to reduce a program's obligations to those of `step` on a
well-formed root.

## Theorem map

The headline theorem is `Exp.denote_wf`. Its cases rest on the lemmas of the first part of the
file, one for each lens, constructor, split, argument list and primitive, and on
`loopDenote_keeps` and `Data.wf_counter` for loops. `Exp.safeWf_of_safe` and `Exp.safe_of_safeWf`
compare the obligations of `Exp.safe` with those of `Exp.safeWf`. `Exp.safeArgs` adds to those of
`Exp.safe` that each call by signature has well-formed arguments, which a callee compiled on its own
needs. `Exp.safeArgs_of_safeWf` uses `Exp.denote_wf` and `loopSafe_of_inv`, and gives both
`Exp.safe_of_safeWf` and `Exp.safeArgs_of_safe`; `Exp.safeArgs_of_safe_nil` needs no premise for a
term that makes no call by signature. For programs, `Program.wf_run` applies `Exp.denote_wf` to every root,
`Program.safe_of_wf` follows from it, and `Program.safe_of_safeWf` combines it with
`Exp.safe_of_safeWf`.
-/

namespace Millipede

/-! ## Static conditions -/

/-- A lens keeps values well formed: the field of a well-formed struct is well formed, and storing
a well-formed field into a well-formed struct gives a well-formed struct. -/
def Lens.WfLaw {s t : Ty} (l : Lens s t) : Prop :=
  (∀ x, Data.wf x → Data.wf (l.get x)) ∧ ∀ x v, Data.wf x → Data.wf v → Data.wf (l.set x v)

/-- A constructor builds a well-formed value from well-formed arguments. -/
def Ctor.WfLaw {ps : List Ty} {t : Ty} (c : Ctor ps t) : Prop :=
  ∀ env : Env ps, env.wf → Data.wf (c.build env)

/-- A split of a well-formed value gives a well-formed payload or rest. -/
def Split.WfLaw {t p q : Ty} (sp : Split t p q) : Prop :=
  ∀ x, Data.wf x → (∀ a, sp.split x = .inl a → Data.wf a) ∧ (∀ b, sp.split x = .inr b → Data.wf b)

/-- The law of a lens on a struct, stated with the struct's fields. -/
theorem Lens.wfLaw_struct {S : Type} {fs : List (Field S)} {t : Ty}
    (l : Lens (@Ty.mk S (Data.struct fs)) t) (hg : ∀ x, Fields.wf fs x → Data.wf (l.get x))
    (hs : ∀ x v, Fields.wf fs x → Data.wf v → Fields.wf fs (l.set x v)) : l.WfLaw :=
  ⟨hg, hs⟩

/-- The law of a constructor of a struct, stated with the struct's fields. -/
theorem Ctor.wfLaw_struct {S : Type} {fs : List (Field S)} {ps : List Ty}
    (c : Ctor ps (@Ty.mk S (Data.struct fs))) (h : ∀ env : Env ps, env.wf → Fields.wf fs (c.build env)) :
    c.WfLaw := h

/-- The law of a constructor of an enum, stated with the enum's variants. -/
theorem Ctor.wfLaw_sum {E : Type} {vs : List (Variant E)} {cover : ∀ s, ∃ v ∈ vs, (v.proj s).isSome}
    {ps : List Ty} (c : Ctor ps (@Ty.mk E (Data.sum vs cover)))
    (h : ∀ env : Env ps, env.wf → Variants.wf vs (c.build env)) : c.WfLaw := h

/-- The law of a split of an enum, stated with the enum's variants. -/
theorem Split.wfLaw_sum {E : Type} {vs : List (Variant E)} {cover : ∀ s, ∃ v ∈ vs, (v.proj s).isSome}
    {p q : Ty} (sp : Split (@Ty.mk E (Data.sum vs cover)) p q)
    (h : ∀ x, Variants.wf vs x → (∀ a, sp.split x = .inl a → Data.wf a) ∧
      (∀ b, sp.split x = .inr b → Data.wf b)) : sp.WfLaw := h

/-- The primitive's result is well formed when its arguments are and its obligation holds. Only
the wrapping primitives whose result is a size fail this, since their result may exceed
`Word.max`. -/
def Prim.keepsWf {ps : List Ty} {r : Ty} : Prim ps r → Bool
  | .addWrap | .subWrap | .mulWrap | .wordOfU64Wrap => false
  | _ => true

/-- The lenses of a place keep values well formed. A partial selector reads its default value
only when the place's obligation `Place.ok` fails, so the defaults are not constrained here. -/
def Place.WfOk {varTypes : List Ty} : {t : Ty} → Place varTypes t → Prop
  | _, .var _ => True
  | _, .field p l => p.WfOk ∧ l.WfLaw
  | _, .index (dflt := _) p _ => p.WfOk
  | _, .slot (dflt := _) p _ => p.WfOk
  | _, .range p _ _ => p.WfOk
  | _, .pair2 (dflt := _) p _ _ => p.WfOk
  | _, .rangeS _ _ _ => True
  | _, .pair2S (dflt := _) _ _ _ => True

/-- The default values of a place's partial selectors are well formed. A place written back after
a call needs it, because its obligation `Place.ok` is known only before the call. -/
def Place.DfltWf {varTypes : List Ty} : {t : Ty} → Place varTypes t → Prop
  | _, .var _ => True
  | _, .field p _ => p.DfltWf
  | _, .index (t := t) (dflt := _) p _ => p.DfltWf ∧ Data.wf (default : t.carrier)
  | _, .slot (t := t) (dflt := _) p _ => p.DfltWf ∧ Data.wf (default : t.carrier)
  | _, .range p _ _ => p.DfltWf
  | _, .pair2 (t := t) (dflt := _) p _ _ => p.DfltWf ∧ Data.wf (default : t.carrier)
  | _, .rangeS _ _ _ => True
  | _, .pair2S (t := t) (dflt := _) _ _ _ => Data.wf (default : t.carrier)

/-- The static condition of reference arguments: well-formed literals and places. -/
def RArgs.WfOk {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Prop
  | _, _, .nil => True
  | _, _, .own a as => a.litWf ∧ as.WfOk
  | _, _, .shr p as => p.WfOk ∧ as.WfOk
  | _, _, .mut p as => p.WfOk ∧ p.DfltWf ∧ as.WfOk

/-- The static condition of extern arguments: the places of the mutable slices. -/
def EArgs.WfOk {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Prop
  | _, .nil => True
  | _, .word _ as => as.WfOk
  | _, .bufIn _ as => as.WfOk
  | _, .bufOut as => as.WfOk
  | _, .sliceOut a _ _ as => (a.WfOk ∧ a.DfltWf) ∧ as.WfOk
  | _, .wordOut p as => (p.WfOk ∧ p.DfltWf) ∧ as.WfOk

variable {fnSigs : List FSig}

/-- The static condition of `Exp.denote_wf`, described in the module documentation. -/
def Exp.WfOk : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Prop
  | _, _, .atom a => a.litWf
  | _, _, .let_ e₁ e₂ => e₁.WfOk ∧ e₂.WfOk
  | _, _, .ite _ e₁ e₂ => e₁.WfOk ∧ e₂.WfOk
  | _, _, .prim p args => p.keepsWf = true ∧ args.litWf
  | _, _, .callB _ body args => body.WfOk ∧ args.litWf
  | _, _, .call _ args => args.litWf
  | _, _, .ok a => a.litWf
  | _, _, .err a => a.litWf
  | _, _, .match_ s eE eO => s.litWf ∧ eE.WfOk ∧ eO.WfOk
  | _, _, .ext _ _ => True
  | _, _, .extMut _ args k => args.WfOk ∧ k.WfOk
  | _, _, .mk c args => c.WfLaw ∧ args.litWf
  | _, _, .read p => p.WfOk
  | _, _, .assign p a k => p.WfOk ∧ a.litWf ∧ k.WfOk
  | _, _, .case s sp eP eQ => s.litWf ∧ sp.WfLaw ∧ eP.WfOk ∧ eQ.WfOk
  | _, _, .put p _ a k => p.WfOk ∧ a.litWf ∧ k.WfOk
  | _, _, .take (dflt := _) p _ k => p.WfOk ∧ k.WfOk
  | _, _, .borrowShr p body k => p.WfOk ∧ body.WfOk ∧ k.WfOk
  | _, _, .borrowMut p body k => p.WfOk ∧ body.WfOk ∧ k.WfOk
  | _, _, .borrowMut2 p body k => p.WfOk ∧ body.WfOk ∧ k.WfOk
  | _, _, .callRefB _ req body args k =>
    (∀ env, req env → Env.wf env) ∧ args.WfOk ∧ body.WfOk ∧ k.WfOk
  | _, _, .callRef _ args k => args.WfOk ∧ k.WfOk
  | _, _, .guard _ => True
  | _, _, .loop n _ init c body k =>
    n ≤ Word.max + 1 ∧ init.litWf ∧ c.WfOk ∧ body.WfOk ∧ k.WfOk

/-- Every member of a function environment returns a well-formed value from well-formed arguments
that satisfy its precondition. -/
def FEnv.WfOut : {fnSigs : List FSig} → FEnv fnSigs → Prop
  | _, .nil => True
  | _, @FEnv.cons s _ f calleeSems => (∀ env w, env.wf → s.req env → Data.wf (f env w).1) ∧ calleeSems.WfOut

@[simp] theorem FEnv.wfOut_nil : FEnv.nil.WfOut := trivial

theorem FEnv.WfOut.get {s : FSig} : {fnSigs : List FSig} → {calleeSems : FEnv fnSigs} → calleeSems.WfOut → (m : FMem s fnSigs) →
    ∀ env w, env.wf → s.req env → Data.wf (calleeSems.get m env w).1
  | _, .cons _ _, h, .here => h.1
  | _, .cons _ _, h, .there m => h.2.get m

/-! ## Primitives -/

/-- A primitive that does not wrap a size around returns a well-formed value from well-formed
arguments when its obligation holds. -/
theorem Prim.wf_denote {ps : List Ty} {r : Ty} (p : Prim ps r) (hk : p.keepsWf = true)
    (env : Env ps) (he : env.wf) (h : p.ok env) : Data.wf (p.denote env) := by
  have hm := Word.max_lt
  have h32 := Word.le_max
  cases p <;> simp [keepsWf] at hk
  all_goals first
    | exact trivial
    | (rcases env with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
       all_goals simp only [Prim.denote, Prim.ok, Env.get, Data.word_wf, Env.wf_cons, Env.wf_nil,
         Data.wf_u64, Data.wf_u8, and_true] at he h ⊢)
  all_goals first
    | exact h
    | (rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 h)]; omega)
    | (rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h hm)]; exact h)
    | (rw [UInt64.toNat_div]; exact Nat.le_trans (Nat.div_le_self _ _) he.1)
    | (rw [UInt64.toNat_mod]; exact Nat.le_trans (Nat.mod_le _ _) he.1)
    | (simp only [UInt8.toNat_toUInt64]; have := x.toNat_lt; omega)
    | (rw [UInt64.toNat_shiftRight]; exact Nat.le_trans (Nat.shiftRight_le _ _) he.1)
    | (rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_left he.1)

/-! ## Arrays and `Slots` -/

theorem Data.wf_slots_iff {α : Type} [Data α] {n : Nat} (s : Slots α n) :
    Data.wf s ↔ ∀ k x, s.cell k = some x → Data.wf x := by
  rw [Data.wf_slots]
  constructor
  · intro h k x hx
    simp only [Slots.cell, vget] at hx
    split at hx
    · exact h k ‹_› x hx
    · cases hx
  · intro h k hk x hx
    exact h k x (by simp [Slots.cell, vget, hk, hx])

theorem Data.wf_vget {α : Type} [Data α] {n : Nat} {v : Vector α n} (hv : Data.wf v) (i : Nat)
    {d : α} (hd : n ≤ i → Data.wf d) : Data.wf (vget v i d) := by
  unfold vget; split
  · exact hv i ‹_›
  · exact hd (by omega)

theorem Data.wf_vset {α : Type} [Data α] {n : Nat} {v : Vector α n} (hv : Data.wf v) (i : Nat)
    {x : α} (hx : Data.wf x) : Data.wf (vset v i x) := by
  unfold vset; split
  · exact Data.wf_vector_set hv i ‹_› hx
  · exact hv

theorem Data.wf_cell_getD {α : Type} [Data α] {n : Nat} {s : Slots α n} (hs : Data.wf s) (i : Nat)
    {d : α} (hd : s.cell i = none → Data.wf d) : Data.wf ((s.cell i).getD d) := by
  cases h : s.cell i
  · exact hd h
  · exact (Data.wf_slots_iff s).1 hs i _ h

theorem Data.wf_setCell {α : Type} [Data α] {n : Nat} {s : Slots α n} (hs : Data.wf s) (i : Nat)
    {o : Option α} (ho : ∀ x, o = some x → Data.wf x) : Data.wf (s.setCell i o) := by
  rw [Data.wf_slots_iff] at hs ⊢
  intro k x hx
  rw [Slots.cell_setCell] at hx
  split at hx
  · exact ho x hx
  · exact hs k x hx

theorem Data.wf_vview {α : Type} [Data α] {n : Nat} {v : Vector α n} (hv : Data.wf v)
    (lo len : Nat) : Data.wf (vview v lo len) := by
  rw [Data.wf_slots_iff]
  intro k x hx
  rw [vview_cell] at hx
  split at hx
  · rw [List.getElem?_eq_some_iff] at hx
    obtain ⟨hl, rfl⟩ := hx
    have := hv (lo + k) (by simpa using hl)
    simpa using this
  · cases hx

theorem Data.wf_sview {α : Type} [Data α] {n : Nat} {s : Slots α n} (hs : Data.wf s)
    (lo len : Nat) : Data.wf (sview s lo len) := by
  rw [Data.wf_slots_iff] at hs ⊢
  intro k x hx
  rw [sview_cell] at hx
  split at hx
  · exact hs _ x hx
  · cases hx

theorem Data.wf_sunview {α : Type} [Data α] {n : Nat} {s v : Slots α n} (hs : Data.wf s)
    (hv : Data.wf v) (lo len : Nat) : Data.wf (sunview s lo len v) := by
  rw [Data.wf_slots_iff] at hs hv ⊢
  intro k x hx
  rw [sunview_cell] at hx
  split at hx
  · exact hv _ x hx
  · exact hs k x hx

theorem Data.wf_vunview {α : Type} [Data α] {n : Nat} {v : Vector α n} {s : Slots α n}
    (hv : Data.wf v) (hs : Data.wf s) (lo len : Nat) : Data.wf (vunview v lo len s) := by
  intro j hj
  simp only [vunview, Vector.getElem_ofFn]
  split
  · exact Data.wf_cell_getD hs _ (fun _ => hv j hj)
  · exact hv j hj

theorem Data.wf_vwrite {α : Type} [Data α] {n : Nat} : (v : Vector α n) → Data.wf v → (i : Nat) →
    (xs : List α) → (∀ x ∈ xs, Data.wf x) → Data.wf (vwrite v i xs)
  | _, hv, _, [], _ => hv
  | _, hv, i, x :: xs, hx =>
    Data.wf_vwrite _ (Data.wf_vset hv i (hx x (by simp))) (i + 1) xs
      (fun y hy => hx y (by simp [hy]))

/-! ## Places -/

theorem Place.wf_get {varTypes : List Ty} {env : Env varTypes} (he : env.wf) {t : Ty} (p : Place varTypes t)
    (hp : p.WfOk) (ho : p.ok env ∨ p.DfltWf) : Data.wf (p.get env) := by
  induction p with
  | var m => exact Env.wf_get he m
  | field p l ih => exact hp.2.1 _ (ih hp.1 ho)
  | index p i ih =>
    exact Data.wf_vget (ih hp (ho.imp And.left And.left)) _
      fun hn => ho.elim (fun h => absurd h.2 (by omega)) And.right
  | slot p i ih =>
    exact Data.wf_cell_getD (ih hp (ho.imp And.left And.left)) _
      fun hc => ho.elim (fun h => absurd h.2 (by simp [Slots.isFull, hc])) And.right
  | range p lo len ih => exact Data.wf_vview (ih hp (ho.imp_left And.left)) _ _
  | pair2 p i j ih =>
    have hq := ih hp (ho.imp And.left And.left)
    exact (Data.wf_pair _ _).2
      ⟨Data.wf_vget hq _ fun hn => ho.elim (fun h => absurd h.2.1 (by omega)) And.right,
        Data.wf_vget hq _ fun hn => ho.elim (fun h => absurd h.2.2.1 (by omega)) And.right⟩
  | rangeS m lo len => exact Data.wf_sview (Env.wf_get he m) _ _
  | pair2S m i j =>
    exact (Data.wf_pair _ _).2
      ⟨Data.wf_cell_getD (Env.wf_get he m) _
        fun hc => ho.elim (fun h => absurd h.1 (by simp [Slots.isFull, hc])) id,
        Data.wf_cell_getD (Env.wf_get he m) _
        fun hc => ho.elim (fun h => absurd h.2.1 (by simp [Slots.isFull, hc])) id⟩

theorem Place.wf_set {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (hp : p.WfOk) :
    ∀ {env : Env varTypes}, (p.ok env ∨ p.DfltWf) → env.wf → ∀ {v : t.carrier}, Data.wf v →
      (p.set env v).wf := by
  induction p with
  | var m => exact fun _ he _ hv => Env.wf_set he m hv
  | field p l ih => exact fun ho he _ hv => ih hp.1 ho he (hp.2.2 _ _ (p.wf_get he hp.1 ho) hv)
  | index p i ih =>
    exact fun ho he _ hv => ih hp (ho.imp And.left And.left) he
      (Data.wf_vset (p.wf_get he hp (ho.imp And.left And.left)) _ hv)
  | slot p i ih =>
    exact fun ho he _ hv => ih hp (ho.imp And.left And.left) he
      (Data.wf_setCell (p.wf_get he hp (ho.imp And.left And.left)) _ (by simpa using hv))
  | range p lo len ih =>
    exact fun ho he _ hv => ih hp (ho.imp_left And.left) he
      (Data.wf_vunview (p.wf_get he hp (ho.imp_left And.left)) hv _ _)
  | pair2 p i j ih =>
    exact fun ho he _ hv => ih hp (ho.imp And.left And.left) he
      (Data.wf_vset (Data.wf_vset (p.wf_get he hp (ho.imp And.left And.left)) _
      ((Data.wf_pair _ _).1 hv).1) _ ((Data.wf_pair _ _).1 hv).2)
  | rangeS m lo len =>
    exact fun _ he _ hv => Env.wf_set he m (Data.wf_sunview (Env.wf_get he m) hv _ _)
  | pair2S m i j =>
    exact fun _ he _ hv => Env.wf_set he m (Data.wf_setCell (Data.wf_setCell (Env.wf_get he m) _
      (by simpa using ((Data.wf_pair _ _).1 hv).1)) _ (by simpa using ((Data.wf_pair _ _).1 hv).2))

theorem RArgs.wf_denote {varTypes : List Ty} {env : Env varTypes} (he : env.wf) :
    {ps os : List Ty} → (as : RArgs varTypes ps os) → as.WfOk → as.ok env → (as.denote env).wf
  | _, _, .nil, _, _ => trivial
  | _, _, .own a as, h, ho => ⟨a.wf_denote he h.1, RArgs.wf_denote he as h.2 ho⟩
  | _, _, .shr p as, h, ho => ⟨p.wf_get he h.1 (.inl ho.1), RArgs.wf_denote he as h.2 ho.2⟩
  | _, _, .mut p as, h, ho => ⟨p.wf_get he h.1 (.inl ho.1), RArgs.wf_denote he as h.2.2 ho.2⟩

theorem RArgs.wf_writeBack {varTypes : List Ty} :
    {ps os : List Ty} → (as : RArgs varTypes ps os) → as.WfOk → {env : Env varTypes} → env.wf →
    {vs : (Ty.tup os).carrier} → Data.wf vs → (as.writeBack env vs).wf
  | _, _, .nil, _, _, he, _, _ => he
  | _, _, .own _ as, h, _, he, _, hv => RArgs.wf_writeBack as h.2 he hv
  | _, _, .shr _ as, h, _, he, _, hv => RArgs.wf_writeBack as h.2 he hv
  | _, _, .mut p as, h, _, he, _, hv =>
    RArgs.wf_writeBack as h.2.2 (p.wf_set h.1 (.inr h.2.1) he ((Data.wf_pair _ _).1 hv).1)
      ((Data.wf_pair _ _).1 hv).2

theorem EArgs.wf_fill {varTypes : List Ty} :
    {ps : List ExtParam} → (as : EArgs varTypes ps) → as.WfOk → (env : Env varTypes) → {env' : Env varTypes} →
    env'.wf → (bss : List (List UInt8)) → (hi : UInt64) → (as.fill env env' bss hi).wf
  | _, .nil, _, _, _, he, _, _ => he
  | _, .word _ as, h, env, _, he, bss, hi => EArgs.wf_fill as h env he bss hi
  | _, .bufIn _ as, h, env, _, he, bss, hi => EArgs.wf_fill as h env he bss hi
  | _, .bufOut as, h, env, _, he, bss, hi => EArgs.wf_fill as h env he bss.tail hi
  | _, .sliceOut a _ _ as, h, env, _, he, bss, hi =>
    EArgs.wf_fill as h.2 env (a.wf_set h.1.1 (.inr h.1.2) he
      (Data.wf_vwrite _ (a.wf_get he h.1.1 (.inr h.1.2)) _ _ (fun _ _ => Data.wf_u8 _))) bss.tail hi
  | _, .wordOut p as, h, env, _, he, bss, hi =>
    EArgs.wf_fill as h.2 env (p.wf_set h.1.1 (.inr h.1.2) he (Data.wf_u64 hi)) bss hi

/-! ## Terms -/

/-- An invariant of the accumulator that each iteration of a safe loop keeps holds of the loop's
result. Iteration `i` runs with the counter `UInt64.ofNat i`, and `i < N`. -/
theorem loopDenote_keeps {σ : Type} (P : σ → Prop) (N : Nat)
    (condS bodyS : UInt64 → σ → World → Prop) (cond : UInt64 → σ → World → Bool × World)
    (body : UInt64 → σ → World → σ × World)
    (hb : ∀ i acc w, i < N → P acc → (cond (UInt64.ofNat i) acc w).1 = true →
      bodyS (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).2 →
      P (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).2).1) :
    ∀ n i acc w, i + n ≤ N → P acc → loopSafe condS bodyS cond body n i acc w →
      P (loopDenote cond body n i acc w).1 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h _; exact h
  | succ n ih =>
    intro i acc w hn ha hs
    simp only [loopDenote]
    split
    · exact ha
    · rename_i hc
      exact ih _ _ _ (by omega) (hb i acc w (by omega) ha hc (hs.2 hc).1) (hs.2 hc).2

variable {calleeSems : FEnv fnSigs}

theorem Data.wf_counter {i : Nat} (h : i < Word.max + 1) :
    Data.wf (self := Ty.usize.data) (UInt64.ofNat i) := by
  have := Word.max_lt
  simp only [Data.word_wf, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Safe evaluation of a term that satisfies `Exp.WfOk` from a well-formed environment returns a
well-formed value, when every callee does. The proof is by induction on the term. Each construct
cites the lemma for its lens, constructor, split, arguments or primitive, and a loop keeps the
well-formedness of its accumulator and carried variables by `loopDenote_keeps`. -/
theorem Exp.denote_wf (oracle : Oracle) (hS : calleeSems.WfOut) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hok : e.WfOk) : ∀ (env : Env varTypes) (w : World), env.wf → e.safe oracle calleeSems env w →
      Data.wf (e.denote oracle calleeSems env w).1 := by
  induction e with
  | atom a => exact fun env _ he _ => a.wf_denote he hok
  | let_ e₁ e₂ ih₁ ih₂ =>
    exact fun env w he hs => ih₂ hok.2 _ _ ⟨ih₁ hok.1 env w he hs.1, he⟩ hs.2
  | ite c e₁ e₂ ih₁ ih₂ =>
    intro env w he hs
    simp only [Exp.denote]
    split
    · exact ih₁ hok.1 env w he (hs.1 ‹_›)
    · exact ih₂ hok.2 env w he (hs.2 ‹_›)
  | prim p args => exact fun env _ he hs => p.wf_denote hok.1 _ (args.wf_denote he hok.2) hs
  | callB _ body args ih => exact fun env w he hs => ih hok.1 _ w (args.wf_denote he hok.2) hs
  | call m args => exact fun env w he hs => hS.get m _ w (args.wf_denote he hok) hs
  | ok a => exact fun env _ he _ => (Data.wf_ok _).2 (a.wf_denote he hok)
  | err a => exact fun env _ he _ => (Data.wf_error _).2 (a.wf_denote he hok)
  | match_ s eE eO ihE ihO =>
    intro env w he hs
    have hsw := s.wf_denote he hok.1
    simp only [Exp.denote]
    revert hsw hs
    cases h : (s.denote env : Except _ _) with
    | error x => exact fun hs hsw => ihE hok.2.1 _ w ⟨hsw, he⟩ (hs.1 x h)
    | ok x => exact fun hs hsw => ihO hok.2.2 _ w ⟨hsw, he⟩ (hs.2 x h)
  | ext => exact fun _ _ _ _ => Data.wf_u64 _
  | extMut sig args k ih =>
    exact fun env w he hs => ih hok.2 _ _ ⟨Data.wf_u64 _, EArgs.wf_fill args hok.1 env he _ _⟩ hs.2
  | mk c args => exact fun env _ he _ => hok.1 _ (args.wf_denote he hok.2)
  | read p => exact fun env _ he hs => p.wf_get he hok (.inl hs)
  | assign p a k ih =>
    exact fun env w he hs => ih hok.2.2 _ w (p.wf_set hok.1 (.inl hs.1) he (a.wf_denote he hok.2.1)) hs.2
  | case s sp eP eQ ihP ihQ =>
    intro env w he hs
    have hsw := hok.2.1 _ (s.wf_denote he hok.1)
    simp only [Exp.denote]
    revert hsw hs
    cases h : sp.split (s.denote env) with
    | inl x => exact fun hs hsw => ihP hok.2.2.1 _ w ⟨hsw.1 x rfl, he⟩ (hs.1 x h)
    | inr y => exact fun hs hsw => ihQ hok.2.2.2 _ w ⟨hsw.2 y rfl, he⟩ (hs.2 y h)
  | put p i a k ih =>
    exact fun env w he hs => ih hok.2.2 _ w (p.wf_set hok.1 (.inl hs.1.1) he
      (Data.wf_setCell (p.wf_get he hok.1 (.inl hs.1.1)) _ (by simpa using a.wf_denote he hok.2.1))) hs.2
  | take p i k ih =>
    exact fun env w he hs => ih hok.2 _ w (Env.wf_cons _ _ |>.2
      ⟨Data.wf_cell_getD (p.wf_get he hok.1 (.inl hs.1.1)) _
          fun hc => absurd hs.1.2 (by simp [Slots.isFull, hc]),
        p.wf_set hok.1 (.inl hs.1.1) he
          (Data.wf_setCell (p.wf_get he hok.1 (.inl hs.1.1)) _ (by simp))⟩) hs.2
  | borrowShr p body k ihb ihk =>
    exact fun env w he hs => ihk hok.2.2 _ _
      (Env.wf_cons _ _ |>.2 ⟨ihb hok.2.1 _ w (Env.wf_cons _ _ |>.2 ⟨p.wf_get he hok.1 (.inl hs.1), he⟩) hs.2.1,
        he⟩) hs.2.2
  | borrowMut p body k ihb ihk =>
    intro env w he hs
    have hb := (Data.wf_pair _ _).1 (ihb hok.2.1 _ w (Env.wf_cons _ _ |>.2 ⟨p.wf_get he hok.1 (.inl hs.1), he⟩) hs.2.1)
    exact ihk hok.2.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, p.wf_set hok.1 (.inl hs.1) he hb.2⟩) hs.2.2
  | borrowMut2 p body k ihb ihk =>
    intro env w he hs
    have hp := (Data.wf_pair (p.get env).1 (p.get env).2).1 (p.wf_get he hok.1 (.inl hs.1))
    have hb := (Data.wf_pair _ _).1 (ihb hok.2.1 _ w
      (Env.wf_cons _ _ |>.2 ⟨hp.2, Env.wf_cons _ _ |>.2 ⟨hp.1, he⟩⟩) hs.2.1)
    exact ihk hok.2.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, p.wf_set hok.1 (.inl hs.1) he hb.2⟩) hs.2.2
  | callRefB _ _ body args k ihb ihk =>
    intro env w he hs
    have hb := (Data.wf_pair _ _).1
      (ihb hok.2.2.1 _ w (args.wf_denote he hok.2.1 hs.1) (hs.2.2.1 _ _ hs.2.1))
    exact ihk hok.2.2.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, args.wf_writeBack hok.2.1 he hb.2⟩) hs.2.2.2
  | callRef m args k ihk =>
    intro env w he hs
    have hb := (Data.wf_pair _ _).1 (hS.get m _ w (args.wf_denote he hok.1 hs.1) hs.2.1)
    exact ihk hok.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, args.wf_writeBack hok.1 he hb.2⟩) hs.2.2
  | guard g => intro env w _ _; simp only [Exp.denote]; split <;> simp
  | loop n cs init c body k ihc ihb ihk =>
    intro env w he hs
    obtain ⟨hn, hi, _, hbo, hko⟩ := hok
    have hl := loopDenote_keeps (fun st => Data.wf st) n _ _ _ _
      (fun i acc w' hin ha _ hbs =>
        ihb hbo _ _ (Env.wf_cons _ _ |>.2 ⟨Data.wf_counter (by omega),
          Env.wf_cons _ _ |>.2 ⟨((Data.wf_pair _ _).1 ha).1,
            cs.wf_set he ((Data.wf_pair _ _).1 ha).2⟩⟩) hbs)
      n 0 (init.denote env, cs.get env) w (by omega)
      ((Data.wf_pair _ _).2 ⟨init.wf_denote he hi, cs.wf_get he⟩) hs.1
    exact ihk hko _ _ (Env.wf_cons _ _ |>.2
      ⟨((Data.wf_pair _ _).1 hl).1, cs.wf_set he ((Data.wf_pair _ _).1 hl).2⟩) hs.2

/-! ## Obligations under well-formed arguments -/

/-- The obligations of `e` when every callee may assume that its arguments are well formed.
They are those of `Exp.safe`, except that a call's `requires` and a callee body carried by `callB`
are needed only for well-formed arguments. The obligations of `f.exp` are stated with them, so a
caller does not prove that its size arguments are at most `Word.max`. -/
def Exp.safeWf (oracle : Oracle) (calleeSems : FEnv fnSigs) : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Env varTypes → World → Prop
  | _, _, .atom _, _, _ => True
  | _, _, .let_ e₁ e₂, env, w =>
    e₁.safeWf oracle calleeSems env w ∧ e₂.safeWf oracle calleeSems (.cons (e₁.denote oracle calleeSems env w).1 env) (e₁.denote oracle calleeSems env w).2
  | _, _, .ite c e₁ e₂, env, w =>
    ((c.denote env : Bool) = true → e₁.safeWf oracle calleeSems env w) ∧
    ((c.denote env : Bool) = false → e₂.safeWf oracle calleeSems env w)
  | _, _, .prim p args, env, _ => p.ok (args.denote env)
  | _, _, .callB _ body args, env, w => (args.denote env).wf → body.safeWf oracle calleeSems (args.denote env) w
  | _, _, .ok _, _, _ => True
  | _, _, .err _, _, _ => True
  | _, _, @Exp.match_ _ _ ε α _ s eE eO, env, w =>
    (∀ e, (s.denote env : Except ε.carrier α.carrier) = .error e → eE.safeWf oracle calleeSems (.cons e env) w) ∧
    (∀ a, (s.denote env : Except ε.carrier α.carrier) = .ok a → eO.safeWf oracle calleeSems (.cons a env) w)
  | _, _, .ext _ args, env, _ => args.ok env
  | _, _, .extMut sig args k, env, w =>
    args.ok env ∧
      k.safeWf oracle calleeSems (.cons (w.ask oracle (sig.call args env) sig.noreturn).1.result
        (args.fill env env (fitOut (sig.call args env).outCaps
          (w.ask oracle (sig.call args env) sig.noreturn).1.bytesOut)
          (w.ask oracle (sig.call args env) sig.noreturn).1.result2))
        (w.ask oracle (sig.call args env) sig.noreturn).2
  | _, _, .mk _ _, _, _ => True
  | _, _, .read p, env, _ => p.ok env
  | _, _, .assign p a k, env, w => p.ok env ∧ k.safeWf oracle calleeSems (p.set env (a.denote env)) w
  | _, _, .case s sp eP eQ, env, w =>
    (∀ x, sp.split (s.denote env) = .inl x → eP.safeWf oracle calleeSems (.cons x env) w) ∧
    (∀ y, sp.split (s.denote env) = .inr y → eQ.safeWf oracle calleeSems (.cons y env) w)
  | _, _, .put p i a k, env, w =>
    (p.ok env ∧ (p.get env : Slots _ _).isVacant (i.denote env).toNat = true) ∧
      k.safeWf oracle calleeSems (p.set env (Slots.setCell (p.get env) (i.denote env).toNat (some (a.denote env)))) w
  | _, _, .take (dflt := _) p i k, env, w =>
    (p.ok env ∧ (p.get env : Slots _ _).isFull (i.denote env).toNat = true) ∧
      k.safeWf oracle calleeSems (.cons (((p.get env : Slots _ _).cell (i.denote env).toNat).getD default)
        (p.set env (Slots.setCell (p.get env) (i.denote env).toNat none))) w
  | _, _, .borrowShr p body k, env, w =>
    p.ok env ∧ body.safeWf oracle calleeSems (.cons (p.get env) env) w ∧
      k.safeWf oracle calleeSems (.cons (body.denote oracle calleeSems (.cons (p.get env) env) w).1 env)
        (body.denote oracle calleeSems (.cons (p.get env) env) w).2
  | _, _, .borrowMut p body k, env, w =>
    p.ok env ∧ body.safeWf oracle calleeSems (.cons (p.get env) env) w ∧
      k.safeWf oracle calleeSems (.cons (body.denote oracle calleeSems (.cons (p.get env) env) w).1.1
          (p.set env (body.denote oracle calleeSems (.cons (p.get env) env) w).1.2))
        (body.denote oracle calleeSems (.cons (p.get env) env) w).2
  | _, _, .borrowMut2 p body k, env, w =>
    p.ok env ∧ body.safeWf oracle calleeSems (.cons (p.get env).2 (.cons (p.get env).1 env)) w ∧
      k.safeWf oracle calleeSems (.cons (body.denote oracle calleeSems (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.1
          (p.set env (body.denote oracle calleeSems (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.2))
        (body.denote oracle calleeSems (.cons (p.get env).2 (.cons (p.get env).1 env)) w).2
  | _, _, .callRefB _ req body args k, env, w =>
    args.ok env ∧ ((args.denote env).wf → req (args.denote env)) ∧
      (∀ env' w', req env' → body.safeWf oracle calleeSems env' w') ∧
      k.safeWf oracle calleeSems (.cons (body.denote oracle calleeSems (args.denote env) w).1.1
          (args.writeBack env (body.denote oracle calleeSems (args.denote env) w).1.2))
        (body.denote oracle calleeSems (args.denote env) w).2
  | _, _, .call (req := req) _ args, env, _ => (args.denote env).wf → req (args.denote env)
  | _, _, .callRef (req := req) m args k, env, w =>
    args.ok env ∧ ((args.denote env).wf → req (args.denote env)) ∧
      k.safeWf oracle calleeSems (.cons (calleeSems.get m (args.denote env) w).1.1
          (args.writeBack env (calleeSems.get m (args.denote env) w).1.2))
        (calleeSems.get m (args.denote env) w).2
  | _, _, .guard _, _, _ => True
  | _, _, .loop n cs init c body k, env, w =>
    loopSafe (fun i st w => c.safeWf oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.safeWf oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w) n 0
      (init.denote env, cs.get env) w ∧
    k.safeWf oracle calleeSems (.cons (loopDenote (fun i st w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
          (fun i st w => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w) n 0
          (init.denote env, cs.get env) w).1.1
        (cs.set env (loopDenote (fun i st w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
          (fun i st w => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w) n 0
          (init.denote env, cs.get env) w).1.2))
      (loopDenote (fun i st w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
          (fun i st w => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w) n 0
          (init.denote env, cs.get env) w).2

/-- Each obligation of `Exp.safe` implies the corresponding one of `Exp.safeWf`. -/
theorem Exp.safeWf_of_safe (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → e.safeWf oracle calleeSems env w := by
  induction e with
  | loop n cs init c body k ihc ihb ihk =>
    exact fun env w hs => ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ => ihc _ _)
      (fun _ _ _ => ihb _ _) _ _ _ _ hs.1, ihk _ _ hs.2⟩
  | _ => intro env w hs; simp only [Exp.safe, Exp.safeWf] at hs ⊢ <;> grind

/-- `e` calls no function. -/
def Exp.noCalls : {varTypes : List Ty} → {t : Ty} → Exp fnSigs varTypes t → Bool
  | _, _, .let_ e₁ e₂ => e₁.noCalls && e₂.noCalls
  | _, _, .ite _ e₁ e₂ => e₁.noCalls && e₂.noCalls
  | _, _, .callB _ _ _ => false
  | _, _, .call _ _ => false
  | _, _, .match_ _ eE eO => eE.noCalls && eO.noCalls
  | _, _, .extMut _ _ k => k.noCalls
  | _, _, .assign _ _ k => k.noCalls
  | _, _, .case _ _ eP eQ => eP.noCalls && eQ.noCalls
  | _, _, .put _ _ _ k => k.noCalls
  | _, _, .take (dflt := _) _ _ k => k.noCalls
  | _, _, .borrowShr _ body k => body.noCalls && k.noCalls
  | _, _, .borrowMut _ body k => body.noCalls && k.noCalls
  | _, _, .borrowMut2 _ body k => body.noCalls && k.noCalls
  | _, _, .callRefB _ _ _ _ _ => false
  | _, _, .callRef _ _ _ => false
  | _, _, .loop _ _ _ c body k => c.noCalls && body.noCalls && k.noCalls
  | _, _, _ => true

/-- The obligations of `Exp.safeWf` are those of `Exp.safe` for a term that calls no function. -/
theorem Exp.safe_of_safeWf_noCalls (oracle : Oracle) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hn : e.noCalls = true) : ∀ (env : Env varTypes) (w : World), e.safeWf oracle calleeSems env w → e.safe oracle calleeSems env w := by
  induction e with
  | loop n cs init c body k ihc ihb ihk =>
    simp only [Exp.noCalls, Bool.and_eq_true] at hn
    exact fun env w hs => ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ => ihc hn.1.1 _ _)
      (fun _ _ _ => ihb hn.1.2 _ _) _ _ _ _ hs.1, ihk hn.2 _ _ hs.2⟩
  | _ => intro env w hs; simp_all [Exp.noCalls, Exp.safe, Exp.safeWf] <;> grind

/-- An invariant `P` of the accumulator that the body keeps turns the obligations of one form into
those of another, when they agree on states that satisfy `P` within the first `N` iterations. -/
theorem loopSafe_of_inv {σ : Type} (P : σ → Prop) (N : Nat)
    (cS bS cS' bS' : UInt64 → σ → World → Prop)
    (cond : UInt64 → σ → World → Bool × World) (body : UInt64 → σ → World → σ × World)
    (hc : ∀ i acc w, i < N → P acc → cS' (UInt64.ofNat i) acc w → cS (UInt64.ofNat i) acc w)
    (hb : ∀ i acc w, i < N → P acc → (cond (UInt64.ofNat i) acc w).1 = true →
      bS' (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).2 →
      bS (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).2 ∧
      P (body (UInt64.ofNat i) acc (cond (UInt64.ofNat i) acc w).2).1) :
    ∀ n i acc w, i + n ≤ N → P acc → loopSafe cS' bS' cond body n i acc w →
      loopSafe cS bS cond body n i acc w := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _; trivial
  | succ n ih =>
    intro i acc w hn ha hs
    refine ⟨hc i acc w (by omega) ha hs.1, fun hcd => ?_⟩
    have h := hb i acc w (by omega) ha hcd (hs.2 hcd).1
    exact ⟨h.1, ih _ _ _ (by omega) h.2 (hs.2 hcd).2⟩

/-- The obligations of `Exp.safe` of `e` in `env` from world `w`, and at each call by signature
that its arguments are well formed. -/
abbrev Exp.safeArgs (oracle : Oracle) (calleeSems : FEnv fnSigs) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (env : Env varTypes) (w : World) : Prop :=
  e.safe oracle calleeSems env w true

/-- The obligations of `Exp.safeArgs` include those of `Exp.safe`. -/
theorem Exp.safe_of_safeArgs (oracle : Oracle) {calleeSems : FEnv fnSigs} {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safeArgs oracle calleeSems env w → e.safe oracle calleeSems env w := by
  induction e with
  | call m args => exact fun _ _ hs => hs.2
  | callRef m args k ihk => exact fun _ _ hs => ⟨hs.1, hs.2.1.2, ihk _ _ hs.2.2⟩
  | loop n cs init c body k ihc ihb ihk =>
    exact fun env w hs => ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ => ihc _ _)
      (fun _ _ _ => ihb _ _) _ _ _ _ hs.1, ihk _ _ hs.2⟩
  | _ => intro env w hs; simp_all [Exp.safe, Exp.safeArgs] <;> grind

/-- Under a well-formed environment, the obligations of `Exp.safeWf` imply those of `Exp.safeArgs`
for a term that satisfies `Exp.WfOk`, because every argument it passes is well formed by
`Exp.denote_wf`. -/
theorem Exp.safeArgs_of_safeWf (oracle : Oracle) (hS : calleeSems.WfOut) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hok : e.WfOk) : ∀ (env : Env varTypes) (w : World), env.wf → e.safeWf oracle calleeSems env w →
      e.safeArgs oracle calleeSems env w := by
  -- each obligation carries over, and each value a binder receives is well formed by
  -- `Exp.denote_wf`, which reads the obligations of `Exp.safe` that `Exp.safe_of_safeArgs` recovers
  induction e with
  | atom | prim | ok | err | ext | mk | read | guard => exact fun _ _ _ hs => hs
  | let_ e₁ e₂ ih₁ ih₂ =>
    intro env w he hs
    have h₁ := ih₁ hok.1 env w he hs.1
    exact ⟨h₁, ih₂ hok.2 _ _
      ⟨Exp.denote_wf oracle hS e₁ hok.1 env w he (e₁.safe_of_safeArgs oracle _ _ h₁), he⟩ hs.2⟩
  | ite c e₁ e₂ ih₁ ih₂ =>
    exact fun env w he hs =>
      ⟨fun h => ih₁ hok.1 env w he (hs.1 h), fun h => ih₂ hok.2 env w he (hs.2 h)⟩
  | callB _ body args ih =>
    exact fun env w he hs => ih hok.1 _ w (args.wf_denote he hok.2) (hs (args.wf_denote he hok.2))
  | call m args => exact fun env w he hs => ⟨args.wf_denote he hok, hs (args.wf_denote he hok)⟩
  | match_ s eE eO ihE ihO =>
    intro env w he hs
    have hsw := s.wf_denote he hok.1
    refine ⟨fun x h => ihE hok.2.1 _ w ⟨?_, he⟩ (hs.1 x h),
      fun x h => ihO hok.2.2 _ w ⟨?_, he⟩ (hs.2 x h)⟩
    · rw [h] at hsw; exact (Data.wf_error _).1 hsw
    · rw [h] at hsw; exact (Data.wf_ok _).1 hsw
  | extMut sig args k ih =>
    exact fun env w he hs =>
      ⟨hs.1, ih hok.2 _ _ ⟨Data.wf_u64 _, EArgs.wf_fill args hok.1 env he _ _⟩ hs.2⟩
  | assign p a k ih =>
    exact fun env w he hs =>
      ⟨hs.1, ih hok.2.2 _ w (p.wf_set hok.1 (.inl hs.1) he (a.wf_denote he hok.2.1)) hs.2⟩
  | case s sp eP eQ ihP ihQ =>
    intro env w he hs
    have hsw := hok.2.1 _ (s.wf_denote he hok.1)
    exact ⟨fun x h => ihP hok.2.2.1 _ w ⟨hsw.1 x h, he⟩ (hs.1 x h),
      fun y h => ihQ hok.2.2.2 _ w ⟨hsw.2 y h, he⟩ (hs.2 y h)⟩
  | put p i a k ih =>
    exact fun env w he hs => ⟨hs.1, ih hok.2.2 _ w (p.wf_set hok.1 (.inl hs.1.1) he
      (Data.wf_setCell (p.wf_get he hok.1 (.inl hs.1.1)) _ (by simpa using a.wf_denote he hok.2.1))) hs.2⟩
  | take p i k ih =>
    exact fun env w he hs => ⟨hs.1, ih hok.2 _ w (Env.wf_cons _ _ |>.2
      ⟨Data.wf_cell_getD (p.wf_get he hok.1 (.inl hs.1.1)) _
          fun hc => absurd hs.1.2 (by simp [Slots.isFull, hc]),
        p.wf_set hok.1 (.inl hs.1.1) he
          (Data.wf_setCell (p.wf_get he hok.1 (.inl hs.1.1)) _ (by simp))⟩) hs.2⟩
  | borrowShr p body k ihb ihk =>
    intro env w he hs
    have hbe := Env.wf_cons _ _ |>.2 ⟨p.wf_get he hok.1 (.inl hs.1), he⟩
    have hb := ihb hok.2.1 _ w hbe hs.2.1
    exact ⟨hs.1, hb, ihk hok.2.2 _ _ (Env.wf_cons _ _ |>.2
      ⟨Exp.denote_wf oracle hS body hok.2.1 _ w hbe (body.safe_of_safeArgs oracle _ _ hb), he⟩) hs.2.2⟩
  | borrowMut p body k ihb ihk =>
    intro env w he hs
    have hbe := Env.wf_cons _ _ |>.2 ⟨p.wf_get he hok.1 (.inl hs.1), he⟩
    have hb := ihb hok.2.1 _ w hbe hs.2.1
    have hv := (Data.wf_pair _ _).1
      (Exp.denote_wf oracle hS body hok.2.1 _ w hbe (body.safe_of_safeArgs oracle _ _ hb))
    exact ⟨hs.1, hb, ihk hok.2.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hv.1, p.wf_set hok.1 (.inl hs.1) he hv.2⟩) hs.2.2⟩
  | borrowMut2 p body k ihb ihk =>
    intro env w he hs
    have hp := (Data.wf_pair (p.get env).1 (p.get env).2).1 (p.wf_get he hok.1 (.inl hs.1))
    have hbe := Env.wf_cons _ _ |>.2 ⟨hp.2, Env.wf_cons _ _ |>.2 ⟨hp.1, he⟩⟩
    have hb := ihb hok.2.1 _ w hbe hs.2.1
    have hv := (Data.wf_pair _ _).1
      (Exp.denote_wf oracle hS body hok.2.1 _ w hbe (body.safe_of_safeArgs oracle _ _ hb))
    exact ⟨hs.1, hb, ihk hok.2.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hv.1, p.wf_set hok.1 (.inl hs.1) he hv.2⟩) hs.2.2⟩
  | callRefB _ req body args k ihb ihk =>
    intro env w he hs
    obtain ⟨hreq, ha, hbo, hko⟩ := hok
    have hw := args.wf_denote he ha hs.1
    have hbody : ∀ env' w', req env' → body.safeArgs oracle calleeSems env' w' :=
      fun env' w' h => ihb hbo _ _ (hreq _ h) (hs.2.2.1 _ _ h)
    have hr := hs.2.1 hw
    have hb := (Data.wf_pair _ _).1
      (Exp.denote_wf oracle hS body hbo _ w hw (body.safe_of_safeArgs oracle _ _ (hbody _ _ hr)))
    exact ⟨hs.1, hr, hbody,
      ihk hko _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, args.wf_writeBack ha he hb.2⟩) hs.2.2.2⟩
  | callRef m args k ihk =>
    intro env w he hs
    have hw := args.wf_denote he hok.1 hs.1
    have hr := hs.2.1 hw
    have hb := (Data.wf_pair _ _).1 (hS.get m _ w hw hr)
    exact ⟨hs.1, ⟨hw, hr⟩,
      ihk hok.2 _ _ (Env.wf_cons _ _ |>.2 ⟨hb.1, args.wf_writeBack hok.1 he hb.2⟩) hs.2.2⟩
  | loop n cs init c body k ihc ihb ihk =>
    intro env w he hs
    obtain ⟨hn, hi, hco, hbo, hko⟩ := hok
    have henv : ∀ (i : Nat) (st : type_of% (init.denote env, cs.get env)), i < n → Data.wf st →
        (Env.cons (t := .usize) (UInt64.ofNat i) (.cons st.1 (cs.set env st.2))).wf :=
      fun i st hin hst => Env.wf_cons _ _ |>.2 ⟨Data.wf_counter (i := i) (by omega),
        Env.wf_cons _ _ |>.2 ⟨((Data.wf_pair _ _).1 hst).1,
          cs.wf_set he ((Data.wf_pair _ _).1 hst).2⟩⟩
    have h0 : Data.wf (init.denote env, cs.get env) :=
      (Data.wf_pair _ _).2 ⟨init.wf_denote he hi, cs.wf_get he⟩
    have hl := loopSafe_of_inv (fun st => Data.wf st) n
      (fun i st w => c.safeArgs oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.safeArgs oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w) _ _
      (fun i st w => c.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i st w => body.denote oracle calleeSems (.cons i (.cons st.1 (cs.set env st.2))) w)
      (fun i acc _ hin ha h => ihc hco _ _ (henv i acc hin ha) h)
      (fun i acc _ hin ha _ h => have hb := ihb hbo _ _ (henv i acc hin ha) h
        ⟨hb, Exp.denote_wf oracle hS body hbo _ _ (henv i acc hin ha) (body.safe_of_safeArgs oracle _ _ hb)⟩)
      n 0 _ w (by omega) h0 hs.1
    have hw := loopDenote_keeps (fun st => Data.wf st) n _ _ _ _
      (fun i acc _ hin ha _ hbs => Exp.denote_wf oracle hS body hbo _ _ (henv i acc hin ha)
        (body.safe_of_safeArgs oracle _ _ hbs))
      n 0 _ w (by omega) h0 hl
    exact ⟨hl, ihk hko _ _ (Env.wf_cons _ _ |>.2
      ⟨((Data.wf_pair _ _).1 hw).1, cs.wf_set he ((Data.wf_pair _ _).1 hw).2⟩) hs.2⟩

/-- Under a well-formed environment, the obligations of `Exp.safeWf` imply those of `Exp.safe`
for a term that satisfies `Exp.WfOk`. -/
theorem Exp.safe_of_safeWf (oracle : Oracle) (hS : calleeSems.WfOut) {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t)
    (hok : e.WfOk) (env : Env varTypes) (w : World) (he : env.wf) (hs : e.safeWf oracle calleeSems env w) :
    e.safe oracle calleeSems env w :=
  e.safe_of_safeArgs oracle env w (e.safeArgs_of_safeWf oracle hS hok env w he hs)

/-- In a well-formed environment, the obligations of `Exp.safe` of a term that satisfies
`Exp.WfOk` give those of `Exp.safeArgs`, under callee meanings that return well-formed values. -/
theorem Exp.safeArgs_of_safe (oracle : Oracle) (hS : calleeSems.WfOut) {varTypes : List Ty} {t : Ty}
    (e : Exp fnSigs varTypes t) (hok : e.WfOk) (env : Env varTypes) (w : World) (he : env.wf)
    (hs : e.safe oracle calleeSems env w) : e.safeArgs oracle calleeSems env w :=
  e.safeArgs_of_safeWf oracle hS hok env w he (e.safeWf_of_safe oracle env w hs)

/-- The obligations of `Exp.safe` of a term over no callee signatures are those of
`Exp.safeArgs`, since such a term makes no call by signature. -/
theorem Exp.safeArgs_of_safe_nil (oracle : Oracle) {calleeSems : FEnv []} {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) :
    ∀ (env : Env varTypes) (w : World), e.safe oracle calleeSems env w → e.safeArgs oracle calleeSems env w := by
  induction e with
  | call m => exact nomatch m
  | callRef m => exact nomatch m
  | loop n cs init c body k ihc ihb ihk =>
    exact fun env w hs => ⟨loopSafe_imp _ _ _ _ _ _ (fun _ _ _ => ihc _ _)
      (fun _ _ _ => ihb _ _) _ _ _ _ hs.1, ihk _ _ hs.2⟩
  | _ => intro env w hs; simp_all [Exp.safe, Exp.safeArgs] <;> grind

/-! ## Functions -/

/-- The precondition `env.wf ∧ req env` of a call, at well-formed arguments, is `req`. -/
theorem imp_self_and {p q : Prop} : (p → p ∧ q) ↔ (p → q) :=
  ⟨fun h hp => (h hp).2, fun h hp => ⟨hp, h hp⟩⟩

/-- `let x := f(args); k`. The callee's body may assume well-formed arguments, so the precondition
that the call carries is `f.requires` together with `Env.wf`. -/
abbrev FnRef.call {varTypes ps os : List Ty} {r u : Ty} (f : FnRef fnSigs ps os r) (args : RArgs varTypes ps os)
    (k : Exp fnSigs (r :: varTypes) u) : Exp fnSigs varTypes u :=
  .callRefB f.name (fun env => env.wf ∧ f.requires env) f.body args k

/-- A function's obligations hold at well-formed arguments that satisfy its `requires`. This is
the goal `f.Safe` of `mp def`. -/
def Fn.Safe {ps : List Ty} {r : Ty} (f : Fn fnSigs ps r) (S : Oracle → FEnv fnSigs) : Prop :=
  ∀ oracle env w, env.wf → f.requires env → f.body.safeWf oracle (S oracle) env w

/-- A function with reference parameters satisfies its obligations at well-formed arguments that
satisfy its `requires`. -/
def FnRef.Safe {ps os : List Ty} {r : Ty} (f : FnRef fnSigs ps os r) (S : Oracle → FEnv fnSigs) :
    Prop :=
  ∀ oracle env w, env.wf → f.requires env → f.body.safeWf oracle (S oracle) env w

/-- Given `f.Safe`, the obligations of `f.call args k` are those of the argument places,
`f.requires` of well-formed arguments, and those of `k`. -/
theorem FnRef.safe_call {varTypes ps os : List Ty} {r u : Ty} (f : FnRef fnSigs ps os r)
    {Sf : Oracle → FEnv fnSigs} (hf : f.Safe Sf) (args : RArgs varTypes ps os) (k : Exp fnSigs (r :: varTypes) u)
    (oracle : Oracle) (env : Env varTypes) (w : World) (ha : args.ok env)
    (hr : (args.denote env).wf → f.requires (args.denote env))
    (hk : k.safeWf oracle (Sf oracle) (.cons (f.body.denote oracle (Sf oracle) (args.denote env) w).1.1
          (args.writeBack env (f.body.denote oracle (Sf oracle) (args.denote env) w).1.2))
        (f.body.denote oracle (Sf oracle) (args.denote env) w).2) :
    (f.call args k).safeWf oracle (Sf oracle) env w :=
  ⟨ha, fun h => ⟨h, hr h⟩, fun env' w' h => hf oracle env' w' h.1 h.2, hk⟩

/-! ## Programs -/

namespace Program

/-- The root after `init` and every step is well formed when the program's obligations hold up
to that step. -/
theorem wf_run (p : Program) (hi : p.init.WfOk) (hs : p.step.WfOk) (oracle : Oracle)
    (h0 : p.init.safe oracle .nil .nil World.init)
    (hstep : ∀ s w, Data.wf s → p.step.safe oracle .nil (.cons s .nil) w) :
    ∀ n, Data.wf (p.run oracle n).root
  | 0 => Exp.denote_wf oracle FEnv.wfOut_nil _ hi _ _ trivial h0
  | n + 1 =>
    Exp.denote_wf oracle FEnv.wfOut_nil _ hs _ _ ⟨wf_run p hi hs oracle h0 hstep n, trivial⟩
      (hstep _ _ (wf_run p hi hs oracle h0 hstep n))

/-- A program is `Safe` when `init` is safe and `step` is safe on every well-formed root, since
every root it runs on is well formed by `wf_run`. -/
theorem safe_of_wf (p : Program) (hi : p.init.WfOk) (hs : p.step.WfOk)
    (h0 : ∀ oracle, p.init.safe oracle .nil .nil World.init)
    (hstep : ∀ oracle s w, Data.wf s → p.step.safe oracle .nil (.cons s .nil) w) : p.Safe :=
  fun oracle => ⟨h0 oracle, fun n => hstep oracle _ _ (wf_run p hi hs oracle (h0 oracle) (hstep oracle) n)⟩

/-- A program is `Safe` when `init` and `step` satisfy the obligations of `Exp.safeWf`, `step` on
every well-formed root. -/
theorem safe_of_safeWf (p : Program) (hi : p.init.WfOk) (hs : p.step.WfOk)
    (h0 : ∀ oracle, p.init.safeWf oracle .nil .nil World.init)
    (hstep : ∀ oracle s w, Data.wf s → p.step.safeWf oracle .nil (.cons s .nil) w) : p.Safe :=
  safe_of_wf p hi hs (fun oracle => Exp.safe_of_safeWf oracle FEnv.wfOut_nil _ hi _ _ trivial (h0 oracle))
    fun oracle s w h => Exp.safe_of_safeWf oracle FEnv.wfOut_nil _ hs _ _ ⟨h, trivial⟩ (hstep oracle s w h)

end Program

end Millipede
