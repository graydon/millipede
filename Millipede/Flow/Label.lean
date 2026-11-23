import Millipede.Meta.Sem

/-!
# Information-flow labels on Core terms

A label says how secret or how untrusted a value is. Labels form a join semilattice `Lat` with a
least element, which the user chooses. `Integ` is the instance with the two labels `trusted` below
`untrusted`, and `Conf` the one with `pub` below `secret`. An observer at label `o` sees every value
whose label is at most `o`.

`Flows pol cap D pc Λ e r` is the flow judgment. It says that the Core term `e`, run with labels `Λ` on
its variables under the context label `pc`, produces a value with label `r`. The policy `pol`
gives the labels of the extern calls and lists the endorsements. An endorsement names a function,
the endorser, and two labels: a call whose arguments are at most the first returns results with the
second, whatever the arguments' own labels were. The judgment's rules join the labels of the
operands of an operation, raise the context label in the branches of a test and in a loop, and
allow an extern call only when its arguments and the context label are at most the label of its
sink. A call of an endorser is allowed only in the least context.
With the ceiling `cap = some b`, every test and loop condition must also have a label at most `b`,
which is the constant-time mode of Millipede/Flow/CT.lean.

A label `RL` follows the shape of a value. A pair has a label for each component, so the values
that a function with `&mut` parameters hands back keep their labels apart. One type `T`, the root
of a program, may be labelled field by field through its decomposition `D`, a list of lenses whose
updates do not disturb each other (`Lawful`). Every other value has one label for the whole of it.

Millipede/Flow/Sound.lean proves the judgment sound: two runs whose inputs and oracles agree on
what an observer sees produce results and events that agree on what the observer sees, unless the
endorsers returned different values to the two runs. The endorse log `Exp.elog` records the value
each endorser call returns, in the order of the calls. The theorem does not need the bound on an
endorser's arguments, which keeps an endorsement from lowering labels it does not name, such as
the confidentiality of a secret given to an endorser for integrity. The checker that builds derivations of the
judgment is Millipede/Meta/Label.lean.
-/

namespace Millipede.Flow

/-- A join semilattice with a least element, decided by a Boolean order. -/
class Lat (L : Type) where
  le : L → L → Bool
  join : L → L → L
  bot : L
  le_refl : ∀ a, le a a = true
  le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  le_join_l : ∀ a b, le a (join a b) = true
  le_join_r : ∀ a b, le b (join a b) = true
  join_le : ∀ a b c, le a c = true → le b c = true → le (join a b) c = true
  bot_le : ∀ a, le bot a = true

/-- The integrity labels: data from a trusted source, and data that an adversary may choose. -/
inductive Integ where
  | trusted
  | untrusted
deriving DecidableEq, Repr

instance : Lat Integ where
  le a b := match a, b with
    | .trusted, _ => true
    | .untrusted, .untrusted => true
    | .untrusted, .trusted => false
  join a b := match a with
    | .trusted => b
    | .untrusted => .untrusted
  bot := .trusted
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_join_l a b := by cases a <;> cases b <;> rfl
  le_join_r a b := by cases a <;> cases b <;> rfl
  join_le a b c := by cases a <;> cases b <;> cases c <;> simp
  bot_le a := by cases a <;> rfl

/-- The confidentiality labels: data that anyone may see, and data that must not leak. -/
inductive Conf where
  | pub
  | secret
deriving DecidableEq, Repr

instance : Lat Conf where
  le a b := match a, b with
    | .pub, _ => true
    | .secret, .secret => true
    | .secret, .pub => false
  join a b := match a with
    | .pub => b
    | .secret => .secret
  bot := .pub
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_join_l a b := by cases a <;> cases b <;> rfl
  le_join_r a b := by cases a <;> cases b <;> rfl
  join_le a b c := by cases a <;> cases b <;> cases c <;> simp
  bot_le a := by cases a <;> rfl

variable {L : Type} [Lat L]

/-- The observer at `o` sees values labelled `ℓ`. -/
def lo (o ℓ : L) : Prop := Lat.le ℓ o = true

instance (o ℓ : L) : Decidable (lo o ℓ) := inferInstanceAs (Decidable (_ = true))

theorem lo_of_le {o a b : L} (h : Lat.le a b = true) (hb : lo o b) : lo o a := Lat.le_trans _ _ _ h hb

theorem lo_join {o a b : L} : lo o (Lat.join a b) ↔ lo o a ∧ lo o b :=
  ⟨fun h => ⟨lo_of_le (Lat.le_join_l a b) h, lo_of_le (Lat.le_join_r a b) h⟩,
   fun ⟨ha, hb⟩ => Lat.join_le _ _ _ ha hb⟩

theorem lo_bot (o : L) : lo o (Lat.bot : L) := Lat.bot_le o

/-! ## Labels of values and policies -/

/-- The label of a value of type `t`: one label for the whole value, a label for each field of the
root type `T`, or a label for each component of a pair. -/
inductive RL (L : Type) (T : Ty) : Ty → Type 1 where
  | whole {t : Ty} (ℓ : L) : RL L T t
  | parts (ℓs : List L) : RL L T T
  | pair {a b : Ty} (r₁ : RL L T a) (r₂ : RL L T b) : RL L T (.pair a b)

/-- The labels of the variables of a context. -/
inductive LEnv (L : Type) (T : Ty) : List Ty → Type 1 where
  | nil : LEnv L T []
  | cons {t : Ty} {Γ : List Ty} : RL L T t → LEnv L T Γ → LEnv L T (t :: Γ)

namespace LEnv
variable {T : Ty}

/-- The label of a variable. -/
def get {t : Ty} : {Γ : List Ty} → LEnv L T Γ → Mem t Γ → RL L T t
  | _, .cons r _, .here => r
  | _, .cons _ Λ, .there m => Λ.get m

/-- Replaces the label of a variable. -/
def set {t : Ty} : {Γ : List Ty} → LEnv L T Γ → Mem t Γ → RL L T t → LEnv L T Γ
  | _, .cons _ Λ, .here, r => .cons r Λ
  | _, .cons x Λ, .there m, r => .cons x (Λ.set m r)

/-- The label of the tuple of a context's values, as `Flat.tupBuild` builds it. -/
def toRL : {ps : List Ty} → LEnv L T ps → RL L T (Ty.tup ps)
  | [], .nil => .whole Lat.bot
  | _ :: _, .cons r Λ => .pair r Λ.toRL

end LEnv

/-- The decomposition of the root type `T` into fields, each a lens. -/
abbrev Decomp (T : Ty) := List (Σ u : Ty, Lens T u)

/-- Reading a field after writing it gives the value written. -/
def GetSet {T u : Ty} (l : Lens T u) : Prop := ∀ x v, l.get (l.set x v) = v

/-- Writing the field of `l` leaves the field of `l'` unchanged. -/
def Sep {T u v : Ty} (l : Lens T u) (l' : Lens T v) : Prop := ∀ x a, l'.get (l.set x a) = l'.get x

/-- A decomposition whose lenses each read back what they write and do not disturb each other. -/
def Lawful {T : Ty} (D : Decomp T) : Prop :=
  (∀ e ∈ D, GetSet e.2) ∧ D.Pairwise (fun a b => Sep a.2 b.2 ∧ Sep b.2 a.2)

/-- `Lawful` as nested conjunctions, which a concrete decomposition reduces to. -/
def LawfulL {T : Ty} : Decomp T → Prop
  | [] => True
  | e :: es => GetSet e.2 ∧ (es.foldr (fun b acc => (Sep e.2 b.2 ∧ Sep b.2 e.2) ∧ acc) True) ∧
      LawfulL es

theorem Lawful.ofL {T : Ty} : {D : Decomp T} → LawfulL D → Lawful D
  | [], _ => ⟨by simp, .nil⟩
  | e :: es, ⟨h₁, h₂, h₃⟩ => by
    have ih := Lawful.ofL h₃
    have hs : ∀ b ∈ es, Sep e.2 b.2 ∧ Sep b.2 e.2 := by
      clear ih h₃
      induction es with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.foldr_cons] at h₂
        intro b' hb'
        rcases List.mem_cons.mp hb' with rfl | hb'
        · exact h₂.1
        · exact ihb h₂.2 b' hb'
    refine ⟨fun x hx => ?_, .cons hs ih.2⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h₁
    · exact ih.1 x hx

/-- The premise of the extern rules about `noreturn`, for an extern that returns. -/
theorem nr_of_false {sig : ExtSig} {P : Prop} (h : sig.noreturn = false) :
    sig.noreturn = true → P := fun h' => by simp_all

/-- The premise of the extern rules about `noreturn`, when it holds outright. -/
theorem nr_of {sig : ExtSig} {P : Prop} (h : P) : sig.noreturn = true → P := fun _ => h

/-- The labels of an extern's symbol: its sink, which bounds its arguments and the context of the
call and is the label at which an observer sees the call, its result word and the bytes it writes
into the program's buffers. -/
structure ExtLab (L : Type) where
  sink : L
  result : L
  out : L

/-- An endorsement: a call of the function `fn` whose arguments have labels at most `src` returns
results labelled `dst`, whatever the labels of the arguments were. An endorsement for integrity
lowers `untrusted` to `trusted`, and one for confidentiality, a declassification, lowers `secret` to
`pub`. The function is named by the declaration name of its `mp def`, as Core calls carry it. -/
structure Endorsement (L : Type) where
  fn : String
  src : L
  dst : L

/-- A policy, which labels the externs by symbol and lists the endorsements. -/
structure Policy (L : Type) where
  ext : String → ExtLab L
  endorse : List (Endorsement L) := []

/-- The endorsement of the function named `name`, if the policy has one. -/
def Policy.find (pol : Policy L) (name : String) : Option (Endorsement L) :=
  pol.endorse.find? (·.fn == name)

/-- The names of the endorsers. -/
def Policy.endorsers (pol : Policy L) : List String := pol.endorse.map (·.fn)

/-- The product of two lattices, ordered componentwise, which labels a value for integrity and for
confidentiality at once. -/
instance {A B : Type} [Lat A] [Lat B] : Lat (A × B) where
  le a b := Lat.le a.1 b.1 && Lat.le a.2 b.2
  join a b := (Lat.join a.1 b.1, Lat.join a.2 b.2)
  bot := (Lat.bot, Lat.bot)
  le_refl a := by simp [Lat.le_refl]
  le_trans a b c h₁ h₂ := by
    simp only [Bool.and_eq_true] at *
    exact ⟨Lat.le_trans _ _ _ h₁.1 h₂.1, Lat.le_trans _ _ _ h₁.2 h₂.2⟩
  le_join_l a b := by simp [Lat.le_join_l]
  le_join_r a b := by simp [Lat.le_join_r]
  join_le a b c h₁ h₂ := by
    simp only [Bool.and_eq_true] at *
    exact ⟨Lat.join_le _ _ _ h₁.1 h₂.1, Lat.join_le _ _ _ h₁.2 h₂.2⟩
  bot_le a := by simp [Lat.bot_le]

/-! ## The flow judgment -/

/-- The labels `ℓs` are pointwise at most `ℓs'`, and there are as many. -/
def partsLe : List L → List L → Bool
  | [], [] => true
  | a :: as, b :: bs => Lat.le a b && partsLe as bs
  | _, _ => false

/-- Whether the label `ℓ` is at most the ceiling `cap`, if there is one. -/
def capOk : Option L → L → Bool
  | none, _ => true
  | some b, ℓ => Lat.le ℓ b

section Rules
variable (pol : Policy L) (cap : Option L) {T : Ty} (D : Decomp T)

/-- `r ≤ r'`: a value with label `r` may be used where `r'` is expected, because an observer who
sees a part of it under `r'` also sees that part under `r`. -/
inductive RL.Le : {t : Ty} → RL L T t → RL L T t → Prop
  | whole {t : Ty} {a b : L} : Lat.le a b = true → RL.Le (.whole (t := t) a) (.whole b)
  | parts {ℓs ℓs' : List L} : partsLe ℓs ℓs' = true → RL.Le (.parts ℓs) (.parts ℓs')
  | pair {a b : Ty} {r₁ r₁' : RL L T a} {r₂ r₂' : RL L T b} : RL.Le r₁ r₁' → RL.Le r₂ r₂' →
      RL.Le (.pair r₁ r₂) (.pair r₁' r₂')
  | wholeParts {ℓ : L} {ℓs : List L} : (ℓs.all fun ℓ' => Lat.le ℓ ℓ') = true →
      RL.Le (.whole ℓ) (.parts ℓs)
  | wholePair {a b : Ty} {ℓ : L} {r₁ : RL L T a} {r₂ : RL L T b} : RL.Le (.whole ℓ) r₁ →
      RL.Le (.whole ℓ) r₂ → RL.Le (.whole ℓ) (.pair r₁ r₂)
  | pairWhole {a b : Ty} {ℓ : L} {r₁ : RL L T a} {r₂ : RL L T b} : RL.Le r₁ (.whole ℓ) →
      RL.Le r₂ (.whole ℓ) → RL.Le (.pair r₁ r₂) (.whole ℓ)

/-- `LEnv.AtMost Λ ℓ`: every label of `Λ` is at most `ℓ`. -/
inductive LEnv.AtMost : {ps : List Ty} → LEnv L T ps → L → Prop
  | nil {ℓ : L} : LEnv.AtMost .nil ℓ
  | cons {t : Ty} {ps : List Ty} {r : RL L T t} {Λ : LEnv L T ps} {ℓ : L} :
      RL.Le r (.whole ℓ) → LEnv.AtMost Λ ℓ → LEnv.AtMost (.cons r Λ) ℓ

/-- `ALab Λ a r`: the atom `a` has label `r`. -/
inductive ALab {Γ : List Ty} (Λ : LEnv L T Γ) : {t : Ty} → Atom Γ t → RL L T t → Prop
  | var {t : Ty} (m : Mem t Γ) : ALab Λ (.var m) (Λ.get m)
  | lit {t : Ty} (v : t.carrier) : ALab Λ (.lit v) (.whole Lat.bot)
  | sub {t : Ty} {a : Atom Γ t} {r r' : RL L T t} : ALab Λ a r → RL.Le r r' → ALab Λ a r'

/-- `ArgsEnv Λ args Λ'`: the arguments `args` have the labels `Λ'`, as the callee's context. -/
inductive ArgsEnv {Γ : List Ty} (Λ : LEnv L T Γ) : {ps : List Ty} → Args Γ ps → LEnv L T ps → Prop
  | nil : ArgsEnv Λ .nil .nil
  | cons {t : Ty} {ps : List Ty} {a : Atom Γ t} {as : Args Γ ps} {r : RL L T t}
      {Λ' : LEnv L T ps} : ALab Λ a r → ArgsEnv Λ as Λ' → ArgsEnv Λ (.cons a as) (.cons r Λ')

/-- `ArgsLe Λ args ℓ`: every argument has label at most `ℓ`. -/
inductive ArgsLe {Γ : List Ty} (Λ : LEnv L T Γ) : {ps : List Ty} → Args Γ ps → L → Prop
  | nil {ℓ : L} : ArgsLe Λ .nil ℓ
  | cons {t : Ty} {ps : List Ty} {a : Atom Γ t} {as : Args Γ ps} {ℓ : L} :
      ALab Λ a (.whole ℓ) → ArgsLe Λ as ℓ → ArgsLe Λ (.cons a as) ℓ

/-- `PRead D Λ p r`: the value at the place `p` has label `r`. A field of the root is read with its
own label, and a component of a pair with the component's label. -/
inductive PRead {Γ : List Ty} (Λ : LEnv L T Γ) : {t : Ty} → Place Γ t → RL L T t → Prop
  | var {t : Ty} (m : Mem t Γ) : PRead Λ (.var m) (Λ.get m)
  | part {u : Ty} (m : Mem T Γ) (l : Lens T u) {ℓs : List L} {i : Nat} {ℓ : L} :
      Λ.get m = .parts ℓs → ℓs[i]? = some ℓ → D[i]? = some ⟨u, l⟩ →
      PRead Λ (.field (.var m) l) (.whole ℓ)
  | field {s t : Ty} {p : Place Γ s} (l : Lens s t) {ℓ : L} :
      PRead Λ p (.whole ℓ) → PRead Λ (.field p l) (.whole ℓ)
  | fst {a b : Ty} {p : Place Γ (.pair a b)} {r₁ : RL L T a} {r₂ : RL L T b} :
      PRead Λ p (.pair r₁ r₂) → PRead Λ (.field p (Lens.fst a b)) r₁
  | snd {a b : Ty} {p : Place Γ (.pair a b)} {r₁ : RL L T a} {r₂ : RL L T b} :
      PRead Λ p (.pair r₁ r₂) → PRead Λ (.field p (Lens.snd a b)) r₂
  | index {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.arr t n)}
      {i : Atom Γ .u64} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PRead Λ (@Place.index Γ t n dflt p i) (.whole ℓ)
  | slot {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.slots t n)}
      {i : Atom Γ .u64} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PRead Λ (@Place.slot Γ t n dflt p i) (.whole ℓ)
  | range {t : Ty} {n : Nat} {p : Place Γ (.arr t n)} {lo len : Atom Γ .u64} {ℓ : L} :
      PRead Λ p (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PRead Λ (.range p lo len) (.whole ℓ)
  | pair2 {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.arr t n)}
      {i j : Atom Γ .u64} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PRead Λ (@Place.pair2 Γ t n dflt p i j) (.whole ℓ)
  | rangeS {t : Ty} {n : Nat} {m : Mem (.slots t n) Γ} {lo len : Atom Γ .u64} {ℓ : L} :
      ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PRead Λ (.rangeS m lo len) (.whole ℓ)
  | pair2S {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {m : Mem (.slots t n) Γ}
      {i j : Atom Γ .u64} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PRead Λ (@Place.pair2S Γ t n dflt m i j) (.whole ℓ)
  | sub {t : Ty} {p : Place Γ t} {r r' : RL L T t} : PRead Λ p r → RL.Le r r' → PRead Λ p r'

/-- `PCheck D Λ p ℓ`: whether the obligations of the place `p` hold has label at most `ℓ`. -/
inductive PCheck {Γ : List Ty} (Λ : LEnv L T Γ) : {t : Ty} → Place Γ t → L → Prop
  | var {t : Ty} (m : Mem t Γ) {ℓ : L} : PCheck Λ (.var m) ℓ
  | field {s t : Ty} {p : Place Γ s} (l : Lens s t) {ℓ : L} : PCheck Λ p ℓ → PCheck Λ (.field p l) ℓ
  | index {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.arr t n)}
      {i : Atom Γ .u64} {ℓ : L} : PCheck Λ p ℓ → ALab Λ i (.whole ℓ) →
      PCheck Λ (@Place.index Γ t n dflt p i) ℓ
  | slot {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.slots t n)}
      {i : Atom Γ .u64} {ℓ : L} : PCheck Λ p ℓ → PRead D Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PCheck Λ (@Place.slot Γ t n dflt p i) ℓ
  | range {t : Ty} {n : Nat} {p : Place Γ (.arr t n)} {lo len : Atom Γ .u64} {ℓ : L} :
      PCheck Λ p ℓ → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PCheck Λ (.range p lo len) ℓ
  | pair2 {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place Γ (.arr t n)}
      {i j : Atom Γ .u64} {ℓ : L} : PCheck Λ p ℓ → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PCheck Λ (@Place.pair2 Γ t n dflt p i j) ℓ
  | rangeS {t : Ty} {n : Nat} {m : Mem (.slots t n) Γ} {lo len : Atom Γ .u64} {ℓ : L} :
      ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PCheck Λ (.rangeS m lo len) ℓ
  | pair2S {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {m : Mem (.slots t n) Γ}
      {i j : Atom Γ .u64} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PCheck Λ (@Place.pair2S Γ t n dflt m i j) ℓ

/-- `PWrite D Λ p r Λ'`: writing a value with label `r` at the place `p` leaves the labels `Λ'`. A
variable and a field of the root take the label of the value written. Any other place keeps what
it held where the write does not reach, so its variable takes a label above both. -/
inductive PWrite {Γ : List Ty} : LEnv L T Γ → {t : Ty} → Place Γ t → RL L T t → LEnv L T Γ → Prop
  | var {Λ : LEnv L T Γ} {t : Ty} (m : Mem t Γ) {r : RL L T t} : PWrite Λ (.var m) r (Λ.set m r)
  | part {Λ : LEnv L T Γ} {u : Ty} (m : Mem T Γ) (l : Lens T u) {ℓs : List L} {i : Nat} {ℓ : L} :
      Λ.get m = .parts ℓs → D[i]? = some ⟨u, l⟩ →
      PWrite Λ (.field (.var m) l) (.whole ℓ) (Λ.set m (.parts (ℓs.set i ℓ)))
  | field {Λ Λ' : LEnv L T Γ} {s t : Ty} {p : Place Γ s} (l : Lens s t) {ℓ : L} :
      PRead D Λ p (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' → PWrite Λ (.field p l) (.whole ℓ) Λ'
  | fst {Λ Λ' : LEnv L T Γ} {a b : Ty} {p : Place Γ (.pair a b)} {r₁ r : RL L T a}
      {r₂ : RL L T b} : PRead D Λ p (.pair r₁ r₂) → PWrite Λ p (.pair r r₂) Λ' →
      PWrite Λ (.field p (Lens.fst a b)) r Λ'
  | snd {Λ Λ' : LEnv L T Γ} {a b : Ty} {p : Place Γ (.pair a b)} {r₁ : RL L T a}
      {r₂ r : RL L T b} : PRead D Λ p (.pair r₁ r₂) → PWrite Λ p (.pair r₁ r) Λ' →
      PWrite Λ (.field p (Lens.snd a b)) r Λ'
  | index {Λ Λ' : LEnv L T Γ} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place Γ (.arr t n)} {i : Atom Γ .u64} {ℓ : L} : PRead D Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.index Γ t n dflt p i) (.whole ℓ) Λ'
  | slot {Λ Λ' : LEnv L T Γ} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place Γ (.slots t n)} {i : Atom Γ .u64} {ℓ : L} : PRead D Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.slot Γ t n dflt p i) (.whole ℓ) Λ'
  | range {Λ Λ' : LEnv L T Γ} {t : Ty} {n : Nat} {p : Place Γ (.arr t n)} {lo len : Atom Γ .u64}
      {ℓ : L} : PRead D Λ p (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PWrite Λ p (.whole ℓ) Λ' → PWrite Λ (.range p lo len) (.whole ℓ) Λ'
  | pair2 {Λ Λ' : LEnv L T Γ} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place Γ (.arr t n)} {i j : Atom Γ .u64} {ℓ : L} : PRead D Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → ALab Λ j (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.pair2 Γ t n dflt p i j) (.whole ℓ) Λ'
  | rangeS {Λ : LEnv L T Γ} {t : Ty} {n : Nat} {m : Mem (.slots t n) Γ} {lo len : Atom Γ .u64}
      {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PWrite Λ (.rangeS m lo len) (.whole ℓ) (Λ.set m (.whole ℓ))
  | pair2S {Λ : LEnv L T Γ} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {m : Mem (.slots t n) Γ} {i j : Atom Γ .u64} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) →
      ALab Λ i (.whole ℓ) → ALab Λ j (.whole ℓ) →
      PWrite Λ (@Place.pair2S Γ t n dflt m i j) (.whole ℓ) (Λ.set m (.whole ℓ))
  | sub {Λ Λ' : LEnv L T Γ} {t : Ty} {p : Place Γ t} {r r' : RL L T t} :
      RL.Le r' r → PWrite Λ p r Λ' → PWrite Λ p r' Λ'

/-- `RArgsEnv D Λ args Λ'`: the arguments with modes `args` have the labels `Λ'`. -/
inductive RArgsEnv {Γ : List Ty} (Λ : LEnv L T Γ) :
    {ps os : List Ty} → RArgs Γ ps os → LEnv L T ps → Prop
  | nil : RArgsEnv Λ .nil .nil
  | own {t : Ty} {ps os : List Ty} {a : Atom Γ t} {as : RArgs Γ ps os} {r : RL L T t}
      {Λ' : LEnv L T ps} : ALab Λ a r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.own a as) (.cons r Λ')
  | shr {t : Ty} {ps os : List Ty} {p : Place Γ t} {as : RArgs Γ ps os} {r : RL L T t}
      {Λ' : LEnv L T ps} : PRead D Λ p r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.shr p as) (.cons r Λ')
  | mut {t : Ty} {ps os : List Ty} {p : Place Γ t} {as : RArgs Γ ps os} {r : RL L T t}
      {Λ' : LEnv L T ps} : PRead D Λ p r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.mut p as) (.cons r Λ')

/-- `RArgsWB D Λ args r Λ'`: writing back the handed-back values, with label `r`, to the `&mut`
argument places leaves the labels `Λ'`. -/
inductive RArgsWB {Γ : List Ty} :
    LEnv L T Γ → {ps os : List Ty} → RArgs Γ ps os → RL L T (Ty.tup os) → LEnv L T Γ → Prop
  | nil {Λ : LEnv L T Γ} {r : RL L T (Ty.tup [])} : RArgsWB Λ .nil r Λ
  | own {Λ Λ' : LEnv L T Γ} {t : Ty} {ps os : List Ty} {a : Atom Γ t} {as : RArgs Γ ps os}
      {r : RL L T (Ty.tup os)} : RArgsWB Λ as r Λ' → RArgsWB Λ (.own a as) r Λ'
  | shr {Λ Λ' : LEnv L T Γ} {t : Ty} {ps os : List Ty} {p : Place Γ t} {as : RArgs Γ ps os}
      {r : RL L T (Ty.tup os)} : RArgsWB Λ as r Λ' → RArgsWB Λ (.shr p as) r Λ'
  | mut {Λ Λ₁ Λ' : LEnv L T Γ} {t : Ty} {ps os : List Ty} {p : Place Γ t} {as : RArgs Γ ps os}
      {r₁ : RL L T t} {r₂ : RL L T (Ty.tup os)} : PWrite D Λ p r₁ Λ₁ → RArgsWB Λ₁ as r₂ Λ' →
      RArgsWB Λ (.mut p as) (.pair r₁ r₂) Λ'
  | sub {Λ Λ' : LEnv L T Γ} {ps os : List Ty} {as : RArgs Γ ps os} {r r' : RL L T (Ty.tup os)} :
      RL.Le r' r → RArgsWB Λ as r Λ' → RArgsWB Λ as r' Λ'

/-- `EIn D Λ args ℓ`: everything an extern call reads from its arguments, the words, the bytes of
its input buffers and the capacities of its output buffers, has label at most `ℓ`. -/
inductive EIn {Γ : List Ty} (Λ : LEnv L T Γ) : {ps : List ExtParam} → EArgs Γ ps → L → Prop
  | nil {ℓ : L} : EIn Λ .nil ℓ
  | word {ps : List ExtParam} {a : Atom Γ .u64} {as : EArgs Γ ps} {ℓ : L} :
      ALab Λ a (.whole ℓ) → EIn Λ as ℓ → EIn Λ (.word a as) ℓ
  | bufConst {ps : List ExtParam} {bs : List UInt8} {as : EArgs Γ ps} {ℓ : L} :
      EIn Λ as ℓ → EIn Λ (.bufIn (.const bs) as) ℓ
  | bufSlice {ps : List ExtParam} {n : Nat} {a : Place Γ (.arr .u8 n)} {lo len : Atom Γ .u64}
      {as : EArgs Γ ps} {ℓ : L} : PRead D Λ a (.whole ℓ) → ALab Λ lo (.whole ℓ) →
      ALab Λ len (.whole ℓ) → EIn Λ as ℓ → EIn Λ (.bufIn (.slice a lo len) as) ℓ
  | bufOut {ps : List ExtParam} {cap : Nat} {as : EArgs Γ ps} {ℓ : L} :
      EIn Λ as ℓ → EIn Λ (.bufOut (cap := cap) as) ℓ
  | sliceOut {ps : List ExtParam} {n : Nat} {a : Place Γ (.arr .u8 n)} {lo cap : Atom Γ .u64}
      {as : EArgs Γ ps} {ℓ : L} : ALab Λ cap (.whole ℓ) → EIn Λ as ℓ →
      EIn Λ (.sliceOut a lo cap as) ℓ

/-- `EFill D Λ₀ args ℓ Λ Λ'`: writing bytes with label `ℓ` into the output slices of `args`, whose
start indices are read under the labels `Λ₀`, takes the labels `Λ` to `Λ'`. -/
inductive EFill {Γ : List Ty} (Λ₀ : LEnv L T Γ) :
    {ps : List ExtParam} → EArgs Γ ps → L → LEnv L T Γ → LEnv L T Γ → Prop
  | nil {ℓ : L} {Λ : LEnv L T Γ} : EFill Λ₀ .nil ℓ Λ Λ
  | word {ps : List ExtParam} {a : Atom Γ .u64} {as : EArgs Γ ps} {ℓ : L} {Λ Λ' : LEnv L T Γ} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.word a as) ℓ Λ Λ'
  | bufIn {ps : List ExtParam} {b : Buf Γ} {as : EArgs Γ ps} {ℓ : L} {Λ Λ' : LEnv L T Γ} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.bufIn b as) ℓ Λ Λ'
  | bufOut {ps : List ExtParam} {cap : Nat} {as : EArgs Γ ps} {ℓ : L} {Λ Λ' : LEnv L T Γ} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.bufOut (cap := cap) as) ℓ Λ Λ'
  | sliceOut {ps : List ExtParam} {n : Nat} {a : Place Γ (.arr .u8 n)} {lo cap : Atom Γ .u64}
      {as : EArgs Γ ps} {ℓ ℓa : L} {Λ Λ₁ Λ' : LEnv L T Γ} : PRead D Λ a (.whole ℓa) →
      ALab Λ₀ lo (.whole ℓa) → Lat.le ℓ ℓa = true → PWrite D Λ a (.whole ℓa) Λ₁ →
      EFill Λ₀ as ℓ Λ₁ Λ' → EFill Λ₀ (.sliceOut a lo cap as) ℓ Λ Λ'

/-- `CarryRead Λ cs r`: the tuple of the loop-carried variables `cs` has label `r`. -/
inductive CarryRead {Γ : List Ty} (Λ : LEnv L T Γ) :
    {ts : List Ty} → Carry Γ ts → RL L T (Ty.tup ts) → Prop
  | nil : CarryRead Λ .nil (.whole Lat.bot)
  | cons {t : Ty} {ts : List Ty} (m : Mem t Γ) {cs : Carry Γ ts} {r : RL L T (Ty.tup ts)} :
      CarryRead Λ cs r → CarryRead Λ (.cons m cs) (.pair (Λ.get m) r)
  | sub {ts : List Ty} {cs : Carry Γ ts} {r r' : RL L T (Ty.tup ts)} :
      CarryRead Λ cs r → RL.Le r r' → CarryRead Λ cs r'

/-- `CarryWB Λ cs r Λ'`: storing values with label `r` in the loop-carried variables `cs` leaves the
labels `Λ'`. -/
inductive CarryWB {Γ : List Ty} : LEnv L T Γ → {ts : List Ty} → Carry Γ ts → RL L T (Ty.tup ts) →
    LEnv L T Γ → Prop
  | nil {Λ : LEnv L T Γ} {r : RL L T (Ty.tup [])} : CarryWB Λ .nil r Λ
  | cons {Λ Λ' : LEnv L T Γ} {t : Ty} {ts : List Ty} (m : Mem t Γ) {cs : Carry Γ ts}
      {r₁ : RL L T t} {r₂ : RL L T (Ty.tup ts)} :
      CarryWB (Λ.set m r₁) cs r₂ Λ' → CarryWB Λ (.cons m cs) (.pair r₁ r₂) Λ'
  | sub {Λ Λ' : LEnv L T Γ} {ts : List Ty} {cs : Carry Γ ts} {r r' : RL L T (Ty.tup ts)} :
      RL.Le r' r → CarryWB Λ cs r Λ' → CarryWB Λ cs r' Λ'

/-- The flow judgment `Flows pol cap D pc Λ e r`, described in the module documentation. With
`cap = some b`, every test and loop condition must have a label at most `b`. -/
inductive Flows : {Γ : List Ty} → {t : Ty} → L → LEnv L T Γ → Exp Γ t → RL L T t → Prop
  | atom {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {a : Atom Γ t} {r : RL L T t} :
      ALab Λ a r → Flows pc Λ (.atom a) r
  | let_ {Γ : List Ty} {s t : Ty} {pc : L} {Λ : LEnv L T Γ} {e₁ : Exp Γ s} {e₂ : Exp (s :: Γ) t}
      {r₁ : RL L T s} {r₂ : RL L T t} :
      Flows pc Λ e₁ r₁ → Flows pc (.cons r₁ Λ) e₂ r₂ → Flows pc Λ (.let_ e₁ e₂) r₂
  | ite {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {c : Atom Γ .bool} {e₁ e₂ : Exp Γ t}
      {ℓ : L} {r : RL L T t} : ALab Λ c (.whole ℓ) → capOk cap ℓ = true →
      Flows (Lat.join pc ℓ) Λ e₁ r →
      Flows (Lat.join pc ℓ) Λ e₂ r → RL.Le (.whole ℓ) r → Flows pc Λ (.ite c e₁ e₂) r
  | prim {Γ ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {p : Prim ps t} {args : Args Γ ps}
      {ℓ : L} : ArgsLe Λ args ℓ → Flows pc Λ (.prim p args) (.whole ℓ)
  | call {Γ ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {name : String} {body : Exp ps t}
      {args : Args Γ ps} {Λ' : LEnv L T ps} {r : RL L T t} :
      pol.find name = none → ArgsEnv Λ args Λ' → Flows pc Λ' body r →
      Flows pc Λ (.call name body args) r
  | callE {Γ ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {name : String} {body : Exp ps t}
      {args : Args Γ ps} {Λ' : LEnv L T ps} {r : RL L T t} {en : Endorsement L} :
      pol.find name = some en → Lat.le pc Lat.bot = true → ArgsEnv Λ args Λ' →
      Λ'.AtMost en.src → Flows pc Λ' body r → Flows pc Λ (.call name body args) (.whole en.dst)
  | ok {Γ : List Ty} {ε α : Ty} {pc : L} {Λ : LEnv L T Γ} {a : Atom Γ α} {ℓ : L} :
      ALab Λ a (.whole ℓ) → Flows pc Λ (.ok (ε := ε) a) (.whole ℓ)
  | err {Γ : List Ty} {ε α : Ty} {pc : L} {Λ : LEnv L T Γ} {a : Atom Γ ε} {ℓ : L} :
      ALab Λ a (.whole ℓ) → Flows pc Λ (.err (α := α) a) (.whole ℓ)
  | match_ {Γ : List Ty} {ε α t : Ty} {pc : L} {Λ : LEnv L T Γ} {s : Atom Γ (.result ε α)}
      {eE : Exp (ε :: Γ) t} {eO : Exp (α :: Γ) t} {ℓ : L} {r : RL L T t} :
      ALab Λ s (.whole ℓ) → capOk cap ℓ = true → Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eE r →
      Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eO r → RL.Le (.whole ℓ) r →
      Flows pc Λ (.match_ s eE eO) r
  | ext {Γ : List Ty} {pc : L} {Λ : LEnv L T Γ} {sig : ExtSig} {args : EArgs Γ sig.params}
      {ℓ : L} : EIn D Λ args ℓ → Lat.le ℓ (pol.ext sig.sym).sink = true →
      Lat.le pc (pol.ext sig.sym).sink = true →
      (sig.noreturn = true → Lat.le pc Lat.bot = true) →
      Flows pc Λ (.ext sig args) (.whole (Lat.join (pol.ext sig.sym).sink
        (Lat.join (pol.ext sig.sym).result (pol.ext sig.sym).out)))
  | extMut {Γ : List Ty} {u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ} {sig : ExtSig}
      {args : EArgs Γ sig.params} {k : Exp (.u64 :: Γ) u} {ℓ : L} {r : RL L T u} :
      EIn D Λ args ℓ → Lat.le ℓ (pol.ext sig.sym).sink = true →
      Lat.le pc (pol.ext sig.sym).sink = true →
      (sig.noreturn = true → Lat.le pc Lat.bot = true) →
      EFill D Λ args (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).out) Λ Λ' →
      Flows pc (.cons (.whole (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).result)) Λ') k r →
      Flows pc Λ (.extMut sig args k) r
  | mk {Γ ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {c : Ctor ps t} {args : Args Γ ps}
      {ℓ : L} : ArgsLe Λ args ℓ → Flows pc Λ (.mk c args) (.whole ℓ)
  | mkTup {Γ : List Ty} {t : Ty} {ts : List Ty} {pc : L} {Λ : LEnv L T Γ}
      {args : Args Γ (t :: ts)} {Λ' : LEnv L T (t :: ts)} :
      ArgsEnv Λ args Λ' → Flows pc Λ (.mk (Ctor.tupMk t ts) args) Λ'.toRL
  | mkPair {Γ : List Ty} {a b : Ty} {pc : L} {Λ : LEnv L T Γ} {args : Args Γ [a, b]}
      {r₁ : RL L T a} {r₂ : RL L T b} : ArgsEnv Λ args (.cons r₁ (.cons r₂ .nil)) →
      Flows pc Λ (.mk (Ctor.pairMk a b) args) (.pair r₁ r₂)
  | read {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {p : Place Γ t} {r : RL L T t} :
      PRead D Λ p r → Flows pc Λ (.read p) r
  | assign {Γ : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ} {p : Place Γ t} {a : Atom Γ t}
      {k : Exp Γ u} {r : RL L T t} {r' : RL L T u} :
      ALab Λ a r → PWrite D Λ p r Λ' → Flows pc Λ' k r' → Flows pc Λ (.assign p a k) r'
  | case {Γ : List Ty} {t p q u : Ty} {pc : L} {Λ : LEnv L T Γ} {s : Atom Γ t} {sp : Split t p q}
      {eP : Exp (p :: Γ) u} {eQ : Exp (q :: Γ) u} {ℓ : L} {r : RL L T u} :
      ALab Λ s (.whole ℓ) → capOk cap ℓ = true → Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eP r →
      Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eQ r → RL.Le (.whole ℓ) r →
      Flows pc Λ (.case s sp eP eQ) r
  | put {Γ : List Ty} {t : Ty} {n : Nat} {u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ}
      {p : Place Γ (.slots t n)} {i : Atom Γ .u64} {a : Atom Γ t} {k : Exp Γ u} {ℓ : L}
      {r : RL L T u} : PRead D Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) → ALab Λ a (.whole ℓ) →
      PWrite D Λ p (.whole ℓ) Λ' → Flows pc Λ' k r → Flows pc Λ (.put p i a k) r
  | take {Γ : List Ty} {t : Ty} {n : Nat} {u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ}
      {dflt : Inhabited t.carrier} {p : Place Γ (.slots t n)} {i : Atom Γ .u64}
      {k : Exp (t :: Γ) u} {ℓ : L} {r : RL L T u} : PRead D Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite D Λ p (.whole ℓ) Λ' → Flows pc (.cons (.whole ℓ) Λ') k r →
      Flows pc Λ (@Exp.take Γ t n u dflt p i k) r
  | borrowShr {Γ : List Ty} {t u v : Ty} {pc : L} {Λ : LEnv L T Γ} {p : Place Γ t}
      {body : Exp (t :: Γ) u} {k : Exp (u :: Γ) v} {rp : RL L T t} {rb : RL L T u}
      {r : RL L T v} : PRead D Λ p rp → Flows pc (.cons rp Λ) body rb →
      Flows pc (.cons rb Λ) k r → Flows pc Λ (.borrowShr p body k) r
  | borrowMut {Γ : List Ty} {t u v : Ty} {pc : L} {Λ Λ' : LEnv L T Γ} {p : Place Γ t}
      {body : Exp (t :: Γ) (.pair u t)} {k : Exp (u :: Γ) v} {rp rt : RL L T t} {ru : RL L T u}
      {r : RL L T v} : PRead D Λ p rp → Flows pc (.cons rp Λ) body (.pair ru rt) →
      PWrite D Λ p rt Λ' → Flows pc (.cons ru Λ') k r → Flows pc Λ (.borrowMut p body k) r
  | callRef {Γ ps os : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ} {name : String}
      {req : Env ps → Prop} {body : Exp ps (.pair t (.tup os))} {args : RArgs Γ ps os}
      {k : Exp (t :: Γ) u} {Λb : LEnv L T ps} {rr : RL L T t} {ro : RL L T (Ty.tup os)}
      {r : RL L T u} : pol.find name = none → RArgsEnv D Λ args Λb →
      Flows pc Λb body (.pair rr ro) → RArgsWB D Λ args ro Λ' → Flows pc (.cons rr Λ') k r →
      Flows pc Λ (.callRef name req body args k) r
  | callRefE {Γ ps os : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L T Γ} {name : String}
      {req : Env ps → Prop} {body : Exp ps (.pair t (.tup os))} {args : RArgs Γ ps os}
      {k : Exp (t :: Γ) u} {Λb : LEnv L T ps} {rb : RL L T (.pair t (.tup os))}
      {en : Endorsement L} {r : RL L T u} : pol.find name = some en → Lat.le pc Lat.bot = true →
      RArgsEnv D Λ args Λb → Λb.AtMost en.src → Flows pc Λb body rb →
      RArgsWB D Λ args (.whole en.dst) Λ' → Flows pc (.cons (.whole en.dst) Λ') k r →
      Flows pc Λ (.callRef name req body args k) r
  | guard {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {p : Place Γ t}
      {h : p.checkable = true} {ℓ : L} :
      PCheck D Λ p ℓ → Flows pc Λ (.guard (.valid p h)) (.whole ℓ)
  | loop {Γ ts : List Ty} {s u : Ty} {pc : L} {Λ Λi : LEnv L T Γ} {n : Nat} {cs : Carry Γ ts}
      {init : Atom Γ s} {c : Exp (.u64 :: s :: Γ) .bool}
      {body : Exp (.u64 :: s :: Γ) (.pair s (.tup ts))} {k : Exp (s :: Γ) u}
      {ra : RL L T s} {rc0 rc : RL L T (Ty.tup ts)} {ℓ : L} {r : RL L T u} :
      ALab Λ init ra → CarryRead Λ cs rc0 → RL.Le rc0 rc → CarryWB Λ cs rc Λi →
      capOk cap ℓ = true →
      Flows (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) c (.whole ℓ) →
      Flows (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) body (.pair ra rc) →
      RL.Le (.whole ℓ) ra → RL.Le (.whole ℓ) rc → Flows pc (.cons ra Λi) k r →
      Flows pc Λ (.loop n cs init c body k) r
  | sub {Γ : List Ty} {t : Ty} {pc : L} {Λ : LEnv L T Γ} {e : Exp Γ t} {r r' : RL L T t} :
      Flows pc Λ e r → RL.Le r r' → Flows pc Λ e r'

end Rules

/-! ## The endorse log -/

/-- An entry of the endorse log, the value an endorser returned. -/
abbrev Entry := Σ t : Ty, t.carrier

/-- The endorse log of the loop driver `loopDenote`, given the logs of one evaluation of the
condition and of the body. -/
def loopLog {σ : Type} (cond : UInt64 → σ → World → Bool × World)
    (body : UInt64 → σ → World → σ × World) (condLog bodyLog : UInt64 → σ → World → List Entry) :
    Nat → Nat → σ → World → List Entry
  | 0, _, _, _ => []
  | n + 1, i, acc, w =>
    let c := cond (UInt64.ofNat i) acc w
    condLog (UInt64.ofNat i) acc w ++
      match c.1 with
      | false => []
      | true =>
        let b := body (UInt64.ofNat i) acc c.2
        bodyLog (UInt64.ofNat i) acc c.2 ++ loopLog cond body condLog bodyLog n (i + 1) b.1 b.2

/-- The endorse log of a run of `e` under `ω`: the value returned by each call of a function named
in `E`, in the order the calls return. It follows `Exp.denote` step by step. -/
def _root_.Millipede.Exp.elog (E : List String) (ω : Oracle) :
    {Γ : List Ty} → {t : Ty} → Exp Γ t → Env Γ → World → List Entry
  | _, _, .atom _, _, _ => []
  | _, _, .let_ e₁ e₂, env, w =>
    e₁.elog E ω env w ++ e₂.elog E ω (.cons (e₁.denote ω env w).1 env) (e₁.denote ω env w).2
  | _, _, .ite c e₁ e₂, env, w =>
    match (c.denote env : Bool) with
    | true => e₁.elog E ω env w
    | false => e₂.elog E ω env w
  | _, _, .prim _ _, _, _ => []
  | _, t, .call name body args, env, w =>
    body.elog E ω (args.denote env) w ++
      (if E.contains name then [⟨t, (body.denote ω (args.denote env) w).1⟩] else [])
  | _, _, .ok _, _, _ => []
  | _, _, .err _, _, _ => []
  | _, _, @Exp.match_ _ ε α _ s eE eO, env, w =>
    match (s.denote env : Except ε.carrier α.carrier) with
    | .error e => eE.elog E ω (.cons e env) w
    | .ok a => eO.elog E ω (.cons a env) w
  | _, _, .ext _ _, _, _ => []
  | _, _, .extMut sig args k, env, w =>
    k.elog E ω (.cons (w.ask ω (sig.call args env) sig.noreturn).1.result
      (args.fill env env (fitOut (sig.call args env).outCaps
        (w.ask ω (sig.call args env) sig.noreturn).1.bytesOut)))
      (w.ask ω (sig.call args env) sig.noreturn).2
  | _, _, .mk _ _, _, _ => []
  | _, _, .read _, _, _ => []
  | _, _, .assign p a k, env, w => k.elog E ω (p.set env (a.denote env)) w
  | _, _, .case s sp eP eQ, env, w =>
    match sp.split (s.denote env) with
    | .inl x => eP.elog E ω (.cons x env) w
    | .inr y => eQ.elog E ω (.cons y env) w
  | _, _, .put p i a k, env, w =>
    k.elog E ω (p.set env (Slots.setCell (p.get env) (i.denote env).toNat (some (a.denote env)))) w
  | _, _, .take (dflt := _) p i k, env, w =>
    k.elog E ω (.cons (((p.get env : Slots _ _).cell (i.denote env).toNat).getD default)
      (p.set env (Slots.setCell (p.get env) (i.denote env).toNat none))) w
  | _, _, .borrowShr p body k, env, w =>
    body.elog E ω (.cons (p.get env) env) w ++
      k.elog E ω (.cons (body.denote ω (.cons (p.get env) env) w).1 env)
        (body.denote ω (.cons (p.get env) env) w).2
  | _, _, .borrowMut p body k, env, w =>
    body.elog E ω (.cons (p.get env) env) w ++
      k.elog E ω (.cons (body.denote ω (.cons (p.get env) env) w).1.1
        (p.set env (body.denote ω (.cons (p.get env) env) w).1.2))
        (body.denote ω (.cons (p.get env) env) w).2
  | _, _, @Exp.callRef _ _ os r _ name _ body args k, env, w =>
    body.elog E ω (args.denote env) w ++
      ((if E.contains name then [⟨.pair r (.tup os), (body.denote ω (args.denote env) w).1⟩]
        else []) ++
      k.elog E ω (.cons (body.denote ω (args.denote env) w).1.1
        (args.writeBack env (body.denote ω (args.denote env) w).1.2))
        (body.denote ω (args.denote env) w).2)
  | _, _, .guard _, _, _ => []
  | _, _, .loop n cs init c body k, env, w =>
    loopLog (fun i st w => c.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => c.elog E ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.elog E ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        n 0 (init.denote env, cs.get env) w ++
      let r := loopDenote (fun i st w => c.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.denote ω (.cons i (.cons st.1 (cs.set env st.2))) w)
        n 0 (init.denote env, cs.get env) w
      k.elog E ω (.cons r.1.1 (cs.set env r.1.2)) r.2

end Millipede.Flow
