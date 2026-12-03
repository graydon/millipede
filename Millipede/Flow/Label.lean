module

public import Millipede.Meta.Sem

@[expose] public section

/-!
# Information-flow labels on Core terms

A label says how secret or how untrusted a value is. Labels form a join semilattice `Lat` with a
least element, which the user chooses. `Integ` is the instance with the two labels `trusted` below
`untrusted`, and `Conf` the one with `pub` below `secret`. An observer at label `o` sees every value
whose label is at most `o`.

`Flows pol cap pc Λ e r` is the flow judgment. It says that the Core term `e`, run with labels `Λ`
on its variables under the context label `pc`, produces a value with label `r`. The policy `pol`
gives the labels of the extern calls and lists the endorsements. An endorsement names a function,
the endorser, and two labels: a call whose arguments are at most the first returns results with the
second, whatever the arguments' own labels were. The judgment's rules join the labels of the
operands of an operation, raise the context label in the branches of a test and in a loop, and allow
an extern call only when its arguments and the context label are at most the label of its sink. A
call of an endorser is allowed only in the least context. With the ceiling `cap = some b`, every
test and loop condition must also have a label at most `b`, which is the constant-time mode of
Millipede/Flow/CT.lean.

A label `RL` follows the shape of a value. A pair has a label for each component, so the values
that a function with `&mut` parameters hands back keep their labels apart. A structure may be
labelled field by field, each field by a lens and the label of the part it reads, which may itself
be labelled field by field, so the fields of a structure nested in another keep their labels too.
Reading a field gives its label, and writing one replaces it, when the lens reads back what it
writes and its writes leave the other fields' parts unchanged (`GetSet`, `Apart`). Every other value
has one label for the whole of it.

Millipede/Flow/Sound.lean proves the judgment sound: two runs whose inputs and oracles agree on
what an observer sees produce results and events that agree on what the observer sees, unless the
endorsers returned different values to the two runs. The endorse log `Exp.elog` records the value
each endorser call returns, in the order of the calls. The theorem does not need the bound on an
endorser's arguments, which keeps an endorsement from lowering labels it does not name, such as
the confidentiality of a secret given to an endorser for integrity. The checker that builds
derivations of the judgment is Millipede/Meta/Label.lean.

## Theorem map

This file defines the labels and the judgment, with only the small lemmas `lo_of_le`, `lo_join`
and `lo_bot` about what the observer sees. The judgment's theorems are `Flows.sound` and
`Program.flow_sound` in Sound.lean, `Flows.steps` in CT.lean, and the derived call rules of
Modular.lean.
-/

namespace Millipede.Flow

/-- A join semilattice with a least element, decided by a Boolean order. This is a mix: `le`,
`join` and `bot` are data the checker computes with, and the other fields are the laws they obey,
proof-only. -/
class Lat (L : Type) where
  /-- the order, `le a b` when `a` is at most `b` -/
  le : L → L → Bool
  /-- the least upper bound of two labels -/
  join : L → L → L
  /-- the least label -/
  bot : L
  /-- the order is reflexive -/
  le_refl : ∀ a, le a a = true
  /-- the order is transitive -/
  le_trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  /-- the join is above its left operand -/
  le_join_l : ∀ a b, le a (join a b) = true
  /-- the join is above its right operand -/
  le_join_r : ∀ a b, le b (join a b) = true
  /-- the join is below every upper bound of the operands -/
  join_le : ∀ a b c, le a c = true → le b c = true → le (join a b) c = true
  /-- the least label is below every label -/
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

/-- The label of a value of type `t`. `whole ℓ` labels all of the value `ℓ`, and `pair r₁ r₂`
labels the two components of a pair. `field l r rest` labels the part of the value that the lens
`l` reads `r`, and the rest of the value `rest`. `any` says nothing of the value, so it ends a list
of fields: a structure labelled field by field is `field l₁ r₁ (field l₂ r₂ … any)`, and a field
that is itself a structure has such a label in turn. -/
inductive RL (L : Type) : Ty → Type 1 where
  | whole {t : Ty} (ℓ : L) : RL L t
  | pair {a b : Ty} (r₁ : RL L a) (r₂ : RL L b) : RL L (.pair a b)
  | field {t u : Ty} (l : Lens t u) (r : RL L u) (rest : RL L t) : RL L t
  | any {t : Ty} : RL L t

/-- The labels of the variables of a context. -/
inductive LEnv (L : Type) : List Ty → Type 1 where
  | nil : LEnv L []
  | cons {t : Ty} {varTypes : List Ty} : RL L t → LEnv L varTypes → LEnv L (t :: varTypes)

namespace LEnv

/-- The label of a variable. -/
def get {t : Ty} : {varTypes : List Ty} → LEnv L varTypes → Mem t varTypes → RL L t
  | _, .cons r _, .here => r
  | _, .cons _ Λ, .there m => Λ.get m

/-- Replaces the label of a variable. -/
def set {t : Ty} : {varTypes : List Ty} → LEnv L varTypes → Mem t varTypes → RL L t → LEnv L varTypes
  | _, .cons _ Λ, .here, r => .cons r Λ
  | _, .cons x Λ, .there m, r => .cons x (Λ.set m r)

/-- The label of the tuple of a context's values, as `Flat.tupBuild` builds it. -/
def toRL : {ps : List Ty} → LEnv L ps → RL L (Ty.tup ps)
  | [], .nil => .whole Lat.bot
  | _ :: _, .cons r Λ => .pair r Λ.toRL

end LEnv

/-- Reading the part of `l` after writing it gives the value written. -/
def GetSet {t u : Ty} (l : Lens t u) : Prop := ∀ x v, l.get (l.set x v) = v

/-- Writing the part of `l` leaves the part of `l'` unchanged. -/
def Apart {t u v : Ty} (l : Lens t u) (l' : Lens t v) : Prop := ∀ x a, l'.get (l.set x a) = l'.get x

/-- The premise of the extern rules about `noreturn`, for an extern that returns. -/
theorem nr_of_false {sig : ExtSig} {P : Prop} (h : sig.noreturn = false) :
    sig.noreturn = true → P := fun h' => by simp_all

/-- The premise of the extern rules about `noreturn`, when it holds outright. -/
theorem nr_of {sig : ExtSig} {P : Prop} (h : P) : sig.noreturn = true → P := fun _ => h

/-- The labels of an extern's symbol. This is data, part of a policy. -/
structure ExtLab (L : Type) where
  /-- the sink, which bounds the call's arguments and context and is the label at which an
  observer sees the call -/
  sink : L
  /-- the label of the result word -/
  result : L
  /-- the label of the bytes the extern writes into the program's buffers -/
  out : L

/-- An endorsement: a call of the function `fn` whose arguments have labels at most `src` returns
results labelled `dst`, whatever the labels of the arguments were. An endorsement for integrity
lowers `untrusted` to `trusted`, and one for confidentiality, a declassification, lowers `secret` to
`pub`. The function is named by the declaration name of its `mp def`, and the endorsement covers
every call site that `namesFn` says names it. This is data, part of a policy. -/
structure Endorsement (L : Type) where
  /-- the declaration name of the endorser -/
  fn : String
  /-- the most the arguments' labels may be -/
  src : L
  /-- the label of the results -/
  dst : L

/-- A policy, the labels the user declares for a program's externs and endorsers. This is data. -/
structure Policy (L : Type) where
  /-- the labels of each extern, by symbol -/
  ext : String → ExtLab L
  /-- the endorsements -/
  endorse : List (Endorsement L) := []

/-- Whether a call site's name `name` names the function `fn`: it is `fn`, or the name of an
instance of the generic `fn`, which is `fn` followed by `$` and the keys of the instance's
arguments. The prefix is compared byte by byte, so the kernel decides it when the keys are not yet
computed. -/
def namesFn (fn name : String) : Bool :=
  fn == name || (fn ++ "$").toByteArray.data.toList.isPrefixOf name.toByteArray.data.toList

/-- The endorsement of the function that the call site's name `name` names, if the policy has
one. -/
def Policy.find (pol : Policy L) (name : String) : Option (Endorsement L) :=
  pol.endorse.find? (namesFn ·.fn name)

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

/-- Whether the label `ℓ` is at most the ceiling `cap`, if there is one. -/
def capOk : Option L → L → Bool
  | none, _ => true
  | some b, ℓ => Lat.le ℓ b

section Rules
variable (pol : Policy L) (cap : Option L)

/-- `r ≤ r'`: a value with label `r` may be used where `r'` is expected, because an observer who
sees a part of it under `r'` also sees that part under `r`. -/
inductive RL.Le : {t : Ty} → RL L t → RL L t → Prop
  | whole {t : Ty} {a b : L} : Lat.le a b = true → RL.Le (.whole (t := t) a) (.whole b)
  | pair {a b : Ty} {r₁ r₁' : RL L a} {r₂ r₂' : RL L b} : RL.Le r₁ r₁' → RL.Le r₂ r₂' →
      RL.Le (.pair r₁ r₂) (.pair r₁' r₂')
  | wholePair {a b : Ty} {ℓ : L} {r₁ : RL L a} {r₂ : RL L b} : RL.Le (.whole ℓ) r₁ →
      RL.Le (.whole ℓ) r₂ → RL.Le (.whole ℓ) (.pair r₁ r₂)
  | pairWhole {a b : Ty} {ℓ : L} {r₁ : RL L a} {r₂ : RL L b} : RL.Le r₁ (.whole ℓ) →
      RL.Le r₂ (.whole ℓ) → RL.Le (.pair r₁ r₂) (.whole ℓ)
  | field {t u : Ty} {l : Lens t u} {r r' : RL L u} {rest rest' : RL L t} : RL.Le r r' →
      RL.Le rest rest' → RL.Le (.field l r rest) (.field l r' rest')
  | wholeField {t u : Ty} {ℓ : L} {l : Lens t u} {r : RL L u} {rest : RL L t} :
      RL.Le (.whole ℓ) r → RL.Le (.whole ℓ) rest → RL.Le (.whole ℓ) (.field l r rest)
  | any {t : Ty} {r : RL L t} : RL.Le r .any

/-- `RL.GetField l r r'`: the part that the lens `l` reads has label `r'` under the label `r`. -/
inductive RL.GetField {t u : Ty} (l : Lens t u) : RL L t → RL L u → Prop
  | here {r : RL L u} {rest : RL L t} : RL.GetField l (.field l r rest) r
  | there {v : Ty} {k : Lens t v} {s : RL L v} {rest : RL L t} {r : RL L u} :
      RL.GetField l rest r → RL.GetField l (.field k s rest) r

/-- `RL.Indep l r`: writing the part of `l` changes none of the parts that `r` labels, so values
that agree under `r` still agree after a write through `l`. -/
inductive RL.Indep {t u : Ty} (l : Lens t u) : RL L t → Prop
  | any : RL.Indep l .any
  | field {v : Ty} {k : Lens t v} {s : RL L v} {rest : RL L t} : Apart l k → RL.Indep l rest →
      RL.Indep l (.field k s rest)

/-- `RL.SetField l r' r r''`: writing a value labelled `r'` through the lens `l` into a value
labelled `r` leaves it labelled `r''`, which is `r` with the entry of `l` replaced. -/
inductive RL.SetField {t u : Ty} (l : Lens t u) (r' : RL L u) : RL L t → RL L t → Prop
  | here {r : RL L u} {rest : RL L t} : GetSet l → RL.Indep l rest →
      RL.SetField l r' (.field l r rest) (.field l r' rest)
  | there {v : Ty} {k : Lens t v} {s : RL L v} {rest rest' : RL L t} : Apart l k →
      RL.SetField l r' rest rest' → RL.SetField l r' (.field k s rest) (.field k s rest')

/-- `RL.Below r ℓ`: every label in `r` is at most `ℓ`. -/
inductive RL.Below : {t : Ty} → RL L t → L → Prop
  | whole {t : Ty} {a ℓ : L} : Lat.le a ℓ = true → RL.Below (.whole (t := t) a) ℓ
  | pair {a b : Ty} {r₁ : RL L a} {r₂ : RL L b} {ℓ : L} : RL.Below r₁ ℓ → RL.Below r₂ ℓ →
      RL.Below (.pair r₁ r₂) ℓ
  | field {t u : Ty} {l : Lens t u} {r : RL L u} {rest : RL L t} {ℓ : L} : RL.Below r ℓ →
      RL.Below rest ℓ → RL.Below (.field l r rest) ℓ
  | any {t : Ty} {ℓ : L} : RL.Below (.any (t := t)) ℓ

/-- `LEnv.AtMost Λ ℓ`: every label in `Λ` is at most `ℓ`. -/
inductive LEnv.AtMost : {ps : List Ty} → LEnv L ps → L → Prop
  | nil {ℓ : L} : LEnv.AtMost .nil ℓ
  | cons {t : Ty} {ps : List Ty} {r : RL L t} {Λ : LEnv L ps} {ℓ : L} :
      RL.Below r ℓ → LEnv.AtMost Λ ℓ → LEnv.AtMost (.cons r Λ) ℓ

/-- `RL.Built build Λ r`: a structure that `build` makes from arguments with the labels `Λ` has
label `r`, field by field, because each field's lens reads back one of the arguments. -/
inductive RL.Built {ps : List Ty} {t : Ty} (build : Env ps → t.carrier) (Λ : LEnv L ps) :
    RL L t → Prop
  | any : RL.Built build Λ .any
  | field {u : Ty} {l : Lens t u} {m : Mem u ps} {r : RL L u} {rest : RL L t} :
      (∀ vs, l.get (build vs) = vs.get m) → RL.Le (Λ.get m) r → RL.Built build Λ rest →
      RL.Built build Λ (.field l r rest)

/-- `ALab Λ a r`: the atom `a` has label `r`. -/
inductive ALab {varTypes : List Ty} (Λ : LEnv L varTypes) : {t : Ty} → Atom varTypes t → RL L t → Prop
  | var {t : Ty} (m : Mem t varTypes) : ALab Λ (.var m) (Λ.get m)
  | lit {t : Ty} (v : t.carrier) : ALab Λ (.lit v) (.whole Lat.bot)
  | sub {t : Ty} {a : Atom varTypes t} {r r' : RL L t} : ALab Λ a r → RL.Le r r' → ALab Λ a r'

/-- `ArgsEnv Λ args Λ'`: the arguments `args` have the labels `Λ'`, as the callee's context. -/
inductive ArgsEnv {varTypes : List Ty} (Λ : LEnv L varTypes) : {ps : List Ty} → Args varTypes ps → LEnv L ps → Prop
  | nil : ArgsEnv Λ .nil .nil
  | cons {t : Ty} {ps : List Ty} {a : Atom varTypes t} {as : Args varTypes ps} {r : RL L t}
      {Λ' : LEnv L ps} : ALab Λ a r → ArgsEnv Λ as Λ' → ArgsEnv Λ (.cons a as) (.cons r Λ')

/-- `ArgsLe Λ args ℓ`: every argument has label at most `ℓ`. -/
inductive ArgsLe {varTypes : List Ty} (Λ : LEnv L varTypes) : {ps : List Ty} → Args varTypes ps → L → Prop
  | nil {ℓ : L} : ArgsLe Λ .nil ℓ
  | cons {t : Ty} {ps : List Ty} {a : Atom varTypes t} {as : Args varTypes ps} {ℓ : L} :
      ALab Λ a (.whole ℓ) → ArgsLe Λ as ℓ → ArgsLe Λ (.cons a as) ℓ

/-- `PRead Λ p r`: the value at the place `p` has label `r`. A field of a structure labelled field
by field is read with its own label, and a component of a pair with the component's label. -/
inductive PRead {varTypes : List Ty} (Λ : LEnv L varTypes) : {t : Ty} → Place varTypes t → RL L t → Prop
  | var {t : Ty} (m : Mem t varTypes) : PRead Λ (.var m) (Λ.get m)
  | part {s t : Ty} {p : Place varTypes s} (l : Lens s t) {r : RL L s} {r' : RL L t} :
      PRead Λ p r → RL.GetField l r r' → PRead Λ (.field p l) r'
  | field {s t : Ty} {p : Place varTypes s} (l : Lens s t) {ℓ : L} :
      PRead Λ p (.whole ℓ) → PRead Λ (.field p l) (.whole ℓ)
  | fst {a b : Ty} {p : Place varTypes (.pair a b)} {r₁ : RL L a} {r₂ : RL L b} :
      PRead Λ p (.pair r₁ r₂) → PRead Λ (.field p (Lens.fst a b)) r₁
  | snd {a b : Ty} {p : Place varTypes (.pair a b)} {r₁ : RL L a} {r₂ : RL L b} :
      PRead Λ p (.pair r₁ r₂) → PRead Λ (.field p (Lens.snd a b)) r₂
  | index {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.arr t n)}
      {i : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PRead Λ (@Place.index varTypes t n dflt p i) (.whole ℓ)
  | slot {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.slots t n)}
      {i : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PRead Λ (@Place.slot varTypes t n dflt p i) (.whole ℓ)
  | range {t : Ty} {n : Nat} {p : Place varTypes (.arr t n)} {lo len : Atom varTypes .usize} {ℓ : L} :
      PRead Λ p (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PRead Λ (.range p lo len) (.whole ℓ)
  | pair2 {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.arr t n)}
      {i j : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PRead Λ (@Place.pair2 varTypes t n dflt p i j) (.whole ℓ)
  | rangeS {t : Ty} {n : Nat} {m : Mem (.slots t n) varTypes} {lo len : Atom varTypes .usize} {ℓ : L} :
      ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PRead Λ (.rangeS m lo len) (.whole ℓ)
  | pair2S {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {m : Mem (.slots t n) varTypes}
      {i j : Atom varTypes .usize} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PRead Λ (@Place.pair2S varTypes t n dflt m i j) (.whole ℓ)
  | sub {t : Ty} {p : Place varTypes t} {r r' : RL L t} : PRead Λ p r → RL.Le r r' → PRead Λ p r'

/-- `PCheck Λ p ℓ`: whether the obligations of the place `p` hold has label at most `ℓ`. -/
inductive PCheck {varTypes : List Ty} (Λ : LEnv L varTypes) : {t : Ty} → Place varTypes t → L → Prop
  | var {t : Ty} (m : Mem t varTypes) {ℓ : L} : PCheck Λ (.var m) ℓ
  | field {s t : Ty} {p : Place varTypes s} (l : Lens s t) {ℓ : L} : PCheck Λ p ℓ → PCheck Λ (.field p l) ℓ
  | index {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.arr t n)}
      {i : Atom varTypes .usize} {ℓ : L} : PCheck Λ p ℓ → ALab Λ i (.whole ℓ) →
      PCheck Λ (@Place.index varTypes t n dflt p i) ℓ
  | slot {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.slots t n)}
      {i : Atom varTypes .usize} {ℓ : L} : PCheck Λ p ℓ → PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) →
      PCheck Λ (@Place.slot varTypes t n dflt p i) ℓ
  | range {t : Ty} {n : Nat} {p : Place varTypes (.arr t n)} {lo len : Atom varTypes .usize} {ℓ : L} :
      PCheck Λ p ℓ → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PCheck Λ (.range p lo len) ℓ
  | pair2 {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {p : Place varTypes (.arr t n)}
      {i j : Atom varTypes .usize} {ℓ : L} : PCheck Λ p ℓ → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PCheck Λ (@Place.pair2 varTypes t n dflt p i j) ℓ
  | rangeS {t : Ty} {n : Nat} {m : Mem (.slots t n) varTypes} {lo len : Atom varTypes .usize} {ℓ : L} :
      ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PCheck Λ (.rangeS m lo len) ℓ
  | pair2S {t : Ty} {n : Nat} {dflt : Inhabited t.carrier} {m : Mem (.slots t n) varTypes}
      {i j : Atom varTypes .usize} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ i (.whole ℓ) →
      ALab Λ j (.whole ℓ) → PCheck Λ (@Place.pair2S varTypes t n dflt m i j) ℓ

/-- `PWrite Λ p r Λ'`: writing a value with label `r` at the place `p` leaves the labels `Λ'`. A
variable, and a field of a value labelled field by field, take the label of the value written. Any
other place keeps what it held where the write does not reach, so its variable takes a label above
both. -/
inductive PWrite {varTypes : List Ty} : LEnv L varTypes → {t : Ty} → Place varTypes t → RL L t → LEnv L varTypes → Prop
  | var {Λ : LEnv L varTypes} {t : Ty} (m : Mem t varTypes) {r : RL L t} : PWrite Λ (.var m) r (Λ.set m r)
  | part {Λ Λ' : LEnv L varTypes} {s t : Ty} {p : Place varTypes s} (l : Lens s t) {r r'' : RL L s}
      {r' : RL L t} : PRead Λ p r → RL.SetField l r' r r'' → PWrite Λ p r'' Λ' →
      PWrite Λ (.field p l) r' Λ'
  | field {Λ Λ' : LEnv L varTypes} {s t : Ty} {p : Place varTypes s} (l : Lens s t) {ℓ : L} :
      PRead Λ p (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' → PWrite Λ (.field p l) (.whole ℓ) Λ'
  | fst {Λ Λ' : LEnv L varTypes} {a b : Ty} {p : Place varTypes (.pair a b)} {r₁ r : RL L a}
      {r₂ : RL L b} : PRead Λ p (.pair r₁ r₂) → PWrite Λ p (.pair r r₂) Λ' →
      PWrite Λ (.field p (Lens.fst a b)) r Λ'
  | snd {Λ Λ' : LEnv L varTypes} {a b : Ty} {p : Place varTypes (.pair a b)} {r₁ : RL L a}
      {r₂ r : RL L b} : PRead Λ p (.pair r₁ r₂) → PWrite Λ p (.pair r₁ r) Λ' →
      PWrite Λ (.field p (Lens.snd a b)) r Λ'
  | index {Λ Λ' : LEnv L varTypes} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place varTypes (.arr t n)} {i : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.index varTypes t n dflt p i) (.whole ℓ) Λ'
  | slot {Λ Λ' : LEnv L varTypes} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place varTypes (.slots t n)} {i : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.slot varTypes t n dflt p i) (.whole ℓ) Λ'
  | range {Λ Λ' : LEnv L varTypes} {t : Ty} {n : Nat} {p : Place varTypes (.arr t n)} {lo len : Atom varTypes .usize}
      {ℓ : L} : PRead Λ p (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PWrite Λ p (.whole ℓ) Λ' → PWrite Λ (.range p lo len) (.whole ℓ) Λ'
  | pair2 {Λ Λ' : LEnv L varTypes} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {p : Place varTypes (.arr t n)} {i j : Atom varTypes .usize} {ℓ : L} : PRead Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → ALab Λ j (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' →
      PWrite Λ (@Place.pair2 varTypes t n dflt p i j) (.whole ℓ) Λ'
  | rangeS {Λ : LEnv L varTypes} {t : Ty} {n : Nat} {m : Mem (.slots t n) varTypes} {lo len : Atom varTypes .usize}
      {ℓ : L} : ALab Λ (.var m) (.whole ℓ) → ALab Λ lo (.whole ℓ) → ALab Λ len (.whole ℓ) →
      PWrite Λ (.rangeS m lo len) (.whole ℓ) (Λ.set m (.whole ℓ))
  | pair2S {Λ : LEnv L varTypes} {t : Ty} {n : Nat} {dflt : Inhabited t.carrier}
      {m : Mem (.slots t n) varTypes} {i j : Atom varTypes .usize} {ℓ : L} : ALab Λ (.var m) (.whole ℓ) →
      ALab Λ i (.whole ℓ) → ALab Λ j (.whole ℓ) →
      PWrite Λ (@Place.pair2S varTypes t n dflt m i j) (.whole ℓ) (Λ.set m (.whole ℓ))
  | sub {Λ Λ' : LEnv L varTypes} {t : Ty} {p : Place varTypes t} {r r' : RL L t} :
      RL.Le r' r → PWrite Λ p r Λ' → PWrite Λ p r' Λ'

/-- `RArgsEnv Λ args Λ'`: the arguments with modes `args` have the labels `Λ'`. -/
inductive RArgsEnv {varTypes : List Ty} (Λ : LEnv L varTypes) :
    {ps os : List Ty} → RArgs varTypes ps os → LEnv L ps → Prop
  | nil : RArgsEnv Λ .nil .nil
  | own {t : Ty} {ps os : List Ty} {a : Atom varTypes t} {as : RArgs varTypes ps os} {r : RL L t}
      {Λ' : LEnv L ps} : ALab Λ a r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.own a as) (.cons r Λ')
  | shr {t : Ty} {ps os : List Ty} {p : Place varTypes t} {as : RArgs varTypes ps os} {r : RL L t}
      {Λ' : LEnv L ps} : PRead Λ p r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.shr p as) (.cons r Λ')
  | mut {t : Ty} {ps os : List Ty} {p : Place varTypes t} {as : RArgs varTypes ps os} {r : RL L t}
      {Λ' : LEnv L ps} : PRead Λ p r → RArgsEnv Λ as Λ' → RArgsEnv Λ (.mut p as) (.cons r Λ')

/-- `RArgsWB Λ args r Λ'`: writing back the handed-back values, with label `r`, to the `&mut`
argument places leaves the labels `Λ'`. -/
inductive RArgsWB {varTypes : List Ty} :
    LEnv L varTypes → {ps os : List Ty} → RArgs varTypes ps os → RL L (Ty.tup os) → LEnv L varTypes → Prop
  | nil {Λ : LEnv L varTypes} {r : RL L (Ty.tup [])} : RArgsWB Λ .nil r Λ
  | own {Λ Λ' : LEnv L varTypes} {t : Ty} {ps os : List Ty} {a : Atom varTypes t} {as : RArgs varTypes ps os}
      {r : RL L (Ty.tup os)} : RArgsWB Λ as r Λ' → RArgsWB Λ (.own a as) r Λ'
  | shr {Λ Λ' : LEnv L varTypes} {t : Ty} {ps os : List Ty} {p : Place varTypes t} {as : RArgs varTypes ps os}
      {r : RL L (Ty.tup os)} : RArgsWB Λ as r Λ' → RArgsWB Λ (.shr p as) r Λ'
  | mut {Λ Λ₁ Λ' : LEnv L varTypes} {t : Ty} {ps os : List Ty} {p : Place varTypes t} {as : RArgs varTypes ps os}
      {r₁ : RL L t} {r₂ : RL L (Ty.tup os)} : PWrite Λ p r₁ Λ₁ → RArgsWB Λ₁ as r₂ Λ' →
      RArgsWB Λ (.mut p as) (.pair r₁ r₂) Λ'
  | sub {Λ Λ' : LEnv L varTypes} {ps os : List Ty} {as : RArgs varTypes ps os} {r r' : RL L (Ty.tup os)} :
      RL.Le r' r → RArgsWB Λ as r Λ' → RArgsWB Λ as r' Λ'

/-- `EIn Λ args ℓ`: everything an extern call reads from its arguments, the words, the bytes of
its input buffers and the capacities of its output buffers, has label at most `ℓ`. -/
inductive EIn {varTypes : List Ty} (Λ : LEnv L varTypes) : {ps : List ExtParam} → EArgs varTypes ps → L → Prop
  | nil {ℓ : L} : EIn Λ .nil ℓ
  | word {ps : List ExtParam} {a : Atom varTypes .u64} {as : EArgs varTypes ps} {ℓ : L} :
      ALab Λ a (.whole ℓ) → EIn Λ as ℓ → EIn Λ (.word a as) ℓ
  | bufConst {ps : List ExtParam} {bs : List UInt8} {as : EArgs varTypes ps} {ℓ : L} :
      EIn Λ as ℓ → EIn Λ (.bufIn (.const bs) as) ℓ
  | bufSlice {ps : List ExtParam} {n : Nat} {a : Place varTypes (.arr .u8 n)} {lo len : Atom varTypes .usize}
      {as : EArgs varTypes ps} {ℓ : L} : PRead Λ a (.whole ℓ) → ALab Λ lo (.whole ℓ) →
      ALab Λ len (.whole ℓ) → EIn Λ as ℓ → EIn Λ (.bufIn (.slice a lo len) as) ℓ
  | bufOut {ps : List ExtParam} {cap : Nat} {as : EArgs varTypes ps} {ℓ : L} :
      EIn Λ as ℓ → EIn Λ (.bufOut (cap := cap) as) ℓ
  | sliceOut {ps : List ExtParam} {n : Nat} {a : Place varTypes (.arr .u8 n)} {lo cap : Atom varTypes .usize}
      {as : EArgs varTypes ps} {ℓ : L} : ALab Λ cap (.whole ℓ) → EIn Λ as ℓ →
      EIn Λ (.sliceOut a lo cap as) ℓ
  | wordOut {ps : List ExtParam} {p : Place varTypes .u64} {as : EArgs varTypes ps} {ℓ : L} :
      EIn Λ as ℓ → EIn Λ (.wordOut p as) ℓ

/-- `EFill Λ₀ args ℓ Λ Λ'`: writing bytes with label `ℓ` into the output slices of `args`, whose
start indices are read under the labels `Λ₀`, takes the labels `Λ` to `Λ'`. -/
inductive EFill {varTypes : List Ty} (Λ₀ : LEnv L varTypes) :
    {ps : List ExtParam} → EArgs varTypes ps → L → LEnv L varTypes → LEnv L varTypes → Prop
  | nil {ℓ : L} {Λ : LEnv L varTypes} : EFill Λ₀ .nil ℓ Λ Λ
  | word {ps : List ExtParam} {a : Atom varTypes .u64} {as : EArgs varTypes ps} {ℓ : L} {Λ Λ' : LEnv L varTypes} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.word a as) ℓ Λ Λ'
  | bufIn {ps : List ExtParam} {b : Buf varTypes} {as : EArgs varTypes ps} {ℓ : L} {Λ Λ' : LEnv L varTypes} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.bufIn b as) ℓ Λ Λ'
  | bufOut {ps : List ExtParam} {cap : Nat} {as : EArgs varTypes ps} {ℓ : L} {Λ Λ' : LEnv L varTypes} :
      EFill Λ₀ as ℓ Λ Λ' → EFill Λ₀ (.bufOut (cap := cap) as) ℓ Λ Λ'
  | sliceOut {ps : List ExtParam} {n : Nat} {a : Place varTypes (.arr .u8 n)} {lo cap : Atom varTypes .usize}
      {as : EArgs varTypes ps} {ℓ ℓa : L} {Λ Λ₁ Λ' : LEnv L varTypes} : PRead Λ a (.whole ℓa) →
      ALab Λ₀ lo (.whole ℓa) → Lat.le ℓ ℓa = true → PWrite Λ a (.whole ℓa) Λ₁ →
      EFill Λ₀ as ℓ Λ₁ Λ' → EFill Λ₀ (.sliceOut a lo cap as) ℓ Λ Λ'
  /-- the place that receives a C function's second result word gets label `ℓ` -/
  | wordOut {ps : List ExtParam} {p : Place varTypes .u64} {as : EArgs varTypes ps} {ℓ : L}
      {Λ Λ₁ Λ' : LEnv L varTypes} : PWrite Λ p (.whole ℓ) Λ₁ → EFill Λ₀ as ℓ Λ₁ Λ' →
      EFill Λ₀ (.wordOut p as) ℓ Λ Λ'

/-- `CarryRead Λ cs r`: the tuple of the loop-carried variables `cs` has label `r`. -/
inductive CarryRead {varTypes : List Ty} (Λ : LEnv L varTypes) :
    {ts : List Ty} → Carry varTypes ts → RL L (Ty.tup ts) → Prop
  | nil : CarryRead Λ .nil (.whole Lat.bot)
  | cons {t : Ty} {ts : List Ty} (m : Mem t varTypes) {cs : Carry varTypes ts} {r : RL L (Ty.tup ts)} :
      CarryRead Λ cs r → CarryRead Λ (.cons m cs) (.pair (Λ.get m) r)
  | sub {ts : List Ty} {cs : Carry varTypes ts} {r r' : RL L (Ty.tup ts)} :
      CarryRead Λ cs r → RL.Le r r' → CarryRead Λ cs r'

/-- `CarryWB Λ cs r Λ'`: storing values with label `r` in the loop-carried variables `cs` leaves the
labels `Λ'`. -/
inductive CarryWB {varTypes : List Ty} : LEnv L varTypes → {ts : List Ty} → Carry varTypes ts → RL L (Ty.tup ts) →
    LEnv L varTypes → Prop
  | nil {Λ : LEnv L varTypes} {r : RL L (Ty.tup [])} : CarryWB Λ .nil r Λ
  | cons {Λ Λ' : LEnv L varTypes} {t : Ty} {ts : List Ty} (m : Mem t varTypes) {cs : Carry varTypes ts}
      {r₁ : RL L t} {r₂ : RL L (Ty.tup ts)} :
      CarryWB (Λ.set m r₁) cs r₂ Λ' → CarryWB Λ (.cons m cs) (.pair r₁ r₂) Λ'
  | sub {Λ Λ' : LEnv L varTypes} {ts : List Ty} {cs : Carry varTypes ts} {r r' : RL L (Ty.tup ts)} :
      RL.Le r' r → CarryWB Λ cs r Λ' → CarryWB Λ cs r' Λ'

/-- The flow judgment `Flows pol cap D pc Λ e r`, described in the module documentation. With
`cap = some b`, every test and loop condition must have a label at most `b`. -/
inductive Flows : {varTypes : List Ty} → {t : Ty} → L → LEnv L varTypes → Exp [] varTypes t → RL L t → Prop
  | atom {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {a : Atom varTypes t} {r : RL L t} :
      ALab Λ a r → Flows pc Λ (.atom a) r
  | let_ {varTypes : List Ty} {s t : Ty} {pc : L} {Λ : LEnv L varTypes} {e₁ : Exp [] varTypes s} {e₂ : Exp [] (s :: varTypes) t}
      {r₁ : RL L s} {r₂ : RL L t} :
      Flows pc Λ e₁ r₁ → Flows pc (.cons r₁ Λ) e₂ r₂ → Flows pc Λ (.let_ e₁ e₂) r₂
  | ite {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {c : Atom varTypes .bool} {e₁ e₂ : Exp [] varTypes t}
      {ℓ : L} {r : RL L t} : ALab Λ c (.whole ℓ) → capOk cap ℓ = true →
      Flows (Lat.join pc ℓ) Λ e₁ r →
      Flows (Lat.join pc ℓ) Λ e₂ r → RL.Le (.whole ℓ) r → Flows pc Λ (.ite c e₁ e₂) r
  | prim {varTypes ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {p : Prim ps t} {args : Args varTypes ps}
      {ℓ : L} : ArgsLe Λ args ℓ → Flows pc Λ (.prim p args) (.whole ℓ)
  | callB {varTypes ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {name : String} {body : Exp [] ps t}
      {args : Args varTypes ps} {Λ' : LEnv L ps} {r : RL L t} :
      pol.find name = none → ArgsEnv Λ args Λ' → Flows pc Λ' body r →
      Flows pc Λ (.callB name body args) r
  | callE {varTypes ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {name : String} {body : Exp [] ps t}
      {args : Args varTypes ps} {Λ' : LEnv L ps} {r : RL L t} {en : Endorsement L} :
      pol.find name = some en → Lat.le pc Lat.bot = true → ArgsEnv Λ args Λ' →
      Λ'.AtMost en.src → Flows pc Λ' body r → Flows pc Λ (.callB name body args) (.whole en.dst)
  | ok {varTypes : List Ty} {ε α : Ty} {pc : L} {Λ : LEnv L varTypes} {a : Atom varTypes α} {ℓ : L} :
      ALab Λ a (.whole ℓ) → Flows pc Λ (.ok (ε := ε) a) (.whole ℓ)
  | err {varTypes : List Ty} {ε α : Ty} {pc : L} {Λ : LEnv L varTypes} {a : Atom varTypes ε} {ℓ : L} :
      ALab Λ a (.whole ℓ) → Flows pc Λ (.err (α := α) a) (.whole ℓ)
  | match_ {varTypes : List Ty} {ε α t : Ty} {pc : L} {Λ : LEnv L varTypes} {s : Atom varTypes (.result ε α)}
      {eE : Exp [] (ε :: varTypes) t} {eO : Exp [] (α :: varTypes) t} {ℓ : L} {r : RL L t} :
      ALab Λ s (.whole ℓ) → capOk cap ℓ = true → Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eE r →
      Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eO r → RL.Le (.whole ℓ) r →
      Flows pc Λ (.match_ s eE eO) r
  | ext {varTypes : List Ty} {pc : L} {Λ : LEnv L varTypes} {sig : ExtSig} {args : EArgs varTypes sig.params}
      {ℓ : L} : EIn Λ args ℓ → Lat.le ℓ (pol.ext sig.sym).sink = true →
      Lat.le pc (pol.ext sig.sym).sink = true →
      (sig.noreturn = true → Lat.le pc Lat.bot = true) →
      Flows pc Λ (.ext sig args) (.whole (Lat.join (pol.ext sig.sym).sink
        (Lat.join (pol.ext sig.sym).result (pol.ext sig.sym).out)))
  | extMut {varTypes : List Ty} {u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes} {sig : ExtSig}
      {args : EArgs varTypes sig.params} {k : Exp [] (.u64 :: varTypes) u} {ℓ : L} {r : RL L u} :
      EIn Λ args ℓ → Lat.le ℓ (pol.ext sig.sym).sink = true →
      Lat.le pc (pol.ext sig.sym).sink = true →
      (sig.noreturn = true → Lat.le pc Lat.bot = true) →
      EFill Λ args (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).out) Λ Λ' →
      Flows pc (.cons (.whole (Lat.join (pol.ext sig.sym).sink (pol.ext sig.sym).result)) Λ') k r →
      Flows pc Λ (.extMut sig args k) r
  | mk {varTypes ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {c : Ctor ps t} {args : Args varTypes ps}
      {ℓ : L} : ArgsLe Λ args ℓ → Flows pc Λ (.mk c args) (.whole ℓ)
  | mkTup {varTypes : List Ty} {t : Ty} {ts : List Ty} {pc : L} {Λ : LEnv L varTypes}
      {args : Args varTypes (t :: ts)} {Λ' : LEnv L (t :: ts)} :
      ArgsEnv Λ args Λ' → Flows pc Λ (.mk (Ctor.tupMk t ts) args) Λ'.toRL
  | mkFields {varTypes ps : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {c : Ctor ps t} {args : Args varTypes ps}
      {Λ' : LEnv L ps} {r : RL L t} :
      ArgsEnv Λ args Λ' → RL.Built c.build Λ' r → Flows pc Λ (.mk c args) r
  | mkPair {varTypes : List Ty} {a b : Ty} {pc : L} {Λ : LEnv L varTypes} {args : Args varTypes [a, b]}
      {r₁ : RL L a} {r₂ : RL L b} : ArgsEnv Λ args (.cons r₁ (.cons r₂ .nil)) →
      Flows pc Λ (.mk (Ctor.pairMk a b) args) (.pair r₁ r₂)
  | read {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {p : Place varTypes t} {r : RL L t} :
      PRead Λ p r → Flows pc Λ (.read p) r
  | assign {varTypes : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes} {p : Place varTypes t} {a : Atom varTypes t}
      {k : Exp [] varTypes u} {r : RL L t} {r' : RL L u} :
      ALab Λ a r → PWrite Λ p r Λ' → Flows pc Λ' k r' → Flows pc Λ (.assign p a k) r'
  | case {varTypes : List Ty} {t p q u : Ty} {pc : L} {Λ : LEnv L varTypes} {s : Atom varTypes t} {sp : Split t p q}
      {eP : Exp [] (p :: varTypes) u} {eQ : Exp [] (q :: varTypes) u} {ℓ : L} {r : RL L u} :
      ALab Λ s (.whole ℓ) → capOk cap ℓ = true → Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eP r →
      Flows (Lat.join pc ℓ) (.cons (.whole ℓ) Λ) eQ r → RL.Le (.whole ℓ) r →
      Flows pc Λ (.case s sp eP eQ) r
  | put {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes}
      {p : Place varTypes (.slots t n)} {i : Atom varTypes .usize} {a : Atom varTypes t} {k : Exp [] varTypes u} {ℓ : L}
      {r : RL L u} : PRead Λ p (.whole ℓ) → ALab Λ i (.whole ℓ) → ALab Λ a (.whole ℓ) →
      PWrite Λ p (.whole ℓ) Λ' → Flows pc Λ' k r → Flows pc Λ (.put p i a k) r
  | take {varTypes : List Ty} {t : Ty} {n : Nat} {u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes}
      {dflt : Inhabited t.carrier} {p : Place varTypes (.slots t n)} {i : Atom varTypes .usize}
      {k : Exp [] (t :: varTypes) u} {ℓ : L} {r : RL L u} : PRead Λ p (.whole ℓ) →
      ALab Λ i (.whole ℓ) → PWrite Λ p (.whole ℓ) Λ' → Flows pc (.cons (.whole ℓ) Λ') k r →
      Flows pc Λ (@Exp.take [] varTypes t n u dflt p i k) r
  | borrowShr {varTypes : List Ty} {t u v : Ty} {pc : L} {Λ : LEnv L varTypes} {p : Place varTypes t}
      {body : Exp [] (t :: varTypes) u} {k : Exp [] (u :: varTypes) v} {rp : RL L t} {rb : RL L u}
      {r : RL L v} : PRead Λ p rp → Flows pc (.cons rp Λ) body rb →
      Flows pc (.cons rb Λ) k r → Flows pc Λ (.borrowShr p body k) r
  | borrowMut {varTypes : List Ty} {t u v : Ty} {pc : L} {Λ Λ' : LEnv L varTypes} {p : Place varTypes t}
      {body : Exp [] (t :: varTypes) (.pair u t)} {k : Exp [] (u :: varTypes) v} {rp rt : RL L t} {ru : RL L u}
      {r : RL L v} : PRead Λ p rp → Flows pc (.cons rp Λ) body (.pair ru rt) →
      PWrite Λ p rt Λ' → Flows pc (.cons ru Λ') k r → Flows pc Λ (.borrowMut p body k) r
  | borrowMut2 {varTypes : List Ty} {t u v : Ty} {pc : L} {Λ Λ' : LEnv L varTypes}
      {p : Place varTypes (.pair t t)} {body : Exp [] (t :: t :: varTypes) (.pair u (.pair t t))}
      {k : Exp [] (u :: varTypes) v} {rp rt : RL L (.pair t t)} {r₁ r₂ : RL L t} {ru : RL L u}
      {r : RL L v} : PRead Λ p rp → RL.Le rp (.pair r₁ r₂) →
      Flows pc (.cons r₂ (.cons r₁ Λ)) body (.pair ru rt) →
      PWrite Λ p rt Λ' → Flows pc (.cons ru Λ') k r → Flows pc Λ (.borrowMut2 p body k) r
  | callRefB {varTypes ps os : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes} {name : String}
      {req : Env ps → Prop} {body : Exp [] ps (.pair t (.tup os))} {args : RArgs varTypes ps os}
      {k : Exp [] (t :: varTypes) u} {Λb : LEnv L ps} {rr : RL L t} {ro : RL L (Ty.tup os)}
      {r : RL L u} : pol.find name = none → RArgsEnv Λ args Λb →
      Flows pc Λb body (.pair rr ro) → RArgsWB Λ args ro Λ' → Flows pc (.cons rr Λ') k r →
      Flows pc Λ (.callRefB name req body args k) r
  | callRefE {varTypes ps os : List Ty} {t u : Ty} {pc : L} {Λ Λ' : LEnv L varTypes} {name : String}
      {req : Env ps → Prop} {body : Exp [] ps (.pair t (.tup os))} {args : RArgs varTypes ps os}
      {k : Exp [] (t :: varTypes) u} {Λb : LEnv L ps} {rb : RL L (.pair t (.tup os))}
      {en : Endorsement L} {r : RL L u} : pol.find name = some en → Lat.le pc Lat.bot = true →
      RArgsEnv Λ args Λb → Λb.AtMost en.src → Flows pc Λb body rb →
      RArgsWB Λ args (.whole en.dst) Λ' → Flows pc (.cons (.whole en.dst) Λ') k r →
      Flows pc Λ (.callRefB name req body args k) r
  | guard {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {p : Place varTypes t}
      {h : p.checkable = true} {ℓ : L} :
      PCheck Λ p ℓ → Flows pc Λ (.guard (.valid p h)) (.whole ℓ)
  | loop {varTypes ts : List Ty} {s u : Ty} {pc : L} {Λ Λi : LEnv L varTypes} {n : Nat} {cs : Carry varTypes ts}
      {init : Atom varTypes s} {c : Exp [] (.usize :: s :: varTypes) .bool}
      {body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))} {k : Exp [] (s :: varTypes) u}
      {ra : RL L s} {rc0 rc : RL L (Ty.tup ts)} {ℓ : L} {r : RL L u} :
      ALab Λ init ra → CarryRead Λ cs rc0 → RL.Le rc0 rc → CarryWB Λ cs rc Λi →
      capOk cap ℓ = true →
      Flows (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) c (.whole ℓ) →
      Flows (Lat.join pc ℓ) (.cons (.whole Lat.bot) (.cons ra Λi)) body (.pair ra rc) →
      RL.Le (.whole ℓ) ra → RL.Le (.whole ℓ) rc → Flows pc (.cons ra Λi) k r →
      Flows pc Λ (.loop n cs init c body k) r
  | sub {varTypes : List Ty} {t : Ty} {pc : L} {Λ : LEnv L varTypes} {e : Exp [] varTypes t} {r r' : RL L t} :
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

/-- The endorse log of a run of `e` under `oracle`: the value returned by each call of a function
named in `E`, as `namesFn` matches it, in the order the calls return. It follows `Exp.denote` step
by step. -/
def _root_.Millipede.Exp.elog (E : List String) (oracle : Oracle) :
    {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Env varTypes → World → List Entry
  | _, _, .atom _, _, _ => []
  | _, _, .let_ e₁ e₂, env, w =>
    e₁.elog E oracle env w ++ e₂.elog E oracle (.cons (e₁.denote oracle .nil env w).1 env) (e₁.denote oracle .nil env w).2
  | _, _, .ite c e₁ e₂, env, w =>
    match (c.denote env : Bool) with
    | true => e₁.elog E oracle env w
    | false => e₂.elog E oracle env w
  | _, _, .prim _ _, _, _ => []
  | _, t, .callB name body args, env, w =>
    body.elog E oracle (args.denote env) w ++
      (if E.any (namesFn · name) then [⟨t, (body.denote oracle .nil (args.denote env) w).1⟩] else [])
  | _, _, .ok _, _, _ => []
  | _, _, .err _, _, _ => []
  | _, _, @Exp.match_ _ _ ε α _ s eE eO, env, w =>
    match (s.denote env : Except ε.carrier α.carrier) with
    | .error e => eE.elog E oracle (.cons e env) w
    | .ok a => eO.elog E oracle (.cons a env) w
  | _, _, .ext _ _, _, _ => []
  | _, _, .extMut sig args k, env, w =>
    k.elog E oracle (.cons (w.ask oracle (sig.call args env) sig.noreturn).1.result
      (args.fill env env (fitOut (sig.call args env).outCaps
        (w.ask oracle (sig.call args env) sig.noreturn).1.bytesOut)
        (w.ask oracle (sig.call args env) sig.noreturn).1.result2))
      (w.ask oracle (sig.call args env) sig.noreturn).2
  | _, _, .mk _ _, _, _ => []
  | _, _, .read _, _, _ => []
  | _, _, .assign p a k, env, w => k.elog E oracle (p.set env (a.denote env)) w
  | _, _, .case s sp eP eQ, env, w =>
    match sp.split (s.denote env) with
    | .inl x => eP.elog E oracle (.cons x env) w
    | .inr y => eQ.elog E oracle (.cons y env) w
  | _, _, .put p i a k, env, w =>
    k.elog E oracle (p.set env (Slots.setCell (p.get env) (i.denote env).toNat (some (a.denote env)))) w
  | _, _, .take (dflt := _) p i k, env, w =>
    k.elog E oracle (.cons (((p.get env : Slots _ _).cell (i.denote env).toNat).getD default)
      (p.set env (Slots.setCell (p.get env) (i.denote env).toNat none))) w
  | _, _, .borrowShr p body k, env, w =>
    body.elog E oracle (.cons (p.get env) env) w ++
      k.elog E oracle (.cons (body.denote oracle .nil (.cons (p.get env) env) w).1 env)
        (body.denote oracle .nil (.cons (p.get env) env) w).2
  | _, _, .borrowMut p body k, env, w =>
    body.elog E oracle (.cons (p.get env) env) w ++
      k.elog E oracle (.cons (body.denote oracle .nil (.cons (p.get env) env) w).1.1
        (p.set env (body.denote oracle .nil (.cons (p.get env) env) w).1.2))
        (body.denote oracle .nil (.cons (p.get env) env) w).2
  | _, _, .borrowMut2 p body k, env, w =>
    body.elog E oracle (.cons (p.get env).2 (.cons (p.get env).1 env)) w ++
      k.elog E oracle (.cons (body.denote oracle .nil (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.1
        (p.set env (body.denote oracle .nil (.cons (p.get env).2 (.cons (p.get env).1 env)) w).1.2))
        (body.denote oracle .nil (.cons (p.get env).2 (.cons (p.get env).1 env)) w).2
  | _, _, @Exp.callRefB _ _ _ os r _ name _ body args k, env, w =>
    body.elog E oracle (args.denote env) w ++
      ((if E.any (namesFn · name) then [⟨.pair r (.tup os), (body.denote oracle .nil (args.denote env) w).1⟩]
        else []) ++
      k.elog E oracle (.cons (body.denote oracle .nil (args.denote env) w).1.1
        (args.writeBack env (body.denote oracle .nil (args.denote env) w).1.2))
        (body.denote oracle .nil (args.denote env) w).2)
  | _, _, .guard _, _, _ => []
  | _, _, .loop n cs init c body k, env, w =>
    loopLog (fun i st w => c.denote oracle .nil (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.denote oracle .nil (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => c.elog E oracle (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.elog E oracle (.cons i (.cons st.1 (cs.set env st.2))) w)
        n 0 (init.denote env, cs.get env) w ++
      let r := loopDenote (fun i st w => c.denote oracle .nil (.cons i (.cons st.1 (cs.set env st.2))) w)
        (fun i st w => body.denote oracle .nil (.cons i (.cons st.1 (cs.set env st.2))) w)
        n 0 (init.denote env, cs.get env) w
      k.elog E oracle (.cons r.1.1 (cs.set env r.1.2)) r.2

end Millipede.Flow
