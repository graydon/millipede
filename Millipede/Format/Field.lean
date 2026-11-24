module

public import Millipede.Format.Nested

@[expose] public section

/-!
# Format descriptions: reading one field in place

A reader of one field goes from the start of a message to one field and reads only that field,
so the fields before it are skipped and the fields after it are not read. Its contract compares
it with the model's parser: whenever `Fmt.parse` accepts the bytes, the reader's result is the
part of the parsed value at a path.

A path `Path` says where a field lies in a value. It follows the nesting of `Fmt`: `fst` and
`snd` select a component of a pair, `body` enters a union's value, and an arm chain `arm t p rest`
gives the path `p` in the arm of tag `t`, so that the field may lie at another place in each arm
or in none. A nested message with a length prefix has the value of its contents, so a path goes
through it unchanged. `Path.get p v` is the part of `v` at `p`, or `none` when `v` has no such
part, as for a union whose tag selects an arm without the field.

A skipper moves the position past a value without reading it. Its contract `Skipped f B pos ok
pos'` is one-sided: whenever `f` parses the bytes from `pos`, the skipper returned true and `pos'`
is the position after the value. A skipper may therefore accept bytes that do not parse, so it
need not look inside a value whose length it knows. The skippers are the validators, a check of
room for a description of fixed width (`Fmt.fixedSize`), and the length of a nested message, from
which the position after it follows without reading its contents.

`FieldAt f p B pos ok w` is the contract of a reader: whenever `f` parses the bytes from `pos` to
a value `v`, the part of `v` at `p` is `w` when the reader returned true, and absent when it
returned false. The lemmas of this file compose it from the contracts of the skippers and of the
leaf parsers, and the walk of `mp format read` applies them.
-/

namespace Millipede.Format

open Millipede

/-- A path to a part of a value of a description. -/
inductive Path where
  /-- The whole value. -/
  | here
  /-- The first component of a pair. -/
  | fst (p : Path)
  /-- The second component of a pair. -/
  | snd (p : Path)
  /-- The value of a union's arm, by the arm chain `arms`. -/
  | body (arms : Path)
  /-- In an arm chain, the path `p` in the arm of tag `tag`, else the chain `rest`. -/
  | arm (tag : Nat) (p : Path) (rest : Path)
  /-- No part. -/
  | none
deriving Repr, DecidableEq, Inhabited

/-- The part of `v` at the path (in an arm chain, for the selected tag `t`). -/
def Path.getT : Path → Nat → Val → Option Val
  | here, _, v => some v
  | fst p, _, .pair a _ => p.getT 0 a
  | snd p, _, .pair _ b => p.getT 0 b
  | body ps, _, .tag t v => ps.getT t v
  | arm tag p rest, t, v => if t = tag then p.getT 0 v else rest.getT t v
  | _, _, _ => Option.none

/-- The part of `v` at the path. -/
def Path.get (p : Path) (v : Val) : Option Val := p.getT 0 v

/-! ## The width of a description of fixed width -/

namespace Fmt

/-- The number of bytes of every value, for a description built from integers, byte arrays,
constants, ignored bytes and records of them. -/
def fixedSize : Fmt → Option Nat
  | uint k _ => some k
  | bytes n => some n
  | const l => some l.length
  | skip n => some n
  | unit => some 0
  | pair a b => match fixedSize a, fixedSize b with
    | some m, some n => some (m + n)
    | _, _ => Option.none
  | _ => Option.none

/-- A description of fixed width consumes that many bytes. -/
theorem parseT_fixedSize {f : Fmt} {n : Nat} (hf : f.fixedSize = some n) {t : Nat}
    {bs : List UInt8} {v : Val} {r : List UInt8} (h : f.parseT t bs = some (v, r)) :
    bs.length = n + r.length := by
  induction f generalizing n t bs v r with
  | uint k e =>
    simp only [fixedSize, Option.some.injEq] at hf; subst hf
    simp only [parseT, readUint, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, h2⟩ := h
    split at h1 <;> grind
  | bytes m | skip m =>
    simp only [fixedSize, Option.some.injEq] at hf; subst hf
    simp only [parseT] at h; split at h <;> grind
  | const l =>
    simp only [fixedSize, Option.some.injEq] at hf; subst hf
    simp only [parseT] at h
    split at h <;> simp at h
    obtain ⟨-, rfl⟩ := h
    rename_i he
    have := congrArg List.length he
    simp at this; simp; omega
  | unit =>
    simp only [fixedSize, Option.some.injEq] at hf; subst hf
    simp only [parseT, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp
  | pair a b iha ihb =>
    simp only [fixedSize] at hf
    split at hf <;> simp only [Option.some.injEq, reduceCtorEq] at hf
    rename_i m n' ha hb
    subst hf
    simp only [parseT] at h
    split at h; · cases h
    rename_i va r1 hpa
    split at h; · cases h
    rename_i vb r2 hpb
    cases h
    have := iha ha hpa; have := ihb hb hpb; omega
  | _ => simp [fixedSize] at hf

end Fmt

/-! ## Skippers -/

/-- What a skipper at `pos` in the bytes `B` did, against the model (in an arm chain, for the
selected tag `t`): whenever `f` parses the bytes from `pos`, `ok` is true and `pos'` is the position
after the value. -/
def SkippedT (f : Fmt) (t : Nat) (B : List UInt8) (pos : UInt64) (ok : Bool) (pos' : UInt64) :
    Prop :=
  ∀ v rest, f.parseT t (B.drop pos.toNat) = some (v, rest) →
    ok = true ∧ pos'.toNat + rest.length = B.length

/-- `SkippedT` for a whole description. -/
abbrev Skipped (f : Fmt) := SkippedT f 0

/-- The bytes left after a prefix of a suffix of `B` are a suffix of `B`. -/
theorem drop_of_suffix {B pre r : List UInt8} {q : Nat} (h : B.drop q = pre ++ r) :
    B.drop (B.length - r.length) = r := by
  have h1 := congrArg List.length h
  simp only [List.length_drop, List.length_append] at h1
  have : B.drop (q + pre.length) = r := by rw [← List.drop_drop, h, List.drop_left]
  by_cases hq : q ≤ B.length
  · rw [show B.length - r.length = q + pre.length by omega, this]
  · have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr; simp

/-- A skipper that returned true left the position after the value. -/
theorem SkippedT.drop_eq {f : Fmt} {t : Nat} {B : List UInt8} {p p' : UInt64} {v : Val}
    {rest : List UInt8} (h : SkippedT f t B p true p') (hp : f.parseT t (B.drop p.toNat) = some (v, rest)) :
    B.drop p'.toNat = rest := by
  obtain ⟨-, hl⟩ := h v rest hp
  obtain ⟨-, pre, he, -⟩ := Fmt.parseT_sound f t _ v rest hp
  rw [show p'.toNat = B.length - rest.length by omega]
  exact drop_of_suffix he

/-- A validator is a skipper. -/
theorem SkippedT.of_checked {f : Fmt} {t : Nat} {B : List UInt8} {p p' : UInt64} {ok : Bool}
    (h : CheckedT f t B p ok p') : SkippedT f t B p ok p' := by
  intro v rest hp
  unfold CheckedT at h
  rw [Fmt.checkT_eq, hp] at h
  exact h

/-- A parser is a skipper. -/
theorem SkippedT.of_parsed {f : Fmt} {t : Nat} {B : List UInt8} {p p' : UInt64} {ok : Bool}
    {w : Val} (h : ParsedT f t B p ok p' w) : SkippedT f t B p ok p' :=
  SkippedT.of_checked (CheckedT.of_parsed h)

/-- A check of room for `n` bytes skips a description of fixed width `n`. -/
theorem SkippedT.of_fixed {f : Fmt} {n : Nat} (hf : f.fixedSize = some n) {t : Nat}
    {B : List UInt8} {p p' : UInt64} {ok : Bool} (h : Checked (.bytes n) B p ok p') :
    SkippedT f t B p ok p' := by
  intro v rest hp
  have hl := Fmt.parseT_fixedSize hf hp
  simp only [Checked, CheckedT, Fmt.checkT, show n ≤ (B.drop p.toNat).length by omega, ite_true] at h
  simp only [List.length_drop] at h hl ⊢
  exact ⟨h.1, by omega⟩

/-- A nested message is skipped by its length, without reading its contents. -/
theorem Skipped.sized {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B : List UInt8}
    {p p1 fin : UInt64} {t : Nat} (hl : LenParsed k e m B p true p1 fin) (hp : p.toNat ≤ B.length) :
    SkippedT (.sized k e m f) t B p true fin := by
  intro v rest h
  refine ⟨rfl, ?_⟩
  rw [hl.parseT_eq f t] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨-, rfl⟩ := h
  have := (hl.le hp).2
  simp; omega

/-- A nested message whose length is not read is not skipped. -/
theorem Skipped.sized_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {B : List UInt8}
    {p p1 fin p' : UInt64} {t : Nat} (hl : LenParsed k e m B p false p1 fin) :
    SkippedT (.sized k e m f) t B p false p' := by
  intro v rest h
  rw [hl.parseT_none f t] at h
  cases h

/-- A record is skipped by skipping its fields. -/
theorem Skipped.pair_cont {a b : Fmt} {B : List UInt8} {p p1 p2 : UInt64} {ok : Bool} {t : Nat}
    (ha : Skipped a B p true p1) (hb : Skipped b B p1 ok p2) :
    SkippedT (.pair a b) t B p ok p2 := by
  intro v rest h
  simp only [Fmt.parseT] at h
  split at h; · cases h
  rename_i va r1 hpa
  split at h; · cases h
  rename_i vb r2 hpb
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [← ha.drop_eq hpa] at hpb
  exact hb vb r2 hpb

/-- A record whose first field is not skipped is not skipped. -/
theorem Skipped.pair_stop {a b : Fmt} {B : List UInt8} {p p1 p' : UInt64} {t : Nat}
    (ha : Skipped a B p false p1) : SkippedT (.pair a b) t B p false p' := by
  intro v rest h
  simp only [Fmt.parseT] at h
  split at h; · cases h
  rename_i va r1 hpa
  exact absurd (ha va r1 hpa).1 (by simp)

/-- A union is skipped by its tag and the arm the tag selects. -/
theorem Skipped.union_cont {k : Nat} {e : Endian} {arms : Fmt} {B : List UInt8} {p p1 p2 : UInt64}
    {tg : Nat} {ok : Bool} {t : Nat} (ht : Parsed (.uint k e) B p true p1 (.num tg))
    (ha : SkippedT arms tg B p1 ok p2) : SkippedT (.union k e arms) t B p ok p2 := by
  intro v rest h
  simp only [Parsed, ParsedT] at ht
  split at ht; · cases ht
  rename_i w r hpt
  obtain ⟨-, hl, rfl⟩ := ht
  simp only [Fmt.parseT, Option.map_eq_some_iff] at hpt h
  obtain ⟨⟨n, r'⟩, hr, he⟩ := hpt
  simp only [Prod.mk.injEq, Val.num.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  split at h; · cases h
  rename_i tg' r'' hr'
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨va, r2⟩, ha', he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hd : B.drop p1.toNat = r' := by
    rw [show p1.toNat = B.length - r'.length by omega]
    exact drop_of_suffix (readUint_some hr).2
  rw [← hd] at ha'
  exact ha va r2 ha'

/-- A union whose tag is not read is not skipped. -/
theorem Skipped.union_stop {k : Nat} {e : Endian} {arms : Fmt} {B : List UInt8} {p p1 p' : UInt64}
    {vt : Val} {t : Nat} (ht : Parsed (.uint k e) B p false p1 vt) :
    SkippedT (.union k e arms) t B p false p' := by
  intro v rest h
  rw [ParsedT.none_of_false (Parsed.union_stop (arms := arms) (p' := 0) (v := .unit) (t := t) ht)] at h
  cases h

/-- An arm chain at tag `t` is skipped as the first arm with that tag. -/
theorem SkippedT.arm_eq {tag : Nat} {f rest : Fmt} {t : Nat} {B : List UInt8} {p p' : UInt64}
    {ok : Bool} : SkippedT (.arm tag f rest) t B p ok p' =
      if t = tag then Skipped f B p ok p' else SkippedT rest t B p ok p' := by
  by_cases ht : t = tag <;> simp only [SkippedT, Fmt.parseT, ht, ite_true, ite_false]

/-- No arm matches. -/
theorem SkippedT.noArm {t : Nat} {B : List UInt8} {p p' : UInt64} {ok : Bool} :
    SkippedT .noArm t B p ok p' := by
  intro v rest h; cases h

/-- The empty record is skipped without moving. -/
theorem SkippedT.unit {t : Nat} {B : List UInt8} {p : UInt64} (hp : p.toNat ≤ B.length) :
    SkippedT .unit t B p true p :=
  SkippedT.of_parsed (ParsedT.unit hp)

/-! ## Readers of one field -/

/-- What a reader of the field at the path `p` returned, against the model (in an arm chain, for
the selected tag `t`): whenever `f` parses the bytes from `pos` to a value `v`, the part of `v` at
`p` is `w` when `ok` is true, and absent when `ok` is false. -/
def FieldAtT (f : Fmt) (t : Nat) (p : Path) (B : List UInt8) (pos : UInt64) (ok : Bool) (w : Val) :
    Prop :=
  ∀ v rest, f.parseT t (B.drop pos.toNat) = some (v, rest) →
    p.getT t v = if ok then some w else Option.none

/-- `FieldAtT` for a whole description. -/
abbrev FieldAt (f : Fmt) := FieldAtT f 0

/-- A parser reads the whole value. -/
theorem FieldAtT.of_parsed {f : Fmt} {t : Nat} {B : List UInt8} {p p' : UInt64} {ok : Bool}
    {w : Val} (h : ParsedT f t B p ok p' w) : FieldAtT f t .here B p ok w := by
  intro v rest hp
  unfold ParsedT at h
  rw [hp] at h
  obtain ⟨rfl, -, rfl⟩ := h
  rfl

/-- A path that selects no part is read as absent. -/
theorem FieldAtT.none {f : Fmt} {t : Nat} {B : List UInt8} {p : UInt64} {w : Val} :
    FieldAtT f t .none B p false w := by
  intro v rest _
  cases v <;> rfl

/-- A field of the first component of a record is read there. -/
theorem FieldAt.fst {a b : Fmt} {q : Path} {B : List UInt8} {p : UInt64} {ok : Bool} {w : Val}
    {t : Nat} (ha : FieldAt a q B p ok w) : FieldAtT (.pair a b) t (.fst q) B p ok w := by
  intro v rest h
  simp only [Fmt.parseT] at h
  split at h; · cases h
  rename_i va r1 hpa
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ha va r1 hpa

/-- A field of the second component of a record is read after skipping the first. -/
theorem FieldAt.snd_cont {a b : Fmt} {q : Path} {B : List UInt8} {p p1 : UInt64} {ok : Bool}
    {w : Val} {t : Nat} (ha : Skipped a B p true p1) (hb : FieldAt b q B p1 ok w) :
    FieldAtT (.pair a b) t (.snd q) B p ok w := by
  intro v rest h
  simp only [Fmt.parseT] at h
  split at h; · cases h
  rename_i va r1 hpa
  split at h; · cases h
  rename_i vb r2 hpb
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  rw [← ha.drop_eq hpa] at hpb
  exact hb vb r2 hpb

/-- A field of the second component is not read when the first is not skipped. -/
theorem FieldAt.snd_stop {a b : Fmt} {q : Path} {B : List UInt8} {p p1 : UInt64} {w : Val}
    {t : Nat} (ha : Skipped a B p false p1) : FieldAtT (.pair a b) t (.snd q) B p false w := by
  intro v rest h
  simp only [Fmt.parseT] at h
  split at h; · cases h
  rename_i va r1 hpa
  exact absurd (ha va r1 hpa).1 (by simp)

/-- A field in the arms of a union is read after the tag, in the arm the tag selects. -/
theorem FieldAt.union_cont {k : Nat} {e : Endian} {arms : Fmt} {ps : Path} {B : List UInt8}
    {p p1 : UInt64} {tg : Nat} {ok : Bool} {w : Val} {t : Nat}
    (ht : Parsed (.uint k e) B p true p1 (.num tg)) (ha : FieldAtT arms tg ps B p1 ok w) :
    FieldAtT (.union k e arms) t (.body ps) B p ok w := by
  intro v rest h
  simp only [Parsed, ParsedT] at ht
  split at ht; · cases ht
  rename_i w r hpt
  obtain ⟨-, hl, rfl⟩ := ht
  simp only [Fmt.parseT, Option.map_eq_some_iff] at hpt h
  obtain ⟨⟨n, r'⟩, hr, he⟩ := hpt
  simp only [Prod.mk.injEq, Val.num.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  split at h; · cases h
  rename_i tg' r'' hr'
  rw [hr] at hr'
  simp only [Option.some.injEq, Prod.mk.injEq] at hr'
  obtain ⟨rfl, rfl⟩ := hr'
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨va, r2⟩, ha', he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hd : B.drop p1.toNat = r' := by
    rw [show p1.toNat = B.length - r'.length by omega]
    exact drop_of_suffix (readUint_some hr).2
  rw [← hd] at ha'
  exact ha va r2 ha'

/-- A field in the arms of a union is not read when the tag is not. -/
theorem FieldAt.union_stop {k : Nat} {e : Endian} {arms : Fmt} {ps : Path} {B : List UInt8}
    {p p1 : UInt64} {vt w : Val} {t : Nat} (ht : Parsed (.uint k e) B p false p1 vt) :
    FieldAtT (.union k e arms) t (.body ps) B p false w := by
  intro v rest h
  have := (Parsed.union_stop (arms := arms) (p' := 0) (v := .unit) (t := t) ht)
  rw [ParsedT.none_of_false this] at h
  cases h

/-- An arm chain at tag `t` reads the field in the first arm with that tag. -/
theorem FieldAtT.arm_eq {tag : Nat} {f rest : Fmt} {q qs : Path} {t : Nat} {B : List UInt8}
    {p : UInt64} {ok : Bool} {w : Val} : FieldAtT (.arm tag f rest) t (.arm tag q qs) B p ok w =
      if t = tag then FieldAt f q B p ok w else FieldAtT rest t qs B p ok w := by
  by_cases ht : t = tag <;> simp only [FieldAtT, Fmt.parseT, Path.getT, ht, ite_true, ite_false]

/-- No arm matches. -/
theorem FieldAtT.noArm {t : Nat} {q : Path} {B : List UInt8} {p : UInt64} {ok : Bool} {w : Val} :
    FieldAtT .noArm t q B p ok w := by
  intro v rest h; cases h

/-- A field inside a nested message is read in the nested bytes. -/
theorem FieldAt.sized_cont {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {q : Path}
    {B B' : List UInt8} {p p1 fin : UInt64} {ok : Bool} {w : Val}
    (hl : LenParsed k e m B p true p1 fin) (hB : NestedBytes B B' fin)
    (hi : FieldAt f q B' p1 ok w) : FieldAt (.sized k e m f) q B p ok w := by
  intro v rest h
  rw [hl.parseT_eq f 0, ← hB] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  rename_i v' hp
  obtain ⟨rfl, -⟩ := h
  exact hi _ [] hp

/-- A field inside a nested message is not read when its length is not. -/
theorem FieldAt.sized_stop {k : Nat} {e : Endian} {m : Nat} {f : Fmt} {q : Path}
    {B : List UInt8} {p p1 fin : UInt64} {w : Val} {t : Nat}
    (hl : LenParsed k e m B p false p1 fin) : FieldAtT (.sized k e m f) t q B p false w := by
  intro v rest h
  rw [hl.parseT_none f t] at h
  cases h

/-- Whenever the bytes parse, the reader's result is the part of the parsed value at the path:
the contract of a reader in terms of `Fmt.parse`. -/
theorem FieldAt.parse_eq {f : Fmt} {q : Path} {B : List UInt8} {p : UInt64} {ok : Bool} {w : Val}
    (h : FieldAt f q B p ok w) {v : Val} {rest : List UInt8}
    (hp : f.parse (B.drop p.toNat) = some (v, rest)) :
    q.get v = if ok then some w else Option.none :=
  h v rest hp

end Millipede.Format
