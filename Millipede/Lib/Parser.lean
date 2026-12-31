module

public import Millipede.Lib.Bytes

/-!
# Pure byte parsers and formats

A parser reads a list of bytes from the front and returns a parsed value together with the unread
tail, or `none` when the input does not match. A format turns a value back into a list of bytes.
This module defines the combinator algebra, byte-order integer parsers over `decodeBE` and
`decodeLE`, framing combinators, and line and byte-class scanners, together with round-trip,
length, and range theorems that `Millipede.Lib.Codec` uses to state executable contracts.

Every combinator is a pure Lean function over `List UInt8` with structural recursion on lists or
explicit fuel, so kernel reduction and `decide` evaluate them directly. The main theorems are
`be2_encode` through `le8_encode`, `u32BE_encode`, `u64BE_encode`, `tag_append`, `take_append`,
`within_some`, `framed_append`, `lengthPrefixed_fmt`, `takeWhile_append`, `splitByte_append`,
`takeLine_crlf`, `takeLine_lf`, `allSat_iff`, and the bounds `be2_lt` through `le8_lt`.
-/

namespace Millipede.Lib.Parser

open Millipede.Lib

/-! ## Core types -/

/-- A parser consumes a prefix of a byte list and returns a value with the unread suffix. -/
@[expose]
public def Parser (α : Type) : Type :=
  List UInt8 → Option (α × List UInt8)

/-- A format serialises a value to a list of bytes. -/
public abbrev Format (α : Type) : Type :=
  α → List UInt8

/-- A byte predicate classifying characters in scanners. -/
public abbrev CharClass : Type :=
  UInt8 → Bool

/-! ## Combinators -/

/-- Succeed with `a` without consuming any bytes. -/
@[expose]
public def pureP {α : Type} (a : α) : Parser α := fun bs => some (a, bs)

/-- Always fail without consuming bytes. -/
@[expose]
public def failP {α : Type} : Parser α := fun _ => none

/-- Sequence `p` and then pass its result to `f` over the unread suffix. -/
@[expose]
public def bindP {α β : Type} (p : Parser α) (f : α → Parser β) : Parser β := fun bs =>
  match p bs with
  | none => none
  | some (a, rest) => f a rest

/-- Transform the result of `p` with `f`. -/
@[expose]
public def mapP {α β : Type} (f : α → β) (p : Parser α) : Parser β := fun bs =>
  match p bs with
  | none => none
  | some (a, rest) => some (f a, rest)

/-- Run `p`, discard its value, and then run `q` on the unread suffix. -/
@[expose]
public def seqRightP {α β : Type} (p : Parser α) (q : Parser β) : Parser β := fun bs =>
  match p bs with
  | none => none
  | some (_, rest) => q rest

/-- Succeed with `()` when `cond` holds, without consuming bytes. -/
@[expose]
public def guardP (cond : Bool) : Parser Unit := fun bs => if cond then some ((), bs) else none

/-- Succeed with `()` only when no bytes remain. -/
@[expose]
public def eofP : Parser Unit
  | [] => some ((), [])
  | _ :: _ => none

/-- Try `p` first, falling back to `q` on the original input if `p` fails. -/
@[expose]
public def orElseP {α : Type} (p q : Parser α) : Parser α := fun bs =>
  match p bs with
  | some res => some res
  | none => q bs

/-- Try `p`, returning `none` without consuming bytes if `p` fails. -/
@[expose]
public def optionalP {α : Type} (p : Parser α) : Parser (Option α) := fun bs =>
  match p bs with
  | some (a, rest) => some (some a, rest)
  | none => some (none, bs)

public instance : Monad Parser where
  pure := pureP
  bind := bindP
  map := mapP
  seqRight p q := seqRightP p (q ())

public instance : Alternative Parser where
  failure := failP
  orElse p q := orElseP p (q ())

@[simp]
public theorem parser_pure {α : Type} (a : α) : (pure a : Parser α) = pureP a :=
  rfl

@[simp]
public theorem parser_bind {α β : Type} (p : Parser α) (f : α → Parser β) : (p >>= f) = bindP p f :=
  rfl

@[simp]
public theorem parser_map {α β : Type} (f : α → β) (p : Parser α) : (f <$> p) = mapP f p :=
  rfl

@[simp]
public theorem parser_seqRight {α β : Type} (p : Parser α) (q : Parser β) :
    (p *> q) = seqRightP p q :=
  rfl

@[simp]
public theorem parser_failure {α : Type} : (failure : Parser α) = failP :=
  rfl

@[simp]
public theorem parser_orElse {α : Type} (p q : Parser α) : (p <|> q) = orElseP p q :=
  rfl

/-! ## Primitives -/

/-- Parse a single byte from the front of the input. -/
@[expose]
public def u8 : Parser UInt8
  | [] => none
  | b :: bs => some (b, bs)

/-- Format a single byte as a one-element list. -/
@[expose]
public def fmtU8 : Format UInt8 := fun b => [b]

/-- Take `n` bytes from the front of the input when at least `n` bytes remain. -/
@[expose]
public def take (n : Nat) : Parser (List UInt8) := fun bs =>
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Consume all remaining bytes. -/
@[expose]
public def rest : Parser (List UInt8) := fun bs => some (bs, [])

/-- Parse a big-endian 2-byte unsigned integer as a natural number. -/
@[expose]
public def be2 : Parser Nat :=
  mapP decodeBE (take 2)

/-- Parse a big-endian 4-byte unsigned integer as a natural number. -/
@[expose]
public def be4 : Parser Nat :=
  mapP decodeBE (take 4)

/-- Parse a big-endian 8-byte unsigned integer as a natural number. -/
@[expose]
public def be8 : Parser Nat :=
  mapP decodeBE (take 8)

/-- Parse a little-endian 2-byte unsigned integer as a natural number. -/
@[expose]
public def le2 : Parser Nat :=
  mapP decodeLE (take 2)

/-- Parse a little-endian 4-byte unsigned integer as a natural number. -/
@[expose]
public def le4 : Parser Nat :=
  mapP decodeLE (take 4)

/-- Parse a little-endian 8-byte unsigned integer as a natural number. -/
@[expose]
public def le8 : Parser Nat :=
  mapP decodeLE (take 8)

/-- Parse a big-endian 4-byte unsigned integer as `UInt32`. -/
@[expose]
public def u32BE : Parser UInt32 :=
  mapP UInt32.ofNat be4

/-- Parse a big-endian 8-byte unsigned integer as `UInt64`. -/
@[expose]
public def u64BE : Parser UInt64 :=
  mapP UInt64.ofNat be8

/-- Format a natural number as `w` big-endian bytes. -/
@[expose]
public def fmtBE (w : Nat) : Format Nat :=
  encodeBE w

/-- Format a natural number as `w` little-endian bytes. -/
@[expose]
public def fmtLE (w : Nat) : Format Nat :=
  encodeLE w

/-- Match a literal byte prefix `lit` and consume it. -/
@[expose]
public def tag (lit : List UInt8) : Parser Unit := fun bs =>
  if lit.isPrefixOf bs then some ((), bs.drop lit.length) else none

/-- Format a literal byte prefix `lit`. -/
@[expose]
public def fmtTag (lit : List UInt8) : Format Unit := fun _ => lit

/-! ## Framing and scanning -/

/-- Run `p` on `frame` and succeed only when `p` consumes every byte of `frame`. -/
@[expose]
public def within {α : Type} (frame : List UInt8) (p : Parser α) : Option α :=
  match p frame with
  | some (a, []) => some a
  | _ => none

/-- Parse a frame length with `lenP`, slice that many bytes, and run `inner` to cover them. -/
@[expose]
public def framed {α : Type} (lenP : Parser Nat) (inner : Parser α) : Parser α := fun bs =>
  match lenP bs with
  | none => none
  | some (n, afterLen) =>
    match take n afterLen with
    | none => none
    | some (frame, afterFrame) =>
      match within frame inner with
      | none => none
      | some a => some (a, afterFrame)

/-- Parse a 4-byte big-endian length prefix bounded by `maxLen` followed by that many bytes. -/
@[expose]
public def lengthPrefixed (maxLen : Nat) : Parser (List UInt8) :=
  framed (bindP be4 fun n => seqRightP (guardP (decide (n ≤ maxLen))) (pureP n)) rest

/-- Format a byte sequence as a 4-byte big-endian length followed by the bytes. -/
@[expose]
public def fmtLengthPrefixed : Format (List UInt8) := fun payload =>
  fmtBE 4 payload.length ++ payload

/-- Consume the longest prefix of bytes satisfying `p`. -/
@[expose]
public def takeWhile (p : CharClass) : Parser (List UInt8) := fun bs =>
  some (bs.takeWhile p, bs.dropWhile p)

/-- Split at the first occurrence of `delim`, failing when `delim` does not appear. -/
@[expose]
public def splitByte (delim : UInt8) : Parser (List UInt8)
  | [] => none
  | b :: bs =>
    if b == delim then some ([], bs)
    else
      match splitByte delim bs with
      | none => none
      | some (pref, tail) => some (b :: pref, tail)

/-- Strip a trailing `\r\n` or `\n` from a line buffer of at most `maxLen` bytes. -/
@[expose]
public def takeLine (maxLen : Nat) : Parser (List UInt8) := fun bs =>
  if bs.length ≤ maxLen then
    if 1 ≤ bs.length ∧ bs[bs.length - 1]? = some 0x0a then
      if 2 ≤ bs.length ∧ bs[bs.length - 2]? = some 0x0d then some (bs.take (bs.length - 2), [])
      else some (bs.take (bs.length - 1), [])
    else none
  else none

/-- Consume the whole input when every byte satisfies `p`. -/
@[expose]
public def allSat (p : CharClass) : Parser (List UInt8) := fun bs =>
  if bs.all p then some (bs, []) else none

/-- Parse zero or more `delim`-item pairs after an initial item, bounded by `fuel`. -/
@[expose]
public def sepByTail {α : Type} (delim : UInt8) (item : Parser α) :
    Nat → List UInt8 → List α × List UInt8
  | 0, bs => ([], bs)
  | _ + 1, [] => ([], [])
  | fuel + 1, d :: tail =>
    if d == delim then
      match item tail with
      | none => ([], d :: tail)
      | some (a, afterItem) =>
        let more := sepByTail delim item fuel afterItem
        (a :: more.1, more.2)
    else ([], d :: tail)

/-- Parse zero or more occurrences of `item` separated by `delim`. -/
@[expose]
public def sepBy {α : Type} (delim : UInt8) (item : Parser α) : Parser (List α) := fun bs =>
  match item bs with
  | none => some ([], bs)
  | some (a, afterFirst) =>
      let more := sepByTail delim item afterFirst.length afterFirst
      some (a :: more.1, more.2)

/-! ## Combinator laws -/

/-- `pureP a` leaves the input unchanged. -/
@[simp]
public theorem pureP_eq {α : Type} (a : α) (bs : List UInt8) : pureP a bs = some (a, bs) :=
  rfl

/-- `failP` fails on every input. -/
@[simp]
public theorem failP_eq {α : Type} (bs : List UInt8) : (failP : Parser α) bs = none :=
  rfl

/-- `pureP` is a left identity of `bindP`. -/
@[simp]
public theorem pureP_bindP {α β : Type} (a : α) (f : α → Parser β) (bs : List UInt8) :
    bindP (pureP a) f bs = f a bs :=
  rfl

/-- `pureP` is a right identity of `bindP`. -/
@[simp]
public theorem bindP_pureP {α : Type} (p : Parser α) (bs : List UInt8) :
    bindP p pureP bs = p bs := by
  simp only [bindP, pureP]
  cases p bs <;> rfl

/-- `mapP` preserves `id`. -/
@[simp]
public theorem mapP_id {α : Type} (p : Parser α) (bs : List UInt8) : mapP id p bs = p bs := by
  simp only [mapP]
  cases p bs <;> rfl

/-- `mapP` distributes over function composition. -/
public theorem mapP_comp {α β γ : Type} (g : β → γ) (f : α → β) (p : Parser α) (bs : List UInt8) :
    mapP (g ∘ f) p bs = mapP g (mapP f p) bs := by
  simp only [mapP]
  cases p bs <;> rfl

/-- `guardP true` succeeds with `()` without consuming bytes. -/
@[simp]
public theorem guardP_true (bs : List UInt8) : guardP true bs = some ((), bs) :=
  rfl

/-- `guardP false` always fails. -/
@[simp]
public theorem guardP_false (bs : List UInt8) : guardP false bs = none :=
  rfl

/-- `eofP` succeeds on the empty list. -/
@[simp]
public theorem eofP_nil : eofP [] = some ((), []) :=
  rfl

/-- `eofP` fails on a non-empty list. -/
@[simp]
public theorem eofP_cons (b : UInt8) (bs : List UInt8) : eofP (b :: bs) = none :=
  rfl

/-- `orElseP` is associative. -/
public theorem orElseP_assoc {α : Type} (p q r : Parser α) (bs : List UInt8) :
    orElseP (orElseP p q) r bs = orElseP p (orElseP q r) bs := by
  simp only [orElseP]
  cases p bs <;> rfl

/-! ## Format lengths and primitive round-trips -/

/-- `fmtBE w v` has length `w`. -/
@[simp]
public theorem length_fmtBE (w v : Nat) : (fmtBE w v).length = w := by
  unfold fmtBE
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [encodeBE, ih]

/-- `fmtLE w v` has length `w`. -/
@[simp]
public theorem length_fmtLE (w v : Nat) : (fmtLE w v).length = w := by
  simp [fmtLE, encodeLE, show (encodeBE w v).length = w from length_fmtBE w v]

/-- `fmtLengthPrefixed payload` has length `4 + payload.length`. -/
@[simp]
public theorem length_fmtLengthPrefixed (payload : List UInt8) :
    (fmtLengthPrefixed payload).length = 4 + payload.length := by simp [fmtLengthPrefixed]

/-- Parsing a single byte from `b :: bs` returns `(b, bs)`. -/
public theorem u8_cons (b : UInt8) (bs : List UInt8) : u8 (b :: bs) = some (b, bs) :=
  rfl

/-- Characterisation of `u8` succeeding. -/
public theorem u8_eq_some (bs rest : List UInt8) (b : UInt8) :
    u8 bs = some (b, rest) ↔ bs = b :: rest := by
  cases bs with
  | nil => simp [u8]
  | cons x xs => simp only [u8, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, eq_comm]

/-- Characterisation of `u8` failing. -/
public theorem u8_eq_none (bs : List UInt8) : u8 bs = none ↔ bs = [] := by cases bs <;> simp [u8]

/-- Taking `n` bytes from `pre ++ rest` returns `(pre, rest)` when `pre.length = n`. -/
public theorem take_append (n : Nat) (pre tail : List UInt8) (h : pre.length = n) :
    take n (pre ++ tail) = some (pre, tail) := by
  unfold take
  have hle : n ≤ (pre ++ tail).length := by simp [h]
  rw [ite_eq_left hle, List.take_left' h, List.drop_left' h]

/-- Characterisation of `take` succeeding. -/
public theorem take_eq_some (n : Nat) (bs out tail : List UInt8) :
    take n bs = some (out, tail) ↔ n ≤ bs.length ∧ out = bs.take n ∧ tail = bs.drop n := by
  unfold take
  by_cases h : n ≤ bs.length <;> simp [h, eq_comm]

/-- `lit.isPrefixOf (lit ++ tail)` is always true. -/
public theorem isPrefixOf_append_self {α : Type} [DecidableEq α] (lit tail : List α) :
    lit.isPrefixOf (lit ++ tail) = true := by
  induction lit with
  | nil => simp
  | cons a lit ih => simp [ih]

/-- `List.isPrefixOf` holds iff `lit.length ≤ bs.length` and `bs.take lit.length = lit`. -/
public theorem isPrefixOf_iff_take {α : Type} [DecidableEq α] (lit bs : List α) :
    lit.isPrefixOf bs = true ↔ lit.length ≤ bs.length ∧ bs.take lit.length = lit := by
  constructor
  · intro h
    induction lit generalizing bs with
    | nil => simp
    | cons a lit ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
        simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, hp⟩
        obtain ⟨hlen, htake⟩ := ih bs hp
        simp [hlen, htake]
  · rintro ⟨hlen, htake⟩
    induction lit generalizing bs with
    | nil => simp
    | cons a lit ih =>
      cases bs with
      | nil => simp at hlen
      | cons b
        bs =>
        simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at htake
        rcases htake with ⟨rfl, htake'⟩
        simp only [List.isPrefixOf_cons_cons, beq_self_eq_true, Bool.true_and]
        have hlen' : lit.length ≤ bs.length := by
          simp only [List.length_cons] at hlen
          omega
        exact ih bs hlen' htake'

/-- Matching `tag lit` on `lit ++ tail` succeeds and leaves `tail`. -/
public theorem tag_append (lit tail : List UInt8) : tag lit (lit ++ tail) = some ((), tail) := by
  unfold tag
  rw [ite_eq_left (isPrefixOf_append_self lit tail), List.drop_left]

/-- Characterisation of `tag` succeeding. -/
public theorem tag_eq_some (lit bs tail : List UInt8) :
    tag lit bs = some ((), tail) ↔ lit.isPrefixOf bs = true ∧ tail = bs.drop lit.length := by
  unfold tag
  by_cases h : lit.isPrefixOf bs = true <;> simp [h, eq_comm]

/-- Characterisation of `tag` failing. -/
public theorem tag_eq_none (lit bs : List UInt8) :
    tag lit bs = none ↔ lit.isPrefixOf bs = false := by
  unfold tag
  by_cases h : lit.isPrefixOf bs = true <;> simp [h]

/-! ## Integer round-trips and bounds -/

private theorem beN_encode (w v : Nat) (hv : v < 256 ^ w) (tail : List UInt8) :
    mapP decodeBE (take w) (fmtBE w v ++ tail) = some (v, tail) := by
  simp only [mapP]
  rw [take_append w (fmtBE w v) tail (length_fmtBE w v)]
  simp [fmtBE, Nat.mod_eq_of_lt hv]

private theorem leN_encode (w v : Nat) (hv : v < 256 ^ w) (tail : List UInt8) :
    mapP decodeLE (take w) (fmtLE w v ++ tail) = some (v, tail) := by
  simp only [mapP]
  rw [take_append w (fmtLE w v) tail (length_fmtLE w v)]
  simp [fmtLE, Nat.mod_eq_of_lt hv]

private theorem beN_lt {w : Nat} {bs tail : List UInt8} {v : Nat}
    (h : mapP decodeBE (take w) bs = some (v, tail)) : v < 256 ^ w := by
  simp only [mapP] at h
  cases ht : take w bs with
  | none => simp [ht] at h
  | some p =>
    rw [ht] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hlen, htake, _⟩ := (take_eq_some w bs p.1 p.2).mp ht
    have hlen1 : p.1.length = w := by rw [htake, List.length_take, Nat.min_eq_left hlen]
    rw [← h.1, ← hlen1]
    exact decodeBE_lt p.1

private theorem leN_lt {w : Nat} {bs tail : List UInt8} {v : Nat}
    (h : mapP decodeLE (take w) bs = some (v, tail)) : v < 256 ^ w := by
  simp only [mapP] at h
  cases ht : take w bs with
  | none => simp [ht] at h
  | some p =>
    rw [ht] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hlen, htake, _⟩ := (take_eq_some w bs p.1 p.2).mp ht
    have hlen1 : p.1.reverse.length = w := by
      rw [List.length_reverse, htake, List.length_take, Nat.min_eq_left hlen]
    rw [← h.1, decodeLE, ← hlen1]
    exact decodeBE_lt p.1.reverse

/-- `be2` decodes `fmtBE 2 v ++ tail` back to `(v, tail)` when `v < 2 ^ 16`. -/
public theorem be2_encode (v : Nat) (hv : v < 2 ^ 16) (tail : List UInt8) :
    be2 (fmtBE 2 v ++ tail) = some (v, tail) :=
  beN_encode 2 v (by simpa using hv) tail

/-- `be4` decodes `fmtBE 4 v ++ tail` back to `(v, tail)` when `v < 2 ^ 32`. -/
public theorem be4_encode (v : Nat) (hv : v < 2 ^ 32) (tail : List UInt8) :
    be4 (fmtBE 4 v ++ tail) = some (v, tail) :=
  beN_encode 4 v (by simpa using hv) tail

/-- `be8` decodes `fmtBE 8 v ++ tail` back to `(v, tail)` when `v < 2 ^ 64`. -/
public theorem be8_encode (v : Nat) (hv : v < 2 ^ 64) (tail : List UInt8) :
    be8 (fmtBE 8 v ++ tail) = some (v, tail) :=
  beN_encode 8 v (by simpa using hv) tail

/-- `le2` decodes `fmtLE 2 v ++ tail` back to `(v, tail)` when `v < 2 ^ 16`. -/
public theorem le2_encode (v : Nat) (hv : v < 2 ^ 16) (tail : List UInt8) :
    le2 (fmtLE 2 v ++ tail) = some (v, tail) :=
  leN_encode 2 v (by simpa using hv) tail

/-- `le4` decodes `fmtLE 4 v ++ tail` back to `(v, tail)` when `v < 2 ^ 32`. -/
public theorem le4_encode (v : Nat) (hv : v < 2 ^ 32) (tail : List UInt8) :
    le4 (fmtLE 4 v ++ tail) = some (v, tail) :=
  leN_encode 4 v (by simpa using hv) tail

/-- `le8` decodes `fmtLE 8 v ++ tail` back to `(v, tail)` when `v < 2 ^ 64`. -/
public theorem le8_encode (v : Nat) (hv : v < 2 ^ 64) (tail : List UInt8) :
    le8 (fmtLE 8 v ++ tail) = some (v, tail) :=
  leN_encode 8 v (by simpa using hv) tail

/-- `u32BE` decodes `fmtBE 4 v.toNat ++ tail` back to `(v, tail)`. -/
public theorem u32BE_encode (v : UInt32) (tail : List UInt8) :
    u32BE (fmtBE 4 v.toNat ++ tail) = some (v, tail) := by
  simp [u32BE, mapP, be4_encode v.toNat v.toNat_lt tail]

/-- `u64BE` decodes `fmtBE 8 v.toNat ++ tail` back to `(v, tail)`. -/
public theorem u64BE_encode (v : UInt64) (tail : List UInt8) :
    u64BE (fmtBE 8 v.toNat ++ tail) = some (v, tail) := by
  simp [u64BE, mapP, be8_encode v.toNat v.toNat_lt tail]

/-- Any value parsed by `be2` is below `2 ^ 16`. -/
public theorem be2_lt {bs tail : List UInt8} {v : Nat} (h : be2 bs = some (v, tail)) : v < 2 ^ 16 :=
  Nat.lt_of_lt_of_le (beN_lt h) (by decide)

/-- Any value parsed by `be4` is below `2 ^ 32`. -/
public theorem be4_lt {bs tail : List UInt8} {v : Nat} (h : be4 bs = some (v, tail)) : v < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (beN_lt h) (by decide)

/-- Any value parsed by `be8` is below `2 ^ 64`. -/
public theorem be8_lt {bs tail : List UInt8} {v : Nat} (h : be8 bs = some (v, tail)) : v < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (beN_lt h) (by decide)

/-- Any value parsed by `le2` is below `2 ^ 16`. -/
public theorem le2_lt {bs tail : List UInt8} {v : Nat} (h : le2 bs = some (v, tail)) : v < 2 ^ 16 :=
  Nat.lt_of_lt_of_le (leN_lt h) (by decide)

/-- Any value parsed by `le4` is below `2 ^ 32`. -/
public theorem le4_lt {bs tail : List UInt8} {v : Nat} (h : le4 bs = some (v, tail)) : v < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (leN_lt h) (by decide)

/-- Any value parsed by `le8` is below `2 ^ 64`. -/
public theorem le8_lt {bs tail : List UInt8} {v : Nat} (h : le8 bs = some (v, tail)) : v < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (leN_lt h) (by decide)

/-- Characterisation of `be2` succeeding. -/
public theorem be2_eq_some (bs tail : List UInt8) (v : Nat) :
    be2 bs = some (v, tail) ↔ 2 ≤ bs.length ∧ decodeBE (bs.take 2) = v ∧ tail = bs.drop 2 := by
  unfold be2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `be4` succeeding. -/
public theorem be4_eq_some (bs tail : List UInt8) (v : Nat) :
    be4 bs = some (v, tail) ↔ 4 ≤ bs.length ∧ decodeBE (bs.take 4) = v ∧ tail = bs.drop 4 := by
  unfold be4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `be8` succeeding. -/
public theorem be8_eq_some (bs tail : List UInt8) (v : Nat) :
    be8 bs = some (v, tail) ↔ 8 ≤ bs.length ∧ decodeBE (bs.take 8) = v ∧ tail = bs.drop 8 := by
  unfold be8 mapP take
  by_cases h : 8 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le2` succeeding. -/
public theorem le2_eq_some (bs tail : List UInt8) (v : Nat) :
    le2 bs = some (v, tail) ↔ 2 ≤ bs.length ∧ decodeLE (bs.take 2) = v ∧ tail = bs.drop 2 := by
  unfold le2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le4` succeeding. -/
public theorem le4_eq_some (bs tail : List UInt8) (v : Nat) :
    le4 bs = some (v, tail) ↔ 4 ≤ bs.length ∧ decodeLE (bs.take 4) = v ∧ tail = bs.drop 4 := by
  unfold le4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le8` succeeding. -/
public theorem le8_eq_some (bs tail : List UInt8) (v : Nat) :
    le8 bs = some (v, tail) ↔ 8 ≤ bs.length ∧ decodeLE (bs.take 8) = v ∧ tail = bs.drop 8 := by
  unfold le8 mapP take
  by_cases h : 8 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `be2` failing. -/
public theorem be2_eq_none (bs : List UInt8) : be2 bs = none ↔ bs.length < 2 := by
  unfold be2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h] <;> omega

/-- Characterisation of `be4` failing. -/
public theorem be4_eq_none (bs : List UInt8) : be4 bs = none ↔ bs.length < 4 := by
  unfold be4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h] <;> omega

/-- Characterisation of `be8` failing. -/
public theorem be8_eq_none (bs : List UInt8) : be8 bs = none ↔ bs.length < 8 := by
  unfold be8 mapP take
  by_cases h : 8 ≤ bs.length <;> simp [h] <;> omega

/-- Characterisation of `le2` failing. -/
public theorem le2_eq_none (bs : List UInt8) : le2 bs = none ↔ bs.length < 2 := by
  unfold le2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h] <;> omega

/-- Characterisation of `le4` failing. -/
public theorem le4_eq_none (bs : List UInt8) : le4 bs = none ↔ bs.length < 4 := by
  unfold le4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h] <;> omega

/-- Characterisation of `le8` failing. -/
public theorem le8_eq_none (bs : List UInt8) : le8 bs = none ↔ bs.length < 8 := by
  unfold le8 mapP take
  by_cases h : 8 ≤ bs.length <;> simp [h] <;> omega

/-! ## Framing and scanning laws -/

/-- `within frame p = some a` iff `p` succeeds on `frame` and leaves no unread bytes. -/
public theorem within_some {α : Type} (frame : List UInt8) (p : Parser α) (a : α) :
    within frame p = some a ↔ p frame = some (a, []) := by
  unfold within
  cases h : p frame with
  | none => simp
  | some r =>
    cases hr : r.2 with
    | nil =>
      rcases r with ⟨x, y⟩
      simp only at hr
      subst hr
      simp
    | cons _ _ =>
      rcases r with ⟨x, y⟩
      simp only at hr
      subst hr
      simp

/-- Evidence that `lenBs ++ frame ++ tail` parses its frame length with `lenP` and its frame body
with `inner` to produce `a`. This is proof-only evidence. -/
public structure FramedParse {α : Type} (lenP : Parser Nat) (inner : Parser α)
    (lenBs frame tail : List UInt8) (a : α) : Prop where
  /-- `lenP` consumes `lenBs` and returns `frame.length` -/
  lenOk : lenP (lenBs ++ frame ++ tail) = some (frame.length, frame ++ tail)
  /-- `inner` consumes all of `frame` and returns `a` -/
  innerOk : within frame inner = some a

/-- `framed` composes a length prefix parser with an inner parser running inside the frame,
proved by unfolding `framed` and applying `take_append`. -/
public theorem framed_append {α : Type} {lenP : Parser Nat} {inner : Parser α}
    {lenBs frame tail : List UInt8} {a : α} (h : FramedParse lenP inner lenBs frame tail a) :
    framed lenP inner (lenBs ++ frame ++ tail) = some (a, tail) := by
  unfold framed
  rw [h.lenOk]
  dsimp only
  rw [take_append frame.length frame tail rfl]
  dsimp only
  rw [h.innerOk]

/-- `lengthPrefixed maxLen` inverts `fmtLengthPrefixed` when length fits in `maxLen` and 32 bits,
proved via `framed_append` and `be4_encode`. -/
public theorem lengthPrefixed_fmt (maxLen : Nat) (payload tail : List UInt8)
    (hmax : payload.length ≤ maxLen) (hlt : payload.length < 2 ^ 32) :
    lengthPrefixed maxLen (fmtLengthPrefixed payload ++ tail) = some (payload, tail) := by
  unfold lengthPrefixed fmtLengthPrefixed
  apply framed_append
  refine ⟨?_, ?_⟩
  · simp only [bindP, seqRightP, guardP, pureP, List.append_assoc]
    rw [be4_encode payload.length hlt (payload ++ tail)]
    simp [hmax]
  · rw [within_some]
    rfl

/-- Witness relation for a successful `lengthPrefixed maxLen` parse splitting `bs` at length `n`.
Transparent so callers can pattern-match or construct it directly. -/
public abbrev LengthPrefixedMatch (maxLen : Nat) (bs payload tail : List UInt8) (n : Nat)
    (afterLen : List UInt8) : Prop :=
  be4 bs = some (n, afterLen) ∧
    n ≤ maxLen ∧ n ≤ afterLen.length ∧ payload = afterLen.take n ∧ tail = afterLen.drop n

/-- Characterisation of `lengthPrefixed` succeeding, proved by casing on `be4` and the length
bounds. -/
public theorem lengthPrefixed_eq_some (maxLen : Nat) (bs payload tail : List UInt8) :
    lengthPrefixed maxLen bs = some (payload, tail) ↔
      ∃ n afterLen, LengthPrefixedMatch maxLen bs payload tail n afterLen := by
  unfold lengthPrefixed LengthPrefixedMatch framed bindP seqRightP guardP pureP within rest
  cases hb : be4 bs with
  | none => simp
  | some p =>
    rcases p with ⟨n, afterLen⟩
    by_cases hm : n ≤ maxLen
    · simp only [decide_eq_true_eq, hm, ↓reduceIte]
      by_cases hl : n ≤ afterLen.length
      · simp only [take, hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨n, afterLen, ⟨rfl, rfl⟩, hm, hl, rfl, rfl⟩
        · rintro ⟨n', afterLen', hbe, _, _, rfl, rfl⟩
          rcases hbe with ⟨rfl, rfl⟩
          exact ⟨rfl, rfl⟩
      · simp only [take, hl, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
        intro n' afterLen' hbe _ hle _ _
        simp only [Option.some.injEq, Prod.mk.injEq] at hbe
        rcases hbe with ⟨rfl, rfl⟩
        exact hl hle
    · simp only [decide_eq_true_eq, hm, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro n' afterLen' hbe hm' _ _ _
      simp only [Option.some.injEq, Prod.mk.injEq] at hbe
      rcases hbe with ⟨rfl, rfl⟩
      exact hm hm'

/-- Characterisation of `lengthPrefixed` failing. -/
public theorem lengthPrefixed_eq_none (maxLen : Nat) (bs : List UInt8) :
    lengthPrefixed maxLen bs = none ↔
      bs.length < 4 ∨
        ∃ n afterLen, be4 bs = some (n, afterLen) ∧ (maxLen < n ∨ afterLen.length < n) := by
  unfold lengthPrefixed framed bindP seqRightP guardP pureP within rest
  cases hb : be4 bs with
  | none =>
    have hlt : bs.length < 4 := (be4_eq_none bs).mp hb
    simp [hlt]
  | some p =>
    rcases p with ⟨n, afterLen⟩
    have h4 : 4 ≤ bs.length := ((be4_eq_some bs afterLen n).mp hb).1
    by_cases hm : n ≤ maxLen
    · by_cases hl : n ≤ afterLen.length
      · simp only [decide_eq_true_eq, hm, ↓reduceIte, take, hl, reduceCtorEq, false_iff, not_or,
          not_exists, not_and]
        refine ⟨by omega, fun n' afterLen' hbe => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hbe
        rcases hbe with ⟨rfl, rfl⟩
        omega
      · simp only [decide_eq_true_eq, hm, ↓reduceIte, take, hl, true_iff]
        right
        exact ⟨n, afterLen, rfl, Or.inr (by omega)⟩
    · simp only [decide_eq_true_eq, hm, ↓reduceIte, true_iff]
      right
      exact ⟨n, afterLen, rfl, Or.inl (by omega)⟩

/-- `takeWhile p` splits `pref ++ tail` when all of `pref` satisfies `p` and `tail` does not start
with a matching byte. -/
public theorem takeWhile_append (p : CharClass) (pref tail : List UInt8) (hpref : pref.all p = true)
    (htail : ∀ b, tail.head? = some b → p b = false) :
    takeWhile p (pref ++ tail) = some (pref, tail) := by
  unfold takeWhile
  induction pref with
  | nil =>
    cases tail with
    | nil => simp
    | cons b bs =>
      have hb : p b = false := htail b rfl
      simp [hb]
  | cons a pref ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hpref
    have hsub := ih hpref.2
    simp only [Option.some.injEq, Prod.mk.injEq] at hsub
    simp [hpref.1, hsub.1, hsub.2]

/-- `splitByte delim` splits `pref ++ delim :: tail` when `delim` does not appear in `pref`. -/
public theorem splitByte_append (delim : UInt8) (pref tail : List UInt8)
    (hpref : pref.all (· != delim) = true) :
    splitByte delim (pref ++ delim :: tail) = some (pref, tail) := by
  induction pref with
  | nil => simp [splitByte]
  | cons a pref ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hpref
    have hne : (a == delim) = false := beq_false_of_ne hpref.1
    simp only [List.cons_append, splitByte, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih hpref.2]

/-- Every element in `bs.takeWhile (· != delim)` differs from `delim`. -/
public theorem takeWhile_all_ne (delim : UInt8) (bs : List UInt8) :
    (bs.takeWhile (· != delim)).all (· != delim) = true := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    by_cases h : (b != delim) = true
    · simp [h, ih]
    · simp [h]

/-- If `(bs.takeWhile (· != delim)).length < bs.length`, `splitByte` splits at that index. -/
public theorem splitByte_eq_takeWhile (delim : UInt8) (bs : List UInt8)
    (hlt : (bs.takeWhile (· != delim)).length < bs.length) :
    splitByte delim bs =
      some
        (bs.take (bs.takeWhile (· != delim)).length,
          bs.drop ((bs.takeWhile (· != delim)).length + 1)) := by
  induction bs with
  | nil => simp at hlt
  | cons b bs ih =>
    by_cases h : b == delim
    · simp only [beq_iff_eq] at h
      subst h
      simp [splitByte]
    · have hb : (b != delim) = true := bne_iff_ne.mpr (by simpa [beq_iff_eq] using h)
      simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons] at hlt ⊢
      have hlt' : (bs.takeWhile (· != delim)).length < bs.length := by omega
      rw [splitByte, ite_eq_right h, ih hlt']
      simp [List.take_succ_cons, List.drop_succ_cons]

/-- If `(bs.takeWhile (· != delim)).length = bs.length`, `splitByte` fails. -/
public theorem splitByte_none_of_takeWhile (delim : UInt8) (bs : List UInt8)
    (heq : (bs.takeWhile (· != delim)).length = bs.length) : splitByte delim bs = none := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b == delim
    · simp only [beq_iff_eq] at h
      subst h
      simp at heq
    · have hb : (b != delim) = true := bne_iff_ne.mpr (by simpa [beq_iff_eq] using h)
      simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons] at heq
      rw [splitByte, ite_eq_right h, ih (by omega)]

/-- `takeLine maxLen` strips a trailing `\r\n` when the input fits in `maxLen`. -/
public theorem takeLine_crlf (maxLen : Nat) (line : List UInt8)
    (h : (line ++ [0x0d, 0x0a]).length ≤ maxLen) :
    takeLine maxLen (line ++ [0x0d, 0x0a]) = some (line, []) := by
  unfold takeLine
  have hlen : (line ++ [0x0d, 0x0a]).length = line.length + 2 := by simp
  have ha : (line ++ [0x0d, 0x0a])[(line ++ [0x0d, 0x0a]).length - 1]? = some 0x0a := by
    rw [List.getElem?_append_right (by simp)]
    simp
  have hd : (line ++ [0x0d, 0x0a])[(line ++ [0x0d, 0x0a]).length - 2]? = some 0x0d := by
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [ite_eq_left h, ite_eq_left ⟨by omega, ha⟩, ite_eq_left ⟨by omega, hd⟩]
  simp

/-- `takeLine maxLen` strips a trailing `\n` not preceded by `\r` when the input fits in `maxLen`.
-/
public theorem takeLine_lf (maxLen : Nat) (line : List UInt8) (h : (line ++ [0x0a]).length ≤ maxLen)
    (hnocr : line.getLast? ≠ some 0x0d) : takeLine maxLen (line ++ [0x0a]) = some (line, []) := by
  unfold takeLine
  have hlen : (line ++ [0x0a]).length = line.length + 1 := by simp
  have ha : (line ++ [0x0a])[(line ++ [0x0a]).length - 1]? = some 0x0a := by
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [ite_eq_left h, ite_eq_left ⟨by omega, ha⟩]
  cases line with
  | nil => simp
  | cons b
    bs =>
    have hlast : (b :: bs)[bs.length]? ≠ some 0x0d := by
      simpa [List.getLast?_eq_getElem?] using hnocr
    have h2 : 2 ≤ (b :: bs ++ [0x0a]).length := by simp
    have hd : (b :: bs ++ [0x0a])[(b :: bs ++ [0x0a]).length - 2]? ≠ some 0x0d := by
      rw [List.getElem?_append_left (by simp)]
      simpa using hlast
    rw [ite_eq_right (fun ⟨_, hcr⟩ => hd hcr)]
    simp

/-- Evidence that `bs` is a line buffer of at most `maxLen` bytes ending in `\n` or `\r\n` whose
stripped body is `line`. This is proof-only evidence. -/
public structure ValidLine (maxLen : Nat) (bs line : List UInt8) : Prop where
  /-- the input fits within `maxLen` bytes -/
  lenLe : bs.length ≤ maxLen
  /-- the input holds at least one byte -/
  nonEmpty : 1 ≤ bs.length
  /-- the final byte is LF -/
  endsWithLf : bs[bs.length - 1]? = some 0x0a
  /-- `line` strips trailing CRLF when present and LF otherwise -/
  stripped :
    if 2 ≤ bs.length ∧ bs[bs.length - 2]? = some 0x0d then line = bs.take (bs.length - 2)
    else line = bs.take (bs.length - 1)

/-- Characterisation of `takeLine` succeeding, directly unfolding `takeLine` under `ValidLine`. -/
public theorem takeLine_eq_some (maxLen : Nat) (bs line : List UInt8)
    (h : ValidLine maxLen bs line) : takeLine maxLen bs = some (line, []) := by
  unfold takeLine
  rw [ite_eq_left h.lenLe, ite_eq_left ⟨h.nonEmpty, h.endsWithLf⟩]
  have hline := h.stripped
  split at hline <;> simp_all

/-- Characterisation of `takeLine` failing. -/
public theorem takeLine_eq_none (maxLen : Nat) (bs : List UInt8)
    (h : bs.length = 0 ∨ maxLen < bs.length ∨ bs[bs.length - 1]? ≠ some 0x0a) :
    takeLine maxLen bs = none := by
  unfold takeLine
  rcases h with h0 | hmax | hlf
  · simp [h0]
  · rw [ite_eq_right (by omega)]
  · by_cases hlen : bs.length ≤ maxLen
    · rw [ite_eq_left hlen, ite_eq_right (fun ⟨_, ha⟩ => hlf ha)]
    · rw [ite_eq_right hlen]

/-- `allSat p` succeeds iff every byte of the input satisfies `p`, consuming the whole input. -/
public theorem allSat_iff (p : CharClass) (bs res tail : List UInt8) :
    allSat p bs = some (res, tail) ↔ (∀ b ∈ bs, p b = true) ∧ res = bs ∧ tail = [] := by
  unfold allSat
  by_cases h : bs.all p = true
  · have hall : ∀ b ∈ bs, p b = true := (List.all_eq_true).mp h
    simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hall, h1.symm, h2.symm⟩, fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · have hnot : ¬(∀ b ∈ bs, p b = true) := fun hall => h ((List.all_eq_true).mpr hall)
    simp [h, hnot]

/-! ## Canonical parsing and non-malleability -/

/-- A parser `p` is canonical with respect to `fmt` when every successful parse consumes
exactly `fmt v` from the front of the input, leaving `tail`. -/
@[expose]
public def Canonical {α : Type} (p : Parser α) (fmt : Format α) : Prop :=
  ∀ bs v tail, p bs = some (v, tail) → bs = fmt v ++ tail

/-- A canonical parser admits at most one byte representation for any value when no trailing
bytes remain. -/
public theorem canonical_unique {α : Type} {p : Parser α} {fmt : Format α}
    (hc : Canonical p fmt) {b₁ b₂ : List UInt8} {v : α}
    (h₁ : p b₁ = some (v, [])) (h₂ : p b₂ = some (v, [])) : b₁ = b₂ := by
  have e₁ := hc b₁ v [] h₁
  have e₂ := hc b₂ v [] h₂
  simp only [List.append_nil] at e₁ e₂
  exact e₁.trans e₂.symm

/-- A parser paired with its canonical byte format. This is a mix of data (`parse`, `fmt`) and
proof-only evidence (`canonical`). -/
public structure CanonicalParser (α : Type) where
  /-- the byte parser -/
  parse : Parser α
  /-- the canonical format consumed by every successful parse -/
  fmt : Format α
  /-- every successful parse consumes `fmt v` from the front of the input -/
  canonical : Canonical parse fmt

/-- Two inputs that parse to the same value under a canonical parser share the exact same
consumed prefix `c.fmt v`, proved by rewriting both inputs via `c.canonical`. -/
public theorem canonical_prefix_unique {α : Type} (c : CanonicalParser α) {b₁ b₂ r₁ r₂ : List UInt8}
    {v : α} (h₁ : c.parse b₁ = some (v, r₁)) (h₂ : c.parse b₂ = some (v, r₂)) :
    b₁.take (c.fmt v).length = b₂.take (c.fmt v).length := by
  rw [c.canonical b₁ v r₁ h₁, c.canonical b₂ v r₂ h₂, List.take_left, List.take_left]

/-- A canonical parser rejects trailing bytes whenever it succeeds with an empty tail. -/
public theorem canonical_no_trailing {α : Type} {p : Parser α} {fmt : Format α}
    (hc : Canonical p fmt) {b extra : List UInt8} {v : α}
    (h₁ : p b = some (v, [])) (h₂ : p (b ++ extra) = some (v, [])) : extra = [] := by
  have e₁ := hc b v [] h₁
  have e₂ := hc (b ++ extra) v [] h₂
  simp only [List.append_nil] at e₁ e₂
  rw [e₁] at e₂
  simpa using e₂

/-- `within frame p = some v` determines `frame = fmt v` when `p` is canonical. -/
public theorem canonical_within {α : Type} {p : Parser α} {fmt : Format α}
    (hc : Canonical p fmt) {frame : List UInt8} {v : α}
    (h : within frame p = some v) : frame = fmt v := by
  have hp := (within_some frame p v).mp h
  simpa using hc frame v [] hp

/-- Two frames that parse to the same value via `within` are identical when `p` is canonical. -/
public theorem canonical_within_unique {α : Type} {p : Parser α} {fmt : Format α}
    (hc : Canonical p fmt) {f₁ f₂ : List UInt8} {v : α}
    (h₁ : within f₁ p = some v) (h₂ : within f₂ p = some v) : f₁ = f₂ :=
  (canonical_within hc h₁).trans (canonical_within hc h₂).symm

/-- Encoding `decodeBE l` at width `l.length` recovers `l`. -/
public theorem encodeBE_decodeBE (l : List UInt8) : encodeBE l.length (decodeBE l) = l := by
  suffices h : ∀ r : List UInt8, encodeBE r.length (decodeBE r.reverse) = r.reverse by
    simpa using h l.reverse
  intro r
  induction r with
  | nil => rfl
  | cons b r ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.length_cons, List.reverse_cons, decodeBE_append, encodeBE]
    rw [show (decodeBE r.reverse * 256 + b.toNat) / 256 = decodeBE r.reverse by omega, ih]
    congr 1
    simp only [List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

/-- Encoding `decodeLE l` at width `l.length` recovers `l`. -/
public theorem encodeLE_decodeLE (l : List UInt8) : encodeLE l.length (decodeLE l) = l := by
  unfold encodeLE decodeLE
  rw [← List.length_reverse (as := l), encodeBE_decodeBE l.reverse, List.reverse_reverse]

/-- `pureP a` is canonical with empty format. -/
public theorem canonical_pureP {α : Type} (a : α) : Canonical (pureP a) (fun _ => []) := by
  intro bs v tail h
  simp only [pureP, Option.some.injEq, Prod.mk.injEq] at h
  simp [h.2]

/-- `failP` is vacuously canonical for any format. -/
public theorem canonical_failP {α : Type} (fmt : Format α) : Canonical (failP : Parser α) fmt := by
  intro bs v tail h
  simp [failP] at h

/-- `guardP cond` is canonical with empty format. -/
public theorem canonical_guardP (cond : Bool) : Canonical (guardP cond) (fun _ => []) := by
  intro bs v tail h
  unfold guardP at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]
  · simp at h

/-- `eofP` is canonical with empty format. -/
public theorem canonical_eofP : Canonical eofP (fun _ => []) := by
  intro bs v tail h
  cases bs with
  | nil =>
    simp only [eofP, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]
  | cons _ _ => simp [eofP] at h

/-- `u8` is canonical with `fmtU8`. -/
public theorem canonical_u8 : Canonical u8 fmtU8 := by
  intro bs v tail h
  rw [u8_eq_some] at h
  simp [fmtU8, h]

/-- `take n` is canonical with `id`. -/
public theorem canonical_take (n : Nat) : Canonical (take n) id := by
  intro bs v tail h
  obtain ⟨_, rfl, rfl⟩ := (take_eq_some n bs v tail).mp h
  exact (List.take_append_drop n bs).symm

/-- `rest` is canonical with `id`. -/
public theorem canonical_rest : Canonical rest id := by
  intro bs v tail h
  simp only [rest, Option.some.injEq, Prod.mk.injEq] at h
  simp [h.1, h.2]

/-- `tag lit` is canonical with `fmtTag lit`. -/
public theorem canonical_tag (lit : List UInt8) : Canonical (tag lit) (fmtTag lit) := by
  intro bs v tail h
  obtain ⟨hp, rfl⟩ := (tag_eq_some lit bs tail).mp h
  obtain ⟨_, htake⟩ := (isPrefixOf_iff_take lit bs).mp hp
  simpa [fmtTag, htake] using (List.take_append_drop lit.length bs).symm

private theorem canonical_beN (w : Nat) : Canonical (mapP decodeBE (take w)) (fmtBE w) := by
  intro bs v tail h
  simp only [mapP] at h
  cases ht : take w bs with
  | none => simp [ht] at h
  | some p =>
    rw [ht] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hlen, htake, hdrop⟩ := (take_eq_some w bs p.1 p.2).mp ht
    have hlen1 : p.1.length = w := by rw [htake, List.length_take, Nat.min_eq_left hlen]
    rw [← h.1, ← h.2, fmtBE, ← hlen1, encodeBE_decodeBE p.1, htake, hdrop]
    exact (List.take_append_drop w bs).symm

private theorem canonical_leN (w : Nat) : Canonical (mapP decodeLE (take w)) (fmtLE w) := by
  intro bs v tail h
  simp only [mapP] at h
  cases ht : take w bs with
  | none => simp [ht] at h
  | some p =>
    rw [ht] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hlen, htake, hdrop⟩ := (take_eq_some w bs p.1 p.2).mp ht
    have hlen1 : p.1.length = w := by rw [htake, List.length_take, Nat.min_eq_left hlen]
    rw [← h.1, ← h.2, fmtLE, ← hlen1, encodeLE_decodeLE p.1, htake, hdrop]
    exact (List.take_append_drop w bs).symm

/-- `be2` is canonical with `fmtBE 2`. -/
public theorem canonical_be2 : Canonical be2 (fmtBE 2) :=
  canonical_beN 2

/-- `be4` is canonical with `fmtBE 4`. -/
public theorem canonical_be4 : Canonical be4 (fmtBE 4) :=
  canonical_beN 4

/-- `be8` is canonical with `fmtBE 8`. -/
public theorem canonical_be8 : Canonical be8 (fmtBE 8) :=
  canonical_beN 8

/-- `le2` is canonical with `fmtLE 2`. -/
public theorem canonical_le2 : Canonical le2 (fmtLE 2) :=
  canonical_leN 2

/-- `le4` is canonical with `fmtLE 4`. -/
public theorem canonical_le4 : Canonical le4 (fmtLE 4) :=
  canonical_leN 4

/-- `le8` is canonical with `fmtLE 8`. -/
public theorem canonical_le8 : Canonical le8 (fmtLE 8) :=
  canonical_leN 8

/-- `u32BE` is canonical with `fun v => fmtBE 4 v.toNat`. -/
public theorem canonical_u32BE : Canonical u32BE (fun v => fmtBE 4 v.toNat) := by
  intro bs v tail h
  simp only [u32BE, mapP] at h
  cases hb : be4 bs with
  | none => simp [hb] at h
  | some p =>
    rw [hb] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have hlt : p.1 < 2 ^ 32 := be4_lt hb
    have hnat : v.toNat = p.1 := by
      rw [← h.1]
      exact UInt32.toNat_ofNat_of_lt hlt
    dsimp only
    rw [hnat, ← h.2]
    exact canonical_be4 bs p.1 p.2 hb

/-- `u64BE` is canonical with `fun v => fmtBE 8 v.toNat`. -/
public theorem canonical_u64BE : Canonical u64BE (fun v => fmtBE 8 v.toNat) := by
  intro bs v tail h
  simp only [u64BE, mapP] at h
  cases hb : be8 bs with
  | none => simp [hb] at h
  | some p =>
    rw [hb] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have hlt : p.1 < 2 ^ 64 := be8_lt hb
    have hnat : v.toNat = p.1 := by
      rw [← h.1]
      exact UInt64.toNat_ofNat_of_lt hlt
    dsimp only
    rw [hnat, ← h.2]
    exact canonical_be8 bs p.1 p.2 hb

/-- `mapP f c.parse` is canonical when `fmt` agrees with `c.fmt` on `f`, proved by casing on
`c.parse bs`. -/
public theorem canonical_mapP {α β : Type} (c : CanonicalParser α) {fmt : Format β} {f : α → β}
    (hfmt : ∀ a, fmt (f a) = c.fmt a) : Canonical (mapP f c.parse) fmt := by
  intro bs v tail h
  simp only [mapP] at h
  cases hp : c.parse bs with
  | none => simp [hp] at h
  | some r =>
    rw [hp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2, hfmt r.1]
    exact c.canonical bs r.1 r.2 hp

/-- `mapP f c.parse` is canonical with `c.fmt ∘ inv` when `inv` is a left inverse of `f`, proved by
applying `canonical_mapP`. -/
public theorem canonical_mapP_inv {α β : Type} (c : CanonicalParser α) {f : α → β} {inv : β → α}
    (hinv : ∀ a, inv (f a) = a) : Canonical (mapP f c.parse) (fun b => c.fmt (inv b)) :=
  canonical_mapP c (fun a => by simp [hinv a])

/-- `seqRightP p q` is canonical when `p` consumes a fixed prefix `pre` and `q` is canonical. -/
public theorem canonical_seqRightP {α β : Type} {p : Parser α} {q : Parser β}
    {pre : List UInt8} {fmtQ : Format β}
    (hp : Canonical p (fun _ => pre)) (hq : Canonical q fmtQ) :
    Canonical (seqRightP p q) (fun v => pre ++ fmtQ v) := by
  intro bs v tail h
  simp only [seqRightP] at h
  cases hp' : p bs with
  | none => simp [hp'] at h
  | some r =>
    rw [hp'] at h
    have e₁ := hp bs r.1 r.2 hp'
    have e₂ := hq r.2 v tail h
    rw [e₁, e₂, List.append_assoc]

/-- `bindP c.parse (fun a => (f a).parse)` is canonical when `fmt` concatenates the two formats,
proved by rewriting each stage with its `canonical` witness. -/
public theorem canonical_bindP {α β : Type} (c : CanonicalParser α) (f : α → CanonicalParser β)
    {fmt : Format β}
    (hfmt : ∀ a rest v tail, (f a).parse rest = some (v, tail) → fmt v = c.fmt a ++ (f a).fmt v) :
    Canonical (bindP c.parse fun a => (f a).parse) fmt := by
  intro bs v tail h
  simp only [bindP] at h
  cases hp' : c.parse bs with
  | none => simp [hp'] at h
  | some r =>
    rw [hp'] at h
    have e₁ := c.canonical bs r.1 r.2 hp'
    have e₂ := (f r.1).canonical r.2 v tail h
    rw [e₁, e₂, hfmt r.1 r.2 v tail h, List.append_assoc]

-- readability-allow: binders (pre-existing public signature called by WireCodec.lean and LibCodec.lean)
/-- Pairing `p` with `q` via `bindP` preserves canonicity. -/
public theorem canonical_pair {α β : Type} {p : Parser α} {q : α → Parser β} {fmtP : Format α}
    {fmtQ : α → Format β} (hp : Canonical p fmtP) (hq : ∀ a, Canonical (q a) (fmtQ a)) :
    Canonical (bindP p fun a => mapP (a, ·) (q a)) (fun (a, b) => fmtP a ++ fmtQ a b) := by
  refine
    canonical_bindP ⟨p, fmtP, hp⟩
      (fun a =>
        ⟨mapP (a, ·) (q a), fun (_, b) => fmtQ a b,
          canonical_mapP ⟨q a, fmtQ a, hq a⟩ (fun _ => rfl)⟩)
      ?_
  intro a rest v tail h
  simp only [mapP] at h
  cases hq' : q a rest with
  | none => simp [hq'] at h
  | some r =>
    rw [hq'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]

/-- `orElseP p q` is canonical when both branches are canonical for the same format `fmt`. -/
public theorem canonical_orElseP {α : Type} {p q : Parser α} {fmt : Format α} (hp : Canonical p fmt)
    (hq : Canonical q fmt) : Canonical (orElseP p q) fmt := by
  intro bs v tail h
  simp only [orElseP] at h
  cases hp' : p bs with
  | some r =>
    rw [hp'] at h
    cases h
    exact hp bs v tail hp'
  | none =>
    rw [hp'] at h
    exact hq bs v tail h

/-- `optionalP p` is canonical when `p` is canonical. -/
public theorem canonical_optionalP {α : Type} {p : Parser α} {fmt : Format α}
    (hp : Canonical p fmt) :
    Canonical (optionalP p)
      (fun
        | some a => fmt a
        | none => []) := by
  intro bs v tail h
  simp only [optionalP] at h
  cases hp' : p bs with
  | some r =>
    rw [hp'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    exact hp bs r.1 r.2 hp'
  | none =>
    rw [hp'] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    rfl

/-- `framed lenC.parse innerC.parse` is canonical when both length and body parsers are
canonical, proved by combining `lenC.canonical`, `canonical_take`, and `canonical_within`. -/
public theorem canonical_framed {α : Type} (lenC : CanonicalParser Nat)
    (innerC : CanonicalParser α) :
    Canonical (framed lenC.parse innerC.parse)
      (fun v => lenC.fmt (innerC.fmt v).length ++ innerC.fmt v) := by
  intro bs v tail h
  unfold framed at h
  cases hl : lenC.parse bs with
  | none => simp [hl] at h
  | some p =>
    rw [hl] at h
    dsimp only at h
    cases ht : take p.1 p.2 with
    | none => simp [ht] at h
    | some q =>
      rw [ht] at h
      dsimp only at h
      cases hw : within q.1 innerC.parse with
      | none => simp [hw] at h
      | some a =>
        rw [hw] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have eLen := lenC.canonical bs p.1 p.2 hl
        have eTake := canonical_take p.1 p.2 q.1 q.2 ht
        have eFrame : q.1 = innerC.fmt a := canonical_within innerC.canonical hw
        have hlenQ : q.1.length = p.1 := by
          obtain ⟨hle, htk, _⟩ := (take_eq_some p.1 p.2 q.1 q.2).mp ht
          rw [htk, List.length_take, Nat.min_eq_left hle]
        rw [eLen, eTake, eFrame, List.append_assoc, ← hlenQ, eFrame]
        simp only [id_eq]

/-- Unpacked parts of a `lengthPrefixed` match. This is proof-only evidence. -/
private structure LengthPrefixedParts (maxLen : Nat) (bs payload tail : List UInt8) (n : Nat)
    (afterLen : List UInt8) : Prop where
  /-- the 4-byte length prefix parses to `n` leaving `afterLen` -/
  be4Eq : be4 bs = some (n, afterLen)
  /-- the decoded length does not exceed `maxLen` -/
  leMax : n ≤ maxLen
  /-- `afterLen` holds at least `n` bytes -/
  leAvail : n ≤ afterLen.length
  /-- `payload` is the first `n` bytes of `afterLen` -/
  payloadEq : payload = afterLen.take n
  /-- `tail` is the remaining suffix of `afterLen` -/
  tailEq : tail = afterLen.drop n

/-- `lengthPrefixed maxLen` is canonical with `fmtLengthPrefixed`, proved by unpacking the 4-byte
prefix with `canonical_be4` and reassembling `afterLen` via `List.take_append_drop`. -/
public theorem canonical_lengthPrefixed (maxLen : Nat) :
    Canonical (lengthPrefixed maxLen) fmtLengthPrefixed := by
  intro bs v tail h
  obtain ⟨n, afterLen, hmatch⟩ := (lengthPrefixed_eq_some maxLen bs v tail).mp h
  have hp : LengthPrefixedParts maxLen bs v tail n afterLen := by
    obtain ⟨hbe, hle, hrest⟩ := hmatch
    obtain ⟨hav, hpay, htail⟩ := hrest
    exact ⟨hbe, hle, hav, hpay, htail⟩
  have eBe := canonical_be4 bs n afterLen hp.be4Eq
  have hlenV : v.length = n := by rw [hp.payloadEq, List.length_take, Nat.min_eq_left hp.leAvail]
  rw [eBe, fmtLengthPrefixed, fmtBE, hlenV, hp.payloadEq, hp.tailEq, List.append_assoc,
    List.take_append_drop]

/-- `takeWhile p` is canonical with `id`. -/
public theorem canonical_takeWhile (p : CharClass) : Canonical (takeWhile p) id := by
  intro bs v tail h
  simp only [takeWhile, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1, ← h.2]
  exact List.takeWhile_append_dropWhile.symm

/-- `splitByte delim` is canonical with `fun pref => pref ++ [delim]`. -/
public theorem canonical_splitByte (delim : UInt8) :
    Canonical (splitByte delim) (fun pref => pref ++ [delim]) := by
  intro bs
  induction bs with
  | nil =>
    intro v tail h
    simp [splitByte] at h
  | cons b bs ih =>
    intro v tail h
    simp only [splitByte] at h
    by_cases hbd : (b == delim) = true
    · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [beq_iff_eq.mp hbd]
    · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : splitByte delim bs with
      | none => simp [hs] at h
      | some r =>
        rw [hs] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ih' := ih r.1 r.2 hs
        simp [ih']

/-- `allSat p` is canonical with `id`. -/
public theorem canonical_allSat (p : CharClass) : Canonical (allSat p) id := by
  intro bs v tail h
  obtain ⟨_, rfl, rfl⟩ := (allSat_iff p bs v tail).mp h
  simp

/-- A successful `takeLine` always consumes the entire input and strips either `\r\n` or `\n`. -/
public theorem takeLine_eq_some_append (maxLen : Nat) (bs line tail : List UInt8)
    (h : takeLine maxLen bs = some (line, tail)) :
    tail = [] ∧ (bs = line ++ [0x0d, 0x0a] ∨ bs = line ++ [0x0a]) := by
  unfold takeLine at h
  by_cases hlen : bs.length ≤ maxLen
  · simp only [hlen, ↓reduceIte] at h
    by_cases hlf : 1 ≤ bs.length ∧ bs[bs.length - 1]? = some 0x0a
    · simp only [hlf] at h
      rcases hlf with ⟨hpos, ha⟩
      have h1 : bs[bs.length - 1] = 0x0a := by
        simpa [List.getElem?_eq_getElem (by omega : bs.length - 1 < bs.length)] using ha
      by_cases hcr : 2 ≤ bs.length ∧ bs[bs.length - 2]? = some 0x0d
      · simp only [hcr] at h
        cases h
        refine ⟨rfl, Or.inl ?_⟩
        have h2 : bs[bs.length - 2] = 0x0d := by
          simpa [List.getElem?_eq_getElem (by omega : bs.length - 2 < bs.length)] using hcr.2
        have hdrop : bs.drop (bs.length - 2) = [0x0d, 0x0a] := by
          apply List.ext_getElem
          · simp
            omega
          · intro i hi _
            rcases i with _ | _ | i
            · simp [List.getElem_drop, show bs.length - 2 + 0 = bs.length - 2 by omega, h2]
            · simp [List.getElem_drop, show bs.length - 2 + 1 = bs.length - 1 by omega, h1]
            · simp at hi
              omega
        rw [← hdrop, List.take_append_drop]
      · simp only [hcr, ↓reduceIte] at h
        cases h
        refine ⟨rfl, Or.inr ?_⟩
        have hdrop : bs.drop (bs.length - 1) = [0x0a] := by
          apply List.ext_getElem
          · simp
            omega
          · intro i hi _
            rcases i with _ | i
            · simp [List.getElem_drop, h1]
            · simp at hi
              omega
        rw [← hdrop, List.take_append_drop]
    · simp [hlf] at h
  · simp [hlen] at h

end Millipede.Lib.Parser
